module
public import YauGap.Limit.ActualRotationOscillationRadius

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization YauGap.Normal YauGap.Frequency

/-- Exact strict physical oscillation, with ordinary chord balls and
actual canonical values at both sphere points. -/
def strictSphereOscillation {n:ℕ}(w:E (n+2)→ℝ)(d:E (n+2)→ℝ)(t:ℝ):
    Set (E (n+2)):=
  {y|∃u∈unitSphere n,∃v∈unitSphere n,
      u∈ball y (d y)∧v∈ball y (d y)∧t<w u-w v}

/-- A fixed countable dense set of sphere points suffices to witness
strict oscillation for every center, every real radius and threshold.
The proof uses genuine continuity on the sphere and strict inequalities. -/
theorem strictSphereOscillation_dense {n:ℕ}(w:E (n+2)→ℝ)
    (hw:ContinuousOn w (unitSphere n)):
    ∃ D:Set (unitSphere n),D.Countable∧Dense D∧∀ d:E (n+2)→ℝ,∀t:ℝ,
      strictSphereOscillation w d t=
      ⋃u∈D,⋃v∈D,{y|u.val∈ball y (d y)∧v.val∈ball y (d y)∧t<w u.val-w v.val}:=by
  obtain ⟨D,hc,hd⟩:=TopologicalSpace.exists_countable_dense (unitSphere n)
  refine ⟨D,hc,hd,?_⟩
  intro d t
  ext y
  constructor
  · rintro ⟨u,hu,v,hv,huB,hvB,hDiff⟩
    let S:=unitSphere n
    let W:S→ℝ:=fun q=>w q.val
    have hW:Continuous W:=hw.domRestrict
    let U:Set (S×S):={q|dist q.1.val y<d y∧dist q.2.val y<d y∧t<W q.1-W q.2}
    have h₁:Continuous (fun q:S×S=>dist q.1.val y):=
      (continuous_subtype_val.comp continuous_fst).dist continuous_const
    have h₂:Continuous (fun q:S×S=>dist q.2.val y):=
      (continuous_subtype_val.comp continuous_snd).dist continuous_const
    have h₃:Continuous (fun q:S×S=>W q.1-W q.2):=
      (hW.comp continuous_fst).sub (hW.comp continuous_snd)
    have hU:IsOpen U:=(isOpen_lt h₁ continuous_const).inter
      ((isOpen_lt h₂ continuous_const).inter (isOpen_lt continuous_const h₃))
    have hne:U.Nonempty:=⟨(⟨u,hu⟩,⟨v,hv⟩),huB,hvB,hDiff⟩
    obtain ⟨q,hq,hqU⟩:=(hd.prod hd).exists_mem_open hU hne
    exact mem_iUnion.mpr ⟨q.1,mem_iUnion.mpr ⟨hq.1,
      mem_iUnion.mpr ⟨q.2,mem_iUnion.mpr ⟨hq.2,hqU⟩⟩⟩⟩
  · intro hy
    obtain ⟨u,hu⟩:=mem_iUnion.mp hy
    obtain ⟨_,hu'⟩:=mem_iUnion.mp hu
    obtain ⟨v,hv⟩:=mem_iUnion.mp hu'
    obtain ⟨_,hv'⟩:=mem_iUnion.mp hv
    exact ⟨u.val,u.property,v.val,v.property,hv'⟩

theorem strictSphereOscillation_measurable {n:ℕ}{w d:E (n+2)→ℝ}
    (hw:ContinuousOn w (unitSphere n))(hd:Measurable d)(t:ℝ):
    MeasurableSet (strictSphereOscillation w d t):=by
  obtain ⟨D,hc,_,he⟩:=strictSphereOscillation_dense w hw
  rw[he d t]
  apply MeasurableSet.biUnion hc
  intro u hu
  apply MeasurableSet.biUnion hc
  intro v hv
  by_cases h:t<w u.val-w v.val
  · have h₁:Measurable (fun y:E (n+2)=>dist u.val y):=
      measurable_const.dist measurable_id
    have h₂:Measurable (fun y:E (n+2)=>dist v.val y):=
      measurable_const.dist measurable_id
    have he:{y|u.val∈ball y (d y)∧v.val∈ball y (d y)∧t<w u.val-w v.val}=
      {y|dist u.val y<d y}∩{y|dist v.val y<d y}:=by
        ext y
        simp only[mem_inter_iff,mem_setOf_eq,mem_ball,h,and_true]
    rw[he]
    exact (measurableSet_lt h₁ hd).inter (measurableSet_lt h₂ hd)
  · simp [h]

variable {n:ℕ}{P:PhysicalNormalSequence n}{δ θ:ℝ}{L:ℝ≥0}

/-- Open union of the exact physical neighborhoods of every retained
center. No regularity of the index set or of d_x is needed for openness. -/
def actualAccessiblePatch (T:ActualAccessibleBase P δ θ L)(i:ℕ):Set (E (n+2)):=
  ⋃x∈T.C i,ball x (15*θ*P.radius δ i x)

theorem actualAccessiblePatch_open (T:ActualAccessibleBase P δ θ L)(i:ℕ):
    IsOpen (actualAccessiblePatch T i):=
  isOpen_iUnion fun x=>isOpen_iUnion fun _=>isOpen_ball

/-- The actual Borel bad surface event in (6.7), without removing
any large radius patches. Its physical meaning is exact on the sphere.
For the mass bound, large-D points can later be discarded by their
vanishing area, not by weakening the physical implication. -/
def actualRotationBadSet (T:ActualAccessibleBase P δ θ L)(c₁:ℝ)
    (k:ℕ)(b:ℝ)(i:ℕ):Set (E (n+2)):=
  P.M i∩actualAccessiblePatch T i∩strictSphereOscillation (P.A i).value
    (fun y=>c₁*b*physicalSphereRadius (P.M i) (P.κ i) (P.σ i) δ y)
    ((1/((k:ℝ)+1))*b)

theorem actualRotationBadSet_measurable (T:ActualAccessibleBase P δ θ L)(hn:0<n)
    (hδ:0<δ)(hδ₁:δ≤1)(c₁:ℝ)(k:ℕ)(b:ℝ)(i:ℕ):
    MeasurableSet (actualRotationBadSet T c₁ k b i):=
  ((P.hM i).1.measurableSet.inter (actualAccessiblePatch_open T i).measurableSet).inter
    (strictSphereOscillation_measurable (P.A i).continuousOn_value
      (measurable_const.mul (physicalSphereRadius_measurable (P.hM i) hn (P.κ i) (P.hσ i) hδ hδ₁)) _)

theorem actualRotationBadSet_iff (T:ActualAccessibleBase P δ θ L)(c₁:ℝ)(k:ℕ)(b:ℝ)(i:ℕ)
    (y:E (n+2))(hy:y∈P.M i):
    y∈actualRotationBadSet T c₁ k b i ↔
      (∃x∈T.C i,y∈ball x (15*θ*P.radius δ i x))∧
      (∃u∈unitSphere n,∃v∈unitSphere n,
        u∈ball y (c₁*b*P.radius δ i y)∧v∈ball y (c₁*b*P.radius δ i y)∧
        (1/((k:ℝ)+1))*b<(P.A i).value u-(P.A i).value v):=by
  have hS:y∈unitSphere n:=(P.hM i).2.2.1 y hy
  unfold actualRotationBadSet actualAccessiblePatch strictSphereOscillation
  simp only[mem_inter_iff,hy,true_and,mem_iUnion,mem_setOf_eq,physicalSphereRadius_eq hS]
  simp only[PhysicalNormalSequence.radius]
  constructor
  · rintro ⟨⟨x,hx,hball⟩,hOsc⟩
    exact ⟨⟨x,hx,hball⟩,hOsc⟩
  · rintro ⟨⟨x,hx,hball⟩,hOsc⟩
    exact ⟨⟨x,hx,hball⟩,hOsc⟩

/-- Actual physical implication holds for every surface point, every
index and every radius; in particular it gives the original a.e.
physical requirement in ActualRotationBadSets with no loss. -/
theorem actualRotationBadSet_physical (T:ActualAccessibleBase P δ θ L)(c₁:ℝ)
    (k:ℕ)(b:ℝ)(i:ℕ)(x:E (n+2))(hx:x∈T.C i):
    ∀ᵐ y∂surfaceMeasure (P.M i),
      y∈ball x (15*θ*P.radius δ i x)→
      (∃u∈unitSphere n,∃v∈unitSphere n,
        u∈ball y (c₁*b*P.radius δ i y)∧v∈ball y (c₁*b*P.radius δ i y)∧
        (1/((k:ℝ)+1))*b<(P.A i).value u-(P.A i).value v)→y∈actualRotationBadSet T c₁ k b i:=by
  filter_upwards[ae_restrict_mem (μ:=μHE[n]) (P.hM i).1.measurableSet] with y hy
  intro hyB hosc
  exact (actualRotationBadSet_iff T c₁ k b i y hy).2 ⟨⟨x,hx,hyB⟩,hosc⟩

end YauGap.Limit
