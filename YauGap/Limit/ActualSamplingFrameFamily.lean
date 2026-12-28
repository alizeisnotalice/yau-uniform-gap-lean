module
public import YauGap.Limit.ActualSamplingFamilyScalar
public import YauGap.Limit.ActualSamplingFamilyReceiver
public import YauGap.Limit.ActualSelectedSamplingFrame
public import YauGap.Sampling.ActualSpatialCutoffPhysicalLip

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization YauGap.Frequency YauGap.Contacts
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)

/-- Actual uniform kernel and physical cutoff constants chosen before
the finite profile list and rotation fraction. -/
structure ActualSelectedSamplingKernelData
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G₀){a:S}(ν:Measure (orthogonalStabilizer (a:V)))(w:V) where
  b₀:ℝ
  bpos:0<b₀
  bsmall:b₀≤1/8
  C:ℝ
  Cpos:0<C
  A:ℝ
  Apos:0<A
  hw:‖w‖=1
  haw:⟪(a:V),w⟫_ℝ=0
  kernel:∀t,0<t→t≤b₀→Nonempty (ActualCompactAngularKernel μ ν w t C)
  lip:∀i j,j∈T.F.I i→∀x∈unitSphere n,∀y∈unitSphere n,
    |T.F.chi i j y-T.F.chi i j x|≤A/T.F.r i j*dist y x

theorem exists_actualSelectedSamplingKernelData
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G₀)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]
    {w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0):
    Nonempty (ActualSelectedSamplingKernelData T μ ν w):=by
  obtain ⟨δ,C,hδ,hC,hK⟩:=exists_actualCompactAngularKernel hn μ hw haw ν
  obtain ⟨bLip,A,hbLip,hA,hLip⟩:=
    actualSpatial_family_physicalLip hn T.Kpos T.δpos T.a_pos T.Cpos T.Lcpos T.εpos
  let b₀:=min (δ/2) (min bLip (1/8:ℝ))
  have hcap1:T.cap≤1:=T.cap_small.trans (by norm_num)
  refine ⟨⟨b₀,lt_min (half_pos hδ) (lt_min hbLip (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _),C,hC,A,hA,hw,haw,?_,?_⟩⟩
  · intro t ht ht'
    exact hK t ht (ht'.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  · intro i j hj x hx y hy
    have hi:T.G.N ≤ i:=by
      by_contra he
      unfold ActualSpatialCutoffFamily.I at hj
      rw [if_neg he] at hj
      exact (notMem_empty _ hj)
    have hL(i:ℕ)(hi:T.G.N ≤ i):∀x∈(T.G.D i hi).widerRegion (T.G.H i),
        T.a*(P.filtered (show 0<n by omega)).radius T.cap i x≤T.F.Ddist i x:=by
      intro x hx
      unfold ActualSpatialCutoffFamily.Ddist
      rw [dite_eq_left hi]
      exact T.contactLower i hi x hx
    have hU(i:ℕ)(hi:T.G.N ≤ i):∀x∈(T.G.D i hi).widerRegion (T.G.H i),
      (P.filtered (show 0<n by omega)).radius T.cap i x<T.cap→
      (P.filtered (show 0<n by omega)).radius T.cap i x<T.ε→
      T.F.Ddist i x≤T.C*(P.filtered (show 0<n by omega)).radius T.cap i x:=by
      intro x hx h1 h2
      unfold ActualSpatialCutoffFamily.Ddist
      rw [dite_eq_left hi]
      exact T.contactUpper i hi x hx h1 h2
    exact (hLip T.cap_pos hcap1 P T.G T.F hL hU i hi j hj).1 x hx y hy |>.1

/-- One actual finite list on the already selected spatial frame.
No independent choice of a hypersurface, charge, cutoff, or scale. -/
noncomputable def ActualSelectedSamplingKernelData.family
    {P:SelectedPhysicalData M hM}{hn:2≤n}{T:ActualSelectedSamplingFrame P hn}
    {μ:Measure G₀}{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w)
    (b:ℝ)(hb:0<b)(hbb:b≤D.b₀)
    (J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
    (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
    (hSq:∀u,∑m∈J,φ m u^2≤1):ActualSamplingFixedFamily n where
  Q:=P.filtered (by omega :0<n)
  hn:=hn
  μ:=μ
  a:=a
  ν:=ν
  w:=w
  I:=T.F.I
  r:=T.F.r
  χ:=T.F.chi
  J:=J
  φ:=φ
  b:=b
  C:=D.C
  hw:=D.hw
  haw:=D.haw
  hb:=hb
  hC:=D.Cpos.le
  hr:=fun i j hj=>⟨(T.F.scale i j hj).1,
    (mul_le_of_le_one_right hb.le (T.F.scale i j hj).2).trans
      (hbb.trans (D.bsmall.trans (by norm_num)))⟩
  kernel:=fun i j hj=>Classical.choice (D.kernel _ (mul_pos hb (T.F.scale i j hj).1)
    ((mul_le_of_le_one_right hb.le (T.F.scale i j hj).2).trans hbb))
  Kχ:=fun i j=>⟨D.A/T.F.r i j,div_nonneg D.Apos.le (by unfold ActualSpatialCutoffFamily.r;positivity)⟩
  hχ:=by
    intro i j hj
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq]
    exact D.lip i j hj y hy x hx
  χ_measurable:=fun i j _=>T.F.chi_measurable i j T.Lcpos
  χ_range:=fun i j _=>T.F.chi_range i j
  φ_smooth:=fun m hm=>(hφ m hm).1
  φ_support:=fun m hm=>(hφ m hm).2.1
  φ_nonneg:=fun m hm=>(hφ m hm).2.2
  square_list:=hSq

end YauGap.Limit
