module
public import YauGap.Rotation.ProjectorVariableAbstractWeak
public import YauGap.Rotation.ProjectorVariableActualResidual

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Limit
open YauGap.Frequency YauGap.Normal YauGap.Resolvent YauGap.Intrinsic YauGap.Normalization
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Data of an arbitrary physical interface/charge family in Lemma 5.2.
There is no spectral selection, filter, normal-chain index, or approximation
hypothesis.  The harmonic extension is the actual Dirichlet producer. -/
structure ProjectorVariableAbstractData (n:ℕ) where
  M:ℕ→Set (LocalAmbient n)
  hM:∀i,Hypersurface (M i)
  c:∀i:ℕ,Round n→Bool
  hc:∀i,GlobalSides (wall (M i)) (c i)
  f:ℕ→LocalAmbient n→ℝ
  hf:∀i,ContDiff ℝ ∞ (f i)
  κ:ℕ→ℝ
  σ:ℕ→ℝ
  hκ:∀i,0<κ i
  hσ:∀i,0<σ i

namespace ProjectorVariableAbstractData
variable (Q:ProjectorVariableAbstractData n)
def area (i:ℕ):Measure V:=ENNReal.ofReal (Q.κ i)•surfaceMeasure (Q.M i)
theorem area_finite (i:ℕ):IsFiniteMeasure (Q.area i):=by
  letI:IsFiniteMeasure (surfaceMeasure (Q.M i)):=surfaceMeasure_finite (Q.hM i).1 (Q.hM i).2.2.2.1
  exact ⟨by unfold area;rw[Measure.smul_apply,smul_eq_mul];exact
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem area_ae_sphere (i:ℕ):∀ᵐ q∂Q.area i,q∈unitSphere n:=by
  have h:∀ᵐ q∂surfaceMeasure (Q.M i),q∈Q.M i:=ae_restrict_mem (Q.hM i).1.measurableSet
  exact Measure.ae_smul_measure (h.mono fun q hq=>(Q.hM i).2.2.1 q hq) _

def B (i:ℕ):ActualChamberExtension (Q.hM i) (Q.hc i) (Q.f i) (Q.hf i):=
  Classical.choice (exists_actualChamberExtension (Q.hM i) (Q.hc i) (Q.hf i))
def charge (i:ℕ):V→ℝ:=fun q=>Q.κ i*Q.f i q
theorem charge_smooth (i:ℕ):ContDiff ℝ ∞ (Q.charge i):=contDiff_const.mul (Q.hf i)
def p (i:ℕ):Lp V 2 (sphereVolume n):=
  sphereGradientVolume n (spherePoissonJet (Q.hM i) (surfaceL2 (Q.hM i) (Q.charge i) (Q.charge_smooth i).continuous))
def T (hn:0<n) (i:ℕ):Lp (CovariantTensor n) 2 (sphereVolume n):=
  actualCanonicalPoissonT (Q.hM i) (Q.hc i) hn (Q.charge i) (Q.charge_smooth i)

/-- Exactly the two bulk small-norm assumptions: the true L² regular Hessian
and the H^{-1} norm of the true volume gradient, over actual smooth tests. -/
def Small (hn:0<n):Prop:=
  ∃ a b:ℕ→ℝ,(∀i,0≤a i)∧(∀i,0≤b i)∧Tendsto a atTop (𝓝 0)∧Tendsto b atTop (𝓝 0)∧
    (∀i,‖Q.T hn i‖≤Real.sqrt (Q.σ i)*a i)∧
    (∀(i:ℕ)(Y:V→V)(hY:ContDiff ℝ ∞ Y),
      |⟪Q.p i,oneFormValueL2 n (oneFormJetL2 Y hY)⟫_ℝ|≤
        (Real.sqrt (Q.σ i)*b i)*‖oneFormJetL2 Y hY‖)

/-- The additional original centered intrinsic defect condition, only for
the projector-inserted estimate. -/
def Centered:Prop:=
  (∀i,∫ q,Q.f i q∂surfaceMeasure (Q.M i)=0)∧
  Tendsto (fun i=>centeredIntrinsicDefect (Q.M i) (Q.area i) ((n:ℝ)/2) (Q.f i)) atTop (𝓝 0)

theorem centered_vec (h:Q.Centered) (i:ℕ):
    (SmoothPhysicalTrace.mk (Q.f i) (Q.hf i)).vec (Q.hM i)∈centered (Q.hM i):=by
  rw [centered_iff]
  change ⟪surfaceL2 (Q.hM i) (Q.f i) (Q.hf i).continuous,surfaceOneL2 (Q.hM i)⟫_ℝ=0
  rw [surfaceOneL2,inner_surfaceL2,surfaceInner]
  simpa only [mul_one] using h.1 i

end ProjectorVariableAbstractData

/-- The true small dual constant is a consequence of the genuine canonical
Poisson weak divergence, not an assumption about the gradient-charge. -/
theorem abstract_projectorVariable_dual_small (Q:ProjectorVariableAbstractData n)(hn:0<n)(hSmall:Q.Small hn):
    ∃e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧
      ∀(i:ℕ)(Y:V→V)(hY:ContDiff ℝ ∞ Y),
        |∫ q,⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField Y q⟫_ℝ∂Q.area i|≤
          Real.sqrt (Q.σ i)*e i*‖oneFormJetL2 Y hY‖ := by
  obtain ⟨a,b,ha,hb,hA,hB,hT,hP⟩:=hSmall
  let e i:=a i+(n:ℝ)*b i
  refine ⟨e,fun i=>add_nonneg (ha i) (mul_nonneg (by positivity) (hb i)),?_,?_⟩
  · simpa only [e,mul_zero,add_zero] using hA.add (hB.const_mul (n:ℝ))
  intro i Y hY
  have h:=projectorAbstract_canonical_dual (Q.hM i) (Q.hc i) hn (Q.charge_smooth i)
    (hT i) (mul_nonneg (Real.sqrt_nonneg _) (hb i)) (hP i) hY
  change |⟪surfaceGradientL2 (Q.hM i) (fun q=>Q.κ i*Q.f i q) ((Q.charge_smooth i).of_le (by simp)),
    surfaceTangentFieldL2 (Q.hM i) Y hY⟫_ℝ|≤_ at h
  rw [surfaceGradientL2_mul (Q.hM i) ((Q.hf i).of_le (by simp)),real_inner_smul_left,
    inner_surfaceGradient_traceField (Q.hM i) (Q.hf i) hY] at h
  rw [ProjectorVariableAbstractData.area,integral_smul_measure,ENNReal.toReal_ofReal (Q.hκ i).le,smul_eq_mul]
  exact h.trans_eq (by dsimp [e];ring)

end YauGap.Rotation
