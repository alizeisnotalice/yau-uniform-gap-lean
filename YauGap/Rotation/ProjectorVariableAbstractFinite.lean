module
public import YauGap.Rotation.ProjectorVariableActualFinite

public import YauGap.Rotation.ProjectorVariableActualDual
public import YauGap.Rotation.ProjectorVariableActualJet

public import YauGap.Rotation.ProjectorVariableAbstractData

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem abstract_projectorVariable_finite_dual (Q:ProjectorVariableAbstractData n) (hn:0<n) (hSmall:Q.Small hn)
    {ι:Type*} (I:ℕ→Finset ι) (Y:ℕ→ι→V→V)
    (hY:∀i j,ContDiff ℝ ∞ (Y i j)) (S:ℕ→ι→Set V) (N:ℕ)
    (hS:∀i j,j∈I i→tsupport (Y i j)⊆S i j)
    (hN:∀i q,q∈unitSphere n→((I i).filter fun j=>q∈S i j).card≤N)
    {K:ℝ} (hK:0≤K) (hBound:∀i j,j∈I i→‖oneFormJetL2 (Y i j) (hY i j)‖^2≤K) :

    Tendsto (fun i=>(∑ j∈I i,(∫ q,⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (Y i j) q⟫_ℝ ∂Q.area i)^2)/Q.σ i) atTop (𝓝 0) := by
  obtain ⟨e,he0,he,hDual⟩:=abstract_projectorVariable_dual_small Q hn hSmall

  apply squeeze_zero (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (Q.hσ i).le)
    (g:=fun i=>(e i)^2*(N:ℝ)*K) ?_
    (by simpa only [zero_pow (by decide:2≠0),zero_mul] using ((he.pow 2).mul_const (N:ℝ)).mul_const K)
  intro i
  have hh:=projectorVariable_finite_duality (Q.hM i) (κ:=Q.κ i)
    (d:=Real.sqrt (Q.σ i)*e i) (mul_nonneg (Real.sqrt_nonneg _) (he0 i)) (Q.hf i)
    (hDual i) (I i) (Y i) (hY i) (S i) N (hS i) (hN i) hK (hBound i)
  rw [mul_pow,Real.sq_sqrt (Q.hσ i).le] at hh
  apply (div_le_iff₀ (Q.hσ i)).2
  exact hh.trans_eq (by ring)


end YauGap.Rotation
