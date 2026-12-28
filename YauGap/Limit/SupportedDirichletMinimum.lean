module

public import YauGap.Limit.SupportedDirichletGraph

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function ContinuousLinearMap
namespace YauGap.Limit
open Resolvent Harmonic Regularity

variable {n:ℕ}{M:Set (E (n+2))}

/-- Genuine bounded coercive bilinear form for the zero-extension
Dirichlet problem (Λ−Δ)v=Λ on the selected open sublevel. -/
def supportedDirichletForm (hM:Hypersurface M)(O:Set (E (n+2)))(Λ:ℝ):
    supportedGraph hM O→L[ℝ] supportedGraph hM O→L[ℝ]ℝ:=
  Λ • variationForm (fstL M) (supportedGraph hM O) +
    variationForm (WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)) (supportedGraph hM O)

theorem supportedDirichletForm_apply (hM:Hypersurface M)(O:Set (E (n+2)))(Λ:ℝ)
    (p q:supportedGraph hM O):
    supportedDirichletForm hM O Λ p q=
      Λ*⟪p.val.fst,q.val.fst⟫_ℝ+⟪p.val.snd,q.val.snd⟫_ℝ:=rfl

theorem supportedDirichletForm_coercive (hM:Hypersurface M)(O:Set (E (n+2)))
    {Λ:ℝ}(hΛ:1≤Λ):IsCoercive (supportedDirichletForm hM O Λ):=by
  refine ⟨1,zero_lt_one,?_⟩
  intro p
  rw[supportedDirichletForm_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    one_mul,←pow_two]
  change ‖p.val‖^2≤_
  rw[WithLp.prod_norm_sq_eq_of_L2]
  nlinarith[mul_nonneg (sub_nonneg.mpr hΛ) (sq_nonneg ‖p.val.fst‖)]

/-- The true weak solution exists in the closed actual supported graph,
and minimizes the paper's quadratic functional for every competitor. -/
theorem exists_supported_Dirichlet_minimum (hM:Hypersurface M)
    {O:Set (E (n+2))}(hO:MeasurableSet O){Λ:ℝ}(hΛ:1≤Λ):
    ∃p:supportedGraph hM O,
      (∀q:supportedGraph hM O,
        Λ*⟪p.val.fst,q.val.fst⟫_ℝ+⟪p.val.snd,q.val.snd⟫_ℝ=
          Λ*⟪surfaceIndicator hM O hO,q.val.fst⟫_ℝ)∧
      (∀q:supportedGraph hM O,
        ‖surfaceIndicator hM O hO-p.val.fst‖^2+Λ⁻¹*‖p.val.snd‖^2≤
          ‖surfaceIndicator hM O hO-q.val.fst‖^2+Λ⁻¹*‖q.val.snd‖^2):=by
  let I:=surfaceIndicator hM O hO
  let F:supportedGraph hM O→L[ℝ]ℝ:=Λ • (innerSL ℝ I).comp
      ((fstL M).comp (supportedGraph hM O).subtypeL)
  let B:=supportedDirichletForm hM O Λ
  have hB:IsCoercive B:=supportedDirichletForm_coercive hM O hΛ
  let p:=B.inverse F
  have hE:F=B p:=(invertible_of_coercive hB).inverse_apply_eq.mp rfl
  have hw (q:supportedGraph hM O):
      Λ*⟪p.val.fst,q.val.fst⟫_ℝ+⟪p.val.snd,q.val.snd⟫_ℝ=Λ*⟪I,q.val.fst⟫_ℝ:=
    (congrArg (fun T:supportedGraph hM O→L[ℝ]ℝ=>T q) hE).symm
  refine ⟨p,hw,?_⟩
  intro q
  have hW:=hw (q-p)
  change Λ*⟪p.val.fst,q.val.fst-p.val.fst⟫_ℝ+
    ⟪p.val.snd,q.val.snd-p.val.snd⟫_ℝ=Λ*⟪I,q.val.fst-p.val.fst⟫_ℝ at hW
  simp only[inner_sub_right,real_inner_self_eq_norm_sq] at hW
  have hΛ0:0<Λ:=lt_of_lt_of_le zero_lt_one hΛ
  have hW':⟪p.val.snd,q.val.snd⟫_ℝ-‖p.val.snd‖^2=
      Λ*(⟪I,q.val.fst⟫_ℝ-⟪I,p.val.fst⟫_ℝ-⟪p.val.fst,q.val.fst⟫_ℝ+‖p.val.fst‖^2):=by linarith
  have hC:Λ⁻¹*(⟪p.val.snd,q.val.snd⟫_ℝ-‖p.val.snd‖^2)=
      ⟪I,q.val.fst⟫_ℝ-⟪I,p.val.fst⟫_ℝ-⟪p.val.fst,q.val.fst⟫_ℝ+‖p.val.fst‖^2:=by
    rw[hW',←mul_assoc,inv_mul_cancel₀ hΛ0.ne',one_mul]
  have hIne:0≤‖q.val.fst-p.val.fst‖^2+Λ⁻¹*‖q.val.snd-p.val.snd‖^2:=
    add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hΛ0.le) (sq_nonneg _))
  have hIne':‖I-p.val.fst‖^2+Λ⁻¹*‖p.val.snd‖^2≤‖I-q.val.fst‖^2+Λ⁻¹*‖q.val.snd‖^2:=by
    rw[norm_sub_sq_real,norm_sub_sq_real,real_inner_comm p.val.fst q.val.fst,
      real_inner_comm p.val.snd q.val.snd] at hIne
    rw[norm_sub_sq_real,norm_sub_sq_real]
    nlinarith only[hIne,hC]
  exact hIne'

end YauGap.Limit
