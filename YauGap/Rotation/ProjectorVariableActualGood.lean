module

public import YauGap.Rotation.ProjectorVariableActualMean

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Spectral

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual retained-patch scalar variation is bounded by the true full
matrix variance and the squared smoothing supremum budget. -/
theorem projectorVariable_actual_good_budget {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) (μ:Measure V) [IsFiniteMeasure μ]
    {ι:Type*} {β:ι→Type*} (I:Finset ι) (G:∀i,Finset (β i))
    (S:∀i,β i→Set V) (χ:∀i,β i→V→ℝ) (Z:ι→V→V) (d:V→V)
    (a b:Fin (n+2)) (r:ι→ℝ) (supSq:∀i,β i→ℝ)
    {η σ C E:ℝ} (hη:0≤η) (hσ:0≤σ) (hC:0≤C) (hr:∀i∈I,0<r i)
    (hS:∀i∈I,∀j∈G i,MeasurableSet (S i j))
    (hχ:∀i∈I,∀j∈G i,Measurable (χ i j))
    (hRange:∀i∈I,∀j∈G i,∀q,χ i j q∈Icc (0:ℝ) 1)
    (hSupp:∀i∈I,∀j∈G i,∀q∉S i j,χ i j q=0)
    (hd:MemLp d 2 μ) (hZ:∀i∈I,MemLp (Z i) 2 μ)
    (hSup:∀i∈I,∀j∈G i,0≤supSq i j)
    (hZb:∀i∈I,∀j∈G i,∀q∈S i j,‖Z i q‖^2≤supSq i j)
    (hVariance:∀i∈I,∀j∈G i,projectorVariance (μ.restrict (S i j)) (projectorVariableMatrix M c)
      ≤η*(σ/r i)*(r i)^n)
    (hSupSum:∀i∈I,(r i)^(n+1)*∑ j∈G i,supSq i j≤C*(r i)^2)
    (hEnergy:∑ i∈I,∑ j∈G i,∫ q in S i j,‖d q‖^2∂μ≤E) :
    let p q:=projectorVariableMatrix M c q (a,b)
    let m i j:=projectorMean (μ.restrict (S i j)) (projectorVariableMatrix M c) (a,b)
    ∑ i∈I,(∫ q,projectorVariationField (G i) (χ i) (m i) p q*⟪d q,Z i q⟫_ℝ∂μ)^2
      ≤E*(C*η*σ) := by
  intro p m
  let pMat:=projectorVariableMatrix M c
  let ν i j:=μ.restrict (S i j)
  let V' (i:ι) (j:β i):V→V:=d
  let Y' i j (q:V):=χ i j q•Z i q
  let e i j (q:V):=p q-m i j
  have hpMat:=projectorVariableMatrix_memLp hM hc μ
  let L:=EuclideanSpace.proj (𝕜:=ℝ) (a,b)
  have hp:MemLp p 2 μ:=L.comp_memLp' hpMat
  have he (i:ι) (j:β i):MemLp (e i j) 2 μ:=hp.sub (memLp_const _)
  have hY (i:ι) (hi:i∈I) (j:β i) (hj:j∈G i):MemLp (Y' i j) 2 μ:=by
    have hmeas: AEStronglyMeasurable (Y' i j) μ:=(hχ i hi j hj).aestronglyMeasurable.smul (hZ i hi).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hmeas).2
    apply ((hZ i hi).integrable_norm_pow (by decide)).mono' (hmeas.norm.pow 2)
    filter_upwards [] with q
    change ‖‖Y' i j q‖^2‖≤‖Z i q‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _),show ‖Y' i j q‖=|χ i j q| *‖Z i q‖ from norm_smul _ _,abs_of_nonneg (hRange i hi j hj q).1]
    exact pow_le_pow_left₀ (mul_nonneg (hRange i hi j hj q).1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (hRange i hi j hj q).2) 2
  have hVar (i:ι) (hi:i∈I) (j:β i) (hj:j∈G i):
      (∫ q,‖e i j q‖^2∂ν i j)≤η*(σ/r i)*(r i)^n:=by
    have hMat:=hpMat.mono_measure (Measure.restrict_le_self : ν i j≤μ)
    have h:=projectorVariance_matrix_entry_le (ν i j) hMat a b
    rw [projectorVariance,←projectorMean_matrix_entry (ν i j) (hMat.integrable (by norm_num)) a b] at h
    exact h.trans (hVariance i hi j hj)
  have hPair i (hi:i∈I) j (hj:j∈G i):Integrable (fun q=>e i j q*⟪d q,Y' i j q⟫_ℝ) μ:=by
    have hE:∀ᵐ q∂μ,|e i j q|≤2:=by
      filter_upwards [] with q
      exact (abs_sub (p q) (m i j)).trans (by
        have hP:|p q|≤1:=(PiLp.norm_apply_le (pMat q) (a,b)).trans (projectorVariableMatrix_bound hM hc q)
        have hm:=projectorVariable_actual_mean_entry hM hc (ν i j) a b
        linarith only [hP,hm])
    exact projector_bounded_pairing_integrable hd (hY i hi j hj) (he i j).aestronglyMeasurable hE
  have hZSup i (hi:i∈I) j (hj:j∈G i):∀ᵐ q∂ν i j,‖Y' i j q‖^2≤supSq i j:=by
    filter_upwards [ae_restrict_mem (hS i hi j hj)] with q hq
    rw [show ‖Y' i j q‖=|χ i j q| *‖Z i q‖ from norm_smul _ _,abs_of_nonneg (hRange i hi j hj q).1]
    exact (pow_le_pow_left₀ (mul_nonneg (hRange i hi j hj q).1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (hRange i hi j hj q).2) 2).trans (hZb i hi j hj q hq)
  have h:=projector_goodPatch_pairing_budget n I G ν V' Y' e r supSq hη hσ hC hr
    (fun _ _ _ _=>hd.mono_measure Measure.restrict_le_self)
    (fun i _ j _=>(he i j).mono_measure Measure.restrict_le_self)
    (fun i hi j hj=>((hY i hi j hj).mono_measure Measure.restrict_le_self).aestronglyMeasurable)
    hSup hZSup hVar hSupSum hEnergy
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have hEq : (fun q=>projectorVariationField (G i) (χ i) (m i) p q*⟪d q,Z i q⟫_ℝ)=
      fun q=>∑ j∈G i,e i j q*⟪d q,Y' i j q⟫_ℝ:=by
    funext q
    unfold projectorVariationField
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j hj
    dsimp [Y',e]
    rw [real_inner_smul_right];ring
  rw [hEq,integral_finsetSum _ (hPair i hi)]
  apply Finset.sum_congr rfl
  intro j hj
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq=>by
    dsimp [V',Y'];rw [hSupp i hi j hj q hq,zero_smul,inner_zero_right,mul_zero])

end YauGap.Rotation
