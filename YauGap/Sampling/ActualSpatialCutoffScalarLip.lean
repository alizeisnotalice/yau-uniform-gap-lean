module

public import YauGap.Sampling.ActualSpatialCutoffFamilyMass

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling

theorem actualSpatial_product_diff {a b c d:ℝ} (hb:0≤b∧b≤1) (hc:0≤c∧c≤1) :
    |a*b-c*d|≤|a-c|+|b-d|:=by
  calc
    _=|(a-c)*b+c*(b-d)|:=by congr 1;ring
    _≤|a-c| * |b|+|c| * |b-d|:=by simpa only [abs_mul] using abs_add_le ((a-c)*b) (c*(b-d))
    _≤_:=add_le_add (mul_le_of_le_one_right (abs_nonneg _) (by rw[abs_of_nonneg hb.1];exact hb.2))
      (mul_le_of_le_one_left (abs_nonneg _) (by rw[abs_of_nonneg hc.1];exact hc.2))

theorem actualSpatial_finset_product_diff {ι:Type*} (I:Finset ι) (f g:ι→ℝ)
    (hf:∀i,0≤f i∧f i≤1) (hg:∀i,0≤g i∧g i≤1):
    |(∏i∈I,f i)-(∏i∈I,g i)|≤∑i∈I,|f i-g i| := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi IH =>
    simp only [prod_insert hi,sum_insert hi]
    have hG:0≤∏i∈I,f i ∧ (∏i∈I,f i)≤1:=
      ⟨prod_nonneg (fun j _=>(hf j).1),prod_le_one₀ (fun j _=>(hf j).1) (fun j _=>(hf j).2)⟩
    exact (actualSpatial_product_diff hG (hg i)).trans (add_le_add le_rfl IH)

theorem actualSpatial_scalar_lip :
    ∃T S:ℝ,0<T∧0<S∧∀ (K δ a b V H Z V' H' Z' t t':ℝ) (j:ℤ),
      a<b→∀A≥0,
      (∀k,|actualSpatialScores K δ V' H' Z' k-actualSpatialScores K δ V H Z k|≤A)→
      |actualSpatialValueGate K δ a b V' H' Z'-actualSpatialValueGate K δ a b V H Z|≤4*T/(b-a)*A ∧
      |actualDyadicRho j t'-actualDyadicRho j t|≤S*|t'-t| ∧
      |actualDyadicWide j t'-actualDyadicWide j t|≤S*|t'-t|:=by
  obtain ⟨T,hT,hTL⟩:=actualSpatial_gate_uniform_lipschitz
  obtain ⟨S,hS,hSL⟩:=actualDyadic_deriv_uniform
  refine ⟨T,S,hT,hS,?_⟩
  intro K δ a b V H Z V' H' Z' t t' j hab A hA hScore
  have hG:∀x y:ℝ,|actualSpatialGate a b x-actualSpatialGate a b y|≤T/(b-a)*|x-y|:=by
    intro x y
    have H:=(hTL hab).dist_le_mul x y
    simpa only [Real.dist_eq,Real.coe_toNNReal _ (div_nonneg hT.le (sub_nonneg.mpr hab.le))] using H
  constructor
  · unfold actualSpatialValueGate
    exact (actualSpatial_finset_product_diff Finset.univ _ _
      (fun i=>actualSpatialGate_range _ _ _) (fun i=>actualSpatialGate_range _ _ _)).trans
        ((sum_le_sum (g:=fun _=>T/(b-a)*A) (fun k _=>(hG _ _).trans (mul_le_mul_of_nonneg_left (hScore k) (by positivity)))).trans_eq
          (by simp;ring))
  · have hR:LipschitzWith S.toNNReal (actualDyadicRho j):=
      lipschitzWith_of_nnNorm_deriv_le ((actualDyadicRho_smooth j).differentiable (by simp)) (fun x=>NNReal.coe_le_coe.mp (by
        rw[coe_nnNorm,Real.norm_eq_abs,Real.coe_toNNReal _ hS.le];exact (hSL j x).1))
    have hW:LipschitzWith S.toNNReal (actualDyadicWide j):=
      lipschitzWith_of_nnNorm_deriv_le ((actualDyadicWide_smooth j).differentiable (by simp)) (fun x=>NNReal.coe_le_coe.mp (by
        rw[coe_nnNorm,Real.norm_eq_abs,Real.coe_toNNReal _ hS.le];exact (hSL j x).2))
    exact ⟨by simpa only [Real.dist_eq,Real.coe_toNNReal _ hS.le] using hR.dist_le_mul t' t,
      by simpa only [Real.dist_eq,Real.coe_toNNReal _ hS.le] using hW.dist_le_mul t' t⟩

end YauGap.Sampling
