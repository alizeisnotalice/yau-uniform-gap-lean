module
public import YauGap.Rotation.RootWedgeSchur

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace YauGap.Rotation

variable {X:Type*}[MeasurableSpace X]

theorem angularScale_shell_scalar (η:Measure X) (K W Θ E:X→ℝ≥0∞)
    (hK:Measurable K)(hW:Measurable W)(hT:Measurable Θ)(hE:Measurable E)
    (B D:ℝ≥0∞) (hRow:(∫⁻ x,K x*W x∂η)≤B)
    (hDom:∀x,K x*W x*Θ x≤D*E x):
    (∫⁻ x,K x*W x*(Θ x)^(1/2:ℝ)∂η)^2≤B*(D*(∫⁻ x,E x∂η)) :=by
  have hs(x:X):((Θ x)^(1/2:ℝ))^2=Θ x:=by
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one]
  have hS:Measurable (fun x=>(Θ x)^(1/2:ℝ)):=ENNReal.continuous_rpow_const.measurable.comp hT
  have h:=root_wedge_weighted_sq η (fun x=>K x*W x) (fun x=>(Θ x)^(1/2:ℝ))
    (hK.mul hW) hS
  simp_rw [hs] at h
  refine h.trans (mul_le_mul' hRow ?_)
  rw [←lintegral_const_mul _ hE]
  exact lintegral_mono hDom


theorem angularScale_shell_scalar_double (η:Measure X)[SFinite η] (K W Θ E:X→X→ℝ≥0∞)
    (hK:Measurable (uncurry K))(hW:Measurable (uncurry W))(hT:Measurable (uncurry Θ))(hE:Measurable (uncurry E))
    (B D:ℝ≥0∞) (hRow:∀y,(∫⁻ x,K y x*W y x∂η)≤B)
    (hDom:∀y x,K y x*W y x*Θ y x≤D*E y x):
    (∫⁻ y,(∫⁻ x,K y x*W y x*(Θ y x)^(1/2:ℝ)∂η)^2∂η)≤B*D*(∫⁻ y,∫⁻ x,E y x∂η∂η):=by
  have hPt(y:X):(∫⁻ x,K y x*W y x*(Θ y x)^(1/2:ℝ)∂η)^2≤B*(D*(∫⁻ x,E y x∂η)):=by
    have hR:Measurable (fun x:X=>(y,x)):=measurable_const.prodMk measurable_id
    exact angularScale_shell_scalar η (K y) (W y) (Θ y) (E y) (hK.comp hR) (hW.comp hR)
      (hT.comp hR) (hE.comp hR) B D (hRow y) (hDom y)
  calc
    _≤∫⁻ y,B*(D*(∫⁻ x,E y x∂η))∂η:=lintegral_mono hPt
    _=_:=by
      simp_rw [←mul_assoc]
      exact lintegral_const_mul _ hE.lintegral_prod_right'

end YauGap.Rotation
