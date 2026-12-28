module

public import YauGap.Sampling.ActualSpatialCutoffRadialEnergy
public import YauGap.Normalization.ExceptionalBandPair

@[expose] public noncomputable section
open Filter Function MeasureTheory Finset Set
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Normalization
variable {n:ℕ} {M:Set (E (n+2))}

theorem actualSpatialGate_deriv_uniform :
    ∃D:ℝ,0<D∧∀{a b:ℝ},a<b→∀s:ℝ,|deriv (actualSpatialGate a b) s|≤D/(b-a) := by
  obtain ⟨D,hD,hST⟩:=YauGap.Limit.smoothTransition_global_derivative
  refine ⟨D,hD,?_⟩
  intro a b hab s
  have hLin : HasDerivAt (fun z:ℝ=>(b-z)/(b-a)) (-(1/(b-a))) s:=by
    have H:=((hasDerivAt_const s b).sub (hasDerivAt_id s)).div_const (b-a)
    simpa only [Pi.sub_apply,id_eq,zero_sub,neg_div] using H
  have hd:=((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp)
    ((b-s)/(b-a))).hasDerivAt.comp s hLin
  have he : deriv (actualSpatialGate a b) s=deriv Real.smoothTransition ((b-s)/(b-a))*(-(1/(b-a))):=hd.deriv
  rw [he,abs_mul,abs_neg,abs_of_pos (one_div_pos.mpr (sub_pos.mpr hab))]
  exact (mul_le_mul_of_nonneg_right (hST _) (by positivity)).trans_eq (by ring)

theorem actualSpatial_surfaceGradient_affine {f:E (n+2)→ℝ} {x:E (n+2)}
    (hf:DifferentiableAt ℝ f x) (a b:ℝ):
    surfaceGradient M (fun y=>a*f y+b) x=a•surfaceGradient M f x:=by
  have hd : fderiv ℝ (fun y=>a*f y+b) x=a•fderiv ℝ f x:=
    (hf.hasFDerivAt.const_mul a |>.add_const b).fderiv
  unfold surfaceGradient gradient
  rw [hd,map_smul,map_smul]

theorem actualSpatial_surfaceGradient_prod (I:Finset (Fin 4)) (f:Fin 4→E (n+2)→ℝ)
    (hs:∀i∈I,ContDiff ℝ ∞ (f i)) (hRange:∀i∈I,∀x,0≤f i x∧f i x≤1) (x:E (n+2)) :
    ‖surfaceGradient M (fun y=>∏i∈I,f i y) x‖≤∑i∈I,‖surfaceGradient M (f i) x‖ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have he : (fun y:E (n+2)=>∏i∈(∅:Finset (Fin 4)),f i y)=(fun _=>1):=by funext y;simp
    rw [he]
    simp [surfaceGradient,gradient]
  | @insert j I hj IH =>
    have hprod : ContDiff ℝ ∞ (fun y=>∏i∈I,f i y):=
      contDiff_prod (fun i hi=>hs i (mem_insert_of_mem hi))
    have hjd:DifferentiableAt ℝ (f j) x:=(hs j (mem_insert_self _ _)).differentiable (by simp) _
    have hId:DifferentiableAt ℝ (fun y=>∏i∈I,f i y) x:=hprod.differentiable (by simp) _
    have hRj:=hRange j (mem_insert_self _ _) x
    have hRI : 0≤∏i∈I,f i x∧(∏i∈I,f i x)≤1:=
      ⟨prod_nonneg (fun i hi=>(hRange i (mem_insert_of_mem hi) x).1),
        prod_le_one₀ (fun i hi=>(hRange i (mem_insert_of_mem hi) x).1)
          (fun i hi=>(hRange i (mem_insert_of_mem hi) x).2)⟩
    simp only [prod_insert hj,sum_insert hj]
    rw [exceptional_surfaceGradient_mul hjd hId]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hRj.1,abs_of_nonneg hRI.1]
    have hI:=IH (fun i hi=>hs i (mem_insert_of_mem hi)) (fun i hi=>hRange i (mem_insert_of_mem hi))
    calc
      _≤‖surfaceGradient M (fun y=>∏i∈I,f i y) x‖+‖surfaceGradient M (f j) x‖:=
        add_le_add (mul_le_of_le_one_left (norm_nonneg _) hRj.2) (mul_le_of_le_one_left (norm_nonneg _) hRI.2)
      _≤_:=by linarith

theorem actualSpatialValueGate_smooth (K δ a b:ℝ) (f h z:E (n+2)→ℝ)
    (hf:ContDiff ℝ ∞ f) (hh:ContDiff ℝ ∞ h) (hz:ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun x=>actualSpatialValueGate K δ a b (f x) (h x) (z x)) := by
  unfold actualSpatialValueGate
  apply contDiff_prod
  intro j hj
  apply (actualSpatialGate_smooth a b).comp
  fin_cases j
  · change ContDiff ℝ ∞ (fun x=>2*(3/4-f x));fun_prop
  · change ContDiff ℝ ∞ (fun x=>(4/7)*(f x-9/4));fun_prop
  · change ContDiff ℝ ∞ (fun x=>(h x/K-1)/3);fun_prop
  · change ContDiff ℝ ∞ (fun x=>2*(z x-(1-δ))/δ);fun_prop

theorem actualSpatialValueGate_grad_bound {K δ a b:ℝ} (hK:0<K) (hδ:0<δ) (hab:a<b):
    ∃C:ℝ,0<C ∧ ∀ (M:Set (E (n+2))) (f h z:E (n+2)→ℝ)
      (hf:ContDiff ℝ ∞ f) (hh:ContDiff ℝ ∞ h) (hz:ContDiff ℝ ∞ z) (x:E (n+2)),
      let G:=fun x=>actualSpatialValueGate K δ a b (f x) (h x) (z x)
      ‖surfaceGradient M G x‖^2≤C*(‖surfaceGradient M f x‖^2+
        ‖surfaceGradient M h x‖^2+‖surfaceGradient M z x‖^2) := by
  obtain ⟨D,hD,hG⟩:=actualSpatialGate_deriv_uniform
  let A:=D/(b-a)
  let C₀:=A*(2+4/7+1/(3*K)+2/δ)
  have hA:0<A:=div_pos hD (sub_pos.mpr hab)
  have hC₀:0<C₀:=by dsimp [C₀];positivity
  refine ⟨3*C₀^2,by positivity,?_⟩
  intro M f h z hf hh hz x
  dsimp only
  let s (j:Fin 4) (x:E (n+2)):=actualSpatialScores K δ (f x) (h x) (z x) j
  have hs (j:Fin 4):ContDiff ℝ ∞ (s j):=by
    fin_cases j
    · change ContDiff ℝ ∞ (fun x=>2*(3/4-f x));fun_prop
    · change ContDiff ℝ ∞ (fun x=>(4/7)*(f x-9/4));fun_prop
    · change ContDiff ℝ ∞ (fun x=>(h x/K-1)/3);fun_prop
    · change ContDiff ℝ ∞ (fun x=>2*(z x-(1-δ))/δ);fun_prop
  let g (j:Fin 4):=actualSpatialGate a b ∘s j
  have hg (j:Fin 4):ContDiff ℝ ∞ (g j):=(actualSpatialGate_smooth a b).comp (hs j)
  have hNorm (j:Fin 4):‖surfaceGradient M (g j) x‖≤A*‖surfaceGradient M (s j) x‖:=by
    rw [show g j=actualSpatialGate a b∘s j from rfl,
      surfaceGradient_scalar_comp ((hs j).differentiable (by simp) x) ((actualSpatialGate_smooth a b).differentiable (by simp) _).hasDerivAt,
      norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hG hab _) (norm_nonneg _)
  have h₀:‖surfaceGradient M (s 0) x‖=2*‖surfaceGradient M f x‖:=by
    have he:s 0=(fun y=>-2*f y+3/2):=by funext y;dsimp [s,actualSpatialScores];ring
    rw [he,actualSpatial_surfaceGradient_affine (hf.differentiable (by simp) x),norm_smul,Real.norm_eq_abs]
    norm_num
  have h₁:‖surfaceGradient M (s 1) x‖=(4/7)*‖surfaceGradient M f x‖:=by
    have he:s 1=(fun y=>(4/7)*f y-9/7):=by funext y;dsimp [s,actualSpatialScores];ring
    rw [he,show (fun y:E (n+2)=>(4/7)*f y-9/7)=(fun y=>(4/7)*f y+(-9/7)) from by funext y;ring,
      actualSpatial_surfaceGradient_affine (hf.differentiable (by simp) x),norm_smul,Real.norm_eq_abs]
    norm_num
  have h₂:‖surfaceGradient M (s 2) x‖=(1/(3*K))*‖surfaceGradient M h x‖:=by
    have he:s 2=(fun y=>(1/(3*K))*h y-1/3):=by funext y;dsimp [s,actualSpatialScores];field_simp [hK.ne']
    rw [he,show (fun y:E (n+2)=>(1/(3*K))*h y-1/3)=(fun y=>(1/(3*K))*h y+(-1/3)) from by funext y;ring,
      actualSpatial_surfaceGradient_affine (hh.differentiable (by simp) x),norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h₃:‖surfaceGradient M (s 3) x‖=(2/δ)*‖surfaceGradient M z x‖:=by
    have he:s 3=(fun y=>(2/δ)*z y-2*(1-δ)/δ):=by funext y;dsimp [s,actualSpatialScores];ring
    rw [he,show (fun y:E (n+2)=>(2/δ)*z y-2*(1-δ)/δ)=(fun y=>(2/δ)*z y+(-(2*(1-δ)/δ))) from by funext y;ring,
      actualSpatial_surfaceGradient_affine (hz.differentiable (by simp) x),norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hProd :=actualSpatial_surfaceGradient_prod (M:=M) Finset.univ g (fun j _=>hg j)
    (fun j _ y=>actualSpatialGate_range a b (s j y)) x
  have hSum:(∑j:Fin 4,‖surfaceGradient M (g j) x‖)≤
      C₀*(‖surfaceGradient M f x‖+‖surfaceGradient M h x‖+‖surfaceGradient M z x‖):=by
    calc
      _≤∑j:Fin 4,A*‖surfaceGradient M (s j) x‖:=sum_le_sum (fun j _=>hNorm j)
      _=A*(2*‖surfaceGradient M f x‖+(4/7)*‖surfaceGradient M f x‖+(1/(3*K))*‖surfaceGradient M h x‖+(2/δ)*‖surfaceGradient M z x‖):=by
        rw [←mul_sum,Fin.sum_univ_four,h₀,h₁,h₂,h₃]
      _≤_:=by
        dsimp [C₀]
        have hN1:=norm_nonneg (surfaceGradient M f x)
        have hN2:=norm_nonneg (surfaceGradient M h x)
        have hN3:=norm_nonneg (surfaceGradient M z x)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hA.le
        nlinarith [mul_nonneg (show 0≤1/(3*K) by positivity) hN1,
          mul_nonneg (show 0≤2/δ by positivity) hN1,
          mul_nonneg (show 0≤1/(3*K) by positivity) hN3,
          mul_nonneg (show 0≤2/δ by positivity) hN2]
  have hC : ‖surfaceGradient M (fun y=>actualSpatialValueGate K δ a b (f y) (h y) (z y)) x‖≤
    C₀*(‖surfaceGradient M f x‖+‖surfaceGradient M h x‖+‖surfaceGradient M z x‖):=hProd.trans hSum
  refine (pow_le_pow_left₀ (norm_nonneg _) hC 2).trans ?_
  rw [mul_pow]
  have h3 : (‖surfaceGradient M f x‖+‖surfaceGradient M h x‖+‖surfaceGradient M z x‖)^2≤
      3*(‖surfaceGradient M f x‖^2+‖surfaceGradient M h x‖^2+‖surfaceGradient M z x‖^2):=by
    nlinarith [sq_nonneg (‖surfaceGradient M f x‖-‖surfaceGradient M h x‖),
    sq_nonneg (‖surfaceGradient M f x‖-‖surfaceGradient M z x‖),
    sq_nonneg (‖surfaceGradient M h x‖-‖surfaceGradient M z x‖)]
  exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg C₀)).trans_eq (by ring)

end YauGap.Sampling
