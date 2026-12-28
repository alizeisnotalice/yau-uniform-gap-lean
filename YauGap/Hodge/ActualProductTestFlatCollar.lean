module

public import YauGap.Hodge.ActualProductTestEuclidean
public import YauGap.Sampling.ActualSpatialCutoffClamp

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal Convolution
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation
variable {n:ℕ}
local instance : (volume:Measure (E n×ℝ)).IsAddHaarMeasure := by
  change ((volume:Measure (E n)).prod (volume:Measure ℝ)).IsAddHaarMeasure
  infer_instance

def actualProductBump (t:ℝ):ℝ:=Real.smoothTransition (1-t^2)

theorem actualProductBump_smooth:ContDiff ℝ ∞ actualProductBump:=by unfold actualProductBump;fun_prop
theorem actualProductBump_range (t:ℝ):0≤actualProductBump t∧actualProductBump t≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem actualProductBump_one : actualProductBump 0=1:=by unfold actualProductBump;simp
theorem actualProductBump_zero {t:ℝ} (ht:1≤|t|):actualProductBump t=0:=by
  unfold actualProductBump
  apply Real.smoothTransition.zero_of_nonpos
  have h:=pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) ht 2
  rw[sq_abs] at h
  nlinarith

theorem actualProductBump_lip:∃D:ℝ≥0,LipschitzWith D actualProductBump:=by
  have hc:HasCompactSupport actualProductBump:=by
    apply (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    exact ⟨by by_contra! h;exact hx (actualProductBump_zero (by rw[abs_of_neg (by linarith)];linarith)),
      by by_contra! h;exact hx (actualProductBump_zero (by rw[abs_of_pos (by linarith)];linarith))⟩
  exact ContDiff.lipschitzWith_of_hasCompactSupport hc actualProductBump_smooth (by simp)

def actualProductTraceMollify (f:E n×ℝ→ℝ) (k:ℕ) (x:E n):ℝ:=
  contactCutoffMollify volume 1 one_pos k (fun y=>f (y,0)) x

def actualProductVolumeMollify (f:E n×ℝ→ℝ) (k:ℕ) (p:E n×ℝ):ℝ:=
  contactCutoffMollify volume 1 one_pos k f p

def actualProductFlatBlend (f:E n×ℝ→ℝ) (k:ℕ) (p:E n×ℝ):ℝ:=
  let u:=actualProductVolumeMollify f k p
  let w:=actualProductTraceMollify f k p.1
  let b:=actualProductBump ((k+1)*p.2)
  u+b*(w-u)

theorem actualProduct_trace_lip {f:E n×ℝ→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f):
    LipschitzWith K (fun x:E n=>f (x,0)):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (hf.dist_le_mul (x,0) (y,0)).trans_eq (by rw[Prod.dist_eq];simp)

theorem actualProductFlatBlend_smooth {f:E n×ℝ→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) (k:ℕ):
    ContDiff ℝ ∞ (actualProductFlatBlend f k) := by
  unfold actualProductFlatBlend actualProductTraceMollify actualProductVolumeMollify
  have hG:=contactCutoffMollify_smooth (μ:=(volume:Measure (E n×ℝ))) one_pos k hf.continuous
  have hT:=contactCutoffMollify_smooth (μ:=(volume:Measure (E n))) one_pos k (actualProduct_trace_lip hf).continuous
  exact hG.add ((actualProductBump_smooth.comp (show ContDiff ℝ ∞ (fun p:E n×ℝ=>((k:ℝ)+1)*p.2) by fun_prop)).mul ((hT.comp contDiff_fst).sub hG))

theorem actualProductFlatBlend_trace (f:E n×ℝ→ℝ) (k:ℕ) (x:E n):
    actualProductFlatBlend f k (x,0)=actualProductTraceMollify f k x:=by
  unfold actualProductFlatBlend
  simp only [mul_zero,actualProductBump_one,one_mul]
  ring

/-- Simultaneous volume and hyperplane smoothing in true collar
coordinates. A thin transverse correction changes the full-dimensional
mollification into the independent tangential mollification on the
interface, with a single uniform Lipschitz bound. -/
theorem actualProductFlatBlend_uniform {f:E n×ℝ→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f):
    ∃C:ℝ≥0,
      (∀k,LipschitzWith C (actualProductFlatBlend f k))∧
      (∀k p,|actualProductFlatBlend f k p-f p|≤2*(K:ℝ)/(k+1))∧
      (∀ᵐ p∂(volume:Measure (E n×ℝ)),Tendsto
        (fun k=>fderiv ℝ (actualProductFlatBlend f k) p) atTop (𝓝 (fderiv ℝ f p)))∧
      (∀ᵐ x∂(volume:Measure (E n)),Tendsto
        (fun k=>fderiv ℝ (fun y=>actualProductFlatBlend f k (y,0)) x) atTop
          (𝓝 (fderiv ℝ (fun y=>f (y,0)) x))) := by
  obtain ⟨D,hD⟩:=actualProductBump_lip
  let C:ℝ≥0:=3*K+3*D*K
  have hfT:=actualProduct_trace_lip hf
  have hgLip (k:ℕ):LipschitzWith K (actualProductVolumeMollify f k):=
    actualProduct_mollify_Lip (μ:=volume) one_pos k hf
  have hwLip (k:ℕ):LipschitzWith K (fun p:E n×ℝ=>actualProductTraceMollify f k p.1):=by
    have h:=actualProduct_mollify_Lip (μ:=(volume:Measure (E n))) one_pos k hfT
    exact (h.comp LipschitzWith.prod_fst).weaken (by simp)
  have hgu (k:ℕ) (p:E n×ℝ):|actualProductVolumeMollify f k p-f p|≤(K:ℝ)/(k+1):=by
    simpa only [actualProductVolumeMollify,mul_one_div] using actualProduct_mollify_uniform_general (μ:=volume) one_pos k hf p
  have hwu (k:ℕ) (p:E n×ℝ):|actualProductTraceMollify f k p.1-f (p.1,0)|≤(K:ℝ)/(k+1):=by
    simpa only [actualProductTraceMollify,mul_one_div] using actualProduct_mollify_uniform_general (μ:=(volume:Measure (E n))) one_pos k hfT p.1
  have hNear (k:ℕ) (p:E n×ℝ)(hp:actualProductBump ((k+1)*p.2)≠0): |p.2|≤1/(k+1):=by
    have hn:|(k+1:ℝ)*p.2|<1:=lt_of_not_ge (fun h=>hp (actualProductBump_zero h))
    rw[abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤k+1)] at hn
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hfNear (p:E n×ℝ):|f (p.1,0)-f p|≤(K:ℝ)*|p.2|:=by
    have h:=hf.dist_le_mul (p.1,0) p
    rw[Real.dist_eq,Prod.dist_eq,dist_self,Real.dist_eq,zero_sub,abs_neg,max_eq_right (abs_nonneg _)] at h
    exact h
  have hDiff (k:ℕ) (p:E n×ℝ) (hp:actualProductBump ((k+1)*p.2)≠0):
      |actualProductTraceMollify f k p.1-actualProductVolumeMollify f k p|≤3*(K:ℝ)/(k+1):=by
    have hh:=abs_sub_le (actualProductTraceMollify f k p.1) (f (p.1,0)) (actualProductVolumeMollify f k p)
    have hh':=abs_sub_le (f (p.1,0)) (f p) (actualProductVolumeMollify f k p)
    have h:=mul_le_mul_of_nonneg_left (hNear k p hp) (K.coe_nonneg)
    rw[abs_sub_comm (f p)] at hh'
    rw[mul_one_div] at h
    exact hh.trans ((add_le_add (hwu k p) (hh'.trans (add_le_add ((hfNear p).trans h) (hgu k p)))).trans_eq (by ring))
  have hbLip (k:ℕ) (p z:E n×ℝ):
      |actualProductBump ((k+1)*p.2)-actualProductBump ((k+1)*z.2)|≤(D:ℝ)*(k+1)*dist p z:=by
    have h:=hD.dist_le_mul ((k+1:ℝ)*p.2) ((k+1:ℝ)*z.2)
    rw[Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤k+1)] at h
    rw[mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by rw[←Real.dist_eq,Prod.dist_eq];exact le_max_right _ _) (by positivity)) D.coe_nonneg)
  have hL (k:ℕ) (p z:E n×ℝ) (hp:actualProductBump ((k+1)*p.2)≠0):
      |actualProductFlatBlend f k p-actualProductFlatBlend f k z|≤(C:ℝ)*dist p z:=by
    let u:=actualProductVolumeMollify f k
    let w:=fun p:E n×ℝ=>actualProductTraceMollify f k p.1
    let b:=fun p:E n×ℝ=>actualProductBump ((k+1)*p.2)
    have hU:= (hgLip k).dist_le_mul p z
    have hW:= (hwLip k).dist_le_mul p z
    rw[Real.dist_eq] at hU hW
    have hDiff': |w p-u p|≤3*(K:ℝ)/(k+1):=hDiff k p hp
    have hsub:|w p-u p-(w z-u z)|≤2*(K:ℝ)*dist p z:=by
      rw[show w p-u p-(w z-u z)=(w p-w z)-(u p-u z) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have hterm1:|(b p-b z)*(w p-u p)|≤3*(D:ℝ)*(K:ℝ)*dist p z:=by
      rw[abs_mul]
      exact (mul_le_mul (hbLip k p z) hDiff' (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
    have hterm2:|b z*(w p-u p-(w z-u z))|≤2*(K:ℝ)*dist p z:=by
      rw[abs_mul,abs_of_nonneg (actualProductBump_range _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (actualProductBump_range _).2).trans hsub
    change |u p+b p*(w p-u p)-(u z+b z*(w z-u z))|≤_
    rw[show u p+b p*(w p-u p)-(u z+b z*(w z-u z))=(u p-u z)+((b p-b z)*(w p-u p)+b z*(w p-u p-(w z-u z))) by ring]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
    change _≤((C:ℝ))*dist p z
    dsimp [C]
    push_cast
    linarith [hU,hterm1,hterm2]
  refine ⟨C,?_,?_,?_,?_⟩
  · intro k
    apply LipschitzWith.of_dist_le_mul
    intro p z
    rw[Real.dist_eq]
    by_cases hp:actualProductBump ((k+1)*p.2)≠0
    · exact hL k p z hp
    · by_cases hz:actualProductBump ((k+1)*z.2)≠0
      · rw[abs_sub_comm,dist_comm];exact hL k z p hz
      · push Not at hp hz
        unfold actualProductFlatBlend
        simp only[hp,hz,zero_mul,add_zero]
        have hh:=(hgLip k).dist_le_mul p z
        rw[Real.dist_eq] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C];push_cast;linarith [K.coe_nonneg,mul_nonneg (D.coe_nonneg) K.coe_nonneg]) dist_nonneg)
  · intro k p
    unfold actualProductFlatBlend
    by_cases hp:actualProductBump ((k+1)*p.2)=0
    · simp only[hp,zero_mul,add_zero];exact (hgu k p).trans (div_le_div_of_nonneg_right (by nlinarith [K.coe_nonneg]) (by positivity))
    · let u:=actualProductVolumeMollify f k p
      let w:=actualProductTraceMollify f k p.1
      let b:=actualProductBump ((k+1)*p.2)
      have h1:|w-f p|≤2*(K:ℝ)/(k+1):=by
        have h:=mul_le_mul_of_nonneg_left (hNear k p hp) K.coe_nonneg
        rw[mul_one_div] at h
        exact (abs_sub_le w (f (p.1,0)) (f p)).trans ((add_le_add (hwu k p) ((hfNear p).trans h)).trans_eq (by ring))
      have hb:=actualProductBump_range ((k+1)*p.2)
      change |u+b*(w-u)-f p|≤_
      rw[show u+b*(w-u)-f p=(1-b)*(u-f p)+b*(w-f p) by ring]
      refine (abs_add_le _ _).trans ?_
      rw[abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2),abs_of_nonneg hb.1]
      have h2:|u-f p|≤2*(K:ℝ)/(k+1):=(hgu k p).trans (div_le_div_of_nonneg_right (by nlinarith [K.coe_nonneg]) (by positivity))
      exact (add_le_add (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hb.2))
        (mul_le_mul_of_nonneg_left h1 hb.1)).trans_eq (by ring)
  · have hAE:∀ᵐ p∂(volume:Measure (E n×ℝ)),p.2≠0:=by
      change ∀ᵐ p∂(volume:Measure (E n)).prod (volume:Measure ℝ),p.2≠0
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).2
        (Eventually.of_forall (fun _=>ae_iff.mpr (by simp)))
    filter_upwards[hAE,actualProduct_mollify_derivative_ae (μ:=(volume:Measure (E n×ℝ))) one_pos hf] with p hp hDer
    have hsmall:∀ᶠ k:ℕ in atTop,1/((k:ℝ)+1) < |p.2| / 2:=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const (half_pos (abs_pos.mpr hp))
    refine hDer.congr' (hsmall.mono fun k hk=>?_ )
    apply EventuallyEq.fderiv_eq
    have hN : {z:E n×ℝ | |p.2| / 2 < |z.2|}∈𝓝 p :=
      (isOpen_lt continuous_const (continuous_snd.abs)).mem_nhds (by
        change |p.2| / 2 < |p.2|
        linarith [abs_pos.mpr hp])
    filter_upwards[hN] with z hz
    have hZ:1≤|((k:ℝ)+1)*z.2|:=by
      rw[abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤k+1)]
      have hh:1/((k:ℝ)+1)≤|z.2|:=hk.le.trans (show |p.2| / 2 < |z.2| from hz).le
      nlinarith [(div_le_iff₀ (by positivity : (0:ℝ)<k+1)).mp hh]
    unfold actualProductFlatBlend actualProductVolumeMollify
    simp only[actualProductBump_zero hZ,zero_mul,add_zero]
  · have hh:=actualProduct_mollify_derivative_ae (μ:=(volume:Measure (E n))) one_pos hfT
    filter_upwards[hh] with x hx
    have he (k:ℕ):(fun y=>actualProductFlatBlend f k (y,0))=actualProductTraceMollify f k:=funext (actualProductFlatBlend_trace f k)
    simp_rw[he]
    exact hx

end YauGap.Hodge
