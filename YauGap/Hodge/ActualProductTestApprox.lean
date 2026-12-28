module

public import YauGap.Hodge.ActualProductTestOneForm
public import YauGap.Hodge.ActualProductTestL2
public import YauGap.Hodge.ActualProductTestScalarData

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))} {ι:Type*} [Fintype ι]

theorem actualProduct_form_bound (a b:ι→E (n+2)→ℝ) (x:E (n+2))
    (A B:ι→ℝ) (ha:∀i,‖a i x‖≤A i) (hb:∀i,‖gradient (radialExtension (b i)) x‖≤B i):
    ‖actualProductForm a b x‖≤∑i,A i*B i:=by
  unfold actualProductForm
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _=>?_ )
  rw[norm_smul]
  exact mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i))

theorem actualProduct_trace_bound (a b:ι→E (n+2)→ℝ) (x:E (n+2))
    (A B:ι→ℝ) (ha:∀i,‖a i x‖≤A i) (hb:∀i,‖intrinsicTraceGradient M (b i) x‖≤B i):
    ‖actualProductTrace M a b x‖≤∑i,A i*B i:=by
  unfold actualProductTrace
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _=>?_ )
  rw[norm_smul]
  exact mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i))

theorem actualProduct_component_bound (a b:ι→E (n+2)→ℝ) (x u v:E (n+2))
    (hu:‖u‖=1) (hv:‖v‖=1) (A B:ι→ℝ)
    (ha:∀i,‖gradient (radialExtension (a i)) x‖≤A i)
    (hb:∀i,‖gradient (radialExtension (b i)) x‖≤B i):
    |actualProductExteriorComponent a b u v x|≤2*∑i,A i*B i:=by
  unfold actualProductExteriorComponent
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw[mul_sum]
  refine sum_le_sum fun i _=>?_ 
  have h1:|⟪u,gradient (radialExtension (b i)) x⟫_ℝ|≤B i:=by
    exact (abs_real_inner_le_norm _ _).trans (by rw[hu,one_mul];exact hb i)
  have h2:|⟪gradient (radialExtension (a i)) x,v⟫_ℝ|≤A i:=by
    exact (abs_real_inner_le_norm _ _).trans (by rw[hv,mul_one];exact ha i)
  have h3:|⟪v,gradient (radialExtension (b i)) x⟫_ℝ|≤B i:=by
    exact (abs_real_inner_le_norm _ _).trans (by rw[hv,one_mul];exact hb i)
  have h4:|⟪gradient (radialExtension (a i)) x,u⟫_ℝ|≤A i:=by
    exact (abs_real_inner_le_norm _ _).trans (by rw[hu,mul_one];exact ha i)
  refine (abs_sub _ _).trans ?_
  rw[abs_mul,abs_mul]
  have hi:=mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hj:=mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
  nlinarith only[hi,hj]

theorem actualProduct_energy_bound (a b:ι→E (n+2)→ℝ) (x:E (n+2)) (A B:ι→ℝ)
    (ha:∀i,‖gradient (radialExtension (a i)) x‖≤A i)
    (hb:∀i,‖gradient (radialExtension (b i)) x‖≤B i):
    actualProductExteriorEnergy a b x≤(1/2:ℝ)*(n+2)^2*(2*∑i,A i*B i)^2:=by
  unfold actualProductExteriorEnergy
  rw[mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have he (i j:Fin (n+2)):actualProductExteriorComponent a b (coordinateVector i) (coordinateVector j) x ^2≤(2*∑i,A i*B i)^2:=by
    have hi:‖coordinateVector i‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i
    have hj:‖coordinateVector j‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one j
    have h:=actualProduct_component_bound a b x _ _ hi hj A B ha hb
    rw[←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  calc
    _≤∑i:Fin (n+2),∑j:Fin (n+2),(2*∑i,A i*B i)^2:=sum_le_sum (fun i _=>sum_le_sum (fun j _=>he i j))
    _= _:=by simp[sum_const,nsmul_eq_mul];ring

/-- Transfer the two genuinely geometric scalar approximation limits to
strong L² on the wall and the round sphere, retaining the exact exterior
product energy of the weak one-form. -/
theorem actualProduct_form_approx_data (hM:Hypersurface M)
    (a b:ι→E (n+2)→ℝ) (P:∀i,ActualProductScalarData M (a i)) (Q:∀i,ActualProductScalarData M (b i)):
    ∃ (V:ℕ→E (n+2)→E (n+2)) (hV:∀k,ContDiff ℝ ∞ (V k))
      (ζ:Lp (E (n+2)) 2 (sphereVolume n)) (η:Lp (E (n+2)) 2 (surfaceMeasure M)),
      (ζ:E (n+2)→E (n+2))=ᵐ[sphereVolume n] actualProductForm a b ∧
      (η:E (n+2)→E (n+2))=ᵐ[surfaceMeasure M] actualProductTrace M a b ∧
      Tendsto (fun k=>oneFormValueL2 n (oneFormJetL2 (V k) (hV k))) atTop (𝓝 ζ) ∧
      Tendsto (fun k=>surfaceTangentFieldL2 hM (V k) (hV k)) atTop (𝓝 η) ∧
      Tendsto (fun k=>∫x,exteriorEnergy (V k) x ∂sphereVolume n) atTop
        (𝓝 (∫x,actualProductExteriorEnergy a b x ∂sphereVolume n)):=by
  letI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let a' (k:ℕ) (i:ι):=(P i).u k
  let b' (k:ℕ) (i:ι):=(Q i).u k
  let V k:=actualProductSmoothRepresentative (a' k) (b' k)
  have hV (k:ℕ):ContDiff ℝ ∞ (V k):=actualProduct_representative_smooth (fun i=>(P i).smooth k) (fun i=>(Q i).smooth k)
  let U k:=oneFormValueL2 n (oneFormJetL2 (V k) (hV k))
  let T k:=surfaceTangentFieldL2 hM (V k) (hV k)
  let D:=∑i,(P i).B*(Q i).B
  have hS:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hW:∀ᵐ x∂surfaceMeasure M,x∈M:=ae_restrict_mem hM.1.measurableSet
  have hU (k:ℕ):(U k:E (n+2)→E (n+2))=ᵐ[sphereVolume n] actualProductForm (a' k) (b' k):=by
    filter_upwards[oneFormValueL2_smooth_ae (hV k),hS] with x hx hxS
    exact hx.trans (actualProduct_representative_value (fun i=>(Q i).smooth k) hxS)
  have hT (k:ℕ):(T k:E (n+2)→E (n+2))=ᵐ[surfaceMeasure M] actualProductTrace M (a' k) (b' k):=by
    filter_upwards[surfaceTangentFieldL2_ae hM _ (hV k),hW] with x hx hxM
    exact hx.trans (actualProduct_representative_trace hM (fun i=>(Q i).smooth k) hxM)
  have hUb (k:ℕ):∀ᵐ x∂sphereVolume n,‖U k x‖≤D:=by
    filter_upwards[hU k,hS] with x hx hxS
    rw[hx]
    exact actualProduct_form_bound _ _ x _ _ (fun i=>(P i).value_bound k x hxS) (fun i=>(Q i).radial_bound k x hxS)
  have hTb (k:ℕ):∀ᵐ x∂surfaceMeasure M,‖T k x‖≤D:=by
    filter_upwards[hT k,hW] with x hx hxM
    rw[hx]
    exact actualProduct_trace_bound _ _ x _ _ (fun i=>(P i).value_bound k x (hM.2.2.1 x hxM)) (fun i=>(Q i).trace_bound k x hxM)
  have hUl:∀ᵐ x∂sphereVolume n,Tendsto (fun k=>U k x) atTop (𝓝 (actualProductForm a b x)):=by
    filter_upwards[ae_all_iff.mpr hU,ae_all_iff.mpr (fun i=>(Q i).radial_limit),hS] with x hx hu hxS
    refine Tendsto.congr' (Eventually.of_forall fun k=>(hx k).symm) ?_
    unfold actualProductForm
    exact tendsto_finsetSum _ (fun i _=>((P i).value_limit x hxS).smul (hu i))
  have hTl:∀ᵐ x∂surfaceMeasure M,Tendsto (fun k=>T k x) atTop (𝓝 (actualProductTrace M a b x)):=by
    filter_upwards[ae_all_iff.mpr hT,ae_all_iff.mpr (fun i=>(Q i).trace_limit),hW] with x hx ht hxM
    refine Tendsto.congr' (Eventually.of_forall fun k=>(hx k).symm) ?_
    unfold actualProductTrace
    exact tendsto_finsetSum _ (fun i _=>((P i).value_limit x (hM.2.2.1 x hxM)).smul (ht i))
  obtain ⟨ζ,hζ,hζL⟩:=actualProduct_L2_of_uniform_ae U _ hUl hUb
  obtain ⟨η,hη,hηL⟩:=actualProduct_L2_of_uniform_ae T _ hTl hTb
  refine ⟨V,hV,ζ,η,hζ,hη,hζL,hηL,?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _:E (n+2)=>(1/2:ℝ)*(n+2)^2*(2*D)^2)
  · intro k
    have hCont:ContinuousOn (exteriorEnergy (V k)) (unitSphere n):=by
      intro x hx
      have hx0:x≠0:=by intro h;change ‖x‖=1 at hx;simp[h] at hx
      apply ContinuousAt.continuousWithinAt
      change ContinuousAt (fun y=>(1/2:ℝ)*∑i:Fin (n+2),∑j:Fin (n+2),
        (exteriorComponent (V k) (coordinateVector i) (coordinateVector j) y)^2) x
      refine continuousAt_const.mul (tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun j _=>?_ )
      exact (contDiffAt_exteriorComponent_one hx0 (hV k) (coordinateVector i) (coordinateVector j)).pow 2
    rw[unitSphere_eq_sphere] at hCont
    rw[sphereVolume_eq_hausdorff_restrict n]
    exact hCont.aestronglyMeasurable isClosed_sphere.measurableSet
  · exact integrable_const _
  · intro k
    filter_upwards[hS] with x hx
    rw[Real.norm_eq_abs,abs_of_nonneg (show 0≤exteriorEnergy (V k) x from alternatingNormSquared_nonneg _)]
    rw[actualProduct_representative_energy (fun i=>(P i).smooth k) (fun i=>(Q i).smooth k) hx]
    exact actualProduct_energy_bound _ _ x _ _ (fun i=>(P i).radial_bound k x hx) (fun i=>(Q i).radial_bound k x hx)
  · filter_upwards[ae_all_iff.mpr (fun i=>(P i).radial_limit),ae_all_iff.mpr (fun i=>(Q i).radial_limit),hS] with x hp hq hx
    refine Tendsto.congr' (Eventually.of_forall fun k=>(actualProduct_representative_energy
      (fun i=>(P i).smooth k) (fun i=>(Q i).smooth k) hx).symm) ?_
    unfold actualProductExteriorEnergy actualProductExteriorComponent
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun j _=>?_ )
    apply Tendsto.pow
    refine tendsto_finsetSum _ fun l _=>?_ 
    exact ((tendsto_const_nhds.inner (hq l)).mul ((hp l).inner tendsto_const_nhds)).sub
      ((tendsto_const_nhds.inner (hq l)).mul ((hp l).inner tendsto_const_nhds))

end YauGap.Hodge
