module
public import YauGap.Hodge.ActualProductTestWedgeChargeBudget
public import YauGap.Spectral.SelectedLiteralBands

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

/-- Actual fixed-profile-list Schur source bound for the literal
selected charges and their intrinsic Lipschitz gradients. -/
theorem actualProduct_selected_charge_energy {J:Type*}[Fintype J]
    (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hcap1:cap≤1)
    (hLc:0<Lc)(hε:0<ε)(hΛ:0≤Λ)(hB:0≤B)
    (φ:J→ℝ→ℝ)(hφ:∀m,ContDiff ℝ ∞ (φ m))(hList:∀s,∑m,(φ m s)^2≤1)
    {D:ℝ}(hD:0≤D)(hDeriv:∀m u,|deriv (φ m) u|≤D):
    ∃W>0,∀ᶠ i in atTop,
      let Q:=P.filtered hn
      let g(j:ℤ)(m:J)(y:V):ℝ:=T.F.chi i j y*φ m (Q.f i y)
      (∀j∈T.F.I i,∀m,Integrable (fun x=>(|g j m x|+‖intrinsicTraceGradient (Q.M i) (g j m) x‖)^2) (Q.area i))∧
      (∑j∈T.F.I i,∑m,∫x,(|g j m x|+‖intrinsicTraceGradient (Q.M i) (g j m) x‖)^2∂Q.area i)≤W:=by
  obtain ⟨A,E₀,hA,hE₀,hAE⟩:=increment_actual_selected_profile_budget T hn2 ha hK hδ hcap hε hLc hΛ hB
  obtain ⟨b,Cp,hb,hCp,hLip⟩:=actualSpatial_family_physicalLip hn2 hK hδ ha hC hLc hε
  obtain ⟨Wf,hWf,hBandGrad⟩:=selectedF_intrinsic_bands P hn
  obtain ⟨Wm,hWm,hMass⟩:=T.F.actualSpatial_family_mass hK hδ hB hLc
  let W:=1+2*A+4*E₀+16*D^2*(Fintype.card J:ℝ)*Wf
  have hW:0<W:=by dsimp[W];positivity
  refine ⟨W,hW,?_⟩
  filter_upwards[hAE (univ:Finset J) φ (fun m=>(hφ m).continuous) hList,hMass,eventually_ge_atTop G.N] with i hLead hMassi hi
  intro Q g
  let μ:=Q.area i
  letI:IsFiniteMeasure μ:=Q.area_finite i
  let Cχ(j:ℤ):ℝ≥0:=(Cp/T.F.r i j).toNNReal
  have hχ(j:ℤ)(hj:j∈T.F.I i):LipschitzOnWith (Cχ j) (T.F.chi i j) (unitSphere n):=by
    have hr:0<T.F.r i j:=(T.F.scale i j hj).1
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw[Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
    exact (hLip hcap hcap1 P G T.F T.lower_Ddist T.upper_Ddist i hi j hj).1 y hy x hx |>.1
  have hVal(m:J)(u:ℝ):|φ m u|≤1:=by
    have hSq:φ m u^2≤1:=(single_le_sum (fun k _=>sq_nonneg (φ k u)) (mem_univ m)).trans (hList u)
    rw[←sq_abs] at hSq
    nlinarith [abs_nonneg (φ m u)]
  let X(j:ℤ)(m:J)(x:V):V:=φ m (Q.f i x)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) x
  let Y(j:ℤ)(m:J)(x:V):V:=(T.F.chi i j x*deriv (φ m) (Q.f i x))•surfaceGradient (Q.M i) (Q.f i) x
  have hFixed(j:ℤ)(hj:j∈T.F.I i)(m:J):=
    actualProduct_charge_energy_fixed (Q.hM i) (Q.hc i) (hχ j hj) (T.F.chi_measurable i j hLc)
      (T.F.chi_range i j) (Q.hf i) (hφ m) (hVal m) hD (hDeriv m) (ENNReal.ofReal (Q.κ i)) ENNReal.ofReal_ne_top
  refine ⟨fun j hj m=>(hFixed j hj m).1,?_⟩
  let w(x:V):ℝ:=‖surfaceGradient (Q.M i) (Q.f i) x‖^2
  let S: Set V:={x|Q.f i x∈Icc (1/4:ℝ) 4}
  have hS:MeasurableSet S:=measurableSet_Icc.preimage (Q.hf i).continuous.measurable
  have hF:MemLp (surfaceGradient (Q.M i) (Q.f i)) 2 μ:=((memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top)
  have hw:Integrable w μ:=hF.integrable_norm_pow (by decide)
  have hχw(j:ℤ):Integrable (fun x=>(T.F.chi i j x)^2*w x) μ:=hw.mono'
    ((T.F.chi_measurable i j hLc).pow_const 2 |>.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (ae_of_all _ fun x=>by
      rw[Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (T.F.chi_range i j x).1 (T.F.chi_range i j x).2))
  have hWall:∀ᵐ x∂μ,x∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
  have hWsum:∑j∈T.F.I i,∫x,(T.F.chi i j x)^2*w x∂μ≤4*Wf:=by
    have hPt:∀ᵐ x∂μ,∑j∈T.F.I i,(T.F.chi i j x)^2*w x≤(4:ℝ)*S.indicator w x:=by
      filter_upwards[hWall] with x hx
      by_cases hxs:x∈S
      · rw[indicator_of_mem hxs]
        let J₀:=(T.F.I i).filter (fun j=>T.F.chi i j x≠0)
        have hzero(j:ℤ)(hj:j∈T.F.I i)(hnj:j∉J₀):(T.F.chi i j x)^2*w x=0:=by
          have h0:T.F.chi i j x=0:=by by_contra h;exact hnj (mem_filter.mpr ⟨hj,h⟩)
          simp[h0]
        rw[←sum_subset (filter_subset _ _) hzero]
        calc
          _≤∑j∈J₀,w x:=sum_le_sum fun j _=>mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (T.F.chi_range i j x).1 (T.F.chi_range i j x).2)
          _=(J₀.card:ℝ)*w x:=by simp[nsmul_eq_mul]
          _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast (T.F.actualSpatial_family_overlap i x).2) (sq_nonneg _)
      · rw[indicator_of_notMem hxs,mul_zero]
        have hzero(j:ℤ)(hj:j∈T.F.I i):T.F.chi i j x=0:=by
          by_contra h
          have hh:=hMassi.2 j hj x hx h
          exact hxs ⟨hh.1.le,hh.2.le⟩
        have hz:(∑j∈T.F.I i,(T.F.chi i j x)^2*w x)=0:=by
          refine (sum_congr rfl (g:=fun _=>(0:ℝ)) fun j hj=>by rw[hzero j hj,zero_pow (by norm_num),zero_mul]).trans (by simp)
        rw[hz]
    have hI:Integrable (fun x=>(4:ℝ)*S.indicator w x) μ:=(hw.indicator hS).const_mul 4
    have hsum:=integral_mono_ae (integrable_finsetSum _ fun j _=>hχw j) hI hPt
    change (∫x,∑j∈T.F.I i,(T.F.chi i j x)^2*w x∂μ)≤_ at hsum
    rw[integral_finsetSum _ (fun j _=>hχw j),integral_const_mul,integral_indicator hS] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (hBandGrad i).2 (by norm_num))
  have hThird(j:ℤ)(m:J):(∫x,‖Y j m x‖^2∂μ)≤D^2*(∫x,(T.F.chi i j x)^2*w x∂μ):=by
    have hMeas:AEStronglyMeasurable (Y j m) μ:=((T.F.chi_measurable i j hLc).mul ((measurable_deriv (φ m)).comp (Q.hf i).continuous.measurable)).aestronglyMeasurable.smul hF.aestronglyMeasurable
    have hPt(x:V):‖Y j m x‖^2≤D^2*((T.F.chi i j x)^2*w x):=by
      dsimp[Y,w]
      rw[norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
      have hSq:deriv (φ m) (Q.f i x)^2≤D^2:=by rw[←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hDeriv m _) 2
      nlinarith [mul_le_mul_of_nonneg_right hSq (show 0≤(T.F.chi i j x)^2*‖surfaceGradient (Q.M i) (Q.f i) x‖^2 by positivity)]
    have hI:Integrable (fun x=>‖Y j m x‖^2) μ:=((hχw j).const_mul (D^2)).mono'
      (hMeas.norm.aemeasurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (sq_nonneg _)];exact hPt x)
    exact (integral_mono hI ((hχw j).const_mul _) hPt).trans_eq (integral_const_mul _ _)
  have hThirdSum:∑j∈T.F.I i,∑m:J,∫x,‖Y j m x‖^2∂μ≤4*D^2*(Fintype.card J:ℝ)*Wf:=by
    calc
      _≤∑j∈T.F.I i,∑m:J,D^2*(∫x,(T.F.chi i j x)^2*w x∂μ):=sum_le_sum fun j _=>sum_le_sum fun m _=>hThird j m
      _=(Fintype.card J:ℝ)*D^2*(∑j∈T.F.I i,∫x,(T.F.chi i j x)^2*w x∂μ):=by simp only[sum_const,nsmul_eq_mul,card_univ,←mul_assoc,←mul_sum]
      _≤_:= (mul_le_mul_of_nonneg_left hWsum (by positivity)).trans_eq (by ring)
  calc
    _≤∑j∈T.F.I i,∑m:J, (2*(∫x,(g j m x)^2∂μ)+4*(∫x,‖X j m x‖^2∂μ)+4*(∫x,‖Y j m x‖^2∂μ)):=
      sum_le_sum fun j hj=>sum_le_sum fun m _=>(hFixed j hj m).2
    _=2*(∑j∈T.F.I i,∑m:J,∫x,(g j m x)^2∂μ)+4*(∑j∈T.F.I i,∑m:J,∫x,‖X j m x‖^2∂μ)+4*(∑j∈T.F.I i,∑m:J,∫x,‖Y j m x‖^2∂μ):=by
      simp_rw[Finset.sum_add_distrib,←Finset.mul_sum]
    _≤2*A+4*E₀+4*(4*D^2*(Fintype.card J:ℝ)*Wf):=add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hLead.1 (by norm_num)) (mul_le_mul_of_nonneg_left hLead.2 (by norm_num)))
      (mul_le_mul_of_nonneg_left hThirdSum (by norm_num))
    _≤W:=by dsimp[W];linarith

end YauGap.Hodge
