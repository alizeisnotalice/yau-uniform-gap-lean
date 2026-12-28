module
public import YauGap.Limit.ActualSamplingFrameFamily
public import YauGap.Rotation.ProfileTangentialDualFramePatch

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ

set_option maxHeartbeats 3000000

/-- Removed mean budget directly on the selected physical frame.
Only its genuinely available restricted local upper density is used,
at a fixed small fraction of the radius. -/
theorem actualSamplingFrame_mean_uniform
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    {μ:Measure G₀}{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w):
    ∃B:ℝ,0≤B∧∀ (b:ℝ)(hb:0<b)(hbb:b≤D.b₀)
      (J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
      (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
      (hSq:∀u,∑m∈J,φ m u^2≤1),
      ∀ᶠ i in atTop,(D.family b hb hbb J φ hφ hSq).meanBound i≤B*b^2:=by
  obtain ⟨d,g,R,B₀,F₀,A₀,hd,hdSmall,hg,hR,hB₀,hF₀,hA₀,hMeas,hLip,hClosure,hOverlap,hSupp,hSep,hGrowth,
    hAone,hχzero,hE,hGrad⟩:=profileFrame_patch T
  obtain ⟨A,hA,hMass⟩:=T.F.actualSpatial_family_mass T.Kpos T.δpos T.Bnonneg T.Lcpos
  obtain ⟨C₀,hC₀,hComp⟩:=increment_physical_compensation n
  let γ:=min (g/12) (1/8:ℝ)
  have hγ:0<γ:=lt_min (by positivity) (by norm_num)
  have hγg:6*γ≤g/2:=by dsimp [γ];nlinarith only [min_le_left (g/12) (1/8:ℝ)]
  have hγ8:γ≤1/8:=min_le_right _ _
  have hW:0<W:=roundVolume_mass_pos n
  let B:ℝ:=(n:ℝ)*D.C/W*C₀*R/γ*A
  have hB:0≤B:=by
    dsimp [B]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) D.Cpos.le) hW.le) hC₀.le) hR.le) hγ.le) hA.le
  refine ⟨B,hB,?_⟩
  intro b hb hbb J φ hφ hSq
  let F:=D.family b hb hbb J φ hφ hSq
  filter_upwards [hMass] with i hMi
  let m:=F.Q.area i
  letI:IsFiniteMeasure m:=F.Q.area_finite i
  have hσ:0<F.Q.σ i:=F.Q.hσ i
  have hOne(j:F.Index i):
      (F.b*F.r i j.1)^2*(∫x,|F.charge i j x|∂m)^2≤
        C₀*R/γ*F.b^2*F.Q.σ i*(∫x,(F.charge i j x)^2∂m):=by
    let r:=F.r i j.1
    let U:=profileFrameU T i j.1
    let m':=m.restrict U
    letI:IsFiniteMeasure m':=by dsimp [m'];infer_instance
    have hr:0<r:=(F.hr i j.1 j.1.property).1
    have hr1:r≤1:=(T.F.scale i j.1 j.1.property).2
    have hG:MemLp (F.charge i j) 2 m:=(memLp_const (1:ℝ)).mono' (F.charge_measurable i j).aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (F.charge_range i j x).1];exact (F.charge_range i j x).2)
    let g₀:V→ℝ:=(unitSphere n).indicator (fun x=>|F.charge i j x|)
    have hG₀:MemLp g₀ 2 m':=((hG.mono_measure Measure.restrict_le_self).abs.indicator
      (isCompact_unitSphere n).measurableSet.nullMeasurableSet)
    have hmg:∀ᵐ x∂m',x∈unitSphere n:=ae_mono Measure.restrict_le_self (F.Q.area_ae_sphere i)
    have he:g₀=ᵐ[m']fun x=>|F.charge i j x|:=hmg.mono fun x hx=>indicator_of_mem hx _
    have hGrowth'(q:V)(_ :q∈unitSphere n)(s:ℝ)(hs:0<s)(hsl:s≤6*(γ*r)):
        m' (ball q s)≤ENNReal.ofReal ((R*F.Q.σ i/r)*s^n):=by
      have hsle:s≤g*r/2:=hsl.trans (by nlinarith only [mul_le_mul_of_nonneg_right hγg hr.le])
      exact (hGrowth i j.1 j.1.property q s hs hsle).1
    have hRγ:γ*r≤1/8:=(mul_le_of_le_one_right hγ.le hr1).trans hγ8
    have h:=hComp m' (unitSphere n) (isCompact_unitSphere n).measurableSet subset_rfl
      (γ*r) (R*F.Q.σ i/r) (mul_pos hγ hr) hRγ (by positivity) hGrowth'
      g₀ hG₀ (fun x hx=>indicator_of_notMem hx _)
    have hU(x:V)(hx:x∉U):F.charge i j x=0:=by
      change T.F.chi i j.1 x*φ j.2 (F.Q.f i x)=0
      rw [hSupp i j.1 x hx,zero_mul]
    have hInt:(∫x,g₀ x∂m')=∫x,|F.charge i j x|∂m:=
      (integral_congr_ae he).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx=>by rw [hU x hx,abs_zero]))
    have hInt₂:(∫x,(g₀ x)^2∂m')=∫x,(F.charge i j x)^2∂m:=by
      calc
        _=∫x,(F.charge i j x)^2∂m':=integral_congr_ae (he.mono fun x hx=>by rw [hx,sq_abs])
        _=_:=setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by rw [hU x hx];norm_num)
    rw [hInt,hInt₂] at h
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg (F.b*r))).trans_eq ?_
    field_simp
    <;> ring
  have hSum:=sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (F.Index i)))=>hOne j)
  let c:ℝ:=(n:ℝ)*F.C/(W*F.Q.σ i)
  have hc:0≤c:=div_nonneg (mul_nonneg (Nat.cast_nonneg _) F.hC) (mul_nonneg hW.le hσ.le)
  have hMean:F.meanBound i=c*(∑j:F.Index i,(F.b*F.r i j.1)^2*(∫x,|F.charge i j x|∂m)^2):=by
    unfold ActualSamplingFixedFamily.meanBound
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [c]
    ring
  rw [hMean]
  refine (mul_le_mul_of_nonneg_left hSum hc).trans ?_
  have hSq':(∑j:F.Index i,∫x,(F.charge i j x)^2∂m)≤A:=(F.charge_square_mass i).trans hMi.1
  calc
    _=c*(C₀*R/γ*F.b^2*F.Q.σ i)*(∑j:F.Index i,∫x,(F.charge i j x)^2∂m):=by simp_rw [Finset.mul_sum];apply sum_congr rfl;intro j _;ring
    _≤c*(C₀*R/γ*F.b^2*F.Q.σ i)*A:=mul_le_mul_of_nonneg_left hSq' (by positivity)
    _=B*b^2:=by
      change ((n:ℝ)*D.C/(W*F.Q.σ i))*(C₀*R/γ*b^2*F.Q.σ i)*A=
        ((n:ℝ)*D.C/W*C₀*R/γ*A)*b^2
      field_simp [hσ.ne',hW.ne',hγ.ne']
      <;> ring

end YauGap.Limit
