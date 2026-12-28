module

public import YauGap.Sampling.LocalRadialCancellationScalar

/-! # Actual uniform sharp-annulus radial cancellation, V5 §4.2 -/

@[expose] public noncomputable section

namespace YauGap.Sampling

open Filter Set Function MeasureTheory Metric Geometry
open scoped ENNReal InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n+2))}

def localCancellationAnnulus (p:E (n+2)) (e b:ℝ) : Set (E (n+2)) :=
  {y | e<dist y p ∧ dist y p<b}

def localCancellationSharpKernel (n:ℕ) (p:E (n+2)) (e b:ℝ) (y:E (n+2)) : E (n+2) :=
  (localCancellationAnnulus p e b).indicator (fun y=> (dist y p)^(-(n:ℝ)-1) • (y-p)) y

def localCancellationSharpScalar (n:ℕ) (p h:E (n+2)) (e b:ℝ) (y:E (n+2)) : ℝ :=
  (localCancellationAnnulus p e b).indicator (fun y=> (dist y p)^(-(n:ℝ)-1) * radialChordLinear p h y) y

theorem measurable_localCancellationAnnulus (p:E (n+2)) (e b:ℝ) :
    MeasurableSet (localCancellationAnnulus p e b) :=
  (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
    (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)

theorem localCancellationSharpKernel_integrable (μ:Measure (E (n+2))) [IsFiniteMeasure μ]
    (p:E (n+2)) {e b:ℝ} (he:0<e) :
    Integrable (localCancellationSharpKernel n p e b) μ := by
  have hPow : Measurable (fun y:E (n+2) => (dist y p)^(-(n:ℝ)-1)) := by
    have H : (fun y:E (n+2)=>(dist y p)^(-(n:ℝ)-1)) =
        fun y => ((dist y p)^(n+1))⁻¹ := by
      funext y
      rw [show -(n:ℝ)-1= -((n+1:ℕ):ℝ) by push_cast;ring,Real.rpow_neg dist_nonneg,Real.rpow_natCast]
    rw [H]
    exact ((measurable_id.dist measurable_const).pow_const _).inv
  have hm : Measurable (localCancellationSharpKernel n p e b) :=
    (hPow.smul (measurable_id.sub measurable_const)).indicator (measurable_localCancellationAnnulus p e b)
  apply Integrable.of_bound hm.aestronglyMeasurable (e^(-(n:ℝ)))
  filter_upwards [] with y
  classical
  by_cases H : y∈localCancellationAnnulus p e b
  · rw [localCancellationSharpKernel,indicator_of_mem H,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg dist_nonneg _),←dist_eq_norm]
    have hρ : 0<dist y p := he.trans H.1
    calc
      _ = dist y p ^ (-(n:ℝ)-1) * (dist y p)^(1:ℝ) := by rw [Real.rpow_one]
      _ = dist y p ^ (-(n:ℝ)) := by rw [←Real.rpow_add hρ]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos he H.1.le (neg_nonpos.mpr (Nat.cast_nonneg _))
  · rw [localCancellationSharpKernel,indicator_of_notMem H,norm_zero]
    exact Real.rpow_nonneg he.le _

theorem localCancellationSharpScalar_eq_inner (p h:E (n+2)) (e b:ℝ) (y:E (n+2)) :
    localCancellationSharpScalar n p h e b y=⟪h,localCancellationSharpKernel n p e b y⟫_ℝ := by
  classical
  by_cases H : y∈localCancellationAnnulus p e b
  · rw [localCancellationSharpScalar,localCancellationSharpKernel,indicator_of_mem H,
      indicator_of_mem H,real_inner_smul_right,radialChordLinear]
  · rw [localCancellationSharpScalar,localCancellationSharpKernel,indicator_of_notMem H,
      indicator_of_notMem H,inner_zero_right]

/-- The sharp/cutoff difference has support only in the two endpoint
shells, including their possible common endpoints. -/
theorem localCancellationSharp_difference_pointwise (p h y:E (n+2)) (hh:‖h‖=1)
    {e b:ℝ} (he:0<e) (hb:0<b) :
    |localCancellationSharpScalar n p h e b y -
      radialPowerWeight e b ((-(n:ℝ)-1)/2) p y*radialChordLinear p h y|≤
      (closedBall p e).indicator (fun _=>2^n/e^n) y+
      (closedBall p b).indicator (fun _=>2^n/b^n) y := by
  classical
  let ρ := dist y p
  let q := volumeSquaredChord p y
  let χ := localCancellationCutoff e b q
  let I : ℝ := if e<ρ ∧ ρ<b then 1 else 0
  let F := radialChordLinear p h y
  have hq : q=ρ^2 := by change ‖y-p‖^2=(dist y p)^2; rw [dist_eq_norm]
  have hχ := localCancellationCutoff_range e b q
  have hI : I∈Icc (0:ℝ) 1 := by dsimp [I]; split <;> simp
  have hEq : localCancellationSharpScalar n p h e b y=I*ρ^(-(n:ℝ)-1)*F := by
    by_cases H : e<ρ ∧ ρ<b
    · rw [localCancellationSharpScalar,indicator_of_mem (show y∈localCancellationAnnulus p e b from H)]
      simp [I,H,ρ,F]
    · rw [localCancellationSharpScalar,indicator_of_notMem (show y∉localCancellationAnnulus p e b from H)]
      simp [I,H]
  have hW : radialPowerWeight e b ((-(n:ℝ)-1)/2) p y = χ*ρ^(-(n:ℝ)-1) := by
    change χ*q^((-(n:ℝ)-1)/2)=_
    rw [show q^((-(n:ℝ)-1)/2)=ρ^(2*((-(n:ℝ)-1)/2)) from localCancellation_rpow_squared p y _]
    congr 2
    ring
  have hDiff : |localCancellationSharpScalar n p h e b y -
      radialPowerWeight e b ((-(n:ℝ)-1)/2) p y*radialChordLinear p h y| =
      |I-χ| * ρ^(-(n:ℝ)-1)*|F| := by
    rw [hEq,hW,show I*ρ^(-(n:ℝ)-1)*F-χ*ρ^(-(n:ℝ)-1)*F =
      (I-χ)*ρ^(-(n:ℝ)-1)*F by ring,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  rw [hDiff]
  have hBound : |I-χ|≤1 := abs_le.mpr ⟨by linarith only [hI.1,hχ.2],by linarith only [hI.2,hχ.1]⟩
  have hF : |F|≤ρ := radialChordLinear_abs_le p h hh y
  have hZero : 0≤ (closedBall p e).indicator (fun _=>2^n/e^n) y+
      (closedBall p b).indicator (fun _=>2^n/b^n) y :=
    add_nonneg (indicator_nonneg (fun _ _=>by positivity) _) (indicator_nonneg (fun _ _=>by positivity) _)
  have hShell (s:ℝ) (hs:0<s) (hlo:s/2≤ρ) (hhi:ρ≤s) :
      |I-χ| * ρ^(-(n:ℝ)-1)*|F|≤(closedBall p s).indicator (fun _=>2^n/s^n) y := by
    have hρ : 0<ρ := (half_pos hs).trans_le hlo
    rw [indicator_of_mem (mem_closedBall.mpr hhi)]
    calc
      _ ≤ 1*ρ^(-(n:ℝ)-1)*ρ := by gcongr
      _ = ρ^(-(n:ℝ)) := by
        rw [one_mul]
        calc
          _ = ρ^(-(n:ℝ)-1)*ρ^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hρ]; congr 1; ring
      _ ≤ (s/2)^(-(n:ℝ)) := Real.rpow_le_rpow_of_nonpos (half_pos hs) hlo (neg_nonpos.mpr (Nat.cast_nonneg _))
      _ = _ := by rw [Real.rpow_neg (half_pos hs).le,Real.rpow_natCast,div_pow]; field_simp
  by_cases He : ρ∈Icc (e/2) e
  · exact (hShell e he He.1 He.2).trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _=>by positivity) _))
  by_cases Hb : ρ∈Icc (b/2) b
  · exact (hShell b hb Hb.1 Hb.2).trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _=>by positivity) _))
  have hχI : I=χ := by
    by_cases h₁ : ρ<e/2
    · have hq' : q≤e^2/4 := by
        rw [hq]
        nlinarith only [mul_nonneg (sub_nonneg.mpr h₁.le) (show 0≤e/2+ρ by positivity)]
      have hχ0 : χ=0 := localCancellationCutoff_zero he hb (Or.inl hq')
      have h₀ : ¬(e<ρ ∧ ρ<b) := by intro H; linarith only [h₁,H.1,he]
      simp [I,h₀,hχ0]
    by_cases h₂ : b<ρ
    · have hq' : b^2≤q := by rw [hq]; exact pow_le_pow_left₀ hb.le h₂.le _
      have hχ0 : χ=0 := localCancellationCutoff_zero he hb (Or.inr hq')
      have h₀ : ¬(e<ρ ∧ ρ<b) := fun H=>not_lt_of_ge h₂.le H.2
      simp [I,h₀,hχ0]
    · have h₃ : e<ρ := lt_of_not_ge (fun H=>He ⟨le_of_not_gt h₁,H⟩)
      have h₄ : ρ<b/2 := lt_of_not_ge (fun H=>Hb ⟨H,le_of_not_gt h₂⟩)
      have hq' : e^2≤q ∧ q≤b^2/4 := by
        rw [hq]
        constructor
        · exact pow_le_pow_left₀ he.le h₃.le _
        · nlinarith only [mul_nonneg (sub_nonneg.mpr h₄.le) (show 0≤b/2+ρ by positivity)]
      have hχ1 : χ=1 := localCancellationCutoff_one he hb hq'
      have H : e<ρ ∧ ρ<b := ⟨h₃,h₄.trans (half_lt_self hb)⟩
      simp [I,H,hχ1]
  rw [hχI,sub_self,abs_zero,zero_mul,zero_mul]
  exact hZero

theorem localCancellation_scalar_sharp (hn:2≤n) {D:ℝ} (hD:0<D)
    (hDbound:∀t,|deriv Real.smoothTransition t|≤D)
    (hM:Hypersurface M) (p h:E (n+2)) (hp:‖p‖=1) (hh:‖h‖=1)
    {c:ℝ≥0∞} (hc:c≠⊤) {K R e b:ℝ} (hK:0≤K) (hR:0<R) (hR₁:R≤1)
    (he:0<e) (heb:e<b) (hbR:b≤R)
    (hGrowth:∀s:ℝ,0<s→s≤R→(c • surfaceMeasure M).real (closedBall p s)≤K*s^n) :
    |∫ y,localCancellationSharpScalar n p h e b y∂(c • surfaceMeasure M)|≤
      ((3*(n:ℝ)+5)*2^n+((n:ℝ)+5)*4*D*2^n)*K := by
  let μ := c • surfaceMeasure M
  let : IsFiniteMeasure μ := localCancellation_finite_measure hM hc
  let F := localCancellationSharpScalar n p h e b
  let G := fun y=>radialPowerWeight e b ((-(n:ℝ)-1)/2) p y*radialChordLinear p h y
  have hV := localCancellationSharpKernel_integrable (n:=n) μ p (b:=b) he
  have hF : Integrable F μ := by
    have H := (innerSL ℝ h).integrable_comp hV
    exact H.congr (Eventually.of_forall fun y => (localCancellationSharpScalar_eq_inner p h e b y).symm)
  have hb : 0<b := he.trans heb
  have hG : Integrable G μ := localCancellation_integrable hM hc
    ((radialPowerWeight_continuous he hb _ p).continuousOn.mul (radialChordLinear_continuous p h).continuousOn)
  have hB := localCancellation_two_shell_abs_bound μ n p hK (show 0≤(2:ℝ)^n by positivity) he hb
    (hGrowth _ he (heb.le.trans hbR)) (hGrowth _ hb hbR) (F-G) (hF.sub hG)
    (Eventually.of_forall fun y=>localCancellationSharp_difference_pointwise (n:=n) p h y hh he hb)
  rw [integral_sub' hF hG] at hB
  have hC := localCancellation_scalar_cutoff hn hD hDbound hM p h hp hh hc hK hR hR₁ he heb hbR hGrowth
  change |∫y,G y∂μ|≤_ at hC
  change |∫y,F y∂μ|≤_
  have hI : |∫y,F y∂μ|≤2*(2:ℝ)^n*K+ |∫y,G y∂μ| := by
    have heq : (∫y,F y∂μ) = (∫y,F y∂μ)-(∫y,G y∂μ)+(∫y,G y∂μ) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add_left hB _)
  refine hI.trans ?_
  refine (add_le_add_right hC _).trans_eq ?_
  ring

/-- Exact §4.2 radial cancellation estimate. Every measure is a constant
multiple of the actual area of a smooth closed minimal hypersurface; no
curvature bound, no bound on local sheet number and no assumed cancellation
identity are needed. Growth only at the one center, with closed balls. -/
theorem local_radial_cancellation (hn:2≤n) :
    ∃ C:ℝ, 0<C ∧ ∀ {M:Set (E (n+2))}, Hypersurface M →
      ∀ (p:E (n+2)), ‖p‖=1 → ∀ (c:ℝ≥0∞), c≠⊤ →
      ∀ {K R e b:ℝ}, 0≤K → 0<R → R≤1 → 0<e → e<b → b≤R →
      (∀s:ℝ,0<s→s≤R→(c • surfaceMeasure M).real (closedBall p s)≤K*s^n) →
      ‖∫y in localCancellationAnnulus p e b,(dist y p)^(-(n:ℝ)-1) • (y-p)∂(c • surfaceMeasure M)‖≤C*K := by
  obtain ⟨D,hD,hDbound⟩ := localCancellation_transition_deriv_bound
  let C := (3*(n:ℝ)+5)*2^n+((n:ℝ)+5)*4*D*2^n
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M hM p hp c hc K R e b hK hR hR₁ he heb hbR hGrowth
  let μ := c • surfaceMeasure M
  let : IsFiniteMeasure μ := localCancellation_finite_measure hM hc
  let F := localCancellationSharpKernel n p e b
  have hF := localCancellationSharpKernel_integrable (n:=n) μ p (b:=b) he
  rw [←integral_indicator (measurable_localCancellationAnnulus p e b)]
  change ‖∫ y,F y∂μ‖≤C*K
  let V := ∫y,F y∂μ
  change ‖V‖≤C*K
  by_cases hV : V=0
  · rw [hV,norm_zero]
    positivity
  · let h := ‖V‖⁻¹ • V
    have hh : ‖h‖=1 := by
      change ‖‖V‖⁻¹ • V‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hV)]
    have hInner : ⟪h,V⟫_ℝ=‖V‖ := by
      change ⟪‖V‖⁻¹ • V,V⟫_ℝ=‖V‖
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    have hS : (∫y,localCancellationSharpScalar n p h e b y∂μ)=⟪h,V⟫_ℝ := by
      simp_rw [localCancellationSharpScalar_eq_inner (n:=n) p h e b]
      exact (innerSL ℝ h).integral_comp_comm hF
    have H := localCancellation_scalar_sharp hn hD hDbound hM p h hp hh hc hK hR hR₁ he heb hbR hGrowth
    change |∫y,localCancellationSharpScalar n p h e b y∂μ|≤C*K at H
    rw [hS,hInner,abs_of_nonneg (norm_nonneg _)] at H
    exact H

end YauGap.Sampling
