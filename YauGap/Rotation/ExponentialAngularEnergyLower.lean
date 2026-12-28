module
public import YauGap.Rotation.ExponentialAngularJoint
public import YauGap.Rotation.ExponentialParallelFormula

@[expose] public noncomputable section
open Set Metric Real MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
local notation "S" => sphere (0:F) 1
local notation "G" => orthogonalStabilizer (0:F)

def directAngularWeight (n:ℕ) (t:ℝ) (y x:S) (u z:F):ℝ:=
  (edgeWeight n (sphericalRotationDistance y x/t)/t^(n+1)) *
    (1-⟪u,directSphereTransport (y:F) (x:F) z⟫_ℝ^2)

theorem directAngularWeight_measurable (n:ℕ) (t:ℝ):
    Measurable (fun p:(S×S)×(F×F)=>directAngularWeight n t p.1.1 p.1.2 p.2.1 p.2.2):=by
  let P:=(S×S)×(F×F)
  let Y(p:P):F:=p.1.1
  let X(p:P):F:=p.1.2
  let U(p:P):F:=p.2.1
  let Z(p:P):F:=p.2.2
  have hY:Continuous Y:=continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
  have hX:Continuous X:=continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have hU:Continuous U:=continuous_fst.comp continuous_snd
  have hZ:Continuous Z:=continuous_snd.comp continuous_snd
  have hd:Measurable (fun p:P=>directSphereTransport (Y p) (X p) (Z p)):=by
    unfold directSphereTransport
    have hq:Measurable (fun p:P=>⟪X p,Z p⟫_ℝ/(1+⟪X p,Y p⟫_ℝ)):=
      (hX.inner hZ).measurable.div (continuous_const.add (hX.inner hY)).measurable
    exact hZ.measurable.sub
      ((show Continuous (fun p:ℝ×F=>p.1•p.2) from continuous_fst.smul continuous_snd).measurable.comp
        (hq.prodMk (hX.add hY).measurable))
  have hi:Measurable (fun p:P=>⟪U p,directSphereTransport (Y p) (X p) (Z p)⟫_ℝ):=
    (show Continuous (fun p:F×F=>⟪p.1,p.2⟫_ℝ) from continuous_fst.inner continuous_snd).measurable.comp
      (hU.measurable.prodMk hd)
  have hdist:Continuous (fun p:P=>sphericalRotationDistance p.1.1 p.1.2):=
    Real.continuous_arccos.comp (hY.inner hX)
  have he:Continuous (edgeWeight n):=
    (Real.continuous_rpow_const (by positivity : 0≤(n:ℝ)*(n+1)/4)).comp
      ((continuous_const.sub continuous_id).max continuous_const)
  unfold directAngularWeight
  exact (he.measurable.comp (hdist.measurable.div_const t) |>.div_const (t^(n+1))).mul
    (measurable_const.sub (hi.pow_const 2))

theorem directAngularWeight_bounds (n:ℕ) {t:ℝ} (ht:0<t) (y x:S) {u z:F}
    (hu:‖u‖=1) (hz:‖z‖=1) (hyz:⟪(y:F),z⟫_ℝ=0):
    0≤directAngularWeight n t y x u z∧directAngularWeight n t y x u z≤(t^(n+1))⁻¹:=by
  let l:=sphericalRotationDistance y x
  let θ:=1-⟪u,directSphereTransport (y:F) (x:F) z⟫_ℝ^2
  have hn:‖directSphereTransport (y:F) (x:F) z‖=1:=(directSphereTransport_norm y x hyz).trans hz
  have hi:=abs_real_inner_le_norm u (directSphereTransport (y:F) (x:F) z)
  rw [hu,hn,mul_one] at hi
  have hθ:0≤θ∧θ≤1:=by
    dsimp [θ]
    constructor <;> nlinarith [abs_nonneg ⟪u,directSphereTransport (y:F) (x:F) z⟫_ℝ,
      sq_abs ⟪u,directSphereTransport (y:F) (x:F) z⟫_ℝ]
  have hW:0≤edgeWeight n (l/t)/t^(n+1):=div_nonneg (edgeWeight_nonneg _ _) (pow_nonneg ht.le _)
  change 0≤(edgeWeight n (l/t)/t^(n+1))*θ∧_≤_
  refine ⟨mul_nonneg hW hθ.1,?_⟩
  exact (mul_le_of_le_one_right hW hθ.2).trans (by
    rw [←one_div]
    exact div_le_div_of_nonneg_right (edgeWeight_le_one n (div_nonneg (Real.arccos_nonneg _) ht.le)) (pow_nonneg ht.le _))

/-- Actual full two-variable angular density lower, with a single fixed Haar
gauge and measurable closed-form geodesic angle. -/
theorem jointAngularReceiver_lower (n:ℕ) (hn:2≤n) :
    ∃ δ c:ℝ,0<δ∧0<c∧∀ (b:OrthonormalBasis (Fin (n+2)) ℝ F) (a:S) {w:F},‖w‖=1→⟪(a:F),w⟫_ℝ=0→
      ∀ {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ]
        {νa:Measure (orthogonalStabilizer (a:F))} [IsHaarMeasure νa] [IsProbabilityMeasure νa]
        {t:ℝ},0<t→t<δ→MeasurableSet (shortRotationBall F t)→
        ∀ (y x:S) (u z:F),‖u‖=1→‖z‖=1→⟪(y:F),z⟫_ℝ=0→
          c*directAngularWeight n t y x u z≤jointAngularReceiver μ νa w t y x u z:=by
  obtain ⟨δ,c,hδ,hc,H⟩:=sphericalAngularReceiver_lower (F:=F) n hn
  refine ⟨min δ (π/2),c,lt_min hδ pi_div_two_pos,hc,?_⟩
  intro b a w hw haw μ _ _ νa _ _ t ht htδ hB y x u z hu hz hyz
  let l:=sphericalRotationDistance y x
  obtain ⟨v,hv,hyv⟩:=exists_referenceSphericalTangent n b y
  let νy:=compactHaarProbability (orthogonalStabilizer (y:F))
  rw [jointAngularReceiver_eq (μ:=μ) hw haw y x hv hyv (νy:=νy) hB u z]
  by_cases hl:l<t
  · have hh:l<π:=((hl.trans htδ).trans_le (min_le_right _ _)).trans (by linarith [pi_pos])
    rw [directAngularWeight,directSphereTransport_eq_planar y x hv hyv hyz hh,←mul_assoc]
    exact H b y x hv hyv (μ:=μ) (ν:=νy) ht (htδ.trans_le (min_le_left _ _)) u z hu hz hyz
  · have hn₀:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    have he:edgeWeight n (l/t)=0:=by
      rw [edgeWeight,max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr (le_of_not_gt hl))),
        Real.zero_rpow (show (n:ℝ)*(n+1)/4≠0 by positivity)]
    change c*((edgeWeight n (l/t)/t^(n+1))*(1-⟪u,directSphereTransport y x z⟫_ℝ^2))≤_
    rw [he,zero_div,zero_mul,mul_zero]
    exact sphericalAngularReceiver_nonneg (μ:=μ) (ν:=νy) v t x hu hz

end YauGap.Rotation
