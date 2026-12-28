module

public import YauGap.Rotation.ProjectedGradientDistanceUnclip

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric YauGap Geometry Sampling Hodge Harmonic
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace BigOperators
namespace YauGap.Rotation

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

variable {n:ℕ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

/-- Exact normalization: ball probability is unchanged when normalized
sphere probability is replaced by the true Hausdorff spherical volume. -/
theorem projectedGradientBallProbability_eq_roundVolume (y:S) {h:ℝ} (hh:0<h) (hh₁:h≤1) :
    projectedGradientBallProbability y h=
      (roundVolume n (projectedGradientBall y h))⁻¹ • (roundVolume n).restrict (projectedGradientBall y h) := by
  let B:=projectedGradientBall y h
  let m:=roundVolume n univ
  let q:=roundVolume n B
  have hm0 : m≠0:=by
    intro he
    have h:=roundVolume_mass_pos n
    change 0<m.toReal at h
    rw [he,ENNReal.toReal_zero] at h
    exact (lt_irrefl _ h)
  have hmf:m≠⊤:=measure_ne_top _ _
  have hqf:q≠⊤:=measure_ne_top _ _
  obtain ⟨a,ha,hLower⟩:=projectedGradientBall_probability_lower (n:=n)
  have hq0:q≠0:=by
    intro he
    have hp:=hLower y h hh hh₁
    rw [sphericalProbability_eq_roundProbability_all,roundProbability,smul_apply,smul_eq_mul] at hp
    change ENNReal.ofReal (a*h^(n+1))≤m⁻¹*q at hp
    rw [he,mul_zero] at hp
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) hp
  unfold projectedGradientBallProbability
  rw [sphericalProbability_eq_roundProbability_all,roundProbability,smul_apply,smul_eq_mul,
    Measure.restrict_smul,smul_smul]
  change ((m⁻¹*q)⁻¹*m⁻¹) • (roundVolume n).restrict B=q⁻¹ • _
  congr 1
  have hmInv0:m⁻¹≠0:=ENNReal.inv_ne_zero.mpr hmf
  have hmInvf:m⁻¹≠⊤:=ENNReal.inv_ne_top.mpr hm0
  rw [ENNReal.mul_inv (Or.inl hmInv0) (Or.inl hmInvf)]
  rw [inv_inv,mul_comm m q⁻¹,mul_assoc,ENNReal.mul_inv_cancel hm0 hmf,mul_one]

/-- Case (b), for an arbitrary finite collection of radii with
h_r/d_r uniformly bounded. The actual smaller-patch averages of the
unclipped log-distance are bounded by the two original cutoff budget
sums. The constants are independent of the number of cutoffs, their
scales, or the hypersurface. -/
theorem projectedGradient_distance_finite (hn:2≤n) :
    ∃ δ C:ℝ,0<δ ∧ 0<C ∧
    ∀ (M:Set V) (hM:Hypersurface M) (v:V→ℝ) (L:ℝ)
      (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
      (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC₃:0≤C₃)
      (hSmooth:∀ (W:Set (E n)) (Y:E n→V),Patch M W Y→∀ b∈W,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
      (hLap:∀ (W:Set (E n)) (Y:E n→V),Patch M W Y→∀ b∈W,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
      (a:ℝ≥0∞) (ha:a≠⊤)
      {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
      {ι:Type*} (I:Finset ι) (h d:ι→ℝ) (R:ι→Set V) (P:ι→Set S) (η:ι→V→ℝ)
      (K:ι→ℝ≥0) (D:ℝ) (hD:0≤D)
      (hpos:∀i∈I,0<h i ∧ h i<δ ∧ 0<d i ∧ h i≤D*d i)
      (hR:∀i∈I,IsOpen (R i)) (hP:∀i∈I,MeasurableSet (P i))
      (hη:∀i∈I,LipschitzWith (K i) (η i))
      (hOne:∀i∈I,∀ y∈P i,η i y=1)
      (hBall:∀i∈I,∀ y∈P i,∀ x∈projectedGradientBall y (h i),d i<Contacts.distance M v L (x:V))
      (hHaar:∀i∈I,MeasurableSet (shortRotationBall V (2*h i)) ∧ μ (shortRotationBall V (2*h i))≠0)
      (hDist:∀i∈I,∀ U∈shortRotationBall V (2*h i),
        ∀ x∈((Unitary.linearIsometryEquiv U.1) '' M)∩R i,d i<Contacts.distance M v L x)
      (hContacts:∀i∈I,∀ U∈shortRotationBall V (2*h i),
        ∀ x∈((Unitary.linearIsometryEquiv U.1) '' M)∩R i,
          ∃ y∈M,1/4<v y∧Contacts.distance M v L x=Contacts.cost v L x y∧dist x y≤1)
      (hs:∀i∈I,∀ U∈shortRotationBall V (2*h i),
        (Unitary.linearIsometryEquiv U.1) '' closure (M∩support (η i))⊆R i),
      let c:=Contacts.contactCoercivity n L
      (∑ i∈I,∫ y in P i,projectedGradientBallEnergy M (weightedLogDistance M v L) y (h i)∂volumeSphereTraceMeasure M a)≤
      C*((2*(2*(1+2*L*C₃)/c)+1152*(Real.exp L)^2*D^2)*
        (∑ i∈I,∫ x,(η i x)^2∂(a•surfaceMeasure M))+
        (2*(4/c^2))*(∑ i∈I,∫ x,‖intrinsicTraceGradient M (η i) x‖^2∂(a•surfaceMeasure M))) := by
  obtain ⟨δ,C,hδ,hC,hSingle⟩:=projectedGradient_distance_single_scale (n:=n) hn
  refine ⟨min δ 1,C,lt_min hδ zero_lt_one,hC,?_⟩
  intro M hM v L hv hBounds hne C₃ hL hC₃ hSmooth hLap a ha μ _ _ _ ι I h d R P η K D hD hpos hR hP hη hOne hBall hHaar hDist hContacts hs
  let c:=Contacts.contactCoercivity n L
  let M₀ i:=∫ x,(η i x)^2∂(a•surfaceMeasure M)
  let G₀ i:=∫ x,‖intrinsicTraceGradient M (η i) x‖^2∂(a•surfaceMeasure M)
  let J i:=∫ y in P i,projectedGradientBallEnergy M (weightedLogDistance M v L) y (h i)∂volumeSphereTraceMeasure M a
  let K₁ := 2*(2*(1+2*L*C₃)/c)+1152*(Real.exp L)^2*D^2
  let K₂ := 2*(4/c^2)
  have hEach (i:ι) (hi:i∈I) : J i≤C*(K₁*M₀ i+K₂*G₀ i) := by
    obtain ⟨hh,hhδ,hd,hhd⟩:=hpos i hi
    have hδi: h i<δ:=hhδ.trans_le (min_le_left _ _)
    have hh₁:h i≤1:=hhδ.le.trans (min_le_right _ _)
    have h0:=projectedGradient_distance_smaller_patch hM hv hne hL.le hd (hη i hi).continuous a ha hh hh₁
      (hP i hi) (hOne i hi) (hBall i hi)
    have h1:=hSingle M hM v L hv hBounds hne hL hC₃ hSmooth hLap (hR i hi) hd (hη i hi)
      a ha hh hδi (hHaar i hi).1 (hHaar i hi).2 (hDist i hi) (hContacts i hi) (hs i hi)
    apply (h0.trans h1).trans
    change C*(2*((2*(1+2*L*C₃)/c)*M₀ i+(4/c^2)*G₀ i)+
         18*(2*h i)^2*(4*(Real.exp L/d i))^2*M₀ i)≤C*(K₁*M₀ i+K₂*G₀ i)
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hRatio:h i/d i≤D:=(div_le_iff₀ hd).mpr hhd
    have hSq:=pow_le_pow_left₀ (div_nonneg hh.le hd.le) hRatio 2
    have he : 18*(2*h i)^2*(4*(Real.exp L/d i))^2=
        1152*(Real.exp L)^2*(h i/d i)^2:=by ring
    have hB:=mul_le_mul_of_nonneg_left hSq (show 0≤1152*(Real.exp L)^2 by positivity)
    rw [he]
    have hm:0≤M₀ i:=integral_nonneg fun _=>sq_nonneg _
    have hB':=mul_le_mul_of_nonneg_right hB hm
    dsimp [K₁,K₂]
    linarith only [hB']
  change ∑ i∈I,J i≤C*(K₁*(∑ i∈I,M₀ i)+K₂*(∑ i∈I,G₀ i))
  calc
    _≤∑ i∈I,C*(K₁*M₀ i+K₂*G₀ i):=Finset.sum_le_sum hEach
    _=_:=by rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]

end YauGap.Rotation
