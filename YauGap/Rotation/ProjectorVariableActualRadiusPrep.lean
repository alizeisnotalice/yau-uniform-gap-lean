module

public import YauGap.Rotation.ProjectorVariableActualVectorReal
public import YauGap.Rotation.ProjectorVariableActualPartitionEnergy
public import YauGap.Rotation.ProjectorVariableActualCoverOverlap

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Actual same-scale finite localized test family, built from a true
sphere patch by the quantitative partition and chart convolution. This
stores the raw geometric and analytic preparation, not a projector
pairing estimate. -/
structure ProjectorVariableRadiusPrep (Y:V→V) (U:Set V) (r ε κ C:ℝ) (μ:Measure V) where
  I:Finset V
  original:V→V→V
  smooth:V→V→V
  supSq:V→ℝ
  original_smooth:∀x,ContDiff ℝ ∞ (original x)
  smooth_smooth:∀x,ContDiff ℝ ∞ (smooth x)
  centers:(I:Set V)⊆U
  disjoint:(I:Set V).PairwiseDisjoint (fun x=>ball x (r/5))
  original_support:∀x∈I,∀q∈unitSphere n,q∉closedBall x (2*r)→ radialTangentField (original x) q=0
  smooth_support:∀x∈I,∀q∈unitSphere n,q∉closedBall x (8*r)→ smooth x q=0
  original_sum:∀q∈unitSphere n,∑ x∈I, radialTangentField (original x) q = radialTangentField Y q
  smooth_value:(∑ x∈I,∫ q,‖radialTangentField (smooth x) q‖^2∂sphereVolume n)≤
    C*(∫ q,‖radialTangentField Y q‖^2∂sphereVolume n)
  smooth_jet:(∑ x∈I,∫ q,‖oneFormJetRep (smooth x) q‖^2∂sphereVolume n)≤
    C*((1+(r⁻¹)^2)*(∫ q,‖radialTangentField Y q‖^2∂sphereVolume n)+∫ q,‖oneFormJetRep Y q‖^2∂sphereVolume n)
  error:(∑ x∈I,∫ q in closedBall x (8*r),‖smooth x q-radialTangentField (original x) q‖^2∂μ)≤
    C*ε*κ*r*((r⁻¹)^2*(∫ q,‖radialTangentField Y q‖^2∂sphereVolume n)+∫ q,‖oneFormJetRep Y q‖^2∂sphereVolume n)
  sup_nonneg:∀x∈I,0≤supSq x
  sup_bound:∀x∈I,∀q,‖smooth x q‖^2≤supSq x
  sup_sum: (ε*r)^(n+1)*∑ x∈I,supSq x≤C*(∫ q,‖radialTangentField Y q‖^2∂sphereVolume n)
  retained: (∑ x∈I,∫ q in closedBall x (8*r),‖smooth x q‖^2∂μ)≤
    C*κ*((∫ q,‖radialTangentField Y q‖^2∂sphereVolume n)/r+r*(∫ q,‖oneFormJetRep Y q‖^2∂sphereVolume n))

set_option maxHeartbeats 800000 in
/-- All preparation data arise from the same genuine physical test,
the actual finite cover of its support, and actual local chart smoothing.
The number of selected balls is never an analytic constant. -/
theorem projectorVariable_actual_radius_prep (n:ℕ):
    ∃C>0,∀ {Y:LocalAmbient n→LocalAmbient n},ContDiff ℝ ∞ Y →
      ∀ {U:Set (LocalAmbient n)},U⊆unitSphere n →
      (∀q∈unitSphere n,q∉U → radialTangentField Y q=0) →
      ∀ {r ε κ:ℝ},0<r → r≤1/64 → 0<ε → ε≤1 → 0≤κ →
      ∀ {μ:Measure (LocalAmbient n)} [IsFiniteMeasure μ],(∀ᵐ q∂μ,q∈unitSphere n) →
      (∀x∈U,∀q∈unitSphere n∩closedBall x (8*r),∀l,0<l→l≤6*r→μ (ball q l)≤ENNReal.ofReal (κ*l^n)) →
      Nonempty (ProjectorVariableRadiusPrep Y U r ε κ C μ) := by
  obtain ⟨D,hD,hCover⟩:=projectorVariable_actual_patch_partition n
  obtain ⟨K,hK,hSmooth⟩:=projectorVariable_vector_ball_smoothing_real n
  let N:ℕ:=21^(n+2)
  let B₀:ℝ:=2*(max 1 (2*D))^2
  let C:=K*(N:ℝ)*(1+B₀)
  have hNpos:0<(N:ℝ):=by dsimp [N];positivity
  have hB₀:0≤B₀:=by dsimp [B₀];positivity
  have hC:0<C:=by dsimp [C];positivity
  have hCN:K*(N:ℝ)≤C:=by dsimp [C];nlinarith [mul_nonneg (mul_nonneg hK.le hNpos.le) hB₀]
  have hCB:K*(N:ℝ)*B₀≤C:=by dsimp [C];nlinarith [mul_nonneg hK.le hNpos.le]
  refine ⟨C,hC,?_⟩
  intro Y hY U hU hSupport r ε κ hr hR hε hε1 hκ μ _ hμ hGrowth
  obtain ⟨I,χ,hI,hDisj,hCov,hOverlap,hχ,hRange,hSupp,hSum,hOne,hDer⟩:=hCover hU r hr
  let F x q:=χ x q•Y q
  have hF x:ContDiff ℝ ∞ (F x):=(hχ x).smul hY
  have hFS x (hx:x∈I) {q:LocalAmbient n} (hq:q∈unitSphere n) (ho:q∉closedBall x (2*r)):
      radialTangentField (F x) q=0:=by
    have hh:χ x q=0:=image_eq_zero_of_notMem_tsupport fun h=>ho (hSupp x hx h)
    change radialTangentField (fun q=>χ x q•Y q) q=0
    rw [radialTangentField_smul]
    change χ x (radialRetraction q)•radialTangentField Y q=0
    rw [radialRetraction_eq_self_of_norm_eq_one hq,hh,zero_smul]
  have hFsum {q:LocalAmbient n} (hq:q∈unitSphere n):∑ x∈I, radialTangentField (F x) q = radialTangentField Y q:=by
    have hh x:radialTangentField (F x) q=χ x q•radialTangentField Y q:=by
      change radialTangentField (fun q=>χ x q•Y q) q=_
      rw [radialTangentField_smul]
      change χ x (radialRetraction q)•radialTangentField Y q=_
      rw [radialRetraction_eq_self_of_norm_eq_one hq]
    simp_rw [hh]
    rw [←Finset.sum_smul]
    by_cases h:q∈U
    · rw [hOne q h,one_smul]
    · rw [hSupport q hq h,smul_zero]
  have hOver2 q (hq:q∈unitSphere n):(I.filter fun x=>q∈closedBall x (2*r)).card≤N:=by
    apply le_trans (Finset.card_le_card _) (hOverlap q)
    intro x hx
    obtain ⟨hxI,hxq⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxI,closedBall_subset_closedBall (by linarith) hxq⟩
  let A:=∫q,‖radialTangentField Y q‖^2∂sphereVolume n
  let B:=∫q,‖oneFormJetRep Y q‖^2∂sphereVolume n
  let E x:=∫q,‖radialTangentField (F x) q‖^2∂sphereVolume n
  let J x:=∫q,‖oneFormJetRep (F x) q‖^2∂sphereVolume n
  have hA:0≤A:=integral_nonneg fun _=>sq_nonneg _
  have hB:0≤B:=integral_nonneg fun _=>sq_nonneg _
  have hE x:0≤E x:=integral_nonneg fun _=>sq_nonneg _
  have hJ x:0≤J x:=integral_nonneg fun _=>sq_nonneg _
  obtain ⟨hEs,hJs⟩:=projectorVariable_partition_test_energy I hY χ hχ (fun x=>closedBall x (2*r)) N hr hD
    (fun _ _=>isClosed_closedBall.measurableSet) hSupp hOver2 hRange hDer
  change ∑ x∈I,E x≤(N:ℝ)*A at hEs
  have hJs':∑ x∈I,J x≤(N:ℝ)*B₀*((r⁻¹)^2*A+B):=by
    refine hJs.trans_eq ?_
    dsimp [B₀,A,B];ring
  have hLocal (x:LocalAmbient n) (hx:x∈I) :
      ∃Z:LocalAmbient n→LocalAmbient n,ContDiff ℝ ∞ Z ∧
      (∀q∈unitSphere n,q∉closedBall x (8*r)→Z q=0) ∧
      (∫q,‖radialTangentField Z q‖^2∂sphereVolume n)≤K*E x ∧
      (∫q,‖oneFormJetRep Z q‖^2∂sphereVolume n)≤K*(E x+J x) ∧
      (∫q in closedBall x (8*r),‖Z q-radialTangentField (F x) q‖^2∂μ)≤K*ε*κ*r*J x ∧
      (∀q,(ε*r)^(n+1)*‖Z q‖^2≤K*E x) ∧
      (∫q in closedBall x (8*r),‖Z q‖^2∂μ)≤K*κ*(E x/r+r*J x):=by
    have hSmall:3*r+ε*r≤1/16:=by nlinarith only [mul_le_mul_of_nonneg_right hε1 hr.le,hR]
    obtain ⟨Z,hZ,hS,h₀,h₁,herr,hsup,hret⟩:=hSmooth
      (hU (hI hx)) (hF x) (by positivity : 0<3*r) hr hε hε1 hκ hSmall
      (by positivity : 0≤8*r) (by linarith : 8*r<1/2)
      (fun q hq ho=>hFS x hx hq (fun h=>ho (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by linarith)))))
      hμ (hGrowth x (hI hx))
    refine ⟨Z,hZ,?_,h₀,h₁,herr,hsup,hret⟩
    intro q hq ho
    apply hS q hq
    exact fun h=>ho (closedBall_subset_closedBall (by nlinarith only [mul_le_mul_of_nonneg_right hε1 hr.le]) h)
  let Z (x:LocalAmbient n):LocalAmbient n→LocalAmbient n:=if hx:x∈I then Classical.choose (hLocal x hx) else 0
  have hZ (x:LocalAmbient n) (hx:x∈I): Z x=Classical.choose (hLocal x hx):=dif_pos hx
  have hSpec x (hx:x∈I):=Classical.choose_spec (hLocal x hx)
  let supSq x:=K*E x/(ε*r)^(n+1)
  have hDen:0<(ε*r)^(n+1):=by positivity
  have hSumE:0≤∑x∈I,E x:=Finset.sum_nonneg fun _ _=>hE _
  have hSumJ:0≤∑x∈I,J x:=Finset.sum_nonneg fun _ _=>hJ _
  refine ⟨⟨I,F,Z,supSq,hF,?_,hI,hDisj,fun x hx q=>hFS x hx,?_,fun q hq=>hFsum hq,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    by_cases hx:x∈I
    · rw [hZ x hx];exact (hSpec x hx).1
    · dsimp [Z];rw [dif_neg hx];exact contDiff_const
  · intro x hx
    rw [hZ x hx];exact (hSpec x hx).2.1
  · calc
      _≤∑x∈I,K*E x:=by apply Finset.sum_le_sum;intro x hx;rw [hZ x hx];exact (hSpec x hx).2.2.1
      _≤K*((N:ℝ)*A):=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left hEs hK.le
      _≤_:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hCN hA
  · calc
      _≤∑x∈I,K*(E x+J x):=by apply Finset.sum_le_sum;intro x hx;rw [hZ x hx];exact (hSpec x hx).2.2.2.1
      _≤K*((N:ℝ)*A+(N:ℝ)*B₀*((r⁻¹)^2*A+B)):=by rw [←Finset.mul_sum,Finset.sum_add_distrib];exact mul_le_mul_of_nonneg_left (add_le_add hEs hJs') hK.le
      _=K*(N:ℝ)*A+K*(N:ℝ)*B₀*((r⁻¹)^2*A+B):=by ring
      _≤C*A+C*((r⁻¹)^2*A+B):=add_le_add (mul_le_mul_of_nonneg_right hCN hA) (mul_le_mul_of_nonneg_right hCB (by positivity))
      _=_:=by ring
  · calc
      _≤∑x∈I,K*ε*κ*r*J x:=by apply Finset.sum_le_sum;intro x hx;rw [hZ x hx];exact (hSpec x hx).2.2.2.2.1
      _≤K*ε*κ*r*((N:ℝ)*B₀*((r⁻¹)^2*A+B)):=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left hJs' (by positivity)
      _=K*(N:ℝ)*B₀*ε*κ*r*((r⁻¹)^2*A+B):=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB hε.le) hκ) hr.le) (by positivity)
  · intro x hx;dsimp [supSq];positivity
  · intro x hx q
    apply (le_div_iff₀ hDen).mpr
    rw [mul_comm,hZ x hx]
    exact (hSpec x hx).2.2.2.2.2.1 q
  · change (ε*r)^(n+1)*(∑x∈I,K*E x/(ε*r)^(n+1))≤_
    rw [←Finset.sum_div,←Finset.mul_sum,←mul_div_assoc,mul_div_cancel_left₀ _ hDen.ne']
    exact (mul_le_mul_of_nonneg_left hEs hK.le).trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hCN hA)
  · calc
      _≤∑x∈I,K*κ*(E x/r+r*J x):=by apply Finset.sum_le_sum;intro x hx;rw [hZ x hx];exact (hSpec x hx).2.2.2.2.2.2
      _≤K*κ*(((N:ℝ)*A)/r+r*((N:ℝ)*B₀*((r⁻¹)^2*A+B))):=by
        rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hEs hr.le) (mul_le_mul_of_nonneg_left hJs' hr.le)) (by positivity)
      _=κ*(K*(N:ℝ)*(1+B₀)*(A/r)+K*(N:ℝ)*B₀*(r*B)):=by field_simp [hr.ne'];ring
      _≤κ*(C*(A/r)+C*(r*B)):=mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCB (by positivity))) hκ
      _=_:=by ring

end YauGap.Rotation
