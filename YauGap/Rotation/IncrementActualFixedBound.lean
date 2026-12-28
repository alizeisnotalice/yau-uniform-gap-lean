module
public import YauGap.Rotation.IncrementActualTestBudget
public import YauGap.Rotation.IncrementLowerOrderCompensatedPair
public import YauGap.Rotation.IncrementLowerOrderCompensatedRotation

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "ρ" => sphericalProbability V
local notation "G" => orthogonalStabilizer (0:V)
set_option maxHeartbeats 2000000

theorem increment_Lip_value_top {ξ:V→ℝ}{K:ℝ≥0}(hξ:LipschitzOnWith K ξ (unitSphere n)):
    MemLp (fun x:S=>ξ x) ∞ ρ:=by
  have hC:Continuous (fun x:S=>ξ x):=hξ.continuousOn.comp_continuous continuous_subtypeVal
    (fun x=>mem_sphere_zero_iff_norm.mp x.property)
  obtain ⟨C,hC0,hB⟩:=continuous_sphere_bounded hC
  exact memLp_top_of_bound hC.aestronglyMeasurable C (ae_of_all _ hB)

theorem incrementTensorComponent_column (A:T)(i j:Fin (n+2)):
    ⟪actualTensorColumnCLM (coordinateVector j) A,coordinateVector i⟫_ℝ=A (i,j):=by
  rw [←incrementTensorInverse_coords A,actualTensorColumnCLM_coords]
  change ⟪incrementTensorInverse A (coordinateVector j),coordinateVector i⟫_ℝ=⟪coordinateVector i,incrementTensorInverse A (coordinateVector j)⟫_ℝ
  exact real_inner_comm _ _

/-- Complete actual fixed-rotation increment estimate, with true
closed H¹ charges and a physically supported leading trace part.
The only residual test-family input is the explicit signed projector
error; for the angular charge it is identically zero. -/
theorem increment_actual_fixed_bound (n:ℕ)(hn:0<n):
    ∃ C K L:ℝ,0<C∧0<K∧0<L∧
      ∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
      {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
      {P:Set (LocalAmbient n)}(hP:MeasurableSet P)(hPM:P⊆M)
      {r t κ:ℝ}, 0 < r → r ≤ 1/8 → 0 < t → t ≤ r → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀ {F ξ:LocalAmbient n→ℝ}{Kf Lf Df:ℝ≥0}(hF:LipschitzOnWith Kf F (unitSphere n))
      (hξ:LipschitzOnWith Lf ξ (unitSphere n))
      (hG:LipschitzOnWith Df (fun q=>ξ q*F q) (unitSphere n)),
      let Bf:=actualLipschitzGraph hM hc F hF
      let Bg:=actualLipschitzGraph hM hc _ hG
      let m:=sphericalSurfaceMeasure M
      let mP:=m.restrict (Subtype.val ⁻¹' P)
      let pg:=actualPoissonH1PN hM Bg
      let pf:=actualPoissonH1PN hM Bf
      let Tg:=actualPoissonH1TN hM hc hn Bg
      let Tf:=actualPoissonH1TN hM hc hn Bf
      let Q:=incrementCompensatingProduct (fun x:RoundSphere n=>ξ x) (increment_Lip_value_top hξ) Tf
      let U(x:RoundSphere n):CovariantTensor n:=Tg x-ξ x • Tf x
      let Z(x:RoundSphere n):LocalAmbient n:=pg x-ξ x • pf x
      let D(x:RoundSphere n):LocalAmbient n:=actualPoissonH1JN hM Bg x-ξ x • actualPoissonH1JN hM Bf x
      (∀ᵐ q∂surfaceMeasure M,q∉P→Bg.val.fst q=0)→
      ∀ (Lead Err:RoundSphere n→LocalAmbient n),MemLp Lead 2 m→MemLp Err 2 m→
      (D=ᵐ[m]fun x=>Lead x+Err x)→
      (∀ᵐ x:RoundSphere n∂m,(x:LocalAmbient n)∉P→Lead x=0)→
      ∀ E:ℝ,0≤E→
      (∀ (b:SmoothSphereTests n)(c₀:ℝ),IncrementComponentTest t C b c₀→
        ∀ i j:Fin (n+2),
        let e:LocalAmbient n:=coordinateVector j
        let v:LocalAmbient n:=coordinateVector i
        let φ:=incrementScalarDivTest b.val v
        let W:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b.val)
        |∫x:RoundSphere n,⟪Err x,W x⟫_ℝ∂m|+|∫x:RoundSphere n,φ x*⟪Err x,e⟫_ℝ∂m|≤E)→
      ∀ (basis:OrthonormalBasis (Fin (n+2)) ℝ (LocalAmbient n))(u:stabilizerCoordinates basis 0),‖u‖≤t→
      let R:=stabilizerExp basis 0 u
      let A₀:=Real.sqrt (∫x:RoundSphere n,‖Z x‖^2∂sphericalProbability (LocalAmbient n))
      let A₁:=Real.sqrt (∫x:RoundSphere n,(‖Tf x‖*‖gradient (radialExtension ξ) x‖)^2∂sphericalProbability (LocalAmbient n))
      let A₂:=Real.sqrt (∫x:RoundSphere n,(actualTensorTraceCLM n (U x))^2∂sphericalProbability (LocalAmbient n))
      let A₃:=Real.sqrt (∫x:RoundSphere n,‖Lead x‖^2∂mP)
      ‖Tg-incrementTensorFixedLp R Tg‖≤((n+2:ℕ):ℝ)^2*(
       K*(Real.sqrt (1+C)*t*(A₀+A₁+A₂)+Real.sqrt ((1+C)*κ*t)*A₃)+E+
       (n:ℝ)*L*t*(Real.sqrt (κ/r)*‖Bg.val.fst‖+‖Q‖))+2*‖Q‖:=by
  obtain ⟨C,hC,hDual⟩:=increment_fixed_component_dual (n:=n) hn
  obtain ⟨K,hK,hTest⟩:=increment_actual_test_budget n hn
  obtain ⟨L,hL,hLow⟩:=increment_low_compensated_test (n:=n) hn hC.le
  refine ⟨C,K,L,hC,hK,hL,?_⟩
  intro M hM c hc P hP hPM r t κ hr hrs ht htr hκ hGrow F ξ Kf Lf Df hF hξ hG
  dsimp only
  let Bf:=actualLipschitzGraph hM hc F hF
  let Bg:=actualLipschitzGraph hM hc _ hG
  let m:=sphericalSurfaceMeasure M
  let mP:=m.restrict (Subtype.val ⁻¹' P)
  let pg:=actualPoissonH1PN hM Bg
  let pf:=actualPoissonH1PN hM Bf
  let Tg:=actualPoissonH1TN hM hc hn Bg
  let Tf:=actualPoissonH1TN hM hc hn Bf
  let Q:=incrementCompensatingProduct (fun x:RoundSphere n=>ξ x) (increment_Lip_value_top hξ) Tf
  let U(x:RoundSphere n):CovariantTensor n:=Tg x-ξ x • Tf x
  let Z(x:RoundSphere n):LocalAmbient n:=pg x-ξ x • pf x
  let D(x:RoundSphere n):LocalAmbient n:=actualPoissonH1JN hM Bg x-ξ x • actualPoissonH1JN hM Bf x
  intro hSuppG Lead Err hLead hErr hDE hSupp E hE hError basis u hu
  let R:=stabilizerExp basis 0 u
  let A₀:=Real.sqrt (∫x:RoundSphere n,‖Z x‖^2∂sphericalProbability (LocalAmbient n))
  let A₁:=Real.sqrt (∫x:RoundSphere n,(‖Tf x‖*‖gradient (radialExtension ξ) x‖)^2∂sphericalProbability (LocalAmbient n))
  let A₂:=Real.sqrt (∫x:RoundSphere n,(actualTensorTraceCLM n (U x))^2∂sphericalProbability (LocalAmbient n))
  let A₃:=Real.sqrt (∫x:RoundSphere n,‖Lead x‖^2∂mP)
  let J:=K*(Real.sqrt (1+C)*t*(A₀+A₁+A₂)+Real.sqrt ((1+C)*κ*t)*A₃)
  let N:=L*t*(Real.sqrt (κ/r)*‖Bg.val.fst‖+‖Q‖)
  let B:=J+E+(n:ℝ)*N
  have hB:0≤B:=by dsimp[B,J,N,A₀,A₁,A₂,A₃];positivity
  let X:=Tg-Q
  have hX:(X:RoundSphere n→CovariantTensor n)=ᵐ[sphericalProbability (LocalAmbient n)] U:=by
    filter_upwards [Lp.coeFn_sub Tg Q,incrementCompensatingProduct_ae (fun x:RoundSphere n=>ξ x)
      (increment_Lip_value_top hξ) Tf] with x hx hq
    change (Tg-Q) x=U x
    rw [hx,Pi.sub_apply,hq]
  have hnorm:‖X-incrementTensorFixedLp R X‖≤((n+2:ℕ):ℝ)^2*B:=by
    apply hDual basis u ht (htr.trans hrs) hu X hB
    intro ij b d hb
    let i:=ij.1
    let j:=ij.2
    let e:LocalAmbient n:=coordinateVector j
    let v:LocalAmbient n:=coordinateVector i
    let φ:=incrementScalarDivTest b.val v
    let W:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b.val)
    let H(x:RoundSphere n):LocalAmbient n:=actualTensorColumnCLM e (U x)
    have he:‖e‖≤1:=((EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one j).le
    have hv:‖v‖≤1:=((EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i).le
    have hGrowt(q:LocalAmbient n)(hq:q∈P)(s:ℝ)(hs:0<s)(hst:s≤6*t):=
      hGrow q hq s hs (hst.trans (by linarith))
    have hTest0:=hTest hM hc hP hPM ht (htr.trans hrs) hκ hC.le hGrowt hF hξ hG Lead Err hLead hErr hDE hSupp b d hb e v he hv
    have hLow0:=hLow M hM c hc Bg P hP hPM hSuppG r κ hr hrs hκ hGrow Q j i b d ht.le hb
    let b0:=∫x:RoundSphere n,b.val x*⟪H x,v⟫_ℝ∂sphericalProbability (LocalAmbient n)
    let d0:=∫x:RoundSphere n,d*⟪H x,v⟫_ℝ∂sphericalProbability (LocalAmbient n)
    have hLowB:(|b0|+|d0|)≤N:=by
      have h1:(∫x:RoundSphere n,b.val x*⟪actualTensorColumnCLM e (X x),v⟫_ℝ∂sphericalProbability (LocalAmbient n))=b0:=
        integral_congr_ae (hX.mono fun x hx=>by change b.val x*⟪actualTensorColumnCLM e (X x),v⟫_ℝ=b.val x*⟪actualTensorColumnCLM e (U x),v⟫_ℝ;change X x=U x at hx;rw [hx])
      have h2:(∫x:RoundSphere n,d*⟪actualTensorColumnCLM e (X x),v⟫_ℝ∂sphericalProbability (LocalAmbient n))=d0:=
        integral_congr_ae (hX.mono fun x hx=>by change d*⟪actualTensorColumnCLM e (X x),v⟫_ℝ=d*⟪actualTensorColumnCLM e (U x),v⟫_ℝ;change X x=U x at hx;rw [hx])
      change |∫x:RoundSphere n,b.val x*⟪actualTensorColumnCLM e (X x),v⟫_ℝ∂sphericalProbability (LocalAmbient n)|+
        |∫x:RoundSphere n,d*⟪actualTensorColumnCLM e (X x),v⟫_ℝ∂sphericalProbability (LocalAmbient n)|≤N at hLow0
      rwa [h1,h2] at hLow0
    have hErrB:=hError b d hb i j
    let a0:=∫x:RoundSphere n,(-roundLaplacian b.val x)*⟪H x,v⟫_ℝ∂sphericalProbability (LocalAmbient n)
    let E0:=|∫x:RoundSphere n,⟪Err x,W x⟫_ℝ∂m|
    let E1:=|∫x:RoundSphere n,φ x*⟪Err x,e⟫_ℝ∂m|
    change |a0|≤J+E0+E1+((n:ℝ)-1)*|b0| at hTest0
    change E0+E1≤E at hErrB
    have hCol:MemLp (fun x:RoundSphere n=>⟪actualTensorColumnCLM e (X x),v⟫_ℝ) 2 (sphericalProbability (LocalAmbient n)):=
      incrementColumn_pair_memLp X e v
    have hLap:MemLp (fun x:RoundSphere n=>-roundLaplacian b.val x) 2 (sphericalProbability (LocalAmbient n)):=
      actual_normalized_test_memLp (((continuous_roundLaplacian b.property).comp continuous_subtypeVal).neg)
    have hd:MemLp (fun _:RoundSphere n=>d) 2 (sphericalProbability (LocalAmbient n)):=memLp_const _
    have hI:(∫x:RoundSphere n,(roundLaplacian b.val x+d)*X x ij∂sphericalProbability (LocalAmbient n))=d0-a0:=by
      have hEq:(∫x:RoundSphere n,(roundLaplacian b.val x+d)*X x ij∂sphericalProbability (LocalAmbient n))=
          ∫x:RoundSphere n,(d-(-roundLaplacian b.val x))*⟪actualTensorColumnCLM e (X x),v⟫_ℝ∂sphericalProbability (LocalAmbient n):=by
        apply integral_congr_ae (ae_of_all _ fun x=>?_)
        have heq:⟪actualTensorColumnCLM e (X x),v⟫_ℝ=X x ij:=incrementTensorComponent_column (X x) i j
        change _=(d-(-roundLaplacian b.val x))*⟪actualTensorColumnCLM e (X x),v⟫_ℝ
        rw [heq];ring
      rw [hEq]
      simp_rw [sub_mul]
      have hi1:Integrable (fun x:RoundSphere n=>d*⟪actualTensorColumnCLM e (X x),v⟫_ℝ) (sphericalProbability (LocalAmbient n)):=hd.integrable_mul hCol
      have hi2:Integrable (fun x:RoundSphere n=>(-roundLaplacian b.val x)*⟪actualTensorColumnCLM e (X x),v⟫_ℝ) (sphericalProbability (LocalAmbient n)):=hLap.integrable_mul hCol
      rw [integral_sub hi1 hi2]
      have h1:(∫x:RoundSphere n,d*⟪actualTensorColumnCLM e (X x),v⟫_ℝ∂sphericalProbability (LocalAmbient n))=d0:=
        integral_congr_ae (hX.mono fun x hx=>by change d*⟪actualTensorColumnCLM e (X x),v⟫_ℝ=d*⟪actualTensorColumnCLM e (U x),v⟫_ℝ;change X x=U x at hx;rw [hx])
      have h2:(∫x:RoundSphere n,(-roundLaplacian b.val x)*⟪actualTensorColumnCLM e (X x),v⟫_ℝ∂sphericalProbability (LocalAmbient n))=a0:=
        integral_congr_ae (hX.mono fun x hx=>by change (-roundLaplacian b.val x)*⟪actualTensorColumnCLM e (X x),v⟫_ℝ=(-roundLaplacian b.val x)*⟪actualTensorColumnCLM e (U x),v⟫_ℝ;change X x=U x at hx;rw [hx])
      rw [h1,h2]
    rw [hI]
    refine (abs_sub _ _).trans ?_
    have hn1:1≤(n:ℝ):=by exact_mod_cast hn
    have hLowB':(n:ℝ)*(|b0|+|d0|)≤(n:ℝ)*N:=mul_le_mul_of_nonneg_left hLowB (Nat.cast_nonneg _)
    change |d0|+|a0|≤J+E+(n:ℝ)*N
    nlinarith only [hLowB',hTest0,hErrB,mul_nonneg (sub_nonneg.mpr hn1) (abs_nonneg d0),abs_nonneg b0]
  have hh:‖Tg-incrementTensorFixedLp R Tg‖≤((n+2:ℕ):ℝ)^2*B+2*‖Q‖:=
    (incrementTensorFixed_decomp_bound R Tg Q).trans (add_le_add hnorm le_rfl)
  refine hh.trans_eq ?_
  dsimp only[B,J,N,A₀,A₁,A₂,A₃,mP]
  ring

end YauGap.Rotation
