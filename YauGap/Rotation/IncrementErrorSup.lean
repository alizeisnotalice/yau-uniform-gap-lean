module
public import YauGap.Rotation.IncrementSurfaceLocalReceiver

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- Enlargement of the rotation-test scale preserves the exact inverse
component budgets (including its unscaled first-jet and zero mean). -/
theorem increment_component_test_mono {r t C:ℝ}(ht:0 ≤ t)(htr:t ≤ r)(hC:0 ≤ C)
    {b:SmoothSphereTests n}{c:ℝ}(h:IncrementComponentTest t C b c):IncrementComponentTest r C b c:=
  ⟨h.mean_zero,h.value.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htr 2) hC),
    h.grad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htr 2) hC),h.jet,
    h.mean_bound.trans (mul_le_mul_of_nonneg_left htr hC)⟩

/-- A genuine zero scalar test for the zero-supremum case. -/
theorem increment_component_test_zero{r C:ℝ}(hr:0 ≤ r)(hC:0 ≤ C):
    IncrementComponentTest r C (0:SmoothSphereTests n) 0:=by
  have hg:gradient ((0:SmoothSphereTests n).val)=(fun _:V=>0):=by
    funext q
    exact gradient_const q 0
  have hRound:roundGradient ((0:SmoothSphereTests n).val)=fun _=>0:=by
    funext q
    rw [roundGradient,hg,roundProjection]
    simp
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (∫q:V,(0:ℝ)∂sphereVolume n)=0
    simp
  · change (∫q:V,(0:ℝ)^2∂sphereVolume n) ≤ C*r^2
    simp only [zero_pow (by norm_num:2≠0),integral_zero]
    positivity
  · simp only [hRound,norm_zero,zero_pow (by norm_num:2≠0),integral_zero]
    positivity
  · rw [oneFormJetL2_norm_sq]
    have he:∀q:V,‖radialTangentField (gradient ((0:SmoothSphereTests n).val)) q‖^2+
        covariantEnergy (gradient ((0:SmoothSphereTests n).val)) q=0:=by
      intro q
      rw [hg]
      have hZ:radialTangentField (fun _:V=>0)=(fun _:V=>0):=by funext x;simp [radialTangentField,roundProjection]
      have hZ':radialTangentField (0:V → V)=0:=hZ
      change ‖radialTangentField (0:V → V) q‖^2+covariantEnergy (0:V → V) q=0
      unfold covariantEnergy covariantDerivative
      rw [hZ']
      simp [tensorNormSquared]
    simp_rw [he,integral_zero]
    positivity
  · simp only [abs_zero]
    positivity

/-- The two literal signed projector-error pairings, before taking the
supremum across all actual inverse component tests. -/
def incrementErrorValue (M:Set V)(c:Round n → Bool)(Err:S → V)
    (b:SmoothSphereTests n)(i j:Fin (n+2)):ℝ:=
  let e:=coordinateVector j
  let v:=coordinateVector i
  let φ:=incrementScalarDivTest b.val v
  let W:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b.val)
  |∫x:S,⟪Err x,W x⟫_ℝ∂sphericalSurfaceMeasure M|+
    |∫x:S,φ x*⟪Err x,e⟫_ℝ∂sphericalSurfaceMeasure M|

theorem incrementErrorValue_nonneg (M:Set V)(c:Round n → Bool)(Err:S → V)
    (b:SmoothSphereTests n)(i j:Fin (n+2)):0 ≤ incrementErrorValue M c Err b i j:=by
  unfold incrementErrorValue
  positivity

def incrementErrorSet (M:Set V)(c:Round n → Bool)(Err:S → V)(r C:ℝ):Set ℝ:=
  {a|∃(b:SmoothSphereTests n)(d:ℝ)(i j:Fin (n+2)),IncrementComponentTest r C b d ∧ a=incrementErrorValue M c Err b i j}

def incrementErrorSup (M:Set V)(c:Round n → Bool)(Err:S → V)(r C:ℝ):ℝ:=sSup (incrementErrorSet M c Err r C)

/-- Finite supremum over actual inverse component tests follows from the
true local trace receiver applied to the signed error as its own
supported leading part. No assumption of maximum attainment. -/
theorem increment_error_set_bdd (n:ℕ):
    ∃ K:ℝ,0<K ∧ ∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
      {c:Round n → Bool}(hc:GlobalSides (wall M) c){P:Set (LocalAmbient n)}(hP:MeasurableSet P)(hPM:P⊆M)
      {r κ C:ℝ},0<r → r ≤ 1/8 → 0 ≤ κ → 0 ≤ C → 
      (∀q∈P,∀s,0<s → s ≤ 6*r → surfaceMeasure M (ball q s) ≤ ENNReal.ofReal (κ*s^n)) → 
      ∀ Err:RoundSphere n → LocalAmbient n,MemLp Err 2 (sphericalSurfaceMeasure M) → 
      (∀ᵐ x:RoundSphere n∂sphericalSurfaceMeasure M,(x:LocalAmbient n)∉P → Err x=0) → 
      BddAbove (incrementErrorSet M c Err r C):=by
  obtain ⟨K,hK,hBound⟩:=increment_surface_local_receiver n
  refine ⟨K,hK,?_⟩
  intro M hM c hc P hP hPM r κ C hr hrs hκ hC hGrow Err hErr hSupp
  let m:=sphericalSurfaceMeasure M
  let mP:=m.restrict (Subtype.val ⁻¹' P)
  refine ⟨K*Real.sqrt ((1+C)*κ*r)*Real.sqrt (∫q:RoundSphere n,‖Err q‖^2∂mP),?_⟩
  rintro a ⟨b,d,i,j,hTest,rfl⟩
  have h0:MemLp (fun _:RoundSphere n=>(0:LocalAmbient n)) 2 m:=MemLp.zero
  have hEq:Err=ᵐ[m]fun x=>Err x+0:=ae_of_all _ fun x=>by simp
  have he:‖coordinateVector j‖ ≤ 1:=((EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one j).le
  have hv:‖coordinateVector i‖ ≤ 1:=((EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i).le
  have h:=hBound hM hc hP hPM hr hrs hκ hC hGrow b d hTest (coordinateVector j) (coordinateVector i) he hv Err Err (fun _=>0) hErr h0 hEq hSupp
  dsimp only at h
  simp only [inner_zero_left,mul_zero,integral_zero,abs_zero,add_zero] at h
  exact h

/-- Supremum bounds any smaller-scale inverse test; a real half-maximizer
can be selected (one arbitrary zero-scale test is used if the supremum
is zero). The squared cost is at most four times the selected test. -/
theorem increment_error_sup_spec {M:Set V}{c:Round n → Bool}{Err:S → V}{r C:ℝ}
    (hr:0 ≤ r)(hC:0 ≤ C)(hB:BddAbove (incrementErrorSet M c Err r C)):
    0 ≤ incrementErrorSup M c Err r C ∧ 
    (∀ {t:ℝ},0 ≤ t → t ≤ r → ∀ b d i j,IncrementComponentTest t C b d → 
      incrementErrorValue M c Err b i j ≤ incrementErrorSup M c Err r C) ∧ 
    ∃ b d i j,IncrementComponentTest r C b d ∧ 
      (incrementErrorSup M c Err r C)^2 ≤ 4*(incrementErrorValue M c Err b i j)^2:=by
  let A:=incrementErrorSet M c Err r C
  let E:=incrementErrorSup M c Err r C
  have hz:incrementErrorValue M c Err (0:SmoothSphereTests n) 0 0∈A:=⟨0,0,0,0,increment_component_test_zero (n:=n) hr hC,rfl⟩
  have hA:A.Nonempty:=⟨_,hz⟩
  have hE:0 ≤ E:=(incrementErrorValue_nonneg M c Err 0 0 0).trans (le_csSup hB hz)
  refine ⟨hE,?_ ,?_⟩
  · intro t ht htr b d i j hb
    exact le_csSup hB ⟨b,d,i,j,increment_component_test_mono ht htr hC hb,rfl⟩
  · by_cases h:E=0
    · exact ⟨0,0,0,0,increment_component_test_zero (n:=n) hr hC,by change E^2 ≤ _;rw [h,zero_pow (by norm_num:2≠0)];positivity⟩
    · have hp:0<E:=lt_of_le_of_ne hE (Ne.symm h)
      obtain ⟨a,ha,hlt⟩:=exists_lt_of_lt_csSup hA (show E/2<E by linarith)
      obtain ⟨b,d,i,j,ht,hEq⟩:=ha
      refine ⟨b,d,i,j,ht,?_⟩
      change E^2 ≤ _
      rw [hEq] at hlt
      exact (pow_le_pow_left₀ hE (show E ≤ 2*incrementErrorValue M c Err b i j by linarith) 2).trans_eq (by ring)

end YauGap.Rotation
