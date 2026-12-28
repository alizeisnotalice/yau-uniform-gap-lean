module
public import YauGap.Rotation.ProjectorVariableAngularErrorEnergy
public import YauGap.Rotation.IncrementErrorSupSequence

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ

/-- A genuine sharp radius bound on the error supremum, without any
projector pair hypothesis. Apply the actual local trace receiver with the
error as the full leading part. -/
theorem projectorAngular_error_sup_scale (n:ℕ):
    ∃K:ℝ,0<K∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
      {c:Round n → Bool}(hc:GlobalSides (wall M) c){D:Set (LocalAmbient n)}(hD:MeasurableSet D)(hDM:D ⊆ M)
      {t κ C:ℝ},0<t → t ≤ 1/8 → 0 ≤ κ → 0 ≤ C → 
      (∀q ∈ D,∀s,0<s → s ≤ 6*t → surfaceMeasure M (ball q s) ≤ ENNReal.ofReal (κ*s^n)) → 
      ∀ Err:RoundSphere n → LocalAmbient n,MemLp Err 2 (sphericalSurfaceMeasure M) → 
      (∀ᵐ x:RoundSphere n∂sphericalSurfaceMeasure M,(x:LocalAmbient n) ∉ D → Err x=0) → 
      BddAbove (incrementErrorSet M c Err t C) ∧
      0 ≤ incrementErrorSup M c Err t C ∧
      (incrementErrorSup M c Err t C)^2  ≤  K*((1+C)*κ*t)*(∫q:RoundSphere n,‖Err q‖^2∂sphericalSurfaceMeasure M) := by
  obtain ⟨K,hK,hBound⟩:=increment_surface_local_receiver n
  refine ⟨K^2,by positivity,?_⟩
  intro M hM c hc D hD hDM t κ C ht hts hκ hC hGrow Err hErr hSupp
  let m:=sphericalSurfaceMeasure M
  let mD:=m.restrict (Subtype.val ⁻¹' D)
  have hR:(∫q:RoundSphere n,‖Err q‖^2∂m)=(∫q:RoundSphere n,‖Err q‖^2∂mD):=
    increment_integral_restrict_of_ae_support (hD.preimage measurable_subtypeVal)
      (hSupp.mono fun q hq ho=>by rw [hq ho,norm_zero,zero_pow (by decide)])
  let A:=K*Real.sqrt ((1+C)*κ*t)*Real.sqrt (∫q:RoundSphere n,‖Err q‖^2∂m)
  have hA {a:ℝ}:a  ∈  incrementErrorSet M c Err t C  →  a ≤ A:=by
    rintro ⟨b,d,i,j,hTest,rfl⟩
    have h0:MemLp (fun _:RoundSphere n=>(0:LocalAmbient n)) 2 m:=MemLp.zero
    have hEq:Err=ᵐ[m]fun x=>Err x+0:=ae_of_all _ fun x=>by simp
    have he:‖coordinateVector j‖ ≤ 1:=((EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one j).le
    have hv:‖coordinateVector i‖ ≤ 1:=((EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i).le
    have h:=hBound hM hc hD hDM ht hts hκ hC hGrow b d hTest (coordinateVector j) (coordinateVector i)
      he hv Err Err (fun _=>0) hErr h0 hEq hSupp
    dsimp only at h
    simp only [inner_zero_left,mul_zero,integral_zero,abs_zero,add_zero] at h
    unfold A incrementErrorValue
    rw [hR]
    exact h
  have hB:BddAbove (incrementErrorSet M c Err t C):=⟨A,fun a ha=>hA ha⟩
  have hNon:0 ≤ incrementErrorSup M c Err t C:=(increment_error_sup_spec ht.le hC hB).1
  have hN:(incrementErrorSet M c Err t C).Nonempty:=⟨_,0,0,0,0,increment_component_test_zero ht.le hC,rfl⟩
  have hE:incrementErrorSup M c Err t C  ≤  A:=csSup_le hN (fun a ha=>hA ha)
  refine ⟨hB,hNon,(pow_le_pow_left₀ hNon hE 2).trans_eq ?_⟩
  dsimp [A]
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]

variable {M:ℕ → Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2 ≤ n}

set_option maxHeartbeats 3000000 in
/-- Original Prop. 5.3 for the angular=A (constant profile) case:
the grouped radius-ηr error supremum costs O(ησ), not a circular
o(σ) assertion from the angular-pair lemma. The estimate is uniform
in η and comes solely from growth and the selected f band energy. -/
theorem selected_projectorAngular_error_sup (T:ActualSelectedSamplingFrame P hn)
    {C:ℝ}(hC:0 ≤ C):
    let Q:=P.filtered (show 0<n by omega)
    ∃ η₀ K:ℝ,0<η₀∧0<K∧∀η,0<η → η ≤ η₀ → 
      ∀ᶠ i in atTop,
      (∀ j ∈ T.F.I i,BddAbove (incrementErrorSet (Q.M i) (Q.c i)
        (fun q:S=>angularIncrementSelectedErr T i j (fun _=>1) q) (η*T.F.r i j) C))∧
      (∑j ∈ T.F.I i,(incrementErrorSup (Q.M i) (Q.c i)
        (fun q:S=>angularIncrementSelectedErr T i j (fun _=>1) q) (η*T.F.r i j) C)^2) ≤ K*η*Q.σ i := by
  let Q:=P.filtered (show 0<n by omega)
  obtain ⟨b₀,K₀,hb₀,hK₀,hGrowth⟩:=angularActual_growth T
  obtain ⟨F,hF,hEnergy⟩:=projectorAngular_support_energy (n:=n) (hn:=hn) T
  obtain ⟨K,hK,hBound⟩:=projectorAngular_error_sup_scale n
  have hW:0<W:=roundVolume_mass_pos n
  let η₀:=min b₀ (1/8)
  let D:=K*((1+C)*K₀)*(16*W⁻¹)
  have hD:0<D:=by dsimp[D];positivity
  refine ⟨η₀,D*(F+1),lt_min hb₀ (by norm_num),by positivity,?_⟩
  intro η hη hη₀
  filter_upwards [eventually_ge_atTop T.G.N] with i hi
  let E j:=incrementErrorSup (Q.M i) (Q.c i) (fun q:S=>angularIncrementSelectedErr T i j (fun _=>1) q) (η*T.F.r i j) C
  let G j:=∫q in angularActualSupport T i j,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i
  have hκi:0<Q.κ i:=P.hκ i
  have hBound' j (hj:j ∈ T.F.I i):
      BddAbove (incrementErrorSet (Q.M i) (Q.c i) (fun q:S=>angularIncrementSelectedErr T i j (fun _=>1) q) (η*T.F.r i j) C)∧
      E j^2 ≤ D*η*Q.σ i*G j:=by
    let r:=T.F.r i j
    let κ:=K₀*(Q.σ i/r)/Q.κ i
    let R:=η*r
    let Err:S → V:=fun q=>angularIncrementSelectedErr T i j (fun _=>1) q
    let Wall:=angularActualSupport T i j
    have hr:0<r:=(T.F.scale i j hj).1
    have hR:0<R:=mul_pos hη hr
    have hRsmall:R ≤ 1/8:= (mul_le_mul_of_nonneg_right (hη₀.trans (min_le_right _ _)) hr.le).trans
      ((mul_le_mul_of_nonneg_left (T.F.scale i j hj).2 (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq (mul_one _))
    have hκ:0 ≤ κ:=div_nonneg (mul_nonneg hK₀.le (div_nonneg (Q.hσ i).le hr.le)) hκi.le
    have hG(q:V)(hq:q ∈ Wall)(s:ℝ)(hs:0<s)(hsR:s ≤ 6*R):
        surfaceMeasure (Q.M i) (ball q s) ≤ ENNReal.ofReal (κ*s^n):=by
      have hsr:s ≤ 6*b₀*r:=hsR.trans (by dsimp [R];nlinarith only [mul_le_mul_of_nonneg_right (hη₀.trans (min_le_left _ _)) hr.le])
      have hg':Q.area i (ball q s) ≤ ENNReal.ofReal (K₀*(Q.σ i/r)*s^n):=by
        refine ((hGrowth i hi j hj).2 q hq s hs hsr).trans_eq ?_
        congr 1
        change K₀*Q.σ i/r*s^n=K₀*(Q.σ i/r)*s^n
        ring
      have hh:=increment_selected_unweighted_growth P hn i
        (mul_nonneg (mul_nonneg hK₀.le (div_nonneg (Q.hσ i).le hr.le)) (pow_nonneg hs.le n)) hg' 
      refine hh.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      dsimp[κ];ring
    obtain ⟨hMem,hSupp,hNorm⟩:=projectorAngular_error_energy (n:=n) (hn:=hn) T i j hj
    obtain ⟨hB,_,hE⟩:=hBound (Q.hM i) (Q.hc i) (angularActual_measurable T i j).1
      (angularActual_measurable T i j).2.1 hR hRsmall hκ hC hG Err hMem hSupp
    refine ⟨hB,hE.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq ?_
    dsimp [κ,R,D,G]
    field_simp [hκi.ne',hr.ne']
    ring
  refine ⟨fun j hj=>(hBound' j hj).1,?_⟩
  calc
    _ ≤ ∑j ∈ T.F.I i,D*η*Q.σ i*G j:=Finset.sum_le_sum fun j hj=>(hBound' j hj).2
    _=D*η*Q.σ i*(∑j ∈ T.F.I i,G j):=by rw [Finset.mul_sum]
    _ ≤ D*η*Q.σ i*F:=mul_le_mul_of_nonneg_left (hEnergy i) (mul_nonneg (mul_nonneg hD.le hη.le) (Q.hσ i).le)
    _ ≤ D*(F+1)*η*Q.σ i:=by nlinarith only [mul_pos (mul_pos hD hη) (Q.hσ i)]

end YauGap.Rotation
