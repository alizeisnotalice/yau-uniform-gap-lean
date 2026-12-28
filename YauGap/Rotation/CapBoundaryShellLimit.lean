module
public import YauGap.Rotation.CapBoundaryShellSphere

@[expose] public noncomputable section
open Set MeasureTheory Metric Real Filter MeasureTheory.Measure
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
local notation "S" => sphere (0:F) 1
local notation "T" y => (ℝ ∙ (y:F))ᗮ
local notation "ST" y => sphere (0:T y) 1

theorem capBoundaryShell_profile_tendsto (n:ℕ) (hn:1≤n)
    (b:OrthonormalBasis (Fin (n+2)) ℝ F) (y:S) {v:F}
    (hv:‖v‖=1) (hyv:⟪(y:F),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {τ:ℝ} (hτ:-1<τ) (hτ1:τ<1)
    {t:ℕ→ℝ} (ht:∀j,0<t j) (ht0:Tendsto t atTop (𝓝 0))
    {W:ℝ→ℝ} (hW:Continuous W) (hWs:∀ u∉Icc (0:ℝ) 1,W u=0)
    {g:S→ℝ} (hg:Continuous g) :
    Tendsto (fun j=>∫ x, W ((⟪(y:F),(x:F)⟫_ℝ-τ)/t j)/t j * g x ∂sphericalProbability F)
      atTop (𝓝 ((sphericalRadialAreaRatio F n * Real.sin (Real.arccos τ)^(n-1) *
        (∫ u in (0:ℝ)..1,W u)) *
        (∫ w:ST y,g (meridianSpherePoint y (Real.arccos τ) w) ∂sphericalProbability (T y)))) := by
  letI := capBoundaryShell_transverse_nontrivial y hv hyv
  let V := (volume:Measure ℝ).restrict (Ioc 0 1)
  haveI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]; exact ENNReal.ofReal_lt_top⟩
  let M := V.prod (sphericalProbability (T y))
  haveI : IsFiniteMeasure M := by dsimp [M]; infer_instance
  let H (r:ℝ) (p:ℝ×ST y):ℝ :=
    sphericalRadialAreaRatio F n * (W p.1 * Real.sin (Real.arccos (τ+r*p.1))^(n-1) *
      g (meridianSpherePoint y (Real.arccos (τ+r*p.1)) p.2))
  have hHC (r:ℝ):Continuous (H r):=by
    let A (p:ℝ×ST y):ℝ:=Real.arccos (τ+r*p.1)
    have hA:Continuous A:=Real.continuous_arccos.comp (continuous_const.add (continuous_const.mul continuous_fst))
    have hB:Continuous (fun p:ℝ×ST y=>meridianSpherePoint y (A p) p.2):=
      (continuous_meridianSpherePoint y).comp (hA.prodMk continuous_snd)
    exact continuous_const.mul (((hW.comp continuous_fst).mul ((Real.continuous_sin.comp hA).pow _)).mul (hg.comp hB))
  have hHt (p:ℝ×ST y):Continuous (fun r=>H r p):=by
    let A (r:ℝ):ℝ:=Real.arccos (τ+r*p.1)
    have hA:Continuous A:=Real.continuous_arccos.comp (continuous_const.add (continuous_id.mul continuous_const))
    have hB:Continuous (fun r=>meridianSpherePoint y (A r) p.2):=
      (continuous_meridianSpherePoint y).comp (hA.prodMk continuous_const)
    exact continuous_const.mul ((continuous_const.mul ((Real.continuous_sin.comp hA).pow _)).mul (hg.comp hB))
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨B,hB⟩:=isCompact_univ.bddAbove_image (f:=fun x:S=>‖g x‖) hg.norm.continuousOn
  obtain ⟨A,hA⟩:=isCompact_Icc.bddAbove_image (f:=fun u:ℝ=>‖W u‖) hW.norm.continuousOn
  have hWb (u:ℝ):‖W u‖≤max 0 A:=by
    by_cases hu:u∈Icc (0:ℝ) 1
    · exact (hA (mem_image_of_mem _ hu)).trans (le_max_right _ _)
    · simp [hWs u hu]
  have hgb (x:S):‖g x‖≤max 0 B:=(hB (mem_image_of_mem _ (mem_univ _))).trans (le_max_right _ _)
  have hbound (r:ℝ) (p:ℝ×ST y):‖H r p‖≤sphericalRadialAreaRatio F n*(max 0 A * max 0 B):=by
    have hs : ‖Real.sin (Real.arccos (τ+r*p.1))‖^(n-1)≤1:=pow_le_one₀ (norm_nonneg _) (by
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (Real.arccos (τ+r*p.1)))
    simp only [H,norm_mul,norm_pow,Real.norm_of_nonneg (sphericalRadialAreaRatio_pos n).le]
    apply mul_le_mul_of_nonneg_left _ (sphericalRadialAreaRatio_pos n).le
    exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hs).trans (hWb _)) (hgb _) (norm_nonneg _) (le_max_left _ _)
  have hI (r:ℝ):Integrable (H r) M :=
    Integrable.of_bound (hHC r).aestronglyMeasurable _ (ae_of_all _ (hbound r))
  have hlim : Tendsto (fun j=>∫ p,H (t j) p ∂M) atTop (𝓝 (∫ p,H 0 p ∂M)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>sphericalRadialAreaRatio F n*(max 0 A * max 0 B))
    · exact fun j=>(hHC (t j)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun j=>ae_of_all _ (hbound (t j))
    · exact ae_of_all _ fun p=>(hHt p).continuousAt.tendsto.comp ht0
  have hEq (r:ℝ) : (∫ p,H r p ∂M)=
      ∫ w:ST y,(∫ u in (0:ℝ)..1,H r (u,w)) ∂sphericalProbability (T y):=by
    rw [show M=V.prod (sphericalProbability (T y)) from rfl, integral_prod_symm _ (hI r)]
    simp only [V,intervalIntegral.integral_of_le zero_le_one]
  have hbig : ∀ᶠ j in atTop,τ+t j<1:=by
    filter_upwards [ht0 (gt_mem_nhds (show 0<1-τ by linarith))] with j hj
    change t j < 1-τ at hj
    linarith
  have hEvent : (fun j=>∫ p,H (t j) p ∂M)=ᶠ[atTop]
      (fun j=>∫ x,W ((⟪(y:F),(x:F)⟫_ℝ-τ)/t j)/t j*g x ∂sphericalProbability F):=by
    filter_upwards [hbig] with j hj
    rw [hEq]
    exact (capBoundaryShell_sphere n hn b y hv hyv (ν:=ν) hτ (ht j) hj hW hWs hg).symm
  have h0 : (∫ p,H 0 p ∂M)=
      (sphericalRadialAreaRatio F n * Real.sin (Real.arccos τ)^(n-1) *
        (∫ u in (0:ℝ)..1,W u)) *
        (∫ w:ST y,g (meridianSpherePoint y (Real.arccos τ) w) ∂sphericalProbability (T y)):=by
    rw [hEq]
    have hinner (w:ST y):
        (∫ u in (0:ℝ)..1,H 0 (u,w))=
        (sphericalRadialAreaRatio F n * Real.sin (Real.arccos τ)^(n-1) *
          (∫ u in (0:ℝ)..1,W u)) * g (meridianSpherePoint y (Real.arccos τ) w):=by
      have hh :(fun u=>H 0 (u,w))=fun u=>(sphericalRadialAreaRatio F n *
        Real.sin (Real.arccos τ)^(n-1) * g (meridianSpherePoint y (Real.arccos τ) w))*W u:=by
        funext u
        simp only [H,zero_mul,add_zero]
        ring
      rw [hh,intervalIntegral.integral_const_mul]
      ring
    simp_rw [hinner]
    rw [integral_const_mul]
  rw [h0] at hlim
  exact hlim.congr' hEvent

end YauGap.Rotation
