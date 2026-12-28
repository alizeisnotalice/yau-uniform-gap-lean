module

public import YauGap.Normalization.ScalarSardChart

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Function TopologicalSpace
open scoped ContDiff Topology ENNReal NNReal

namespace YauGap.Normalization

universe u

/-- A polynomial differentiability budget sufficient for the scalar
critical-value theorem in dimension d. -/
def scalarSardOrder (d : ℕ) : ℕ := (d+1)^2

def scalarCriticalSet {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℝ) (U : Set E) : Set E :=
  {x∈U | fderiv ℝ f x=0}

private theorem scalar_stratum_local
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d j : ℕ} (hE : Module.finrank ℝ E=d) (hj₀ : 0<j) (hj : j<d)
    (IH : ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
      Module.finrank ℝ F=d-1 → ∀ (f : F→ℝ) (U : Set F), IsOpen U →
        ContDiffOn ℝ (scalarSardOrder (d-1):ℕ∞ω) f U → volume (f '' scalarCriticalSet f U)=0)
    {f : E→ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (scalarSardOrder d:ℕ∞ω) f U)
    {s : Set E} (hs : s⊆scalarCriticalSet f U)
    (hflat : ∀ y∈s, iteratedFDeriv ℝ j f y=0)
    (hnonflat : ∀ y∈s, iteratedFDeriv ℝ (j+1) f y≠0) (x : E) (hx : x∈s) :
    ∃ t∈𝓝[s] x, volume (f '' (s∩t))=0 := by
  classical
  let k := scalarSardOrder (d-1)
  have hk : 0<k := by dsimp [k,scalarSardOrder]; positivity
  have hkj : k+j≤scalarSardOrder d := by
    dsimp [k,scalarSardOrder]
    have hh : d-1+1=d := by omega
    rw [hh]
    nlinarith
  have hfx := (hf x (hs hx).1).contDiffAt (hU.mem_nhds (hs hx).1)
  obtain ⟨v,hv⟩ : ∃ v : Fin (j+1)→E, iteratedFDeriv ℝ (j+1) f x v≠0 := by
    by_contra! h
    apply hnonflat x hx
    ext v
    exact h v
  let g : E→ℝ := fun y => iteratedFDeriv ℝ j f y (Fin.tail v)
  have hg : ContDiffAt ℝ (k:ℕ∞ω) g x := by
    have h := hfx.iteratedFDeriv_right (m := (k:ℕ∞ω)) (i:=j) (by exact_mod_cast hkj)
    let e : (E [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ({toFun := fun T => T (Fin.tail v)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl} : (E [×j]→L[ℝ] ℝ) →ₗ[ℝ] ℝ).mkContinuous
          (∏ i, ‖Fin.tail v i‖) (fun T=>by
            change ‖T (Fin.tail v)‖ ≤ (∏ i, ‖Fin.tail v i‖)*‖T‖
            simpa only [mul_comm] using T.le_opNorm (Fin.tail v))
    exact e.contDiff.contDiffAt.comp x h
  have hgx : g x=0 := by simp [g,hflat x hx]
  have hgs : ∀ y∈s, g y=g x := by intro y hy; simp [g,hflat y hy,hgx]
  have hgn : fderiv ℝ g x≠0 := by
    intro he
    have hdiff := hfx.differentiableAt_iteratedFDeriv (m := j) (by
      exact_mod_cast (show j<scalarSardOrder d by dsimp [scalarSardOrder]; nlinarith))
    have h := hdiff.iteratedFDeriv_succ_apply_left' (m := v)
    rw [show (fun y => iteratedFDeriv ℝ j f y (Fin.tail v))=g by rfl,he] at h
    exact hv (by simpa using h)
  let L := fderiv ℝ g x
  have hL : L.toLinearMap≠0 := by
    intro h
    apply hgn
    ext z
    exact DFunLike.congr_fun h z
  have hDim : Module.finrank ℝ L.ker=d-1 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hL
    change Module.finrank ℝ L.ker+1=Module.finrank ℝ E at h
    omega
  obtain ⟨ψ,hψ₀,hψ,hCover⟩ := scalar_level_chart hk hg hgn
  let F := L.ker
  let G : F→ℝ := f∘ψ
  have hG : ContDiffAt ℝ (k:ℕ∞ω) G 0 := by
    have hfx' : ContDiffAt ℝ (k:ℕ∞ω) f (ψ 0) := by
      rw [hψ₀]
      exact hfx.of_le (by exact_mod_cast (show k≤scalarSardOrder d by omega))
    exact hfx'.comp 0 hψ
  have hgNear := hG.eventually (by simp)
  have hψNear := hψ.eventually (by simp)
  have hNear : ∀ᶠ z in 𝓝 (0:F), ContDiffAt ℝ (k:ℕ∞ω) G z ∧ ContDiffAt ℝ (k:ℕ∞ω) ψ z :=
    hgNear.and hψNear
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hNear
  let V : Set F := ball 0 r
  have hV : V∈𝓝 (0:F) := ball_mem_nhds _ hr
  have hGOn : ContDiffOn ℝ (k:ℕ∞ω) G V := fun z hz => (hball hz).1.contDiffWithinAt
  have hν := IH F hDim G V isOpen_ball hGOn
  have hLoc := hCover V hV
  let t : Set E := {y | g y=g x → ∃ z∈V, ψ z=y}
  have ht : t∈𝓝 x := hLoc
  refine ⟨t,mem_nhdsWithin_of_mem_nhds ht,measure_mono_null ?_ hν⟩
  rintro w ⟨y,hy,rfl⟩
  obtain ⟨z,hz,he⟩ := hy.2 (hgs y hy.1)
  have hycrit : fderiv ℝ f y=0 := (hs hy.1).2
  have hyU : y∈U := (hs hy.1).1
  have hdf : DifferentiableAt ℝ f (ψ z) := by
    rw [he]
    exact ((hf y hyU).contDiffAt (hU.mem_nhds hyU)).differentiableAt (by
      exact_mod_cast (show scalarSardOrder d≠0 by dsimp [scalarSardOrder]; positivity))
  have hdψ : DifferentiableAt ℝ ψ z := (hball hz).2.differentiableAt (by exact_mod_cast hk.ne')
  have hcrit : fderiv ℝ G z=0 := by
    change fderiv ℝ (f∘ψ) z=0
    rw [fderiv_comp z hdf hdψ,he,hycrit,ContinuousLinearMap.zero_comp]
  exact ⟨z,⟨hz,hcrit⟩,by simp [G,he]⟩

/-- Scalar Morse–Sard via a true dimension induction. The flat stratum is
handled separately by the Hölder/Hausdorff estimate; all other strata are
covered by countably many actual smooth level charts of dimension d−1. -/
theorem scalar_sard_finite :
    ∀ (d : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E=d → ∀ (f : E→ℝ) (U : Set E), IsOpen U →
        ContDiffOn ℝ (scalarSardOrder d:ℕ∞ω) f U → volume (f '' scalarCriticalSet f U)=0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d IH =>
    intro E _ _ _ hE f U hU hf
    classical
    let S := scalarCriticalSet f U
    let T : Set E := {x∈S | ∀ j, 0<j → j<d+1 → iteratedFDeriv ℝ j f x=0}
    let A (j : ℕ) : Set E := {x∈S | 0<j ∧ j<d ∧ iteratedFDeriv ℝ j f x=0 ∧ iteratedFDeriv ℝ (j+1) f x≠0}
    have hT : volume (f '' T)=0 := by
      apply scalar_flat_image_zero hU (hf.of_le ?_) (m:=d+1) (by omega) T
      · intro x hx
        exact hx.1.1
      · intro x hx
        exact hx.2
      · exact_mod_cast (show d+1≤scalarSardOrder d by dsimp [scalarSardOrder]; nlinarith)
    have hA (j : ℕ) : volume (f '' A j)=0 := by
      by_cases hj : 0<j ∧ j<d
      · have hsmall : d-1<d := by omega
        have hLocal := scalar_stratum_local hE hj.1 hj.2 (IH (d-1) hsmall) hU hf
          (s:=A j) (fun y hy => hy.1) (fun y hy=>hy.2.2.2.1) (fun y hy=>hy.2.2.2.2)
        choose! t ht hzero using hLocal
        obtain ⟨B,hB,hBc,hcover⟩ := countable_cover_nhdsWithin ht
        have hsub : f '' A j ⊆ ⋃ x∈B, f '' (A j∩t x) := by
          rintro w ⟨y,hy,rfl⟩
          obtain ⟨x,hx,hyt⟩ := mem_iUnion₂.mp (hcover hy)
          exact mem_iUnion₂.mpr ⟨x,hx,⟨y,⟨hy,hyt⟩,rfl⟩⟩
        exact measure_mono_null hsub ((measure_biUnion_null_iff hBc).mpr fun x hx=>hzero x (hB hx))
      · have he : A j=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact hj ⟨hx.2.1,hx.2.2.1⟩
        simp [he]
    have hcover : S⊆T∪⋃ j,A j := by
      intro x hx
      by_cases h : ∀ j, 0<j → j<d+1 → iteratedFDeriv ℝ j f x=0
      · exact Or.inl ⟨hx,h⟩
      · push_neg at h
        obtain ⟨j,hj₀,hjd,hjn⟩ := h
        let P (i : ℕ) : Prop := 0 < i ∧ i < d+1 ∧ iteratedFDeriv ℝ i f x ≠ 0
        have hex : ∃ i,P i := ⟨j,hj₀,hjd,hjn⟩
        let r := Nat.find hex
        have hr := Nat.find_spec hex
        have hr₁ : 1<r := by
          have h₁ : iteratedFDeriv ℝ 1 f x=0 := by
            apply norm_eq_zero.mp
            rw [norm_iteratedFDeriv_one,hx.2,norm_zero]
          by_contra! hbad
          have : r=1 := by omega
          have hn : iteratedFDeriv ℝ r f x≠0 := hr.2.2
          rw [this] at hn
          exact hn h₁
        have hPrev : iteratedFDeriv ℝ (r-1) f x=0 := by
          by_contra hn
          have hh : P (r-1) := ⟨by omega,by omega,hn⟩
          have := Nat.find_min' hex hh
          omega
        apply Or.inr
        refine mem_iUnion.mpr ⟨r-1,hx,by omega,by omega,hPrev,?_⟩
        rw [show r-1+1=r by omega]
        exact hr.2.2
    apply measure_mono_null (image_mono hcover)
    rw [image_union,image_iUnion]
    exact measure_union_null hT (measure_iUnion_null hA)

end YauGap.Normalization
