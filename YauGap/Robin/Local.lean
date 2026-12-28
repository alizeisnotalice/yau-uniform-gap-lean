module

public import YauGap.Robin.Test
public import YauGap.Robin.Pullback
public import YauGap.Robin.Data

/-! # Local transmission identity for a strong paired limit -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Topology Metric
open scoped ContDiff

namespace YauGap.Robin

open Regularity Harmonic Geometry Extension Resolvent

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
    {M : Set (E (n+2))} {K U : Set (E (n+1))} {X : E (n+1) → E ((n+1)+2)}
    {j : Fin (n+1)} {D : Set (E n)} {φ : E (n+1) → ℝ}
    {G : E ((n+1)+2) → ℝ} {hM : Hypersurface M} {u : ScalarL2 M}
    {s : ℝ} {b : E (n+2) → ℝ} [CompactSpace K] [CompactSpace D]

def Data.localSeq (w : Data hM s b u) (i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2))
    (X : E (n+1) → E ((n+1)+2)) (k : ℕ) : E (n+1) → ℝ :=
  roundLift i (w.seq k) ∘ X

theorem Data.local_limit (w : Data hM s b u)
    (hi : i '' unitSphere n = equator (n+1))
    (hX : Patch (equator (n+1)) U X) (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    (hK : K ⊆ U) (hD : D = coordinateFaceLinear j ⁻¹' K) :
    ∃ p : PairSpace K D,
      Tendsto (fun k => pairL2 K D (coordinateFaceLinear j) (w.localSeq i X k)) atTop (𝓝 p) := by
  have hE := hypersurface_equator (n+1) (Nat.succ_pos n)
  obtain ⟨a,v,ha,hv⟩ := equator_limit (f := 0) hi hE (isCompact_unitSphere n).measurableSet
    w.smooth (fun _ _ h => h.2) w.jetLimit
  obtain ⟨p,hp⟩ := exists_pullback_limit hE hX hK (fun k => roundLift i (w.seq k))
    (fun k => smooth_roundLift i (w.smooth k)) ha hv
  have hY := patch_wallChart hi hM hX hplane
  have hsub : D ⊆ coordinateFaceLinear j ⁻¹' U := by rw [hD]; exact preimage_mono hK
  obtain ⟨q,hq⟩ := wall_pullback_limit hM hY hsub w.seq w.smooth w.traceLimit
  refine ⟨WithLp.toLp 2 (p,q),?_⟩
  exact ((WithLp.prod_continuous_toLp 2 (JetSpace K) (ValueSpace D)).tendsto (p,q)).comp
    (hp.prodMk_nhds hq)

theorem Data.local_trace (w : Data hM s b u)
    (hi : i '' unitSphere n = equator (n+1))
    (hX : Patch (equator (n+1)) U X) (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    (hK : K ⊆ U) (hD : D = coordinateFaceLinear j ⁻¹' K) {p : PairSpace K D}
    (hp : Tendsto (fun k => pairL2 K D (coordinateFaceLinear j) (w.localSeq i X k)) atTop (𝓝 p)) :
    ∀ᵐ x : D ∂jetMeasure D, p.snd x = u (wallChart i X j x) := by
  have hY := patch_wallChart hi hM hX hplane
  have hsub : D ⊆ coordinateFaceLinear j ⁻¹' U := by rw [hD]; exact preimage_mono hK
  exact wall_pullback_ae hM hY hsub w.seq w.smooth
    (((trace K D).continuous.tendsto p).comp hp) w.traceLimit

def load (K : Set (E (n+1))) (D : Set (E n)) [CompactSpace D]
    (Y : E n → E (n+2)) (b : E (n+2) → ℝ) : PairSpace K D →L[ℝ] ℝ :=
  (wallMass D Y (valL2 D (b ∘ Y))).comp (trace K D)

theorem Data.local_test (w : Data hM s b u)
    (hi : i '' unitSphere n = equator (n+1)) (hb : ContDiff ℝ ∞ b)
    (hX : Patch (equator (n+1)) U X) (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    (hK : K ⊆ U) (hD : D = coordinateFaceLinear j ⁻¹' K) {p : PairSpace K D}
    (hp : Tendsto (fun k => pairL2 K D (coordinateFaceLinear j) (w.localSeq i X k)) atTop (𝓝 p))
    (hφ : ContDiff ℝ ∞ φ) (hsup : tsupport φ ⊆ interior K) :
    form K D s X (wallChart i X j) p (pairL2 K D (coordinateFaceLinear j) φ) =
      load K D (wallChart i X j) b (pairL2 K D (coordinateFaceLinear j) φ) := by
  have hE := hypersurface_equator (n+1) (Nat.succ_pos n)
  obtain ⟨G,hG,he,hs⟩ := exists_chart_test hE hX (isCompact_iff_compactSpace.mpr inferInstance)
    hK φ hφ hsup
  let A := coordinateFaceLinear j
  let Y := wallChart i X j
  let B := form K D s X Y
  have hw {a : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) :=
    wall_test_pairing hM hi hX hplane hK hD hφ hG he hs ha
  change B p (pairL2 K D A φ) = wallMass D Y (valL2 D (b ∘ Y)) (valL2 D (φ ∘ A))
  rw [show wallMass D Y (valL2 D (b ∘ Y)) (valL2 D (φ ∘ A)) = _ from hw hb]
  refine tendsto_nhds_unique ((((B.flip (pairL2 K D A φ)).continuous).tendsto p).comp hp)
    ((w.equator_test hi hG).congr fun k => ?_)
  change _ = s * helmholtz K X 0 (jetL2 K (roundLift i (w.seq k) ∘ X)) (jetL2 K φ)
    + wallMass D (wallChart i X j) (valL2 D (w.seq k ∘ wallChart i X j))
      (valL2 D (φ ∘ coordinateFaceLinear j))
  rw [helmholtz_pullback_test hE hX hK 0 (smooth_roundLift i (w.smooth k)) hG he hs,
    hw (w.smooth k), zero_mul, sub_zero]

end YauGap.Robin
