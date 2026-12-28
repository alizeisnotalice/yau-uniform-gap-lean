module

public import YauGap.Regularity.Jet
public import YauGap.Regularity.IntegratedForm
public import YauGap.Regularity.Family
public import YauGap.Green.Gradient

/-! # The pulled-back Helmholtz form -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Filter Function Set Geometry Green
open scoped ContDiff Topology InnerProductSpace Matrix

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}

def valueSlot : Jet n →L[ℝ] ℝ := WithLp.fstL 2 ℝ _ _

def derivativeSlot (i : Fin n) : Jet n →L[ℝ] ℝ :=
  (innerSL ℝ (coordinateVector i)).comp (WithLp.sndL 2 ℝ _ _)

theorem valueSlot_jet (f : E n → ℝ) (x : E n) : valueSlot (jet f x) = f x := rfl

theorem derivativeSlot_jet (i : Fin n) (f : E n → ℝ) (x : E n) :
    derivativeSlot i (jet f x) = fderiv ℝ f x (coordinateVector i) := by
  change ⟪coordinateVector i, gradient f x⟫_ℝ = _
  rw [real_inner_comm, inner_gradient_left]

/-- Volume-weighted inverse metric. -/
def leading (X : E n → E (n+2)) (i j : Fin n) (x : E n) : ℝ :=
  Area.jacobian X x * (metric X x)⁻¹ i j

def zeroth (X : E n → E (n+2)) (a : ℝ) (x : E n) : ℝ :=
  Area.jacobian X x * a

def restrictC (K : Set (E n)) (b : E n → ℝ) : C(K, ℝ) :=
  ContinuousMap.mkD (K.domRestrict b) 0

theorem smooth_leading (h : Patch M U X) {x : E n} (hx : x ∈ U) (i j : Fin n) :
    ContDiffAt ℝ ∞ (leading X i j) x :=
  (smooth_jacobian h hx).mul (smooth_inverse_metric_entry h hx i j)

theorem smooth_zeroth (h : Patch M U X) {x : E n} (hx : x ∈ U) (a : ℝ) :
    ContDiffAt ℝ ∞ (zeroth X a) x :=
  (smooth_jacobian h hx).mul contDiffAt_const

variable [CompactSpace K]

/-- On coordinate jets this is the energy pairing minus the eigenvalue
times the mass pairing. -/
def helmholtz (K : Set (E n)) [CompactSpace K] (X : E n → E (n+2)) (a : ℝ) :
    Bilin (JetSpace K) :=
  (∑ i, ∑ j, integratedForm (jetMeasure K) (derivativeSlot j) (derivativeSlot i)
    (restrictC K (leading X i j))) -
    integratedForm (jetMeasure K) valueSlot valueSlot (restrictC K (zeroth X a))

def jetPairing (X : E n → E (n+2)) (a : ℝ) (x : E n) (p q : Jet n) : ℝ :=
  (∑ i, ∑ j, leading X i j x * derivativeSlot j p * derivativeSlot i q) -
    zeroth X a x * valueSlot p * valueSlot q

theorem integratedForm_jetL2 {f g b : E n → ℝ}
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x)
    (hb : ContinuousOn b K) (L R : Jet n →L[ℝ] ℝ) :
    integratedForm (jetMeasure K) L R (restrictC K b) (jetL2 K f) (jetL2 K g) =
      ∫ x in K, b x * L (jet f x) * R (jet g x) := by
  rw [integratedForm_apply, ← integral_jetMeasure K]
  apply integral_congr_ae
  filter_upwards [jetL2_ae hf, jetL2_ae hg] with x hx hy
  rw [hx, hy, restrictC, ContinuousMap.mkD_apply_of_continuousOn hb]


theorem helmholtz_jetL2 (h : Patch M U X) (hk : K ⊆ U) (a : ℝ)
    {f g : E n → ℝ} (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) :
    helmholtz K X a (jetL2 K f) (jetL2 K g) =
      ∫ x in K, jetPairing X a x (jet f x) (jet g x) := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hl (i j) : ContinuousOn (leading X i j) K :=
    fun x hx => (smooth_leading h (hk hx) i j).continuousAt.continuousWithinAt
  have hz : ContinuousOn (zeroth X a) K :=
    fun x hx => (smooth_zeroth h (hk hx) a).continuousAt.continuousWithinAt
  have hcf : ContinuousOn (jet f) K :=
    fun x hx => (continuousAt_jet (hf x hx)).continuousWithinAt
  have hcg : ContinuousOn (jet g) K :=
    fun x hx => (continuousAt_jet (hg x hx)).continuousWithinAt
  have hint {b : E n → ℝ} (hb : ContinuousOn b K) (L R : Jet n →L[ℝ] ℝ) :
      IntegrableOn (fun x => b x * L (jet f x) * R (jet g x)) K :=
    ((hb.mul (L.continuous.comp_continuousOn hcf)).mul
      (R.continuous.comp_continuousOn hcg)).integrableOn_compact hc
  let T := fun (i j : Fin n) (x : E n) =>
    leading X i j x * derivativeSlot j (jet f x) * derivativeSlot i (jet g x)
  have ht (i j) : IntegrableOn (T i j) K :=
    hint (hl i j) (derivativeSlot j) (derivativeSlot i)
  have hi (i : Fin n) : IntegrableOn (fun x => ∑ j, T i j x) K :=
    integrable_finsetSum _ fun j _ => ht i j
  have hall : IntegrableOn (fun x => ∑ i, ∑ j, T i j x) K :=
    integrable_finsetSum _ fun i _ => hi i
  simp only [helmholtz, _root_.sub_apply, _root_.sum_apply]
  rw [integratedForm_jetL2 hf hg hz]
  unfold jetPairing
  rw [integral_sub hall (hint hz valueSlot valueSlot), integral_finsetSum _ (fun i _ => hi i)]
  apply congrArg (· - _)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => ht i j)]
  exact Finset.sum_congr rfl fun j _ =>
    integratedForm_jetL2 hf hg (hl i j) (derivativeSlot j) (derivativeSlot i)

end YauGap.Regularity
