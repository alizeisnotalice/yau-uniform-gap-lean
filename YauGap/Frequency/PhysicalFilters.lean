module

public import YauGap.Frequency.PhysicalBridge

/-! # Exact ambient smooth filtered traces

These are full (including constants) physical surface resolvents, not the
centered abstract graph used in frequency selection. The same input h
and actual parameter σ/κ produce k,j,f,Xf,X²f. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Limit

variable {n : ℕ} {M : Set (E (n+2))}

/-- A smooth ambient function, with its boundary representative evaluated
only against the actual surface measure. -/
structure SmoothPhysicalTrace (n : ℕ) where
  value : E (n+2) → ℝ
  smooth : ContDiff ℝ ∞ value

namespace SmoothPhysicalTrace

def vec (hM : Hypersurface M) (u : SmoothPhysicalTrace n) : ScalarL2 M :=
  surfaceL2 hM u.value u.smooth.continuous

def resolvent (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t)
    (u : SmoothPhysicalTrace n) : SmoothPhysicalTrace n :=
  let hex := fullP_smooth hM hn ht u.smooth
  ⟨hex.choose,hex.choose_spec.choose⟩

theorem vec_resolvent (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t)
    (u : SmoothPhysicalTrace n) :
    (resolvent hM hn ht u).vec hM = fullP hM t (u.vec hM) :=
  (fullP_smooth hM hn ht u.smooth).choose_spec.choose_spec

def residual (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t)
    (u : SmoothPhysicalTrace n) : SmoothPhysicalTrace n :=
  let hex := fullR_smooth hM hn ht u.smooth
  ⟨hex.choose,hex.choose_spec.choose⟩

theorem vec_residual (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t)
    (u : SmoothPhysicalTrace n) :
    (residual hM hn ht u).vec hM = fullR hM t (u.vec hM) :=
  (fullR_smooth hM hn ht u.smooth).choose_spec.choose_spec

def scale (b : ℝ) (u : SmoothPhysicalTrace n) : SmoothPhysicalTrace n :=
  ⟨fun y => b*u.value y,contDiff_const.mul u.smooth⟩

theorem vec_scale (hM : Hypersurface M) (b : ℝ) (u : SmoothPhysicalTrace n) :
    (scale b u).vec hM = b • u.vec hM :=
  surfaceL2_mul hM u.smooth.continuous b

theorem vec_resolvent_iterate (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (k : ℕ) (u : SmoothPhysicalTrace n) :
    ((resolvent hM hn ht)^[k] u).vec hM = (fullP hM t)^[k] (u.vec hM) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',vec_resolvent,ih,Function.iterate_succ_apply']

theorem vec_residual_iterate (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (k : ℕ) (u : SmoothPhysicalTrace n) :
    ((residual hM hn ht)^[k] u).vec hM = (fullR hM t)^[k] (u.vec hM) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',vec_residual,ih,Function.iterate_succ_apply']

end SmoothPhysicalTrace

/-- The actual polynomial symbol 4^p x^a(1-x)^b in the full surface resolvent. -/
def physicalFilterVec (hM : Hypersurface M) (t : ℝ) (p a b : ℕ) (x : ScalarL2 M) :
    ScalarL2 M :=
  (4:ℝ)^p • (fullP hM t)^[a] ((fullR hM t)^[b] x)

def physicalFilter (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t)
    (p a b : ℕ) (u : SmoothPhysicalTrace n) : SmoothPhysicalTrace n :=
  SmoothPhysicalTrace.scale ((4:ℝ)^p)
    ((SmoothPhysicalTrace.resolvent hM hn ht)^[a]
      ((SmoothPhysicalTrace.residual hM hn ht)^[b] u))

theorem physicalFilter_vec (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t)
    (p a b : ℕ) (u : SmoothPhysicalTrace n) :
    (physicalFilter hM hn ht p a b u).vec hM =
      physicalFilterVec hM t p a b (u.vec hM) := by
  unfold physicalFilter physicalFilterVec
  rw [SmoothPhysicalTrace.vec_scale,SmoothPhysicalTrace.vec_resolvent_iterate,
    SmoothPhysicalTrace.vec_residual_iterate]

theorem fullP_fullR_commute (hM : Hypersurface M) (t : ℝ) :
    Function.Commute (fullP hM t) (fullR hM t) := by
  have hR (x : ScalarL2 M) : fullR hM t x = x - fullP hM t x :=
    eq_sub_of_add_eq ((add_comm _ _).trans (full_split hM t x))
  intro x
  rw [hR x,map_sub,hR (fullP hM t x)]

theorem physicalFilterVec_succP (hM : Hypersurface M) (t : ℝ)
    (p a b : ℕ) (x : ScalarL2 M) :
    physicalFilterVec hM t p (a+1) b x = fullP hM t (physicalFilterVec hM t p a b x) := by
  unfold physicalFilterVec
  rw [map_smul,Function.iterate_succ_apply']

theorem physicalFilterVec_succR (hM : Hypersurface M) (t : ℝ)
    (p a b : ℕ) (x : ScalarL2 M) :
    physicalFilterVec hM t p a (b+1) x = fullR hM t (physicalFilterVec hM t p a b x) := by
  unfold physicalFilterVec
  rw [map_smul,Function.iterate_succ_apply']
  exact congrArg ((4:ℝ)^p • ·) (((fullP_fullR_commute hM t).symm.iterate_right a)
    ((fullR hM t)^[b] x)).symm

/-- The actual full normal graph under one step of the adjacent power trade,
with the surface normal parameter converted to σ/κ. -/
theorem physicalFilterVec_normalPair (hM : Hypersurface M) {κ σ : ℝ}
    (hκ : 0<κ) (hσ : 0<σ) (p a b : ℕ) (x : ScalarL2 M) :
    IsNormalPair hM (physicalFilterVec hM (σ/κ) p (a+1) b x)
      ((κ/σ) • physicalFilterVec hM (σ/κ) p a (b+1) x) := by
  rw [physicalFilterVec_succP,physicalFilterVec_succR]
  exact adjacent_normal_pair hM hκ hσ _

theorem physicalFilter_normalPair (hM : Hypersurface M) (hn : 0<n) {κ σ : ℝ}
    (hκ : 0<κ) (hσ : 0<σ) (p a b : ℕ) (u : SmoothPhysicalTrace n) :
    IsNormalPair hM
      ((physicalFilter hM hn (div_pos hσ hκ) p (a+1) b u).vec hM)
      ((κ/σ) • (physicalFilter hM hn (div_pos hσ hκ) p a (b+1) u).vec hM) := by
  rw [physicalFilter_vec,physicalFilter_vec]
  exact physicalFilterVec_normalPair hM hκ hσ p a b _

/-- V5's exact five adjacent filtered traces, from a single input h.
The shifts of p=n+8 below give precisely the displayed symbols. -/
def filterK (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t) :=
  physicalFilter hM hn ht (n+8) (n+10) (n+6)
def filterJ (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t) :=
  physicalFilter hM hn ht (n+8) (n+9) (n+7)
def filterF (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t) :=
  physicalFilter hM hn ht (n+8) (n+8) (n+8)
def filterXF (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t) :=
  physicalFilter hM hn ht (n+8) (n+7) (n+9)
def filterXXF (hM : Hypersurface M) (hn : 0<n) {t : ℝ} (ht : 0<t) :=
  physicalFilter hM hn ht (n+8) (n+6) (n+10)

theorem filtered_adjacent_pairs (hM : Hypersurface M) (hn : 0<n) {κ σ : ℝ}
    (hκ : 0<κ) (hσ : 0<σ) (u : SmoothPhysicalTrace n) :
    let ht := div_pos hσ hκ
    let k := filterK hM hn ht u
    let j := filterJ hM hn ht u
    let f := filterF hM hn ht u
    let xf := filterXF hM hn ht u
    let xxf := filterXXF hM hn ht u
    IsNormalPair hM (k.vec hM) ((κ/σ) • j.vec hM) ∧
    IsNormalPair hM (j.vec hM) ((κ/σ) • f.vec hM) ∧
    IsNormalPair hM (f.vec hM) ((κ/σ) • xf.vec hM) ∧
    IsNormalPair hM (xf.vec hM) ((κ/σ) • xxf.vec hM) := by
  exact ⟨physicalFilter_normalPair hM hn hκ hσ (n+8) (n+9) (n+6) u,
    physicalFilter_normalPair hM hn hκ hσ (n+8) (n+8) (n+7) u,
    physicalFilter_normalPair hM hn hκ hσ (n+8) (n+7) (n+8) u,
    physicalFilter_normalPair hM hn hκ hσ (n+8) (n+6) (n+9) u⟩

end YauGap.Frequency
