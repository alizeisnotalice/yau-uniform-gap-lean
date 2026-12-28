module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A uniform gap above n/2 toward Yau's conjecture

Statement of Theorem 1.1, Version 5. A hypersurface is represented by its image.
The charts are regular parametrizations by open subsets of Euclidean space.
All derivatives below are taken in these charts. Comparison statements use proof placeholders. -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace
open Set

namespace YauGap

/-- Euclidean space of dimension d. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {n : ℕ}

/-- A smooth chart with its inverse defined on a relatively open part of M. -/
def Patch (M : Set (E (n + 2))) (U : Set (E n)) (X : E n → E (n + 2)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ X U ∧
  (∀ u ∈ U, Function.Injective (fderiv ℝ X u)) ∧
  Topology.IsEmbedding (U.domRestrict X) ∧
  ∃ V : Set (E (n + 2)), IsOpen V ∧ X '' U = M ∩ V

/-- The induced metric in a regular parametrization. -/
def metric (X : E n → E (n + 2)) (u : E n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ (fun i => fderiv ℝ X u (EuclideanSpace.basisFun (Fin n) ℝ i))

/-- Orthogonal projection onto the range of the differential. -/
def tangent (X : E n → E (n + 2)) (u : E n) : E (n + 2) →L[ℝ] E (n + 2) :=
  (LinearMap.range (fderiv ℝ X u).toLinearMap).starProjection

/-- The metric contraction of the coordinate second derivatives, before
subtracting the Christoffel term. -/
def contract {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : E n → E (n + 2)) (u : E n) (f : E n → F) : F :=
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  ∑ i, ∑ j, (metric X u)⁻¹ i j • fderiv ℝ (fderiv ℝ f) u (e i) (e j)

/-- Trace of the Euclidean second fundamental form without dividing by n. -/
def normalTrace (X : E n → E (n + 2)) (u : E n) : E (n + 2) :=
  contract X u X - tangent X u (contract X u X)

/-- The spherical mean curvature vanishes when the trace of the Euclidean
second fundamental form has no component tangent to the unit sphere. -/
def Minimal (M : Set (E (n + 2))) : Prop :=
  ∀ U X, Patch M U X → ∀ u ∈ U,
    normalTrace X u - ⟪normalTrace X u, X u⟫_ℝ • X u = 0

/-- Closed, connected, smoothly embedded minimal hypersurface of the unit sphere.
Open chart domains encode the absence of boundary. -/
def Hypersurface (M : Set (E (n + 2))) : Prop :=
  IsCompact M ∧ IsConnected M ∧ (∀ x ∈ M, ‖x‖ = 1) ∧
  (∀ x ∈ M, ∃ U X, Patch M U X ∧ x ∈ X '' U) ∧ Minimal M

/-- Positive eigenvalues of minus the induced Laplace–Beltrami operator.
Only the restriction of f to M is used. In the chart, v is the unique contracted
Christoffel vector, determined by its image under the injective differential. -/
def positiveSpectrum (M : Set (E (n + 2))) : Set ℝ :=
  {a | 0 < a ∧ ∃ f : E (n + 2) → ℝ, (∃ x ∈ M, f x ≠ 0) ∧
    ∀ U X, Patch M U X → ContDiffOn ℝ ∞ (f ∘ X) U ∧ ∀ u ∈ U,
      ∃ v : E n, fderiv ℝ X u v = tangent X u (contract X u X) ∧
        -(contract X u (f ∘ X) - fderiv ℝ (f ∘ X) u v) = a * f (X u)}

/-- Theorem 1.1. A single strictly positive gap works for all the indicated
hypersurfaces in a fixed dimension. Existence of the first eigenvalue is included. -/
theorem uniform_gap :
    ∀ n : ℕ, 2 ≤ n → ∃ c : ℝ, 0 < c ∧ ∀ M : Set (E (n + 2)),
      Hypersurface M → ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧
        (n : ℝ) / 2 + c ≤ l := by
  sorry

namespace Frequency

open MeasureTheory Filter
open scoped MeasureTheory Topology ENNReal

/-- The unnormalized area measure on the embedded hypersurface. -/
def dA (M : Set (E (n+2))) : Measure (E (n+2)) :=
  (μHE[n] : Measure (E (n+2))).restrict M

def mass (M : Set (E (n+2))) : ℝ := (dA M).real univ

def probability (M : Set (E (n+2))) : Measure (E (n+2)) :=
  ENNReal.ofReal (mass M)⁻¹ • dA M

def dV (n : ℕ) : Measure (E (n+2)) :=
  (μHE[n+1] : Measure (E (n+2))).restrict {x | ‖x‖ = 1}

def sphereGradient (f : E (n+2) → ℝ) (x : E (n+2)) : E (n+2) :=
  gradient f x - ⟪gradient f x,x⟫_ℝ • x

def Laplacian (M : Set (E (n+2))) (u b : E (n+2) → ℝ) : Prop :=
  ∀ U X, Patch M U X → ∀ a ∈ U, ∃ v : E n,
    fderiv ℝ X a v = tangent X a (contract X a X) ∧
    contract X a (u ∘ X) - fderiv ℝ (u ∘ X) a v = b (X a)

/-- An algebraic finite sum of smooth modes in the prescribed positive band,
with equality of their restrictions to M. -/
def InBand (M : Set (E (n+2))) (b : ℝ) (u : E (n+2) → ℝ) : Prop :=
  ∃ w ∈ Submodule.span ℝ {f : E (n+2) → ℝ | ContDiff ℝ ∞ f ∧
    ∃ l ∈ Ioc (0 : ℝ) b, Laplacian M f (fun x => -(l * f x))}, EqOn w u M

/-- The weak equation for z = (1 + s |M| N)⁻¹ u. The same smooth approximants
give the trace z on M and the bulk gradient G on the sphere. -/
def Robin (M : Set (E (n+2))) (s : ℝ) (u z : E (n+2) → ℝ) : Prop :=
  ∃ G : E (n+2) → E (n+2), MemLp G 2 (dV n) ∧
    (∃ a : ℕ → E (n+2) → ℝ, (∀ k, ContDiff ℝ ∞ (a k)) ∧
      Tendsto (fun k => ∫ x, (a k x - z x)^2 ∂dA M) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ x, ‖sphereGradient (a k) x - G x‖^2 ∂dV n) atTop (𝓝 0)) ∧
    ∀ φ : E (n+2) → ℝ, ContDiff ℝ ∞ φ →
      s * mass M * (∫ x, ⟪G x, sphereGradient φ x⟫_ℝ ∂dV n) =
        ∫ x, (u x - z x) * φ x ∂dA M

/-- In the defect integral v represents (-Δ - n/2)u. With a centered u,
Green's formula identifies this integral with the centered quadratic form. -/
def Selected (M : ℕ → Set (E (n+2))) : Prop :=
  ∃ s : ℕ → ℝ, ∃ u v z : ℕ → E (n+2) → ℝ,
    (∀ i, 0 < s i ∧ ContDiff ℝ ∞ (u i) ∧ ContDiff ℝ ∞ (v i) ∧ ContDiff ℝ ∞ (z i) ∧
      (∫ x, u i x ∂probability (M i)) = 0 ∧ (∫ x, (u i x)^2 ∂probability (M i)) = 1 ∧
      InBand (M i) (3*(n:ℝ)/4) (u i) ∧
      Laplacian (M i) (u i) (fun x => -(v i x + (n:ℝ)/2 * u i x)) ∧
      Robin (M i) (s i) (u i) (z i)) ∧
    Tendsto (fun i => ∫ x, u i x * v i x ∂probability (M i)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, (2*z i x - u i x)^2 ∂probability (M i)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, (v i x)^2 ∂probability (M i)) atTop (𝓝 0)

/-- Lemma 2.1 with the indices of the given sequence unchanged. -/
theorem selection (hn : 2 ≤ n) (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (l : ℕ → ℝ) (hl : ∀ i, IsLeast (positiveSpectrum (M i)) (l i))
    (hlim : Tendsto l atTop (𝓝 ((n:ℝ)/2))) : Selected M := by
  sorry

/-- The common-tail version used in all later limiting arguments. -/
theorem selection_tail (hn : 2 ≤ n) (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (l : ℕ → ℝ) (hl : ∀ i, IsLeast (positiveSpectrum (M i)) (l i))
    (hlim : Tendsto l atTop (𝓝 ((n:ℝ)/2))) : ∃ k : ℕ, Selected (fun i => M (i+k)) := by
  sorry

end Frequency


namespace Contacts

variable {X : Type*} [MetricSpace X]

/-- The closed set over which the weighted distance is minimized. -/
def competitors (M : Set X) (v : X → ℝ) : Set X := M ∩ v ⁻¹' Ici (1 / 4)

/-- The cost of a single chord in Section 4. -/
def cost (v : X → ℝ) (L : ℝ) (x y : X) : ℝ :=
  dist x y * Real.exp (L * (1 - v y ^ 2))

/-- Weighted distance, used where the competitor set is nonempty. -/
def distance (M : Set X) (v : X → ℝ) (L : ℝ) (x : X) : ℝ :=
  sInf (cost v L x '' competitors M v)

/-- The chord Lipschitz assertion of Lemma 4.4. -/
theorem distance_lipschitz {M : Set X} {v : X → ℝ} {L : ℝ}
    (hM : IsCompact M) (hv : ContinuousOn v M)
    (hne : (competitors M v).Nonempty) (hL : 0 ≤ L) (x z : X) :
    |distance M v L x - distance M v L z| ≤ Real.exp L * dist x z := by
  sorry

/-- Contact conclusions in Corollary 4.5. The same choice of L works at all
centers and scales, including rotated points. The last implication controls
every contact length for any given small-chord threshold. -/
theorem admissible_contacts {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ (M : Set X) (v : X → ℝ) (x : X) (d : ℝ),
      IsCompact M → ContinuousOn v M → (∀ y ∈ M, v y ≤ 1) → 0 < d →
      (∀ y ∈ M, 0 < v y → c * d ≤ dist x y) →
      (∃ z ∈ M, 1 / 2 ≤ v z ∧ dist x z ≤ C * d) →
      (∃ y ∈ competitors M v, distance M v L x = cost v L x y) ∧
      c * d ≤ distance M v L x ∧ distance M v L x ≤ C * Real.exp (3 * L / 4) * d ∧
      ∀ y ∈ competitors M v, distance M v L x = cost v L x y →
        1 / 4 < v y ∧ dist x y ≤ C * Real.exp (3 * L / 4) * d ∧
        ∀ δ : ℝ, d < δ / (C * Real.exp (3 * L / 4)) → dist x y < δ := by
  sorry

end Contacts

namespace Limit

open MeasureTheory Filter Set Function Metric
open scoped ENNReal Topology MeasureTheory

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Test with values in the unit interval on compact subsets of D. -/
def LocalWeak (D : Set X) (μi : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ f : C(X, ℝ), HasCompactSupport f → tsupport f ⊆ D →
    (∀ x, f x ∈ Icc 0 1) →
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂μi i) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ))

end

variable {E : Type*} [NormedAddCommGroup E]

/-- Oscillation greater than a on a full open test ball intersected with D. -/
def Exc (U D : Set E) (w : E → ℝ) (r a : ℝ) : Set E :=
  {x | x ∈ U ∧ ∃ p ∈ D, ∃ q ∈ D, p ∈ ball x r ∧ q ∈ ball x r ∧ a < w p - w q}

variable [NormedSpace ℝ E] [MeasurableSpace E]

/-- The inner and outer intervals for affine line tests on a coordinate box. -/
structure LineBox (P : Type*) [MeasurableSpace P] (U D : Set E) where
  line : P → ℝ →ᵃ[ℝ] E
  meas : Measurable (fun z : P × ℝ => line z.1 z.2)
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  hab : a ≤ b
  hcd : c ≤ d
  inner : Icc c d ⊆ Ioo a b
  wide : ∀ p, Icc a b ⊆ line p ⁻¹' interior D
  narrow : ∀ p, line p ⁻¹' U ⊆ Ioo c d

namespace LineBox

variable {P : Type*} [MeasurableSpace P] {D U : Set E} (B : LineBox P U D)

/-- Slice-wise test for a negative distributional second derivative. -/
def action (τ : Measure P) (w φ : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (-(∫ t, (w ∘ B.line p) t * deriv (deriv (φ ∘ B.line p)) t)) ∂τ

end LineBox

/-- Section 6.5. A nonzero local weak limit, the diagonal sampling estimate
and the smooth-test trace formula in interior boxes cannot coexist. The
functions and measures have already been rescaled at the same centers. -/
theorem no_local_blowup {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [Fintype ι]
    {U D K : Set E} (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (μ : Measure E) [Measure.Regular μ] (μi : ℕ → Measure E)
    (hweak : LocalWeak D μi μ) (m : ℝ≥0∞) (hm : 0 < m)
    (hmass : ∀ᶠ i in atTop, m ≤ μi i K)
    (w : E → ℝ) (hc : ConcaveOn ℝ D w) (hwm : Measurable w)
    (wi : ℕ → E → ℝ) (hw : TendstoUniformlyOn wi w atTop D)
    (r e : ℕ → ℝ) (hr : ∀ k, 0 < r k) (he : ∀ k, 0 < e k)
    (hr0 : Tendsto r atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (A : ℕ → ℕ → Set E)
    (hbad : ∀ k, ∀ᶠ i in atTop, Exc U D (wi i) (r k) (e k * r k) ≤ᵐ[μi i] A i k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (C : ℝ≥0∞) (hCfin : C ≠ ⊤)
    (hC : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), μi i (A i k)) ≤ C)
    (V : E → ℝ≥0∞) (hV : ∀ x ∈ U, 1 / 2 ≤ V x)
    (W : ℕ → Set E) (ho : ∀ j, IsOpen (W j)) (_hi : ∀ j, W j ⊆ U)
    (hcover : U ⊆ ⋃ j, W j) (hfin : ∀ j, μ.withDensity V (W j) ≠ ⊤)
    (B : ∀ j, ι → LineBox P (W j) D) (τ : ℕ → ι → Measure P) [∀ j i, SFinite (τ j i)]
    (htrace : ∀ j (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ W j → (∀ x, φ x ∈ Icc 0 1) →
      (∫⁻ x, ENNReal.ofReal (φ x) ∂μ.withDensity V) =
        ∑ i, (B j i).action (τ j i) w φ) : False := by
  sorry

end Limit

end YauGap
