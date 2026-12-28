module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A uniform gap above n/2 toward Yau's conjecture

Geometric definitions for Version 5. A hypersurface is represented by its image.
The charts are regular parametrizations by open subsets of Euclidean space.
All derivatives below are taken in these charts. -/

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

end YauGap
