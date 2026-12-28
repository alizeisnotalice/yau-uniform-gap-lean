module
public import YauGap.Limit.ActualPositivePowerValues
public import YauGap.Sampling.LocalPhysicalDensityNormalize

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling YauGap.Normal YauGap.Frequency

/-- One common physical cap and uniform constant for the entire finite
original list of positive powers. It retains the preceding two value
bounds with the exact shared normalized local mass (including zero
inner area). This is enough to derive the local gradient of each term
and the compensated source bound of H. -/
theorem actual_positive_family_finite_values (n:ℕ)(hn:2≤n):
    ∃τ C:ℝ,0<τ∧τ≤1/16∧0<C∧
      ∀ {M:Set (E (n+2))} {c:Round n→Bool}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)
        {κ σ δ₀:ℝ}(hκ:0<κ)(hσ:0<σ)(hδ₀:0<δ₀)(hδ₁:δ₀≤1)
        (K:SmoothPhysicalTrace n)(hK:∀q∈M,0≤K.value q)
        (p:sphere (0:E (n+2)) 1),
      let d:=physicalDensityRadius M κ σ δ₀ p.val
      let R:=τ*d
      let μ:=ENNReal.ofReal σ⁻¹ • (ENNReal.ofReal κ•surfaceMeasure M)
      let δ:=(localNormalizedTrace μ p.val R univ).toReal
      let Z:=positivePowerChamber hM hc (show 0<n by omega) (div_pos hσ hκ) K
      δ≤2*Real.exp ((n:ℝ)/4)*2^n*2^n∧
      ∀j∈Finset.Icc (n+6) (2*(n+8)),∀y∈localSphereCapSet p.val (localNestedRadius R (n+1)),
        (Z j).value y≤C*(Z j).value p.val∧
        δ*(Z (j-1)).value y≤C*(Z j).value p.val∧
        δ^2*(Z (j-2)).value y≤C*(Z j).value p.val:=by
  obtain ⟨τ,hτ,hτ16,hVals⟩:=actual_positive_power_values_uniform n hn
  let S:=Finset.Icc (n+6) (2*(n+8))
  have hm (j:ℕ)(hj:j∈S):n+4≤j:=by have h:=(Finset.mem_Icc.mp hj).1;omega
  -- Positivity of every coefficient, including the irrelevant indices.
  let A (j:ℕ):ℝ:=if hj:n+4≤j then (hVals j hj).choose else 1
  have hA (j:ℕ):0<A j:=by
    by_cases hj:n+4≤j
    · rw[show A j=(hVals j hj).choose by simp[A,hj]]
      exact (hVals j hj).choose_spec.1
    · simp[A,hj]
  let C:=1+∑j∈S,A j
  have hSum:0≤∑j∈S,A j:=Finset.sum_nonneg fun j hj=>(hA j).le
  have hC:0<C:=by dsimp[C];linarith
  have hAC (j:ℕ)(hj:j∈S):A j≤C:=
    (Finset.single_le_sum (fun k hk=>(hA k).le) hj).trans (by dsimp[C];linarith)
  refine ⟨τ,C,hτ,hτ16,hC,?_⟩
  intro M c hM hc κ σ δ₀ hκ hσ hδ₀ hδ₁ K hK p d R μ δ Z
  obtain ⟨e,he,hD⟩:=physicalDensityRadius_positive hM (show 0<n by omega) κ hσ hδ₀ hδ₁
  have hd:0<d:=he.trans_le (hD p.val (mem_sphere_zero_iff_norm.mp p.property)).1
  have hR:0<R:=mul_pos hτ hd
  have hR16:16*R≤densityRadius (volumeSphereTraceMeasure M (ENNReal.ofReal κ)) n σ δ₀ p:=by
    rw[←physicalDensityRadius_eq_subtype hM κ σ δ₀ p]
    change 16*(τ*d)≤d
    nlinarith[mul_le_mul_of_nonneg_right hτ16 hd.le]
  have hDel:=localPhysical_density_normalizer_upper hM (show 0<n by omega)
    (ENNReal.ofReal κ) ENNReal.ofReal_ne_top hσ hδ₀ hδ₁ p hR hR16
  refine ⟨hDel,?_⟩
  intro j hj y hy
  have hj4:=hm j hj
  have hh:=(hVals j hj4).choose_spec.2 hM hc hκ hσ hδ₀ hδ₁ K hK p
  have hCj:(hVals j hj4).choose≤C:=by
    simpa[A,hj4] using hAC j hj
  have hZ0:0≤(Z j).value p.val:=positivePowerChamber_nonneg hM hc (by omega)
    (div_pos hσ hκ) K hK j p.val (mem_sphere_zero_iff_norm.mp p.property)
  have hBd:=mul_le_mul_of_nonneg_right hCj hZ0
  have h₀:=hh j (by omega) le_rfl y hy
  change δ^(j-j)*(Z j).value y≤_ at h₀
  rw[Nat.sub_self,pow_zero,one_mul] at h₀
  have h₁:=hh (j-1) (by omega) (by omega) y hy
  change δ^(j-(j-1))*(Z (j-1)).value y≤_ at h₁
  rw[show j-(j-1)=1 by omega,pow_one] at h₁
  have h₂:=hh (j-2) (by omega) (by omega) y hy
  change δ^(j-(j-2))*(Z (j-2)).value y≤_ at h₂
  rw[show j-(j-2)=2 by omega] at h₂
  exact ⟨h₀.trans hBd,h₁.trans hBd,h₂.trans hBd⟩

end YauGap.Limit
