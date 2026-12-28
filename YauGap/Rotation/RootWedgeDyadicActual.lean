module
public import YauGap.Rotation.RootWedgeDyadic

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped InnerProductSpace ENNReal BigOperators Topology
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
local notation "S" => sphere (0:F) 1

def rootWedgeDyadicRadius (t:ℝ)(j:ℕ):ℝ:=t*(1/2:ℝ)^j

theorem root_wedge_dyadicRadius_succ (t:ℝ)(j:ℕ):rootWedgeDyadicRadius t (j+1)=rootWedgeDyadicRadius t j/2:=by
  unfold rootWedgeDyadicRadius; rw [pow_succ]; ring

theorem root_wedge_dyadicRadius_le {t:ℝ}(ht:0≤t)(j:ℕ):rootWedgeDyadicRadius t j≤t:=by
  exact mul_le_of_le_one_right ht (pow_le_one₀ (by norm_num) (by norm_num))

/-- The disjoint half-open geodesic annuli exactly partition the compact
radial kernel up to the innermost omitted cap. No edge is counted twice. -/
theorem root_wedge_dyadic_partition {K:ℝ→ℝ}{t:ℝ}(ht:0<t)(x y:S)(N:ℕ):
    (∑ j∈Finset.range N,rootWedgeRadialDerivative K t (rootWedgeDyadicRadius t j) x y)=
      if rootWedgeDyadicRadius t N≤sphericalRotationDistance y x ∧ sphericalRotationDistance y x<t
      then deriv K (sphericalRotationDistance y x) else 0 := by
  let l:=sphericalRotationDistance y x
  induction N with
  | zero => simp [rootWedgeDyadicRadius]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,rootWedgeRadialDerivative,root_wedge_dyadicRadius_succ]
    have hPos : 0<rootWedgeDyadicRadius t N:=by unfold rootWedgeDyadicRadius; positivity
    have hhalf : rootWedgeDyadicRadius t N/2≤rootWedgeDyadicRadius t N:=by linarith
    have hTop := root_wedge_dyadicRadius_le ht.le N
    by_cases h₁:rootWedgeDyadicRadius t N≤l
    · by_cases h₂:l<t
      · simp [l,h₁,h₂,not_lt_of_ge h₁,hhalf.trans h₁]
      · simp [l,h₁,h₂]
    · have hlt:l<rootWedgeDyadicRadius t N:=lt_of_not_ge h₁
      have htt:l<t:=hlt.trans_le hTop
      by_cases h₂:rootWedgeDyadicRadius t N/2≤l
      · simp [l,h₁,h₂,hlt,htt]
      · simp [l,h₁,h₂,hlt,htt]

/-- The actual full normal kernel away from its source diagonal. -/
def rootWedgeRadialFull (K:ℝ→ℝ)(t:ℝ)(x y:S):ℝ:=
  let l:=sphericalRotationDistance y x
  if 0<l ∧ l<t then deriv K l else 0

/-- For every point outside a positive distance from the actual source
carrier, the volume-point vector integral is eventually exactly the finite
annular sum. This is stronger than convergence needed in Fatou. -/
theorem root_wedge_dyadic_eventual_actual (μ:Measure S) (K:ℝ→ℝ) {t d:ℝ}
    (ht:0<t)(hd:0<d) (x:S) (G:S→ℝ) (N:S→F)
    (hsep:∀ᵐ y∂μ,d≤dist x y)
    (hI:∀j,Integrable (fun y=>(rootWedgeRadialDerivative K t (rootWedgeDyadicRadius t j) x y * G y) •
      directSphereTransport (y:F) (x:F) (N y)) μ) :
    ∀ᶠ k in atTop,
    (∑ j∈Finset.range k,∫ y,(rootWedgeRadialDerivative K t (rootWedgeDyadicRadius t j) x y * G y) •
      directSphereTransport (y:F) (x:F) (N y)∂μ)=
    ∫ y,(rootWedgeRadialFull K t x y*G y) • directSphereTransport (y:F) (x:F) (N y)∂μ := by
  have hZ : Tendsto (rootWedgeDyadicRadius t) atTop (𝓝 0) := by
    unfold rootWedgeDyadicRadius
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1))
  filter_upwards [hZ.eventually (Iio_mem_nhds hd)] with k hk
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards[hsep] with y hy
    have hl:d≤sphericalRotationDistance y x:=hy.trans (root_wedge_chord_le_angle x y)
    have hg:rootWedgeDyadicRadius t k≤sphericalRotationDistance y x:=hk.le.trans hl
    simp_rw [mul_smul]
    rw [←Finset.sum_smul,root_wedge_dyadic_partition ht,rootWedgeRadialFull]
    simp [hg,hd.trans_le hl]
  · intro j hj; exact hI j

end YauGap.Rotation
