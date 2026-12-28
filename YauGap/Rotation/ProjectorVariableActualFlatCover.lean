module

public import YauGap.Rotation.ProjectorVariableActualPairCover
public import YauGap.Rotation.ProjectorVariableActualRadiusPrep

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Flatten spatial subpatches and original dyadic radii without losing
bounded overlap; the two actual overlap constants multiply. -/
theorem projectorVariable_sigma_overlap {ι β:Type*} (I:Finset ι) (J:ι→Finset β)
    (S:ι→Set V) (L:ι→β→Set V) (N N':ℕ)
    (hSub:∀i∈I,∀j∈J i,L i j⊆S i)
    (hN:∀q,(I.filter fun i=>q∈S i).card≤N)
    (hN':∀i∈I,∀q,((J i).filter fun j=>q∈L i j).card≤N')
    (q:V):
    ((I.sigma J).filter fun ij=>q∈L ij.1 ij.2).card≤N*N':=by
  rw [Finset.filter_sigma,Finset.card_sigma]
  calc
    _=∑ i∈I.filter (fun i=>q∈S i),((J i).filter fun j=>q∈L i j).card:=by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi ho
      have he:(J i).filter (fun j=>q∈L i j)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hjJ,hq⟩:=Finset.mem_filter.mp hj
        exact ho (Finset.mem_filter.mpr ⟨hi,hSub i hi j hjJ hq⟩)
      rw [he,Finset.card_empty]
    _≤∑ _i∈I.filter (fun i=>q∈S i),N':=Finset.sum_le_sum fun i hi=>hN' i (Finset.mem_filter.mp hi).1 q
    _≤_:=by simp only [Finset.sum_const,nsmul_eq_mul];exact Nat.mul_le_mul_right N' (hN q)

/-- True volume mass bound for the slightly enlarged bad balls in the
original unit sphere. -/
theorem projectorVariable_ball_volume_constant (n:ℕ):
    ∃C≥0,∀{x:LocalAmbient n},‖x‖=1→∀r>0,r≤1/64→
      (sphereVolume n).real (closedBall x (16*r))≤C*r^(n+1) := by
  let C:ℝ:=(2:ℝ)^(n+1)*(volumeChartUnitBall (n+1)).toReal*17^(n+1)
  have hC:0≤C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro x hx r hr hSmall
  have hDim:Module.finrank ℝ (LocalAmbient n)=n+1+1:=by simp
  have hh:=(euclideanHausdorff_sphere_cap_growth x hx (n+1) hDim (r:=17*r) (by positivity) (by linarith)).2
  have hsub:closedBall x (16*r)∩unitSphere n⊆sphere (0:LocalAmbient n) 1∩ball x (17*r):=by
    intro q hq
    exact ⟨mem_sphere.mpr (by rw [dist_zero_right];exact hq.2),mem_ball.mpr ((mem_closedBall.mp hq.1).trans_lt (by linarith))⟩
  have he:sphereVolume n (closedBall x (16*r))≤((2:ℝ≥0∞)^(n+1)*volumeChartUnitBall (n+1))*ENNReal.ofReal ((17*r)^(n+1)):=by
    change (μHE[n+1]:Measure (LocalAmbient n)).restrict (unitSphere n) (closedBall x (16*r))≤_
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact (measure_mono hsub).trans hh
  have hfin:((2:ℝ≥0∞)^(n+1)*volumeChartUnitBall (n+1))*ENNReal.ofReal ((17*r)^(n+1))≠⊤:=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (volumeChartUnitBall_lt_top _).ne) ENNReal.ofReal_ne_top
  apply (ENNReal.toReal_mono hfin he).trans_eq
  dsimp [C]
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (by positivity),mul_pow]
  ring

end YauGap.Rotation
