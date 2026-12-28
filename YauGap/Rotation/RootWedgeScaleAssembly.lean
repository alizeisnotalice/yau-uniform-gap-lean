module
public import YauGap.Rotation.RootWedgeSplitEnergy

@[expose] public noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ENNReal BigOperators Topology ContDiff
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V"=>LocalAmbient n

/-- Uniform scale factor for the actual tangential energy. The precise
κ=σ/r and t=b r remove all r-dependence after multiplication by the
original projected gradient upper bound L/r. -/
theorem root_wedge_t_scale (D σ C b r L:ℝ)(hr:0<r)(hD:0≤D)(hσ:0≤σ)(hC:0≤C)(hb:0≤b)(hL:0≤L):
    ENNReal.ofReal (2*(L/r)^2)*ENNReal.ofReal (D*(σ/r)*C*(b*r)^3)=
      ENNReal.ofReal (2*L^2*D*σ*C*b^3):=by
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem root_wedge_value_scale (D σ C b r:ℝ)(hr:0<r)(hD:0≤D)(hσ:0≤σ)(hC:0≤C)(hb:0≤b):
    ENNReal.ofReal (1/r^2)*ENNReal.ofReal (D*(σ/r)*C*(b*r)^3)=ENNReal.ofReal (D*σ*C*b^3):=by
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Assemble the actual family of compact potentials, with the normal part
bounded by the genuine annular/compensated proof and the tangential part
by the actual derivative Schur. No derivative-count assertion is made;
the fixed-list G/trace-gradient norm is its original finite budget. -/
theorem root_wedge_actual_full_scale_family {I:Type*}(s:Finset I)
    {M:Set V}(hM:Hypersurface M)(hn:2≤n){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (r weight:I→ℝ)(hr:∀i∈s,0<r i)(hw:∀i∈s,0<weight i)
    (σ b C D L:ℝ)(hσ:0≤σ)(hb:0<b)(hC:0≤C)(hD:0≤D)(hL:0≤L)
    (htπ:∀i∈s,b*r i≤Real.pi/2)(k:I→ℝ→ℝ)
    (hI:∀i∈s,IntegrableOn (fun a=>k i a*(weight i*Real.sin a^n)) (Icc 0 (b*r i)))
    (hK:∀i∈s,∀l∈Ioo 0 (b*r i),|radialCompactGreen n (weight i) (b*r i) (k i) l|≤D*l^(1-(n:ℝ)))
    (G:I→V→ℝ)(hG:∀i∈s,ContDiff ℝ 1 (G i))
    (P Q:I→Set V)(hP:∀i∈s,MeasurableSet (P i))(hQ:∀i∈s,MeasurableSet (Q i))
    (hSuppG:∀i∈s,∀y∈M,y∉P i→G i y=0∧surfaceGradient M (G i) y=0)
    (v:I→V→V)(hV:∀i∈s,∀x∈Q i,‖v i x‖≤L/r i)(hSuppV:∀i∈s,∀x∉Q i,v i x=0)
    (hRow:∀i∈s,∀x h,0<h→h≤b*r i→((surfaceMeasure M).restrict (P i)) (ball x h)≤ENNReal.ofReal ((σ/r i)*h^n))
    (hCol:∀i∈s,∀y h,0<h→h≤b*r i→(sphereVolume n) (ball y h)≤ENNReal.ofReal (C*h^(n+1)))
    (BN BT BG:ℝ≥0∞)
    (hN:∑ i∈s,∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (b*r i) (k i) (G i) x) (v i x))∂sphereVolume n≤BN)
    (hT:∑ i∈s,∫⁻ y,(ENNReal.ofReal (|G i y|+‖surfaceGradient M (G i) y‖))^2∂(surfaceMeasure M).restrict (P i)≤BT)
    (hG2:∑ i∈s,∫⁻ y,(ENNReal.ofReal |G i y|)^2∂(surfaceMeasure M).restrict (P i)≤BG):
    (∑ i∈s,∫⁻ x,ENNReal.ofReal (rootWedgeSquared (roundGradient (wedgeActualPotential M (weight i) (b*r i) (k i) (G i)) x) (v i x))∂sphereVolume n)
      ≤2*BN+ENNReal.ofReal (2*L^2*(12*((3*(n:ℝ)+7)*D)^2*((2:ℝ)^(n-1))^2)*σ*C*b^3)*BT ∧
    (∑ i∈s,ENNReal.ofReal (1/(r i)^2)*(∫⁻ x,ENNReal.ofReal (|wedgeActualPotential M (weight i) (b*r i) (k i) (G i) x|^2)∂sphereVolume n))
      ≤ENNReal.ofReal ((12*D^2*((2:ℝ)^(n-1))^2)*σ*C*b^3)*BG:=by
  let DN:=12*((3*(n:ℝ)+7)*D)^2*((2:ℝ)^(n-1))^2
  let DV:=12*D^2*((2:ℝ)^(n-1))^2
  have hDN:0≤DN:=by dsimp[DN];positivity
  have hDV:0≤DV:=by dsimp[DV];positivity
  constructor
  · calc
      _≤∑ i∈s,(2*(∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (b*r i) (k i) (G i) x) (v i x))∂sphereVolume n)+
        ENNReal.ofReal (2*(L/r i)^2)*(∫⁻ x,ENNReal.ofReal (‖wedgeActualTangential M (weight i) (b*r i) (k i) (G i) x‖^2)∂(sphereVolume n).restrict (Q i))):=by
        apply Finset.sum_le_sum
        intro i hi
        exact root_wedge_actual_split_energy hM hc (hw i hi) (mul_pos hb (hr i hi)) (htπ i hi) (hI i hi) (hG i hi) _ _ (hQ i hi) (div_nonneg hL (hr i hi).le) (hV i hi) (hSuppV i hi)
      _≤∑ i∈s,(2*(∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (b*r i) (k i) (G i) x) (v i x))∂sphereVolume n)+
        ENNReal.ofReal (2*L^2*DN*σ*C*b^3)*(∫⁻ y,(ENNReal.ofReal (|G i y|+‖surfaceGradient M (G i) y‖))^2∂(surfaceMeasure M).restrict (P i))):=by
        apply Finset.sum_le_sum
        intro i hi
        apply add_le_add_right
        have H:=root_wedge_actual_tangential_schur hM hn (hw i hi) (mul_pos hb (hr i hi)) (htπ i hi) hD (div_nonneg hσ (hr i hi).le) hC (hI i hi) (hK i hi) (hG i hi) (P i) (Q i) (hP i hi) (hSuppG i hi) (hRow i hi)
          (fun y h hp hh=>(Measure.restrict_le_self (s:=Q i) (μ:=sphereVolume n) _).trans (hCol i hi y h hp hh))
        refine (mul_le_mul_right H _).trans_eq ?_
        rw [←mul_assoc,root_wedge_t_scale DN σ C b (r i) L (hr i hi) hDN hσ hC hb.le hL]
      _=2*(∑ i∈s,∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (b*r i) (k i) (G i) x) (v i x))∂sphereVolume n)+
          ENNReal.ofReal (2*L^2*DN*σ*C*b^3)*(∑ i∈s,∫⁻ y,(ENNReal.ofReal (|G i y|+‖surfaceGradient M (G i) y‖))^2∂(surfaceMeasure M).restrict (P i)):=by
        rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      _≤_:=add_le_add (mul_le_mul_right hN _) (mul_le_mul_right hT _)
  · calc
      _≤∑ i∈s,ENNReal.ofReal (DV*σ*C*b^3)*(∫⁻ y,(ENNReal.ofReal |G i y|)^2∂(surfaceMeasure M).restrict (P i)):=by
        apply Finset.sum_le_sum
        intro i hi
        have H:=root_wedge_actual_potential_schur hM hn (hw i hi) (mul_pos hb (hr i hi)) (htπ i hi) hD (div_nonneg hσ (hr i hi).le) hC (hI i hi) (hK i hi) (hG i hi) (P i) univ (hP i hi) (fun y hy hp=>(hSuppG i hi y hy hp).1) (hRow i hi)
          (fun y h hp hh=>(Measure.restrict_le_self (s:=univ) (μ:=sphereVolume n) _).trans (hCol i hi y h hp hh))
        rw [Measure.restrict_univ] at H
        refine (mul_le_mul_right H _).trans_eq ?_
        rw [←mul_assoc,root_wedge_value_scale DV σ C b (r i) (hr i hi) hDV hσ hC hb.le]
      _=ENNReal.ofReal (DV*σ*C*b^3)*(∑ i∈s,∫⁻ y,(ENNReal.ofReal |G i y|)^2∂(surfaceMeasure M).restrict (P i)):=by rw [Finset.mul_sum]
      _≤_:=mul_le_mul_right hG2 _

end YauGap.Rotation
