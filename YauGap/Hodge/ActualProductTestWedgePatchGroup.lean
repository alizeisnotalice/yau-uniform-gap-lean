module
public import YauGap.Hodge.ActualProductTestWedgePatchNormal

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}{T:ActualSpatialContactFamily G a C Lc ε}
variable {i:ℕ}{hi:G.N ≤ i}{ρ τ C₁:ℝ}
  (F:ActualProductWedgePatches T i hi ρ τ C₁)

theorem actualProduct_sum_patch {X Y Z:Type*}[AddCommMonoid Z](I:Finset X)(F:X→Finset Y)(f:X→Y→Z):
    (∑p:Σ j:↥I,↥(F j.val),f p.1.val p.2.val)=∑j∈I,∑x∈F j,f j x:=by
  rw[Fintype.sum_sigma]
  calc
    _=∑j:↥I,∑x∈F j.val,f j.val x:=sum_congr rfl fun j _=>Finset.sum_coe_sort _ _
    _=_:=Finset.sum_coe_sort I (fun j:X=>∑x∈F j,f j x)

/-- Actual compensated normal wedge grouped over the genuine finite
local patch list, with the same local density factor in its projected
input and in the true physical source row. -/
theorem actualProduct_wedge_patch_grouped_normal {J:Type*}[Fintype J]
    (hρ:0<ρ)(hC₁:0≤C₁)(hLc:0<Lc)(A:ℝ)(l:Fin 5)
    (g:ℤ→J→V→ℝ)(hg:∀j m,Measurable (g j m))
    (hSupport:∀j∈T.F.I i,∀m,∀y∈(P.filtered hn).M i,T.F.chi i j y=0→g j m y=0)
    (B₁:ℝ)(hB₁:0≤B₁)(hList:∀j∈T.F.I i,∀y∈(P.filtered hn).M i,∑m,(g j m y)^2≤B₁^2)
    (weight:ℤ→ℝ)(b D:ℝ)(hb:0<b)(hbρ:b≤ρ)(hD:0≤D)
    (hweight:∀j∈T.F.I i,0<weight j)(htπ:∀j∈T.F.I i,b*T.F.r i j≤Real.pi/2)
    (k:ℤ→ℝ→ℝ)(hI:∀j∈T.F.I i,IntegrableOn (fun u=>k j u*(weight j*Real.sin u^n)) (Icc 0 (b*T.F.r i j)))
    (hDeriv:∀j∈T.F.I i,∀u∈Ioo 0 (b*T.F.r i j),
      |deriv (radialCompactGreen n (weight j) (b*T.F.r i j) (k j)) u|≤D*edgeWeight n (u/(b*T.F.r i j))/u^n)
    (E₀:ℝ≥0∞)
    (hProj:∀d:ℕ,
      let Q:=P.filtered hn
      (∑j∈T.F.I i,∑x∈F.centers j,ENNReal.ofReal (F.density j x)*rootWedgeProjectedEnergy n
        (rootWedgePhysicalSource (Q.M i) (actualProductWedgePatchSource T ρ i j x))
        (rootWedgePhysicalOutput (n:=n) univ) (rootWedgeDyadicRadius (b*T.F.r i j) d)
        (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
        (fun y:S=>actualProductWedgePatchVector T ρ A i hi j x l y))≤E₀):
    let Q:=P.filtered hn
    (∑j∈T.F.I i,∑m:J,∫⁻x,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (Q.M i) (Q.c i) (weight j) (b*T.F.r i j) (k j) (g j m) x)
        (actualProductAlphaVector T A i hi j l x))∂sphereVolume n)
      ≤12*(ENNReal.ofReal ((D*2^n)^2*B₁^2*(2^n*C₁*Q.σ i/Q.κ i)*b)*E₀):=by
  intro Q
  have hκ:0<Q.κ i:=P.hκ i
  let R:=Σj:↥(T.F.I i),↥(F.centers j.val)
  letI:MeasurableSpace R:=⊤
  letI:MeasurableSingletonClass R:=⟨fun _=>by trivial⟩
  letI:MeasurableSpace J:=⊤
  letI:MeasurableSingletonClass J:=⟨fun _=>by trivial⟩
  let j(r:R):ℤ:=r.1.val
  let p(r:R):V:=r.2.val
  let radius(r:R):ℝ:=T.F.r i (j r)
  let Src(r:R):Set V:=actualProductWedgePatchSource T ρ i (j r) (p r)
  let Gp(r:R)(m:J):V→ℝ:=(closedBall (p r) (2*ρ*radius r)).indicator (g (j r) m)
  let v(r:R):V→V:=actualProductWedgePatchVector T ρ A i hi (j r) (p r) l
  have hSrc(r:R):MeasurableSet (Src r):=((measurableSet_eq_fun (T.F.chi_measurable i (j r) hLc) measurable_const).compl).inter measurableSet_closedBall
  have hGm(r:R)(m:J):Measurable (Gp r m):=(hg _ _).indicator measurableSet_closedBall
  have hSupp(r:R)(m:J)(y:V)(hy:y∈Q.M i)(hnot:y∉Src r):Gp r m y=0:=by
    by_cases hB:y∈closedBall (p r) (2*ρ*radius r)
    · simp only[Gp,indicator_of_mem hB]
      exact hSupport (j r) r.1.property m y hy (by by_contra h;exact hnot ⟨h,hB⟩)
    · exact indicator_of_notMem hB _
  have hGL(r:R)(y:V)(hy:y∈Q.M i):∑m,(Gp r m y)^2≤B₁^2:=by
    by_cases hB:y∈closedBall (p r) (2*ρ*radius r)
    · simpa only [Gp,indicator_of_mem hB] using hList (j r) r.1.property y hy
    · simp[Gp,indicator_of_notMem hB];positivity
  have hv(r:R):Measurable (v r):=(actualProduct_alpha_vector_measurable T hLc A i hi (j r) l).indicator measurableSet_ball
  have hvt(r:R)(x:V)(hx:‖x‖=1):⟪x,v r x⟫_ℝ=0:=by
    unfold v actualProductWedgePatchVector
    by_cases hB:x∈ball (p r) (ρ*radius r)
    · rw[indicator_of_mem hB]
      exact (actualProduct_alpha_vector_properties T A i hi (j r) l).2.2.1 x hx
    · rw[indicator_of_notMem hB,inner_zero_right]
  have hr(r:R):0<radius r:=(T.F.scale i (j r) r.1.property).1
  let σ:=2^n*C₁*Q.σ i/Q.κ i
  have hσ:0≤σ:=by have hσ0:=Q.hσ i;dsimp[σ];positivity
  have hRow(r:R)(x:V)(h:ℝ)(hh:0<h)(hsmall:h≤b*radius r):
      ((surfaceMeasure (Q.M i)).restrict (Src r)) (ball x h)
        ≤ENNReal.ofReal (F.density (j r) (p r)*(σ/radius r)*h^n):=
    actualProduct_wedge_patch_row F hρ hC₁ hLc (j r) r.1.property (p r) r.2.property x h hh
      (hsmall.trans (mul_le_mul_of_nonneg_right hbρ (hr r).le))
  have hPr(d:ℕ):∑r:R,ENNReal.ofReal (F.density (j r) (p r))*rootWedgeProjectedEnergy n
      (rootWedgePhysicalSource (Q.M i) (Src r)) (rootWedgePhysicalOutput (n:=n) univ)
      (rootWedgeDyadicRadius (b*radius r) d) (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y) (fun y:S=>v r y)≤E₀:=by
    change (∑r:Σ j:↥(T.F.I i),↥(F.centers j.val),ENNReal.ofReal (F.density r.1.val r.2.val)*rootWedgeProjectedEnergy n
      (rootWedgePhysicalSource (Q.M i) (actualProductWedgePatchSource T ρ i r.1.val r.2.val)) (rootWedgePhysicalOutput (n:=n) univ)
      (rootWedgeDyadicRadius (b*T.F.r i r.1.val) d) (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
      (fun y:S=>actualProductWedgePatchVector T ρ A i hi r.1.val r.2.val l y))≤E₀
    rw[actualProduct_sum_patch (T.F.I i) F.centers (fun j x=>ENNReal.ofReal (F.density j x)*rootWedgeProjectedEnergy n
      (rootWedgePhysicalSource (Q.M i) (actualProductWedgePatchSource T ρ i j x)) (rootWedgePhysicalOutput (n:=n) univ)
      (rootWedgeDyadicRadius (b*T.F.r i j) d) (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
      (fun y:S=>actualProductWedgePatchVector T ρ A i hi j x l y))]
    exact hProj d
  have hLocal:=actualProduct_wedge_measurable_grouped_normal (Q.hM i) (Q.hc i) Src hSrc Gp hGm hSupp B₁ hB₁ hGL
    v hv hvt radius (fun r=>weight (j r)) (fun r=>F.density (j r) (p r)) hr
    (fun r=>hweight (j r) r.1.property) (fun r=>(F.density_range (j r) r.1.property (p r) r.2.property).1)
    σ b D hσ hb hD (fun r=>htπ (j r) r.1.property) (fun r=>k (j r)) (fun r=>hI (j r) r.1.property)
    (fun r=>hDeriv (j r) r.1.property) hRow E₀ hPr
  have hEach(j₀:ℤ)(hj:j₀∈T.F.I i)(m:J):
      (∫⁻x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal (Q.M i) (Q.c i) (weight j₀) (b*T.F.r i j₀) (k j₀) (g j₀ m) x)
        (actualProductAlphaVector T A i hi j₀ l x))∂sphereVolume n)
      ≤∑x∈F.centers j₀,∫⁻y,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (Q.M i) (Q.c i) (weight j₀) (b*T.F.r i j₀) (k j₀) ((closedBall x (2*ρ*T.F.r i j₀)).indicator (g j₀ m)) y)
        (actualProductWedgePatchVector T ρ A i hi j₀ x l y))∂sphereVolume n:=by
    let U:=actualProductAlphaOutput T A i hi j₀
    have hU:U⊆⋃x∈F.centers j₀,ball x (ρ*T.F.r i j₀):=fun x hx=>F.cover j₀ hj ⟨hx.1,hx.2.1⟩
    have hZero:∀x∉U,actualProductAlphaVector T A i hi j₀ l x=0:=(actualProduct_alpha_vector_properties T A i hi j₀ l).2.1
    have hh:=actualProduct_normal_patch_cover (Q.hM i) (Q.hc i) (F.centers j₀) (ρ*T.F.r i j₀)
      (mul_pos hρ (T.F.scale i j₀ hj).1) (weight j₀) (b*T.F.r i j₀) (mul_le_mul_of_nonneg_right hbρ (T.F.scale i j₀ hj).1.le)
      (k j₀) (g j₀ m) (hg j₀ m) (actualProductAlphaVector T A i hi j₀ l)
      (actualProduct_alpha_vector_measurable T hLc A i hi j₀ l) U hU hZero
    simpa only[actualProductWedgePatchVector,mul_assoc] using hh
  refine le_trans ?_ hLocal
  rw[Fintype.sum_prod_type]
  change _≤∑r:Σ j:↥(T.F.I i),↥(F.centers j.val),∑m:J,∫⁻y,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (Q.M i) (Q.c i) (weight r.1.val) (b*T.F.r i r.1.val) (k r.1.val)
          ((closedBall r.2.val (2*ρ*T.F.r i r.1.val)).indicator (g r.1.val m)) y)
          (actualProductWedgePatchVector T ρ A i hi r.1.val r.2.val l y))∂sphereVolume n
  rw[actualProduct_sum_patch (T.F.I i) F.centers (fun j x=>∑m:J,∫⁻y,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (Q.M i) (Q.c i) (weight j) (b*T.F.r i j) (k j)
          ((closedBall x (2*ρ*T.F.r i j)).indicator (g j m)) y)
          (actualProductWedgePatchVector T ρ A i hi j x l y))∂sphereVolume n)]
  apply Finset.sum_le_sum
  intro j₀ hj
  rw[Finset.sum_comm]
  exact Finset.sum_le_sum (fun m _=>hEach j₀ hj m)

end YauGap.Hodge
