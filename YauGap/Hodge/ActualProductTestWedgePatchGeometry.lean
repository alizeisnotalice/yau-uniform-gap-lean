module
public import YauGap.Hodge.ActualProductTestWedgePatches

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}{T:ActualSpatialContactFamily G a C Lc ε}
variable {i:ℕ}{hi:G.N ≤ i}{ρ τ C₁:ℝ}
  (F:ActualProductWedgePatches T i hi ρ τ C₁)

/-- Across all actual dyadic scales AND local centers the enlarged
patches have a dimension-uniform overlap on the physical sphere. -/
theorem actualProduct_wedge_patch_overlap (y:V)(hy:y∈unitSphere n):
    ∑j∈T.F.I i,((F.centers j).filter (fun x=>y∈closedBall x (3*ρ*T.F.r i j))).card≤4*21^(n+2):=by
  let I:=T.F.I i
  let J:=I.filter (fun j=>T.F.Aroot i j y≠0)
  let N(j:ℤ):ℕ:=((F.centers j).filter (fun x=>y∈closedBall x (3*ρ*T.F.r i j))).card
  have hZero(j:ℤ)(hj:j∈I)(hJ:j∉J):N j=0:=by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hb⟩:=mem_filter.mp hx
    have hA:=F.wide_one j hj x hx y ⟨hb,hy⟩
    have hA0:T.F.Aroot i j y=0:=by by_contra h;exact hJ (mem_filter.mpr ⟨hj,h⟩)
    unfold ActualSpatialCutoffFamily.A at hA
    rw[hA0,zero_pow (by norm_num)] at hA
    norm_num at hA
  change ∑j∈I,N j≤_
  rw[←sum_subset (filter_subset _ _) hZero]
  calc
    _≤∑j∈J,(21:ℕ)^(n+2):=sum_le_sum fun j hj=>F.overlap_local j (mem_filter.mp hj).1 y
    _=J.card*21^(n+2):=by simp [nsmul_eq_mul]
    _≤_:=Nat.mul_le_mul_right _ (T.F.actualSpatial_family_overlap i y).1

/-- True patch-source row growth on an arbitrary ambient ball, with
the physical surface normalization κ removed. The same Δ appears
in the local compensated charge of the patch. -/
theorem actualProduct_wedge_patch_row (hρ:0<ρ)(hC₁:0≤C₁)(hLc:0<Lc)(j:ℤ)(hj:j∈T.F.I i)(x:V)(hx:x∈F.centers j)
    (z:V)(h:ℝ)(hh:0<h)(hsmall:h≤ρ*T.F.r i j):
    let Q:=P.filtered hn
    ((surfaceMeasure (Q.M i)).restrict (actualProductWedgePatchSource T ρ i j x)) (ball z h)
      ≤ENNReal.ofReal (F.density j x*((2^n*C₁*Q.σ i/Q.κ i)/T.F.r i j)*h^n):=by
  let Q:=P.filtered hn
  have hκ:0<Q.κ i:=P.hκ i
  let M:=Q.M i
  let μ:=surfaceMeasure M
  let Src:=actualProductWedgePatchSource T ρ i j x
  let r:=T.F.r i j
  let Δ:=F.density j x
  change (μ.restrict Src) (ball z h)≤ENNReal.ofReal (Δ*((2^n*C₁*Q.σ i/Q.κ i)/r)*h^n)
  have hr:0<r:=(T.F.scale i j hj).1
  have hΔ:0≤Δ:=(F.density_range j hj x hx).1
  have hSr:MeasurableSet Src:=by
    unfold Src actualProductWedgePatchSource
    exact ((measurableSet_eq_fun (T.F.chi_measurable i j hLc) measurable_const).compl).inter measurableSet_closedBall
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite (Q.hM i).1 (Q.hM i).2.2.2.1
  by_cases hne:(ball z h∩Src∩M).Nonempty
  · obtain ⟨y,hy⟩:=hne
    have hyM:y∈M:=hy.2
    have hyS:y∈unitSphere n:=(Q.hM i).2.2.1 y hyM
    have hyB:y∈closedBall x (3*ρ*r):=closedBall_subset_closedBall (by nlinarith [mul_pos hρ hr]) hy.1.2.2
    have hGrow: (Q.area i).real (closedBall y (2*h))≤C₁*Δ*(Q.σ i/r)*(2*h)^n:=
      (F.growth j hj x hx y ⟨hyB,hyS⟩ (2*h) (by positivity) (by nlinarith [mul_pos hρ hr])).2
    have hInc:ball z h∩Src∩M⊆closedBall y (2*h):=by
      intro w hw
      rw[mem_closedBall]
      exact (dist_triangle w z y).trans (by linarith [mem_ball.mp hw.1.1,show dist z y<h by rw[dist_comm];exact mem_ball.mp hy.1.1])
    have hL:(μ.restrict Src) (ball z h)≤μ (closedBall y (2*h)):=by
      rw[Measure.restrict_apply measurableSet_ball]
      unfold μ surfaceMeasure
      rw[Measure.restrict_apply ((measurableSet_ball (x:=z) (ε:=h)).inter hSr),Measure.restrict_apply measurableSet_closedBall]
      exact measure_mono (fun w hw=>⟨hInc hw,hw.2⟩)
    have hReal:μ.real (closedBall y (2*h))≤Δ*((2^n*C₁*Q.σ i/Q.κ i)/r)*h^n:=by
      have hEq:(Q.area i).real (closedBall y (2*h))=Q.κ i*μ.real (closedBall y (2*h)):=by
        change ((ENNReal.ofReal (Q.κ i) • surfaceMeasure (Q.M i)) (closedBall y (2*h))).toReal=Q.κ i*(μ (closedBall y (2*h))).toReal
        rw[Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hκ.le]
      rw[hEq] at hGrow
      apply (le_of_mul_le_mul_left ?_ hκ)
      refine hGrow.trans_eq ?_
      rw[mul_pow]
      field_simp[hκ.ne',hr.ne'] <;> ring
    exact hL.trans (by rw[←ENNReal.ofReal_toReal (measure_ne_top μ _)];exact ENNReal.ofReal_le_ofReal hReal)
  · have hEmpty:ball z h∩Src∩M=∅:=Set.not_nonempty_iff_eq_empty.mp hne
    have hZero:(μ.restrict Src) (ball z h)=0:=by
      rw[Measure.restrict_apply measurableSet_ball]
      unfold μ surfaceMeasure
      rw[Measure.restrict_apply (measurableSet_ball.inter hSr),hEmpty,measure_empty]
    rw[hZero]
    exact zero_le

end YauGap.Hodge
