module
public import YauGap.Rotation.ProjectedGradientRegularSelectedPatchGeometry
public import YauGap.Hodge.ActualProductTestWedgePatchGroup
public import YauGap.Rotation.ProjectedGradientRegularActualPackage

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric Finset
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}{T:ActualSpatialContactFamily G a C Lc ε}
variable {i:ℕ}{hi:G.N ≤ i}{ρ τ C₁:ℝ}(F:ActualProductWedgePatches T i hi ρ τ C₁)

theorem projectedRegular_patch_overlap_lintegral (hρ:0<ρ)(hLc:0<Lc)
    (μ:Measure V)(hμ:∀ᵐx∂μ,x∈unitSphere n)(f:V→ℝ≥0∞)(hf:Measurable f):
    (∑j∈T.F.I i,∑x∈F.centers j,∫⁻y in closedBall x (3*ρ*T.F.r i j),f y∂μ)≤
      (4*21^(n+2):ℝ≥0∞)*(∫⁻y in ⋃j∈T.F.I i,support (T.F.Aroot i j),f y∂μ):=by
  classical
  let I:=T.F.I i
  let O(j:ℤ):Set V:=support (T.F.Aroot i j)
  let U(j:ℤ)(x:V):Set V:=closedBall x (3*ρ*T.F.r i j)∩unitSphere n
  let Q:=⋃j∈I,O j
  have hO(j:ℤ):MeasurableSet (O j):=(measurableSet_eq_fun (T.F.Aroot_measurable_actual i j hLc) measurable_const).compl
  have hQ:MeasurableSet Q:=MeasurableSet.biUnion I.countable_toSet (fun j _=>hO j)
  have hU(j:ℤ)(x:V):MeasurableSet (U j x):=measurableSet_closedBall.inter (isCompact_unitSphere n).measurableSet
  have hIncl(j:ℤ)(hj:j∈I)(x:V)(hx:x∈F.centers j):U j x⊆O j:=by
    intro y hy
    have h:=F.wide_one j hj x hx y hy
    exact fun hz=>by rw [ActualSpatialCutoffFamily.A,hz,zero_pow (by decide:(2:ℕ)≠0)] at h;norm_num at h
  have hEq(j:ℤ)(x:V):μ.restrict (closedBall x (3*ρ*T.F.r i j))=μ.restrict (U j x):=by
    apply Measure.restrict_congr_set
    filter_upwards [hμ] with y hy
    simp [U,hy]
  have hLocal(j:ℤ)(hj:j∈I):
      (∑x∈F.centers j,∫⁻y in closedBall x (3*ρ*T.F.r i j),f y∂μ)≤
        ((21:ℕ)^(n+2):ℝ≥0∞)*(∫⁻y in O j,f y∂μ):=by
    simp_rw [hEq]
    have hCnt(y:V):((F.centers j).filter (fun x=>y∈U j x)).card≤21^(n+2):=
      (Finset.card_le_card (fun x hx=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩)).trans
        (F.overlap_local j hj y)
    simpa only [Nat.cast_pow] using angularScale_trace_overlap_lintegral μ (F.centers j) (U j) (O j) (hO j)
      (fun x _=>hU j x) (hIncl j hj) (21^(n+2)) (fun y=>by
        convert hCnt y using 1 <;> congr 1 <;> ext x <;> simp) f hf
  have hAll:(∑j∈I,∫⁻y in O j,f y∂μ)≤(4:ℝ≥0∞)*(∫⁻y in Q,f y∂μ):=
    angularScale_trace_overlap_lintegral μ I O Q hQ (fun j _=>hO j)
      (fun j hj y hy=>mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hy⟩⟩) 4
      (fun y=>by simpa only [I,O,Function.mem_support] using (T.F.actualSpatial_family_overlap i y).1) f hf
  calc
    _≤∑j∈I,((21:ℕ)^(n+2):ℝ≥0∞)*(∫⁻y in O j,f y∂μ):=Finset.sum_le_sum hLocal
    _=((21:ℕ)^(n+2):ℝ≥0∞)*(∑j∈I,∫⁻y in O j,f y∂μ):=by rw [Finset.mul_sum]
    _≤((21:ℕ)^(n+2):ℝ≥0∞)*(4*(∫⁻y in Q,f y∂μ)):=mul_le_mul_right hAll _
    _=_:=by push_cast;ring

theorem projectedRegular_patch_source_overlap_lintegral (hρ:0<ρ)(hLc:0<Lc)
    (μ:Measure V)(hμ:∀ᵐx∂μ,x∈unitSphere n)(f:V→ℝ≥0∞)(hf:Measurable f):
    (∑j∈T.F.I i,∑x∈F.centers j,∫⁻y in actualProductWedgePatchSource T ρ i j x,f y∂μ)≤
      (4*21^(n+2):ℝ≥0∞)*(∫⁻y in ⋃j∈T.F.I i,support (T.F.Aroot i j),f y∂μ):=by
  refine (Finset.sum_le_sum (fun j hj=>Finset.sum_le_sum (fun x hx=>?_))).trans
    (projectedRegular_patch_overlap_lintegral F hρ hLc μ hμ f hf)
  exact lintegral_mono' (Measure.restrict_mono (show actualProductWedgePatchSource T ρ i j x⊆
    closedBall x (3*ρ*T.F.r i j) from inter_subset_right.trans
      (closedBall_subset_closedBall (by nlinarith [mul_pos hρ (T.F.scale i j hj).1])) ) le_rfl) le_rfl

end YauGap.Rotation
