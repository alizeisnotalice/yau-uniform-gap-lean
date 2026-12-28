module

public import YauGap.Limit.ChamberCollar
public import YauGap.Limit.RescaledStereoChart

@[expose] public noncomputable section

open scoped ContDiff Topology
open Set Filter Metric Function
open YauGap.Geometry YauGap.Separation YauGap.Harmonic

namespace YauGap.Limit

variable {n:ℕ}

/-- At points outside the hypersurface a shifted stereographic chart yields
an actual collar chart with strictly positive transverse coordinate. -/
theorem exists_actualLocalCollar_interior {M:Set (E (n+2))}(hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (B:Bool→E (n+2)→ℝ)(hB:∀s,ContDiff ℝ ∞ (B s))
    {q:E (n+2)}(hq:‖q‖=1)(hqM:q∉M):
    Nonempty (ActualLocalCollar M (glueSphereRegions M c B) q):=by
  have hBoth:q∈region M c false∪region M c true:=by
    rw[region_union]
    exact ⟨mem_sphere_zero_iff_norm.mpr hq,hqM⟩
  obtain ⟨s,hs⟩:∃s:Bool,q∈region M c s:=hBoth.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)
  obtain ⟨U,hU,heq⟩:=hc.region_open hM s
  have hqU:q∈U:=(show q∈Round n∩U from heq ▸ hs).2
  obtain ⟨A,hA,hAonto⟩:=exists_sphericalCoordinateIsometry hq
  let X:=sphericalCoordinateChart q A
  let Z:=sphericalCoordinateInverse q A
  let e:=coordinateFaceSplit (Fin.last n)
  let O₀:=sphericalCoordinateDomain q
  have hO₀:IsOpen O₀:=isOpen_sphericalCoordinateDomain q
  have hqO₀:q∈O₀:=by
    rw[←sphericalCoordinateChart_zero q A]
    exact sphericalCoordinateChart_mem_domain hq hA 0
  have hZ0:Z q=0:=by
    rw[←sphericalCoordinateChart_zero q A]
    exact sphericalCoordinateInverse_leftInverse hq hA 0
  have hZsmooth:ContDiffOn ℝ ∞ Z O₀:=contDiffOn_sphericalCoordinateInverse q A
  let P:=e ∘ Z
  let coord:=fun p:E (n+2)=>( (P p).1,(P p).2+1)
  let W:=O₀∩(U∩{p|0<(coord p).2})
  have hP:ContDiffOn ℝ ∞ P O₀:=e.contDiff.comp_contDiffOn hZsmooth
  have hCoord:ContDiffOn ℝ ∞ coord O₀:=
    (contDiff_fst.comp_contDiffOn hP).prodMk ((contDiff_snd.comp_contDiffOn hP).add contDiffOn_const)
  have hqPos:0<(coord q).2:=by
    change 0<(e (Z q)).2+1
    rw[hZ0,e.map_zero]
    norm_num
  have hW:IsOpen W:=by
    have hPopen:IsOpen (O₀∩{p|0<(coord p).2}):=
      (hCoord.continuousOn.snd).isOpen_inter_preimage hO₀ isOpen_Ioi
    rw[show W=U∩(O₀∩{p|0<(coord p).2}) by unfold W;ext p;simp only [mem_inter_iff];tauto]
    exact hU.inter hPopen
  let back:=fun p:E n×ℝ=>(p.1,p.2-1)
  let f:=B s ∘ X ∘ e.symm ∘ back
  have hBack:ContDiff ℝ ∞ back:=contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hf:ContDiff ℝ ∞ f:=(hB s).comp ((contDiff_sphericalCoordinateChart q A).comp
    (e.symm.contDiff.comp hBack))
  refine ⟨⟨W,hW,⟨hqO₀,hqU,hqPos⟩,coord,hCoord.mono inter_subset_left,f,f,hf,hf,(fun _=>rfl),?_,?_⟩⟩
  · intro p hpS hpW
    have hpR:p∈region M c s:=heq.symm ▸ ⟨mem_sphere_zero_iff_norm.mpr hpS,hpW.2.1⟩
    have hb:back (coord p)=e (Z p):=by
      apply Prod.ext
      · rfl
      · change (e (Z p)).2+1-1=(e (Z p)).2
        ring
    rw[eqOn_glueSphereRegions B s hpR,Sampling.volumePiecewiseTrace,if_pos hpW.2.2.le]
    change B s p=B s (X (e.symm (back (coord p))))
    rw[hb,e.symm_apply_apply]
    exact congrArg (B s) (sphericalCoordinateChart_inverse_of_mem_domain hq hA hAonto hpS hpW.1).symm
  · intro p hpS hpW
    have hpR:p∈region M c s:=heq.symm ▸ ⟨mem_sphere_zero_iff_norm.mpr hpS,hpW.2.1⟩
    exact iff_of_false (region_subset M c s hpR).2 hpW.2.2.ne'

/-- Actual common-trace collar charts cover the whole sphere. All of their
coordinate maps and global flat-side functions are constructed above, rather
than introduced as geometric assumptions in the weighted-volume receiver. -/
theorem exists_actualChamberCollarCover {M:Set (E (n+2))}(hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (B:Bool→E (n+2)→ℝ)(hB:∀s,ContDiff ℝ ∞ (B s))(hEq:EqOn (B false) (B true) M):
    ∃ (O:unitSphere n→Set (E (n+2))) (Y:unitSphere n→E (n+2)→E n×ℝ)
      (a b:unitSphere n→E n×ℝ→ℝ),
      (∀ i,IsOpen (O i)) ∧ unitSphere n⊆⋃ i,O i ∧
      (∀ i,ContDiffOn ℝ ∞ (Y i) (O i)) ∧
      (∀ i,ContDiff ℝ ∞ (a i)) ∧ (∀ i,ContDiff ℝ ∞ (b i)) ∧
      (∀ i u,a i (u,0)=b i (u,0)) ∧
      (∀ i (x:unitSphere n),x.val∈O i→glueSphereRegions M c B x.val=Sampling.volumePiecewiseTrace (a i) (b i) (Y i x.val)) ∧
      (∀ i (x:unitSphere n),x.val∈O i→(x.val∈M↔(Y i x.val).2=0)):=by
  have hEach (q:unitSphere n):Nonempty (ActualLocalCollar M (glueSphereRegions M c B) q.val):=by
    by_cases hqM:q.val∈M
    · exact exists_actualLocalCollar_wall hM hc B hB hEq hqM
    · exact exists_actualLocalCollar_interior hM hc B hB q.property hqM
  let C (q:unitSphere n):ActualLocalCollar M (glueSphereRegions M c B) q.val:=(hEach q).some
  refine ⟨fun i=>(C i).O,fun i=>(C i).coord,fun i=>(C i).upper,fun i=>(C i).lower,
    fun i=>(C i).openO,?_,fun i=>(C i).smoothCoord,fun i=>(C i).smoothUpper,
    fun i=>(C i).smoothLower,fun i=>(C i).common,fun i x hx=>(C i).repr x.val x.property hx,
    fun i x hx=>(C i).interface x.val x.property hx⟩
  intro q hq
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,(C ⟨q,hq⟩).memO⟩

end YauGap.Limit
