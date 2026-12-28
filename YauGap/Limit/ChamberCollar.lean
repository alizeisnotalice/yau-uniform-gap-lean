module

public import YauGap.Limit.RegularInverse
public import YauGap.Limit.ChamberLipschitz
public import YauGap.Sampling.VolumeCollar
public import YauGap.Green.Localization

@[expose] public noncomputable section

open scoped ContDiff Topology
open Set Filter Metric Function
open YauGap.Geometry YauGap.Separation YauGap.Harmonic

namespace YauGap.Limit

variable {n : ℕ}

structure ActualLocalCollar (M:Set (E (n+2))) (w:E (n+2)→ℝ) (q:E (n+2)) where
  O : Set (E (n+2))
  openO : IsOpen O
  memO : q∈O
  coord : E (n+2)→E n × ℝ
  smoothCoord : ContDiffOn ℝ ∞ coord O
  upper : (E n × ℝ) → ℝ
  lower : (E n × ℝ) → ℝ
  smoothUpper : ContDiff ℝ ∞ upper
  smoothLower : ContDiff ℝ ∞ lower
  common : ∀ u, upper (u,0)=lower (u,0)
  repr : ∀ x∈unitSphere n, x∈O→w x=Sampling.volumePiecewiseTrace upper lower (coord x)
  interface : ∀ x∈unitSphere n, x∈O→(x∈M↔(coord x).2=0)

theorem glueSphereRegions_closure_eq_of_common {M:Set (E (n+2))} (hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c) (B:Bool→E (n+2)→ℝ)
    (hEq:EqOn (B false) (B true) M)(s:Bool) {p:E (n+2)}(hp:p∈closure (region M c s)):
    glueSphereRegions M c B p=B s p:=by
  classical
  rw[hc.region_closure hM] at hp
  rcases hp with hp|hp
  · exact eqOn_glueSphereRegions B s hp
  · have hF:p∉region M c false:=fun h=>(region_subset M c false h).2 hp
    rw[glueSphereRegions,piecewise_eq_of_notMem _ _ _ hF]
    cases s
    · exact (hEq hp).symm
    · rfl

/-- A genuine collar chart around every wall point. The two smooth global
representatives agree on the whole flat zero section after a common cutoff. -/
theorem exists_actualLocalCollar_wall {M:Set (E (n+2))} (hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (B:Bool→E (n+2)→ℝ)(hB:∀s,ContDiff ℝ ∞ (B s))
    (hEq:EqOn (B false) (B true) M){q:E (n+2)}(hq:q∈M):
    Nonempty (ActualLocalCollar M (glueSphereRegions M c B) q):=by
  obtain ⟨U,X,hPatch,x,hx,hrfl⟩:=hM.2.2.2.1 q hq
  subst q
  let i:=Fin.last n
  obtain ⟨ν,Y,O,a,b,V,hab,ha,hb,hV,hqV,hReg,hSub,hF,_,_,hY,hYx,hInv,_,hCover⟩:=
    exists_sphericalInterface_box hPatch hx hM.2.2.1 i (A:=univ) univ_mem
  let F:=euclideanSphericalNormalStrip X ν i
  let e:=coordinateFaceSplit i
  obtain ⟨s,hL,hR,hCL,hCR⟩:=normalCoordinateBox_regions hM hc ⟨hq,hqV⟩ hV i hab ha hb hReg hSub hF hCover
  have hqS:X x∈sphere (0:E (n+2)) 1:=mem_sphere_zero_iff_norm.mpr (hM.2.2.1 _ hq)
  obtain ⟨p₀,hp₀,hFp₀⟩:=hCover ⟨hqS,hqV⟩
  have hpO:p₀∈O:=hSub (openCoordinateBox_subset_closed a b hp₀)
  have heq₀:e p₀=(x,0):=by rw[←hInv p₀ hpO,hFp₀,hYx]
  let Zold:=e.symm ∘ Y
  have hZold : ContinuousAt Zold (X x):=e.symm.continuous.continuousAt.comp hY.continuousAt
  have hZ₀:Zold (X x)=p₀:=by
    change e.symm (Y (X x))=p₀
    rw[hYx,←heq₀,e.symm_apply_apply]
  obtain ⟨Z,hZsmooth,hZleft⟩:=smooth_inverse_near_regular hReg hpO
  have hZsmooth' : ∀ᶠ q in 𝓝 (X x),Z q∈O∧ContDiffAt ℝ ∞ Z q:=by rwa[hFp₀] at hZsmooth
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (hReg.1.mem_nhds hpO)
  let η:ContDiffBump p₀:={rIn:=r/4,rOut:=r/2,rIn_pos:=by positivity,rIn_lt_rOut:=by linarith}
  have hη : tsupport (η : E (n+1)→ℝ)⊆O:=by
    rw[η.tsupport_eq]
    exact (closedBall_subset_ball (show η.rOut<r by change r/2<r;linarith)).trans hball
  let G (t:Bool)(p:E (n+1)):=η p*B t (F p)
  have hG (t:Bool):ContDiff ℝ ∞ (G t):=
    Green.contDiff_mul_of_tsupport η.contDiff (fun p hp=>(hB t).contDiffAt.comp p
      (hReg.2.1.contDiffAt (hReg.1.mem_nhds (hη hp))))
  let up:=G (!s) ∘ e.symm
  let dn:=G s ∘ e.symm
  let coord:=e ∘ Z
  have hOldT:Tendsto Zold (𝓝 (X x)) (𝓝 p₀):=hZ₀ ▸ hZold.tendsto
  have hLeftN:∀ᶠ q in 𝓝 (X x),Z (F (Zold q))=Zold q:=hOldT.eventually hZleft
  have hSmall:∀ᶠ q in 𝓝 (X x),Zold q∈closedBall p₀ η.rIn:=
    hOldT.eventually (closedBall_mem_nhds _ η.rIn_pos)
  obtain ⟨W,hW,hoW,hqW⟩:=_root_.mem_nhds_iff.mp
    (hLeftN.and (hSmall.and (hZsmooth'.and (eventually_mem_set.mpr (hV.mem_nhds hqV)))))
  have hSame : ∀ p∈M, B (!s) p=B s p:=by
    intro p hp
    cases s
    · exact (hEq hp).symm
    · exact hEq hp
  refine ⟨⟨W,hoW,hqW,coord,?_,up,dn,(hG (!s)).comp e.symm.contDiff,(hG s).comp e.symm.contDiff,?_,?_,?_⟩⟩
  · intro q hq
    exact (e.contDiff.contDiffAt.comp q (hW hq).2.2.1.2).contDiffWithinAt
  · intro u
    let p:=e.symm (u,0)
    have hp0:p i=0:=by
      rw[←coordinateFaceSplit_apply_snd i p]
      change (e (e.symm (u,0))).2=0
      rw[e.apply_symm_apply]
    change η p * B (!s) (F p)=η p * B s (F p)
    by_cases hηp:η p=0
    · rw[hηp,zero_mul,zero_mul]
    · have hp: p∈O:=hη (subset_tsupport _ hηp)
      rw[hSame (F p) ((hF p hp).2.mpr hp0)]
  · intro q hqS hqW'
    obtain ⟨p,hp,hFp⟩:=hCover ⟨mem_sphere_zero_iff_norm.mpr hqS,(hW hqW').2.2.2⟩
    change F p=q at hFp
    have hpO':p∈O:=hSub (openCoordinateBox_subset_closed a b hp)
    have heq:Zold q=p:=by
      change e.symm (Y q)=p
      rw[←hFp,show Y (F p)=e p from hInv p hpO',e.symm_apply_apply]
    have hNew:Z q=p:=by
      have hh:Z (F (Zold q))=Zold q:=(hW hqW').1
      rwa[heq,hFp] at hh
    have hη1:η p=1:=η.one_of_mem_closedBall (heq ▸ (hW hqW').2.1)
    have hC:=openCoordinateBox_subset_closed a b hp
    have hco:coord q=e p:=congrArg e hNew
    by_cases hs:0≤p i
    · have hs':0≤(coord q).2:=by rwa[hco,coordinateFaceSplit_apply_snd]
      rw[Sampling.volumePiecewiseTrace,if_pos hs']
      change glueSphereRegions M c B q=up (coord q)
      rw[hco]
      change glueSphereRegions M c B q=η (e.symm (e p))*B (!s) (F (e.symm (e p)))
      rw[e.symm_apply_apply,hη1,one_mul,hFp]
      apply glueSphereRegions_closure_eq_of_common hM hc B hEq (!s)
      rw[←hFp]
      exact hCR ⟨p,mem_closedCoordinateBox_upper_split hC hs,rfl⟩
    · have hs':¬0≤(coord q).2:=by rwa[hco,coordinateFaceSplit_apply_snd]
      rw[Sampling.volumePiecewiseTrace,if_neg hs']
      change glueSphereRegions M c B q=dn (coord q)
      rw[hco]
      change glueSphereRegions M c B q=η (e.symm (e p))*B s (F (e.symm (e p)))
      rw[e.symm_apply_apply,hη1,one_mul,hFp]
      apply glueSphereRegions_closure_eq_of_common hM hc B hEq s
      rw[←hFp]
      exact hCL ⟨p,mem_closedCoordinateBox_lower_split hC (le_of_lt (lt_of_not_ge hs)),rfl⟩
  · intro q hqS hqW'
    obtain ⟨p,hp,hFp⟩:=hCover ⟨mem_sphere_zero_iff_norm.mpr hqS,(hW hqW').2.2.2⟩
    change F p=q at hFp
    have hpO':p∈O:=hSub (openCoordinateBox_subset_closed a b hp)
    have heq:Zold q=p:=by
      change e.symm (Y q)=p
      rw[←hFp,show Y (F p)=e p from hInv p hpO',e.symm_apply_apply]
    have hNew:Z q=p:=by
      have hh:Z (F (Zold q))=Zold q:=(hW hqW').1
      rwa[heq,hFp] at hh
    have hco:coord q=e p:=congrArg e hNew
    rw[hco,coordinateFaceSplit_apply_snd,←hFp]
    exact (hF p hpO').2

end YauGap.Limit
