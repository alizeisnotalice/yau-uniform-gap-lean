module

public import YauGap.Hodge.GlobalTangentialApproxAlgebra
public import YauGap.Limit.ChamberCollar

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Metric Set Topology
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

/-- Actual two-sided chart data with a compact product ball. The larger
neighborhood carries the smooth inverse and the smaller one is covered
by the compact ball, so moving only the transverse coordinate to zero
never leaves the region where the true defining function is smooth. -/
structure TangentialApproxCollar (M : Set (LocalAmbient n)) (c : Round n→Bool)
    (q : LocalAmbient n) where
  O : Set (LocalAmbient n)
  W : Set (LocalAmbient n)
  openO : IsOpen O
  openW : IsOpen W
  memW : q∈W
  subsetO : W⊆O
  coord : LocalAmbient n→LocalModel n×ℝ
  param : LocalModel n×ℝ→LocalAmbient n
  x : LocalModel n
  r : ℝ
  posr : 0<r
  side : Bool
  smoothCoord : ContDiffOn ℝ ∞ coord O
  smoothParam : ∀ p∈closedBall (x,0) r, ContDiffAt ℝ ∞ param p
  closedParam : ∀ p∈closedBall (x,0) r,
    param p∈O ∧ ‖param p‖=1 ∧ coord (param p)=p ∧ (param p∈M↔p.2=0)
  inverse : ∀ y∈unitSphere n, y∈W→coord y∈closedBall (x,0) r ∧ param (coord y)=y
  interface : ∀ y∈unitSphere n, y∈O→(y∈M↔(coord y).2=0)
  negative : ∀ y∈unitSphere n, y∈O→(coord y).2<0→y∈region M c side
  positive : ∀ y∈unitSphere n, y∈O→0<(coord y).2→y∈region M c (!side)

/-- The collar is produced from the real hypersurface charts and their
actual consistent global choice of chambers. -/
theorem exists_tangentialApproxCollar (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {q : LocalAmbient n} (hq : q∈M) : Nonempty (TangentialApproxCollar M c q) := by
  obtain ⟨U,X,hPatch,x,hx,rfl⟩ := hM.2.2.2.1 q hq
  let i := Fin.last n
  obtain ⟨ν,Y,O,a,b,V,hab,ha,hb,hV,hqV,hReg,hSub,hF,_,_,hY,hYx,hInv,_,hCover⟩ :=
    exists_sphericalInterface_box hPatch hx hM.2.2.1 i (A:=univ) univ_mem
  let F := euclideanSphericalNormalStrip X ν i
  let e := coordinateFaceSplit i
  obtain ⟨s,hL,hR,_,_⟩ := normalCoordinateBox_regions hM hc ⟨hq,hqV⟩ hV i hab ha hb hReg hSub hF hCover
  have hqS : X x∈sphere (0:E (n+2)) 1 := mem_sphere_zero_iff_norm.mpr (hM.2.2.1 _ hq)
  obtain ⟨p₀,hp₀,hFp₀⟩ := hCover ⟨hqS,hqV⟩
  change F p₀=X x at hFp₀
  have hpO : p₀∈O := hSub (openCoordinateBox_subset_closed a b hp₀)
  have hInv₀ : Y (F p₀)=e p₀ := hInv p₀ hpO
  have heq₀ : e p₀=(x,0) := by rw [← hInv₀,hFp₀,hYx]
  let Zold := e.symm ∘ Y
  have hZold : ContinuousAt Zold (X x) := e.symm.continuous.continuousAt.comp hY.continuousAt
  have hZ₀ : Zold (X x)=p₀ := by
    change e.symm (Y (X x))=p₀
    rw [hYx,← heq₀,e.symm_apply_apply]
  obtain ⟨Z,hZsmooth,hZleft⟩ := smooth_inverse_near_regular hReg hpO
  change ∀ᶠ y in 𝓝 (F p₀),Z y∈O ∧ ContDiffAt ℝ ∞ Z y at hZsmooth
  have hZsmooth' : ∀ᶠ y in 𝓝 (X x),Z y∈O ∧ ContDiffAt ℝ ∞ Z y := by rwa [hFp₀] at hZsmooth
  have hOldT : Tendsto Zold (𝓝 (X x)) (𝓝 p₀) := hZ₀ ▸ hZold.tendsto
  have hLeftN : ∀ᶠ y in 𝓝 (X x),Z (F (Zold y))=Zold y := hOldT.eventually hZleft
  have hVN : ∀ᶠ y in 𝓝 (X x),y∈V := hV.mem_nhds hqV
  obtain ⟨Q,hQ,hQo,hqQ⟩ := _root_.mem_nhds_iff.mp (hLeftN.and (hZsmooth'.and hVN))
  let coord := e ∘ Z
  let param := F ∘ e.symm
  have hCoord : ContDiffOn ℝ ∞ coord Q := fun y hy =>
    (e.contDiff.contDiffAt.comp y (hQ hy).2.1.2).contDiffWithinAt
  have hcoord₀ : coord (X x)=(x,0) := by
    have h := (hQ hqQ).1
    rw [hZ₀,hFp₀] at h
    change e (Z (X x))=(x,0)
    rw [h,heq₀]
  have hrepr (y : LocalAmbient n) (hyS : y∈unitSphere n) (hyQ : y∈Q) :
      ∃ p∈WithLp.toLp 2 '' Set.pi univ (fun j=>Ioo (a j) (b j)), F p=y ∧ coord y=e p := by
    obtain ⟨p,hp,hFp⟩ := hCover ⟨mem_sphere_zero_iff_norm.mpr hyS,(hQ hyQ).2.2⟩
    change F p=y at hFp
    have hp' : p∈O := hSub (openCoordinateBox_subset_closed a b hp)
    have heq : Zold y=p := by
      change e.symm (Y y)=p
      rw [← hFp,show Y (F p)=e p from hInv p hp',e.symm_apply_apply]
    have hZ : Z y=p := by
      have hh := (hQ hyQ).1
      rwa [heq,hFp] at hh
    exact ⟨p,hp,hFp,congrArg e hZ⟩
  have hInvQ (y : LocalAmbient n) (hyS : y∈unitSphere n) (hyQ : y∈Q) :
      param (coord y)=y := by
    obtain ⟨p,_,hp,hcoord⟩ := hrepr y hyS hyQ
    rw [hcoord]
    change F (e.symm (e p))=y
    rwa [e.symm_apply_apply]
  have hInQ (y : LocalAmbient n) (hyS : y∈unitSphere n) (hyQ : y∈Q) :
      y∈M ↔ (coord y).2=0 := by
    obtain ⟨p,hp,hFp,hcoord⟩ := hrepr y hyS hyQ
    rw [hcoord,coordinateFaceSplit_apply_snd,← hFp]
    exact (hF p (hSub (openCoordinateBox_subset_closed a b hp))).2
  have hNeg (y : LocalAmbient n) (hyS : y∈unitSphere n) (hyQ : y∈Q)
      (hy : (coord y).2<0) : y∈region M c s := by
    obtain ⟨p,hp,hFp,hcoord⟩ := hrepr y hyS hyQ
    have hi : p i<0 := by rwa [hcoord,coordinateFaceSplit_apply_snd] at hy
    rw [← hFp]
    exact hL ⟨p,by rw [openCoordinateBox_lower_split hb.le]; exact ⟨hp,hi⟩,rfl⟩
  have hPos (y : LocalAmbient n) (hyS : y∈unitSphere n) (hyQ : y∈Q)
      (hy : 0<(coord y).2) : y∈region M c (!s) := by
    obtain ⟨p,hp,hFp,hcoord⟩ := hrepr y hyS hyQ
    have hi : 0<p i := by rwa [hcoord,coordinateFaceSplit_apply_snd] at hy
    rw [← hFp]
    exact hR ⟨p,by rw [openCoordinateBox_upper_split ha.le]; exact ⟨hp,hi⟩,rfl⟩
  have he₀ : e.symm (x,0)=p₀ := by rw [← heq₀,e.symm_apply_apply]
  have hparam₀ : param (x,0)=X x := by change F (e.symm (x,0))=X x; rwa [he₀]
  have hParAt : ContDiffAt ℝ ∞ param (x,0) := by
    have hh := hReg.2.1.contDiffAt (hReg.1.mem_nhds hpO)
    rw [← he₀] at hh
    exact hh.comp _ e.symm.contDiff.contDiffAt
  have hParT : Tendsto param (𝓝 (x,0)) (𝓝 (X x)) := hparam₀ ▸ hParAt.continuousAt.tendsto
  have heT : Tendsto e.symm (𝓝 (x,0)) (𝓝 p₀) := he₀ ▸ e.symm.continuous.continuousAt.tendsto
  have hParamN : ∀ᶠ p in 𝓝 (x,0), e.symm p∈O ∧ Z (F (e.symm p))=e.symm p ∧ param p∈Q :=
    (heT.eventually (hReg.1.mem_nhds hpO)).and ((heT.eventually hZleft).and (hParT.eventually (hQo.mem_nhds hqQ)))
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hParamN
  let r' := r/2
  have hr' : 0<r' := by positivity
  have hClosed (p : LocalModel n×ℝ) (hp : p∈closedBall (x,0) r') :
      e.symm p∈O ∧ Z (F (e.symm p))=e.symm p ∧ param p∈Q :=
    hrB (closedBall_subset_ball (by dsimp [r']; linarith) hp)
  let W := Q∩coord ⁻¹' ball (x,0) r'
  have hW : IsOpen W := hCoord.continuousOn.isOpen_inter_preimage hQo isOpen_ball
  have hqW : X x∈W := ⟨hqQ,by rw [mem_preimage,hcoord₀]; exact mem_ball_self hr'⟩
  refine ⟨⟨Q,W,hQo,hW,hqW,inter_subset_left,coord,param,x,r',hr',s,hCoord,?_,?_,?_,hInQ,hNeg,hPos⟩⟩
  · intro p hp
    exact (hReg.2.1.contDiffAt (hReg.1.mem_nhds (hClosed p hp).1)).comp p e.symm.contDiff.contDiffAt
  · intro p hp
    obtain ⟨hpO,hZp,hpQ⟩ := hClosed p hp
    refine ⟨hpQ,(hF (e.symm p) hpO).1,?_,?_⟩
    · change e (Z (F (e.symm p)))=p
      rw [hZp,e.apply_symm_apply]
    · change F (e.symm p)∈M ↔ p.2=0
      rw [(hF (e.symm p) hpO).2,← coordinateFaceSplit_apply_snd i,e.apply_symm_apply]
  · intro y hyS hyW
    exact ⟨ball_subset_closedBall hyW.2,hInvQ y hyS hyW.1⟩

end YauGap.Hodge
