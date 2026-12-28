module

public import YauGap.Hodge.GlobalTangentialApproxBlend

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Metric Set Topology
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

/-- Every point of the sphere has either a real oriented interface collar
or an open neighborhood contained on one side. All derivative estimates
are obtained from the collar geometry and common tangential trace. -/
structure TangentialBlendSite (M : Set (LocalAmbient n)) (c : Round n→Bool)
    (V : Bool→LocalAmbient n→LocalAmbient n) (q : LocalAmbient n) where
  O : Set (LocalAmbient n)
  openO : IsOpen O
  memO : q∈O
  τ : LocalAmbient n→ℝ
  smoothτ : ContDiffOn ℝ ∞ τ O
  side : Bool
  interface : ∀ y∈unitSphere n, y∈O→(y∈M↔τ y=0)
  negative : ∀ y∈unitSphere n, y∈O→τ y<0→y∈region M c side
  positive : ∀ y∈unitSphere n, y∈O→0<τ y→y∈region M c (!side)
  wedgeBound : ∀ u v,∃ C:ℝ,0≤C ∧ ∀ y∈unitSphere n,y∈O→
    |tangentialJumpWedge τ (fun z=>V (!side) z-V side z) u v y|≤C*|τ y|

theorem exists_tangentialBlendSite (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (V : Bool→LocalAmbient n→LocalAmbient n) (hV : ∀ s,ContDiff ℝ ∞ (V s))
    (hCommon : ∀ y∈M,surfaceTangent M y (radialTangentField (V false) y)=
      surfaceTangent M y (radialTangentField (V true) y))
    {q : LocalAmbient n} (hq : q∈unitSphere n) : Nonempty (TangentialBlendSite M c V q) := by
  classical
  by_cases hm : q∈M
  · obtain ⟨P⟩ := exists_tangentialApproxCollar hM hc hm
    let τ := Prod.snd∘P.coord
    refine ⟨⟨P.W,P.openW,P.memW,τ,contDiff_snd.comp_contDiffOn (P.smoothCoord.mono P.subsetO),
      P.side,?_,?_,?_,?_⟩⟩
    · intro y hy hyW
      exact P.interface y hy (P.subsetO hyW)
    · intro y hy hyW hτ
      exact P.negative y hy (P.subsetO hyW) hτ
    · intro y hy hyW hτ
      exact P.positive y hy (P.subsetO hyW) hτ
    · intro u v
      refine tangentialApproxCollar_wedge_bound hM P (fun z=>V (!P.side) z-V P.side z)
        ((hV _).sub (hV _)) (fun y hy=>?_) u v
      rw [radialTangentField_sub]
      change surfaceTangent M y (radialTangentField (V (!P.side)) y-radialTangentField (V P.side) y)=0
      rw [map_sub]
      cases P.side <;> simp only [Bool.not_false,Bool.not_true] <;> rw [hCommon y hy,sub_self]
  · have hq' : q∈region M c false∪region M c true := by
      rw [region_union]
      exact ⟨mem_sphere_zero_iff_norm.mpr hq,hm⟩
    obtain ⟨s,hs⟩ : ∃ s,q∈region M c s := hq'.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)
    obtain ⟨O,hO,hEq⟩ := hc.region_open hM s
    have hqO : q∈O := by rw [hEq] at hs; exact hs.2
    refine ⟨⟨O,hO,hqO,fun _=>-1,contDiffOn_const,s,?_,?_,?_,?_⟩⟩
    · intro y hy hyO
      have hreg : y∈region M c s := by rw [hEq]; exact ⟨mem_sphere_zero_iff_norm.mpr hy,hyO⟩
      have hyM := (region_subset M c s hreg).2
      simp [hyM]
    · intro y hy hyO _
      rw [hEq]
      exact ⟨mem_sphere_zero_iff_norm.mpr hy,hyO⟩
    · intro y hy hyO h
      norm_num at h
    · intro u v
      refine ⟨0,le_rfl,fun y hy hyO=>?_⟩
      unfold tangentialJumpWedge roundGradient
      simp [gradient_const,roundProjection]

end YauGap.Hodge
