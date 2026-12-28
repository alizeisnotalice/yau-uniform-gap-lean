module

public import YauGap.Normal.Full
public import YauGap.Robin.Smooth

/-! # Robin regularity on traces with nonzero mean -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Normal

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} {s : ℝ}

theorem remove_constant (hM : Hypersurface M) (x : ScalarL2 M) :
    ∃ c : ℝ, x = ((centered hM).orthogonalProjectionOnto x).val + c • surfaceOneL2 hM := by
  let π := (centered hM).orthogonalProjectionOnto
  have hc : π (x - (π x).val) = 0 := by
    rw [map_sub,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,sub_self]
  obtain ⟨c,hc⟩ := (projection_zero hM _).mp hc
  exact ⟨c,by rw [hc,add_sub_cancel]⟩

theorem fullP_smooth (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : E (n+2) → ℝ, ∃ hg : ContDiff ℝ ∞ g,
      surfaceL2 hM g hg.continuous = fullP hM s (surfaceL2 hM f hf.continuous) := by
  let x := surfaceL2 hM f hf.continuous
  let z := (centered hM).orthogonalProjectionOnto x
  obtain ⟨c,hc⟩ := remove_constant hM x
  have hfc : ContDiff ℝ ∞ (fun p => f p - c) := hf.sub contDiff_const
  have hval : surfaceL2 hM (fun p => f p - c) hfc.continuous = z.val := by
    rw [surfaceL2_sub hM hf.continuous (continuous_const (y := c)),const_surfaceL2]
    exact sub_eq_of_eq_add hc
  obtain ⟨a,ha,ha'⟩ := smooth_P_of_smooth hM hn hs hfc z hval
  refine ⟨fun p => a p + c,ha.add contDiff_const,?_⟩
  rw [surfaceL2_add hM ha.continuous (continuous_const (y := c)),const_surfaceL2,ha']
  exact (show fullP hM s x = _ by
    rw [hc,map_add,fullP_centered hM hs,fullP_constant]).symm

theorem fullR_smooth (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : E (n+2) → ℝ, ∃ hg : ContDiff ℝ ∞ g,
      surfaceL2 hM g hg.continuous = fullR hM s (surfaceL2 hM f hf.continuous) := by
  obtain ⟨a,ha,h⟩ := fullP_smooth hM hn hs hf
  refine ⟨fun p => f p - a p,hf.sub ha,?_⟩
  rw [surfaceL2_sub hM hf.continuous ha.continuous,h]
  exact sub_eq_iff_eq_add.mpr ((full_split hM s _).symm.trans (add_comm _ _))

theorem fullFlux_smooth (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : E (n+2) → ℝ, ∃ hg : ContDiff ℝ ∞ g,
      surfaceL2 hM g hg.continuous = fullFlux hM s (surfaceL2 hM f hf.continuous) := by
  obtain ⟨a,ha,h⟩ := fullR_smooth hM hn hs hf
  refine ⟨fun p => s⁻¹ * a p,contDiff_const.mul ha,?_⟩
  rw [surfaceL2_mul hM ha.continuous,h]
  exact inv_smul_smul₀ hs.ne' _

end YauGap.Normal
