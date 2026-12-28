module

public import YauGap.Limit.SupportedHelmholtzRepresentative
public import YauGap.Normalization.ScalarSardBoundary

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Normalization

variable {d:ℕ}{M:Set (E ((d+1)+2))}{hM:Hypersurface M}

/-- True smooth representative of the weak Helmholtz solution on an
actual regular sublevel, extending smoothly to the entire closed
sublevel. Sard and the real half-space chart justify the full boundary
regularity; no trace range or PDE conclusion is assumed. -/
theorem WeakHelmholtzDirichlet.smooth_sublevel
    {f:E ((d+1)+2)→ℝ}(hf:ContDiff ℝ ∞ f){t lam:ℝ}
    {u₀:E ((d+1)+2)→ℝ}
    (w:WeakHelmholtzDirichlet lam hM {x|f x<t} u₀)
    (hReg:∀x∈M,f x=t→surfaceGradient M f x≠0):
    ∃F:E ((d+1)+2)→ℝ,ContDiff ℝ ∞ F ∧
      (w.u:E ((d+1)+2)→ℝ)=ᵐ[(surfaceMeasure M).restrict {x|f x<t}] F:=by
  let O:={x:E ((d+1)+2)|f x<t}
  have hLoc (x:E ((d+1)+2))(hx:x∈M):LocalRepresentative w.u O x:=by
    rcases lt_trichotomy (f x) t with hlt|heq|hgt
    · obtain ⟨U,X,hX,z,hz,rfl⟩:=hM.2.2.2.1 x hx
      obtain ⟨V,hv,hm,hvu,_,F,hF,he⟩:=w.smooth_interior (Nat.succ_pos d) hX hz hlt
      exact ambient_on_side hM hX w.isOpen hv hvu hm hF
        (he.filter_mono (ae_mono (Measure.restrict_mono_set _ inter_subset_left)))
    · obtain ⟨U,X,z,hX,hz,hxz,hzi,hSide⟩:=exists_regular_sublevel_patch hM hf hx heq (hReg x hx heq)
      let i:=Fin.last d
      obtain ⟨r,hr,hU,hB⟩:=exists_coercive_ball hX (Nat.succ_pos d) hz lam
      have hD:ParamSide (halfBall i true z r) (closedBall z r) X O:=by
        intro y hy
        rw[mem_interior_halfBall,and_iff_right hy]
        have h:=hSide y (hU (interior_subset hy))
        simpa [ray,interior_Ici,O,i] using h
      obtain ⟨p,hm,hp,hw⟩:=w.tangential_on_halfBall hX hr hU hD hB
      obtain ⟨ρ,hρ,_,G,hG,hRep⟩:=exists_smooth_ae_weakHelmholtz_halfBall hX hzi hr hU
        (s:=fun j=>w.seq j∘X)
        (fun j y hy=>((w.smooth j).comp_contDiffOn hX.2.1).contDiffAt
          (hX.1.mem_nhds (hU hy.1))) hm hp hw
      have hSide':∀y∈U,X y∈O↔y i∈interior (ray true):=by
        intro y hy
        simpa [ray,interior_Ici,O,i] using hSide y hy
      rw[←hxz]
      exact w.boundary_representative hX hr hU hSide' hp hρ hG hRep
    · let W:={q:E ((d+1)+2)|t<f q}
      have hW:IsOpen W:=isOpen_lt continuous_const hf.continuous
      refine ⟨W,hW,hgt,0,contDiff_const,?_⟩
      have hE:W∩O=∅:=by
        ext q
        constructor
        · intro h
          exact (not_lt_of_ge (show t≤f q from (show t<f q from h.1).le) (show f q<t from h.2)).elim
        · simp
      rw[hE,Measure.restrict_empty]
      rw[ae_zero];exact Filter.eventually_bot
  exact glue_on_side hM w.isOpen hLoc

end YauGap.Limit
