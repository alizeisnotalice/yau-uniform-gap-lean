module
public import YauGap.Limit.SelectedAccessibleShrink
public import YauGap.Limit.ActualRotationOscillationBadSet

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Rotation Hodge
  YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- All actual accessible surface patch points lie in the canonical
wider region of the very same D and H (even when the actual radius is
capped). -/
theorem actualAccessiblePatch_in_wider
    {P:SelectedPhysicalData M hM}{hn:0<n}{K Λ c₀ δm B δ₀ θ:ℝ}{L:ℝ≥0}
    (G:SelectedAccessibleGeometry P hn K Λ c₀ δm B δ₀ θ L)(hδ₀:0≤δ₀)(hθ:0≤θ)
    (i:ℕ)(hi : G.N ≤ i):
    actualAccessiblePatch G.base i∩unitSphere n⊆(G.D i hi).widerRegion (G.H i):=by
  intro y hy
  obtain ⟨x,hx⟩:=mem_iUnion.mp hy.1
  obtain ⟨hxC,hBall⟩:=mem_iUnion.mp hx
  have hd:0≤(P.filtered hn).radius δ₀ i x:=densityRadius_nonneg _ _ _ _ _ hδ₀
  exact G.retained_neighborhood i hi x hxC
    ⟨ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith) hd) hBall,hy.2⟩

/-- Uniform local two-point chord Lipschitz bound on the actual
canonical w, valid on the sphere including the common surface trace.
The constants precede the arbitrary cap and all selected surfaces. -/
theorem uniform_selected_wider_chordLip (hn:2≤n){K:ℝ}(hK:0<K):
    ∃ρ L:ℝ,0<ρ∧0<L∧∀{δ₀:ℝ},0<δ₀→δ₀≤1→
      ∀{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
        (P:SelectedPhysicalData M hM){Λ c₀ δ B:ℝ}{i:ℕ}
        (D:ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B i)
        (H:ActualSelectedPositiveH P (show 0<n by omega) i)
        (x:E (n+2))(hx:x∈D.widerRegion H),
      let Q:=P.filtered (show 0<n by omega)
      let d:=Q.radius δ₀ i x
      ∀u∈ball x (ρ*d)∩unitSphere n,∀v∈ball x (ρ*d)∩unitSphere n,
        |(Q.A i).value u-(Q.A i).value v|≤(2*L/d)*dist u v:=by
  obtain ⟨τ,ρ,L,R,C,hτ,hτ16,hρ,hρ16,hL,hR,hC,hLocal⟩:=
    uniform_selected_region_local_allcaps hn hK
  refine ⟨ρ,L,hρ,hL,?_⟩
  intro δ₀ hδ₀ hδ₁ M hM P Λ c₀ δ B i D H x hx Q d
  obtain ⟨a,ha,hRad⟩:=physicalDensityRadius_positive (Q.hM i)
    (show 0<n by omega) (Q.κ i) (Q.hσ i) hδ₀ hδ₁
  have hd:0<d:=ha.trans_le (hRad x hx.1).1
  have hd1:d≤1:=(hRad x hx.1).2.trans hδ₁
  let J:ℝ≥0:=(L/d).toNNReal
  have hJ:(J:ℝ)=L/d:=Real.coe_toNNReal _ (by positivity)
  have hGrad:= (hLocal hδ₀ hδ₁ P D H x hx).1
  have hLip: LipschitzOnWith (2*J) (Q.A i).value (ball x (ρ*d)∩unitSphere n):=
    (Q.A i).lipschitzOn_cap_of_open_gradient hx.1 (mul_pos hρ hd)
      (by nlinarith[mul_le_mul_of_nonneg_right hρ16 hd.le]) J
      (fun s y hs hy=>by
        rw[hJ]
        apply (le_div_iff₀ hd).2
        simpa only[mul_comm] using (hGrad s y hs hy).1)
  intro u hu v hv
  have h:=hLip.dist_le_mul u hu v hv
  rw[Real.dist_eq,NNReal.coe_mul,NNReal.coe_ofNat,hJ] at h
  exact h.trans_eq (by ring)

end YauGap.Limit
