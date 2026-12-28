module
public import YauGap.Limit.ActualLocalMargin

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- Fixed accessible radius and fixed contact weight for the same
selected actual Dirichlet cutoff. The upper contact-support estimates
hold on an arbitrary evaluation surface, in particular every rotation
of the original, as long as the center is in the stated wider region.
The remaining local input is precisely the actual §4.2 scaled bound
for the canonical V representative. -/
theorem uniform_selected_center_contacts (hn:2≤n){δ₀ δ ρ L₁:ℝ}
    (hδ₀:0<δ₀)(hδ₁:δ₀≤1)(hδ:0<δ)(hρ:0<ρ)(hρ1:ρ≤1)(hL₁:0≤L₁):
    ∃r C L ε:ℝ,0<r∧0<C∧0<L∧0<ε∧
      ∀{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
        (P:SelectedPhysicalData M hM){K Λ c₀ B:ℝ}(hΛ:0≤Λ){i:ℕ}
        (D:ActualSelectedCenter P (by omega) K Λ c₀ δ B i)
        {N:Set (E (n+2))}(hN:Hypersurface N)
        {U:Set (E n)}{X:E n→E (n+2)}(hX:Patch N U X){a:E n}(ha:a∈U),
      let Q:=P.filtered (by omega)
      let x:=X a
      let d:=Q.radius δ₀ i x
      x∈unitSphere n→d<ε→1/4≤(Q.B i).value x→D.Z.value x≤1-δ/2→
      (∀s y,y∈region (Q.M i) (Q.c i) s→y∈ball x (ρ*d)→
        d*‖roundGradient ((Q.B i).chambers s) y‖≤L₁)→
      r*d≤distance (Q.M i) D.v L x∧distance (Q.M i) D.v L x≤C*Real.exp (3*L/4)*d∧
      (∀y z,|distance (Q.M i) D.v L y-distance (Q.M i) D.v L z|≤Real.exp L*dist y z)∧
      (∃J:E n→ℝ,ContDiffAt ℝ ∞ J a∧J a=Real.log (distance (Q.M i) D.v L x)∧
        (∀ᶠ z in 𝓝 a,Real.log (distance (Q.M i) D.v L (X z))≤J z)∧
        contract X a J-fderiv ℝ J a (tangentCoordinate X a (contract X a X))≤
          1+2*L*Λ-contactCoercivity n L*contactGradientSq X a J):=by
  obtain ⟨r,hr,hrρ,hExcl⟩:=uniform_sublevel_local_exclusion hρ hρ1 hL₁
  obtain ⟨C,ε₁,hC,hε₁,hNear⟩:=uniform_center_near_competitor n hn
    (α:=1024) (δ:=δ/2) (by norm_num) (by positivity) hδ₀ hδ₁
  obtain ⟨L,ε₂,hL,hε₂,hContact⟩:=uniform_actual_sublevel_contacts n (show 0<n by omega) hr hC
  let ε:=min ε₁ ε₂
  refine ⟨r,C,L,ε,hr,hC,hL,lt_min hε₁ hε₂,?_⟩
  intro M hM P K Λ c₀ B hΛ i D N hN U X hX a ha Q x d hx hdε hV hZ hGrad
  obtain ⟨b,hb,hR⟩:=physicalDensityRadius_positive (Q.hM i) (show 0<n by omega)
    (Q.κ i) (Q.hσ i) hδ₀ hδ₁
  have hd:0<d:=hb.trans_le (hR x hx).1
  have hd1:d≤1:=(hR x hx).2.trans hδ₁
  have hMargin:=hExcl (Q.B i) hx hd hd1 hV hGrad
  let p:sphere (0:E (n+2)) 1:=⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hD:d=densityRadius (volumeSphereTraceMeasure (Q.M i) (ENNReal.ofReal (Q.κ i))) n (Q.σ i) δ₀ p:=
    physicalDensityRadius_eq_subtype (Q.hM i) (Q.κ i) (Q.σ i) δ₀ p
  have hd':densityRadius (volumeSphereTraceMeasure (Q.M i) (ENNReal.ofReal (Q.κ i))) n (Q.σ i) δ₀ p≤ε₁:=by
    rw[←hD]
    exact hdε.le.trans (min_le_left _ _)
  have hNear':=hNear (Q.hM i) (Q.hc i) (P.hκ i) (P.hσ i) D.hg D.hz D.Z D.resolvent_z
    D.range_Z (fun q hq hV=>D.g_eq_one hq hV) p hd' hZ
  have hN':∃y∈Q.M i,1/2≤D.v y∧dist x y≤C*d:=by
    rw[hD]
    exact hNear'
  exact hContact (Q.hM i) hN (Q.hf i) D.hF D.continuous_v D.threshold.2.le hΛ
    D.inside_v D.outside_v D.range_v D.equation_v U X hX a ha d hd
    (hdε.trans_le (min_le_right _ _)) hMargin hN'

end YauGap.Limit
