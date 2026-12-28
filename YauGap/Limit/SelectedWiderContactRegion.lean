module
public import YauGap.Limit.SelectedWiderContacts

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- This is the true open upper-distance support region for the
Caccioppoli receiver, independent of which rotated surface is evaluated.
The small distance condition enforces an uncapped small density radius
by the global lower bound; no continuity of the density radius is assumed. -/
theorem uniform_selected_wider_contact_region (hn:2≤n){K δ:ℝ}(hK:0<K)(hδ:0<δ):
    ∃r C Lc ε:ℝ,0<r∧0<C∧0<Lc∧0<ε∧
      ∀{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
        (P:SelectedPhysicalData M hM){Λ c₀ B:ℝ}(hΛ:0≤Λ){i:ℕ}
        (D:ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B i)
        (H:ActualSelectedPositiveH P (show 0<n by omega) i)
        {δ₀:ℝ}(hδ₀:0<δ₀)(hδ₁:δ₀≤1)
        (hne:(competitors ((P.filtered (show 0<n by omega)).M i) D.v).Nonempty),
      let Q:=P.filtered (show 0<n by omega)
      let DD:=distance (Q.M i) D.v Lc
      (∀x∈D.widerRegion H,r*Q.radius δ₀ i x≤DD x)∧
      (∀x∈D.widerRegion H,Q.radius δ₀ i x<δ₀→Q.radius δ₀ i x<ε→
        DD x≤C*Q.radius δ₀ i x)∧
      Continuous DD∧(∀x y,|DD x-DD y|≤Real.exp Lc*dist x y)∧
      (∀U X,Patch (Q.M i) U X→∀a∈U,0<D.v (X a)→
        ContDiffAt ℝ ∞ (D.v∘X) a∧-Λ≤localLaplacian X (D.v∘X) a)∧
      ∃ R:Set (E (n+2)),IsOpen R∧
        R∩unitSphere n=D.widerRegion H∩{x|0<DD x∧DD x<r*min δ₀ ε}∧
        (∀x∈R∩unitSphere n,0<DD x∧DD x≤C*Q.radius δ₀ i x∧
          ∃ y∈Q.M i,1/4<D.v y ∧ DD x=cost D.v Lc x y∧dist x y≤1):=by
  obtain ⟨r,C,Lc,ε,hr,hC,hLc,hε,hContact⟩:=uniform_selected_wider_contacts hn hK hδ
  refine ⟨r,C,Lc,ε,hr,hC,hLc,hε,?_⟩
  intro M hM P Λ c₀ B hΛ i D H δ₀ hδ₀ hδ₁ hne Q DD
  obtain ⟨hLower,hUpper,hCont,hLip⟩:=hContact P D H hδ₀ hδ₁ hne
  have hReg:=sublevel_contact_regularity (Q.hM i) (Q.hf i) D.hF hΛ
    D.inside_v D.outside_v D.range_v D.equation_v
  obtain ⟨U,hU,hEq⟩:=D.widerRegion_openTrace H
  let R:=U∩{x|0<DD x∧DD x<r*min δ₀ ε}
  have hR:IsOpen R:=hU.inter ((isOpen_lt continuous_const hCont).inter (isOpen_lt hCont continuous_const))
  have hTrace:R∩unitSphere n=D.widerRegion H∩{x|0<DD x∧DD x<r*min δ₀ ε}:=by
    change (U∩{x|0<DD x∧DD x<r*min δ₀ ε})∩unitSphere n=_
    rw[inter_right_comm,hEq]
  refine ⟨hLower,fun x hx hBelow hSmall=>(hUpper x hx hBelow hSmall).1,hCont,hLip,hReg,
    R,hR,hTrace,?_⟩
  intro x hx
  rw[hTrace] at hx
  have hD:Q.radius δ₀ i x<min δ₀ ε:=
    (lt_of_mul_lt_mul_left ((hLower x hx.1).trans_lt hx.2.2) hr.le)
  have hUp:=hUpper x hx.1 (hD.trans_le (min_le_left _ _)) (hD.trans_le (min_le_right _ _))
  obtain ⟨y,hy,he,_⟩:=minimum (Q.hM i).1 D.continuous_v hne Lc x
  obtain ⟨hv,hlen⟩:=hUp.2 y hy he
  exact ⟨hx.2.1,hUp.1,y,hy.1,hv,he,hlen⟩

end YauGap.Limit
