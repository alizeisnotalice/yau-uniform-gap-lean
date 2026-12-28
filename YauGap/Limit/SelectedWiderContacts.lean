module
public import YauGap.Limit.SelectedAccessibleGeometry

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- The small-radius near competitor bound has uniform constants before
the arbitrary radius cap. At the cap itself only the exclusion (lower
distance bound) will be used. -/
theorem uniform_center_near_competitor_allcaps (n:ℕ)(hn:2≤n){δ:ℝ}(hδ:0<δ):
    ∃C ε:ℝ,0<C∧0<ε∧
      ∀{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
        (P:SelectedPhysicalData M hM){K Λ c₀ B:ℝ}{i:ℕ}
        (D:ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B i)
        {δ₀:ℝ}(hδ₀:0<δ₀)(hδ₁:δ₀≤1)
        (x:E (n+2))(hx:x∈unitSphere n),
      let Q:=P.filtered (show 0<n by omega)
      let d:=Q.radius δ₀ i x
      d<δ₀ → d≤ε → D.Z.value x≤1-δ/2 →
      ∃ y∈Q.M i,1/2≤D.v y∧dist x y≤C*d:=by
  obtain ⟨C,ε,hC,hε,hAbs⟩:=localAbsorption_continuous n hn
    (show 0<(1024:ℝ)⁻¹ by positivity) (half_pos hδ)
  refine ⟨C,ε,hC,hε,?_⟩
  intro M hM P K Λ c₀ B i D δ₀ hδ₀ hδ₁ x hx Q d hBelow hSmall hZ
  let p:sphere (0:E (n+2)) 1:=⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hEq:d=densityRadius (volumeSphereTraceMeasure (Q.M i) (ENNReal.ofReal (Q.κ i)))
    n (Q.σ i) δ₀ p:=physicalDensityRadius_eq_subtype (Q.hM i) _ _ _ p
  by_contra! hNone
  have hOne:EqOn D.g (fun _=>1) (Q.M i∩ball x (C*d)):=by
    intro y hy
    apply D.g_eq_one hy.1
    by_contra! hgt
    have hfar:=hNone y hy.1 hgt.le
    exact (not_lt_of_ge (mem_ball.mp hy.2).le) (by simpa only[dist_comm] using hfar)
  have hDist:localAbsorptionDistribution (Q.area i) ((1024:ℝ)⁻¹/Q.σ i)
      (ball x (C*d)) (fun y=>1-D.Z.value y):=by
    intro φ hφ hSupp
    have he:=Frequency.one_sub_resolvent_local_absorption (Q.hM i) (Q.hc i) D.hg D.hz D.Z
      (P.hκ i) (P.hσ i) (show 0<(1024:ℝ) by norm_num) D.resolvent_z
      (ball x (C*d)) hOne hφ hSupp
    rw[show (1024:ℝ)⁻¹/Q.σ i=(1024*Q.σ i)⁻¹ by rw[div_eq_mul_inv,mul_inv_rev,mul_comm]]
    exact he
  have hCont:ContinuousOn (fun y=>1-D.Z.value y) (unitSphere n):=
    continuousOn_const.sub D.Z.continuousOn_value
  have hBound (y:E (n+2))(hy:y∈unitSphere n):0≤1-D.Z.value y∧1-D.Z.value y≤1:=
    ⟨sub_nonneg.mpr (D.range_Z y hy).2,sub_le_self _ (D.range_Z y hy).1⟩
  have h:=hAbs (Q.hM i) (ENNReal.ofReal (Q.κ i)) ENNReal.ofReal_ne_top (Q.hσ i)
    hδ₀ hδ₁ p (hEq.symm ▸ hBelow) (hEq.symm ▸ hSmall) (fun y=>1-D.Z.value y)
    (measurable_const.sub D.Z.measurable_value) hCont hBound
    (by rw[←hEq];exact hDist)
  change 1-D.Z.value x<δ/2 at h
  linarith

/-- All contacts on the same genuine wider region, with constants first
and the density cap afterwards. The upper bound and strict interior
contact conclusion are deliberately restricted to uncapped sufficiently
small radii. -/
theorem uniform_selected_wider_contacts (hn:2≤n){K δ:ℝ}(hK:0<K)(hδ:0<δ):
    ∃r C Lc ε:ℝ,0<r∧0<C∧0<Lc∧0<ε∧
      ∀{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
        (P:SelectedPhysicalData M hM){Λ c₀ B:ℝ}{i:ℕ}
        (D:ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B i)
        (H:ActualSelectedPositiveH P (show 0<n by omega) i)
        {δ₀:ℝ}(hδ₀:0<δ₀)(hδ₁:δ₀≤1)
        (hne:(competitors ((P.filtered (show 0<n by omega)).M i) D.v).Nonempty),
      let Q:=P.filtered (show 0<n by omega)
      let DD:=distance (Q.M i) D.v Lc
      (∀x∈D.widerRegion H,r*Q.radius δ₀ i x≤DD x)∧
      (∀x∈D.widerRegion H,Q.radius δ₀ i x<δ₀→Q.radius δ₀ i x<ε→
        DD x≤C*Q.radius δ₀ i x∧
        (∀y∈competitors (Q.M i) D.v,DD x=cost D.v Lc x y→1/4<D.v y∧dist x y≤1))∧
      Continuous DD∧(∀x y,|DD x-DD y|≤Real.exp Lc*dist x y):=by
  obtain ⟨τ,ρ,L,R,C₀,hτ,hτ16,hρ,hρ16,hL,hR,hC₀,hLocal⟩:=
    uniform_selected_region_local_allcaps hn hK
  obtain ⟨r,hr,hrρ,hExcl⟩:=uniform_sublevel_local_exclusion hρ (by linarith) hL.le
  obtain ⟨C₅,ε₁,hC₅,hε₁,hNear⟩:=uniform_center_near_competitor_allcaps n hn hδ
  obtain ⟨Lc,hLc,hAdm⟩:=admissible_contacts (X:=E (n+2)) hr hC₅
  let C:=C₅*Real.exp (3*Lc/4)
  have hC:0<C:=by unfold C;positivity
  let ε:=min ε₁ C⁻¹
  refine ⟨r,C,Lc,ε,hr,hC,hLc,lt_min hε₁ (inv_pos.mpr hC),?_⟩
  intro M hM P Λ c₀ B i D H δ₀ hδ₀ hδ₁ hne Q DD
  obtain ⟨a,ha,hRad⟩:=physicalDensityRadius_positive (Q.hM i) (show 0<n by omega)
    (Q.κ i) (Q.hσ i) hδ₀ hδ₁
  have hFar (x:E (n+2))(hx:x∈D.widerRegion H):
      ∀ y ∈ Q.M i, 0 < D.v y → r * Q.radius δ₀ i x ≤ dist x y:=by
    apply sublevel_excludes_positive_competitor D.threshold.2.le D.outside_v
    have hD:=hRad x hx.1
    exact hExcl (Q.B i) hx.1 (ha.trans_le hD.1) (hD.2.trans hδ₁) hx.2.1.le
      (fun s y hs hy=>((hLocal hδ₀ hδ₁ P D H x hx).1 s y hs hy).2.1)
  refine ⟨?_,?_,continuous_distance (Q.hM i).1 D.continuous_v hne hLc.le,
    distance_lipschitz (Q.hM i).1 D.continuous_v hne hLc.le⟩
  · intro x hx
    obtain ⟨y,hy,he,_⟩:=minimum (Q.hM i).1 D.continuous_v hne Lc x
    change r*Q.radius δ₀ i x≤distance (Q.M i) D.v Lc x
    rw[he]
    exact (hFar x hx y hy.1 (by linarith[show 1/4≤D.v y from hy.2])).trans
      (chord_le_cost hLc.le x y hy.2 (D.range_v y hy.1).2)
  · intro x hx hBelow hSmall
    have hD:=hRad x hx.1
    have hN:=hNear P D hδ₀ hδ₁ x hx.1 hBelow (hSmall.le.trans (min_le_left _ _)) hx.2.2.2.2.le
    obtain ⟨_,_,hUpper,hAll⟩:=hAdm Lc le_rfl (Q.M i) D.v x (Q.radius δ₀ i x)
      (Q.hM i).1 D.continuous_v (fun y hy=>(D.range_v y hy).2) (ha.trans_le hD.1)
      (hFar x hx) hN
    refine ⟨hUpper,?_⟩
    intro y hy he
    obtain ⟨hv,_,hShort⟩:=hAll y hy he
    exact ⟨hv,(hShort 1 (by rw[one_div];exact hSmall.trans_le (min_le_right _ _))).le⟩

/-- Actual canonical wider region is relatively open on the sphere. -/
theorem ActualSelectedCenter.widerRegion_openTrace
    {P:SelectedPhysicalData M hM}{hn:0<n}{K Λ c₀ δ B:ℝ}{i:ℕ}
    (D:ActualSelectedCenter P hn K Λ c₀ δ B i)(H:ActualSelectedPositiveH P hn i):
    ∃ U:Set (E (n+2)),IsOpen U∧U∩unitSphere n=D.widerRegion H:=by
  let S:=unitSphere n
  let V: S→ℝ:=fun x=>((P.filtered hn).B i).value x.val
  let W: S→ℝ:=fun x=>H.A.value x.val
  let Z: S→ℝ:=fun x=>D.Z.value x.val
  have hV:Continuous V:=((P.filtered hn).B i).continuousOn_value.restrict
  have hW:Continuous W:=H.A.continuousOn_value.restrict
  have hZ:Continuous Z:=D.Z.continuousOn_value.restrict
  have ho:IsOpen (Subtype.val ⁻¹' D.widerRegion H : Set S):=by
    have he:(Subtype.val ⁻¹' D.widerRegion H:Set S)=
      {x|(1/4:ℝ)<V x}∩({x|V x<4}∩({x|W x<4*K}∩{x|Z x<1-δ/2})):=by
        ext x
        change (x.val∈S∧(1/4:ℝ)<V x∧V x<4∧W x<4*K∧Z x<1-δ/2)↔_
        simp only[x.property,true_and,mem_inter_iff,mem_setOf_eq]
    rw[he]
    exact (isOpen_lt continuous_const hV).inter ((isOpen_lt hV continuous_const).inter
      ((isOpen_lt hW continuous_const).inter (isOpen_lt hZ continuous_const)))
  obtain ⟨U,hU,hEq⟩:=isOpen_induced_iff.mp ho
  refine ⟨U,hU,?_⟩
  ext x
  constructor
  · intro hx
    have h:(⟨x,hx.2⟩:S)∈Subtype.val⁻¹'U:=hx.1
    rw[hEq] at h
    exact h
  · intro hx
    have h:(⟨x,hx.1⟩:S)∈Subtype.val⁻¹'D.widerRegion H:=hx
    rw[←hEq] at h
    exact ⟨h,hx.1⟩

end YauGap.Limit
