module
public import YauGap.Hodge.ActualProductTestWedgeAlphaFields
public import YauGap.Sampling.ActualSpatialCutoffPhysicalLip

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset ContinuousLinearMap
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {Ms:ℕ→Set (LocalAmbient n)} {hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

/-- Active cutoffs see the literal unclipped log-distance. This identity
holds on an actual neighborhood and hence for the actual radial derivatives. -/
theorem actualProduct_alpha_local_eq (ha:0<a)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hLc:0<Lc)(hε:0<ε)
    (i:ℕ)(hi:G.N ≤ i)(j:ℤ)(hj:j∈T.F.I i) (φ:ℝ→ℝ)
    (x:V)(hx:x∈unitSphere n)(hχ:T.F.chi i j x≠0):
    radialExtension (fun y=>T.F.chi i j y*deriv φ (((P.filtered hn).A i).value y))=ᶠ[𝓝 x]
       radialExtension (fun y=>actualProductAlphaOuter K δ j φ (fun l=>actualProductAlphaFields T i hi j l y)):=by
  let Q:=P.filtered hn
  let D:=G.D i hi
  have hW: T.F.lower i<T.F.Ddist i x ∧ T.F.r i j/4<T.F.Ddist i x ∧ T.F.Ddist i x<4*T.F.r i j:=
    (T.F.actualSpatial_family_weight_one ha hcap hε hK hδ i hi x hx j hj (Or.inl hχ)).2
  have hr:0<T.F.r i j:=(T.F.scale i j hj).1
  have hDD:Continuous (T.F.Ddist i):=by
    unfold ActualSpatialCutoffFamily.Ddist
    simp only[dite_eq_left hi]
    exact (weightedDistance_lipschitz (Q.hM i) D.continuous_v (G.competitor i hi) hLc.le).continuous
  have hx0:x≠0:=by intro h;change ‖x‖=1 at hx;rw[h,norm_zero] at hx;norm_num at hx
  have hC:ContinuousAt (radialRetraction:V→V) x:=(contDiffAt_radialRetraction (k:=∞) hx0).continuousAt
  have hT:Tendsto (radialRetraction:V→V) (𝓝 x) (𝓝 x):=by
    have hh:=hC.tendsto
    rwa[radialRetraction_eq_self_of_norm_eq_one hx] at hh
  have hLower:max (T.F.lower i) (T.F.r i j/16)<T.F.Ddist i x:=
    max_lt hW.1 (by linarith [hW.2.1])
  have hNeigh:∀ᶠ y in 𝓝 x,max (T.F.lower i) (T.F.r i j/16)<T.F.Ddist i (radialRetraction y):=
    (hDD.continuousAt.tendsto.comp hT).eventually (lt_mem_nhds hLower)
  filter_upwards[hNeigh] with y hy
  have h1:T.F.lower i<T.F.Ddist i (radialRetraction y):=(le_max_left _ _).trans_lt hy
  have h2:T.F.r i j/16<T.F.Ddist i (radialRetraction y):=(le_max_right _ _).trans_lt hy
  simp only[radialExtension,Function.comp_apply,actualProductAlphaOuter]
  simp only [ActualSpatialCutoffFamily.chi,dite_eq_left hi,actualProductAlphaFields,
    ActualSpatialCutoffFamily.t,actualSpatialLog,max_eq_right h1.le,clippedWeightedLogDistance]
  have hE:T.F.Ddist i (radialRetraction y)=Contacts.distance (Q.M i) D.v Lc (radialRetraction y):=by
    simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi]
    rfl
  change actualSpatialChi K δ ((Q.B i).value (radialRetraction y)) ((G.H i).A.value (radialRetraction y))
      (D.Z.value (radialRetraction y)) (Real.log (T.F.Ddist i (radialRetraction y))/Real.log 2) j*deriv φ ((Q.A i).value (radialRetraction y))=
    actualSpatialChi K δ ((Q.B i).value (radialRetraction y)) ((G.H i).A.value (radialRetraction y))
      (D.Z.value (radialRetraction y)) (Real.log (max (T.F.r i j/16) (Contacts.distance (Q.M i) D.v Lc (radialRetraction y)))/Real.log 2) j*deriv φ ((Q.A i).value (radialRetraction y))
  rw[←hE,max_eq_right h2.le]

/-- This is a.e. the actual alpha-factor gradient, not an independently
chosen five-vector field. Off the cutoff support that gradient vanishes. -/
theorem actualProduct_alpha_physical_chain (ha:0<a)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hLc:0<Lc)(hε:0<ε)
    (A:ℝ)(i:ℕ)(hi:G.N ≤ i)(j:ℤ)(hj:j∈T.F.I i)
    {J:ℝ≥0}(hχ:LipschitzOnWith J (T.F.chi i j) (unitSphere n))
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){D₀:ℝ}(hD₀:0≤D₀)
    (hOp:∀z,‖fderiv ℝ (actualProductAlphaOuter K δ j φ) z‖≤D₀)
    (hActive:∀ᵐ x∂sphereVolume n,T.F.chi i j x≠0→x∈actualProductAlphaOutput T A i hi j):
    ∀ᵐ x∂sphereVolume n,
      (T.F.chi i j x=0→gradient (radialExtension (fun y=>T.F.chi i j y*deriv φ (((P.filtered hn).A i).value y))) x=0)∧
      ∃c:Fin 5→ℝ,(∀l,|c l|≤D₀)∧
      gradient (radialExtension (fun y=>T.F.chi i j y*deriv φ (((P.filtered hn).A i).value y))) x=
          ∑l,c l•actualProductAlphaVector T A i hi j l x:=by
  let Q:=P.filtered hn
  let f:=T.F.chi i j
  let g:=fun y=>deriv φ ((Q.A i).value y)
  have hφ':ContDiff ℝ ∞ (deriv φ):=(contDiff_infty_iff_deriv.mp hφ).2
  have hSphere:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  filter_upwards[hSphere,hActive,actualProduct_alpha_fields_diff T hLc i hi j hj,
    actualSampling_volume_profile_gradient (Q.hM i) (Q.hc i) hχ (Q.A i) hφ'] with x hx hAct hDiff hGrad
  by_cases hfx:f x=0
  · have h₀:IsLocalMin (radialExtension f) x:=IsMinOn.isLocalMin (s:=univ) (by
      intro y hy
      rw[radialExtension_eq_on_unit f hx,hfx]
      exact (T.F.chi_range i j (radialRetraction y)).1) univ_mem
    have hχ0:gradient (radialExtension f) x=0:=by rw[gradient,h₀.fderiv_eq_zero,map_zero]
    have hb:gradient (radialExtension (fun y=>f y*g y)) x=0:=by
      change gradient (radialExtension (fun y=>f y*deriv φ ((Q.A i).value y))) x=0
      rw[hGrad]
      simp only[show T.F.chi i j x=0 from hfx,show gradient (radialExtension (T.F.chi i j)) x=0 from hχ0,zero_mul,zero_smul,smul_zero,add_zero]
    exact ⟨fun _=>hb,fun _=>0,fun _=>by simpa using hD₀,by simpa using hb⟩
  · have hAct':x∈actualProductAlphaOutput T A i hi j:=hAct hfx
    have he:=actualProduct_alpha_local_eq T ha hK hδ hcap hLc hε i hi j hj φ x hx hfx
    obtain ⟨c,hc,hh⟩:=actualProduct_alpha_chain (actualProduct_alpha_outer_smooth K δ j hφ)
      (actualProductAlphaFields T i hi j) hx hDiff hD₀ (hOp _)
    have hg:gradient (radialExtension (fun y=>T.F.chi i j y*deriv φ ((Q.A i).value y))) x=
      gradient (radialExtension (fun y=>actualProductAlphaOuter K δ j φ (fun l=>actualProductAlphaFields T i hi j l y))) x:=by
      unfold gradient
      rw[he.fderiv_eq]
    refine ⟨fun h=>False.elim (hfx h),c,hc,hg.trans ?_⟩
    rw[hh]
    apply sum_congr rfl
    intro l _
    rw[actualProductAlphaVector,indicator_of_mem hAct']

end YauGap.Hodge
