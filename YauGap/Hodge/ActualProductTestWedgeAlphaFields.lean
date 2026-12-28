module
public import YauGap.Hodge.ActualProductTestWedgeAlphaChain
public import YauGap.Rotation.ProjectedGradientDistanceUnclip
public import YauGap.Rotation.RootWedgeProjectedAverage

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset ContinuousLinearMap
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
  YauGap.Normalization YauGap.Contacts
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

/-- The five literal fields of §6.2. The distance coordinate is
globally clipped strictly below the active scale, where it is the
actual log D; the other four fields are the same selected extensions. -/
def actualProductAlphaFields (i:ℕ)(hi:G.N ≤ i)(j:ℤ)(l:Fin 5):V→ℝ:=
  let Q:=P.filtered hn
  match l.val with
  | 0 => (Q.B i).value
  | 1 => (G.H i).A.value
  | 2 => (G.D i hi).Z.value
  | 3 => clippedWeightedLogDistance (Q.M i) (G.D i hi).v Lc (T.F.r i j/16)
  | _ => (Q.A i).value

/-- Active output where all five literal gradients are genuinely
bounded. Clipping only the field to zero away from this measurable
set is compatible with the original projected-gradient averages. -/
def actualProductAlphaOutput (A:ℝ)(i:ℕ)(hi:G.N ≤ i)(j:ℤ):Set V:=
  {x∈unitSphere n|T.F.chi i j x≠0∧∀l:Fin 5,
    ‖gradient (radialExtension (actualProductAlphaFields T i hi j l)) x‖≤A/T.F.r i j}

def actualProductAlphaVector (A:ℝ)(i:ℕ)(hi:G.N ≤ i)(j:ℤ)(l:Fin 5):V→V:=
  (actualProductAlphaOutput T A i hi j).indicator (gradient (radialExtension (actualProductAlphaFields T i hi j l)))

theorem actualProduct_alpha_output_measurable (hLc:0<Lc)(A:ℝ)(i:ℕ)(hi:G.N ≤ i)(j:ℤ):
    MeasurableSet (actualProductAlphaOutput T A i hi j):=by
  have hE:actualProductAlphaOutput T A i hi j=unitSphere n ∩ ({x:V|T.F.chi i j x≠0} ∩ (⋂l:Fin 5,{x:V|‖gradient (radialExtension (actualProductAlphaFields T i hi j l)) x‖≤A/T.F.r i j})):=by ext x;simp[actualProductAlphaOutput]
  rw[hE]
  exact (isCompact_unitSphere n).measurableSet.inter (((measurableSet_eq_fun (T.F.chi_measurable i j hLc) measurable_const).compl).inter
    (MeasurableSet.iInter fun l:Fin 5=>measurableSet_le (gradient_measurable_projDist (radialExtension (actualProductAlphaFields T i hi j l))).norm measurable_const))

theorem actualProduct_alpha_vector_measurable (hLc:0<Lc)(A:ℝ)(i:ℕ)(hi:G.N ≤ i)(j:ℤ)(l:Fin 5):
    Measurable (actualProductAlphaVector T A i hi j l):=
  (gradient_measurable_projDist _).indicator (actualProduct_alpha_output_measurable T hLc A i hi j)

theorem actualProduct_alpha_vector_properties (A:ℝ)(i:ℕ)(hi:G.N ≤ i)(j:ℤ)(l:Fin 5):
    (∀x∈actualProductAlphaOutput T A i hi j,‖actualProductAlphaVector T A i hi j l x‖≤A/T.F.r i j)∧
    (∀x∉actualProductAlphaOutput T A i hi j,actualProductAlphaVector T A i hi j l x=0)∧
    (∀x:V,‖x‖=1→⟪x,actualProductAlphaVector T A i hi j l x⟫_ℝ=0)∧
    (∀x:V,‖x‖=1→actualProductAlphaVector T A i hi j l x=
      gradient (radialExtension (actualProductAlphaFields T i hi j l)) x∨actualProductAlphaVector T A i hi j l x=0):=by
  constructor
  · intro x hx
    rw[actualProductAlphaVector,indicator_of_mem hx]
    exact hx.2.2 l
  constructor
  · intro x hx
    exact indicator_of_notMem hx _
  constructor
  · intro x hx
    by_cases h:x∈actualProductAlphaOutput T A i hi j
    · rw[actualProductAlphaVector,indicator_of_mem h]
      exact radialGradient_tangent_projDist _ _
    · rw[actualProductAlphaVector,indicator_of_notMem h,inner_zero_right]
  · intro x _
    by_cases hx:x∈actualProductAlphaOutput T A i hi j
    · exact Or.inl (indicator_of_mem hx _)
    · exact Or.inr (indicator_of_notMem hx _)

theorem actualProduct_alpha_fields_diff (hLc:0<Lc)(i:ℕ)(hi:G.N ≤ i)(j:ℤ)(hj:j∈T.F.I i):
    ∀ᵐ x : V ∂sphereVolume n,∀l:Fin 5,DifferentiableAt ℝ (radialExtension (actualProductAlphaFields T i hi j l)) x:=by
  let Q:=P.filtered hn
  obtain ⟨K₀,h₀⟩:=actualProduct_chamber_sphere_lip (Q.B i)
  obtain ⟨K₁,h₁⟩:=actualProduct_chamber_sphere_lip ((G.H i).A)
  obtain ⟨K₂,h₂⟩:=actualProduct_chamber_sphere_lip ((G.D i hi).Z)
  obtain ⟨K₄,h₄⟩:=actualProduct_chamber_sphere_lip (Q.A i)
  have h₃:=clippedWeightedLogDistance_lipschitz (Q.hM i) (G.D i hi).continuous_v (G.competitor i hi) hLc.le
    (show 0<T.F.r i j/16 by have hh:0<T.F.r i j:=(T.F.scale i j hj).1;positivity)
  filter_upwards[actualProduct_sphereLip_radial_diff h₀,actualProduct_sphereLip_radial_diff h₁,
    actualProduct_sphereLip_radial_diff h₂,actualProduct_sphereLip_radial_diff h₃.lipschitzOnWith,
    actualProduct_sphereLip_radial_diff h₄] with x hx₀ hx₁ hx₂ hx₃ hx₄
  intro l
  fin_cases l
  · exact hx₀
  · exact hx₁
  · exact hx₂
  · exact hx₃
  · exact hx₄

/-- The geometric inputs already yield an actual uniform local
gradient bound at every active volume point, except its true wall
null set. In particular the masked vector equals the genuine
gradient a.e. wherever the narrow cutoff is nonzero. -/
theorem actualProduct_alpha_active_gradient_bound (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)
    (hcap:0<cap)(hcap1:cap≤1)(hLc:0<Lc)(hε:0<ε):
    ∃A:ℝ,0<A∧∀i (hi:G.N ≤ i),∀j∈T.F.I i,∀ᵐ x∂sphereVolume n,
      T.F.chi i j x≠0→x∈actualProductAlphaOutput T A i hi j:=by
  obtain ⟨τ,b₀,C₀,hτ,hτsmall,hb₀,hC₀,hLocal⟩:=T.actualSpatial_local_physical hn2 ha hC hK hδ hcap hcap1 hε
  let A:=C₀+64*Real.exp Lc
  have hA:0<A:=by dsimp[A];positivity
  refine ⟨A,hA,?_⟩
  intro i hi j hj
  let Q:=P.filtered hn
  let r:=T.F.r i j
  have hr:0<r:=(T.F.scale i j hj).1
  have hSphere:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hOff:∀ᵐ x∂sphereVolume n,x∉Q.M i:=ae_iff.2 (by simpa only[not_not,ofPred_mem_eq] using sphereVolume_interface_null (Q.hM i))
  filter_upwards[hSphere,hOff,actualSampling_chamber_radial_gradient (Q.hM i) (Q.hc i) (Q.B i),
    actualSampling_chamber_radial_gradient (Q.hM i) (Q.hc i) (G.H i).A,
    actualSampling_chamber_radial_gradient (Q.hM i) (Q.hc i) (G.D i hi).Z,
    actualSampling_chamber_radial_gradient (Q.hM i) (Q.hc i) (Q.A i)] with x hx hxM hxV hxH hxZ hxW hχ
  have hLoc:=hLocal i hi j hj x hx (Or.inl hχ)
  obtain ⟨Δ,hΔ,hΔ0,hΔb,hGrow,hCharge,hGrad⟩:=hLoc
  have hReg:x∈region (Q.M i) (Q.c i) false ∪ region (Q.M i) (Q.c i) true:=by
    rw[region_union]
    exact ⟨mem_sphere_zero_iff_norm.mpr hx,hxM⟩
  obtain ⟨s,hs⟩:∃s,x∈region (Q.M i) (Q.c i) s:=by rcases hReg with h|h;exact ⟨false,h⟩;exact ⟨true,h⟩
  have hGrad':=hGrad s x hs (mem_ball_self (mul_pos hb₀ hr))
  have hCA:C₀≤A:=le_add_of_nonneg_right (by positivity)
  refine ⟨hx,hχ,?_⟩
  intro l
  fin_cases l
  · change ‖gradient (radialExtension ((Q.B i).value)) x‖≤A/r
    rw[hxV,eqOn_glueSphereRegions _ s hs]
    exact (le_div_iff₀ hr).mpr (by rw[mul_comm]; exact hGrad'.2.1.trans hCA)
  · change ‖gradient (radialExtension ((G.H i).A.value)) x‖≤A/r
    rw[hxH,eqOn_glueSphereRegions _ s hs]
    exact (le_div_iff₀ hr).mpr (by rw[mul_comm]; exact hGrad'.2.2.1.trans hCA)
  · change ‖gradient (radialExtension ((G.D i hi).Z.value)) x‖≤A/r
    rw[hxZ,eqOn_glueSphereRegions _ s hs]
    exact (le_div_iff₀ hr).mpr (by rw[mul_comm]; exact hGrad'.2.2.2.trans hCA)
  · change ‖gradient (radialExtension (clippedWeightedLogDistance (Q.M i) (G.D i hi).v Lc (r/16))) x‖≤A/r
    have hL:=radialGradient_norm_le_of_lipschitz
      (clippedWeightedLogDistance_lipschitz (Q.hM i) (G.D i hi).continuous_v (G.competitor i hi) hLc.le (show 0<r/16 by positivity)) hx
    change _≤4*(Real.exp Lc/(r/16)) at hL
    refine hL.trans ?_
    apply (le_div_iff₀ hr).mpr
    calc
      _=64*Real.exp Lc:=by field_simp[hr.ne'];ring
      _≤A:=le_add_of_nonneg_left hC₀.le
  · change ‖gradient (radialExtension ((Q.A i).value)) x‖≤A/r
    rw[hxW,eqOn_glueSphereRegions _ s hs]
    exact (le_div_iff₀ hr).mpr (by rw[mul_comm]; exact hGrad'.1.trans hCA)

end YauGap.Hodge
