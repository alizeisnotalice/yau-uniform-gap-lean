module
public import YauGap.Hodge.ActualProductTestWedgeDistancePatch
public import YauGap.Rotation.IncrementAngularCutoffMass

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

def actualProductDistanceSource (i:ℕ)(j:ℤ):Set S:={y|T.F.chi i j (y:V)≠0}

/-- Literal case (b) on the selected physical cutoffs. All support,
contact, clipping, and rotated closure conditions are consequences of
the same selected geometry rather than new hypotheses. -/
theorem actualProduct_distance_selected (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)
    (hcap:0<cap)(hcap1:cap≤1)(hLc:0<Lc)(hε:0<ε)(hΛ:0≤Λ)(hB:0≤B)
    {μ:Measure (orthogonalStabilizer (0:V))}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]:
    ∃b W:ℝ,0<b∧0<W∧∀ᶠ i in atTop,∀(hi:G.N ≤ i),∀h:ℤ→ℝ,
      (∀j∈T.F.I i,0<h j∧h j≤b*T.F.r i j)→
      let Q:=P.filtered hn
      (∑j∈T.F.I i,∫y in actualProductDistanceSource T i j,
        projectedGradientBallEnergy (Q.M i) (weightedLogDistance (Q.M i) (G.D i hi).v Lc) y (h j)
        ∂volumeSphereTraceMeasure (Q.M i) (ENNReal.ofReal (Q.κ i)))≤W:=by
  obtain ⟨b₀,hb₀,hPatch⟩:=actualProduct_distance_patch T hn2 ha hC hK hδ hcap hcap1 hLc hε
  obtain ⟨ρ,A,hρ,hA,hLip⟩:=actualSpatial_family_physicalLip hn2 hK hδ ha hC hLc hε
  obtain ⟨τ,C₁,hτ,hC₁,hFinite⟩:=projectedGradient_distance_finite (n:=n) hn2
  obtain ⟨τH,cH,CH,hτH,hcH,hCH,hHaar⟩:=shortRotationBall_haar_mass n (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (μ:=μ)
  obtain ⟨W₀,hW₀,hMass⟩:=T.F.actualSpatial_family_Aroot_support_mass hK hδ hB hLc
  obtain ⟨W₁,hW₁,hEnergy⟩:=T.actualSpatial_contact_family_energy hn2 ha hK hδ hcap hε hLc hΛ hB
  let b:=min (b₀/8) (min (τ/2) (min (τH/4) (1/16)))
  have hb:0<b:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let c:=Contacts.contactCoercivity n Lc
  let U:=2*(2*(1+2*Lc*Λ)/c)+1152*(Real.exp Lc)^2
  let V₀:=2*(4/c^2)
  have hc:0<c:=Contacts.contactCoercivity_pos (by exact_mod_cast (show 1≤n by omega)) hLc
  have hU:0≤U:=by dsimp[U];positivity
  have hV:0≤V₀:=by dsimp[V₀];positivity
  refine ⟨b,1+C₁*(U*W₀+V₀*W₁),hb,by positivity,?_⟩
  filter_upwards[hMass] with i hMassi
  intro hi h hh Q
  let D:=G.D i hi
  let r:=T.F.r i
  let d:=fun j=>r j/16
  let R:=fun j=>T.R i hi∩{x:V|d j<T.F.Ddist i x}
  let Src:=actualProductDistanceSource T i
  let N:=fun j=>Real.toNNReal (A/r j)
  let η₀:=T.F.Aroot i
  have hDD:Continuous (T.F.Ddist i):=by
    have he:T.F.Ddist i=Contacts.distance (Q.M i) D.v Lc:=by
      funext x
      simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi]
      rfl
    rw[he]
    exact (weightedDistance_lipschitz (Q.hM i) D.continuous_v (G.competitor i hi) hLc.le).continuous
  have hEach(j:ℤ)(hj:j∈T.F.I i):LipschitzOnWith (N j) (η₀ j) (unitSphere n):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw[Real.dist_eq,Real.coe_toNNReal _ (by have hr:0<r j:=(T.F.scale i j hj).1; positivity)]
    exact (hLip hcap hcap1 P G T.F T.lower_Ddist T.upper_Ddist i hi j hj).1 y hy x hx |>.2
  classical
  choose eta hLipEta hEqEta using fun j:↥(T.F.I i)=>(hEach j.val j.property).extend_real
  let η(j:ℤ):V→ℝ:=if hj:j∈T.F.I i then eta ⟨j,hj⟩ else 0
  have hEta(j:ℤ)(hj:j∈T.F.I i):LipschitzWith (N j) (η j):=by simp only[η,dite_eq_left hj];exact hLipEta ⟨j,hj⟩
  have hEq(j:ℤ)(hj:j∈T.F.I i):EqOn (η j) (η₀ j) (unitSphere n):=by
    intro x hx
    simp only[η,dite_eq_left hj]
    exact (hEqEta ⟨j,hj⟩ hx).symm
  have hpos:∀j∈T.F.I i,0<h j∧h j<τ∧0<d j∧h j≤1*d j:=by
    intro j hj
    have hr:=T.F.scale i j hj
    have hbt:b≤τ/2:=(min_le_right _ _).trans (min_le_left _ _)
    have hb16:b≤1/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨(hh j hj).1,?_,by dsimp[d];exact div_pos hr.1 (by norm_num),?_⟩
    · exact (hh j hj).2.trans_lt (by nlinarith [mul_le_mul_of_nonneg_right hbt hr.1.le,mul_le_mul_of_nonneg_left hr.2 hτ.le])
    · dsimp[d,r]
      rw[one_mul]
      exact (hh j hj).2.trans (by nlinarith [mul_le_mul_of_nonneg_right hb16 hr.1.le])
  have hR:∀j∈T.F.I i,IsOpen (R j):=fun j _=>(T.open_R i hi).inter (isOpen_lt continuous_const hDD)
  have hSrc:∀j∈T.F.I i,MeasurableSet (Src j):=fun j _=>((measurableSet_eq_fun (T.F.chi_measurable i j hLc) measurable_const).compl).preimage measurable_subtypeVal
  have hOne:∀j∈T.F.I i,∀y∈Src j,η j y=1:=by
    intro j hj y hy
    have hyS:(y:V)∈unitSphere n:=mem_sphere_zero_iff_norm.mp y.property
    rw[hEq j hj hyS]
    have h0: T.F.A i j y=1:=(hLip hcap hcap1 P G T.F T.lower_Ddist T.upper_Ddist i hi j hj).2 y hyS hy y
      ⟨mem_ball_self (mul_pos hρ (T.F.scale i j hj).1),hyS⟩
    change η₀ j y ^2=1 at h0
    have hrange:=T.F.Aroot_range i j y
    dsimp[η₀]
    nlinarith [sq_nonneg (T.F.Aroot i j y-1)]
  have hBall:∀j∈T.F.I i,∀y∈Src j,∀x∈projectedGradientBall y (h j),d j<Contacts.distance (Q.M i) D.v Lc (x:V):=by
    intro j hj y hy x hx
    have hyS:(y:V)∈unitSphere n:=mem_sphere_zero_iff_norm.mp y.property
    have hxS:(x:V)∈unitSphere n:=mem_sphere_zero_iff_norm.mp x.property
    have hdb:dist (x:V) (y:V)<b₀*r j:=(root_wedge_chord_le_angle x y).trans_lt
      (hx.trans_le ((hh j hj).2.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith : b₀/8≤b₀)) (T.F.scale i j hj).1.le)))
    have h:= (hPatch i hi j hj y hyS (Or.inl hy) x ⟨hdb,hxS⟩).2
    change r j/16<T.F.Ddist i x at h
    simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi] at h
    exact h
  have hH:∀j∈T.F.I i,MeasurableSet (shortRotationBall V (2*h j))∧μ (shortRotationBall V (2*h j))≠0:=by
    intro j hj
    have hr:=T.F.scale i j hj
    have hbH:b≤τH/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht:2*h j<τH:=by nlinarith [(hh j hj).2,mul_le_mul_of_nonneg_right hbH hr.1.le,mul_le_mul_of_nonneg_left hr.2 hτH.le]
    obtain ⟨hMeas,hMass,_⟩:=hHaar (2*h j) (by have hp:0<h j:=(hh j hj).1;positivity) ht
    refine ⟨hMeas,?_⟩
    intro he
    rw[he,ENNReal.toReal_zero] at hMass
    exact (not_le_of_gt (mul_pos hcH (pow_pos (by have hp:0<h j:=(hh j hj).1;positivity) _))) hMass
  have hDist:∀j∈T.F.I i,∀U∈shortRotationBall V (2*h j),∀x∈((Unitary.linearIsometryEquiv U.1) '' Q.M i)∩R j,
      d j<Contacts.distance (Q.M i) D.v Lc x:=by
    intro j hj U hU x hx
    have he:=hx.2.2
    simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi] at he
    exact he
  have hContacts:∀j∈T.F.I i,∀U∈shortRotationBall V (2*h j),∀x∈((Unitary.linearIsometryEquiv U.1) '' Q.M i)∩R j,
      ∃y∈Q.M i,1/4<D.v y∧Contacts.distance (Q.M i) D.v Lc x=Contacts.cost D.v Lc x y∧dist x y≤1:=by
    intro j hj U hU x hx
    obtain ⟨z,hz,rfl⟩:=hx.1
    have hzS:‖z‖=1:=(Q.hM i).2.2.1 z hz
    have hxS:Unitary.linearIsometryEquiv U.1 z∈unitSphere n:=by
      change ‖Unitary.linearIsometryEquiv U.1 z‖=1
      rw[LinearIsometryEquiv.norm_map,hzS]
    have hc:= (T.contacts i hi _ ⟨hx.2.1,hxS⟩).2
    simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi] at hc
    exact hc
  have hs:∀j∈T.F.I i,∀U∈shortRotationBall V (2*h j),
      (Unitary.linearIsometryEquiv U.1) '' closure (Q.M i∩support (η j))⊆R j:=by
    intro j hj U hU x hx
    obtain ⟨z,hz,rfl⟩:=hx
    have hzM:z∈Q.M i:=closure_minimal Set.inter_subset_left (Q.hM i).1.isClosed hz
    have hzS:‖z‖=1:=(Q.hM i).2.2.1 z hzM
    obtain ⟨w,hw,hzw⟩:=Metric.mem_closure_iff.mp hz (b₀*r j/4) (by have hp:0<r j:=(T.F.scale i j hj).1;positivity)
    have hwS:w∈unitSphere n:=(Q.hM i).2.2.1 w hw.1
    have hNZ:η₀ j w≠0:=by rw[←hEq j hj hwS];exact hw.2
    have hxS:Unitary.linearIsometryEquiv U.1 z∈unitSphere n:=by
      change ‖Unitary.linearIsometryEquiv U.1 z‖=1
      rw[LinearIsometryEquiv.norm_map,hzS]
    have hmove:=shortRotation_displacement hU z
    rw[hzS,mul_one,←dist_eq_norm] at hmove
    have hbb:b≤b₀/8:=min_le_left _ _
    have hScale:2*h j≤b₀*r j/4:=by
      nlinarith [(hh j hj).2,mul_le_mul_of_nonneg_right hbb (T.F.scale i j hj).1.le]
    have hxw:dist (Unitary.linearIsometryEquiv U.1 z) w<b₀*r j:=
      (dist_triangle _ z _).trans_lt (by linarith [mul_pos hb₀ (T.F.scale i j hj).1])
    have hp:=hPatch i hi j hj w hwS (Or.inr hNZ) _ ⟨hxw,hxS⟩
    exact hp
  have hResult:=hFinite (Q.M i) (Q.hM i) D.v Lc D.continuous_v D.range_v (G.competitor i hi) hLc hΛ
    (fun U X hX z hz hv=>(T.regular i hi U X hX z hz hv).1)
    (fun U X hX z hz hv=>(T.regular i hi U X hX z hz hv).2)
    (ENNReal.ofReal (Q.κ i)) ENNReal.ofReal_ne_top
    (μ:=μ) (T.F.I i) h d R Src η N 1 zero_le_one hpos hR hSrc hEta hOne hBall hH hDist hContacts hs
  let m:=Q.area i
  letI:IsFiniteMeasure m:=Q.area_finite i
  have hAE:∀ᵐ x∂m,x∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
  have he(j:ℤ)(hj:j∈T.F.I i):EqOn (η j) (η₀ j) (Q.M i):=fun x hx=>hEq j hj ((Q.hM i).2.2.1 x hx)
  have hMassBound:∑j∈T.F.I i,∫x,η j x ^2∂m≤W₀:=by
    refine le_trans (sum_le_sum fun j hj=>?_ ) hMassi
    have hInt:(Integrable (fun x=>η₀ j x ^2) m):=(integrable_const (1:ℝ)).mono'
      ((T.F.Aroot_measurable_actual i j hLc).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_one₀ (T.F.Aroot_range i j x).1 (T.F.Aroot_range i j x).2)
    have hEqI:(∫x,η j x^2∂m)=∫x,η₀ j x^2∂m:=integral_congr_ae (hAE.mono fun x hx=>by exact congrArg (fun z:ℝ=>z^2) (he j hj hx))
    rw[hEqI]
    have hMset:MeasurableSet (support (η₀ j)):=((measurableSet_eq_fun (T.F.Aroot_measurable_actual i j hLc) measurable_const)).compl
    calc
      _≤∫x,(support (η₀ j)).indicator (fun _=>(1:ℝ)) x∂m:=
        integral_mono hInt ((integrable_const _).indicator hMset) (fun x=>by
          by_cases hx:x∈support (η₀ j)
          · rw[indicator_of_mem hx];exact pow_le_one₀ (T.F.Aroot_range i j x).1 (T.F.Aroot_range i j x).2
          · rw[indicator_of_notMem hx,notMem_support.mp hx,zero_pow (by norm_num)])
      _=_:=by rw[integral_indicator hMset];simp[measureReal_def];rfl
  have hGradBound:∑j∈T.F.I i,∫x,‖intrinsicTraceGradient (Q.M i) (η j) x‖^2∂m≤W₁:=by
    have hE(j:ℤ)(hj:j∈T.F.I i):intrinsicTraceGradient (Q.M i) (η j)=intrinsicTraceGradient (Q.M i) (η₀ j):=
      intrinsicTraceGradient_congr_on (Q.hM i) (he j hj)
    have hh:= (hEnergy i hi).2.2.1
    apply le_trans _ hh
    exact le_of_eq (sum_congr rfl fun j hj=>by rw[hE j hj])
  simp only[one_pow,mul_one] at hResult
  change _≤C₁*(U*(∑j∈T.F.I i,∫x,η j x^2∂m)+V₀*(∑j∈T.F.I i,∫x,‖intrinsicTraceGradient (Q.M i) (η j) x‖^2∂m)) at hResult
  exact hResult.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hMassBound hU)
    (mul_le_mul_of_nonneg_left hGradBound hV)) hC₁.le).trans (by linarith))

end YauGap.Hodge
