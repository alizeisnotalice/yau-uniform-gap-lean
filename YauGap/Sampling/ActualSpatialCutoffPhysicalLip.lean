module

public import YauGap.Sampling.ActualSpatialCutoffLocalLip

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization
  YauGap.Harmonic YauGap.Separation
variable {n:ℕ} {K δ:ℝ}

/-- Uniform physical cutoff Lipschitz bounds and exact plateau enlargement.
All constants may be chosen before the cap and the finite scale list. -/
theorem actualSpatial_family_physicalLip (hn:2≤n) (hK:0<K) (hδ:0<δ)
    {a C Lc ε:ℝ} (ha:0<a) (hC:0<C) (hLc:0<Lc) (hε:0<ε) :
    ∃b₀ A:ℝ,0<b₀∧0<A∧∀ {cap:ℝ},0<cap→cap≤1→
      ∀ {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
      (P:SelectedPhysicalData M hM) {Λ c₀ B θ:ℝ} {L:ℝ≥0}
      (G:SelectedAccessibleGeometry P (show 0<n by omega) K Λ c₀ δ B cap θ L)
      (F:ActualSpatialCutoffFamily G a C Lc ε),
      (∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
        a*(P.filtered (show 0<n by omega)).radius cap i x≤F.Ddist i x)→
      (∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
        (P.filtered (show 0<n by omega)).radius cap i x<cap→
        (P.filtered (show 0<n by omega)).radius cap i x<ε→
        F.Ddist i x≤C*(P.filtered (show 0<n by omega)).radius cap i x)→
      ∀i (hi:G.N≤ i),∀j∈F.I i,
      (∀x∈unitSphere n,∀y∈unitSphere n,
        |F.chi i j y-F.chi i j x|≤A/F.r i j*dist y x∧
        |F.Aroot i j y-F.Aroot i j x|≤A/F.r i j*dist y x) ∧
      (∀x∈unitSphere n,F.chi i j x≠0→∀y∈ball x (b₀*F.r i j)∩unitSphere n,
        F.A i j y=1) := by
  obtain ⟨ρ,S,hρ,hS,hScore⟩:=actualSpatial_selectedScore_lip hn hK hδ
  obtain ⟨T,U,hT,hU,hScalar⟩:=actualSpatial_scalar_lip
  let p:=4*C*S
  let q:=8*Real.exp Lc/Real.log 2
  have hp:0<p:=by dsimp [p];positivity
  have hq:0<q:=by dsimp [q];positivity
  let b₀:=min (ρ/(4*C)) (min (1/(16*Real.exp Lc)) (min (1/(4*p)) (1/(2*q))))
  let A:=32*T*p+U*q+1/b₀
  have hb₀:0<b₀:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hA:0<A:=by dsimp [A];positivity
  refine ⟨b₀,A,hb₀,hA,?_⟩
  intro cap hcap hcap1 M hM P Λ c₀ B θ L G F hLower hUpper i hi j hj
  let Q:=P.filtered (show 0<n by omega)
  let D:=G.D i hi
  let V:= (Q.B i).value
  let H:= (G.H i).A.value
  let Z:=D.Z.value
  let r:=F.r i j
  have hr:0<r:=(F.scale i j hj).1
  have hDDLip (x y:E (n+2)):|F.Ddist i y-F.Ddist i x|≤Real.exp Lc*dist y x:=by
    unfold ActualSpatialCutoffFamily.Ddist
    rw[dite_eq_left hi,dite_eq_left hi]
    exact distance_lipschitz (Q.hM i).1 D.continuous_v (G.competitor i hi) hLc.le y x
  have hDefF (x:E (n+2)):F.chi i j x=actualSpatialChi K δ (V x) (H x) (Z x) (F.t i x) j ∧
      F.Aroot i j x=actualSpatialAroot K δ (V x) (H x) (Z x) (F.t i x) j:=by
    simp only [ActualSpatialCutoffFamily.chi,ActualSpatialCutoffFamily.Aroot,dite_eq_left hi];constructor <;> rfl
  have hLocal (x:E (n+2)) (hx:x∈unitSphere n) (hnz:F.chi i j x≠0∨F.Aroot i j x≠0)
      (y:E (n+2)) (hy:y∈ball x (b₀*r)∩unitSphere n):
      (∀k,|actualSpatialScores K δ (V y) (H y) (Z y) k-
        actualSpatialScores K δ (V x) (H x) (Z x) k|≤p/r*dist y x)∧
      |F.t i y-F.t i x|≤q/r*dist y x:=by
    have hNear:=F.actualSpatial_family_weight_one ha hcap hε hK hδ i hi x hx j hj hnz
    have hLow:=hNear.2.1
    have hRad:=hNear.2.2
    have hWide:x∈D.widerRegion (G.H i):=by
      refine ⟨hx,(actualSpatialScores_outer hK hδ).mp ?_⟩
      rcases hnz with hnz|hnz
      · rw[(hDefF x).1] at hnz
        exact fun k=>((actualSpatialChi_margin hnz).1 k).trans (by norm_num)
      · rw[(hDefF x).2] at hnz
        exact fun k=>((actualSpatialAroot_margin hnz).1 k).trans (by norm_num)
    let d:=Q.radius cap i x
    have hD0:0<F.Ddist i x:=(F.lower_pos i).trans hLow
    have hL:=hLower i hi x hWide
    have hUcap : F.Ddist i x<a*min cap ε:=by
      have hRmax:r≤F.upper i:=by
        unfold ActualSpatialCutoffFamily.I at hj;rw[ite_eq_left hi] at hj
        exact actualSpatialScaleList_upper (by linarith [F.lower_pos i,F.lower_le i]) hj
      nlinarith [hRad.2,hRmax,F.upper_small i,mul_pos ha (lt_min hcap hε)]
    have hdSmall:d<min cap ε:=lt_of_mul_lt_mul_left (hL.trans_lt hUcap) ha.le
    have hUD:=hUpper i hi x hWide (hdSmall.trans_le (min_le_left _ _)) (hdSmall.trans_le (min_le_right _ _))
    have hd:0<d:=pos_of_mul_pos_right (hD0.trans_le hUD) hC.le
    have hrd:r≤4*C*d:=by have h:=hRad.1;change r/4<F.Ddist i x at h; nlinarith [h,hUD]
    have hSmall: b₀*r≤ρ*d:=by
      have hh:b₀≤ρ/(4*C):=min_le_left _ _
      have hh':b₀*(4*C)≤ρ:=(le_div_iff₀ (by positivity)).mp hh
      exact (mul_le_mul_of_nonneg_left hrd hb₀.le).trans (by nlinarith [mul_le_mul_of_nonneg_right hh' hd.le])
    have hY:y∈ball x (ρ*d)∩unitSphere n:=⟨ball_subset_ball hSmall hy.1,hy.2⟩
    have hScore' := hScore hcap hcap1 P D (G.H i) x hWide y hY
    have hSc:S/d≤p/r:=by
      apply (le_div_iff₀ hr).mpr
      calc
        _≤(S/d)*(4*C*d):=mul_le_mul_of_nonneg_left hrd (by positivity)
        _=p:=by dsimp [p];field_simp [hd.ne']
    refine ⟨fun k=>(hScore' k).trans (mul_le_mul_of_nonneg_right hSc dist_nonneg),?_⟩
    have hBD : Real.exp Lc*dist y x≤F.Ddist i x/4:=by
      have hb:b₀≤1/(16*Real.exp Lc):=(min_le_right _ _).trans (min_le_left _ _)
      have hb':b₀*(16*Real.exp Lc)≤1:=(le_div_iff₀ (by positivity)).mp hb
      have hdist:dist y x≤b₀*r:=(mem_ball.mp hy.1).le
      have hB:=mul_le_mul_of_nonneg_left hdist (Real.exp_nonneg Lc)
      have hh:=mul_le_mul_of_nonneg_right hb' hr.le
      have hh' : r/4<F.Ddist i x:=hRad.1
      nlinarith [hB,hh,hh']
    have hTdiff:=actualSpatial_clamped_log_diff (F.lower_pos i) hLow (hDDLip x y) hBD
    change |F.t i y-F.t i x|≤_
    refine hTdiff.trans ?_
    have hratio:2/(F.Ddist i x*Real.log 2)*Real.exp Lc≤q/r:=by
      have hl2:0<Real.log 2:=Real.log_pos (by norm_num)
      have hrr:r≤4*F.Ddist i x:=by have hh:=hRad.1;change r/4<F.Ddist i x at hh;linarith
      apply (le_div_iff₀ hr).mpr
      calc
        _= (2*Real.exp Lc)*(r/(F.Ddist i x*Real.log 2)):=by ring
        _≤(2*Real.exp Lc)*((4*F.Ddist i x)/(F.Ddist i x*Real.log 2)):=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrr (by positivity)) (by positivity)
        _=q:=by dsimp [q];field_simp [hD0.ne',hl2.ne'];ring
    exact (show (2/(F.Ddist i x*Real.log 2))*(Real.exp Lc*dist y x)≤q/r*dist y x from by rw[←mul_assoc];exact mul_le_mul_of_nonneg_right hratio (dist_nonneg : 0≤dist y x))
  have hDiff (x:E (n+2)) (hx:x∈unitSphere n) (hnz:F.chi i j x≠0∨F.Aroot i j x≠0)
      (y:E (n+2)) (hy:y∈unitSphere n):
      |F.chi i j y-F.chi i j x|≤A/r*dist y x∧
      |F.Aroot i j y-F.Aroot i j x|≤A/r*dist y x:=by
    by_cases hB:y∈ball x (b₀*r)
    · obtain ⟨hSc,ht⟩:=hLocal x hx hnz y ⟨hB,hy⟩
      have hE:0≤p/r*dist y x:=by positivity
      have hχ:=hScalar K δ (1/8) (1/4) (V x) (H x) (Z x) (V y) (H y) (Z y) (F.t i x) (F.t i y) j (by norm_num) _ hE hSc
      have hW:=hScalar K δ (1/2) (3/4) (V x) (H x) (Z x) (V y) (H y) (Z y) (F.t i x) (F.t i y) j (by norm_num) _ hE hSc
      constructor
      · rw[(hDefF y).1,(hDefF x).1,actualSpatialChi,actualSpatialChi]
        refine (actualSpatial_product_diff (actualDyadicRho_range _ _) (actualSpatialValueGate_range _ _ _ _ _ _ _)).trans ?_
        have hh:=add_le_add hχ.1 (hχ.2.1.trans (mul_le_mul_of_nonneg_left ht hU.le))
        refine hh.trans ?_
        change 4*T/((1/4:ℝ)-1/8)*(p/r*dist y x)+U*(q/r*dist y x)≤A/r*dist y x
        calc
          _=(32*T*p+U*q)/r*dist y x:=by norm_num;ring
          _≤_:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (by change 32*T*p+U*q≤32*T*p+U*q+1/b₀;linarith [show 0≤1/b₀ by positivity]) hr.le) dist_nonneg
      · rw[(hDefF y).2,(hDefF x).2,actualSpatialAroot,actualSpatialAroot]
        refine (actualSpatial_product_diff (actualDyadicWide_range _ _) (actualSpatialValueGate_range _ _ _ _ _ _ _)).trans ?_
        have hh:=add_le_add hW.1 (hW.2.2.trans (mul_le_mul_of_nonneg_left ht hU.le))
        refine hh.trans ?_
        change 4*T/((3/4:ℝ)-1/2)*(p/r*dist y x)+U*(q/r*dist y x)≤A/r*dist y x
        calc
          _=(16*T*p+U*q)/r*dist y x:=by norm_num;ring
          _≤_:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (by change 16*T*p+U*q≤32*T*p+U*q+1/b₀;linarith [show 0≤1/b₀ by positivity,show 0≤16*T*p by positivity]) hr.le) dist_nonneg
    · have hdist:b₀*r≤dist y x:=le_of_not_gt (fun h=>hB (mem_ball.mpr h))
      have hbig:1≤A/r*dist y x:=by
        calc
          _=(1/b₀/r)*(b₀*r):=by field_simp [hb₀.ne',hr.ne']
          _≤(1/b₀/r)*dist y x:=mul_le_mul_of_nonneg_left hdist (by positivity)
          _≤_:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by change 1/b₀≤32*T*p+U*q+1/b₀;linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤32) hT.le) hp.le,mul_nonneg hU.le hq.le]) hr.le) dist_nonneg
      exact ⟨(abs_le.mpr ⟨by linarith [(F.chi_range i j y).1,(F.chi_range i j x).2],by linarith [(F.chi_range i j y).2,(F.chi_range i j x).1]⟩).trans hbig,
        (abs_le.mpr ⟨by linarith [(F.Aroot_range i j y).1,(F.Aroot_range i j x).2],by linarith [(F.Aroot_range i j y).2,(F.Aroot_range i j x).1]⟩).trans hbig⟩
  constructor
  · intro x hx y hy
    by_cases hNZ:F.chi i j x≠0∨F.Aroot i j x≠0
    · exact hDiff x hx hNZ y hy
    · by_cases hNY:F.chi i j y≠0∨F.Aroot i j y≠0
      · obtain ⟨h1,h2⟩:=hDiff y hy hNY x hx
        rw[abs_sub_comm,dist_comm] at h1 h2
        exact ⟨h1,h2⟩
      · simp only [not_or,not_not] at hNZ hNY
        rw[hNZ.1,hNZ.2,hNY.1,hNY.2,sub_self,abs_zero]
        exact ⟨by positivity,by positivity⟩
  · intro x hx hχ y hy
    obtain ⟨hSc,ht⟩:=hLocal x hx (Or.inl hχ) y hy
    have hbP:b₀≤1/(4*p):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hbQ:b₀≤1/(2*q):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hdist:dist y x≤b₀*r:=(mem_ball.mp hy.1).le
    have hSc':p/r*dist y x≤1/4:=by
      refine (mul_le_mul_of_nonneg_left hdist (by positivity)).trans ?_
      have hh:= (le_div_iff₀ (by positivity : 0<4*p)).mp hbP
      have he:p/r*(b₀*r)=p*b₀:=by field_simp [hr.ne']
      rw[he];nlinarith
    have ht':q/r*dist y x≤1/2:=by
      refine (mul_le_mul_of_nonneg_left hdist (by positivity)).trans ?_
      have hh:= (le_div_iff₀ (by positivity : 0<2*q)).mp hbQ
      have he:q/r*(b₀*r)=q*b₀:=by field_simp [hr.ne']
      rw[he];nlinarith
    rw[(hDefF x).1] at hχ
    unfold ActualSpatialCutoffFamily.A
    rw [(hDefF y).2]
    exact actualSpatialA_one_enlarged hχ (fun k=>(hSc k).trans hSc') (ht.trans ht')

end YauGap.Sampling
