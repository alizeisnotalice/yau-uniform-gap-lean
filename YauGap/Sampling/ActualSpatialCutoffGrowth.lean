module

public import YauGap.Sampling.ActualSpatialCutoffFinal
public import YauGap.Limit.PhysicalDensityCapGrowth

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization YauGap.Harmonic
open YauGap.Separation
variable {n:ℕ} {K δ:ℝ}

namespace ActualSpatialContactFamily
variable {Ms:ℕ→Set (E (n+2))} {hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs} {hn:0<n} {Λ c₀ B cap θ:ℝ} {L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}
  (T:ActualSpatialContactFamily G a C Lc ε)

/-- Every actual active narrow or enlarged scale is in the true wider
region with the radius strictly uncapped and smaller than ε. -/
theorem actualSpatial_active_radius (ha:0<a) (hC:0<C) (hK:0<K) (hδ:0<δ) (hcap:0<cap) (hε:0<ε)
    (i:ℕ) (hi:G.N≤ i) (j:ℤ) (hj:j∈T.F.I i) (x:E (n+2)) (hx:x∈unitSphere n)
    (hnz:T.F.chi i j x≠0∨T.F.Aroot i j x≠0):
    let Q:=P.filtered hn
    let d:=Q.radius cap i x
    let r:=T.F.r i j
    x∈(G.D i hi).widerRegion (G.H i)∧0<d∧d<cap∧d<ε∧r≤4*C*d∧d≤(4/a)*r := by
  let Q:=P.filtered hn
  let d:=Q.radius cap i x
  let r:=T.F.r i j
  let DD:=T.F.Ddist i x
  have hWide:x∈(G.D i hi).widerRegion (G.H i):=by
    refine ⟨hx,(actualSpatialScores_outer hK hδ).mp ?_⟩
    rcases hnz with h|h
    · unfold ActualSpatialCutoffFamily.chi at h
      rw[dite_eq_left hi] at h
      exact fun k=>((actualSpatialChi_margin h).1 k).trans (by norm_num)
    · unfold ActualSpatialCutoffFamily.Aroot at h
      rw[dite_eq_left hi] at h
      exact fun k=>((actualSpatialAroot_margin h).1 k).trans (by norm_num)
  have hW:=T.F.actualSpatial_family_weight_one ha hcap hε hK hδ i hi x hx j hj hnz
  have hDDpos:0<DD:=(T.F.lower_pos i).trans hW.2.1
  have hr:=hW.2.2
  have hLower:=T.lower_Ddist i hi x hWide
  have hRmax:r≤T.F.upper i:=by
    unfold ActualSpatialCutoffFamily.I at hj;rw[ite_eq_left hi] at hj
    exact actualSpatialScaleList_upper (by linarith [T.F.lower_pos i,T.F.lower_le i]) hj
  have hBig:DD<a*min cap ε:=by
    nlinarith [hr.2,hRmax,T.F.upper_small i,mul_pos ha (lt_min hcap hε)]
  have hsmall:d<min cap ε:=lt_of_mul_lt_mul_left (hLower.trans_lt hBig) ha.le
  have hdc:=hsmall.trans_le (min_le_left _ _)
  have hdε:=hsmall.trans_le (min_le_right _ _)
  have hUpper:=T.upper_Ddist i hi x hWide hdc hdε
  have hd0:0<d:=pos_of_mul_pos_right (hDDpos.trans_le hUpper) hC.le
  refine ⟨hWide,hd0,hdc,hdε,?_,?_⟩
  · change r≤4*C*d
    have hh:r/4<DD:=hr.1
    nlinarith [hh,hUpper]
  · have hh:d≤(4*r)/a:=(le_div_iff₀ ha).mpr (by nlinarith [hLower,hr.2])
    exact hh.trans_eq (by ring)

/-- Actual density and local charge/Hessian inputs; the compensated
density coefficient is precisely one and the same normalized trace mass
for all four fields at the chosen physical point. -/
theorem actualSpatial_local_physical (hn2:2≤n) (ha:0<a) (hC:0<C) (hK:0<K) (hδ:0<δ)
    (hcap:0<cap) (hcap1:cap≤1) (hε:0<ε):
    ∃τ b₀ C₀:ℝ,0<τ∧τ≤1/16∧0<b₀∧0<C₀∧∀i (hi:G.N≤ i),∀j∈T.F.I i,∀x∈unitSphere n,
      T.F.chi i j x≠0∨T.F.Aroot i j x≠0 →
      let Q:=P.filtered hn
      let r:=T.F.r i j
      let d:=Q.radius cap i x
      let ν:=ENNReal.ofReal (Q.σ i)⁻¹•Q.area i
      ∃Δ:ℝ,Δ=(localNormalizedTrace ν x (τ*d) univ).toReal∧0≤Δ∧Δ≤C₀∧
      (∀y∈ball x (b₀*r)∩unitSphere n,∀s:ℝ,0<s→s≤b₀*r→
        (Q.area i).real (closedBall y s)≤C₀*(Q.σ i/r)*s^n∧
        (Q.area i).real (closedBall y s)≤C₀*Δ*(Q.σ i/r)*s^n)∧
      (∀y∈ball x (b₀*r)∩Q.M i,(G.D i hi).g y=1∧Δ*|(G.H i).charge.value y|≤C₀)∧
      (∀s y,y∈region (Q.M i) (Q.c i) s→y∈ball x (b₀*r)→
        r*‖roundGradient ((Q.A i).chambers s) y‖≤C₀∧
        r*‖roundGradient ((Q.B i).chambers s) y‖≤C₀∧
        r*‖roundGradient ((G.H i).A.chambers s) y‖≤C₀∧
        r*‖roundGradient ((G.D i hi).Z.chambers s) y‖≤C₀) := by
  obtain ⟨τ,ρ,A,R,J,hτ,hτ16,hρ,hρ16,hA,hR,hJ,hLocal⟩:=uniform_selected_region_local_allcaps hn2 hK
  let b₀:=ρ/(8*C)
  have hb₀:0<b₀:=by dsimp[b₀];positivity
  let D:=2*Real.exp ((n:ℝ)/4)*2^n*2^n
  let C₀:=1+D+4*C*J*2^n*(D+1)+4*C*A+J
  have hD:0<D:=by dsimp[D];positivity
  have hC₀:0<C₀:=by dsimp[C₀];positivity
  refine ⟨τ,b₀,C₀,hτ,hτ16,hb₀,hC₀,?_⟩
  intro i hi j hj x hx hnz Q r d ν
  obtain ⟨hWide,hd,hdc,hdε,hrd,hdr⟩:=T.actualSpatial_active_radius ha hC hK hδ hcap hε i hi j hj x hx hnz
  have hr:0<r:=(T.F.scale i j hj).1
  change 0<d at hd
  have hLocal' := hLocal hcap hcap1 P (G.D i hi) (G.H i) x hWide
  let Δ:=(localNormalizedTrace ν x (τ*d) univ).toReal
  have hΔ0:0≤Δ:=ENNReal.toReal_nonneg
  let X:sphere (0:E (n+2)) 1:=⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  have hRτ:0<τ*d:=mul_pos hτ hd
  have hRsmall:16*(τ*d)≤densityRadius (volumeSphereTraceMeasure (Q.M i) (ENNReal.ofReal (Q.κ i))) n
      (Q.σ i) cap X:=by
    rw[←physicalDensityRadius_eq_subtype (Q.hM i) (Q.κ i) (Q.σ i) cap X]
    change 16*(τ*d)≤d
    nlinarith [mul_le_mul_of_nonneg_right hτ16 hd.le]
  have hΔD : Δ≤D:=localPhysical_density_normalizer_upper (Q.hM i) hn (ENNReal.ofReal (Q.κ i))
      ENNReal.ofReal_ne_top (Q.hσ i) hcap hcap1 X hRτ hRsmall
  have hDC:D≤C₀:=by dsimp[C₀];nlinarith [show 0≤4*C*J*2^n*(D+1) by positivity,show 0≤4*C*A by positivity]
  have hbr:b₀*r≤ρ*d/2:=by
    dsimp[b₀]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have hh:=mul_le_mul_of_nonneg_left hrd (show 0≤ρ/(8*C) by positivity)
    nlinarith [show (ρ/(8*C))*(4*C*d)=ρ*d/2 by field_simp [hC.ne'];ring]
  have hbrr:b₀*r≤ρ*d:=by linarith [mul_pos hρ hd]
  refine ⟨Δ,rfl,hΔ0,hΔD.trans hDC,?_,?_,?_⟩
  · intro y hy s hs hsR
    have hy':y∈ball x (ρ*d)∩unitSphere n:=⟨ball_subset_ball hbrr hy.1,hy.2⟩
    have hss:2*s≤ρ*d:=by linarith
    have hUp:=hLocal'.2.2.2 y hy' (2*s) (by positivity) hss
    let μ:=Q.area i
    let : IsFiniteMeasure μ:=Q.area_finite i
    have hUp':μ.real (closedBall y s)≤J*Δ*(Q.σ i/d)*(2*s)^n:=
      (measureReal_mono (fun z hz=>mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith))) (measure_ne_top _ _)).trans hUp
    have hσpos:=Q.hσ i
    have hratio:Q.σ i/d≤4*C*(Q.σ i/r):=by
      have hInv:d⁻¹≤4*C/r:=by
        apply (le_div_iff₀ hr).mpr
        calc
          _≤d⁻¹*(4*C*d):=mul_le_mul_of_nonneg_left hrd (by positivity)
          _=4*C:=by field_simp [hd.ne']
      calc
        _=Q.σ i*d⁻¹:=div_eq_mul_inv _ _
        _≤Q.σ i*(4*C/r):=mul_le_mul_of_nonneg_left hInv (Q.hσ i).le
        _=_:=by ring
    rw[mul_pow] at hUp'
    have hCsmall: J*2^n*4*C≤C₀:=by
      dsimp[C₀]
      have hh:0≤4*C*J*2^n*D:=by positivity
      nlinarith [hh,show 0≤4*C*A by positivity]
    have hCFull:J*D*2^n*4*C≤C₀:=by
      dsimp[C₀];nlinarith [show 0≤4*C*J*2^n by positivity,show 0≤4*C*A by positivity]
    have hsmall: J*Δ*(Q.σ i/d)*(2^n*s^n)≤C₀*Δ*(Q.σ i/r)*s^n:=by
      calc
        _≤J*Δ*(4*C*(Q.σ i/r))*(2^n*s^n):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
        _=(J*2^n*4*C)*Δ*(Q.σ i/r)*s^n:=by ring
        _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmall hΔ0) (by positivity)) (by positivity)
    have hfull: J*Δ*(Q.σ i/d)*(2^n*s^n)≤C₀*(Q.σ i/r)*s^n:=by
      calc
        _≤J*D*(4*C*(Q.σ i/r))*(2^n*s^n):=mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hΔD hJ.le) hratio (by positivity) (by positivity)) (by positivity)
        _=(J*D*2^n*4*C)*(Q.σ i/r)*s^n:=by ring
        _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCFull (by positivity)) (by positivity)
    exact ⟨hUp'.trans hfull,hUp'.trans hsmall⟩
  · intro y hy
    obtain ⟨hg,hcharge⟩:=hLocal'.2.2.1 y ⟨ball_subset_ball hbrr hy.1,hy.2⟩
    exact ⟨hg,hcharge.trans (by dsimp[C₀];nlinarith [show 0≤4*C*J*2^n*(D+1) by positivity,show 0≤4*C*A by positivity])⟩
  · intro s y hy hyB
    have hh:=hLocal'.1 s y hy (ball_subset_ball hbrr hyB)
    have hBd (u:ℝ) (hu:0≤u) (h:d*u≤A):r*u≤C₀:=by
      have h1: r*u≤4*C*d*u:=mul_le_mul_of_nonneg_right hrd hu
      have h2:4*C*(d*u)≤4*C*A:=mul_le_mul_of_nonneg_left h (by positivity)
      exact h1.trans ((by linarith [h2] : 4*C*d*u≤4*C*A).trans (by dsimp[C₀];nlinarith [show 0≤4*C*J*2^n*(D+1) by positivity]))
    exact ⟨hBd _ (norm_nonneg _) hh.1,hBd _ (norm_nonneg _) hh.2.1,hBd _ (norm_nonneg _) hh.2.2.1,hBd _ (norm_nonneg _) hh.2.2.2⟩

end ActualSpatialContactFamily
end YauGap.Sampling
