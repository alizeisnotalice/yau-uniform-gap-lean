module
public import YauGap.Rotation.IncrementAngularCutoffEnergy
public import YauGap.Rotation.RootWedgeValueSchur

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric Finset
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)}
variable {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

theorem angularActual_growth (T:ActualSelectedSamplingFrame P hn):
    ∃ b₀ K₀ : ℝ, 0 < b₀ ∧ 0 < K₀ ∧ ∀ (i : ℕ), T.G.N ≤ i → ∀ j ∈ T.F.I i,
      let Q:=P.filtered (show 0<n by omega)
      let r:=T.F.r i j
      let μ:=Q.area i
      let D:=angularActualSupport T i j
      let κ:=K₀*Q.σ i/r
      (∀x ρ,0<ρ→ρ≤6*b₀*r→(μ.restrict D) (ball x ρ)≤ENNReal.ofReal (κ*ρ^n))∧
      (∀x∈D,∀ρ,0<ρ→ρ≤6*b₀*r→μ (ball x ρ)≤ENNReal.ofReal (κ*ρ^n)):=by
  let H:=projectorVariable_frameContact T
  obtain ⟨τ,b,C,hτ,hτ16,hb,hC,hL⟩:=H.actualSpatial_local_physical hn T.a_pos T.Cpos
    T.Kpos T.δpos T.cap_pos (T.cap_small.trans (by norm_num)) T.εpos
  let B:=b/12
  let K:=C*2^n
  refine ⟨B,K,by dsimp[B];positivity,by dsimp[K];positivity,?_⟩
  intro i hi j hj Q r μ D κ
  letI:IsFiniteMeasure μ:=Q.area_finite i
  have hr:0<r:=(T.F.scale i j hj).1
  have hσ:0<Q.σ i:=Q.hσ i
  have hD:MeasurableSet D:=(angularActual_measurable T i j).1
  have hOne:∀x∈D,∀ρ,0<ρ→ρ≤b*r→μ (ball x ρ)≤ENNReal.ofReal ((C*Q.σ i/r)*ρ^n):=by
    intro x hx ρ hρ hρb
    have hxM:x∈Q.M i:=hx.1
    have hxS:x∈unitSphere n:= (Q.hM i).2.2.1 x hxM
    obtain ⟨Δ,hΔ,hΔ0,hΔC,hLocal,_,_⟩:=hL i hi j hj x hxS (Or.inr hx.2)
    have hxb:x∈ball x (b*r)∩unitSphere n:=⟨mem_ball_self (mul_pos hb hr),hxS⟩
    have he := (hLocal x hxb ρ hρ hρb).1
    have hbr:μ.real (ball x ρ)≤(C*Q.σ i/r)*ρ^n:=by
      refine (measureReal_mono ball_subset_closedBall (measure_ne_top _ _)).trans ?_
      change ((P.filtered _).area i).real (closedBall x ρ)≤C*((P.filtered _).σ i/T.F.r i j)*ρ^n at he
      change _≤C*Q.σ i/r*ρ^n
      exact he.trans_eq (by change C*(Q.σ i/r)*ρ^n=C*Q.σ i/r*ρ^n;ring)
    rw[←ENNReal.ofReal_toReal (measure_ne_top μ (ball x ρ))]
    exact ENNReal.ofReal_le_ofReal hbr
  constructor
  · intro x ρ hρ hρb
    apply root_wedge_restricted_ball_growth μ D hD ρ
    intro y hy
    have h2:2*ρ≤b*r:=by
      dsimp[B] at hρb
      nlinarith
    refine (hOne y hy (2*ρ) (by positivity) h2).trans_eq ?_
    congr 1
    dsimp[κ,K]
    rw[mul_pow]
    ring
  · intro x hx ρ hρ hρb
    have h2:ρ≤b*r:=by
      dsimp[B] at hρb
      nlinarith
    refine (hOne x hx ρ hρ h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have hK:(1:ℝ)≤2^n:=one_le_pow₀ (by norm_num)
    dsimp[κ,K]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hK) hσ.le) hr.le)
      (pow_nonneg hρ.le _)
end YauGap.Rotation
