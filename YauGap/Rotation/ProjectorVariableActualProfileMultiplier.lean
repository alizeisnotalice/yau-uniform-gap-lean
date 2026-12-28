module
public import YauGap.Rotation.ProjectorVariableActualSpatialUse
public import YauGap.Rotation.ProjectorVariableActualProfileBounds
public import YauGap.Rotation.IncrementGroupedActualVolume

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def projectorVariableProfileQuot (Φ:ℝ→ℝ) (t:ℝ):ℝ:= Φ t/max (1/4:ℝ) t

def projectorVariableProfileError (Φ:ℝ→ℝ) (t:ℝ):ℝ:=deriv Φ t-projectorVariableProfileQuot Φ t

/-- The reciprocal clamp is uniformly bounded and Lipschitz; it is
exactly the original reciprocal on the positive physical band. -/
theorem projectorVariable_clamp_inverse_bounds:
    (∀t:ℝ, |(max (1/4:ℝ) t)⁻¹|≤4) ∧
    LipschitzWith 16 (fun t:ℝ=>(max (1/4:ℝ) t)⁻¹) := by
  have h (t:ℝ):0<max (1/4:ℝ) t:=(by norm_num : (0:ℝ)<1/4).trans_le (le_max_left _ _)
  have hb t: |(max (1/4:ℝ) t)⁻¹|≤4:=by
    rw [abs_of_nonneg (inv_nonneg.mpr (h t).le)]
    rw [←one_div]
    apply (div_le_iff₀ (h t)).mpr
    nlinarith only [le_max_left (1/4:ℝ) t]
  refine ⟨hb,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a:=max (1/4:ℝ) x
  let b:=max (1/4:ℝ) y
  change |a⁻¹-b⁻¹|≤16*dist x y
  have hh:= ((LipschitzWith.id :LipschitzWith 1 (id:ℝ→ℝ)).const_max (1/4)).dist_le_mul x y
  have hDist:|a-b|≤dist x y:=by simpa only [a,b,id_eq,Real.dist_eq,NNReal.coe_one,one_mul] using hh
  have hden:1/16≤a*b:=by
    have h₁:1/4≤a:=le_max_left _ _
    have h₂:1/4≤b:=le_max_left _ _
    nlinarith only [mul_le_mul h₁ h₂ (by norm_num : (0:ℝ)≤1/4) (h x).le]
  have ha:a≠0:=(h x).ne'
  have hb':b≠0:=(h y).ne'
  rw [show a⁻¹-b⁻¹=(b-a)/(a*b) by field_simp [ha,hb'] <;> ring,abs_div,
    abs_of_pos (mul_pos (h x) (h y)),abs_sub_comm b]
  apply (div_le_iff₀ (mul_pos (h x) (h y))).mpr
  exact hDist.trans (by nlinarith only [mul_le_mul_of_nonneg_right hden (dist_nonneg : 0≤dist x y)])

theorem projectorVariable_profileQuot_bounds {Φ:ℝ→ℝ} {A:ℝ≥0} (hA:∀t,|Φ t|≤(A:ℝ))
    {L:ℝ≥0} (hL:LipschitzWith L Φ):
    (∀t,|projectorVariableProfileQuot Φ t|≤4*(A:ℝ))∧
      LipschitzWith (4*L+16*A) (projectorVariableProfileQuot Φ) := by
  obtain ⟨hI,hIL⟩:=projectorVariable_clamp_inverse_bounds
  have hB t:|projectorVariableProfileQuot Φ t|≤4*(A:ℝ):=by
    rw [projectorVariableProfileQuot,div_eq_mul_inv,abs_mul]
    exact (mul_le_mul (hA t) (hI t) (abs_nonneg _) A.coe_nonneg).trans_eq (by ring)
  refine ⟨hB,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a t:ℝ:=(max (1/4:ℝ) t)⁻¹
  rw [Real.dist_eq,projectorVariableProfileQuot,projectorVariableProfileQuot,div_eq_mul_inv,div_eq_mul_inv]
  change |Φ x*a x-Φ y*a y|≤_
  rw [show Φ x*a x-Φ y*a y=(Φ x-Φ y)*a x+Φ y*(a x-a y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁:=hL.dist_le_mul x y
  rw [Real.dist_eq] at h₁
  have h₂:=hIL.dist_le_mul x y
  rw [Real.dist_eq] at h₂
  have hP:=mul_le_mul h₁ (hI x) (abs_nonneg _) (by positivity : 0≤(L:ℝ)*dist x y)
  have hQ:=mul_le_mul (hA y) h₂ (abs_nonneg _) A.coe_nonneg
  exact (add_le_add hP hQ).trans_eq (by push_cast;ring)

theorem projectorVariable_profileError_bounds {Φ:ℝ→ℝ} (hΦ:ContDiff ℝ ∞ Φ) (hc:HasCompactSupport Φ):
    ∃B:ℝ,0≤B∧(∀t,|projectorVariableProfileError Φ t|≤B)∧
      ∃L:ℝ≥0,LipschitzWith L (projectorVariableProfileError Φ) := by
  obtain ⟨A,hA⟩:=hΦ.continuous.bounded_above_of_compact_support hc
  let A₀:ℝ≥0:=(max 0 A).toNNReal
  have hA₀ t:|Φ t|≤(A₀:ℝ):=by
    rw [Real.coe_toNNReal _ (le_max_left _ _)]
    exact (show |Φ t|≤A from hA t).trans (le_max_right _ _)
  obtain ⟨L,L',hL,hL',hB⟩:=projectorVariable_profile_bounds hΦ hc
  obtain ⟨hq,hqLip⟩:=projectorVariable_profileQuot_bounds hA₀ hL
  refine ⟨(L:ℝ)+4*(A₀:ℝ),by positivity,fun t=>?_,L'+(4*L+16*A₀),hL'.sub hqLip⟩
  exact (abs_sub _ _).trans (add_le_add (hB t) (hq t))

variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

/-- Exact profile error on the genuine physical interface, in the
original coefficient form χ(Φ′(f)−Φ(f)/f). The positive clamp does not
alter the actual nonzero spatial support. -/
theorem projectorVariable_actual_profile_trace (T:ActualSelectedSamplingFrame P hn)
    (Φ:ℝ→ℝ) (i:ℕ) (j:ℤ) (hj:j∈T.F.I i) (q:V)
    (hq:q∈(P.filtered (show 0<n by omega)).M i):
    let Q:=P.filtered (show 0<n by omega)
    T.F.chi i j q*projectorVariableProfileError Φ ((Q.B i).value q)=
      T.F.chi i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/(Q.f i q)) := by
  intro Q
  rw [(Q.B i).eqOn_value hq]
  by_cases h:T.F.chi i j q=0
  · simp only [h,zero_mul]
  · have hi : T.G.N ≤ i:=by by_contra hh; simp [ActualSpatialCutoffFamily.I,hh] at hj
    have hw: q∈(T.G.D i hi).widerRegion (T.G.H i):=
      ((projectorVariable_frameContact T).actualSpatial_active_radius T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos T.εpos
        i hi j hj q ((Q.hM i).2.2.1 q hq) (Or.inl h)).1
    have hf:1/4<Q.f i q:=by
      change q∈unitSphere n∧1/4<((Q.B i).value q)∧_ at hw
      rw [(Q.B i).eqOn_value hq] at hw
      exact hw.2.1
    rw [projectorVariableProfileError,projectorVariableProfileQuot,max_eq_right hf.le]

/-- The manuscript's actual G_rm derivative-remainder scalar coefficient
has precisely the selected dual-small bound, without assuming the
cutoff smoothness or choosing another interface/normalization. -/
theorem selected_projectorVariable_actual_profile_error (T:ActualSelectedSamplingFrame P hn)
    (Φ:ℝ→ℝ) (hΦ:ContDiff ℝ ∞ Φ) (hc:HasCompactSupport Φ)
    (Y:ℕ→ℤ→V→V) (hY:∀i j,ContDiff ℝ ∞ (Y i j)) {K:ℝ} (hK:0≤K)
    (hVal:∀i j,j∈T.F.I i→(∫q,‖radialTangentField (Y i j) q‖^2∂sphereVolume n)≤K*(T.F.r i j)^2)
    (hJet:∀i j,j∈T.F.I i→(∫q,‖oneFormJetRep (Y i j) q‖^2∂sphereVolume n)≤K):
    let Q:=P.filtered (show 0<n by omega)
    let m i j (q:V):=T.F.chi i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/(Q.f i q))
    (Tendsto (fun i=>(∑j∈T.F.I i,(∫q,m i j q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i j) q⟫_ℝ
      ∂Q.area i)^2)/P.σ i) atTop (𝓝 0)) ∧
    ((∀d:ℝ,0<d→(∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→T.F.A i j q=1)→
       ProjectorVariableSpatialPair T d)→
      ∀a b:Fin (n+2),Tendsto (fun i=>(∑j∈T.F.I i,
        (∫q,projectorVariableMatrix (Q.M i) (Q.c i) q (a,b)*m i j q*
        ⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i j) q⟫_ℝ∂Q.area i)^2)/P.σ i) atTop (𝓝 0)) := by
  intro Q m
  obtain ⟨B,hB,hBound,L,hL⟩:=projectorVariable_profileError_bounds hΦ hc
  have h:=selected_projectorVariable_actual_spatial_use T (projectorVariableProfileError Φ) hB hBound hL Y hY hK hVal hJet
  have hm i j (hj:j∈T.F.I i):∀ᵐ q∂Q.area i,
      T.F.chi i j q*projectorVariableProfileError Φ ((Q.B i).value q)=m i j q:=by
    filter_upwards [Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet)
      (ENNReal.ofReal (Q.κ i))] with q hq
    exact projectorVariable_actual_profile_trace T Φ i j hj q hq
  constructor
  · apply h.1.congr
    intro i
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    apply integral_congr_ae
    filter_upwards [hm i j hj] with q hq
    rw [hq]
  · intro hAngular a b
    apply (h.2 hAngular a b).congr
    intro i
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    apply integral_congr_ae
    filter_upwards [hm i j hj] with q hq
    rw [hq]

end YauGap.Rotation
