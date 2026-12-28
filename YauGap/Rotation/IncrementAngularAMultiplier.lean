module

public import YauGap.Rotation.ProjectorVariableActualSpatialGeometry

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

theorem angularA_range (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(x:V):
    0≤T.F.A i j x∧T.F.A i j x≤1:=by
  refine ⟨sq_nonneg _,?_⟩
  unfold ActualSpatialCutoffFamily.A
  simpa using pow_le_pow_left₀ (T.F.Aroot_range i j x).1 (T.F.Aroot_range i j x).2 2

/-- Exact same-frame multiplier χ ψ(V). The near estimate uses the
actual uniform score bound at the physical density radius and the
original dyadic contact comparison, the far estimate uses bounded
profile and cutoff values. No global Lipschitz bound on V is needed. -/
theorem angularA_spatial_multiplier_lip (T:ActualSelectedSamplingFrame P hn)
    (ψ:ℝ→ℝ) {B:ℝ} (hB:0≤B) (hψB:∀t,|ψ t|≤B) {L:ℝ≥0} (hψ:LipschitzWith L ψ):
    ∃C:ℝ,0<C∧∀i j,j∈T.F.I i→
      let Q:=P.filtered (show 0<n by omega)
      let m:V→ℝ:=fun q=>T.F.A i j q*ψ ((Q.B i).value q)
      LipschitzOnWith ((C/T.F.r i j).toNNReal) m (unitSphere n) ∧
      (∀q,|m q|≤B) ∧ (∀q∈unitSphere n,q∉(unitSphere n ∩ support (T.F.A i j))→m q=0) := by
  let H:=projectorVariable_frameContact T
  obtain ⟨ρ,A,hρ,hA,hScore⟩:=actualSpatial_selectedScore_lip hn T.Kpos T.δpos
  obtain ⟨b₀,Cχ,hb₀,hCχ,hχ⟩:=actualSpatial_family_physicalLip hn T.Kpos T.δpos T.a_pos T.Cpos T.Lcpos T.εpos
  let b:=ρ/(4*T.C)
  have hb:0<b:=div_pos hρ (mul_pos (by norm_num) T.Cpos)
  let C:=1+B*(2*Cχ)+(L:ℝ)*(2*T.C*A)+2*B/b
  have hCA:0≤2*T.C*A:=mul_nonneg (mul_nonneg (by norm_num) T.Cpos.le) hA.le
  have hC:0<C:=by dsimp[C];nlinarith only [mul_nonneg hB hCχ.le,mul_nonneg L.coe_nonneg hCA,div_nonneg (mul_nonneg (by norm_num : 0≤(2:ℝ)) hB) hb.le]
  refine ⟨C,hC,?_⟩
  intro i j hj Q m
  let r:=T.F.r i j
  have hr:0<r:=(T.F.scale i j hj).1
  have hi:T.G.N ≤ i := by by_contra h; simp [ActualSpatialCutoffFamily.I,h] at hj
  have hχLip:∀x∈unitSphere n,∀y∈unitSphere n,|T.F.A i j y-T.F.A i j x|≤(2*Cχ)/r*dist y x:=by
    intro x hx y hy
    have hh:|T.F.Aroot i j y-T.F.Aroot i j x|≤Cχ/r*dist y x:=
      (hχ T.cap_pos (T.cap_small.trans (by norm_num)) P T.G T.F
        (fun i hi=>H.lower_Ddist i hi) (fun i hi=>H.upper_Ddist i hi)
        i hi j hj).1 x hx y hy |>.2
    unfold ActualSpatialCutoffFamily.A
    rw [show T.F.Aroot i j y^2-T.F.Aroot i j x^2=
      (T.F.Aroot i j y-T.F.Aroot i j x)*(T.F.Aroot i j y+T.F.Aroot i j x) by ring,abs_mul,
      abs_of_nonneg (add_nonneg (T.F.Aroot_range i j y).1 (T.F.Aroot_range i j x).1)]
    have hS:T.F.Aroot i j y+T.F.Aroot i j x≤2:=by linarith [(T.F.Aroot_range i j y).2,(T.F.Aroot_range i j x).2]
    exact (mul_le_mul hh hS (add_nonneg (T.F.Aroot_range i j y).1 (T.F.Aroot_range i j x).1) (by positivity)).trans_eq (by ring)
  have hM q:|m q|≤B:=by
    rw [show m q=T.F.A i j q*ψ ((Q.B i).value q) from rfl,abs_mul,abs_of_nonneg (angularA_range T i j q).1]
    exact (mul_le_mul_of_nonneg_left (hψB _) (angularA_range T i j q).1).trans
      ((mul_le_mul_of_nonneg_right (angularA_range T i j q).2 hB).trans_eq (one_mul _))
  have hZero q (hq:q∈unitSphere n) (h:q∉(unitSphere n ∩ support (T.F.A i j))):m q=0:=by
    have hz:T.F.A i j q=0:=by by_contra hnz; exact h ⟨hq,hnz⟩
    simp [m,hz]
  have hNear x (hx:x∈unitSphere n) (hnz:T.F.A i j x≠0) y (hy:y∈unitSphere n) (hyB:dist y x<b*r):
      |(Q.B i).value y-(Q.B i).value x|≤(2*T.C*A)/r*dist y x:=by
    obtain ⟨hWide,hd,_,_,hrd,_⟩:=H.actualSpatial_active_radius T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos T.εpos
      i hi j hj x hx (Or.inr (fun h=>hnz (by change T.F.Aroot i j x=0 at h;unfold ActualSpatialCutoffFamily.A;rw[h];norm_num)))
    let d:=Q.radius T.cap i x
    change 0<d at hd
    have hbr:b*r≤ρ*d:=by
      dsimp[b];refine (mul_le_mul_of_nonneg_left hrd (by positivity)).trans_eq ?_
      field_simp [T.Cpos.ne'] <;> ring
    have h:=hScore T.cap_pos (T.cap_small.trans (by norm_num)) P (T.G.D i hi) (T.G.H i) x hWide
      y ⟨mem_ball.mpr (hyB.trans_le hbr),hy⟩ (0:Fin 4)
    change |actualSpatialScores _ _ ((Q.B i).value y) _ _ 0 -
      actualSpatialScores _ _ ((Q.B i).value x) _ _ 0|≤A/d*dist y x at h
    simp only [actualSpatialScores,Matrix.cons_val_zero] at h
    have hh:2*|(Q.B i).value y-(Q.B i).value x|≤A/d*dist y x:=by
      rw [show 2*((3:ℝ)/4-(Q.B i).value y)-2*(3/4-(Q.B i).value x)=
        -2*((Q.B i).value y-(Q.B i).value x) by ring,abs_mul,show |(-2:ℝ)|=2 by norm_num] at h
      exact h
    have hratio:A/d≤(4*T.C*A)/r:=by
      apply (le_div_iff₀ hr).mpr
      exact (mul_le_mul_of_nonneg_left hrd (div_nonneg hA.le hd.le)).trans_eq (by field_simp [hd.ne'] <;> ring)
    have hH:=hh.trans (mul_le_mul_of_nonneg_right hratio dist_nonneg)
    linarith only [hH,show 4*T.C*A/r*dist y x=2*((2*T.C*A)/r*dist y x) by ring]
  have hOne x (hx:x∈unitSphere n) (hnz:T.F.A i j x≠0) y (hy:y∈unitSphere n):
      |m y-m x|≤C/r*dist y x:=by
    by_cases hnear:dist y x<b*r
    · let v:V→ℝ:=fun q=>(Q.B i).value q
      have hProd: m y-m x=(T.F.A i j y-T.F.A i j x)*ψ (v y)+
          T.F.A i j x*(ψ (v y)-ψ (v x)):=by dsimp[m,v];ring
      rw [hProd]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (angularA_range T i j x).1]
      have h₁:=mul_le_mul (hχLip x hx y hy) (hψB (v y)) (abs_nonneg _) (by positivity : 0≤(2*Cχ)/r*dist y x)
      have hDiff:=hψ.dist_le_mul (v y) (v x)
      rw [Real.dist_eq,Real.dist_eq] at hDiff
      have h₂:=mul_le_mul (angularA_range T i j x).2
        (hDiff.trans (mul_le_mul_of_nonneg_left (hNear x hx hnz y hy hnear) L.coe_nonneg))
        (abs_nonneg _) zero_le_one
      rw [one_mul] at h₂
      refine (add_le_add h₁ h₂).trans ?_
      dsimp[C]
      have hExtra:0≤(1+2*B/b)/r*dist y x:=by positivity
      nlinarith only [hExtra,show (1+B*(2*Cχ)+(L:ℝ)*(2*T.C*A)+2*B/b)/r*dist y x=
        (2*Cχ)/r*dist y x*B+(L:ℝ)*((2*T.C*A)/r*dist y x)+(1+2*B/b)/r*dist y x by ring]
    · have hDist:b*r≤dist y x:=le_of_not_gt hnear
      have hfar:2*B≤(2*B/b)/r*dist y x:=by
        calc
          2*B=(2*B/b)/r*(b*r):=by field_simp [hb.ne',hr.ne'] <;> ring
          _≤_:=mul_le_mul_of_nonneg_left hDist (by positivity)
      have hC':2*B/b≤C:=by dsimp[C];nlinarith only [mul_nonneg hB hCχ.le,mul_nonneg L.coe_nonneg hCA]
      calc
        |m y-m x|≤|m y|+|m x|:=abs_sub _ _
        _≤B+B:=add_le_add (hM y) (hM x)
        _=2*B:=by ring
        _≤(2*B/b)/r*dist y x:=hfar
        _≤_:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC' hr.le) dist_nonneg
  refine ⟨?_,hM,hZero⟩
  apply LipschitzOnWith.of_dist_le_mul
  rw [Real.coe_toNNReal _ (div_nonneg hC.le hr.le)]
  intro x hx y hy
  rw [Real.dist_eq]
  by_cases hx0:T.F.A i j x≠0
  · rw [abs_sub_comm,dist_comm];exact hOne x hx hx0 y hy
  · by_cases hy0:T.F.A i j y≠0
    · exact hOne y hy hy0 x hx
    · simp [m,not_not.mp hx0,not_not.mp hy0];positivity

end YauGap.Rotation
