module

public import YauGap.Sampling.ActualSpatialCutoffScalarLip

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization
  YauGap.Harmonic YauGap.Separation
variable {n:ℕ} {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
variable {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}

theorem actualSpatial_selectedScore_lip (hn:2≤n) (hK:0<K) (hδ:0<δ) :
    ∃ρ C:ℝ,0<ρ∧0<C∧∀ {cap:ℝ},0<cap→cap≤1→
      ∀ {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
      (P:SelectedPhysicalData M hM) {Λ c₀ B:ℝ} {i:ℕ}
      (D:ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B i)
      (H:ActualSelectedPositiveH P (show 0<n by omega) i)
      (x:E (n+2))(hx:x∈D.widerRegion H),
      let Q:=P.filtered (show 0<n by omega)
      let d:=Q.radius cap i x
      let V:=(Q.B i).value
      ∀y∈ball x (ρ*d)∩unitSphere n,∀k,
        |actualSpatialScores K δ (V y) (H.A.value y) (D.Z.value y) k-
          actualSpatialScores K δ (V x) (H.A.value x) (D.Z.value x) k|≤C/d*dist y x := by
  obtain ⟨τ,ρ,A,R,C,hτ,hτ16,hρ,hρ16,hA,hR,hC,hLocal⟩:=uniform_selected_region_local_allcaps hn hK
  let S:=actualSpatialScoreLip K δ
  have hS:0<S:=by unfold S actualSpatialScoreLip;positivity
  refine ⟨ρ,2*A*S,hρ,by positivity,?_⟩
  intro cap hcap hcap1 M hM P Λ c₀ B i D H x hx Q d V
  obtain ⟨m,hm,hRad⟩:=physicalDensityRadius_positive (Q.hM i) (show 0<n by omega)
    (Q.κ i) (Q.hσ i) hcap hcap1
  have hd:0<d:=hm.trans_le (hRad x hx.1).1
  have hd1:d≤1:=(hRad x hx.1).2.trans hcap1
  let J:ℝ≥0:=(A/d).toNNReal
  have hJ:(J:ℝ)=A/d:=Real.coe_toNNReal _ (by positivity)
  have hgrad:=(hLocal hcap hcap1 P D H x hx).1
  have hrd:ρ*d≤1:=by nlinarith [mul_le_mul_of_nonneg_right hρ16 hd.le]
  have hLipV: LipschitzOnWith (2*J) V (ball x (ρ*d)∩unitSphere n):=
    (Q.B i).lipschitzOn_cap_of_open_gradient hx.1 (mul_pos hρ hd) hrd J
      (fun s y hs hy=>by rw[hJ];apply (le_div_iff₀ hd).2; simpa only[mul_comm] using (hgrad s y hs hy).2.1)
  have hLipH: LipschitzOnWith (2*J) H.A.value (ball x (ρ*d)∩unitSphere n):=
    H.A.lipschitzOn_cap_of_open_gradient hx.1 (mul_pos hρ hd) hrd J
      (fun s y hs hy=>by rw[hJ];apply (le_div_iff₀ hd).2; simpa only[mul_comm] using (hgrad s y hs hy).2.2.1)
  have hLipZ: LipschitzOnWith (2*J) D.Z.value (ball x (ρ*d)∩unitSphere n):=
    D.Z.lipschitzOn_cap_of_open_gradient hx.1 (mul_pos hρ hd) hrd J
      (fun s y hs hy=>by rw[hJ];apply (le_div_iff₀ hd).2; simpa only[mul_comm] using (hgrad s y hs hy).2.2.2)
  intro y hy k
  have hxB:x∈ball x (ρ*d)∩unitSphere n:=⟨mem_ball_self (mul_pos hρ hd),hx.1⟩
  let Err:=2*(A/d)*dist y x
  have hE:0≤Err:=by dsimp [Err];positivity
  have hLip (f:E (n+2)→ℝ) (hf:LipschitzOnWith (2*J) f (ball x (ρ*d)∩unitSphere n)) :
      |f y-f x|≤Err:=by
    have h:=hf.dist_le_mul y hy x hxB
    rw[Real.dist_eq,NNReal.coe_mul,NNReal.coe_ofNat,hJ] at h
    exact h
  exact (actualSpatialScore_change hK hδ hE (hLip _ hLipV) (hLip _ hLipH) (hLip _ hLipZ) k).trans_eq (by dsimp [Err];ring)

theorem actualSpatial_clamped_log_diff {l x y A:ℝ}
    (hl:0<l) (hx:l<x) (hA:|y-x|≤A) (hsmall:A≤x/4):
    |actualSpatialLog (max l y)-actualSpatialLog (max l x)|≤
      (2/(x*Real.log 2))*A := by
  have hx0:=hl.trans hx
  have he:max l x=x:=max_eq_right hx.le
  have hmy:x/2≤max l y:=by linarith [(abs_le.mp hA).1,le_max_right l y]
  have hD:|max l y-x|≤A:=by
    have h:=((LipschitzWith.id : LipschitzWith 1 (id:ℝ→ℝ)).max_const l).dist_le_mul y x
    have h':|max l y-max l x|≤|y-x|:=by
      simpa only [id_eq,max_comm,Real.dist_eq,NNReal.coe_one,one_mul] using h
    rw [he] at h'
    exact h'.trans hA
  have hL:= (actualSpatial_clampedLog_lipschitz (half_pos hx0)).dist_le_mul (max l y) x
  simp only [actualSpatialClampedLog,Real.dist_eq,max_eq_right hmy,max_eq_right (show x/2≤x by linarith)] at hL
  change |Real.log (max l y)-Real.log x|≤(x/2)⁻¹*|max l y-x| at hL
  rw[he,actualSpatialLog,actualSpatialLog,←sub_div,abs_div,abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
  refine div_le_div_of_nonneg_right (hL.trans (mul_le_mul_of_nonneg_left hD (by positivity))) (Real.log_pos (by norm_num)).le |>.trans_eq ?_
  field_simp [hx0.ne', (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  <;> ring

end YauGap.Sampling
