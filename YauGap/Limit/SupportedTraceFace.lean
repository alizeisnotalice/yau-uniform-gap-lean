module

public import YauGap.Limit.SupportedHelmholtzSmooth
public import YauGap.Harmonic.BoxTrace

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity

/-- Actual lower-face trace stability under L² convergence with merely
uniformly bounded normal derivatives. The interpolation parameter is
chosen after the limit, so no derivative equality of the representative
is being assumed. -/
theorem lowerFace_trace_of_value_limit {d:ℕ}{a b:Fin (d+1)→ℝ}{i:Fin (d+1)}
    (hab:a≤b)(hr:0<b i-a i)
    (s:ℕ→(Fin (d+1)→ℝ)→ℝ)(F:(Fin (d+1)→ℝ)→ℝ)
    (hs:∀j z,z∈Icc a b→ContDiffAt ℝ 1 (s j) z)
    (hF:∀z∈Icc a b,ContDiffAt ℝ 1 F z)
    (hFace:∀j y,y∈Icc (a∘i.succAbove) (b∘i.succAbove)→s j (i.insertNth (a i) y)=0)
    (hVal:Tendsto (fun j=>∫ z in Icc a b,(s j z-F z)^2) atTop (𝓝 0))
    {D:ℝ}(hD:0≤D)
    (hGrad:∀ᶠ j in atTop,(∫ z in Icc a b,(fderiv ℝ (fun x=>s j x-F x) z (Pi.single i 1))^2)≤D):
    (∫ y in Icc (a∘i.succAbove) (b∘i.succAbove),(F (i.insertNth (a i) y))^2)=0:=by
  let K:=∫ y in Icc (a∘i.succAbove) (b∘i.succAbove),(F (i.insertNth (a i) y))^2
  have hK:0≤K:=setIntegral_nonneg measurableSet_Icc (fun _ _=>sq_nonneg _)
  apply le_antisymm _ hK
  by_contra hn
  have hPos:0<K:=lt_of_not_ge hn
  let η:=K/(2*(D+1))
  have hη:0<η:=div_pos hPos (by positivity)
  have hEta:η*D≤K/2:=by
    dsimp[η]
    have hd:0<2*(D+1):=by positivity
    apply (le_div_iff₀ (by norm_num: (0:ℝ)<2)).2
    field_simp[hd.ne',show D+1≠0 by positivity]
    nlinarith
  let A:=(b i-a i)⁻¹+η⁻¹
  have hAt:Tendsto (fun j=>A*(∫ z in Icc a b,(s j z-F z)^2)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=A)).mul hVal
  have hBound:∀ᶠ j in atTop,K≤A*(∫ z in Icc a b,(s j z-F z)^2)+η*D:=by
    filter_upwards[hGrad] with j hj
    have h:=integral_lower_face_sq_le_box_interpolation (i:=i) hab hr hη
      (g:=fun z=>s j z-F z) (fun z hz=>(hs j z hz).sub (hF z hz))
    have he:(∫ y in Icc (a∘i.succAbove) (b∘i.succAbove),
        (s j (i.insertNth (a i) y)-F (i.insertNth (a i) y))^2)=K:=by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      change (s j (i.insertNth (a i) y)-F (i.insertNth (a i) y))^2=(F (i.insertNth (a i) y))^2
      rw[hFace j y hy,zero_sub,neg_sq]
    rw[he] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj hη.le))
  obtain ⟨j,hj,hj'⟩:∃j,K≤A*(∫ z in Icc a b,(s j z-F z)^2)+η*D∧
      A*(∫ z in Icc a b,(s j z-F z)^2)<K/4:=
    (hBound.and (hAt.eventually_lt_const (by linarith:0<K/4))).exists
  linarith

end YauGap.Limit
