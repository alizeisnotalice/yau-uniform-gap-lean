module

public import YauGap.Sampling.ActualSpatialCutoffFamilyExist

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization YauGap.Harmonic
variable {n:ℕ} {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
variable {P:SelectedPhysicalData M hM} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}

namespace ActualSpatialCutoffFamily

variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L} {a C Lc ε:ℝ}
  (F:ActualSpatialCutoffFamily G a C Lc ε)

def upperWeight (i:ℕ) (x:E (n+2)):ℝ:=if hi:G.N≤ i then
  actualSpatialValueGate K δ (3/4) (7/8) (((P.filtered hn).B i).value x)
    ((G.H i).A.value x) ((G.D i hi).Z.value x)*
    actualSpatialGate (a*min cap ε/4) (a*min cap ε/2) (F.Ddist i x)
  else 0

theorem actualSpatial_family_contact_weight_support
    (ha:0<a) (hK:0<K) (hδ:0<δ) (hcap:0<cap) (hε:0<ε)
    (i:ℕ) (hi:G.N≤ i) (hD:Continuous (F.Ddist i))
    {R:Set (E (n+2))}
    (hR:R∩unitSphere n=(G.D i hi).widerRegion (G.H i)∩{x|0<F.Ddist i x∧F.Ddist i x<a*min cap ε}) :
    closure ((P.filtered hn).M i∩support (F.upperWeight i))⊆R := by
  let Q:=P.filtered hn
  let D:=G.D i hi
  let V:=Q.f i
  let H:=(selectedPositiveH P hn i).value
  let Z:=D.z
  let S:={x|∀j,actualSpatialScores K δ (V x) (H x) (Z x) j≤7/8}
  have hS:IsClosed S:=by
    have he:S=⋂j:Fin 4,{x|actualSpatialScores K δ (V x) (H x) (Z x) j≤7/8}:=by ext x;simp [S]
    rw [he]
    apply isClosed_iInter
    intro j
    apply isClosed_le _ continuous_const
    fin_cases j <;> simp only [actualSpatialScores]
    all_goals
      have hv:Continuous V:=(Q.hf i).continuous
      have hh:Continuous H:=(selectedPositiveH P hn i).smooth.continuous
      have hz:Continuous Z:=D.hz.continuous
      fun_prop
  let e:=a*min cap ε
  have he:0<e:=mul_pos ha (lt_min hcap hε)
  let T:= {x|F.Ddist i x≤e/2}
  have hT:IsClosed T:=isClosed_le hD continuous_const
  have hTrace (x:E (n+2)) (hx:x∈Q.M i) :
      (Q.B i).value x=V x∧(G.H i).A.value x=H x∧D.Z.value x=Z x :=
    ⟨(Q.B i).eqOn_value hx,((G.H i).A.eqOn_value hx).trans ((G.H i).trace_eq hx),D.Z.eqOn_value hx⟩
  have hST:Q.M i∩support (F.upperWeight i)⊆Q.M i∩S∩T:=by
    intro x hx
    have hχ:=hx.2
    have ht := hTrace x hx.1
    unfold upperWeight at hχ
    simp only [dite_eq_left hi,mem_support] at hχ
    rw [ht.1,ht.2.1,ht.2.2] at hχ
    have h1:=actualSpatialValueGate_nonzero (by norm_num : (3/4:ℝ)<7/8) (left_ne_zero_of_mul hχ)
    have h2 : F.Ddist i x<e/2:=by
      by_contra! hh
      exact (right_ne_zero_of_mul hχ) (actualSpatialGate_zero (by change e/4<e/2;linarith) hh)
    exact ⟨⟨hx.1,fun j=>(h1 j).le⟩,h2.le⟩
  have hc:closure (Q.M i∩support (F.upperWeight i))⊆Q.M i∩S∩T:=
    closure_minimal hST ((Q.hM i).1.isClosed.inter hS |>.inter hT)
  intro x hx
  obtain ⟨⟨hxM,hxs⟩,hxt⟩:=hc hx
  have hxSphere: x∈unitSphere n:=(Q.hM i).2.2.1 x hxM
  have ht:=hTrace x hxM
  have hWide:x∈D.widerRegion (G.H i):=⟨hxSphere,(actualSpatialScores_outer hK hδ).mp (by
    intro j;rw[ht.1,ht.2.1,ht.2.2];exact (hxs j).trans_lt (by norm_num))⟩
  have hlow:=F.lower_contact i hi x hWide
  have hDD : 0<F.Ddist i x:=by unfold Ddist;simp only [dite_eq_left hi];exact (F.lower_pos i).trans hlow
  have hhi : F.Ddist i x<e:=lt_of_le_of_lt hxt (by linarith)
  exact (show x∈R∩unitSphere n from hR.symm ▸ ⟨hWide,hDD,hhi⟩).1

/-- The actual distance weight equals one wherever any active scale has
nonzero narrow or wide cutoff. The lower clamp is inactive there. -/
theorem actualSpatial_family_weight_one (ha:0<a) (hcap:0<cap) (hε:0<ε)
    (hK:0<K) (hδ:0<δ) (i:ℕ) (hi:G.N≤ i) (x:E (n+2)) (hx:x∈unitSphere n)
    (j:ℤ) (hj:j∈F.I i) (hNZ:F.chi i j x≠0∨F.Aroot i j x≠0) :
    F.upperWeight i x=1 ∧ F.lower i<F.Ddist i x ∧
    (F.r i j/4<F.Ddist i x∧F.Ddist i x<4*F.r i j) := by
  let V:=((P.filtered hn).B i).value x
  let H:=(G.H i).A.value x
  let Z:=(G.D i hi).Z.value x
  have hMargin : (∀k,actualSpatialScores K δ V H Z k<3/4)∧
      (actualDyadicRho j (F.t i x)≠0∨actualDyadicWide j (F.t i x)≠0):=by
    rcases hNZ with h|h
    · unfold chi at h
      rw[dite_eq_left hi] at h
      exact ⟨fun k=>((actualSpatialChi_margin h).1 k).trans (by norm_num),Or.inl (right_ne_zero_of_mul h)⟩
    · unfold Aroot at h
      rw[dite_eq_left hi] at h
      exact ⟨(actualSpatialAroot_margin h).1,Or.inr (right_ne_zero_of_mul h)⟩
  have hWide:x∈(G.D i hi).widerRegion (G.H i):=
    ⟨hx,(actualSpatialScores_outer hK hδ).mp (fun k=>(hMargin.1 k).trans (by norm_num))⟩
  have hLow : F.lower i<F.Ddist i x:=by
    unfold Ddist;rw[dite_eq_left hi];exact F.lower_contact i hi x hWide
  have hT:F.t i x=actualSpatialLog (F.Ddist i x):=by unfold t;rw[max_eq_right hLow.le]
  have hd:0<F.Ddist i x:=(F.lower_pos i).trans hLow
  have hRad : F.r i j/4<F.Ddist i x∧F.Ddist i x<4*F.r i j:=by
    rcases hMargin.2 with h|h
    · rw[hT] at h
      have hh:=actualSpatialRho_radius hd h
      change (2:ℝ)^j/4<_∧_<4*(2:ℝ)^j
      constructor <;> linarith [hh.1,hh.2,zpow_pos (by norm_num : (0:ℝ)<2) j]
    · rw[hT] at h
      exact actualSpatialWide_radius hd h
  have hRmax:F.r i j≤F.upper i:=by
    unfold I at hj;rw[ite_eq_left hi] at hj
    exact actualSpatialScaleList_upper (by linarith [F.lower_pos i,F.lower_le i]) hj
  have hDD:F.Ddist i x≤a*min cap ε/4:=by
    linarith [hRad.2,hRmax,F.upper_small i]
  refine ⟨?_,hLow,hRad⟩
  unfold upperWeight
  rw[dite_eq_left hi,actualSpatialValueGate_one (by norm_num : (3/4:ℝ)<7/8) (fun k=>(hMargin.1 k).le),
    actualSpatialGate_one (by linarith [mul_pos ha (lt_min hcap hε)]) hDD,mul_one]

end ActualSpatialCutoffFamily
end YauGap.Sampling
