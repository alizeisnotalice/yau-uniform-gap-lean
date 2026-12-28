module

public import YauGap.Sampling.ActualSpatialCutoffDerivatives

/-! # Exact nested original value cutoffs and their quadratic radial factors -/

@[expose] public noncomputable section
open Filter Function Finset Set
open scoped BigOperators ContDiff Topology
namespace YauGap.Sampling

def actualSpatialGate (a b s:ℝ) : ℝ :=
  Real.smoothTransition ((b-s)/(b-a))

def actualSpatialScores (K δ V H Z:ℝ) (j:Fin 4) : ℝ :=
  ![2*(3/4-V),(4/7)*(V-9/4),(H/K-1)/3,2*(Z-(1-δ))/δ] j

def actualSpatialValueGate (K δ a b V H Z:ℝ) : ℝ :=
  ∏ j:Fin 4,actualSpatialGate a b (actualSpatialScores K δ V H Z j)

theorem actualSpatialGate_range (a b s:ℝ) :
    0≤actualSpatialGate a b s ∧ actualSpatialGate a b s≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem actualSpatialGate_one {a b s:ℝ} (hab:a<b) (hs:s≤a) : actualSpatialGate a b s=1 := by
  unfold actualSpatialGate
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)

theorem actualSpatialGate_zero {a b s:ℝ} (hab:a<b) (hs:b≤s) : actualSpatialGate a b s=0 := by
  unfold actualSpatialGate
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr hab.le))

theorem actualSpatialGate_smooth (a b:ℝ) : ContDiff ℝ ∞ (actualSpatialGate a b) := by
  unfold actualSpatialGate
  fun_prop

theorem actualSpatialValueGate_range (K δ a b V H Z:ℝ) :
    0≤actualSpatialValueGate K δ a b V H Z∧actualSpatialValueGate K δ a b V H Z≤1 := by
  unfold actualSpatialValueGate
  exact ⟨prod_nonneg (fun _ _=>(actualSpatialGate_range _ _ _).1),
    prod_le_one₀ (fun _ _=>(actualSpatialGate_range _ _ _).1) (fun _ _=>(actualSpatialGate_range _ _ _).2)⟩

theorem actualSpatialValueGate_one {K δ a b V H Z:ℝ} (hab:a<b)
    (hs:∀j,actualSpatialScores K δ V H Z j≤a) : actualSpatialValueGate K δ a b V H Z=1 := by
  unfold actualSpatialValueGate
  exact prod_eq_one (fun j _=>actualSpatialGate_one hab (hs j))

theorem actualSpatialValueGate_nonzero {K δ a b V H Z:ℝ} (hab:a<b)
    (hn:actualSpatialValueGate K δ a b V H Z≠0) :
    ∀j,actualSpatialScores K δ V H Z j<b := by
  intro j
  by_contra! h
  exact hn (prod_eq_zero (mem_univ j) (actualSpatialGate_zero hab h))

/-- The four normalized scores are exactly the four original bounds. -/
theorem actualSpatialScores_center {K δ V H Z:ℝ} (hK:0<K) (hδ:0<δ) :
    (∀j,actualSpatialScores K δ V H Z j≤0) ↔
      3/4≤V∧V≤9/4∧H≤K∧Z≤1-δ := by
  simp only [Fin.forall_fin_succ,actualSpatialScores,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
    Fin.isValue,Fin.forall_fin_zero, and_true]
  constructor
  · intro h
    refine ⟨by linarith [h.1],by linarith [h.2.1],?_,?_⟩
    · have h':H/K≤1:=by linarith [h.2.2.1]
      exact (div_le_iff₀ hK).mp h' |>.trans_eq (one_mul _)
    · have h':2*(Z-(1-δ))≤0:=by have h':= (div_le_iff₀ hδ).mp h.2.2.2;linarith
      linarith
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have h':H/K≤1:=(div_le_iff₀ hK).mpr (by simpa using h₃)
    exact ⟨by linarith,by linarith,by linarith,div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le⟩

theorem actualSpatialScores_outer {K δ V H Z:ℝ} (hK:0<K) (hδ:0<δ) :
    (∀j,actualSpatialScores K δ V H Z j<1) ↔
      1/4<V∧V<4∧H<4*K∧Z<1-δ/2 := by
  simp only [Fin.forall_fin_succ,actualSpatialScores,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
    Fin.isValue,Fin.forall_fin_zero, and_true]
  constructor
  · intro h
    refine ⟨by linarith [h.1],by linarith [h.2.1],?_,?_⟩
    · exact (div_lt_iff₀ hK).mp (show H/K<4 by linarith [h.2.2.1])
    · have h':2*(Z-(1-δ))<δ:=(div_lt_iff₀ hδ).mp h.2.2.2 |>.trans_eq (one_mul _)
      linarith
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have h':H/K<4:=(div_lt_iff₀ hK).mpr h₃
    exact ⟨by linarith,by linarith,by linarith,(div_lt_iff₀ hδ).mpr (by linarith)⟩

def actualSpatialChi (K δ V H Z t:ℝ) (j:ℤ) : ℝ :=
  actualSpatialValueGate K δ (1/8) (1/4) V H Z*actualDyadicRho j t

def actualSpatialAroot (K δ V H Z t:ℝ) (j:ℤ) : ℝ :=
  actualSpatialValueGate K δ (1/2) (3/4) V H Z*actualDyadicWide j t

def actualSpatialA (K δ V H Z t:ℝ) (j:ℤ) : ℝ :=
  (actualSpatialAroot K δ V H Z t j)^2

theorem actualSpatialChi_range (K δ V H Z t:ℝ) (j:ℤ) :
    0≤actualSpatialChi K δ V H Z t j∧actualSpatialChi K δ V H Z t j≤1 := by
  unfold actualSpatialChi
  have hG:=actualSpatialValueGate_range K δ (1/8) (1/4) V H Z
  have hR:=actualDyadicRho_range j t
  exact ⟨mul_nonneg hG.1 hR.1,(mul_le_of_le_one_right hG.1 hR.2).trans hG.2⟩

theorem actualSpatialAroot_range (K δ V H Z t:ℝ) (j:ℤ) :
    0≤actualSpatialAroot K δ V H Z t j∧actualSpatialAroot K δ V H Z t j≤1 := by
  unfold actualSpatialAroot
  have hG:=actualSpatialValueGate_range K δ (1/2) (3/4) V H Z
  have hR:=actualDyadicWide_range j t
  exact ⟨mul_nonneg hG.1 hR.1,(mul_le_of_le_one_right hG.1 hR.2).trans hG.2⟩

theorem actualSpatialChi_square_sum (K δ V H Z t:ℝ) (I:Finset ℤ) :
    ∑j∈I,(actualSpatialChi K δ V H Z t j)^2≤1 := by
  unfold actualSpatialChi
  simp_rw [mul_pow]
  rw [←Finset.mul_sum]
  have hG:=actualSpatialValueGate_range K δ (1/8) (1/4) V H Z
  exact (mul_le_of_le_one_right (sq_nonneg _) (actualDyadicRho_square_sum I t)).trans
    (by simpa only [one_pow] using pow_le_pow_left₀ hG.1 hG.2 2)

theorem actualSpatialChi_square_sum_eq {K δ V H Z t:ℝ} (I:Finset ℤ)
    (h₁:⌊t⌋∈I) (h₂:⌊t⌋+1∈I) (h:∀j,actualSpatialScores K δ V H Z j≤1/8) :
    ∑j∈I,(actualSpatialChi K δ V H Z t j)^2=1 := by
  unfold actualSpatialChi
  simp_rw [actualSpatialValueGate_one (by norm_num : (1/8:ℝ)<1/4) h,one_mul]
  exact actualDyadicRho_square_sum_eq I t h₁ h₂

theorem actualSpatialChi_margin {K δ V H Z t:ℝ} {j:ℤ}
    (h:actualSpatialChi K δ V H Z t j≠0) :
    (∀k,actualSpatialScores K δ V H Z k<1/4) ∧ (j:ℝ)-1<t∧t<(j:ℝ)+1 := by
  unfold actualSpatialChi at h
  refine ⟨actualSpatialValueGate_nonzero (by norm_num : (1/8:ℝ)<1/4) (fun he=>h (by rw [he,zero_mul])),?_,?_⟩
  · exact lt_of_not_ge (fun he=>h (by rw [actualDyadicRho_zero (Or.inl he),mul_zero]))
  · exact lt_of_not_ge (fun he=>h (by rw [actualDyadicRho_zero (Or.inr he),mul_zero]))

theorem actualSpatialAroot_margin {K δ V H Z t:ℝ} {j:ℤ}
    (h:actualSpatialAroot K δ V H Z t j≠0) :
    (∀k,actualSpatialScores K δ V H Z k<3/4) ∧ (j:ℝ)-2<t∧t<(j:ℝ)+2 := by
  unfold actualSpatialAroot at h
  refine ⟨actualSpatialValueGate_nonzero (by norm_num : (1/2:ℝ)<3/4) (fun he=>h (by rw [he,zero_mul])),?_,?_⟩
  · exact lt_of_not_ge (fun he=>h (by rw [actualDyadicWide_zero (Or.inl he),mul_zero]))
  · exact lt_of_not_ge (fun he=>h (by rw [actualDyadicWide_zero (Or.inr he),mul_zero]))

/-- Literal designated enlargement: bounded changes in the actual four
scores and logarithmic distance force the larger cutoff to equal one. -/
theorem actualSpatialA_one_enlarged {K δ V H Z t V' H' Z' t':ℝ} {j:ℤ}
    (h:actualSpatialChi K δ V H Z t j≠0)
    (hScore:∀k,|actualSpatialScores K δ V' H' Z' k-actualSpatialScores K δ V H Z k|≤1/4)
    (hLog:|t'-t|≤1/2) :
    actualSpatialA K δ V' H' Z' t' j=1 := by
  have hM:=actualSpatialChi_margin h
  have hS:∀k,actualSpatialScores K δ V' H' Z' k≤1/2:=fun k=>by
    have hh:=(abs_le.mp (hScore k)).2
    linarith [hM.1 k]
  have hL:=abs_le.mp hLog
  unfold actualSpatialA actualSpatialAroot
  rw [actualSpatialValueGate_one (by norm_num : (1/2:ℝ)<3/4) hS,
    actualDyadicWide_one (by linarith [hM.2.1]) (by linarith [hM.2.2]),mul_one,one_pow]

theorem actualSpatialAroot_overlap (K δ V H Z t:ℝ) (I:Finset ℤ) :
    (I.filter (fun j=>actualSpatialAroot K δ V H Z t j≠0)).card≤4 := by
  classical
  refine (Finset.card_le_card (show I.filter (fun j=>actualSpatialAroot K δ V H Z t j≠0)⊆
      I.filter (fun j=>actualDyadicWide j t≠0) from ?_)).trans (actualDyadicWide_overlap I t)
  intro j hj
  obtain ⟨hj,hj'⟩:=mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,fun h=>hj' (by unfold actualSpatialAroot;rw [h,mul_zero])⟩

end YauGap.Sampling
