module

public import YauGap.Rotation.ProjectorVariableActualLipExtension
public import YauGap.Limit.ActualSelectedSamplingFrame
public import YauGap.Sampling.ActualSpatialCutoffGrowth
public import YauGap.Sampling.ActualSpatialCutoffPhysicalLip
public import YauGap.Spectral.SelectedLiteralBands

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)}
variable {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

/-- Recover the actual contact-family structure from the one global
selected spatial frame, with exactly its original finite cutoff family. -/
def projectorVariable_frameContact (T:ActualSelectedSamplingFrame P hn):
    ActualSpatialContactFamily T.G T.a T.C T.Lc T.ε := by
  choose R hR hTrace hPts using T.contactRegion
  have he (i:ℕ) (hi:T.G.N ≤ i) (x:V):T.F.Ddist i x=Contacts.distance ((P.filtered (show 0<n by omega)).M i) (T.G.D i hi).v T.Lc x:=by
    unfold ActualSpatialCutoffFamily.Ddist
    split
    · rfl
    · rename_i h; exact False.elim (h hi)
  refine {
    F := T.F
    lower := T.contactLower
    upper := T.contactUpper
    regular := T.contactSmooth
    R := R
    open_R := hR
    trace_R := ?_
    contacts := ?_ }
  · intro i hi
    rw [hTrace i hi]
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,he i hi]
  · intro i hi x hx
    obtain ⟨hp,hu,h⟩:=hPts i hi x hx
    rw [he i hi x]
    exact ⟨hp,h⟩

def projectorVariable_spatialActive (T:ActualSelectedSamplingFrame P hn) (i:ℕ) (j:ℤ):Set V:=
  unitSphere n∩support (T.F.chi i j)

def projectorVariable_spatialU (T:ActualSelectedSamplingFrame P hn) (d:ℝ) (i:ℕ) (j:ℤ):Set V:=
  unitSphere n∩cthickening (2*d*T.F.r i j) (projectorVariable_spatialActive T i j)

def projectorVariable_spatialS (T:ActualSelectedSamplingFrame P hn) (d:ℝ) (i:ℕ) (j:ℤ):Set V:=
  cthickening (4*d*T.F.r i j) (projectorVariable_spatialActive T i j)

theorem projectorVariable_spatial_enlarge (T:ActualSelectedSamplingFrame P hn)
    {d:ℝ} (hd:0<d) (i:ℕ) (j:ℤ) (hj:j∈T.F.I i) {x:V}
    (hx:x∈projectorVariable_spatialU T d i j):
    closedBall x (d*T.F.r i j)⊆projectorVariable_spatialS T d i j := by
  intro y hy
  have hr:0<T.F.r i j:=(T.F.scale i j hj).1
  have h:=mem_cthickening_of_dist_le y x (d*T.F.r i j) _ hx.2 (mem_closedBall.mp hy)
  have h':y∈cthickening (d*T.F.r i j+2*d*T.F.r i j) (projectorVariable_spatialActive T i j):=
    cthickening_cthickening_subset (by positivity) (by positivity) _ h
  exact cthickening_mono (by nlinarith only [mul_pos hd hr]) _ h'

theorem projectorVariable_spatial_near (T:ActualSelectedSamplingFrame P hn)
    {d:ℝ} (hd:0<d) (i:ℕ) (j:ℤ) (hj:j∈T.F.I i) {q:V}
    (hq:q∈projectorVariable_spatialS T d i j):
    ∃x∈projectorVariable_spatialActive T i j,dist q x<8*d*T.F.r i j := by
  have hr:0<T.F.r i j:=(T.F.scale i j hj).1
  have h:=cthickening_subset_thickening' (by positivity : 0<8*d*T.F.r i j)
    (by nlinarith only [mul_pos hd hr] : 4*d*T.F.r i j<8*d*T.F.r i j)
    (projectorVariable_spatialActive T i j) hq
  obtain ⟨x,hx,hD⟩:=(mem_thickening_iff_exists_edist_lt _ _).mp h
  rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hD
  exact ⟨x,hx,hD⟩

/-- On an actual closed enlarged patch the contact distance has the
same dyadic order as the true physical radius, even off the sphere.
This is the genuine bounded overlap and size comparison. -/
theorem projectorVariable_spatial_distance (T:ActualSelectedSamplingFrame P hn)
    {d:ℝ} (hd:0<d) (hsmall:8*d*Real.exp T.Lc≤1/8)
    (i:ℕ) (j:ℤ) (hj:j∈T.F.I i) {q:V} (hq:q∈projectorVariable_spatialS T d i j):
    T.F.r i j/8≤T.F.Ddist i q ∧ T.F.Ddist i q≤8*T.F.r i j := by
  have hi : T.G.N ≤ i := by
    by_contra hc
    simp [ActualSpatialCutoffFamily.I,hc] at hj
  obtain ⟨x,hx,hqx⟩:=projectorVariable_spatial_near T hd i j hj hq
  change x∈unitSphere n ∧ T.F.chi i j x≠0 at hx
  have hW:=T.F.actualSpatial_family_weight_one T.a_pos T.cap_pos T.εpos T.Kpos T.δpos i hi x hx.1 j hj
    (Or.inl hx.2)
  have hLip:= (T.contactLipschitz i hi).2 q x
  have hLip' : |T.F.Ddist i q-T.F.Ddist i x| ≤ Real.exp T.Lc*dist q x := by
    simpa only [ActualSpatialCutoffFamily.Ddist,dite_eq_left hi] using hLip
  have hDD:=abs_le.mp (hLip'.trans (mul_le_mul_of_nonneg_left hqx.le (Real.exp_pos T.Lc).le))
  have hR:=mul_le_mul_of_nonneg_right hsmall (T.F.scale i j hj).1.le
  constructor <;> nlinarith only [hDD.1,hDD.2,hW.2.2.1,hW.2.2.2,hR,(T.F.scale i j hj).1]

theorem projectorVariable_spatial_compare (T:ActualSelectedSamplingFrame P hn)
    {d:ℝ} (hd:0<d) (hsmall:8*d*Real.exp T.Lc≤1/8)
    (i:ℕ) (j:ℤ) (hj:j∈T.F.I i) (l:ℤ) (hl:l∈T.F.I i) {q:V}
    (hq:q∈projectorVariable_spatialS T d i j∩projectorVariable_spatialS T d i l):
    T.F.r i j≤64*T.F.r i l := by
  have h₁:=projectorVariable_spatial_distance T hd hsmall i j hj hq.1
  have h₂:=projectorVariable_spatial_distance T hd hsmall i l hl hq.2
  linarith only [h₁.1,h₂.2]

theorem projectorVariable_spatial_overlap (T:ActualSelectedSamplingFrame P hn)
    {d:ℝ} (hd:0<d) (hsmall:8*d*Real.exp T.Lc≤1/8) (i:ℕ) (q:V):
    ((T.F.I i).filter fun j=>q∈projectorVariable_spatialS T d i j).card≤13 := by
  let J:Finset ℤ:=(T.F.I i).filter fun j=>q∈projectorVariable_spatialS T d i j
  by_cases h:J.Nonempty
  · obtain ⟨k,hk⟩:=h
    have hSub:J⊆Finset.Icc (k-6) (k+6):=by
      intro j hj
      obtain ⟨hjI,hjq⟩:=Finset.mem_filter.mp hj
      obtain ⟨hkI,hkq⟩:=Finset.mem_filter.mp hk
      have h₁:=projectorVariable_spatial_compare T hd hsmall i j hjI k hkI ⟨hjq,hkq⟩
      have h₂:=projectorVariable_spatial_compare T hd hsmall i k hkI j hjI ⟨hkq,hjq⟩
      change (2:ℝ)^j≤64*(2:ℝ)^k at h₁
      change (2:ℝ)^k≤64*(2:ℝ)^j at h₂
      have h₁':j ≤ k+6:=(zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (by
        rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),show (2:ℝ)^(6:ℤ)=64 by norm_num,mul_comm];exact h₁)
      have h₂':k ≤ j+6:=(zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (by
        rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),show (2:ℝ)^(6:ℤ)=64 by norm_num,mul_comm];exact h₂)
      exact Finset.mem_Icc.mpr ⟨by omega,h₁'⟩
    exact (Finset.card_le_card hSub).trans_eq (by rw [Int.card_Icc];omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h,J]

end YauGap.Rotation
