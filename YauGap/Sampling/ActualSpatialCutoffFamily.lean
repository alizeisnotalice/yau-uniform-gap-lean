module

public import YauGap.Sampling.ActualSpatialCutoffContactGate
public import YauGap.Limit.SelectedWiderContactRegion
public import YauGap.Limit.ActualRotationOscillationMass

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization YauGap.Harmonic
variable {n:ℕ} {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
variable {P:SelectedPhysicalData M hM} {hn:0<n} {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}

/-- The finite active integer scales and actual distance-based smooth
value gates on the common physical sequence. There is a separate
vanishing upper bound for the radii and no uniform positive lower
bound across surfaces. -/
structure ActualSpatialCutoffFamily (G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L)
    (a C Lc ε:ℝ) where
  u : ℕ→ℝ
  lower : ℕ→ℝ
  upper : ℕ→ℝ
  u_pos : ∀i,0<u i
  u_small : ∀i,u i<cap∧u i<ε
  u_zero : Tendsto u atTop (𝓝 0)
  tail : Tendsto (fun i=>((P.filtered hn).area i).real
    {y∈unitSphere n|u i≤(P.filtered hn).radius cap i y}) atTop (𝓝 0)
  lower_pos : ∀i,0<lower i
  lower_le : ∀i,lower i≤upper i/2
  upper_eq : ∀i,upper i=4*C*u i
  upper_one : ∀i,upper i≤1
  upper_small : ∀i,16*upper i≤a*min cap ε
  lower_contact : ∀i (hi:G.N≤ i),∀x∈(G.D i hi).widerRegion (G.H i),
    lower i<Contacts.distance ((P.filtered hn).M i) (G.D i hi).v Lc x

namespace ActualSpatialCutoffFamily
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L} {a C Lc ε:ℝ}
    (F:ActualSpatialCutoffFamily G a C Lc ε)

def I (i:ℕ):Finset ℤ:=if G.N≤ i then actualSpatialScaleList (F.lower i) (F.upper i) else ∅
def r (_F:ActualSpatialCutoffFamily G a C Lc ε) (_:ℕ) (j:ℤ):ℝ:=(2:ℝ)^j

def Ddist (i:ℕ) (x:E (n+2)):ℝ:= if hi:G.N≤ i then
    Contacts.distance ((P.filtered hn).M i) (G.D i hi).v Lc x else F.lower i

def t (i:ℕ) (x:E (n+2)):ℝ:=actualSpatialLog (max (F.lower i) (F.Ddist i x))

def chi (i:ℕ) (j:ℤ) (x:E (n+2)):ℝ:=if hi:G.N≤ i then
    actualSpatialChi K δ (((P.filtered hn).B i).value x) ((G.H i).A.value x)
      ((G.D i hi).Z.value x) (F.t i x) j else 0

def Aroot (i:ℕ) (j:ℤ) (x:E (n+2)):ℝ:=if hi:G.N≤ i then
    actualSpatialAroot K δ (((P.filtered hn).B i).value x) ((G.H i).A.value x)
      ((G.D i hi).Z.value x) (F.t i x) j else 0

def A (i:ℕ) (j:ℤ) (x:E (n+2)):ℝ:=F.Aroot i j x ^2

theorem scale (i:ℕ) (j:ℤ) (hj:j∈F.I i):0<F.r i j∧F.r i j≤1:=by
  unfold I at hj
  split at hj
  · exact ⟨zpow_pos (by norm_num) _,(actualSpatialScaleList_upper (by linarith [F.lower_pos i,F.lower_le i] : 0<F.upper i) hj).trans (F.upper_one i)⟩
  · simp at hj

theorem chi_range (i:ℕ) (j:ℤ) (x:E (n+2)) : 0≤F.chi i j x∧F.chi i j x≤1:=by
  unfold chi
  split
  · exact actualSpatialChi_range _ _ _ _ _ _ _
  · norm_num

theorem Aroot_range (i:ℕ) (j:ℤ) (x:E (n+2)) : 0≤F.Aroot i j x∧F.Aroot i j x≤1:=by
  unfold Aroot
  split
  · exact actualSpatialAroot_range _ _ _ _ _ _ _
  · norm_num

theorem chi_measurable (i:ℕ) (j:ℤ) (hLc:0<Lc) : Measurable (F.chi i j):=by
  by_cases hi:G.N≤ i
  · let Q:=P.filtered hn
    let D:=G.D i hi
    have hDD:Continuous (Contacts.distance (Q.M i) D.v Lc):=
      continuous_distance (Q.hM i).1 D.continuous_v (G.competitor i hi) hLc.le
    have ht:Continuous (F.t i):=by
      unfold t Ddist
      simp only [dite_eq_left hi]
      change Continuous (fun x=>Real.log (max (F.lower i) (Contacts.distance (Q.M i) D.v Lc x))/Real.log 2)
      exact ((continuous_const.max hDD).log (fun x=>ne_of_gt ((F.lower_pos i).trans_le (le_max_left _ _)))).div_const _
    have hχ : (F.chi i j)=fun x=>(actualSpatialValueGate K δ (1/8) (1/4)
        ((Q.B i).value x) ((G.H i).A.value x) (D.Z.value x))*
        actualDyadicRho j (F.t i x):=by funext x; simp only [chi,dite_eq_left hi,actualSpatialChi];rfl
    rw [hχ]
    unfold actualSpatialValueGate
    apply Measurable.mul _ ((actualDyadicRho_smooth j).continuous.measurable.comp ht.measurable)
    apply Finset.measurable_prod
    intro k hk
    apply (actualSpatialGate_smooth _ _).continuous.measurable.comp
    fin_cases k <;> simp only [actualSpatialScores]
    · exact measurable_const.mul (measurable_const.sub (Q.B i).measurable_value)
    · exact measurable_const.mul ((Q.B i).measurable_value.sub measurable_const)
    · exact ((((G.H i).A.measurable_value.div_const K).sub measurable_const).div_const 3)
    · exact (measurable_const.mul (D.Z.measurable_value.sub measurable_const)).div_const δ
  · have he : F.chi i j=(fun _:E (n+2)=>(0:ℝ)):=by funext x;simp only [chi,dite_eq_right hi]
    rw [he];exact measurable_const

end ActualSpatialCutoffFamily
end YauGap.Sampling
