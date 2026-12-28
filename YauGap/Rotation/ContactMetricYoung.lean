module
public import YauGap.Rotation.ContactChartLipschitz

/-! Intrinsic quadratic energy and the exact Young absorption for the
Lipschitz weighted-distance cutoff. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix Pointwise
namespace YauGap.Rotation
variable {n:ℕ}

def realMetricPair (A:Matrix (Fin n) (Fin n) ℝ) (p q:Fin n→ℝ) : ℝ :=
  ∑ i,∑ j,A i j*p i*q j

theorem realMetricPair_nonneg {A:Matrix (Fin n) (Fin n) ℝ} (hA:A.PosDef) (p:Fin n→ℝ) :
    0≤realMetricPair A p p := by
  have H:=hA.posSemidef.dotProduct_mulVec_nonneg p
  unfold realMetricPair
  convert H using 1
  simp only [star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem realMetricPair_symm {A:Matrix (Fin n) (Fin n) ℝ} (hA:Aᵀ=A) (p q:Fin n→ℝ) :
    realMetricPair A p q=realMetricPair A q p := by
  unfold realMetricPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have H:A j i=A i j:=congrFun (congrFun hA i) j
  rw [H]
  ring

theorem realMetricPair_square (A:Matrix (Fin n) (Fin n) ℝ) (p q:Fin n→ℝ) (s:ℝ)
    (hA:Aᵀ=A) :
    realMetricPair A (fun i=>s*q i-p i) (fun i=>s*q i-p i)=
      s^2*realMetricPair A q q-2*s*realMetricPair A p q+realMetricPair A p p := by
  have he:(realMetricPair A (fun i=>s*q i-p i) (fun i=>s*q i-p i))=
      s^2*realMetricPair A q q-s*realMetricPair A p q-s*realMetricPair A q p+realMetricPair A p p := by
    unfold realMetricPair
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,realMetricPair_symm hA q p]
  ring

theorem realMetricPair_young {A:Matrix (Fin n) (Fin n) ℝ} (hA:A.PosDef)
    (p q:Fin n→ℝ) (t:ℝ) {c:ℝ} (hc:0<c) :
    2*t*realMetricPair A p q≤c/2*t^2*realMetricPair A q q+2/c*realMetricPair A p p := by
  have hsym:Aᵀ=A:=by
    ext i j
    simpa only [Matrix.conjTranspose_apply,Matrix.transpose_apply,star_trivial] using
      (congrFun (congrFun hA.isHermitian.eq i) j)
  have H:=realMetricPair_nonneg hA (fun i=>(c*t/2)*q i-p i)
  rw [realMetricPair_square A p q (c*t/2) hsym] at H
  have HH:=mul_nonneg (show 0≤2/c by positivity) H
  have H₁:2/c*((c*t/2)^2*realMetricPair A q q-2*(c*t/2)*realMetricPair A p q+
      realMetricPair A p p)=c/2*t^2*realMetricPair A q q+2/c*realMetricPair A p p-2*t*realMetricPair A p q:=by
    field_simp [hc.ne']
    <;> ring
  rw [H₁] at HH
  linarith only [HH]

variable {M':Set (E (n+2))} {O:Set (E n)} {X:E n→E (n+2)} {x:E n}
 {η u:E n→ℝ}

theorem chartEnergy_density_pair (f:E n→ℝ) (x:E n) :
    realMetricPair (chartMetricDensity X x) (coordD f x) (coordD f x)=
      Area.jacobian X x*Contacts.contactGradientSq X x f := by
  unfold realMetricPair chartMetricDensity Contacts.contactGradientSq coordD
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem chartFlux_pair (f g:E n→ℝ) (x:E n) :
    metricFlux (chartMetricDensity X) f g x=
      realMetricPair (chartMetricDensity X x) (coordD f x) (coordD g x) := by
  unfold metricFlux realMetricPair
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem chartFlux_square_pair (hη:DifferentiableAt ℝ η x) :
    metricFlux (chartMetricDensity X) (fun z=>η z^2) u x=
      2*η x*realMetricPair (chartMetricDensity X x) (coordD η x) (coordD u x) := by
  rw [chartFlux_pair]
  have H:coordD (fun z=>η z^2) x=fun i=>2*η x*coordD η x i:=by
    funext i
    unfold coordD
    rw [show (fun z=>η z^2)=η*η by funext z;simp [pow_two],fderiv_mul hη hη]
    simp [smul_eq_mul]
    ring
  rw [H]
  unfold realMetricPair
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem chartFlux_square_young (hX:Patch M' O X) (hx:x∈O)
    (hη:DifferentiableAt ℝ η x) {c:ℝ} (hc:0<c) :
    metricFlux (chartMetricDensity X) (fun z=>η z^2) u x≤
      c/2*(η x^2*Area.jacobian X x*Contacts.contactGradientSq X x u)+
      2/c*(Area.jacobian X x*Contacts.contactGradientSq X x η) := by
  rw [chartFlux_square_pair hη]
  have H:=realMetricPair_young (chartMetricDensity_posDef hX hx) (coordD η x) (coordD u x) (η x) hc
  simp_rw [chartEnergy_density_pair] at H
  linarith only [H]

end YauGap.Rotation
