module
public import YauGap.Rotation.ProfileTangentialDualNorm

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Exact powers in the profile dual bound: parameter radius r, σ/r
surface growth, fixed truncation εr and rotation scale br. Only the
constants depend on ε,b and the fixed dimension. -/
theorem profileFarDualTest_scaled_budget {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {weight r ε b D E B σ Vc:ℝ}{k:ℝ→ℝ}(hn:2≤n)
    (hw:0<weight)(hr:0<r)(hr1:r≤1)(hε:0<ε)(hε1:ε≤1)(hb:0<b)(htπ:b*r≤π/2)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)(hσ:0<σ)(hVc:0≤Vc)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 (b*r)))
    (hK:∀ l∈Ioo 0 (b*r),|radialCompactGreen n weight (b*r) k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 (b*r),|deriv (radialCompactGreen n weight (b*r) k) l|≤E/l^n)
    (hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    {Z:V→V}(hZ:ContDiff ℝ 1 Z)
    (hZunit:(∫ x,‖Z x‖^2∂(surfaceMeasure M).restrict P)≤1)
    (hRow:∀ y,((surfaceMeasure M).restrict P) (ball y (b*r))≤ENNReal.ofReal ((σ/r)*(b*r)^n))
    (hCol:∀ x,sphereVolume n (ball x (b*r))≤ENNReal.ofReal (Vc*(b*r)^(n+1))):
    let Y:=profileFarDualTest M P weight (b*r) (ε*r) k Z
    let A₀:=3*D/ε^(n-1)
    let C₀:=(3*(2*B*D+E)+4*D)/ε^n
    let R₀:=Vc*b^(2*n+1)
    (∫ y,‖radialTangentField Y y‖^2∂sphereVolume n)≤(4*A₀^2*R₀)*σ*r^2 ∧
    (∫ y,covariantEnergy Y y∂sphereVolume n)≤((n+2:ℝ)^2*(4*C₀+2*A₀)^2*R₀)*σ:=by
  dsimp only
  let Y:=profileFarDualTest M P weight (b*r) (ε*r) k Z
  let A₀:=3*D/ε^(n-1)
  let C₀:=(3*(2*B*D+E)+4*D)/ε^n
  let R₀:=Vc*b^(2*n+1)
  let A:=3*D/(ε*r)^(n-1)
  let C:=(3*(2*B*D+E)+4*D)/(ε*r)^n
  let R:ℝ:=(σ/r)*Vc*(b*r)^(2*n+1)*(∫ x,‖Z x‖^2∂(surfaceMeasure M).restrict P)
  have hA:A=A₀/r^(n-1):=by dsimp[A,A₀];rw [mul_pow];ring
  have hC:C=C₀/r^n:=by dsimp[C,C₀];rw [mul_pow];ring
  have hRi:R≤R₀*σ*r^(2*n):=by
    have hh: R≤(σ/r)*Vc*(b*r)^(2*n+1)*1:=
      mul_le_mul_of_nonneg_left hZunit (by positivity)
    refine hh.trans_eq ?_
    dsimp[R₀]
    rw [mul_one,mul_pow,show r^(2*n+1)=r^(2*n)*r by rw [pow_succ]]
    field_simp [hr.ne'] <;> ring
  have hδ1:ε*r≤1:=(mul_le_of_le_one_left hr.le hε1).trans hr1
  have hN:=profileFarDualTest_norm_budget hM hP hn hw (mul_pos hb hr) htπ (mul_pos hε hr) hδ1
    hD hE hB (div_nonneg hσ.le hr.le) hVc hI hK hKd hDer hZ hRow hCol
  change (∫ y,‖radialTangentField Y y‖^2∂sphereVolume n)≤4*A^2*R ∧
      (∫ y,covariantEnergy Y y∂sphereVolume n)≤(n+2:ℝ)^2*(4*C+2*A)^2*R at hN
  constructor
  · refine hN.1.trans ((mul_le_mul_of_nonneg_left hRi (by positivity)).trans_eq ?_)
    rw [hA]
    change 4*(A₀/r^(n-1))^2*(R₀*σ*r^(2*n))=4*A₀^2*R₀*σ*r^2
    rw [show r^(2*n)=(r^(n-1))^2*r^2 by
      rw [←pow_mul,←pow_add];congr 1;omega]
    field_simp [hr.ne'] <;> ring
  · have hAct:4*C+2*A≤(4*C₀+2*A₀)/r^n:=by
      rw [hA,hC]
      have h1:A₀/r^(n-1)≤A₀/r^n:=by
        apply div_le_div_of_nonneg_left (by dsimp[A₀];positivity) (pow_pos hr _)
        rw [show r^n=r^(n-1)*r by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤n)]]
        exact mul_le_of_le_one_right (by positivity) hr1
      calc
        _≤4*(C₀/r^n)+2*(A₀/r^n):=add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h1 (by norm_num : 0≤(2:ℝ)))
        _=_:=by ring
    refine hN.2.trans ((mul_le_mul_of_nonneg_left hRi (by positivity)).trans ?_)
    have hBnd:(4*C+2*A)^2≤((4*C₀+2*A₀)/r^n)^2:=
      pow_le_pow_left₀ (by dsimp[A,C];positivity) hAct 2
    have hMult:0≤R₀*σ*r^(2*n):=by dsimp[R₀];positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBnd (by positivity : 0≤(n+2:ℝ)^2)) hMult).trans_eq ?_
    change (n+2:ℝ)^2*((4*C₀+2*A₀)/r^n)^2*(R₀*σ*r^(2*n))=
       (n+2:ℝ)^2*(4*C₀+2*A₀)^2*R₀*σ
    rw [show r^(2*n)=(r^n)^2 by rw [←pow_mul];congr 1;omega]
    field_simp [hr.ne'] <;> ring

end YauGap.Rotation
