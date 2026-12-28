module
public import YauGap.Hodge.ActualProductTestWedgeFrameFixed

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:2≤n}
variable (T:ActualSelectedSamplingFrame P hn)
variable {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}{a:RoundSphere n}{ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}{w:LocalAmbient n}
variable (D:ActualSelectedSamplingKernelData T μ ν w)

/-- The actual five normal wedge bounds, using the same selected
physical frame and local patch packet: regular fields retain the
compensated density factors, while log D uses its true whole-scale
projected estimate. -/
theorem actualProduct_frame_normal_fixed
    (b:ℝ)(hb:0<b)(hbb:b≤D.b₀)(J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
    (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
    (hSq:∀u,∑m∈J,φ m u^2≤1)
    (i:ℕ)(hi:T.G.N ≤ i) {ρ τ C₁:ℝ}
    (FP:ActualProductWedgePatches (projectorVariable_frameContact T) i hi ρ τ C₁)
    (hρ:0<ρ)(hC₁:0≤C₁)(hbρ:b≤ρ)
    (A C₂ Wreg Wdist:ℝ)(hC₂:0≤C₂)(hWreg:0≤Wreg)(hWdist:0≤Wdist)
    (hRow:∀j∈T.F.I i,∀z:V,∀h:ℝ,0<h→h≤b*T.F.r i j→
      let Q:=P.filtered (show 0<n by omega)
      ((surfaceMeasure (Q.M i)).restrict (support (T.F.chi i j))) (ball z h)
       ≤ENNReal.ofReal ((C₂*Q.σ i/Q.κ i/T.F.r i j)*h^n))
    (hReg:∀l:Fin 5,l≠3→∀d:ℕ,
      let Q:=P.filtered (show 0<n by omega)
      (∑j∈T.F.I i,∑x∈FP.centers j,ENNReal.ofReal (FP.density j x)*rootWedgeProjectedEnergy n
        (rootWedgePhysicalSource (Q.M i) (actualProductWedgePatchSource (projectorVariable_frameContact T) ρ i j x))
        (rootWedgePhysicalOutput (n:=n) univ) (rootWedgeDyadicRadius (b*T.F.r i j) d)
        (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
        (fun y:S=>actualProductWedgePatchVector (projectorVariable_frameContact T) ρ A i hi j x l y))≤ENNReal.ofReal (Wreg/Q.κ i))
    (hDist:∀d:ℕ,
      let Q:=P.filtered (show 0<n by omega)
      (∑j∈T.F.I i,rootWedgeProjectedEnergy n
        (rootWedgePhysicalSource (Q.M i) (support (T.F.chi i j)))
        (rootWedgePhysicalOutput (n:=n) univ) (rootWedgeDyadicRadius (b*T.F.r i j) d)
        (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
        (fun y:S=>actualProductAlphaVector (projectorVariable_frameContact T) A i hi j (3:Fin 5) y))≤ENNReal.ofReal (Wdist/Q.κ i)):
    ∀l:Fin 5,let F:=D.family b hb hbb J φ hφ hSq
      (∑p:F.Index i,∫⁻x,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (F.Q.M i) (F.Q.c i) (sphericalRadialAreaRatio V n) (b*T.F.r i p.1)
          (shortHaarKernel μ ν w (b*T.F.r i p.1)) (F.charge i p) x)
        (actualProductAlphaVector (projectorVariable_frameContact T) A i hi p.1 l x))∂sphereVolume n)
        ≤ENNReal.ofReal ((12*(D.C*2^n)^2*b*(2^n*C₁*Wreg+C₂*Wdist))*F.Q.σ i/(F.Q.κ i)^2):=by
  intro l F
  let Q:=F.Q
  let T':=projectorVariable_frameContact T
  let g(j:ℤ)(m:↥J)(x:V):ℝ:=T.F.chi i j x*φ m (Q.f i x)
  let weight0:ℝ:=sphericalRadialAreaRatio V n
  let k(j:ℤ):ℝ→ℝ:=shortHaarKernel μ ν w (b*T.F.r i j)
  have hκ:0<Q.κ i:=P.hκ i
  have hσ:0<Q.σ i:=P.hσ i
  have hDC:0≤D.C:=D.Cpos.le
  have hg(j:ℤ)(m:↥J):Measurable (g j m):=(T.F.chi_measurable i j T.Lcpos).mul ((hφ m m.property).1.continuous.measurable.comp (Q.hf i).continuous.measurable)
  have hSupp(j:ℤ)(hj:j∈T.F.I i)(m:↥J)(y:V)(hy:y∈Q.M i)(h0:T.F.chi i j y=0):g j m y=0:=by simp[g,h0]
  have hList(j:ℤ)(hj:j∈T.F.I i)(y:V)(hy:y∈Q.M i):∑m:↥J,(g j m y)^2≤(1:ℝ)^2:=by
    simp only[g,mul_pow,←Finset.mul_sum,one_pow]
    have hSq':∑m:↥J,(φ m (Q.f i y))^2≤1:=by
      rw[Finset.sum_coe_sort J (fun m:ℝ=>(φ m (Q.f i y))^2)]
      exact hSq _
    exact (mul_le_of_le_one_right (sq_nonneg _) hSq').trans (pow_le_one₀ (T.F.chi_range i j y).1 (T.F.chi_range i j y).2)
  have hw(j:ℤ)(hj:j∈T.F.I i):0<weight0:=sphericalRadialAreaRatio_pos n
  have htπ(j:ℤ)(hj:j∈T.F.I i):b*T.F.r i j≤Real.pi/2:=(F.kernel i j hj).t_pi
  have hI(j:ℤ)(hj:j∈T.F.I i):IntegrableOn (fun u=>k j u*(weight0*Real.sin u^n)) (Icc 0 (b*T.F.r i j)):=(F.kernel i j hj).radial_integrable
  have hDeriv(j:ℤ)(hj:j∈T.F.I i)(u:ℝ)(hu:u∈Ioo 0 (b*T.F.r i j)):
      |deriv (radialCompactGreen n weight0 (b*T.F.r i j) (k j)) u|≤D.C*edgeWeight n (u/(b*T.F.r i j))/u^n:=(F.kernel i j hj).deriv u hu
  let E(j:ℤ)(m:↥J):ℝ≥0∞:=∫⁻x,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (Q.M i) (Q.c i) weight0 (b*T.F.r i j) (k j) (g j m) x)
        (actualProductAlphaVector T' A i hi j l x))∂sphereVolume n
  have he:(∑p:F.Index i,∫⁻x,ENNReal.ofReal (rootWedgeSquared
        (wedgeActualNormal (F.Q.M i) (F.Q.c i) (sphericalRadialAreaRatio V n) (b*T.F.r i p.1)
          (shortHaarKernel μ ν w (b*T.F.r i p.1)) (F.charge i p) x)
        (actualProductAlphaVector T' A i hi p.1 l x))∂sphereVolume n)=∑j∈T.F.I i,∑m:↥J,E j m:=by
    change ∑p:↥(T.F.I i)×↥J,E p.1.val p.2=_
    rw[Fintype.sum_prod_type,Finset.sum_coe_sort (T.F.I i) (fun j:ℤ=>∑m:↥J,E j m)]
  rw[he]
  by_cases hl:l=3
  · subst l
    have h:=actualProduct_wedge_global_normal T' T.Lcpos i hi A (3:Fin 5) g hg hSupp 1 zero_le_one hList
      (fun _=>weight0) b D.C C₂ hb hDC hC₂ hw htπ k hI hDeriv hRow (ENNReal.ofReal (Wdist/Q.κ i)) hDist
    refine h.trans ?_
    change 12*(ENNReal.ofReal ((D.C*2^n)^2*(1:ℝ)^2*(C₂*Q.σ i/Q.κ i)*b)*ENNReal.ofReal (Wdist/Q.κ i))≤
      ENNReal.ofReal (12*(D.C*2^n)^2*b*(2^n*C₁*Wreg+C₂*Wdist)*Q.σ i/(Q.κ i)^2)
    have hNonneg:0≤(D.C*2^n)^2*(1:ℝ)^2*(C₂*Q.σ i/Q.κ i)*b:=by positivity
    rw[←ENNReal.ofReal_mul hNonneg,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    change 12*((D.C*2^n)^2*1^2*(C₂*Q.σ i/Q.κ i)*b*(Wdist/Q.κ i))≤
      12*(D.C*2^n)^2*b*(2^n*C₁*Wreg+C₂*Wdist)*Q.σ i/(Q.κ i)^2
    have hMul:0≤12*(D.C*2^n)^2*b*(2^n*C₁*Wreg)*Q.σ i/(Q.κ i)^2:=by positivity
    have hEq:12*((D.C*2^n)^2*1^2*(C₂*Q.σ i/Q.κ i)*b*(Wdist/Q.κ i))
      =12*(D.C*2^n)^2*b*(C₂*Wdist)*Q.σ i/(Q.κ i)^2:=by ring
    rw[hEq]
    linarith only[hMul,show 12*(D.C*2^n)^2*b*(2^n*C₁*Wreg+C₂*Wdist)*Q.σ i/(Q.κ i)^2=
      12*(D.C*2^n)^2*b*(2^n*C₁*Wreg)*Q.σ i/(Q.κ i)^2+12*(D.C*2^n)^2*b*(C₂*Wdist)*Q.σ i/(Q.κ i)^2 by ring]
  · have h:=actualProduct_wedge_patch_grouped_normal FP hρ hC₁ T.Lcpos A l g hg hSupp 1 zero_le_one hList
      (fun _=>weight0) b D.C hb hbρ hDC hw htπ k hI hDeriv (ENNReal.ofReal (Wreg/Q.κ i)) (hReg l hl)
    refine h.trans ?_
    change 12*(ENNReal.ofReal ((D.C*2^n)^2*(1:ℝ)^2*(2^n*C₁*Q.σ i/Q.κ i)*b)*ENNReal.ofReal (Wreg/Q.κ i))≤
      ENNReal.ofReal (12*(D.C*2^n)^2*b*(2^n*C₁*Wreg+C₂*Wdist)*Q.σ i/(Q.κ i)^2)
    have hNonneg:0≤(D.C*2^n)^2*(1:ℝ)^2*(2^n*C₁*Q.σ i/Q.κ i)*b:=by positivity
    rw[←ENNReal.ofReal_mul hNonneg,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    change 12*((D.C*2^n)^2*1^2*(2^n*C₁*Q.σ i/Q.κ i)*b*(Wreg/Q.κ i))≤
      12*(D.C*2^n)^2*b*(2^n*C₁*Wreg+C₂*Wdist)*Q.σ i/(Q.κ i)^2
    have hMul:0≤12*(D.C*2^n)^2*b*(C₂*Wdist)*Q.σ i/(Q.κ i)^2:=by positivity
    have hEq:12*((D.C*2^n)^2*1^2*(2^n*C₁*Q.σ i/Q.κ i)*b*(Wreg/Q.κ i))
      =12*(D.C*2^n)^2*b*(2^n*C₁*Wreg)*Q.σ i/(Q.κ i)^2:=by ring
    rw[hEq]
    linarith only[hMul,show 12*(D.C*2^n)^2*b*(2^n*C₁*Wreg+C₂*Wdist)*Q.σ i/(Q.κ i)^2=
      12*(D.C*2^n)^2*b*(2^n*C₁*Wreg)*Q.σ i/(Q.κ i)^2+12*(D.C*2^n)^2*b*(C₂*Wdist)*Q.σ i/(Q.κ i)^2 by ring]

end YauGap.Hodge
