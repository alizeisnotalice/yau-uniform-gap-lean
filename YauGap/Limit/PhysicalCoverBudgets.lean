module

public import YauGap.Limit.PhysicalDensityGeometry
public import YauGap.Sampling.Oscillation

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators Classical
open Filter MeasureTheory Metric Set Finset
namespace YauGap.Limit
open Harmonic Sampling

variable {n:ℕ}

/-- The finite fivefold covering and twentyfold overlap, with true
induced-area critical radii and actual measure upper bounds. -/
theorem exists_physicalDensity_cover {M:Set (E (n+2))}(hM:Hypersurface M)
    (hn:0<n)(κ:ℝ){σ δ θ:ℝ}(hσ:0<σ)(hδ:0<δ)(hδ₁:δ≤1)(hθ:0<θ)(hθsmall:20*θ≤1/4)
    (U:Set (E (n+2)))(hU:U⊆unitSphere n):
    let d:=physicalDensityRadius M κ σ δ
    ∃s:Finset (E (n+2)), (s:Set (E (n+2)))⊆U ∧
      (s:Set (E (n+2))).PairwiseDisjoint (fun x=>ball x (θ*d x)) ∧
      U⊆⋃x∈s,ball x (5*θ*d x) ∧
      (∀x∈s,0<d x∧d x≤δ) ∧
      (∀y∈unitSphere n, ∑ x∈s,(ball x (20*θ*d x)).indicator (fun _=>(1:ℝ)) y
        ≤(21*(physicalRadiusConstant n)^4)^(n+2)) ∧
      (∀x∈s,(ENNReal.ofReal κ • surfaceMeasure M) (closedBall x (15*θ*d x))≤
        ENNReal.ofReal (σ*d x^(n-1))) :=by
  classical
  let d:=physicalDensityRadius M κ σ δ
  obtain ⟨a,ha,hBounds⟩:=physicalDensityRadius_positive hM hn κ hσ hδ hδ₁
  have hR (x:E (n+2))(hx:x∈U):θ*a≤θ*d x∧θ*d x≤θ*δ:=
    ⟨mul_le_mul_of_nonneg_left (hBounds x (hU hx)).1 hθ.le,
      mul_le_mul_of_nonneg_left (hBounds x (hU hx)).2 hθ.le⟩
  obtain ⟨s,hs,hDisj,hCover⟩:=exists_finite_disjoint_fivefold_cover
    (isCompact_unitSphere n) hU (fun x=>θ*d x) (mul_pos hθ ha) hR
  have hD (x:E (n+2))(hx:x∈s):0<d x∧d x≤δ:=
    ⟨ha.trans_le (hBounds x (hU (hs hx))).1,(hBounds x (hU (hs hx))).2⟩
  refine ⟨s,hs,hDisj,?_,hD,?_,?_⟩
  · simpa only[mul_assoc] using hCover
  · intro y hy
    let K:=physicalRadiusConstant n
    have hK:=physicalRadiusConstant_ge_one n
    have hComp (x:E (n+2))(hx:x∈s)(z:E (n+2))(hz:z∈s)
        (hxy:y∈ball x (20*(θ*d x)))(hzy:y∈ball z (20*(θ*d z))):
        θ*d x ≤ K^2*(θ*d z):=by
      have hxDist:dist y x≤d x/4:=by
        refine (mem_ball.mp hxy).le.trans ?_
        calc
          20*(θ*d x)=(20*θ)*d x:=by ring
          _≤(1/4)*d x:=mul_le_mul_of_nonneg_right hθsmall (hD x hx).1.le
          _=d x/4:=by ring
      have hzDist:dist y z≤d z/4:=by
        refine (mem_ball.mp hzy).le.trans ?_
        calc
          20*(θ*d z)=(20*θ)*d z:=by ring
          _≤(1/4)*d z:=mul_le_mul_of_nonneg_right hθsmall (hD z hz).1.le
          _=d z/4:=by ring
      have hxy':d x/K≤d y:=
        (physicalDensityRadius_near hM hn κ hσ hδ hδ₁ (hU (hs hx)) hy hxDist).1
      have hzy':d y≤K*d z:=
        (physicalDensityRadius_near hM hn κ hσ hδ hδ₁ (hU (hs hz)) hy hzDist).2
      have hKpos:0<K:=zero_lt_one.trans_le hK
      have hxx: d x ≤ d y*K:=(div_le_iff₀ hKpos).1 hxy'
      calc
        θ*d x≤θ*(d y*K):=mul_le_mul_of_nonneg_left hxx hθ.le
        _≤θ*((K*d z)*K):=mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hzy' hKpos.le) hθ.le
        _=K^2*(θ*d z):=by ring
    have hCount:=physical_twentyfold_overlap s (fun x=>θ*d x)
      (fun x hx=>mul_pos hθ (hD x hx).1) hDisj
      (K:=K^2) (one_le_pow₀ hK) y hComp
    have hId:(∑ x∈s,(ball x (20*θ*d x)).indicator (fun _=>(1:ℝ)) y)=
        (∑ x∈s,if y∈ball x (20*(θ*d x)) then (1:ℝ) else 0):=by
      apply sum_congr rfl
      intro x hx
      rw [mul_assoc]
      simp only[indicator_apply]
    rw[hId,←sum_filter, sum_const,nsmul_eq_mul,mul_one]
    rw [←pow_mul] at hCount
    exact hCount
  · intro x hx
    apply physicalDensity_small_mass hM κ hσ hδ (mul_pos (mul_pos (by norm_num) hθ) (hD x hx).1)
    have hsmall:15*θ<1:=by linarith
    exact (mul_lt_mul_of_pos_right hsmall (hD x hx).1).trans_le (by ring_nf; exact le_rfl)

/-- Bounded overlap only on the support of the actual measure suffices.
This avoids imposing radius comparability away from the sphere. -/
theorem sum_setIntegral_le_of_ae_overlap {X I:Type*}[MeasurableSpace X]
    (s:Finset I)(μ:Measure X)(B:I→Set X)(g:X→ℝ)(L:ℝ)
    (hB:∀x∈s,MeasurableSet (B x))(hg:Integrable g μ)
    (hn:∀ᵐ y∂μ,0≤g y)
    (hOverlap:∀ᵐ y∂μ,∑ x∈s,(B x).indicator (fun _=>(1:ℝ)) y≤L):
    ∑ x∈s,∫y in B x,g y∂μ ≤ L*∫y,g y∂μ:=by
  classical
  have hp:∀ᵐ y∂μ,∑ x∈s,(B x).indicator g y≤L*g y:=by
    filter_upwards[hn,hOverlap] with y hy hO
    calc
      _=(∑ x∈s,(B x).indicator (fun _=>(1:ℝ)) y)*g y:=by
        rw[sum_mul]
        apply sum_congr rfl
        intro x hx
        by_cases h:y∈B x <;> simp[h]
      _≤_:=mul_le_mul_of_nonneg_right hO hy
  have hi:∀x∈s,Integrable ((B x).indicator g) μ:=fun x hx=>hg.indicator (hB x hx)
  have H:=integral_mono_ae (integrable_finsetSum s hi) (hg.const_mul L) hp
  rw[integral_finsetSum s hi,integral_const_mul] at H
  exact (sum_congr rfl (fun x hx=>(integral_indicator (hB x hx)).symm)).trans_le H

/-- Exceptional surface masses follow from the identical support-wise
overlap estimate, not from an independently postulated bound. -/
theorem sum_inter_mass_le_of_ae_overlap {X I:Type*}[MeasurableSpace X]
    (s:Finset I)(μ:Measure X)[IsFiniteMeasure μ](B:I→Set X)(A:Set X)(L:ℝ)
    (hB:∀x∈s,MeasurableSet (B x))(hA:MeasurableSet A)
    (hOverlap:∀ᵐ y∂μ,∑ x∈s,(B x).indicator (fun _=>(1:ℝ)) y≤L):
    ∑ x∈s,μ.real (A∩B x)≤L*μ.real A:=by
  have h:=sum_setIntegral_le_of_ae_overlap s μ B (A.indicator (fun _=>(1:ℝ))) L hB
    ((integrable_const (1:ℝ)).indicator hA)
    (Eventually.of_forall (fun y=>indicator_nonneg (fun _ _=>zero_le_one) y)) hOverlap
  rw[integral_indicator hA] at h
  calc
    _=∑ x∈s,∫y in B x,A.indicator (fun _=>(1:ℝ)) y∂μ:=by
      apply sum_congr rfl
      intro x hx
      rw[setIntegral_indicator hA,inter_comm (B x) A]
      simp[integral_const,smul_eq_mul,Measure.real]
    _≤_:=by simpa[integral_const,smul_eq_mul,Measure.real] using h

end YauGap.Limit
