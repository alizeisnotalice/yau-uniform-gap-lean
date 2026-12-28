module

public import YauGap.Normalization.ScalarSard
public import YauGap.Limit.LowRegionRetain

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Normalization

/-- Quantitative regular threshold selection using genuine scalar Sard
and disjoint lower strips. The width is fixed before any of the surfaces,
using only the prescribed band mass. -/
theorem exists_uniform_regular_threshold {Q ε₀ a b:ℝ}(hQ:0≤Q)(hε₀:0<ε₀)(hab:a<b):
    ∃ε:ℝ,0<ε ∧ ε<b-a ∧ ∀{n:ℕ}{M:Set (E (n+2))}(hM:Hypersurface M)
      (μ:Measure (E (n+2)))[IsFiniteMeasure μ]{f:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f),
      μ.real {x|f x∈Icc a b}≤Q →
      ∃t∈Ioo a b,(∀x∈M,f x=t→surfaceGradient M f x≠0) ∧
        a≤t-ε ∧ μ.real {x|f x∈Ioo (t-ε) t}<ε₀:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (Q/ε₀+1)
  have hN1:1<(N:ℝ):=lt_of_le_of_lt (by linarith[div_nonneg hQ hε₀.le]) hN
  let ε:=(b-a)/(2*(N:ℝ))
  have hε:0<ε:=div_pos (sub_pos.mpr hab) (by positivity)
  have hEq:2*(N:ℝ)*ε=b-a:=by dsimp[ε];field_simp
  have hε2:ε<b-a:=by nlinarith[mul_pos (show 0<2*(N:ℝ)-1 by linarith) hε]
  refine ⟨ε,hε,hε2,?_⟩
  intro n M hM μ hμ f hf hMass
  let L (j:Fin N):ℝ:=a+2*(j:ℕ)*ε
  have ht (j:Fin N):∃t∈Ioo (L j+ε) (L j+2*ε),∀x∈M,f x=t→surfaceGradient M f x≠0:=
    exists_hypersurface_regular_value hM hf (by linarith)
  choose t hBand hReg using ht
  let S (j:Fin N):Set (E (n+2)):={x|f x∈Ioo (t j-ε) (t j)}
  have hSm:∀j,MeasurableSet (S j):=fun _=>isOpen_Ioo.measurableSet.preimage hf.continuous.measurable
  have hJ (j:Fin N): (j.val:ℝ)<N:=by exact_mod_cast j.isLt
  have hLo (j:Fin N):a≤L j:=le_add_of_nonneg_right (by positivity)
  have hHi (j:Fin N):L j+2*ε≤b:=by
    have h':(j.val:ℝ)+1≤N:=by exact_mod_cast j.isLt
    dsimp[L]
    nlinarith[mul_nonneg (sub_nonneg.mpr h') hε.le]
  have hDisj:Pairwise (Disjoint on S):=by
    intro j k hjk
    wlog hj:j.val<k.val generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (le_of_not_gt hj) (fun h=>hjk (Fin.ext h.symm)))).symm
    have hI:(j.val:ℝ)+1≤k.val:=by exact_mod_cast hj
    apply disjoint_left.mpr
    intro x hx hy
    have h1:(f x)<t j:=hx.2
    have h2:t k-ε<f x:=hy.1
    have hL:L j+2*ε≤L k:=by
      dsimp[L];nlinarith[mul_nonneg (sub_nonneg.mpr hI) hε.le]
    linarith[(hBand j).2,(hBand k).1]
  have hSub:(⋃j,S j)⊆{x|f x∈Icc a b}:=by
    intro x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp hx
    exact ⟨by linarith[hLo j,(hBand j).1,hj.1],by linarith[hHi j,(hBand j).2,hj.2]⟩
  have hSum:∑ j:Fin N, μ.real (S j)≤Q:=by
    have hU:μ.real (⋃j,S j)=∑ j:Fin N,μ.real (S j):=measureReal_iUnion_fintype hDisj hSm
    rw[←hU]
    exact (measureReal_mono hSub (measure_ne_top _ _)).trans hMass
  have he:∃j,μ.real (S j)<ε₀:=by
    by_contra h
    push_neg at h
    have hLower:(N:ℝ)*ε₀≤∑ j:Fin N,μ.real (S j):=by
      simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>h j))
    have hN':Q < (N:ℝ)*ε₀:=by
      have hj:= (div_lt_iff₀ hε₀).mp (show Q/ε₀<(N:ℝ) by linarith)
      exact hj
    linarith
  obtain ⟨j,hj⟩:=he
  exact ⟨t j,⟨by linarith[hLo j,(hBand j).1],(hBand j).2.trans_le (hHi j)⟩,
    hReg j,by linarith[hLo j,(hBand j).1],hj⟩

end YauGap.Limit
