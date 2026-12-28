module

public import YauGap.Limit.SupportedHelmholtzChart
public import YauGap.Resolvent.WeakMinimum

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Resolvent YauGap.Normal

variable {n:ℕ}{M:Set (E (n+2))}

/-- Turn the actual supported variational minimizer into the genuine
homogeneous Helmholtz equation for v−1, with smooth boundary lift −1.
The right hand side is tested only on actual supported functions. -/
theorem supported_minimizer_helmholtz (hM:Hypersurface M)
    {O:Set (E (n+2))}(hO:IsOpen O){Λ:ℝ}(p:supportedGraph hM O)
    (hMin:∀q:supportedGraph hM O,
        Λ*⟪p.val.fst,q.val.fst⟫_ℝ+⟪p.val.snd,q.val.snd⟫_ℝ=
          Λ*⟪surfaceIndicator hM O hO.measurableSet,q.val.fst⟫_ℝ):
    ∃w:WeakHelmholtzDirichlet (-Λ) hM O (fun _=> -1),
    w.u=p.val.fst-surfaceOneL2 hM∧w.v=p.val.snd:=by
  obtain ⟨f,hf,hs,hU,hV⟩:=supportedGraph_approximation hM O p
  let g (j:ℕ)(x:E (n+2)):=f j x-1
  have hg:∀j,ContDiff ℝ ∞ (g j):=fun j=>(hf j).sub contDiff_const
  have hgs:∀j,tsupport (fun x=>g j x-(-1))∩M⊆O:=by
    intro j
    have hEq:(fun x=>g j x-(-1))=f j:=by funext x;dsimp[g];ring
    rw[hEq]
    exact hs j
  have hu:Tendsto (fun j=>surfaceL2 hM (g j) (hg j).continuous) atTop
      (𝓝 (p.val.fst-surfaceOneL2 hM)):=by
    apply (hU.sub tendsto_const_nhds).congr
    intro j
    exact (surfaceL2_sub hM (hf j).continuous continuous_const).symm
  have hv:Tendsto (fun j=>surfaceGradientL2 hM (g j) ((hg j).of_le (by simp))) atTop
      (𝓝 p.val.snd):=by
    apply hV.congr
    intro j
    rw[surfaceGradientL2_sub hM ((hf j).of_le (by simp)) contDiff_const,surfaceGradientL2_one_eq_zero,sub_zero]
  refine ⟨⟨hO,contDiff_const,g,hg,hgs,_,p.val.snd,hu,hv,?_⟩,rfl,rfl⟩
  intro z hz hzo
  let q:=supportedGraphVector hM z hz (inter_subset_left.trans hzo)
  have hE:=hMin q
  change Λ*⟪p.val.fst,surfaceL2 hM z hz.continuous⟫_ℝ+
    ⟪p.val.snd,surfaceGradientL2 hM z (hz.of_le (by simp))⟫_ℝ=
    Λ*⟪surfaceIndicator hM O hO.measurableSet,surfaceL2 hM z hz.continuous⟫_ℝ at hE
  have hId:⟪surfaceIndicator hM O hO.measurableSet,surfaceL2 hM z hz.continuous⟫_ℝ=
      ⟪surfaceOneL2 hM,surfaceL2 hM z hz.continuous⟫_ℝ:=by
    rw[L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards[surfaceIndicator_ae hM hO.measurableSet,
      surfaceL2_ae hM (fun _=>1) continuous_const,surfaceL2_ae hM z hz.continuous] with x hx h1 hz'
    change surfaceOneL2 hM x=(1:ℝ) at h1
    rw[hx,h1,hz']
    by_cases h:x∈O
    · rw[indicator_of_mem h]
    · rw[indicator_of_notMem h,show z x=0 from image_eq_zero_of_notMem_tsupport
        (fun H=>h (hzo H)),inner_zero_right,inner_zero_right]
  rw[hId] at hE
  rw[inner_sub_left]
  linarith

end YauGap.Limit
