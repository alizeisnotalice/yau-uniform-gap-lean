module

public import YauGap.Limit.LowRegionRetain
public import YauGap.Harmonic.Variational
public import YauGap.Resolvent.Closability

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function ContinuousLinearMap
namespace YauGap.Limit
open Resolvent Harmonic Regularity

variable {n:ℕ}{M:Set (E (n+2))}

/-- The actual smooth Sobolev test pairs whose support on the hypersurface
is contained in the designated open sublevel domain. -/
def supportedSmoothGraph (hM:Hypersurface M)(O:Set (E (n+2))):Submodule ℝ (PairL2 M) where
  carrier:={p|∃(f:E (n+2)→ℝ)(hf:ContDiff ℝ ∞ f),tsupport f∩M⊆O ∧ p=smoothPair hM f hf}
  zero_mem':=by
    refine ⟨fun _=>0,contDiff_const,by simp,?_⟩
    have h:=smoothPair_mul hM (f:=fun _=>0) contDiff_const 0
    simpa only[zero_mul,zero_smul] using h.symm
  add_mem':=by
    rintro _ _ ⟨f,hf,hs,rfl⟩ ⟨g,hg,ht,rfl⟩
    refine ⟨_,hf.add hg,?_,(smoothPair_add hM hf hg).symm⟩
    intro x hx
    have h:tsupport (fun y=>f y+g y)⊆tsupport f∪tsupport g:=by
      unfold tsupport
      rw[←closure_union]
      apply closure_mono
      exact Function.support_add _ _
    exact (h hx.1).elim (fun he=>hs ⟨he,hx.2⟩) (fun he=>ht ⟨he,hx.2⟩)
  smul_mem':=by
    rintro r _ ⟨f,hf,hs,rfl⟩
    refine ⟨_,contDiff_const.mul hf,?_,(smoothPair_mul hM hf r).symm⟩
    intro x hx
    exact hs ⟨tsupport_mul_subset_right hx.1,hx.2⟩

def supportedGraph (hM:Hypersurface M)(O:Set (E (n+2))):Submodule ℝ (PairL2 M):=
  (supportedSmoothGraph hM O).topologicalClosure

instance supportedGraph_complete (hM:Hypersurface M)(O:Set (E (n+2))):
    CompleteSpace (supportedGraph hM O):=
  (supportedSmoothGraph hM O).isClosed_topologicalClosure.isComplete.completeSpace_coe

theorem supportedGraph_to_graphClosure (hM:Hypersurface M)(O:Set (E (n+2))):
    supportedGraph hM O≤graphClosure hM:=by
  apply closure_mono
  rintro p ⟨f,hf,_,he⟩
  exact ⟨f,hf,he⟩

def supportedGraphVector (hM:Hypersurface M){O:Set (E (n+2))}
    (f:E (n+2)→ℝ)(hf:ContDiff ℝ ∞ f)(hs:tsupport f∩M⊆O):supportedGraph hM O:=
  ⟨smoothPair hM f hf,(supportedSmoothGraph hM O).le_topologicalClosure ⟨f,hf,hs,rfl⟩⟩

/-- The exact supported approximants, retaining their two actual L² slots. -/
theorem supportedGraph_approximation (hM:Hypersurface M)(O:Set (E (n+2)))
    (p:supportedGraph hM O):
    ∃(f:ℕ→E (n+2)→ℝ)(hf:∀j,ContDiff ℝ ∞ (f j)),
      (∀j,tsupport (f j)∩M⊆O) ∧
      Tendsto (fun j=>surfaceL2 hM (f j) (hf j).continuous) atTop (𝓝 p.val.fst) ∧
      Tendsto (fun j=>surfaceGradientL2 hM (f j) ((hf j).of_le (by simp))) atTop (𝓝 p.val.snd):=by
  have hp:p.val∈closure (supportedSmoothGraph hM O:Set (PairL2 M)):=p.property
  obtain ⟨q,hq,ht⟩:=mem_closure_iff_seq_limit.mp hp
  change ∀j,∃(f:E (n+2)→ℝ)(hf:ContDiff ℝ ∞ f),tsupport f∩M⊆O∧q j=smoothPair hM f hf at hq
  choose f hf hSup hEq using hq
  have hT:Tendsto (fun j=>smoothPair hM (f j) (hf j)) atTop (𝓝 p.val):=ht.congr hEq
  exact ⟨f,hf,hSup,((fstL M).continuous.tendsto _).comp hT,
    ((WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).continuous.tendsto _).comp hT⟩

/-- The scalar slot is zero area-a.e. off the open part of the actual
surface. The conclusion follows from actual L² approximation by supported
smooth functions, not merely an assertion about an abstract Sobolev space. -/
theorem supportedGraph_fst_zero (hM:Hypersurface M)(O:Set (E (n+2)))
    (p:supportedGraph hM O):∀ᵐ x∂surfaceMeasure M,x∉O→p.val.fst x=0:=by
  obtain ⟨f,hf,hSup,hT,_⟩:=supportedGraph_approximation hM O p
  obtain ⟨k,hk,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have hE:∀ᵐ x∂surfaceMeasure M,∀j,surfaceL2 hM (f j) (hf j).continuous x=f j x:=
    ae_all_iff.mpr (fun j=>surfaceL2_ae hM _ (hf j).continuous)
  filter_upwards[hAE,hE,ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx he hm ho
  have hZero (j:ℕ):surfaceL2 hM (f (k j)) (hf (k j)).continuous x=0:=by
    rw[he]
    by_contra hn
    exact ho (hSup (k j) ⟨subset_tsupport _ hn,hm⟩)
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun j=>(hZero j).symm)

end YauGap.Limit
