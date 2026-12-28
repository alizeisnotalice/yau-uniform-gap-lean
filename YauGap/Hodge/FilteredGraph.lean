module

public import YauGap.Hodge.NormalPenalty
public import YauGap.Normal.Filter
public import YauGap.Normal.FullSmooth

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Set
open YauGap.Resolvent YauGap.Normal

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (E (n+2))}

/-- Center only the scalar coordinate of the intrinsic H¹ graph. -/
def centeredPair (hM : Hypersurface M) (p : PairL2 M) : PairL2 M :=
  WithLp.toLp 2 (((centered hM).orthogonalProjectionOnto p.fst).val,p.snd)

theorem continuous_centeredPair (hM : Hypersurface M) : Continuous (centeredPair hM) := by
  have hF : Continuous (fun p : PairL2 M => ((centered hM).orthogonalProjectionOnto p.fst).val) :=
    continuous_subtype_val.comp ((centered hM).orthogonalProjectionOnto.continuous.comp (WithLp.fstL 2 ℝ _ _).continuous)
  have hS : Continuous (fun p : PairL2 M => p.snd) := (WithLp.sndL 2 ℝ _ _).continuous
  exact (WithLp.prod_continuous_toLp 2 (ScalarL2 M) (VectorL2 M)).comp (hF.prodMk hS)

/-- The center of a smooth graph vector remains in the actual centered
smooth graph, with unchanged intrinsic gradient. -/
theorem centeredPair_mem_testSpace (hM : Hypersurface M) {p : PairL2 M}
    (hp : p ∈ smoothGraph hM) : centeredPair hM p ∈ testSpace hM := by
  obtain ⟨f,hf,rfl⟩ := hp
  let z := (centered hM).orthogonalProjectionOnto (surfaceL2 hM f hf.continuous)
  obtain ⟨c,hc⟩ := remove_constant hM (surfaceL2 hM f hf.continuous)
  have he : surfaceL2 hM (fun q => f q-c) (hf.sub contDiff_const).continuous = z.val := by
    rw [surfaceL2_sub hM hf.continuous (continuous_const (y := c)),const_surfaceL2 hM]
    exact sub_eq_of_eq_add hc
  have hg : surfaceGradientL2 hM (fun q => f q-c) ((hf.sub contDiff_const).of_le (by simp : (1:ℕ∞ω) ≤ ∞)) =
      surfaceGradientL2 hM f (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)) := by
    apply MeasureTheory.Lp.ext
    filter_upwards [surfaceGradientL2_ae hM (fun q => f q-c) ((hf.sub contDiff_const).of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
      surfaceGradientL2_ae hM f (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞))] with q h₁ h₂
    rw [h₁,h₂,surfaceGradient_sub_const]
  have hh : centeredPair hM (smoothPair hM f hf) =
      smoothPair hM (fun q => f q-c) (hf.sub contDiff_const) := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact he.symm
    · exact hg.symm
  refine ⟨⟨_,hf.sub contDiff_const,hh⟩,?_⟩
  change z.val ∈ centered hM
  exact z.property

/-- Exact density of the centered smooth subspace in the centered portion
of the closed intrinsic graph, with a concrete sequence in the original test space. -/
theorem exists_centered_test_approx (hM : Hypersurface M) (T : graphClosure hM)
    (hT : T.val.fst ∈ centered hM) :
    ∃ A : ℕ → testSpace hM, Tendsto (fun i => (A i).val) atTop (𝓝 T.val) := by
  have ht : T.val ∈ closure (smoothGraph hM : Set (PairL2 M)) := T.property
  obtain ⟨a,ha,hlim⟩ := mem_closure_iff_seq_limit.mp ht
  let A i : testSpace hM := ⟨centeredPair hM (a i),centeredPair_mem_testSpace hM (ha i)⟩
  have he : centeredPair hM T.val = T.val := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change ((centered hM).orthogonalProjectionOnto T.val.fst).val=T.val.fst
      exact Submodule.starProjection_eq_self_iff.mpr hT
    · rfl
  refine ⟨A,?_⟩
  have hh := ((continuous_centeredPair hM).tendsto T.val).comp hlim
  rw [he] at hh
  exact hh


def graphThreshold (M : Set (E (n+2))) (p q : PairL2 M) : ℝ :=
  ⟪p.snd,q.snd⟫_ℝ-(n:ℝ)/2*⟪p.fst,q.fst⟫_ℝ

theorem tendsto_graphThreshold {A B : ℕ → PairL2 M} {p q : PairL2 M}
    (hA : Tendsto A atTop (𝓝 p)) (hB : Tendsto B atTop (𝓝 q)) :
    Tendsto (fun i => graphThreshold M (A i) (B i)) atTop (𝓝 (graphThreshold M p q)) := by
  let F := WithLp.fstL 2 ℝ (ScalarL2 M) (VectorL2 M)
  let S := WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)
  have hf₁ := (F.continuous.tendsto p).comp hA
  have hf₂ := (F.continuous.tendsto q).comp hB
  have hs₁ := (S.continuous.tendsto p).comp hA
  have hs₂ := (S.continuous.tendsto q).comp hB
  exact (hs₁.inner hs₂).sub ((hf₁.inner hf₂).const_mul ((n:ℝ)/2))

theorem graphThreshold_of_test (hM : Hypersurface M) (x y : testSpace hM) :
    graphThreshold M x.val y.val=B hM x y := rfl

/-- The full actual normal resolvent preserves the centered closed H¹ graph.
The split, defect cross-positivity and each nonnegative defect are limits of
the established centered smooth normal calculus. -/
theorem exists_graph_filtered_centered (hM : Hypersurface M) (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) (T : graphClosure hM) (hT : T.val.fst ∈ centered hM) :
    ∃ U D : graphClosure hM, U+D=T ∧
      U.val.fst=fullP hM s T.val.fst ∧ D.val.fst=fullR hM s T.val.fst ∧
      U.val.fst ∈ centered hM ∧ D.val.fst ∈ centered hM ∧
      0 ≤ graphThreshold M U.val U.val ∧ 0 ≤ graphThreshold M D.val D.val ∧
      0 ≤ graphThreshold M U.val D.val := by
  obtain ⟨A,hA⟩ := exists_centered_test_approx hM T hT
  let X := fun i => P hM hn s (A i)
  let Y := fun i => R hM hn s (A i)
  have hCX : CauchySeq (fun i => (X i).val) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hA.cauchySeq ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    have hh := hN i hi j hj
    have h := (H1_contract hM hn hs (A i-A j)).1
    rw [map_sub] at h
    change ‖(X i).val-(X j).val‖ ≤ ‖(A i).val-(A j).val‖ at h
    rw [dist_eq_norm] at hh ⊢
    exact h.trans_lt hh
  have hCY : CauchySeq (fun i => (Y i).val) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hA.cauchySeq ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    have hh := hN i hi j hj
    have h := (H1_contract hM hn hs (A i-A j)).2
    rw [map_sub] at h
    change ‖(Y i).val-(Y j).val‖ ≤ ‖(A i).val-(A j).val‖ at h
    rw [dist_eq_norm] at hh ⊢
    exact h.trans_lt hh
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hCX
  obtain ⟨d,hd⟩ := cauchySeq_tendsto_of_complete hCY
  have huG : u ∈ graphClosure hM := (smoothGraph hM).isClosed_topologicalClosure.mem_of_tendsto hu
    (Eventually.of_forall fun i => (smoothGraph hM).le_topologicalClosure (X i).property.1)
  have hdG : d ∈ graphClosure hM := (smoothGraph hM).isClosed_topologicalClosure.mem_of_tendsto hd
    (Eventually.of_forall fun i => (smoothGraph hM).le_topologicalClosure (Y i).property.1)
  let U : graphClosure hM := ⟨u,huG⟩
  let D : graphClosure hM := ⟨d,hdG⟩
  let F := fstL M
  have hUs := (F.continuous.tendsto u).comp hu
  have hDs := (F.continuous.tendsto d).comp hd
  have hTs := (F.continuous.tendsto T.val).comp hA
  have hUx (i : ℕ) : (X i).val.fst=fullP hM s (A i).val.fst := by
    have he := congrArg Subtype.val (embed_P hM hn hs (A i))
    change (X i).val.fst=((inverseNormal hM).P s (embed hM (A i))).val at he
    rw [he,← fullP_centered hM hs (embed hM (A i))]
    rfl
  have hDx (i : ℕ) : (Y i).val.fst=fullR hM s (A i).val.fst := by
    have he := congrArg Subtype.val (P_add_R hM hn s (A i))
    have he' := congrArg (fun z : PairL2 M => z.fst) he
    change (X i).val.fst+(Y i).val.fst=(A i).val.fst at he'
    rw [hUx] at he'
    have hh := full_split hM s (A i).val.fst
    exact add_left_cancel (he'.trans hh.symm)
  refine ⟨U,D,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply Subtype.ext
    change u+d=T.val
    exact tendsto_nhds_unique ((hu.add hd).congr (fun i => congrArg Subtype.val (P_add_R hM hn s (A i)))) hA
  · exact tendsto_nhds_unique hUs (((fullP hM s).continuous.tendsto T.val.fst).comp hTs |>.congr
      (fun i => (hUx i).symm))
  · exact tendsto_nhds_unique hDs (((fullR hM s).continuous.tendsto T.val.fst).comp hTs |>.congr
      (fun i => (hDx i).symm))
  · exact (Submodule.isClosed_orthogonal _).mem_of_tendsto hUs (Eventually.of_forall fun i => (X i).property.2)
  · exact (Submodule.isClosed_orthogonal _).mem_of_tendsto hDs (Eventually.of_forall fun i => (Y i).property.2)
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_graphThreshold hu hu)
      (Eventually.of_forall fun i => by change 0 ≤ graphThreshold M (X i).val (X i).val; rw [graphThreshold_of_test hM]; exact B_nonneg hM hn (X i))
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_graphThreshold hd hd)
      (Eventually.of_forall fun i => by change 0 ≤ graphThreshold M (Y i).val (Y i).val; rw [graphThreshold_of_test hM]; exact B_nonneg hM hn (Y i))
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_graphThreshold hu hd)
      (Eventually.of_forall fun i => by change 0 ≤ graphThreshold M (X i).val (Y i).val; rw [graphThreshold_of_test hM]; exact B_cross hM hn hs (A i))


/-- Normal filtering of an arbitrary closed intrinsic graph element, including
the constant component. The mismatch is centered; its cross threshold pairing
with the filtered trace is nonnegative. -/
theorem exists_graph_filtered (hM : Hypersurface M) (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) (T : graphClosure hM) :
    ∃ U D : graphClosure hM, U+D=T ∧
      U.val.fst=fullP hM s T.val.fst ∧ D.val.fst=fullR hM s T.val.fst ∧
      D.val.fst ∈ centered hM ∧
      0 ≤ graphThreshold M D.val D.val ∧
      0 ≤ graphThreshold M U.val D.val := by
  obtain ⟨c,hc⟩ := remove_constant hM T.val.fst
  let C := smoothGraphVector hM (fun _ => c) contDiff_const
  have hC₁ : C.val.fst=c • surfaceOneL2 hM := const_surfaceL2 hM c
  have hC₂ : C.val.snd=0 := by
    change surfaceGradientL2 hM (fun _ => c) contDiff_const=0
    apply MeasureTheory.Lp.ext
    filter_upwards [surfaceGradientL2_ae hM (fun _ => c) contDiff_const, MeasureTheory.Lp.coeFn_zero (E (n+2)) 2 (surfaceMeasure M)]
      with q hq h0
    rw [hq,h0,Pi.zero_apply]
    unfold surfaceGradient gradient
    rw [(hasFDerivAt_const (𝕜 := ℝ) c q).fderiv,map_zero,map_zero]
  let T₀ := T-C
  have hT₀ : T₀.val.fst ∈ centered hM := by
    change T.val.fst-C.val.fst ∈ centered hM
    rw [hc,hC₁,add_sub_cancel_right]
    exact ((centered hM).orthogonalProjectionOnto T.val.fst).property
  obtain ⟨U₀,D,hSplit,hU,hD,hUc,hDc,hUU,hDD,hUD⟩ :=
    exists_graph_filtered_centered hM hn hs T₀ hT₀
  let U := U₀+C
  have hU' : U.val.fst=fullP hM s T.val.fst := by
    change U₀.val.fst+C.val.fst=_
    have hT₀eq : T₀.val.fst=((centered hM).orthogonalProjectionOnto T.val.fst).val := by
      change T.val.fst-C.val.fst=_
      rw [hC₁]
      exact sub_eq_of_eq_add hc
    rw [hU,hC₁,hT₀eq]
    conv_rhs => rw [hc,map_add,fullP_constant]
  have hSplit' : U+D=T := by
    dsimp [U]
    rw [add_right_comm,hSplit]
    change T-C+C=T
    abel
  have hD' : D.val.fst=fullR hM s T.val.fst := by
    have he := congrArg (fun z : graphClosure hM => z.val.fst) hSplit'
    change U.val.fst+D.val.fst=T.val.fst at he
    rw [hU'] at he
    exact add_left_cancel (he.trans (full_split hM s T.val.fst).symm)
  have hUD' : graphThreshold M U.val D.val=graphThreshold M U₀.val D.val := by
    unfold graphThreshold
    change ⟪U₀.val.snd+C.val.snd,D.val.snd⟫_ℝ-(n:ℝ)/2*⟪U₀.val.fst+C.val.fst,D.val.fst⟫_ℝ=_
    rw [hC₂,hC₁,add_zero,inner_add_left,real_inner_smul_left,
      real_inner_comm (D.val.fst) (surfaceOneL2 hM),(centered_iff hM _).mp hDc,mul_zero,add_zero]
  exact ⟨U,D,hSplit',hU',hD',hDc,hDD,by rw [hUD']; exact hUD⟩

end YauGap.Hodge
