module
public import YauGap.Limit.ActualRotationOscillationMismatch
public import YauGap.Limit.ActualRotationOscillationLocalLip
public import YauGap.Sampling.Oscillation
public import YauGap.Sampling.WeightedSelection

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function Finset
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Rotation Hodge
  YauGap.Normal YauGap.Frequency
open MeasureTheory.Measure

variable {n:ℕ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)

/-- The actual weighted short Haar mismatch (6.6), on precisely the
chosen physical normal pair, scales and squared spatial cutoffs. -/
def actualMismatchSum (Q:PhysicalNormalSequence n)(μ:Measure G₀)
    (I:ℕ→Finset ℤ)(r:ℕ→ℤ→ℝ)(χ:ℕ→ℤ→V→ℝ)
    (b η:ℝ)(i:ℕ):ℝ:=
  ∑j∈I i,∫y,χ i j y^2*actualRotationMismatch μ (b*r i j) η
    (Q.A i).value (Q.f i) y∂Q.area i

/-- Add the actual vanishing high-radius part to the good bad-set
mass bound. This is a sequence limit at fixed b, not a diagonal
choice of the profile width. -/
theorem limsup_exception_with_vanishing_tail
    {E mismatch exc:ℕ→ℝ}{p C:ℝ}(hp:0<p)
    (hE:∀ᶠ i in atTop,0≤E i)
    (hpoint:∀ᶠ i in atTop,E i≤mismatch i/p+exc i)
    (hbounded:IsBoundedUnder (·≤·) atTop mismatch)
    (hlim:limsup mismatch atTop≤C)(hExc:Tendsto exc atTop (𝓝 0)):
    IsBoundedUnder (·≤·) atTop E∧limsup E atTop≤C/p:=by
  obtain ⟨B,hB⟩:=hbounded.eventually_le
  have hBound:IsBoundedUnder (·≤·) atTop E:=by
    refine ⟨B/p+1,eventually_map.2 ?_⟩
    filter_upwards[hpoint,hB,hExc.eventually_lt_const zero_lt_one] with i hi hiB hTail
    exact hi.trans (add_le_add (div_le_div_of_nonneg_right hiB hp.le) hTail.le)
  have hCo:IsCoboundedUnder (·≤·) atTop E:=IsCoboundedUnder.of_frequently_ge hE.frequently
  refine ⟨hBound,(limsup_le_iff hCo hBound).2 ?_⟩
  intro z hz
  let a:=(z-C/p)/2
  have ha:0<a:=by unfold a;linarith
  have hC:C<(z-a)*p:=by
    have h: C/p<z-a:=by unfold a;linarith
    exact (div_lt_iff₀ hp).1 h
  have hm:=eventually_lt_of_limsup_lt (hlim.trans_lt hC) hbounded
  filter_upwards[hpoint,hm,hExc.eventually_lt_const ha] with i hi hiM hiE
  have hM:mismatch i/p<z-a:=(div_lt_iff₀ hp).2 hiM
  linarith


/-- The checked pointwise Haar oscillation estimate, together with the
true dyadic square partition and vanishing large-radius part, converts
the literal weighted mismatch bound (6.6) into the actual (6.7) bad-set
budget required by the final blowup contradiction.

The only analytic estimate consumed here is the actual weighted
short-Haar mismatch bound; it will come from the separate §§5–6.2
proof. Neither Ebad nor its mass or the local Lipschitz and kernel lower
bounds are assumed. -/
theorem actualRotationBadSets_of_sampleMismatch {n:ℕ}{M:ℕ→Set (E (n+2))}
    {hM:∀i,Hypersurface (M i)}(hn:2≤n)
    {P:SelectedPhysicalData M hM}{K Λ c₀ δm B δ₀ θ:ℝ}{L:ℝ≥0}
    (G:SelectedAccessibleGeometry P (show 0<n by omega) K Λ c₀ δm B δ₀ θ L)
    (hK:0<K)(hθ:0≤θ)(hcap:0<δ₀)(hcap1:δ₀≤1)
    {Kscale:ℝ}(hKscale:1≤Kscale)
    (μ:Measure (orthogonalStabilizer (0:E (n+2))))[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (I:ℕ→Finset ℤ)(r:ℕ→ℤ→ℝ)(χ:ℕ→ℤ→E (n+2)→ℝ)(u:ℕ→ℝ)
    (hTail:Tendsto (fun i=>((P.filtered (show 0<n by omega)).area i).real
      {y∈unitSphere n|u i≤(P.filtered (show 0<n by omega)).radius δ₀ i y}) atTop (𝓝 0))
    (hScale:∀ᶠ i in atTop,∀j∈I i,0<r i j∧r i j≤1)
    (hχ:∀ᶠ i in atTop,∀j∈I i,Measurable (χ i j)∧∀y,|χ i j y|≤1)
    (hPartition:∀ᶠ i in atTop,∀y∈(P.filtered (show 0<n by omega)).M i,
      y∈actualAccessiblePatch G.base i→(P.filtered (show 0<n by omega)).radius δ₀ i y<u i→
      ∑j∈I i,χ i j y^2=1)
    (hCompare:∀ᶠ i in atTop,∀y∈(P.filtered (show 0<n by omega)).M i,
      y∈actualAccessiblePatch G.base i→(P.filtered (show 0<n by omega)).radius δ₀ i y<u i→
      ∀j∈I i,χ i j y≠0→(P.filtered (show 0<n by omega)).radius δ₀ i y≤Kscale*r i j∧
        r i j≤Kscale*(P.filtered (show 0<n by omega)).radius δ₀ i y)
    (hMismatch:∃C b₁:ℝ,0≤C∧0<b₁∧∀ b,0<b→b≤b₁→∀η,0<η→
      IsBoundedUnder (·≤·) atTop (actualMismatchSum (P.filtered (show 0<n by omega)) μ I r χ b η)∧
      limsup (actualMismatchSum (P.filtered (show 0<n by omega)) μ I r χ b η) atTop≤C*b):
    Nonempty (ActualRotationBadSets G.base):=by
  classical
  let Q:=P.filtered (show 0<n by omega)
  obtain ⟨ρ,ℒ,hρ,hℒ,hLip⟩:=uniform_selected_wider_chordLip hn hK
  obtain ⟨c₁,b₀,δ,hc₁,hb₀,hδ,hProb⟩:=actual_oscillation_mismatch_probability hn
    hKscale hρ hℒ.le
  obtain ⟨δH,cH,CH,hδH,hcH,hCH,hMass⟩:=shortRotationBall_haar_mass n
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (μ:=μ)
  obtain ⟨C,b₁,hC,hb₁,hMis⟩:=hMismatch
  let bMax:=min b₀ (min b₁ (min (δ/2) (δH/2)))
  have hbMax:0<bMax:=lt_min hb₀ (lt_min hb₁ (lt_min (half_pos hδ) (half_pos hδH)))
  refine ⟨{
    c₁:=c₁
    c₁pos:=hc₁
    Ebad:=actualRotationBadSet G.base c₁
    Ebad_meas:=fun k b i=>actualRotationBadSet_measurable G.base (show 0<n by omega)
      hcap hcap1 c₁ k b i
    physical:=fun k b _=>Eventually.of_forall (fun i x hx=>actualRotationBadSet_physical G.base c₁ k b i x hx)
    oscillation:=?_
  }⟩
  intro k
  let ε:ℝ:=1/((k:ℝ)+1)
  have hε:0<ε:=by unfold ε;positivity
  obtain ⟨p,hp,hLower⟩:=hProb ε hε
  refine ⟨C/p,bMax,div_nonneg hC hp.le,hbMax,?_⟩
  intro b hb hbMax'
  let η:=ε*b/4
  have hη:0<η:=by unfold η;positivity
  have hsmall:b≤b₀:=hbMax'.trans (min_le_left _ _)
  have hb₁':b≤b₁:=hbMax'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbδ:b≤δ/2:=hbMax'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbδH:b≤δH/2:=hbMax'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let Bad i:=actualRotationBadSet G.base c₁ k b i
  let A i:=Bad i∩{y|physicalSphereRadius (Q.M i) (Q.κ i) (Q.σ i) δ₀ y<u i}
  let exc i:=(Q.area i).real {y∈unitSphere n|u i≤Q.radius δ₀ i y}
  have hAmeas (i:ℕ):MeasurableSet (A i):=
    (actualRotationBadSet_measurable G.base (show 0<n by omega) hcap hcap1 c₁ k b i).inter
      (measurableSet_lt (physicalSphereRadius_measurable (Q.hM i) (show 0<n by omega)
        (Q.κ i) (Q.hσ i) hcap hcap1) measurable_const)
  have hEcover (i:ℕ):Bad i⊆A i∪{y∈unitSphere n|u i≤Q.radius δ₀ i y}:=by
    intro y hy
    have hyM:y∈Q.M i:=hy.1.1
    have hyS:y∈unitSphere n:=(Q.hM i).2.2.1 y hyM
    by_cases h:Q.radius δ₀ i y<u i
    · exact Or.inl ⟨hy,by
        change physicalSphereRadius (Q.M i) (Q.κ i) (Q.σ i) δ₀ y<u i
        rw[physicalSphereRadius_eq hyS];exact h⟩
    · exact Or.inr ⟨hyS,le_of_not_gt h⟩
  have hPoint:∀ᶠ i in atTop,(Q.area i).real (Bad i)≤
      actualMismatchSum Q μ I r χ b η i/p+exc i:=by
    filter_upwards[hScale,hχ,hPartition,hCompare,eventually_ge_atTop G.N] with i hR hChi hPart hComp hi
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    let w:E (n+2)→ℝ:=(Q.A i).value
    let f:E (n+2)→ℝ:=Q.f i
    have hWt:Measurable w:=(Q.A i).measurable_value
    have hFt:Measurable f:=(Q.hf i).continuous.measurable
    have hLaw (j:ℤ)(hj:j∈I i):
        0<b*r i j∧b*r i j<δ∧MeasurableSet (shortRotationBall (E (n+2)) (b*r i j))∧
          μ (shortRotationBall (E (n+2)) (b*r i j))≠0:=by
      have ht:0<b*r i j:=mul_pos hb (hR j hj).1
      have htr:b*r i j≤b:=mul_le_of_le_one_right hb.le (hR j hj).2
      have htδ:b*r i j<δ:=htr.trans_lt (hbδ.trans_lt (by linarith))
      have htδH:b*r i j<δH:=htr.trans_lt (hbδH.trans_lt (by linarith))
      obtain ⟨hBm,hBpos,_⟩:=hMass _ ht htδH
      have hBn:μ (shortRotationBall (E (n+2)) (b*r i j))≠0:=by
        intro he
        rw[he,ENNReal.toReal_zero] at hBpos
        exact (not_le_of_gt (mul_pos hcH (pow_pos ht _))) hBpos
      exact ⟨ht,htδ,hBm,hBn⟩
    have hInt (j:ℤ)(hj:j∈I i):
        Integrable (fun y=>χ i j y^2*actualRotationMismatch μ (b*r i j) η w f y) (Q.area i):=by
      have hLm:=hLaw j hj
      apply Integrable.of_bound (((hChi j hj).1.pow_const (2:ℕ)).mul
        (actualRotationMismatch_measurable μ hLm.2.2.1 hLm.2.2.2 η hWt hFt)).aestronglyMeasurable 1
      apply ae_of_all
      intro y
      have hMis0:=actualRotationMismatch_nonneg μ (b*r i j) η w f y
      change ‖χ i j y^2*actualRotationMismatch μ (b*r i j) η w f y‖≤1
      rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hMis0)]
      have hChiSq:χ i j y^2≤1:=by nlinarith[(abs_le.mp ((hChi j hj).2 y)).1,(abs_le.mp ((hChi j hj).2 y)).2]
      exact (mul_le_mul_of_nonneg_right hChiSq hMis0).trans
        (by simpa using actualRotationMismatch_le_one μ hLm.2.2.1 hLm.2.2.2 η w f y)
    have hAE (y:E (n+2))(hy:y∈A i):y∈Q.M i∧y∈actualAccessiblePatch G.base i∧Q.radius δ₀ i y<u i:=by
      have hyM:y∈Q.M i:=hy.1.1.1
      have hyS:y∈unitSphere n:=(Q.hM i).2.2.1 y hyM
      refine ⟨hyM,hy.1.1.2,?_⟩
      have h:=hy.2
      change physicalSphereRadius (Q.M i) (Q.κ i) (Q.σ i) δ₀ y<u i at h
      rw[physicalSphereRadius_eq hyS] at h
      exact h
    have hGood:(Q.area i).real (A i)≤actualMismatchSum Q μ I r χ b η i/p:=by
      apply exceptional_mass_le_weighted_mismatch (I i) (Q.area i) (A i) (hAmeas i) (χ i)
        (fun j y=>actualRotationMismatch μ (b*r i j) η w f y) hp
      · exact fun _ _ _=>ENNReal.toReal_nonneg
      · intro y hy
        obtain ⟨hyM,hyP,hyU⟩:=hAE y hy
        exact hPart y hyM hyP hyU
      · intro y hy j hj hχnz
        obtain ⟨hyM,hyP,hyU⟩:=hAE y hy
        have hyS:y∈unitSphere n:=(Q.hM i).2.2.1 y hyM
        let ys:RoundSphere n:=⟨y,mem_sphere_zero_iff_norm.mpr hyS⟩
        have hyW:=actualAccessiblePatch_in_wider G hcap.le hθ i hi ⟨hyP,hyS⟩
        have hD:=hComp y hyM hyP hyU j hj hχnz
        obtain ⟨a,ha,hRad⟩:=physicalDensityRadius_positive (Q.hM i) (show 0<n by omega)
          (Q.κ i) (Q.hσ i) hcap hcap1
        have hd:0<Q.radius δ₀ i y:=ha.trans_le (hRad y hyS).1
        have hL:=hLaw j hj
        have hOsc:∃v∈unitSphere n,∃z∈unitSphere n,
            v∈ball y (c₁*b*Q.radius δ₀ i y)∧z∈ball y (c₁*b*Q.radius δ₀ i y)∧
            ε*b<w v-w z:=((actualRotationBadSet_iff G.base c₁ k b i y hyM).1 hy.1).2
        exact hLower (μ:=μ) hWt ys hd (hR j hj).1 hD.1 hD.2 hb hsmall hL.2.1 hL.2.2.1 hL.2.2.2
          (hLip hcap hcap1 P (G.D i hi) (G.H i) y hyW) hOsc
      · exact hInt
    exact ((measureReal_mono (hEcover i) (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)).trans (add_le_add hGood le_rfl)
  have hMis':=hMis b hb hb₁' η hη
  have hOut:=limsup_exception_with_vanishing_tail hp (Eventually.of_forall fun _=>ENNReal.toReal_nonneg)
    hPoint hMis'.1 hMis'.2 hTail
  exact ⟨hOut.1,hOut.2.trans_eq (by ring)⟩

end YauGap.Limit
