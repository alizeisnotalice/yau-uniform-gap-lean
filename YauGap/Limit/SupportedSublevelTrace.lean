module

public import YauGap.Limit.SupportedSublevelRegularity
public import YauGap.Limit.SupportedTraceBox
public import YauGap.Limit.SupportedDirichletSolution

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Normalization Resolvent Green

variable {d:ℕ}{M:Set (E ((d+1)+2))}

/-- The smooth interior representative of the actual supported graph has
the actual zero trace at every regular sublevel boundary point. This
uses the geometric coordinate box, strongly convergent jets, and the
true normal face interpolation, not an assumed regular trace. -/
theorem supported_sublevel_trace_zero (hM:Hypersurface M)
    {f:E ((d+1)+2)→ℝ}(hf:ContDiff ℝ ∞ f){t:ℝ}
    (p:supportedGraph hM {x|f x<t})
    {F:E ((d+1)+2)→ℝ}(hF:ContDiff ℝ ∞ F)
    (hRep:(p.val.fst:E ((d+1)+2)→ℝ)=ᵐ[(surfaceMeasure M).restrict {x|f x<t}] F)
    {x:E ((d+1)+2)}(hx:x∈M)(ht:f x=t)(hReg:surfaceGradient M f x≠0):
    F x=0:=by
  obtain ⟨U,X,c,hX,hc,hxc,hci,hSide⟩:=exists_regular_sublevel_patch hM hf hx ht hReg
  let i:=Fin.last d
  let ψ:=(EuclideanSpace.equiv (Fin (d+1)) ℝ).symm
  let z:=ψ.symm c
  have hz:ψ z=c:=ψ.apply_symm_apply _
  have hU:IsOpen (ψ ⁻¹' U):=hX.1.preimage ψ.continuous
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds (show z∈ψ⁻¹' U by change ψ z∈U; rw[hz];exact hc))
  let e:=r/2
  have he:0<e:=by positivity
  let a:Fin (d+1)→ℝ:=fun k=>if k=i then 0 else z k-e
  let b:Fin (d+1)→ℝ:=fun k=>z k+e
  have hz0:z i=0:=hci
  have hab:a≤b:=by
    intro k
    by_cases hk:k=i
    · subst k; simp[a,b,hz0,he.le]
    · simp[a,b,hk];linarith
  have hri:0<b i-a i:=by simp[a,b,hz0,he]
  let K:=ψ '' Icc a b
  have hK:IsCompact K:=isCompact_Icc.image ψ.continuous
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  have hKU:K⊆U:=by
    rintro y ⟨v,hv,rfl⟩
    apply hBall
    rw[mem_ball,dist_eq_norm]
    have hN:‖v-z‖≤e:=(pi_norm_le_iff_of_nonneg he.le).2 (fun k=>by
      change |v k-z k|≤e
      have hL:=hv.1 k
      have hR:=hv.2 k
      by_cases hk:k=i
      · subst k
        simp[a,b,hz0] at hL hR
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · simp[a,b,hk] at hL hR
        exact abs_le.mpr ⟨by linarith,by linarith⟩)
    exact hN.trans_lt (by dsimp[e];linarith)
  have hPlane:volume {v:E (d+1)|v i=0}=0:=by
    have hm:MeasurableSet {v:E (d+1)|v i=0}:=
      measurableSet_eq_fun (EuclideanSpace.proj i).continuous.measurable measurable_const
    rw[←(PiLp.volume_preserving_toLp (Fin (d+1))).measure_preimage hm.nullMeasurableSet]
    exact Measure.pi_hyperplane (fun _ : Fin (d+1)=>(volume:Measure ℝ)) i 0
  have hPos:∀ᵐ v:K∂jetMeasure K,0<v.val i:=by
    change ∀ᵐ v:K∂volume.comap Subtype.val,0<v.val i
    apply (ae_restrict_iff_subtype hK.measurableSet (p:=fun v:E (d+1)=>0<v i)).mp
    have hA:∀ᵐ v∂volume,v∉{v:E (d+1)|v i=0}:=measure_eq_zero_iff_ae_notMem.mp hPlane
    filter_upwards[ae_restrict_of_ae hA,ae_restrict_mem hK.measurableSet] with v hn hv
    obtain ⟨q,hq,rfl⟩:=hv
    have hq0:0≤q i:=by simpa[a] using hq.1 i
    exact lt_of_le_of_ne hq0 (Ne.symm hn)
  obtain ⟨s,hs,hSupp,hUlim,hVlim⟩:=supportedGraph_approximation hM {x|f x<t} p
  obtain ⟨P,hP⟩:=exists_pullback_limit hM hX hKU s hs hUlim hVlim
  have hValue:=jet_value_ae_of_surfaceL2_tendsto hM hX hKU s hs hP hUlim
  have hR:=ae_pullback_jetMeasure hX hK.measurableSet hKU
    ((ae_restrict_iff' (isOpen_lt hf.continuous continuous_const).measurableSet).mp hRep)
  have hEq:∀ᵐ v:K∂jetMeasure K,valueSlot (P v)=F (X v):=by
    filter_upwards[hValue,hR,hPos] with v h1 h2 hp
    exact h1.trans (h2 ((hSide _ (hKU v.property)).mpr hp))
  have hs' (j:ℕ)(y:E (d+1))(hy:y∈K):ContDiffAt ℝ ∞ (s j∘X) y:=
    ((hs j).comp_contDiffOn hX.2.1).contDiffAt (hX.1.mem_nhds (hKU hy))
  have hF' (y:E (d+1))(hy:y∈K):ContDiffAt ℝ ∞ (F∘X) y:=
    (hF.comp_contDiffOn hX.2.1).contDiffAt (hX.1.mem_nhds (hKU hy))
  have hV:=coordinate_value_L2 hs' hF' hP hEq
  obtain ⟨D,hD,hGrad⟩:=coordinate_gradient_L2_bound hs' hP
  have hFace (j:ℕ)(v:Fin d→ℝ)(hv:v∈Icc (a∘i.succAbove) (b∘i.succAbove)):
      s j (X (ψ (i.insertNth (a i) v)))=0:=by
    let q:Fin (d+1)→ℝ:=i.insertNth (a i) v
    have hq:q∈Icc a b:=by
      constructor <;> intro k <;> by_cases hk:k=i
      · subst k;simp[q]
      · obtain ⟨l,rfl⟩:=Fin.exists_succAbove_eq hk
        simpa[q] using hv.1 l
      · subst k;simpa[q] using hab i
      · obtain ⟨l,rfl⟩:=Fin.exists_succAbove_eq hk
        simpa[q] using hv.2 l
    have hqU:=hKU ⟨q,hq,rfl⟩
    have hNot:X (ψ q)∉{x|f x<t}:=by
      intro h
      have hh:0<(ψ q) i:=(hSide _ hqU).mp h
      change 0<q i at hh
      simp[q,a] at hh
    have hm:X (ψ q)∈M:=Area.patch_image_subset hX Subset.rfl ⟨_,hqU,rfl⟩
    by_contra hn
    exact hNot (hSupp j ⟨subset_tsupport _ hn,hm⟩)
  -- A smooth global extension of the composed chart representative,
  -- agreeing on the compact coordinate box, is obtained by a cutoff.
  obtain ⟨χ,hχ,hχ1,hχU⟩:=Extension.smooth_cutoff hK hX.1 hKU
  let G:E (d+1)→ℝ:=fun y=>χ y*F (X y)
  have hG:ContDiff ℝ ∞ G:=contDiff_mul_of_tsupport hχ (fun y hy=>
    (hF.comp_contDiffOn hX.2.1).contDiffAt (hX.1.mem_nhds (hχU hy)))
  have hGK:EqOn G (F∘X) K:=fun y hy=>by change χ y*F (X y)=_;rw[hχ1 y hy,one_mul];rfl
  have hVG:Tendsto (fun j=>∫y in K,((s j∘X) y-G y)^2) atTop (𝓝 0):=by
    apply hV.congr
    intro j
    apply setIntegral_congr_fun hK.measurableSet
    intro y hy
    change ((s j∘X) y-(F∘X) y)^2=((s j∘X) y-G y)^2
    rw[hGK hy]
  let y:Fin d→ℝ:=z∘i.succAbove
  have hy:∀k,a (i.succAbove k)<y k∧y k<b (i.succAbove k):=by
    intro k
    simp[a,b,y,Fin.succAbove_ne,he]
  have hZero:=coordinate_box_trace_zero hab hri (fun j=>s j∘X) G hs' hG hFace hVG hD hGrad hy
  have hyEq:i.insertNth (a i) y=z:=by
    funext k
    by_cases hk:k=i
    · subst k;simp[a,hz0]
    · obtain ⟨l,rfl⟩:=Fin.exists_succAbove_eq hk
      simp[y]
  rw[hyEq] at hZero
  have hcK:c∈K:=by
    refine ⟨z,⟨?_,?_⟩,hz⟩
    · intro k;by_cases hk:k=i <;> simp[a,hk,hz0,he.le]
    · intro k;simp[b,he.le]
  change G (ψ z)=0 at hZero
  rw[hz,hGK hcK] at hZero
  exact hxc ▸ hZero

end YauGap.Limit
