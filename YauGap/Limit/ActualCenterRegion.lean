module

public import YauGap.Limit.ResolventPhysicalEnergy

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent YauGap.Normal

/-- Exact physical retained-center data of §4.5, all obtained from the
same actual filtered input, area scale, and normal scale. The constants
are fixed before the configuration. The three actual smooth trace
representatives g,z and the canonical chamber extension A are retained. -/
theorem uniform_actual_center_region {q Q W Q₁ W₁ Q₂:ℝ}
    (hq:0<q)(hQ:0≤Q)(hW:0≤W)(hQ₁:0≤Q₁)(hW₁:0≤W₁)(hQ₂:0≤Q₂):
    ∃Λ c₀ δ B:ℝ,1≤Λ∧0<c₀∧0<δ∧0≤B∧
    ∀{d:ℕ}{M:Set (E ((d+1)+2))}(hM:Hypersurface M)
      {c:Round (d+1)→Bool}(hc:GlobalSides (wall M) c)
      {f:E ((d+1)+2)→ℝ}(hf:ContDiff ℝ ∞ f){κ σ:ℝ}(hκ:0<κ)(hσ:0<σ)
      {C:Set (E ((d+1)+2))}(hC:MeasurableSet C),
      let μ:=ENNReal.ofReal κ • surfaceMeasure M
      q≤μ.real C → μ.real C≤Q → (∀x∈C,f x≤9/4) →
      κ*‖reflection hM (σ/κ) (surfaceL2 hM f hf.continuous)‖^2≤q/16384 →
      (∫x in {x|1/4≤|f x|},|f x|^(3/2:ℝ)∂μ)≤W →
      μ.real {x|f x∈Icc (1/24:ℝ) (1/16)}≤Q₁ →
      (∫x in {x|f x∈Icc (1/24:ℝ) (1/16)},‖surfaceGradient M f x‖^2∂μ)≤W₁ →
      μ.real {x|1/24≤f x}≤Q₂ →
      ∃t∈Ioo (1/24:ℝ) (1/16),let O:={x|f x<t}
      ∃(v F g z:E ((d+1)+2)→ℝ)(hg:ContDiff ℝ ∞ g)(hz:ContDiff ℝ ∞ z)
        (A:ActualChamberExtension hM hc z hz),
      ContinuousOn v M ∧ ContDiff ℝ ∞ F ∧
      (∀x∈M,v x∈Icc (0:ℝ) 1)∧
      (∀x∈O,v x=F x)∧(∀x∉O,v x=0)∧
      (∀U X,Patch M U X→∀y∈U,X y∈O→localLaplacian X (v∘X) y=Λ*(v (X y)-1))∧
      (∫x in O,(1-v x)^2∂μ)<c₀/64 ∧
      (∫x in O,‖surfaceGradient M F x‖^2∂μ)≤B ∧
      (∀x∈M,g x=1-Real.smoothTransition (4*(v x-1/2))) ∧
      (∀x∈M,g x∈Icc (0:ℝ) 1) ∧
      surfaceL2 hM z hz.continuous=fullP hM (1024*σ/κ) (surfaceL2 hM g hg.continuous) ∧
      (∀x∈unitSphere (d+1),A.value x∈Icc (0:ℝ) 1) ∧
      κ*‖surfaceL2 hM z hz.continuous‖^2≤B ∧
      κ*‖surfaceGradientL2 hM z (hz.of_le (by simp))‖^2≤B ∧
      σ*(∫ q,glueSphereRegions M c (sphereHessianSquared∘radialExtension∘A.chambers) q
        ∂sphereVolume (d+1))≤B ∧
      c₀/2≤μ.real (C∩{x|z x≤1-δ}):=by
  obtain ⟨c₀,hc₀,hMix⟩:=uniform_fullP_low_mixing hq hW
  obtain ⟨Λ,EB,hΛ,hE,hSol⟩:=uniform_supported_sublevel_selection hQ₁ hW₁ hc₀
  obtain ⟨D,hD,hCut⟩:=exists_supported_contact_cutoff
  let δ:=c₀/(4*(Q+1))
  let B:=EB+D*EB+Q₂+c₀+1
  have hB:0≤B:=by dsimp[B];positivity
  refine ⟨Λ,c₀,δ,B,hΛ,hc₀,by positivity,hB,?_⟩
  intro d M hM c hc f hf κ σ hκ hσ C hC μ hMass hUp hBand hRef ht hQm hWm hQoutside
  have hs:0<σ/κ:=div_pos hσ hκ
  have hS:0<1024*σ/κ:=by positivity
  obtain ⟨t,ht',p,F,v,hF,hv,hRange,hIn,hOut,hEq,hRep,hErr,hGrad⟩:=
    hSol hM hf hκ.le hQm hWm
  let O:={x:E ((d+1)+2)|f x<t}
  have hO:IsOpen O:=isOpen_lt hf.continuous continuous_const
  have hRepO:=ae_restrict_of_ae (s:=O) hRep
  have hRepF:(p.val.fst:E ((d+1)+2)→ℝ)=ᵐ[(surfaceMeasure M).restrict O] F:=by
    filter_upwards[hRepO,ae_restrict_mem hO.measurableSet] with x hx ho
    exact hx.trans (hIn x ho)
  obtain ⟨g,hg,hgEq,hgRange,hg1,hg0,hgGrad⟩:=hCut hM hO p hF hv hIn hOut hRange hRepF
  let L:={x:E ((d+1)+2)|f x<1/32}
  have hL:MeasurableSet L:=measurableSet_lt hf.continuous.measurable measurable_const
  have hLO:L⊆O:=fun x hx=>show f x<t from (show f x<1/32 from hx).trans
    ((show (1/32:ℝ)<1/24 by norm_num).trans ht'.1)
  have hCmix:=hMix hM hs hκ.le (le_rfl (a:=(1024:ℝ))) hf hC hMass hBand hRef ht
  have hLmass:=contact_cutoff_low_mass hM hO.measurableSet hκ.le hF hg hIn hOut hg0 hL hLO
  have hLbd:μ.real (L∩{x|0<g x})≤c₀/4:=by linarith
  obtain ⟨z,hz,hP,A,hZ⟩:=exists_actual_resolvent_range hM hc (Nat.succ_pos d) hS hg hgRange
  have hzRange (x:E ((d+1)+2))(hx:x∈M):z x∈Icc (0:ℝ) 1:=by
    rw[←A.eqOn_value hx]
    exact hZ x (hM.2.2.1 x hx)
  rw[show (1024:ℝ)*(σ/κ)=1024*σ/κ by ring] at hCmix
  have hDef:=resolvent_center_deficit hM hS hκ.le hc₀ hC hL hg hz hP hgRange hCmix hLbd
  have hCenter:=center_deficit_mass hM hκ.le hc₀ hQ hC hz hzRange hUp hDef
  have hGactual:=supported_full_gradient_energy hM hO p hF hv hIn hOut hRange hRepF
  have hVgrad:(∫x in O,‖surfaceGradient M F x‖^2∂μ)≤B:=by
    rw[←mul_surface_setIntegral_eq_scaled hM κ hκ.le]
    exact ((mul_le_mul_of_nonneg_left hGactual hκ.le).trans hGrad).trans
      (by dsimp[B];nlinarith[mul_nonneg hD hE])
  have hGsmall:κ*‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2≤D*EB:=by
    have h:=mul_le_mul_of_nonneg_left hgGrad hκ.le
    rw[←mul_assoc,mul_comm κ D,mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left hGrad hD)
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hComp:μ.real Oᶜ≤Q₂:=
    (measureReal_mono (fun x hx=>show (1/24:ℝ)≤f x from ht'.1.le.trans (le_of_not_gt hx)) (measure_ne_top _ _)).trans hQoutside
  have hGL2:=contact_cutoff_L2_bound hM hO.measurableSet hκ.le hF hg hIn hOut hg0 hgRange
  have hEst:=actual_resolvent_H1_reilly hM hc hg hz A hκ hσ (by norm_num:(0:ℝ)<1024) hP
  have hzL2:κ*‖surfaceL2 hM z hz.continuous‖^2≤B:=by
    have hh:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hEst.1 2) hκ.le
    dsimp[B]
    nlinarith [mul_nonneg hD hE]
  have hzGrad:κ*‖surfaceGradientL2 hM z (hz.of_le (by simp))‖^2≤B:=
    ((mul_le_mul_of_nonneg_left hEst.2.1 hκ.le).trans hGsmall).trans (by dsimp[B];nlinarith)
  have hzHess:σ*(∫q,glueSphereRegions M c (sphereHessianSquared∘radialExtension∘A.chambers) q
      ∂sphereVolume (d+1))≤B:=by
    have h:=hEst.2.2
    have h' :2*κ/(1024:ℝ)*‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2≤B:=by
      rw[show 2*κ/(1024:ℝ)*‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2=
        (1/512)*(κ*‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2) by ring]
      exact (mul_le_mul_of_nonneg_left hGsmall (by norm_num)).trans (by dsimp[B];nlinarith[mul_nonneg hD hE])
    exact h.trans h'
  exact ⟨t,ht',v,F,g,z,hg,hz,A,hv,hF,hRange,hIn,hOut,hEq,hErr,hVgrad,hgEq,hgRange,hP,hZ,
    hzL2,hzGrad,hzHess,hCenter⟩

end YauGap.Limit
