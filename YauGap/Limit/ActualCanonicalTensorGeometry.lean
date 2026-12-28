module
public import YauGap.Limit.ActualIncrementDivergenceCanonical
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem actualCanonicalTensorN_geometry
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    ∀ᵐ x:S ∂ρ,
      (∀ e:V,⟪(x:V),actualTensorColumnCLM e (actualCanonicalTensorN hM hc hn b hb x)⟫_ℝ=0) ∧
      actualTensorColumnCLM (x:V) (actualCanonicalTensorN hM hc hn b hb x)=0 ∧
      actualTensorTraceCLM n (actualCanonicalTensorN hM hc hn b hb x)=
        (∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ:=by
  obtain ⟨F,_,_,_,hT⟩:=actualCanonicalPoissonT_approx hM hc hn hb
  have hN:Tendsto (fun j=>(F j).TNormalized hM hc) atTop (𝓝 (actualCanonicalTensorN hM hc hn b hb)):=
    (normalizedVolumeL2_continuous.tendsto _).comp hT
  obtain ⟨k,hk,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hN).exists_seq_tendsto_ae
  have hRep:∀ᵐ x:S ∂ρ,∀j,(F j).TNormalized hM hc x=
      covariantCoordinates (poissonTensorField M c (F j).f x):=
    ae_all_iff.mpr fun j=>(F j).TNormalized_ae hM hc
  filter_upwards [hAE,hRep] with x hx hR
  refine ⟨fun e=>?_,?_,?_⟩
  · have hC : Continuous (fun A:CovariantTensor n=>⟪(x:V),actualTensorColumnCLM e A⟫_ℝ):=continuous_const.inner (actualTensorColumnCLM e).continuous
    have h:=(hC.tendsto _).comp hx
    apply tendsto_nhds_unique h
    refine tendsto_const_nhds.congr fun j=>?_
    change 0=⟪(x:V),actualTensorColumnCLM e ((F (k j)).TNormalized hM hc x)⟫_ℝ
    rw [hR,actualTensorColumnCLM_coords,real_inner_comm]
    exact (poissonTensorField_range_tangent (F (k j)).f x e).symm
  · have h:=((actualTensorColumnCLM (x:V)).continuous.tendsto _).comp hx
    apply tendsto_nhds_unique h
    refine tendsto_const_nhds.congr fun j=>?_
    change 0=actualTensorColumnCLM (x:V) ((F (k j)).TNormalized hM hc x)
    rw [hR,actualTensorColumnCLM_coords]
    exact (poissonTensorField_radial_zero (F (k j)).f x).symm
  · have h:=((actualTensorTraceCLM n).continuous.tendsto _).comp hx
    apply tendsto_nhds_unique h
    refine tendsto_const_nhds.congr fun j=>?_
    change _=actualTensorTraceCLM n ((F (k j)).TNormalized hM hc x)
    rw [hR,actualTensorTraceCLM_coords]
    exact (poissonTensorField_trace hM hc (F (k j)).hf (F (k j)).radial (F (k j)).laplace x).symm

theorem actualTensorColumnCLM_add_direction (u v:V)(T:CovariantTensor n):
    actualTensorColumnCLM (u+v) T=actualTensorColumnCLM u T+actualTensorColumnCLM v T:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change (∑ ij:Fin (n+2)×Fin (n+2),(T ij*⟪e ij.2,u+v⟫_ℝ) • e ij.1)=
    (∑ ij:Fin (n+2)×Fin (n+2),(T ij*⟪e ij.2,u⟫_ℝ) • e ij.1)+
    (∑ ij:Fin (n+2)×Fin (n+2),(T ij*⟪e ij.2,v⟫_ℝ) • e ij.1)
  simp only [inner_add_right,mul_add,add_smul,Finset.sum_add_distrib]

theorem actualTensorColumnCLM_smul_direction (a:ℝ)(u:V)(T:CovariantTensor n):
    actualTensorColumnCLM (a • u) T=a • actualTensorColumnCLM u T:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change (∑ ij:Fin (n+2)×Fin (n+2),(T ij*⟪e ij.2,a • u⟫_ℝ) • e ij.1)=
    a • (∑ ij:Fin (n+2)×Fin (n+2),(T ij*⟪e ij.2,u⟫_ℝ) • e ij.1)
  simp only [real_inner_smul_right,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl; intro i _; congr 1; ring

end YauGap.Limit
