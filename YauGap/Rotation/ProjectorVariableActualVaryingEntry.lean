module
public import YauGap.Rotation.ProjectorVariableActualInverseBudget

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

/-- The actual entry of the Euclidean normal projector may vary with
the radius and sequence index. This follows by masking the arbitrary
test family separately for each of the fixed finitely many entries. -/
theorem selected_projectorVariable_actual_varying_entry (T:ActualSelectedSamplingFrame P hn)
    (Φ:ℝ→ℝ) (hΦ:ContDiff ℝ ∞ Φ) (hc:HasCompactSupport Φ)
    (Y:ℕ→ℤ→V→V) (hY:∀i j,ContDiff ℝ ∞ (Y i j)) {K:ℝ} (hK:0≤K)
    (hVal:∀i j,j∈T.F.I i→(∫q,‖radialTangentField (Y i j) q‖^2∂sphereVolume n)≤K*(T.F.r i j)^2)
    (hJet:∀i j,j∈T.F.I i→(∫q,‖oneFormJetRep (Y i j) q‖^2∂sphereVolume n)≤K)
    (e:ℕ→ℤ→Fin (n+2)×Fin (n+2))
    (hAngular:∀d:ℝ,0<d→(∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→T.F.A i j q=1)→
       ProjectorVariableSpatialPair T d):
    let Q:=P.filtered (show 0<n by omega)
    let m i j (q:V):=T.F.chi i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/(Q.f i q))
    Tendsto (fun i=>(∑j∈T.F.I i,
        (∫q,projectorVariableMatrix (Q.M i) (Q.c i) q (e i j)*m i j q*
        ⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i j) q⟫_ℝ∂Q.area i)^2)/P.σ i) atTop (𝓝 0):=by
  intro Q m
  let Z (ab:Fin (n+2)×Fin (n+2)) i j:V→V:=if ab=e i j then Y i j else fun _=>0
  have hZ ab i j:ContDiff ℝ ∞ (Z ab i j):=by
    by_cases h:ab=e i j
    · rw [show Z ab i j=Y i j from if_pos h];exact hY i j
    · rw [show Z ab i j=(fun _:V=>0) from if_neg h];exact contDiff_const
  have hV ab i j (hj:j∈T.F.I i):(∫q,‖radialTangentField (Z ab i j) q‖^2∂sphereVolume n)≤K*(T.F.r i j)^2:=by
    by_cases h:ab=e i j
    · rw [show Z ab i j=Y i j from if_pos h];exact hVal i j hj
    · rw [show Z ab i j=(fun _:V=>0) from if_neg h,radialTangentField_zero_fun]
      simp only [Pi.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),integral_zero]
      positivity
  have hJ ab i j (hj:j∈T.F.I i):(∫q,‖oneFormJetRep (Z ab i j) q‖^2∂sphereVolume n)≤K:=by
    by_cases h:ab=e i j
    · rw [show Z ab i j=Y i j from if_pos h];exact hJet i j hj
    · rw [show Z ab i j=(fun _:V=>0) from if_neg h]
      simpa only [projectorVariable_jet_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),integral_zero] using hK
  let A i j ab:=∫q,projectorVariableMatrix (Q.M i) (Q.c i) q ab*m i j q*
      ⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Z ab i j) q⟫_ℝ∂Q.area i
  have hA ab:Tendsto (fun i=>(∑j∈T.F.I i,A i j ab^2)/P.σ i) atTop (𝓝 0):=by
    exact (selected_projectorVariable_actual_profile_error T Φ hΦ hc (Z ab) (hZ ab) hK (hV ab) (hJ ab)).2 hAngular ab.1 ab.2
  apply (projectorVariable_fixed_tensor_components T.F.I P.σ P.hσ A hA).congr
  intro i
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  rw [Finset.sum_eq_single (e i j)]
  · dsimp[A]
    rw [show Z (e i j) i j=Y i j from if_pos rfl]
  · intro ab _ hne
    dsimp [A]
    rw [show Z ab i j=(fun _:V=>0) from if_neg hne,radialTangentField_zero_fun]
    simp
  · simp

end YauGap.Rotation
