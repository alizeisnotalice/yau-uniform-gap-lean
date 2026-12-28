module
public import YauGap.Limit.ActualMajorantEnergy
public import YauGap.Sampling.LocalPositiveSourceDistribution
public import YauGap.Limit.GluedGreenDistribution

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- Canonical actual harmonic extensions of all positive powers of the
same full physical resolvent. Each chamber is the actual variational
solution for its own actual smooth trace. -/
def positivePowerChamber (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){t:ℝ}(ht:0<t)(K:SmoothPhysicalTrace n)(j:ℕ):
    ActualChamberExtension hM hc (positivePowerTrace hM hn ht K j).value
      (positivePowerTrace hM hn ht K j).smooth:=
  Classical.choice (exists_actualChamberExtension hM hc _)

theorem positivePowerChamber_nonneg (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){t:ℝ}(ht:0<t)(K:SmoothPhysicalTrace n)(hK:∀q∈M,0≤K.value q)(j:ℕ):
    ∀ q∈unitSphere n,0≤(positivePowerChamber hM hc hn ht K j).value q:=
  (positivePowerChamber hM hc hn ht K j).nonnegative_trace
    (positivePowerTrace_nonneg hM hn ht K hK j)

/-- Genuine global positive source equation for two adjacent canonical
positive-power chamber representatives. This is exactly the hypothesis
used in the actual Harnack proof, at any local patch U. -/
theorem positivePowerChamber_distribution (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){κ σ:ℝ}(hκ:0<κ)(hσ:0<σ)(K:SmoothPhysicalTrace n)(j:ℕ)
    (U:Set (E (n+2))):
    let ht:=div_pos hσ hκ
    let W:=positivePowerChamber hM hc hn ht K j
    let Z:=positivePowerChamber hM hc hn ht K (j+1)
    localPositiveSourceDistribution (ENNReal.ofReal σ⁻¹ •
      (ENNReal.ofReal κ•surfaceMeasure M)) U Z.value (fun q=>W.value q-Z.value q):=by
  intro ht W Z φ hφ hSupp
  let a:=positivePowerTrace hM hn ht K j
  let b:=positivePowerTrace hM hn ht K (j+1)
  let q:=fun x=>a.value x-b.value x
  have hq:ContDiff ℝ ∞ q:=a.smooth.sub b.smooth
  have he:b.vec hM=fullP hM (σ/κ) (a.vec hM):=by
    change ((SmoothPhysicalTrace.resolvent hM hn ht)^[j+1] K).vec hM=_
    rw[iterate_succ_apply']
    exact SmoothPhysicalTrace.vec_resolvent hM hn ht a
  have hr:surfaceL2 hM q hq.continuous=fullR hM (σ/κ) (a.vec hM):=by
    rw[surfaceL2_sub hM a.smooth.continuous b.smooth.continuous]
    change a.vec hM-b.vec hM=_
    rw[he]
    exact sub_eq_of_eq_add ((full_split hM _ _).symm.trans (add_comm _ _))
  have hPair:=Frequency.adjacent_smooth_normal_pair hM hκ hσ (a.vec hM) b.smooth hq he hr
  have hEq:=actual_normalPair_distribution_centered hM hc b.smooth hq Z hκ.le hσ hPair hφ
  rw[hEq]
  have hS:(∫y,(W.value y-Z.value y)*φ y∂(ENNReal.ofReal σ⁻¹ • (ENNReal.ofReal κ•surfaceMeasure M)))=
      σ⁻¹*(∫y,(W.value y-Z.value y)*φ y∂(ENNReal.ofReal κ•surfaceMeasure M)):=by
    rw[integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hσ.le),smul_eq_mul]
  rw[hS]
  congr 2
  apply integral_congr_ae
  filter_upwards[Measure.ae_smul_measure (ae_restrict_mem
    (μ:=μHE[n]) hM.1.measurableSet) (ENNReal.ofReal κ)] with y hy
  change (a.value y-b.value y)*φ y=(W.value y-Z.value y)*φ y
  rw[W.eqOn_value hy,Z.eqOn_value hy]

/-- A complete positive chain with a common actual trace and actual
measurable representative at every index, rather than independent
pointwise choices or merely ambient-a.e. classes. -/
theorem positivePowerChamber_chain (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){κ σ:ℝ}(hκ:0<κ)(hσ:0<σ)(K:SmoothPhysicalTrace n)(hK:∀q∈M,0≤K.value q):
    let ht:=div_pos hσ hκ
    let Z:=positivePowerChamber hM hc hn ht K
    (∀j,Measurable (Z j).value)∧(∀j,ContinuousOn (Z j).value (unitSphere n))∧
    (∀j q,q∈unitSphere n→0≤(Z j).value q)∧
    (∀j U,localPositiveSourceDistribution (ENNReal.ofReal σ⁻¹ •
      (ENNReal.ofReal κ•surfaceMeasure M)) U (Z (j+1)).value
      (fun q=>(Z j).value q-(Z (j+1)).value q)):=by
  intro ht Z
  exact ⟨fun j=>(Z j).measurable_value,fun j=>(Z j).continuousOn_value,
    fun j=>positivePowerChamber_nonneg hM hc hn ht K hK j,
    fun j U=>positivePowerChamber_distribution hM hc hn hκ hσ K j U⟩

end YauGap.Limit
