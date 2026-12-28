module

public import YauGap.Normal.FullSmooth
public import YauGap.Normal.Conditional
public import YauGap.Limit.PhysicalNormalSequence
public import Mathlib.Tactic.Module

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Limit
open YauGap.Normal Resolvent Harmonic

variable {n:ℕ}{M:Set (E (n+2))}

/-- Actual inverse graph equation for the full normal resolvent. -/
theorem fullP_of_normalPair (hM:Hypersurface M){t:ℝ}(ht:0<t)
    {y q:ScalarL2 M}(h:Normal.IsNormalPair hM y q):
    fullP hM t (y+t • q)=y:=by
  obtain ⟨z,hz,hP⟩:=h
  let π:ScalarL2 M→L[ℝ] centered hM:=(centered hM).orthogonalProjectionOnto
  let T:=inverseNormal hM
  have hπ:π (y+t • q)=T.op z+t • z:=by
    change (centered hM).orthogonalProjectionOnto (y+t • q)=_
    rw[map_add,map_smul,←hP,←hz,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hFlux:T.flux t (π (y+t • q))=z:=(T.flux_iff ht _ _).mpr hπ
  change y+t • q-t • (centered hM).subtypeL (T.flux t (π (y+t • q)))=y
  rw[hFlux]
  change y+t • q-t • z.val=y
  rw[hz,add_sub_cancel_right]

/-- Literal §4.5 multiplier comparison. This is an actual operator
identity on the entire area L² space, with the constant mode included. -/
theorem fullP_reflection_identity (hM:Hypersurface M){s α:ℝ}(hs:0<s)(hα:0<α)
    (x:ScalarL2 M):
    fullP hM (α*s) x-(1+α)⁻¹ • x=
      (1+α)⁻¹ • (reflection hM s x+(α-1) • fullP hM (α*s) (reflection hM s x)):=by
  let y:=fullP hM s x
  let q:=fullFlux hM s x
  let P:=fullP hM (α*s)
  let e:=reflection hM s x
  have hE:e=(2:ℝ) • y-x:=rfl
  have hSplit:y+s • q=x:=full_split hM s x
  have hPair:Normal.IsNormalPair hM y q:=fullP_graph hM hs x
  have hGraph:=fullP_of_normalPair hM (mul_pos hα hs) hPair
  have hArg:y+(α*s) • q=α • x+(1-α) • y:=by
    rw[←hSplit]
    module
  change P (y+(α*s) • q)=y at hGraph
  rw[hArg,map_add,map_smul,map_smul] at hGraph
  have hPe:P e=(2:ℝ) • P y-P x:=by rw[hE,map_sub,map_smul]
  have hId:(1+α) • P x=x+e+(α-1) • P e:=by
    calc
      _=(2:ℝ) • (α • P x+(1-α) • P y)+(α-1) • ((2:ℝ) • P y-P x):=by module
      _=(2:ℝ) • y+(α-1) • P e:=by rw[hGraph,hPe]
      _=x+e+(α-1) • P e:=by rw[hE];abel
  have hPos: (1+α)≠0:=by positivity
  have hI:=congrArg (fun z:ScalarL2 M=>(1+α)⁻¹ • z) hId
  rw[inv_smul_smul₀ hPos] at hI
  change P x-(1+α)⁻¹ • x=(1+α)⁻¹ • (e+(α-1) • P e)
  rw[hI]
  simp only[smul_add]
  abel

/-- Uniform norm comparison, including arbitrary high α. -/
theorem fullP_reflection_error_le (hM:Hypersurface M){s α:ℝ}(hs:0<s)(hα:1≤α)
    (x:ScalarL2 M):
    ‖fullP hM (α*s) x-(1+α)⁻¹ • x‖≤‖reflection hM s x‖:=by
  have hα0:0<α:=zero_lt_one.trans_le hα
  have hPos:0<1+α:=by positivity
  rw[fullP_reflection_identity hM hs hα0,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hPos.le)]
  let e:=reflection hM s x
  calc
    _≤(1+α)⁻¹*(‖e‖+(α-1)*‖fullP hM (α*s) e‖):=by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hPos.le)
      simpa only[norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hα)] using
        norm_add_le e ((α-1) • fullP hM (α*s) e)
    _≤(1+α)⁻¹*(‖e‖+(α-1)*‖e‖):=by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (fullP_contract hM (mul_pos hα0 hs) e) (sub_nonneg.mpr hα)))
        (inv_nonneg.mpr hPos.le)
    _≤‖e‖:=by
      apply (inv_mul_le_iff₀ hPos).2
      linarith[norm_nonneg e]

end YauGap.Limit
