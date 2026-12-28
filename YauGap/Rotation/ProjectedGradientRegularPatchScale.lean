module
public import YauGap.Rotation.ProjectedGradientRegularLiteralPatch

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation

variable {X:Type*}[MeasurableSpace X]

/-- Exact scalar cancellation of the ball-volume power. In particular the
regular Hessian term costs κ₀h, and the angular term costs κTh. The latter
retains the actual separate source/center area coefficients, including
compensated small density on the same enlarged patch. -/
theorem projectedRegular_patchRHS_normalized (τ ν:Measure X) (n:ℕ)
    {h κ κ₀ V T:ℝ} (hh:0<h) (hκ:0≤κ) (hκ₀:0≤κ₀) (hV:0≤V) (hT:0≤T)
    (g F:X→ℝ≥0∞) (e:ℝ≥0∞) :
    ENNReal.ofReal (1/h^(n+1))*projectedRegular_patchRHS τ ν n h κ κ₀ V T g F e =
      ENNReal.ofReal V*((∫⁻ y,g y^2∂τ)+e^2*τ univ)+
      ENNReal.ofReal (360*((2:ℝ)^n)^2*V^2)*ENNReal.ofReal (κ₀*h)*(∫⁻ z,F z^2∂ν)+
      ENNReal.ofReal (60*((2:ℝ)^n)^2*V*(1+(6:ℝ)^(n+1)))*ENNReal.ofReal (κ*T*h) := by
  let q:=ENNReal.ofReal (1/h^(n+1))
  let W:=ENNReal.ofReal (V*h^(n+1))
  let H:=ENNReal.ofReal (κ₀*h^n)
  let K:=((2:ℝ)^n)^2
  let I:=∫⁻ z,F z^2∂ν
  have hK:0≤K:=by positivity
  have h1:q*W=ENNReal.ofReal V:=by
    dsimp[q,W]
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hh.ne']
  have h2:ENNReal.ofReal V*12*ENNReal.ofReal (K*V*κ₀*(5*h))=
      ENNReal.ofReal (60*K*V^2)*ENNReal.ofReal (κ₀*h):=by
    rw [←ENNReal.ofReal_ofNat 12,←ENNReal.ofReal_mul hV,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have h3:q*H*12*ENNReal.ofReal (K*(V*(5*h))*V*(5*h))=
      ENNReal.ofReal (300*K*V^2)*ENNReal.ofReal (κ₀*h):=by
    dsimp [q,H]
    rw [←ENNReal.ofReal_ofNat 12,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_succ]
    field_simp [hh.ne'] <;> ring
  have h4:ENNReal.ofReal V*12*ENNReal.ofReal (K*κ*T*(5*h))=
      ENNReal.ofReal (60*K*V)*ENNReal.ofReal (κ*T*h):=by
    rw [←ENNReal.ofReal_ofNat 12,←ENNReal.ofReal_mul hV,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have h5:q*12*ENNReal.ofReal (K*κ*V*(5*h))*ENNReal.ofReal (T*(h+5*h)^(n+1))=
      ENNReal.ofReal (60*K*V*(6:ℝ)^(n+1))*ENNReal.ofReal (κ*T*h):=by
    dsimp [q]
    rw [←ENNReal.ofReal_ofNat 12,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show h+5*h=6*h by ring,mul_pow]
    field_simp [hh.ne'] <;> ring
  change q*projectedRegular_patchRHS τ ν n h κ κ₀ V T g F e=_
  calc
    _=(q*W)*((∫⁻ y,g y^2∂τ)+e^2*τ univ)+
        ((q*W)*12*ENNReal.ofReal (K*V*κ₀*(5*h)))*I+
        (q*H*12*ENNReal.ofReal (K*(V*(5*h))*V*(5*h)))*I+
        (q*W)*12*ENNReal.ofReal (K*κ*T*(5*h))+
        q*12*ENNReal.ofReal (K*κ*V*(5*h))*ENNReal.ofReal (T*(h+5*h)^(n+1)):=by
      unfold projectedRegular_patchRHS
      dsimp [W,H,K,I]
      ring
    _=ENNReal.ofReal V*((∫⁻ y,g y^2∂τ)+e^2*τ univ)+
        (ENNReal.ofReal (60*K*V^2)+ENNReal.ofReal (300*K*V^2))*ENNReal.ofReal (κ₀*h)*I+
        (ENNReal.ofReal (60*K*V)+ENNReal.ofReal (60*K*V*(6:ℝ)^(n+1)))*ENNReal.ofReal (κ*T*h):=by
      rw [h1,h2,h3,h4,h5]
      ring
    _=_:=by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
      dsimp [K,I]
      congr 3 <;> ring

end YauGap.Rotation
