/- The radial Poisson identity and endpoint Jacobian determinant. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section

namespace PaperA

/-- The Poisson kernel with the cosine argument held fixed. -/
noncomputable def radialPoisson (x r : ℝ) : ℝ :=
  (1-r^2)/(1-2*r*x+r^2)

/-- Quotient-rule derivative of the Poisson kernel in its radius. -/
lemma hasDerivAt_radialPoisson (x r : ℝ) (hD : 1-2*r*x+r^2 ≠ 0) :
    HasDerivAt (radialPoisson x)
      (((-2*r)*(1-2*r*x+r^2)-(1-r^2)*(-2*x+2*r))/(1-2*r*x+r^2)^2) r := by
  have hid := hasDerivAt_id r
  have hf : (id : ℝ → ℝ)^2 = (fun s => s^2) := by
    funext s
    simp only [Pi.pow_apply, id_eq]
  have hsq : HasDerivAt (fun s : ℝ => s^2) (2*r) r := by
    simpa [hf] using hid.pow 2
  have hlin : HasDerivAt (fun s : ℝ => 2*s*x) (2*x) r := by
    simpa only [mul_one, id_eq] using (hid.const_mul 2).mul_const x
  have hn : HasDerivAt (fun s : ℝ => 1-s^2) (-2*r) r := by
    convert hsq.const_sub (1:ℝ) using 1
    ring
  have hd : HasDerivAt (fun s : ℝ => 1-2*s*x+s^2) (-2*x+2*r) r := by
    convert (hlin.const_sub (1:ℝ)).add hsq using 1
    ring
  exact hn.div hd hD

/-- Squaring the Poisson kernel gives the radial derivative plus a scalar multiple. -/
theorem radialPoisson_sq_identity (x r : ℝ) (hD : 1-2*r*x+r^2 ≠ 0)
    (hR : 1-r^2 ≠ 0) :
    (radialPoisson x r)^2 =
      r*deriv (radialPoisson x) r + ((1+r^2)/(1-r^2))*radialPoisson x r := by
  rw [(hasDerivAt_radialPoisson x r hD).deriv]
  unfold radialPoisson
  field_simp [hD, hR]
  ring

/-- The squared kernel identity under the actual disk-radius and cosine hypotheses. -/
theorem radialPoisson_sq_on_disk (x r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hx : x ≤ 1) :
    (radialPoisson x r)^2 =
      r*deriv (radialPoisson x) r + ((1+r^2)/(1-r^2))*radialPoisson x r := by
  have ht : 0 < 1-r := sub_pos.mpr hr1
  have hD : 0 < 1-2*r*x+r^2 := by
    calc
      0 < (1-r)^2 + 2*r*(1-x) :=
        add_pos_of_pos_of_nonneg (pow_pos ht 2)
          (mul_nonneg (mul_nonneg (by norm_num) hr) (sub_nonneg.mpr hx))
      _ = _ := by ring
  have hR : 0 < 1-r^2 := by nlinarith [mul_nonneg hr ht.le]
  exact radialPoisson_sq_identity x r hD.ne' hR.ne'

/-- The matrix from the two endpoint residuals has strictly positive determinant. -/
theorem endpointJacobian_det (b c ρ : ℝ) (hb : 0 < b) (hc : 0 < c) (hρ : 0 < ρ) :
    (3*c)*(b*c/ρ) - (-3*b*c/ρ)*(3*c) = 12*b*c^2/ρ ∧
      0 < (3*c)*(b*c/ρ) - (-3*b*c/ρ)*(3*c) := by
  have h : (3*c)*(b*c/ρ) - (-3*b*c/ρ)*(3*c) = 12*b*c^2/ρ := by ring
  exact ⟨h, by rw [h]; positivity⟩

end PaperA
