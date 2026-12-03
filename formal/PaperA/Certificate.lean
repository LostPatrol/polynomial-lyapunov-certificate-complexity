/- The finite factor bound implies positivity and strict Lie descent. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section

namespace PaperA

/-- Squared state radius. -/
noncomputable def radiusSquared (x y : ℝ) := x^2 + y^2

/-- The homogeneous quadratic whose circular trace is a positive spectral factor. -/
noncomputable def quadForm (u v x y : ℝ) : ℝ :=
  (1+u^2+v^2)*(x^2+y^2) - 2*u*(x^2-y^2) + 4*v*x*y

/-- Imaginary part of the normalized single Herglotz factor at a nonzero state. -/
noncomputable def harmonicTerm (u v x y : ℝ) :=
  2*(2*u*x*y + v*(x^2-y^2)) / quadForm u v x y

/-- The polynomial candidate written as a finite product of homogeneous quadratics. -/
noncomputable def factoredValue {ι : Type*} (I : Finset ι) (u v : ι → ℝ) (x y : ℝ) :=
  ∏ j ∈ I, quadForm (u j) (v j) x y

/-- The directional derivative of a candidate at the given point and tangent. -/
noncomputable def lieAt (P : ℝ → ℝ → ℝ) (x y dx dy : ℝ) :=
  deriv (fun t : ℝ => P (x+t*dx) (y+t*dy)) 0

/-- A factor whose complex coefficient lies inside the disk is positive away from zero. -/
theorem quadForm_pos {u v x y : ℝ} (hroot : u^2+v^2 < 1)
    (hstate : 0 < radiusSquared x y) : 0 < quadForm u v x y := by
  let A := (1-u)*x + v*y
  let B := v*x + (1+u)*y
  have hq : quadForm u v x y = A^2+B^2 := by unfold quadForm A B; ring
  by_contra! h
  have hA0 : A^2 = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
  have hB0 : B^2 = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
  have hA : A = 0 := (mul_eq_zero.mp (by simpa only [pow_two] using hA0)).elim id id
  have hB : B = 0 := (mul_eq_zero.mp (by simpa only [pow_two] using hB0)).elim id id
  have hdet : 1-u^2-v^2 ≠ 0 := by linarith
  have hx : (1-u^2-v^2)*x = (1+u)*A-v*B := by unfold A B; ring
  have hy : (1-u^2-v^2)*y = (1-u)*B-v*A := by unfold A B; ring
  rw [hA, hB, mul_zero, mul_zero, sub_zero] at hx hy
  have hx' := (mul_eq_zero.mp hx).resolve_left hdet
  have hy' := (mul_eq_zero.mp hy).resolve_left hdet
  simp [radiusSquared, hx', hy'] at hstate

/-- Differentiate a quadratic along an affine line. -/
lemma hasDerivAt_quadAlong (u v x y dx dy : ℝ) :
    HasDerivAt (fun t : ℝ => quadForm u v (x+t*dx) (y+t*dy))
      (2*(1+u^2+v^2)*(x*dx+y*dy) - 4*u*(x*dx-y*dy)
        + 4*v*(dx*y+x*dy)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x+t*dx) dx 0 := by
    simpa only [one_mul, id_eq] using (((hasDerivAt_id (0:ℝ)).mul_const dx).const_add x)
  have hy : HasDerivAt (fun t : ℝ => y+t*dy) dy 0 := by
    simpa only [one_mul, id_eq] using (((hasDerivAt_id (0:ℝ)).mul_const dy).const_add y)
  have hpsum := ((hx.pow 2).add (hy.pow 2)).const_mul (1+u^2+v^2)
  have hpdiff := ((hx.pow 2).sub (hy.pow 2)).const_mul (2*u)
  have hcross := (hx.mul hy).const_mul (4*v)
  convert (hpsum.sub hpdiff).add hcross using 1
  all_goals first
    | funext t
      simp only [quadForm, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      ring
    | norm_num
      ring

/-- For radial and rotational tangents, the single factor has the normalized Herglotz derivative. -/
lemma hasDerivAt_quadRadialAngle (u v x y ν ω : ℝ) (hq : quadForm u v x y ≠ 0) :
    HasDerivAt
      (fun t : ℝ => quadForm u v
        (x+t*(radiusSquared x y*(ν*x-ω*y))) (y+t*(radiusSquared x y*(ν*y+ω*x))))
      ((2*radiusSquared x y*(ν+ω*harmonicTerm u v x y))*quadForm u v x y) 0 := by
  convert hasDerivAt_quadAlong u v x y
    (radiusSquared x y*(ν*x-ω*y)) (radiusSquared x y*(ν*y+ω*x)) using 1
  unfold harmonicTerm
  field_simp [hq]
  unfold radiusSquared quadForm
  ring

/-- Differentiate a finite product when each derivative is a scalar multiple of its value. -/
lemma hasDerivAt_productScaled {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (hf : ∀ j ∈ I, HasDerivAt (f j) (g j*f j 0) 0) :
    HasDerivAt (fun t => ∏ j ∈ I, f j t) ((∑ j ∈ I, g j)*(∏ j ∈ I, f j 0)) 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | @insert j I hj ih =>
    have h := (hf j (by simp)).mul (ih (by
      intro k hk
      exact hf k (Finset.mem_insert_of_mem hk)))
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    convert h using 1
    ring

/-- The exact circular test implies a positive product and strict decrease with the stated margin. -/
theorem finiteFactorCertificate {ι : Type*} (I : Finset ι) (u v : ι → ℝ)
    {x y ν ω margin : ℝ} (hstate : 0 < radiusSquared x y)
    (hN : 0 < I.card) (hroot : ∀ j ∈ I, (u j)^2+(v j)^2 < 1)
    (hmargin : 0 < margin)
    (hprofile : ν + ω * ((∑ j ∈ I, harmonicTerm (u j) (v j) x y)/(I.card:ℝ)) ≤ -margin) :
    let P := factoredValue I u v
    let R := radiusSquared x y
    let dx := R*(ν*x-ω*y)
    let dy := R*(ν*y+ω*x)
    0 < P x y ∧ lieAt P x y dx dy ≤ -(2*(I.card:ℝ)*R*P x y*margin) ∧
      lieAt P x y dx dy < 0 := by
  classical
  dsimp only
  let R := radiusSquared x y
  let P := factoredValue I u v
  let dx := R*(ν*x-ω*y)
  let dy := R*(ν*y+ω*x)
  let h (j : ι) := harmonicTerm (u j) (v j) x y
  have hP : 0 < P x y :=
    Finset.prod_pos (fun j hj => quadForm_pos (hroot j hj) hstate)
  have hN' : 0 < (I.card : ℝ) := by exact_mod_cast hN
  have hd := hasDerivAt_productScaled I
    (fun j t => quadForm (u j) (v j) (x+t*dx) (y+t*dy))
    (fun j => 2*R*(ν+ω*h j)) (by
      intro j hj
      simpa [dx, dy, R, h] using
        hasDerivAt_quadRadialAngle (u j) (v j) x y ν ω
          (quadForm_pos (hroot j hj) hstate).ne')
  have hsum :
      (∑ j ∈ I, 2*R*(ν+ω*h j)) =
        (2*(I.card:ℝ)*R) * (ν + ω*((∑ j ∈ I, h j)/(I.card:ℝ))) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    field_simp [hN'.ne']
  have hd' : lieAt P x y dx dy =
      (2*(I.card:ℝ)*R) * (ν + ω*((∑ j ∈ I, h j)/(I.card:ℝ))) * P x y := by
    unfold lieAt
    simpa [P, factoredValue, hsum] using hd.deriv
  change 0 < P x y ∧ lieAt P x y dx dy ≤ -(2*(I.card:ℝ)*R*P x y*margin) ∧
    lieAt P x y dx dy < 0
  have hscale : 0 < 2*(I.card:ℝ)*R := by positivity
  have hb : lieAt P x y dx dy ≤ -(2*(I.card:ℝ)*R*P x y*margin) := by
    rw [hd']
    calc
      _ ≤ (2*(I.card:ℝ)*R)*(-margin)*P x y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprofile hscale.le) hP.le
      _ = _ := by ring
  exact ⟨hP, hb, hb.trans_lt (neg_lt_zero.mpr (by positivity))⟩

end PaperA
