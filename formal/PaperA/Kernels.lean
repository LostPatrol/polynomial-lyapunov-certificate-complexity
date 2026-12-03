/- Quantitative Poisson kernel and equal-weight endpoint mass lemmas for Paper A. -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

@[expose] public section

open MeasureTheory

namespace PaperA

/-- The Poisson kernel expressed using the real chord coordinate. -/
noncomputable def poissonKernel (r x : ℝ) : ℝ :=
  (1 - r^2) / ((1-r)^2 + r*x^2)

/-- The Poisson kernel centered at a real lift of the angle. -/
noncomputable def angularPoisson (r center t : ℝ) : ℝ :=
  poissonKernel r (2 * Real.sin ((t-center)/2))

/-- Radial depth gives a strictly positive kernel denominator. -/
lemma poissonDen_pos {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    0 < (1-r)^2 + r*x^2 :=
  add_pos_of_pos_of_nonneg (pow_pos (sub_pos.mpr hr1) 2)
    (mul_nonneg hr (sq_nonneg x))

/-- A factor puts nonnegative mass on each angle. -/
lemma angularPoisson_nonneg {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (center t : ℝ) :
    0 ≤ angularPoisson r center t := by
  unfold angularPoisson poissonKernel
  apply div_nonneg _ (poissonDen_pos hr hr1 _).le
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)]

/-- A chord at most the depth gives a kernel value at least half the reciprocal depth. -/
theorem poisson_atLeast_halfReciprocalDepth {r x : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hx : x^2 ≤ (1-r)^2) :
    1 / (2*(1-r)) ≤ poissonKernel r x := by
  have hd : 0 < 1-r := sub_pos.mpr hr1
  have hb : (1-r)^2 + r*x^2 ≤ 2*(1-r)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hx hr,
      mul_le_mul_of_nonneg_right hr1.le (sq_nonneg (1-r))]
  unfold poissonKernel
  apply (le_div_iff₀ (poissonDen_pos hr hr1 _)).mpr
  calc
    (1/(2*(1-r))) * ((1-r)^2 + r*x^2)
        ≤ (1/(2*(1-r))) * (2*(1-r)^2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 1-r := by field_simp [hd.ne']
    _ ≤ 1-r^2 := by nlinarith [mul_nonneg hr hd.le]

/-- Inside the disk, the angular kernel is continuous. -/
lemma angularPoisson_continuous {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (center : ℝ) :
    Continuous (angularPoisson r center) := by
  unfold angularPoisson poissonKernel
  have hangle : Continuous (fun t : ℝ => (t-center)/2) :=
    (continuous_id.sub continuous_const).div_const 2
  have hchord : Continuous (fun t : ℝ => 2*Real.sin ((t-center)/2)) :=
    continuous_const.mul (Real.continuous_sin.comp hangle)
  exact continuous_const.div (continuous_const.add (continuous_const.mul (hchord.pow 2)))
    (fun _ => (poissonDen_pos hr hr1 _).ne')

/-- The interval centered at a factor and with radius its depth has unnormalized mass at least one. -/
theorem singleLocalMass {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (center : ℝ) :
    1 ≤ ∫ t in (center-(1-r))..(center+(1-r)), angularPoisson r center t := by
  have hd : 0 < 1-r := sub_pos.mpr hr1
  have hab : center-(1-r) ≤ center+(1-r) := by linarith
  have hb : Continuous (angularPoisson r center) := angularPoisson_continuous hr hr1 center
  have heq : (∫ _t in (center-(1-r))..(center+(1-r)), (1:ℝ)/(2*(1-r))) = 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hd.ne']
    ring
  refine heq.symm.le.trans ?_
  apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hb.intervalIntegrable _ _)
  intro t ht
  have ht' : |t-center| ≤ 1-r := by
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsin : |2*Real.sin ((t-center)/2)| ≤ |t-center| := by
    calc
      |2*Real.sin ((t-center)/2)| = 2*|Real.sin ((t-center)/2)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ 2*|(t-center)/2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
      _ = |t-center| := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
  apply poisson_atLeast_halfReciprocalDepth hr hr1
  exact sq_le_sq.mpr (by simpa only [abs_of_pos hd] using hsin.trans ht')

/-- The expanded common arc contains the depth neighborhood of each local factor. -/
theorem expandedLocalMass {r center s : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hcenter : |center| ≤ 4*s) (hdepth : 1-r ≤ s) :
    1 ≤ ∫ t in (-5*s)..(5*s), angularPoisson r center t := by
  have hc := abs_le.mp hcenter
  have hd : 0 < 1-r := sub_pos.mpr hr1
  apply (singleLocalMass hr hr1 center).trans
  exact intervalIntegral.integral_mono_interval
    (by linarith [hc.1]) (by linarith [hd]) (by linarith [hc.2])
    (Filter.Eventually.of_forall (angularPoisson_nonneg hr hr1 center))
    ((angularPoisson_continuous hr hr1 center).intervalIntegrable _ _)

/-- The count of shallow factors with nearby centers is at most the unnormalized sum mass. -/
theorem equalWeightLocalCount {ι : Type*} (I : Finset ι) (r center : ι → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hr : ∀ j ∈ I, 0 ≤ r j ∧ r j < 1) :
    ((I.filter (fun j => |center j| ≤ 4*s ∧ 1-r j ≤ s)).card : ℝ) ≤
      ∫ t in (-5*s)..(5*s), ∑ j ∈ I, angularPoisson (r j) (center j) t := by
  classical
  let J := I.filter (fun j => |center j| ≤ 4*s ∧ 1-r j ≤ s)
  let A (j : ι) := ∫ t in (-5*s)..(5*s), angularPoisson (r j) (center j) t
  calc
    (J.card : ℝ) = ∑ j ∈ J, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ J, A j := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_filter.mp hj
      exact expandedLocalMass (hr j h.1).1 (hr j h.1).2 h.2.1 h.2.2
    _ ≤ ∑ j ∈ I, A j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j hj _
      exact intervalIntegral.integral_nonneg_of_forall (by linarith)
        (angularPoisson_nonneg (hr j hj).1 (hr j hj).2 (center j))
    _ = _ := (intervalIntegral.integral_finsetSum
      (fun j hj => (angularPoisson_continuous (hr j hj).1 (hr j hj).2
        (center j)).intervalIntegrable _ _)).symm

/-- Each local factor contributes at least one equal share of the averaged arc mass. -/
theorem equalWeightAveragedLocalCount {ι : Type*} (I : Finset ι) (r center : ι → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hr : ∀ j ∈ I, 0 ≤ r j ∧ r j < 1) :
    ((I.filter (fun j => |center j| ≤ 4*s ∧ 1-r j ≤ s)).card : ℝ) / (I.card:ℝ) ≤
      ∫ t in (-5*s)..(5*s), (∑ j ∈ I, angularPoisson (r j) (center j) t)/(I.card:ℝ) := by
  rw [intervalIntegral.integral_div]
  exact div_le_div_of_nonneg_right (equalWeightLocalCount I r center hs hr) (by positivity)

/-- If the combined mass is less than one, the local subset is empty. -/
theorem noLocalFactorOfMassLtOne {ι : Type*} (I : Finset ι) (r center : ι → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hr : ∀ j ∈ I, 0 ≤ r j ∧ r j < 1)
    (hm : (∫ t in (-5*s)..(5*s), ∑ j ∈ I, angularPoisson (r j) (center j) t) < 1) :
    I.filter (fun j => |center j| ≤ 4*s ∧ 1-r j ≤ s) = ∅ := by
  classical
  by_contra h
  have hnat := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  have hcard : (1:ℝ) ≤ ((I.filter (fun j => |center j| ≤ 4*s ∧ 1-r j ≤ s)).card : ℝ) := by
    exact_mod_cast hnat
  exact (not_lt_of_ge (hcard.trans (equalWeightLocalCount I r center hs hr))) hm

/-- The Round 1 cross-arc denominator bound gives the factor 81. -/
theorem crossArcKernelBound {a b s n : ℝ} (hs : 0 < s) (ha : s/2 ≤ a) (hb : 0 < b)
    (hd : b ≤ a+4*s) (hn : 0 ≤ n) :
    n/a^2 ≤ 81*(n/b^2) := by
  have ha' : 0 < a := by linarith
  have hab : b ≤ 9*a := by linarith
  have hsq : b^2 ≤ (9*a)^2 := by gcongr
  apply (div_le_iff₀ (pow_pos ha' 2)).mpr
  have hpow := mul_le_mul_of_nonneg_right hsq hn
  calc
    n ≤ 81*n*a^2/b^2 := (le_div_iff₀ (pow_pos hb 2)).mpr (by nlinarith [hpow])
    _ = 81*(n/b^2)*a^2 := by ring

end PaperA
