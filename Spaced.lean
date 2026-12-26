import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Rify
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases

/-!
# Separated photon levels and the Wigner–Husimi inequality

A subcase of Gagatsos, arXiv:2611.30969, Conjecture 1 (OQP F19).
The physics convention is [q,p] = i. This is one optical mode.
The coordinate model uses the standard polar Fock formulas, with
the signed Laguerre factors defined by their monic recurrence.
The physical derivation from operators is explained separately in Proof.md.

* Spaced.finite_fock and Spaced.finite_strict cover separated positive levels.
* Spaced.robust permits additional levels, including vacuum, with a weight bound.
* Spaced.Ensemble.fock and Spaced.Ensemble.robust_fock cover finite mixtures.

The proof is homogeneous in amplitudes. No normalization constraint or
upper photon cutoff is needed beyond finiteness of each vector's support.
Spaced.Estimates is an intermediate interface. Spaced.radial_estimates
discharges it for the actual matrix elements using weighted integrals and
the Laguerre recurrence. No analytic estimate is assumed in the final results.
-/
set_option maxHeartbeats 3000000
set_option maxRecDepth 2400

namespace Spaced
open Real MeasureTheory
noncomputable section

/-- The radial variable measured in the units appropriate to each observation
has this same exponential weight. The actual radius maps differ. -/
def law : Measure ℝ :=
  (volume.restrict (Set.Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (exp (-x)))

theorem expectation (f : ℝ → ℝ) :
    (∫ x, f x ∂law) = ∫ x in Set.Ioi (0:ℝ), exp (-x) * f x := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

instance : IsProbabilityMeasure law := by
  constructor
  have hi : IntegrableOn (fun x : ℝ => exp (-x)) (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero ((integral_exp_neg_Ioi 0).trans_ne (exp_pos _).ne')
  unfold law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrable
      (Filter.Eventually.of_forall (fun _ => (exp_pos _).le)),integral_exp_neg_Ioi]
  simp

def order (n : ℕ) : ℝ := (n:ℝ)/2
def center (n : ℕ) : ℝ := order n + 1
def scale (n : ℕ) : ℝ := √((2:ℝ)^n / n.factorial)
def radius (n : ℕ) (x : ℝ) : ℝ := scale n * (max x 0) ^ (order n)
def R (n : ℕ) := scale n * Gamma (center n)

theorem center_pos (n : ℕ) : 0 < center n := by unfold center order; positivity
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem R_pos (n : ℕ) : 0 < R n :=
  mul_pos (scale_pos n) (Gamma_pos_of_pos (center_pos n))

theorem radius_nonneg (n : ℕ) (x : ℝ) : 0 ≤ radius n x :=
  mul_nonneg (scale_pos _).le (Real.rpow_nonneg (le_max_right _ _) _)

theorem radius_moment (n i : ℕ) :
    (∫ x, x^i * radius n x ∂law) = scale n * Gamma (center n + i) := by
  have hp : 0 < center n + i := by have := center_pos n; positivity
  rw [expectation, Real.Gamma_eq_integral hp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx : 0 < x := hx
  unfold radius
  rw [max_eq_left hx.le, show center n + i - 1 = (i:ℝ) + order n by unfold center; ring,
    Real.rpow_add hx, Real.rpow_natCast]
  ring

theorem radius_moment_int (n i : ℕ) :
    Integrable (fun x => x^i * radius n x) law := by
  have hp : 0 < center n + i := by have := center_pos n; positivity
  exact Integrable.of_integral_ne_zero ((radius_moment n i).trans_ne
    (mul_pos (scale_pos n) (Gamma_pos_of_pos hp)).ne')

theorem radius_int (n : ℕ) : Integrable (radius n) law := by
  simpa using radius_moment_int n 0

theorem radius_mean (n : ℕ) : (∫ x, radius n x ∂law) = R n := by
  simpa [R] using radius_moment n 0

theorem radial_recur (n i : ℕ) :
    (∫ x, x^(i+1) * radius n x ∂law) = (center n + i) * ∫ x, x^i * radius n x ∂law := by
  have hp : 0 < center n + i := by have := center_pos n; positivity
  rw [radius_moment, radius_moment, Nat.cast_add, Nat.cast_one, ← add_assoc,
    Gamma_add_one hp.ne']
  ring

end
end Spaced

namespace Spaced
open Real MeasureTheory
noncomputable section

theorem moment_integrable (n : ℕ) : Integrable (fun x => (x - center n)^4 * radius n x) law := by
  let k := center n
  have e (x : ℝ) : (x-center n)^4 * radius n x =
      x^4 * radius n x - (4*k)*(x^3*radius n x) + (6*k^2)*(x^2*radius n x) -
      (4*k^3)*(x^1*radius n x) + k^4 * radius n x := by unfold k; ring
  simp_rw [e]
  exact ((((radius_moment_int n 4).sub ((radius_moment_int n 3).const_mul _)).add
    ((radius_moment_int n 2).const_mul _)).sub ((radius_moment_int n 1).const_mul _)).add
      ((radius_int n).const_mul _)

theorem central_moment (n : ℕ) :
    (∫ x, (x - center n)^4 * radius n x ∂law) = (3*(center n)^2 + 6*(center n))*R n := by
  let k := center n
  have e (x : ℝ) : (x-center n)^4 * radius n x =
      x^4 * radius n x - (4*k)*(x^3*radius n x) + (6*k^2)*(x^2*radius n x) -
      (4*k^3)*(x^1*radius n x) + k^4 * radius n x := by unfold k; ring
  have a := radius_moment_int n 4
  have b := (radius_moment_int n 3).const_mul (4*k)
  have c := (radius_moment_int n 2).const_mul (6*k^2)
  have d := (radius_moment_int n 1).const_mul (4*k^3)
  have f := (radius_int n).const_mul (k^4)
  simp_rw [e]
  erw [integral_add (((a.sub b).add c).sub d) f,
    integral_sub ((a.sub b).add c) d, integral_add (a.sub b) c, integral_sub a b]
  simp only [integral_const_mul]
  have h4 := radial_recur n 3
  have h3 := radial_recur n 2
  have h2 := radial_recur n 1
  have h1 := radial_recur n 0
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd] at h4 h3 h2 h1
  rw [h4,h3,h2,h1]
  simp only [pow_zero, one_mul,radius_mean]
  unfold k
  ring

def test (n : ℕ) (x : ℝ) := radius n x -
    (1/(1024*(center n)^2)) * ((x-center n)^4 * radius n x)

theorem test_int (n : ℕ) : Integrable (test n) law :=
  (radius_int _).sub ((moment_integrable _).const_mul _)

theorem test_mean (n : ℕ) (hn : 1 ≤ n) :
    (1017/1024)*R n ≤ ∫ x, test n x ∂law := by
  unfold test
  rw [integral_sub (radius_int n) ((moment_integrable n).const_mul _),
    integral_const_mul, central_moment, radius_mean]
  have hc : (3:ℝ)/2 ≤ center n := by
    unfold center order
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hp := center_pos n
  have hr := R_pos n
  field_simp
  linarith

end
end Spaced

namespace Spaced
open Real MeasureTheory Finset
noncomputable section

def spaced (s : Finset ℕ) : Prop :=
  ∀ m ∈ s, ∀ n ∈ s, m < n → √((m:ℝ)+2) + 8 ≤ √((n:ℝ)+2)

theorem test_le (n : ℕ) (x : ℝ) : test n x ≤ radius n x := by
  unfold test
  have := radius_nonneg n x
  exact sub_le_self _ (by positivity)

theorem location (n : ℕ) (x : ℝ) (ht : 0 < test n x) :
    |2*x-((n:ℝ)+2)| < 8*√((n:ℝ)+2) := by
  have hk := center_pos n
  have hr := radius_nonneg n x
  have hx : (x-center n)^4 < 1024*(center n)^2 := by
    by_contra! h
    have he : 1 ≤ 1/(1024*(center n)^2)*(x-center n)^4 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity),one_mul]
      exact h
    unfold test at ht
    linarith only [ht,mul_le_mul_of_nonneg_right he hr]
  have hsq : (x-center n)^2 < 32*center n := by
    by_contra! h
    have h' := pow_le_pow_left₀ (show 0 ≤ 32*center n by positivity) h 2
    linarith only [hx,h']
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  unfold center order at hsq
  linarith only [hsq]

theorem window_unique (s : Finset ℕ) (hs : spaced s) (x : ℝ)
    (m n : ℕ) (hm : m ∈ s) (hn : n ∈ s) (hmx : 0 < test m x) (hnx : 0 < test n x) :
    m = n := by
  have no (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hij : i < j)
      (hit : 0 < test i x) (hjt : 0 < test j x) : False := by
    have h1 := (abs_lt.mp (location i x hit)).2
    have h2 := (abs_lt.mp (location j x hjt)).1
    have h := mul_le_mul_of_nonneg_right (hs i hi j hj hij)
      (show 0 ≤ √((j:ℝ)+2) + √((i:ℝ)+2) by positivity)
    linarith only [h1,h2,h,Real.sq_sqrt (by positivity : (0:ℝ) ≤ (i:ℝ)+2),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ (j:ℝ)+2)]
  rcases lt_trichotomy m n with he|he|he
  · exact (no m n hm hn he hmx hnx).elim
  · exact he
  · exact (no n m hn hm he hnx hmx).elim

theorem window_bound (s : Finset ℕ) (hs : spaced s) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (x H : ℝ) (h0 : 0 ≤ H) (hp : ∀ n ∈ s, a n * radius n x ≤ H) :
    (∑ n ∈ s, a n * test n x) ≤ H := by
  by_cases h : ∃ n ∈ s, 0 < test n x
  · obtain ⟨n,hn,hx⟩ := h
    rw [← add_sum_erase _ _ hn]
    refine le_trans (add_le_of_nonpos_right ?_) ((mul_le_mul_of_nonneg_left
      (test_le n x) (ha n)).trans (hp n hn))
    refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (ha _) ?_
    obtain ⟨hne,his⟩ := mem_erase.mp hi
    exact le_of_not_gt fun h' => hne (window_unique s hs x i n his hn h' hx)
  push_neg at h
  exact le_trans (sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (ha _) (h i hi))) h0

end
end Spaced

namespace Spaced
noncomputable section
open Real
set_option maxHeartbeats 2000000

def moment (n : ℕ) : ℝ :=
  70 * (n : ℝ)^4 + 140 * (n : ℝ)^3 + 170 * (n : ℝ)^2 + 100 * (n : ℝ) + 24

def B (n : ℕ) : ℝ :=
  (2 : ℝ)^n * Real.Gamma ((n : ℝ)/2 + 1)^2 / (n.factorial : ℝ)

theorem B_pos (n : ℕ) : 0 < B n := by
  have hg : 0 < Real.Gamma ((n : ℝ)/2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold B
  exact div_pos (mul_pos (by positivity) (pow_pos hg 2)) hf

/-- Identification with the square of the radial first moment. -/
theorem radial_sq_eq_B (n : ℕ) :
    (Real.sqrt ((2 : ℝ)^n / (n.factorial : ℝ)) *
      Real.Gamma ((n : ℝ)/2 + 1))^2 = B n := by
  unfold B
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Advancing by two raises the gamma argument by one. -/
theorem B_step (n : ℕ) :
    ((n : ℝ) + 1) * B (n+2) = ((n : ℝ) + 2) * B n := by
  have hg : Real.Gamma (((n+2 : ℕ) : ℝ)/2 + 1) =
      ((n : ℝ)/2 + 1) * Real.Gamma ((n : ℝ)/2 + 1) := by
    rw [show ((n+2 : ℕ) : ℝ)/2 = (n : ℝ)/2 + 1 by push_cast; ring]
    exact Real.Gamma_add_one (by positivity)
  have hf : ((n+2).factorial : ℝ) =
      ((n : ℝ)+2) * ((n : ℝ)+1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ (n+1), Nat.factorial_succ n]
    push_cast
    ring
  have hp : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h2 : 0 < (n : ℝ) + 2 := by positivity
  unfold B
  rw [hg, hf, pow_add (2 : ℝ) n 2]
  field_simp

theorem B_one : B 1 = π/2 := by
  unfold B
  rw [Nat.factorial_one, Nat.cast_one,
    Real.Gamma_add_one (show (1 : ℝ)/2 ≠ 0 by norm_num),
    Real.Gamma_one_half_eq, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

theorem B_two : B 2 = 2 := by
  have h0 : B 0 = 1 := by simp [B]
  simpa [h0] using B_step 0

/-- The difference has nonnegative coefficients already at n = 0. -/
private theorem moment_step (n : ℕ) :
    ((n : ℝ)+1)^8 * moment (n+2) ≤ ((n : ℝ)+2)^8 * moment n := by
  have e : ((n : ℝ)+2)^8 * moment n - ((n : ℝ)+1)^8 * moment (n+2) =
      3000 + 20324*(n : ℝ) + 60606*(n : ℝ)^2 + 102244*(n : ℝ)^3 +
      107730*(n : ℝ)^4 + 74088*(n : ℝ)^5 + 33516*(n : ℝ)^6 +
      9672*(n : ℝ)^7 + 1620*(n : ℝ)^8 + 120*(n : ℝ)^9 := by
    unfold moment
    push_cast
    ring
  apply sub_nonneg.mp
  rw [e]
  positivity

private def GrowthAt (n : ℕ) : Prop :=
  π^4 * moment n / 1728 ≤ ((97/100) * B n)^8

private theorem growth_one : GrowthAt 1 := by
  have hp : (3.14 : ℝ)^4 ≤ π^4 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 4
  have h : (504 : ℝ)/1728 ≤ (97/200 : ℝ)^8 * π^4 := by
    calc
      _ ≤ (97/200 : ℝ)^8 * (3.14 : ℝ)^4 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  unfold GrowthAt
  rw [show moment 1 = 504 by norm_num [moment], B_one]
  calc
    _ = π^4 * (504/1728) := by ring
    _ ≤ π^4 * ((97/200)^8 * π^4) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem growth_two : GrowthAt 2 := by
  have hp : π^4 ≤ (3.15 : ℝ)^4 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
  unfold GrowthAt
  rw [show moment 2 = 3144 by norm_num [moment], B_two]
  calc
    _ ≤ (3.15 : ℝ)^4 * 3144 / 1728 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by norm_num)) (by norm_num)
    _ ≤ _ := by norm_num

private theorem growth_step (n : ℕ) (h : GrowthAt n) : GrowthAt (n+2) := by
  have hp : 0 < ((n : ℝ)+1)^8 := by positivity
  have e : ((n : ℝ)+2) * ((97/100) * B n) =
      ((n : ℝ)+1) * ((97/100) * B (n+2)) := by
    calc
      _ = (97/100) * (((n : ℝ)+2) * B n) := mul_left_comm _ _ _
      _ = (97/100) * (((n : ℝ)+1) * B (n+2)) := by rw [B_step]
      _ = _ := mul_left_comm _ _ _
  unfold GrowthAt at h ⊢
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = (π^4/1728) * (((n : ℝ)+1)^8 * moment (n+2)) := by ring
    _ ≤ (π^4/1728) * (((n : ℝ)+2)^8 * moment n) :=
      mul_le_mul_of_nonneg_left (moment_step n) (by positivity)
    _ = ((n : ℝ)+2)^8 * (π^4 * moment n / 1728) := by ring
    _ ≤ ((n : ℝ)+2)^8 * ((97/100) * B n)^8 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow, e]

private theorem growth_pair (m : ℕ) : GrowthAt (m+1) ∧ GrowthAt (m+2) := by
  induction m with
  | zero => exact ⟨growth_one, growth_two⟩
  | succ m ih => exact ⟨ih.2, growth_step (m+1) ih.1⟩

/-- This implication assumes the stated eighth-power estimate for the
number state. Its conclusion concerns every positive level. -/
theorem diagonal (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 0 ≤ d)
    (h : d^8 ≤ Real.pi^4 * moment n / 1728) :
    d ≤ (97/100) * B n := by
  have hg : GrowthAt n := by
    cases n with
    | zero => omega
    | succ m => exact (growth_pair m).1
  have hb : 0 ≤ (97/100) * B n := mul_nonneg (by norm_num) (B_pos n).le
  exact (pow_le_pow_iff_left₀ hd hb (show (8 : ℕ) ≠ 0 by decide)).mp (h.trans hg)

end
end Spaced

namespace Spaced
open Real MeasureTheory
noncomputable section

def tau := 2 * π
theorem tau_pos : 0 < tau := by unfold tau; positivity

def avg (f : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..tau, f x) / tau

theorem avg_const (a : ℝ) : avg (fun _ => a) = a := by
  have h := tau_pos
  rw [avg, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), add_div]

theorem avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), sub_div]

theorem avg_mul (a : ℝ) (f : ℝ → ℝ) : avg (fun x => a * f x) = a * avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  apply div_le_div_of_nonneg_right _ tau_pos.le
  exact intervalIntegral.integral_mono tau_pos.le (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h

theorem cos_avg : avg Real.cos = 0 := by simp [avg, tau, integral_cos]

theorem cos_avg_two : avg (fun x => Real.cos x ^ 2) = 1/2 := by
  simp [avg, tau, integral_cos_sq]
  have := Real.pi_pos
  field_simp

end
end Spaced

namespace Spaced
open Real MeasureTheory Finset
noncomputable section

theorem avg_sum (s : Finset ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) :
    avg (fun x => ∑ n ∈ s, f n x) = ∑ n ∈ s, avg (f n) := by
  unfold avg
  rw [intervalIntegral.integral_finset_sum (fun n _ => (hf n).intervalIntegrable _ _),
    Finset.sum_div]

theorem phase_zero (k : ℤ) (hk : k ≠ 0) (a : ℝ) :
    avg (fun x => cos (a + (k:ℝ)*x)) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have he (x : ℝ) : HasDerivAt (fun y => sin (a+(k:ℝ)*y) / (k:ℝ))
      (cos (a+(k:ℝ)*x)) x := by
    have h := ((((hasDerivAt_id' x).const_mul (k:ℝ)).const_add a).sin).div_const (k:ℝ)
    simpa only [mul_one, mul_div_cancel_right₀ _ hk'] using h
  unfold avg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    ((show Continuous (fun x => cos (a + (k:ℝ)*x)) by fun_prop).intervalIntegrable _ _)]
  simp [tau, Real.sin_add_int_mul_two_pi]

theorem harmonic_two (k : ℤ) (hk : k ≠ 0) (a : ℝ) :
    avg (fun x => cos (a + (k:ℝ)*x)^2) = 1/2 := by
  have h := phase_zero (2*k) (mul_ne_zero (by norm_num) hk) (2*a)
  have e (x : ℝ) : cos (2*a + ((2*k : ℤ) : ℝ)*x) =
      2*cos (a+(k:ℝ)*x)^2 - 1 := by
    push_cast
    rw [← Real.cos_two_mul]
    congr 1
    ring
  simp_rw [e] at h
  rw [avg_sub (by fun_prop) continuous_const, avg_const, avg_mul] at h
  linarith

theorem harmonic_four (k : ℤ) (hk : k ≠ 0) (a : ℝ) :
    avg (fun x => cos (a + (k:ℝ)*x)^4) = 3/8 := by
  have h := harmonic_two (2*k) (mul_ne_zero (by norm_num) hk) (2*a)
  have e (x : ℝ) : cos (2*a + ((2*k : ℤ) : ℝ)*x)^2 =
      4*cos (a+(k:ℝ)*x)^4 - 4*cos (a+(k:ℝ)*x)^2 + 1 := by
    push_cast
    rw [show 2*a+2*(k:ℝ)*x = 2*(a+(k:ℝ)*x) by ring, Real.cos_two_mul]
    ring
  simp_rw [e] at h
  rw [avg_add (by fun_prop) continuous_const,avg_sub (by fun_prop) (by fun_prop),
    avg_const, avg_mul, avg_mul, harmonic_two k hk a] at h
  linarith

theorem cosine_poly (x : ℝ) (hx : |x| ≤ 1) :
    |x| ≤ 1/3 + (3/4)*x^2 - (1/4)*(x^4 - (8/9)*x^2 + 16/81) := by
  have h1 := pow_le_pow_left₀ (by positivity) (add_le_add_left hx (2/3)) 2
  have h2 : 0 ≤ 3 - (2/3+|x|)^2 := by linarith only [h1]
  have h := mul_nonneg h2 (sq_nonneg (|x|-2/3))
  have e : 0 ≤ 3*(|x|-2/3)^2 - (|x|^2-4/9)^2 := by linarith only [h]
  rw [sub_sq, sq_abs] at e
  linarith only [e]

theorem cos_abs_bound (k : ℤ) (hk : k ≠ 0) (a : ℝ) :
    avg (fun x => |cos (a+(k:ℝ)*x)|) ≤ 17/25 := by
  let f := fun x => cos (a+(k:ℝ)*x)
  have h : avg (fun x => |f x|) ≤ avg (fun x => 1/3 + (3/4)*f x^2 -
      (1/4)*(f x^4 - (8/9)*f x^2 + 16/81)) := by
    have hf : Continuous f := by unfold f; fun_prop
    exact avg_mono hf.abs (by fun_prop) fun x => cosine_poly _ (abs_cos_le_one _)
  unfold f at h
  rw [avg_sub (by fun_prop) (by fun_prop), avg_add continuous_const (by fun_prop),
    avg_const, avg_mul, avg_mul, avg_add (by fun_prop) continuous_const,
    avg_sub (by fun_prop) (by fun_prop),avg_const, avg_mul,
    harmonic_two k hk a, harmonic_four k hk a] at h
  linarith

end
end Spaced

namespace Spaced
open Real MeasureTheory Finset
noncomputable section

/-- Amplitudes a and initial phases p for a finite Fock vector. -/
def arg (p : ℕ → ℝ) (n : ℕ) (θ : ℝ) := p n + (n:ℝ)*θ
def unit (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
def amplitude (s : Finset ℕ) (a p : ℕ → ℝ) (x θ : ℝ) : ℂ :=
  ∑ n ∈ s, ((a n * radius n x : ℝ):ℂ) * unit (arg p n θ)

def husimiRing (s : Finset ℕ) (a p : ℕ → ℝ) (x : ℝ) :=
  avg (fun θ => ‖amplitude s a p x θ‖)

theorem unit_norm (x : ℝ) : ‖unit x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem unit_sub (x y : ℝ) : unit x * unit (-y) = unit (x-y) := by
  unfold unit
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_eq_add_neg]

theorem cos_diff (m n : ℕ) (p : ℕ → ℝ) :
    avg (fun θ => cos (arg p n θ - arg p m θ)) = if n=m then 1 else 0 := by
  split_ifs with he
  · simp [he,avg_const]
  have h : (n:ℤ)-m ≠ 0 := by omega
  have e (θ : ℝ) : arg p n θ - arg p m θ = p n - p m + (((n:ℤ)-m:ℤ):ℝ)*θ := by
    unfold arg
    push_cast
    ring
  simp_rw [e]
  exact phase_zero _ h _

theorem projection (s : Finset ℕ) (a p : ℕ → ℝ) (x θ : ℝ) (m : ℕ) :
    (∑ n ∈ s, a n * radius n x * cos (arg p n θ - arg p m θ)) ≤
      ‖amplitude s a p x θ‖ := by
  have h := Complex.re_le_norm (amplitude s a p x θ * unit (-(arg p m θ)))
  rw [norm_mul,unit_norm,mul_one] at h
  refine le_trans (le_of_eq ?_) h
  unfold amplitude
  rw [sum_mul, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_assoc _ (unit _), unit_sub, Complex.re_ofReal_mul]
  exact congrArg (fun y => a n * radius n x * y) (Complex.exp_ofReal_mul_I_re _).symm

theorem amp_cont (s : Finset ℕ) (a p : ℕ → ℝ) (x : ℝ) :
    Continuous (amplitude s a p x) := by
  unfold amplitude arg unit
  fun_prop

theorem ring_extract (s : Finset ℕ) (a p : ℕ → ℝ) (x : ℝ) (m : ℕ) (hm : m ∈ s) :
    a m * radius m x ≤ husimiRing s a p x := by
  let f := fun n θ => a n * radius n x * cos (arg p n θ - arg p m θ)
  have hc (n : ℕ) : Continuous (f n) := by unfold f arg; fun_prop
  have h := avg_mono (continuous_finset_sum s (fun n _ => hc n)) (amp_cont s a p x).norm
    (fun θ => projection s a p x θ m)
  rw [avg_sum s f hc] at h
  unfold f at h
  simp_rw [avg_mul,cos_diff,mul_ite,mul_one,mul_zero] at h
  simpa [hm,husimiRing] using h

theorem ring_nonneg (s : Finset ℕ) (a p : ℕ → ℝ) (x : ℝ) : 0 ≤ husimiRing s a p x := by
  rw [← avg_const 0]
  exact avg_mono continuous_const (amp_cont s a p x).norm (fun _ => norm_nonneg _)

theorem ring_upper (s : Finset ℕ) (a p : ℕ → ℝ) (x : ℝ) :
    husimiRing s a p x ≤ ∑ n ∈ s, |a n| * radius n x := by
  rw [← avg_const (∑ n ∈ s, |a n| * radius n x)]
  refine avg_mono (amp_cont s a p x).norm continuous_const fun θ => ?_
  refine le_trans (norm_sum_le _ _) (le_of_eq (sum_congr rfl fun n _ => ?_))
  rw [norm_mul, unit_norm,mul_one, Complex.norm_real, Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (radius_nonneg n x)]

end
end Spaced

namespace Spaced
open Real MeasureTheory Finset
noncomputable section

def total (s : Finset ℕ) (a : ℕ → ℝ) := ∑ n ∈ s, a n * R n

/-- The conjectured upper bound, before normalizing the state vector. -/
def heterodyne (s : Finset ℕ) (a p : ℕ → ℝ) := (∫ x, husimiRing s a p x ∂law)^2

theorem continuous_radius (n : ℕ) : Continuous (radius n) := by
  have hp : 0 ≤ order n := by unfold order; positivity
  unfold radius
  fun_prop (disch := intros; positivity)

theorem ring_cont (s : Finset ℕ) (a p : ℕ → ℝ) :
    Continuous (husimiRing s a p) := by
  let F := fun x θ => ‖amplitude s a p x θ‖
  have h : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F amplitude unit arg
    apply Continuous.norm
    refine continuous_finset_sum _ (fun n _ => ?_)
    have hr := continuous_radius n
    fun_prop
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h 0 tau).div_const _

theorem ring_int (s : Finset ℕ) (a p : ℕ → ℝ) : Integrable (husimiRing s a p) law := by
  refine (integrable_finset_sum s (fun n _ => (radius_int n).const_mul |a n|)).mono'
    (ring_cont s a p).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ring_nonneg _ _ _ _)]
  exact ring_upper _ _ _ _

theorem recover_sub (s t : Finset ℕ) (hst : s ⊆ t) (hs : spaced s) (he : ∀ n ∈ s, 1 ≤ n)
    (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    1017/1024 * total s a ≤ ∫ x, husimiRing t a p x ∂law := by
  have h := integral_mono (integrable_finset_sum s (fun n _ => (test_int n).const_mul (a n)))
    (ring_int t a p) (fun x => window_bound s hs a ha x _ (ring_nonneg t a p x)
      (fun i hi => ring_extract t a p x i (hst hi)))
  rw [integral_finset_sum _ (fun n _ => (test_int n).const_mul (a n))] at h
  unfold total
  rw [mul_sum]
  refine le_trans (sum_le_sum fun n hn => ?_) h
  rw [integral_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (test_mean n (he n hn)) (ha n)

theorem recover (s : Finset ℕ) (hs : spaced s) (he : ∀ n ∈ s, 1 ≤ n)
    (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    1017/1024 * total s a ≤ ∫ x, husimiRing s a p x ∂law :=
  recover_sub s s (by exact fun _ h => h) hs he a p ha

theorem lower_bound (s : Finset ℕ) (hs : spaced s) (he : ∀ n ∈ s, 1 ≤ n)
    (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (1017/1024)^2 * (total s a)^2 ≤ heterodyne s a p := by
  have ht : 0 ≤ total s a := sum_nonneg fun n _ => mul_nonneg (ha n) (R_pos n).le
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (recover s hs he a p ha) 2

end
end Spaced

namespace Spaced
open Real MeasureTheory Finset
noncomputable section

/-- A real radial matrix indexed by two photon numbers and a radial variable. -/
abbrev Family := ℕ → ℕ → ℝ → ℝ

def cost (d : Family) (n m : ℕ) : ℝ := ∫ x, |d n m x| ∂law

/-- The inputs from one-level and bilinear estimates are kept explicit.
The diagonal is the fourth-moment estimate for Laguerre polynomials.
The off-diagonal is the non-sharp single-mode bilinear estimate. -/
structure Estimates (s : Finset ℕ) (d : Family) : Prop where
  integrable : ∀ n ∈ s, ∀ m ∈ s, Integrable (d n m) law
  one : ∀ n ∈ s, cost d n n ^ 8 ≤ π^4 * moment n / 1728
  two : ∀ n ∈ s, ∀ m ∈ s, n ≠ m → cost d n m ≤ √2 * R n * R m

def phase (p : ℕ → ℝ) (n m : ℕ) (θ : ℝ) := cos (arg p n θ - arg p m θ)
def lossFactor (p : ℕ → ℝ) (n m : ℕ) : ℝ := avg (fun θ => |phase p n m θ|)

theorem loss_same (p : ℕ → ℝ) (n : ℕ) : lossFactor p n n = 1 := by
  simp [lossFactor,phase,avg_const]

theorem loss_other (p : ℕ → ℝ) (n m : ℕ) (hne : n ≠ m) :
    lossFactor p n m ≤ 17/25 := by
  have h : (n:ℤ)-m ≠ 0 := by omega
  have e (θ : ℝ) : arg p n θ - arg p m θ = p n - p m + (((n:ℤ)-m:ℤ):ℝ)*θ := by
    unfold arg
    push_cast
    ring
  unfold lossFactor phase
  simp_rw [e]
  exact cos_abs_bound _ h _

theorem loss_nonneg (p : ℕ → ℝ) (n m : ℕ) : 0 ≤ lossFactor p n m := by
  unfold lossFactor phase arg
  rw [← avg_const 0]
  exact avg_mono continuous_const (by fun_prop) fun _ => abs_nonneg _

theorem entry_bound (s : Finset ℕ) (d : Family)
    (hd : Estimates s d) (p : ℕ → ℝ) (n m : ℕ) (hn : n ∈ s) (hm : m ∈ s) (he : n = m → 1 ≤ n) :
    cost d n m * lossFactor p n m ≤ (97/100)*(R n * R m) := by
  have hc : 0 ≤ cost d n m := integral_nonneg (fun x => abs_nonneg _)
  by_cases h : n = m
  · subst m
    rw [loss_same, mul_one, ← pow_two]
    have eq : R n ^ 2 = B n := radial_sq_eq_B n
    rw [eq]
    exact diagonal n (he rfl) _ hc (hd.one n hn)
  refine le_trans (mul_le_mul (hd.two n hn m hm h) (loss_other p n m h)
    (loss_nonneg p n m) (by have := R_pos n; have := R_pos m; positivity)) ?_
  have hp : √(2:ℝ) ≤ 17/12 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hq : (√(2:ℝ)) * (17/25) ≤ 97/100 := by linarith only [hp]
  linarith only [mul_le_mul_of_nonneg_right hq (mul_nonneg (R_pos n).le (R_pos m).le)]

def output (s : Finset ℕ) (a p : ℕ → ℝ) (d : Family) (x θ : ℝ) :=
  ∑ n ∈ s, ∑ m ∈ s, (a n * a m * d n m x) * phase p n m θ

def wRing (s : Finset ℕ) (a p : ℕ → ℝ) (d : Family) (x : ℝ) :=
  avg fun θ => |output s a p d x θ|

def envelope (a p : ℕ → ℝ) (d : Family) (n m : ℕ) (x : ℝ) :=
  (a n*a m*lossFactor p n m) * |d n m x|

theorem ring_majorant (s : Finset ℕ) (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (d : Family) (x : ℝ) :
    wRing s a p d x ≤ ∑ n ∈ s, ∑ m ∈ s, envelope a p d n m x := by
  let f := fun n m θ => |(a n*a m*d n m x)*phase p n m θ|
  have hc (n m : ℕ) : Continuous (f n m) := by unfold f phase arg; fun_prop
  have hg (n : ℕ) : Continuous (fun θ => ∑ m ∈ s, f n m θ) :=
    continuous_finset_sum s (fun m _ => hc n m)
  have ht : Continuous (fun θ => |output s a p d x θ|) := by
    unfold output phase arg
    fun_prop
  have h : wRing s a p d x ≤ avg (fun θ => ∑ n ∈ s, ∑ m ∈ s, f n m θ) := by
    refine avg_mono ht (continuous_finset_sum s fun n _ => hg n) fun θ => ?_
    unfold output
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun n _ => abs_sum_le_sum_abs _ _
  rw [avg_sum s _ hg] at h
  refine le_trans h (le_of_eq (sum_congr rfl fun n _ => ?_))
  rw [avg_sum s (f n) (hc n)]
  refine sum_congr rfl fun m _ => ?_
  unfold f envelope lossFactor
  simp_rw [abs_mul, abs_of_nonneg (ha n),abs_of_nonneg (ha m)]
  rw [avg_mul]
  ring

end
end Spaced

namespace Spaced
open Real MeasureTheory Finset
noncomputable section

def wigner (s : Finset ℕ) (a p : ℕ → ℝ) (d : Family) :=
  ∫ x, wRing s a p d x ∂law

theorem envelope_int (s : Finset ℕ) (a p : ℕ → ℝ) (d : Family) (hd : Estimates s d)
    (n m : ℕ) (hn : n ∈ s) (hm : m ∈ s) :
    Integrable (envelope a p d n m) law :=
  (hd.integrable n hn m hm).abs.const_mul _

theorem wRing_cont (s : Finset ℕ) (a p : ℕ → ℝ) (d : Family)
    (hc : ∀ n, ∀ m, Continuous (d n m)) : Continuous (wRing s a p d) := by
  let F := fun x θ => |output s a p d x θ|
  have h : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F output phase arg
    apply Continuous.abs
    refine continuous_finset_sum _ fun n _ => continuous_finset_sum _ fun m _ => ?_
    have h' := hc n m
    fun_prop
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h 0 tau).div_const _

theorem wRing_nonneg (s : Finset ℕ) (a p : ℕ → ℝ) (d : Family) (x : ℝ) :
    0 ≤ wRing s a p d x := by
  have h : Continuous (fun θ => |output s a p d x θ|) := by
    unfold output phase arg
    fun_prop
  rw [← avg_const 0]
  exact avg_mono continuous_const h (fun _ => abs_nonneg _)

theorem wRing_int (s : Finset ℕ) (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (d : Family)
    (hc : ∀ n, ∀ m, Continuous (d n m)) (hd : Estimates s d) :
    Integrable (wRing s a p d) law := by
  refine (integrable_finset_sum s (fun n hn => integrable_finset_sum s
    (fun m hm => envelope_int s a p d hd n m hn hm))).mono'
    (wRing_cont s a p d hc).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (wRing_nonneg _ _ _ _ _)]
  exact ring_majorant s a p ha d x

theorem majorize (s : Finset ℕ) (a p r : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (d : Family)
    (hc : ∀ n, ∀ m, Continuous (d n m)) (hd : Estimates s d)
    (hr : ∀ n ∈ s, ∀ m ∈ s, cost d n m * lossFactor p n m ≤ (97/100)*(r n * r m)) :
    wigner s a p d ≤ (97/100) * (∑ n ∈ s, a n * r n) ^ 2 := by
  have hi := envelope_int s a p d hd
  have hrow (n : ℕ) (hn : n ∈ s) :=
    integrable_finset_sum s (fun m hm => hi n m hn hm)
  have h := integral_mono (wRing_int s a p ha d hc hd)
    (integrable_finset_sum s hrow) (ring_majorant s a p ha d)
  rw [integral_finset_sum _ hrow] at h
  rw [pow_two, sum_mul, mul_sum]
  refine le_trans h (sum_le_sum fun n hn => ?_)
  rw [integral_finset_sum _ (fun m hm => hi n m hn hm),mul_sum, mul_sum]
  refine sum_le_sum fun m hm => ?_
  unfold envelope
  rw [integral_const_mul]
  have hnm := hr n hn m hm
  unfold cost at hnm
  linarith only [mul_le_mul_of_nonneg_left hnm (mul_nonneg (ha n) (ha m))]

theorem upper_bound (s : Finset ℕ) (he : ∀ n ∈ s, 1 ≤ n)
    (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (d : Family)
    (hc : ∀ n, ∀ m, Continuous (d n m)) (hd : Estimates s d) :
    wigner s a p d ≤ (97/100) * total s a ^ 2 :=
  majorize s a p R ha d hc hd fun n hn m hm => entry_bound s d hd p n m hn hm (fun _ => he n hn)

/-- A quantitative comparison for an arbitrary finite number of positive levels.
Only the two radial estimates and regularity enter from the Wigner side. -/
theorem comparison (s : Finset ℕ) (hs : spaced s) (he : ∀ n ∈ s, 1 ≤ n)
    (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (d : Family)
    (hc : ∀ n, ∀ m, Continuous (d n m)) (hd : Estimates s d) :
    wigner s a p d ≤ (123/125) * heterodyne s a p := by
  have h1 := upper_bound s he a p ha d hc hd
  have h2 := lower_bound s hs he a p ha
  linarith only [h1,h2,sq_nonneg (total s a)]

theorem strict (s : Finset ℕ) (hs : spaced s) (he : ∀ n ∈ s, 1 ≤ n)
    (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hne : ∃ n ∈ s, 0 < a n)
    (d : Family) (hc : ∀ n, ∀ m, Continuous (d n m)) (hd : Estimates s d) :
    wigner s a p d < heterodyne s a p := by
  obtain ⟨n,hn,h⟩ := hne
  have ht : 0 < total s a := sum_pos' (fun i _ => mul_nonneg (ha i) (R_pos i).le)
    ⟨n,hn, mul_pos h (R_pos n)⟩
  have hl := lower_bound s hs he a p ha
  have hu := comparison s hs he a p ha d hc hd
  linarith only [hl,hu,pow_pos ht 2]

end
end Spaced

namespace Spaced
open Real MeasureTheory Finset
noncomputable section

/-- A finite ensemble. Square roots of the mixture weights are absorbed
into the amplitudes. Each row i has a support s i and phases p i. -/
structure Ensemble where
  index : Finset ℕ
  s : ℕ → Finset ℕ
  a : ℕ → ℕ → ℝ
  p : ℕ → ℕ → ℝ
  nonneg : ∀ i n, 0 ≤ a i n

namespace Ensemble

variable (e : Ensemble)

def intensity (i : ℕ) (x θ : ℝ) :=
  ‖amplitude (e.s i) (e.a i) (e.p i) x θ‖

def h (x θ : ℝ) := √(∑ i ∈ e.index, (e.intensity i x θ)^2)

def hRing (x : ℝ) := avg (e.h x)

def H : ℝ := (∫ x, e.hRing x ∂law)^2

def w (d : Family) (x θ : ℝ) :=
  ∑ i ∈ e.index, output (e.s i) (e.a i) (e.p i) d x θ

def wAbs (d : Family) (x : ℝ) := avg (fun θ => |e.w d x θ|)

def W (d : Family) := ∫ x, e.wAbs d x ∂law

theorem intensity_cont (i : ℕ) : Continuous (Function.uncurry (e.intensity i)) := by
  unfold Function.uncurry intensity amplitude unit arg
  apply Continuous.norm
  refine continuous_finset_sum _ fun n _ => ?_
  have hr := continuous_radius n
  fun_prop

theorem h_cont : Continuous (Function.uncurry e.h) := by
  unfold Function.uncurry h
  exact (continuous_finset_sum e.index fun i _ => (e.intensity_cont i).pow 2).sqrt

theorem h_angle (x : ℝ) : Continuous (e.h x) :=
  by
    unfold h
    refine (continuous_finset_sum e.index fun i _ => ?_).sqrt
    exact (show Continuous (e.intensity i x) from (amp_cont _ _ _ _).norm).pow 2

theorem hRing_cont : Continuous e.hRing :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) e.h_cont 0 tau).div_const _

theorem h_nonneg (x : ℝ) : 0 ≤ e.hRing x := by
  rw [← avg_const 0]
  exact avg_mono continuous_const (e.h_angle x) fun _ => sqrt_nonneg _

theorem h_bound (x : ℝ) :
    e.hRing x ≤ ∑ i ∈ e.index, husimiRing (e.s i) (e.a i) (e.p i) x := by
  have hc (i : ℕ) : Continuous (e.intensity i x) := (amp_cont _ _ _ _).norm
  have he : e.hRing x ≤ avg (fun θ => ∑ i ∈ e.index, e.intensity i x θ) := by
    refine avg_mono (e.h_angle x) (continuous_finset_sum _ fun i _ => hc i) fun θ => ?_
    have hn (i : ℕ) : 0 ≤ e.intensity i x θ := norm_nonneg _
    apply (sqrt_le_left (sum_nonneg (fun i _ => hn i))).mpr
    rw [pow_two, sum_mul]
    exact sum_le_sum fun i hi => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) hi) (hn i)
  rw [avg_sum _ _ hc] at he
  exact he

theorem h_int : Integrable e.hRing law := by
  refine (integrable_finset_sum e.index (fun i _ => ring_int (e.s i) (e.a i) (e.p i))).mono'
    e.hRing_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (e.h_nonneg x)]
  exact e.h_bound x

theorem w_cont (d : Family) (hc : ∀ n, ∀ m, Continuous (d n m)) :
    Continuous (Function.uncurry (e.w d)) := by
  unfold Function.uncurry w output phase arg
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun n _ =>
    continuous_finset_sum _ fun m _ => ?_
  have hf := hc n m
  fun_prop

theorem wAbs_cont (d : Family) (hc : ∀ n, ∀ m, Continuous (d n m)) :
    Continuous (e.wAbs d) := by
  let F := fun x θ => |e.w d x θ|
  have hv : Continuous (Function.uncurry F) := (e.w_cont d hc).abs
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hv 0 tau).div_const _

theorem wAbs_nonneg (d : Family) (x : ℝ) : 0 ≤ e.wAbs d x := by
  have hc : Continuous (fun θ => |e.w d x θ|) := by
    unfold w output phase arg
    fun_prop
  rw [← avg_const 0]
  exact avg_mono continuous_const hc fun _ => abs_nonneg _

theorem wAbs_le (d : Family) (x : ℝ) :
    e.wAbs d x ≤ ∑ i ∈ e.index, wRing (e.s i) (e.a i) (e.p i) d x := by
  let f := fun i θ => |output (e.s i) (e.a i) (e.p i) d x θ|
  have hc (i : ℕ) : Continuous (f i) := by unfold f output phase arg; fun_prop
  have h : e.wAbs d x ≤ avg (fun θ => ∑ i ∈ e.index, f i θ) := by
    refine avg_mono ?_ (continuous_finset_sum _ fun i _ => hc i)
      (fun _ => abs_sum_le_sum_abs _ _)
    unfold w output phase arg
    fun_prop
  rw [avg_sum _ _ hc] at h
  exact h

end Ensemble
end
end Spaced

namespace Spaced.Ensemble
open Real MeasureTheory Finset
noncomputable section

variable (e : Ensemble)

def row (i : ℕ) := ∫ x, husimiRing (e.s i) (e.a i) (e.p i) x ∂law

def length := √(∑ i ∈ e.index, (e.row i)^2)

theorem point_mix (x θ : ℝ) :
    ∑ i ∈ e.index, e.row i * e.intensity i x θ ≤ e.length * e.h x θ := by
  unfold length h
  rw [← sqrt_mul (by positivity)]
  exact le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem angle_mix (x : ℝ) :
    ∑ i ∈ e.index, e.row i * husimiRing (e.s i) (e.a i) (e.p i) x ≤
        e.length * e.hRing x := by
  let f := fun i θ => e.row i * e.intensity i x θ
  have hc (i : ℕ) : Continuous (f i) :=
    continuous_const.mul (show Continuous (e.intensity i x) from (amp_cont _ _ _ _).norm)
  have hh : avg (fun θ => ∑ i ∈ e.index, f i θ) ≤ avg (fun θ => e.length * e.h x θ) :=
    avg_mono (continuous_finset_sum _ fun i _ => hc i) (continuous_const.mul (e.h_angle x))
      (e.point_mix x)
  rw [avg_sum _ _ hc, avg_mul] at hh
  unfold f at hh
  simp_rw [avg_mul] at hh
  exact hh

theorem mix_lower :
    ∑ i ∈ e.index, heterodyne (e.s i) (e.a i) (e.p i) ≤ e.H := by
  have hi (i : ℕ) (_ : i ∈ e.index) := (ring_int (e.s i) (e.a i) (e.p i)).const_mul (e.row i)
  have h := integral_mono (integrable_finset_sum _ hi) (e.h_int.const_mul _) e.angle_mix
  rw [integral_finset_sum _ hi,integral_const_mul] at h
  simp_rw [integral_const_mul] at h
  have he : e.length ^ 2 = ∑ i ∈ e.index, e.row i * e.row i := by
    unfold length
    rw [sq_sqrt (by positivity)]
    simp only [sq]
  change ∑ i ∈ e.index, e.row i * e.row i ≤ e.length * _ at h
  rw [← he] at h
  change ∑ i ∈ e.index, (e.row i)^2 ≤ _
  simp_rw [pow_two]
  rw [← he]
  unfold H
  nlinarith only [h,sq_nonneg (e.length - ∫ x, e.hRing x ∂law)]

theorem mix_upper (d : Family) (hc : ∀ n, ∀ m, Continuous (d n m))
    (hd : ∀ i ∈ e.index, Estimates (e.s i) d) :
    e.W d ≤ ∑ i ∈ e.index, wigner (e.s i) (e.a i) (e.p i) d := by
  have hi (i : ℕ) (h : i ∈ e.index) :=
    wRing_int (e.s i) (e.a i) (e.p i) (e.nonneg i) d hc (hd i h)
  have ht : Integrable (e.wAbs d) law := by
    refine (integrable_finset_sum e.index hi).mono' (e.wAbs_cont d hc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (e.wAbs_nonneg d x)]
    exact e.wAbs_le d x
  have h := integral_mono ht (integrable_finset_sum e.index hi) (e.wAbs_le d)
  rw [integral_finset_sum _ hi] at h
  exact h

theorem comparison_mix (hs : ∀ i ∈ e.index, spaced (e.s i))
    (he : ∀ i ∈ e.index, ∀ n ∈ e.s i, 1 ≤ n)
    (d : Family) (hc : ∀ n, ∀ m, Continuous (d n m))
    (hd : ∀ i ∈ e.index, Estimates (e.s i) d) :
    e.W d ≤ (123/125) * e.H := by
  apply (e.mix_upper d hc hd).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e.mix_lower (by norm_num : (0:ℝ) ≤ 123/125))
  rw [mul_sum]
  exact sum_le_sum fun i hi =>
    comparison _ (hs i hi) (he i hi) _ _ (e.nonneg i) d hc (hd i hi)

end
end Spaced.Ensemble

namespace Spaced
open Real MeasureTheory
noncomputable section

/-- Coefficients of multiplication by powers of (u-c) in the monic basis. -/
def walk (l i : ℕ) (c : ℝ) : ℕ → ℕ → ℝ
  | 0, j => if i = j then 1 else 0
  | p+1, j => walk l i c p (j+1) +
      (2*(j:ℝ)+l+1-c) * walk l i c p j +
      (j:ℝ)*(j+l) * walk l i c p (j-1)

def mid (l i : ℕ) : ℝ := 2*(i:ℝ)+l+1
def spread (l i : ℕ) : ℝ := 2*(i:ℝ)*(i+l)+2*i+l+1

theorem spread_pos (l i : ℕ) : 0 < spread l i := by unfold spread; positivity

theorem walk_two (l i : ℕ) : walk l i (mid l i) 2 i = spread l i := by
  match i with
  | 0 => simp [walk,mid,spread]; ring
  | 1 => norm_num [walk,mid,spread]; ring
  | k+2 =>
    simp [walk,mid,spread, Nat.add_assoc]
    ring

theorem walk_four (i : ℕ) : walk 0 i 0 4 i = moment i := by
  match i with
  | 0 => norm_num [walk,moment]
  | 1 => norm_num [walk,moment]
  | 2 => norm_num [walk,moment]
  | 3 => norm_num [walk,moment]
  | k+4 =>
    simp [walk,moment,Nat.add_assoc]
    ring

end
end Spaced

namespace Spaced
open Real
noncomputable section

private def baseLower (n : ℕ) : Prop :=
  (6/5)*((n:ℝ)+1) ≤ (B n)^2

private theorem baseNext (n : ℕ) (hn : baseLower n) : baseLower (n+2) := by
  unfold baseLower at hn ⊢
  have hp : 0 < ((n:ℝ)+1)^2 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← mul_pow,B_step,mul_pow]
  push_cast
  have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ ((n:ℝ)+2)^2 by positivity)
  linarith only [h, Nat.cast_nonneg (α := ℝ) n]

theorem B_lower (n : ℕ) (h : 1 ≤ n) : (6/5)*((n:ℝ)+1) ≤ (B n)^2 := by
  have hb (k : ℕ) : baseLower (k+1) ∧ baseLower (k+2) := by
    induction k with
    | zero =>
      unfold baseLower
      norm_num [B_one,B_two]
      nlinarith only [Real.pi_gt_d2]
    | succ k ih => exact ⟨ih.2,baseNext (k+1) ih.1⟩
  cases n with
  | zero => omega
  | succ k => exact (hb k).1

theorem two_bound (l i : ℕ) (D : ℝ) (hD : D^2 ≤ π * √(spread l i) / 2) :
    D ≤ √2 * R i * R (i+l) := by
  have hb (k : ℕ) : R k ^ 2 = B k := radial_sq_eq_B k
  by_cases hi : i = 0
  · subst i
    have hb0 : R 0 = 1 := by simp [R,center,order,scale]
    have hm : (l:ℝ)+1 ≤ (B l)^2 := by
      by_cases hl : l = 0
      · simp [hl,B]
      · linarith only [B_lower l (by omega),Nat.cast_nonneg (α := ℝ) l]
    have hx : π ^ 2 ≤ (3.15:ℝ)^2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le _
    have he : (π * √(spread l 0) / 2)^2 ≤ (2 * B l)^2 := by
      rw [div_pow, mul_pow, sq_sqrt (spread_pos _ _).le]
      have hk := mul_le_mul_of_nonneg_right hx (spread_pos l 0).le
      simp only [spread,Nat.cast_zero,mul_zero,zero_mul,zero_add] at hk ⊢
      linarith only [hm,hk,Nat.cast_nonneg (α := ℝ) l]
    have hq := le_of_sq_le_sq he (by have := B_pos l; positivity)
    rw [Nat.zero_add, hb0, mul_one]
    apply le_of_sq_le_sq _ (by have := R_pos l; positivity)
    rw [mul_pow,sq_sqrt (by norm_num),hb]
    exact hD.trans hq
  have hn := B_lower i (by omega)
  have hm := B_lower (i+l) (by omega)
  have hp := mul_le_mul hn hm (by positivity) (by positivity)
  have hx : π ^ 2 ≤ (3.15:ℝ)^2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le _
  have hv := spread_pos l i
  have he : (π * √(spread l i) / 2)^2 ≤ (2 * B i * B (i+l))^2 := by
    rw [div_pow, mul_pow, sq_sqrt hv.le]
    have hk := mul_le_mul_of_nonneg_right hx hv.le
    unfold spread at hk ⊢
    push_cast at hp
    linarith only [hp,hk,Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) l,
      show 0 ≤ (i:ℝ)*l by positivity, sq_nonneg (i:ℝ)]
  have hq := le_of_sq_le_sq he (by have := B_pos i; have := B_pos (i+l); positivity)
  have hq' := hD.trans hq
  apply le_of_sq_le_sq _ (by have := R_pos i; have := R_pos (i+l); positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by norm_num), hb, hb]
  exact hq'

end
end Spaced

namespace Spaced
open Real MeasureTheory
noncomputable section

theorem young_point (g w t u : ℝ) (hp : 0 < w) :
    (2*t)*(exp (-u/2) * |g|) ≤ exp (-u) * (g^2*w) + t^2 * (1/w) := by
  have hs := sq_nonneg (exp (-u/2) * |g| * w - t)
  have e : exp (-u/2)^2 = exp (-u) := by
    rw [sq, ← exp_add]
    ring_nf
  rw [sub_sq, mul_pow, mul_pow, e, sq_abs] at hs
  field_simp
  rw [neg_div] at hs
  linarith only [hs]

theorem weighted (g w : ℝ → ℝ) (hc : Continuous g) (hp : ∀ u, 0 < w u)
    (hi : Integrable (fun u => g u ^ 2 * w u) law)
    (hj : IntegrableOn (fun u => 1 / w u) (Set.Ioi 0)) :
    Integrable (fun x => g (2*x)) law ∧
    (∫ x, |g (2*x)| ∂law) ^ 2 ≤
      (∫ u, g u ^ 2 * w u ∂law) * (∫ u in Set.Ioi (0:ℝ), 1 / w u) / 4 := by
  let f := fun u => exp (-u/2)*|g u|
  let h := fun u => exp (-u)*(g u^2*w u)
  let j := fun u => 1 / w u
  have hh : IntegrableOn h (Set.Ioi 0) := by
    unfold law at hi
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hi
    simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul] at hi
    exact hi
  have hf : IntegrableOn f (Set.Ioi 0) := by
    refine (hh.integrable.add hj.integrable).mono'
      (show Continuous f by unfold f; fun_prop).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f u by unfold f; positivity)]
    have h1 := young_point (g u) (w u) 1 u (hp u)
    change exp (-u/2)*|g u| ≤ exp (-u)*(g u^2*w u) + 1 / w u
    linarith only [h1, show 0 ≤ exp (-u/2)*|g u| by positivity]
  have he (x : ℝ) : exp (-x) * |g (2*x)| = f (2*x) := by
    unfold f
    rw [show -(2*x)/2 = -x by ring]
  constructor
  · unfold law
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]
    have ht := (integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num : (0:ℝ)<2)).mpr
      (by simpa only [mul_zero] using hf)
    refine ht.integrable.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul, abs_of_pos (exp_pos _), he]
  let I := ∫ u in Set.Ioi (0:ℝ), h u
  let J := ∫ u in Set.Ioi (0:ℝ), j u
  let A := ∫ u in Set.Ioi (0:ℝ), f u
  have ht (t : ℝ) : 2*t*A ≤ I + t^2 * J := by
    have hu := integral_mono (hf.integrable.const_mul (2*t))
      (hh.integrable.add (hj.integrable.const_mul (t^2)))
      (fun u => young_point (g u) (w u) t u (hp u))
    simp only [Pi.add_apply] at hu
    rw [integral_const_mul,integral_add hh.integrable (hj.integrable.const_mul _),
      integral_const_mul] at hu
    exact hu
  have hjp : 0 < J := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hj).mpr ?_
    · exact Filter.Eventually.of_forall fun u => (one_div_pos.mpr (hp u)).le
    · simp [Function.support, show ∀ u, w u ≠ 0 from fun u => (hp u).ne']
  have hA : A^2 ≤ I*J := by
    have hu := ht (A/J)
    field_simp at hu
    linarith only [hu]
  rw [expectation,expectation]
  simp_rw [he]
  rw [integral_comp_mul_left_Ioi f _ (by norm_num : (0:ℝ) < 2),mul_zero,smul_eq_mul]
  change ((2:ℝ)⁻¹ * A)^2 ≤ I * J / 4
  linarith only [hA]

end
end Spaced

/-!
# Monic associated Laguerre polynomials for the exponential law

The only integration input is the factorial moment of each monomial.
The three-term recurrence first gives all mixed monomial moments,
then orthogonality and the squared norms by triangularity.
-/
namespace Spaced
open Real MeasureTheory
noncomputable section

def P (l : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun u => u - ((l : ℝ) + 1)
  | k+2 => fun u =>
      (u - (2 * ((k+1 : ℕ) : ℝ) + l + 1)) * P l (k+1) u -
        ((k+1 : ℕ) : ℝ) * (((k+1 : ℕ) : ℝ) + l) * P l k u

@[simp] theorem P_zero (l : ℕ) (u : ℝ) : P l 0 u = 1 := rfl

theorem P_step (l k : ℕ) (u : ℝ) :
    P l (k+1) u =
      (u - (2 * (k : ℝ) + l + 1)) * P l k u -
        (k : ℝ) * ((k : ℝ) + l) * P l (k-1) u := by
  cases k with
  | zero => simp [P]
  | succ k => rfl

theorem continuous_P (l i : ℕ) : Continuous (P l i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact continuous_const
    | succ k =>
      have hk := ih k (by omega)
      have hj := ih (k-1) (by omega)
      rw [show P l (k+1) = _ from funext (P_step l k)]
      exact ((continuous_id.sub continuous_const).mul hk).sub (continuous_const.mul hj)

private theorem exponential_power (n : ℕ) :
    (∫ u, u^n ∂law) = (n.factorial : ℝ) := by
  rw [expectation]
  have hp : 0 < (n : ℝ) + 1 := by positivity
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    (Real.Gamma_eq_integral hp).symm.trans (Real.Gamma_nat_eq_factorial n)

private def mixed (l : ℕ) (g : ℝ → ℝ) (k a : ℕ) : ℝ → ℝ :=
  fun u => u^(a+l) * g u * P l k u

private def testInt (l : ℕ) (g : ℝ → ℝ) :=
  ∀ a : ℕ, Integrable (fun u => u^(a+l) * g u) law

private theorem mixed_step (l : ℕ) (g : ℝ → ℝ) (k a : ℕ) :
    mixed l g (k+1) a =
      fun u => mixed l g k (a+1) u - (2 * (k : ℝ) + l + 1) * mixed l g k a u -
        (k : ℝ) * ((k : ℝ) + l) * mixed l g (k-1) a u := by
  funext u
  unfold mixed
  rw [P_step, show a+1+l = a+l+1 by omega, pow_succ]
  ring

private theorem mixed_int (l : ℕ) (g : ℝ → ℝ) (hg : testInt l g) (k a : ℕ) :
    Integrable (mixed l g k a) law := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    cases k with
    | zero => unfold mixed; simpa only [P_zero, mul_one] using hg a
    | succ k =>
      have hk := ih k (by omega)
      have hj := ih (k-1) (by omega)
      rw [mixed_step]
      exact ((hk (a+1)).sub ((hk a).const_mul _)).sub ((hj a).const_mul _)

private def pairMoment (l : ℕ) (g : ℝ → ℝ) (k a : ℕ) :=
  ∫ u, mixed l g k a u ∂law

private theorem pairMoment_step (l : ℕ) (g : ℝ → ℝ) (hg : testInt l g) (k a : ℕ) :
    pairMoment l g (k+1) a =
      pairMoment l g k (a+1) - (2 * (k : ℝ) + l + 1) * pairMoment l g k a -
        (k : ℝ) * ((k : ℝ) + l) * pairMoment l g (k-1) a := by
  have hx := mixed_int l g hg k (a+1)
  have hy := (mixed_int l g hg k a).const_mul (2 * (k : ℝ) + l + 1)
  have hz := (mixed_int l g hg (k-1) a).const_mul ((k : ℝ) * ((k : ℝ) + l))
  have hxy : Integrable
      (fun u => mixed l g k (a+1) u - (2 * (k : ℝ) + l + 1) * mixed l g k a u) law :=
    hx.sub hy
  unfold pairMoment
  rw [mixed_step, integral_sub hxy hz, integral_sub hx hy,
      integral_const_mul, integral_const_mul]

private theorem test_one (l : ℕ) : testInt l (fun _ => 1) := by
  intro a
  have hp : 0 < ((a+l).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simpa only [mul_one] using
    (Integrable.of_integral_ne_zero ((exponential_power (a+l)).trans_ne hp.ne'))

private theorem test_P (l i : ℕ) : testInt l (P l i) := by
  intro a
  have h := mixed_int l _ (test_one l) i a
  unfold mixed at h
  simpa only [mul_one] using h

theorem orth_int (l i j : ℕ) :
    Integrable (fun u => u^l * P l i u * P l j u) law := by
  have h := mixed_int l _ (test_P l i) j 0
  unfold mixed at h
  simpa only [Nat.zero_add] using h

-- The falling factorial over the reals avoids truncated natural subtraction.
private def falling (a : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ((a : ℝ)-k) * falling a k

private theorem falling_step (a k : ℕ) :
    falling a (k+1) = ((a : ℝ)-k) * falling a k := rfl

private theorem falling_shift (a k : ℕ) :
    falling (a+1) (k+1) = ((a : ℝ)+1) * falling a k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling_step (a+1) (k+1), ih, falling_step a k]
    push_cast
    ring

private theorem falling_diag (a : ℕ) : falling a a = (a.factorial : ℝ) := by
  induction a with
  | zero => simp [falling]
  | succ a ih =>
    rw [falling_shift, ih, Nat.factorial_succ]
    push_cast
    rfl

private theorem falling_zero (a k : ℕ) (h : a < k) : falling a k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [falling_step]
    by_cases he : a = k
    · simp [he]
    · rw [ih (by omega), mul_zero]

/-- Monomial against a single polynomial. -/
private theorem mono_eval (l i a : ℕ) :
    pairMoment l (fun _ => 1) i a = ((a+l).factorial : ℝ) * falling a i := by
  induction i using Nat.strong_induction_on generalizing a with
  | h i ih =>
    cases i with
    | zero =>
      simpa only [pairMoment, mixed, P_zero, falling, mul_one] using exponential_power (a+l)
    | succ k =>
      rw [pairMoment_step l _ (test_one l), ih k (by omega) (a+1), ih k (by omega) a,
        ih (k-1) (by omega) a, show a+1+l = a+l+1 by omega, Nat.factorial_succ,
        falling_step a k]
      cases k with
      | zero =>
        simp only [falling]
        push_cast
        ring
      | succ k =>
        rw [falling_shift, falling_step a k, Nat.succ_sub_one]
        push_cast
        ring

-- In the range a+j ≤ i the leading monomial of P l j is the only
-- possible contribution. Each other term in the recurrence is orthogonal.
private theorem mixed_eval (l i j a : ℕ) (h : a+j ≤ i) :
    pairMoment l (P l i) j a =
      if a+j=i then (i.factorial : ℝ) * (i+l).factorial else 0 := by
  induction j using Nat.strong_induction_on generalizing a with
  | h j ih =>
    cases j with
    | zero =>
      have e : pairMoment l (P l i) 0 a = pairMoment l (fun _ => 1) i a := by
        simp only [pairMoment, mixed, P_zero, mul_one]
      rw [e, mono_eval, Nat.add_zero]
      split_ifs with he
      · subst a
        rw [falling_diag, mul_comm]
      · rw [falling_zero a i (by omega), mul_zero]
    | succ j =>
      rw [pairMoment_step l _ (test_P l i), ih j (by omega) (a+1) (by omega),
        ih j (by omega) a (by omega), ih (j-1) (by omega) a (by omega),
        if_neg (show a+j ≠ i by omega), if_neg (show a+(j-1) ≠ i by omega),
        show a+1+j = a+(j+1) by omega, mul_zero, mul_zero, sub_zero, sub_zero]

private theorem orth_ordered (l i j : ℕ) (h : j ≤ i) :
    (∫ u, u^l * P l i u * P l j u ∂law) =
      if i=j then (i.factorial : ℝ) * (i+l).factorial else 0 := by
  simpa only [pairMoment, mixed, Nat.zero_add, eq_comm] using
    mixed_eval l i j 0 (by omega)

theorem orth (l i j : ℕ) :
    (∫ u, u^l * P l i u * P l j u ∂law) =
      if i=j then (i.factorial : ℝ) * (i+l).factorial else 0 := by
  by_cases h : j ≤ i
  · exact orth_ordered l i j h
  · have e : (fun u => u^l * P l i u * P l j u) = (fun u => u^l * P l j u * P l i u) :=
      funext fun _ => mul_right_comm _ _ _
    rw [e, orth_ordered l j i (by omega), if_neg (show j ≠ i by omega),
      if_neg (show i ≠ j by omega)]

end
end Spaced

namespace Spaced
open Real MeasureTheory
noncomputable section

def normSq (l i : ℕ) := (i.factorial:ℝ) * (i+l).factorial

theorem normSq_pos (l i : ℕ) : 0 < normSq l i := by unfold normSq; positivity

def kernel (l i : ℕ) (c : ℝ) (p j : ℕ) (u : ℝ) :=
  (u-c)^p * (u^l * P l i u * P l j u)

theorem walk_integral (l i : ℕ) (c : ℝ) (p j : ℕ) :
    Integrable (kernel l i c p j) law ∧
    (∫ u, kernel l i c p j u ∂law) = walk l i c p j * normSq l i := by
  induction p generalizing j with
  | zero =>
    unfold kernel
    simp only [pow_zero, one_mul, walk, orth_int, orth, ite_mul, zero_mul,normSq,
      and_self]
  | succ p ih =>
    let a := 2*(j:ℝ)+l+1-c
    let b := (j:ℝ)*(j+l)
    have e : kernel l i c (p+1) j =
        fun u => kernel l i c p (j+1) u + a * kernel l i c p j u +
          b * kernel l i c p (j-1) u := by
      funext u
      unfold kernel a b
      rw [pow_succ,P_step]
      ring
    have hx := (ih (j+1)).1
    have hy := (ih j).1.const_mul a
    have hz := (ih (j-1)).1.const_mul b
    rw [e]
    refine ⟨(hx.add hy).add hz, ?_⟩
    erw [integral_add (hx.add hy) hz,integral_add hx hy,integral_const_mul,
      integral_const_mul,(ih (j+1)).2,(ih j).2,(ih (j-1)).2,walk]
    unfold a b
    ring

/-- Real radial profile in the Laguerre variable u = 2(q²+p²). -/
def profile (l i : ℕ) (u : ℝ) :=
  √(max u 0 ^ l) * P l i u / √(normSq l i)

theorem profile_cont (l i : ℕ) : Continuous (profile l i) := by
  unfold profile
  have := continuous_P l i
  fun_prop

theorem profile_sq (l i : ℕ) (u : ℝ) (hu : 0 < u) :
    profile l i u ^ 2 = (u^l * P l i u * P l i u) / normSq l i := by
  unfold profile
  rw [div_pow,mul_pow,Real.sq_sqrt (normSq_pos _ _).le, max_eq_left hu.le,
    Real.sq_sqrt (by positivity)]
  ring

theorem profile_moment (l i : ℕ) (c : ℝ) (p : ℕ) :
    (∫ u, profile l i u ^ 2 * (u-c)^p ∂law) = walk l i c p i := by
  have h : (∫ u, profile l i u ^ 2 * (u-c)^p ∂law) =
      ∫ u, kernel l i c p i u / normSq l i ∂law := by
    rw [expectation,expectation]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [profile_sq l i u hu]
    unfold kernel
    ring
  rw [h,integral_div,(walk_integral l i c p i).2, mul_div_cancel_right₀ _ (normSq_pos _ _).ne']

theorem charge (l i : ℕ) : (∫ u, profile l i u ^ 2 ∂law) = 1 := by
  simpa [walk] using profile_moment l i 0 0

theorem blend (l i : ℕ) (c a : ℝ) (p : ℕ) (ht : 0 < walk l i c p i) :
    (∫ u, profile l i u ^ 2 * (1+((u-c)/a)^p) ∂law) = 1 + walk l i c p i / a^p := by
  have h1 := Integrable.of_integral_ne_zero ((charge l i).trans_ne (by norm_num))
  have h2 := Integrable.of_integral_ne_zero ((profile_moment l i c p).trans_ne ht.ne')
  have e (u : ℝ) : profile l i u ^ 2 * (1+((u-c)/a)^p) =
      profile l i u ^ 2 + (profile l i u ^ 2 * (u-c)^p)/a^p := by rw [div_pow]; ring
  simp_rw [e]
  rw [integral_add h1 (h2.div_const _), charge, integral_div, profile_moment]

end
end Spaced

namespace Spaced
open Real MeasureTheory
noncomputable section

/-- A translated Cauchy kernel with scale a. -/
theorem reciprocal_two (a c : ℝ) (ha : 0 < a) :
    (∫ u : ℝ, 1 / (1 + ((u-c)/a)^2)) = π*a := by
  rw [integral_sub_right_eq_self (fun x : ℝ => 1 / (1 + (x/a)^2)) c,
    Measure.integral_comp_div (fun x : ℝ => 1 / (1 + x^2)) a, abs_of_pos ha, smul_eq_mul]
  simp_rw [one_div, integral_univ_inv_one_add_sq]
  exact mul_comm _ _

theorem integrable_reciprocal_two (a c : ℝ) (ha : 0 < a) :
    Integrable (fun u : ℝ => 1 / (1 + ((u-c)/a)^2)) := by
  by_contra h
  have e := reciprocal_two a c ha
  rw [integral_undef h] at e
  exact (mul_pos pi_pos ha).ne e

private def quart (x : ℝ) := 1 / (1 + x^4)
private def paired (x : ℝ) := quart x + x^2 / (1 + x^4)

-- The two summands exchange under inversion of the positive ray.
private theorem quart_inversion :
    (∫ x in Set.Ioi (0:ℝ), x^2 / (1 + x^4)) = ∫ x in Set.Ioi (0:ℝ), quart x := by
  rw [← integral_comp_rpow_Ioi quart (by norm_num : (-1 : ℝ) ≠ 0)]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  have hp : 0 < x := hx
  have hpow : x ^ ((-1:ℝ) - 1) = (x^2)⁻¹ := by
    rw [show (-1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast]
  dsimp only
  rw [hpow, Real.rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul]
  unfold quart
  field_simp
  ring

private theorem paired_eq (x : ℝ) :
    paired x =
      1 / (1 + ((x - (√2)⁻¹) / (√2)⁻¹)^2) +
      1 / (1 + ((x - (-(√2)⁻¹)) / (√2)⁻¹)^2) := by
  have h : (0 : ℝ) < √2 := by positivity
  have hs : (√2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h₁ : (x - (√2)⁻¹) / (√2)⁻¹ = x * √2 - 1 := by field_simp
  have h₂ : (x - (-(√2)⁻¹)) / (√2)⁻¹ = x * √2 + 1 := by field_simp; ring
  unfold paired quart
  rw [h₁, h₂, ← add_div]
  field_simp
  ring_nf
  norm_num [show (√2:ℝ)^4 = 4 by rw [show (4:ℕ)=2*2 by decide, pow_mul, hs]; norm_num, hs]
  ring

private theorem paired_integral : (∫ x : ℝ, paired x) = 2 * (π * (√2)⁻¹) := by
  have hp : 0 < (√2:ℝ)⁻¹ := by positivity
  simp_rw [paired_eq]
  rw [integral_add (integrable_reciprocal_two _ _ hp) (integrable_reciprocal_two _ _ hp),
    reciprocal_two _ _ hp, reciprocal_two _ _ hp, two_mul]

private theorem quart_integral : (∫ x in Set.Ioi (0:ℝ), quart x) = π / (2*√2) := by
  have hi : Integrable paired := by
    by_contra h
    have eq := paired_integral
    rw [integral_undef h] at eq
    exact (by positivity : 0 < 2 * (π * (√2)⁻¹)).ne eq
  have he (x : ℝ) : paired |x| = paired x := by
    unfold paired quart
    rw [show |x|^4 = x^4 by rw [← abs_pow, abs_of_nonneg (by positivity)], sq_abs]
  have h := integral_comp_abs (f := paired)
  simp_rw [he] at h
  rw [paired_integral] at h
  have hq : Integrable quart := by
    have hc : Continuous quart := by
      unfold quart
      exact continuous_const.div (continuous_const.add (continuous_id.pow 4)) (fun _ => by positivity)
    refine hi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold quart; positivity : 0 ≤ quart x)]
    exact le_add_of_nonneg_right (by positivity)
  have hg : Integrable (fun x : ℝ => x^2 / (1 + x^4)) := by
    have eq : (fun x : ℝ => x^2 / (1 + x^4)) = fun x => paired x - quart x := by
      funext x
      exact (add_sub_cancel_left _ _).symm
    rw [eq]
    exact hi.sub hq
  unfold paired at h
  rw [integral_add hq.integrableOn hg.integrableOn, quart_inversion] at h
  rw [div_mul_eq_div_div_swap, div_eq_mul_inv π]
  linarith only [h]

/-- The quartic kernel has half-line mass π a / (2√2). -/
theorem reciprocal_four (a : ℝ) (ha : 0 < a) :
    (∫ u in Set.Ioi (0:ℝ), 1 / (1 + (u/a)^4)) = π*a/(2*√2) := by
  simp_rw [div_eq_mul_inv _ a]
  change (∫ u in Set.Ioi (0:ℝ), quart (u * a⁻¹)) = _
  rw [integral_comp_mul_right_Ioi quart 0 (inv_pos.mpr ha), zero_mul, inv_inv,
    smul_eq_mul, quart_integral]
  ring

theorem integrable_reciprocal_four (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => 1 / (1 + (u/a)^4)) (Set.Ioi 0) := by
  by_contra h
  have e := reciprocal_four a ha
  rw [integral_undef h] at e
  exact (by positivity : 0 < π*a/(2*√2)).ne e

end
end Spaced

namespace Spaced
open Real MeasureTheory
noncomputable section

theorem profile_two (l i : ℕ) :
    Integrable (fun x => profile l i (2*x)) law ∧
      (∫ x, |profile l i (2*x)| ∂law)^2 ≤ π * √(spread l i) / 2 := by
  let a := √(spread l i)
  let c := mid l i
  let w := fun u => 1 + ((u-c)/a)^2
  have hp := spread_pos l i
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  have he : (∫ u, profile l i u ^ 2 * w u ∂law) = 2 := by
    have h := blend l i (mid l i) a 2 (by rw [walk_two]; exact hp)
    rw [walk_two,show a^2 = spread l i from sq_sqrt hp.le, div_self hp.ne'] at h
    exact h.trans (by norm_num)
  have hj := integrable_reciprocal_two a c ha
  have hj' : (∫ u in Set.Ioi (0:ℝ), 1 / w u) ≤ π*a := by
    rw [← reciprocal_two a c ha]
    exact setIntegral_le_integral hj (Filter.Eventually.of_forall fun u =>
      show 0 ≤ 1 / (1+((u-c)/a)^2) by positivity)
  have h := weighted (profile l i) w (profile_cont _ _) (by intro u; unfold w; positivity)
    (Integrable.of_integral_ne_zero (he.trans_ne (by norm_num))) hj.integrableOn
  rw [he] at h
  refine ⟨h.1, h.2.trans ?_⟩
  change _ ≤ π*a/2
  linarith only [hj']

theorem moment_pos (i : ℕ) : 0 < moment i := by unfold moment; positivity

theorem profile_four (i : ℕ) :
    (∫ x, |profile 0 i (2*x)| ∂law)^8 ≤ π^4 * moment i / 1728 := by
  let a := √(√(3 * moment i))
  let w := fun u => 1 + (u/a)^4
  have hp := moment_pos i
  have ha : 0 < a := by unfold a; positivity
  have h4 : a^4 = 3*moment i := by
    unfold a
    rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have he : (∫ u, profile 0 i u ^ 2 * w u ∂law) = 4/3 := by
    have h := blend 0 i 0 a 4 (by rw [walk_four]; exact hp)
    simp only [sub_zero,walk_four,h4] at h
    exact h.trans (by field_simp; ring)
  have h := (weighted (profile 0 i) w (profile_cont _ _) (by intro u; unfold w; positivity)
    (Integrable.of_integral_ne_zero (he.trans_ne (by norm_num)))
    (integrable_reciprocal_four a ha)).2
  rw [he] at h
  unfold w at h
  rw [reciprocal_four a ha] at h
  rw [show (8:ℕ)=2*4 by decide, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h 4).trans (le_of_eq ?_)
  rw [div_pow,mul_pow,div_pow (π*a),mul_pow,mul_pow,h4,
    show (√2:ℝ)^4 = 4 by rw [show (4:ℕ)=2*2 by decide, pow_mul,sq_sqrt (by norm_num)]; norm_num]
  ring

end
end Spaced

namespace Spaced
open Real MeasureTheory Finset
noncomputable section

/-- The symmetric radial factors of the one-mode Wigner matrix. -/
def laguerre (n m : ℕ) (x : ℝ) :=
  profile (max n m - min n m) (min n m) (2*x)

theorem laguerre_cont (n m : ℕ) : Continuous (laguerre n m) :=
  (profile_cont _ _).comp (show Continuous (fun x : ℝ => 2*x) by fun_prop)

theorem laguerre_int (n m : ℕ) : Integrable (laguerre n m) law :=
  (profile_two _ _).1

theorem laguerre_one (n : ℕ) :
    cost laguerre n n ^ 8 ≤ π^4 * moment n / 1728 := by
  simpa [cost,laguerre] using profile_four n

theorem laguerre_two (n m : ℕ) :
    cost laguerre n m ≤ √2 * R n * R m := by
  have h := two_bound (max n m - min n m) (min n m)
    _ (profile_two _ _).2
  rw [Nat.add_sub_of_le (show min n m ≤ max n m by omega)] at h
  change cost laguerre n m ≤ √2 * R (min n m) * R (max n m) at h
  rcases le_total n m with ha|ha
  · rwa [min_eq_left ha,max_eq_right ha] at h
  · rwa [min_eq_right ha,max_eq_left ha,mul_right_comm] at h

theorem radial_estimates (s : Finset ℕ) : Estimates s laguerre where
  integrable := fun n _ m _ => laguerre_int n m
  one := fun n _ => laguerre_one n
  two := fun n _ m _ _ => laguerre_two n m

/-- The pure-state result with no external integral estimates as assumptions. -/
theorem finite_fock (s : Finset ℕ) (hs : spaced s) (he : ∀ n ∈ s, 1 ≤ n)
    (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    wigner s a p laguerre ≤ (123/125) * heterodyne s a p :=
  comparison s hs he a p ha laguerre laguerre_cont (radial_estimates s)

theorem finite_strict (s : Finset ℕ) (hs : spaced s) (he : ∀ n ∈ s, 1 ≤ n)
    (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hne : ∃ n ∈ s, 0 < a n) :
    wigner s a p laguerre < heterodyne s a p :=
  strict s hs he a p ha hne laguerre laguerre_cont (radial_estimates s)

/-- Each constituent may have its own support, amplitudes and phases. -/
theorem Ensemble.fock (e : Ensemble) (hs : ∀ i ∈ e.index, spaced (e.s i))
    (he : ∀ i ∈ e.index, ∀ n ∈ e.s i, 1 ≤ n) :
    e.W laguerre ≤ (123/125) * e.H :=
  e.comparison_mix hs he laguerre laguerre_cont (fun _ _ => radial_estimates _)

end
end Spaced

namespace Spaced
open Real MeasureTheory Finset
noncomputable section

/-- A slightly larger weight pays for the vacuum diagonal, which has unit mass. -/
def adjusted (n : ℕ) : ℝ := if n = 0 then 51/50 else R n

theorem R_le_adjusted (n : ℕ) : R n ≤ adjusted n := by
  by_cases h : n = 0
  · subst n
    norm_num [adjusted,R,center,order,scale]
  · simp [adjusted,h]

theorem cost_zero : cost laguerre 0 0 = 1 := by
  simp [cost,laguerre,profile,normSq]

theorem adjusted_entry (s : Finset ℕ) (p : ℕ → ℝ) (n m : ℕ) (hn : n ∈ s) (hm : m ∈ s) :
    cost laguerre n m * lossFactor p n m ≤ (97/100)*(adjusted n * adjusted m) := by
  by_cases h : n = 0 ∧ m = 0
  · rw [h.1,h.2,loss_same,cost_zero]
    norm_num [adjusted]
  have ht := entry_bound s laguerre (radial_estimates s) p n m hn hm (by omega)
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact mul_le_mul (R_le_adjusted n) (R_le_adjusted m) (R_pos m).le
    ((R_pos n).le.trans (R_le_adjusted n))

def budget (s : Finset ℕ) (a : ℕ → ℝ) := ∑ n ∈ s, a n * adjusted n

theorem adjusted_upper (s : Finset ℕ) (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    wigner s a p laguerre ≤ 97/100 * (budget s a)^2 :=
  majorize s a p adjusted ha laguerre laguerre_cont (radial_estimates s)
    (fun n hn m hm => adjusted_entry s p n m hn hm)

/-- Only the core s must be separated and excited. The full support t can
contain arbitrary extra photon numbers, including vacuum. -/
theorem robust (s t : Finset ℕ) (hst : s ⊆ t) (hs : spaced s) (he : ∀ n ∈ s, 1 ≤ n)
    (a p : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : budget t a ≤ 129/128 * total s a) :
    wigner t a p laguerre ≤ 999/1000 * heterodyne t a p := by
  have ht : 0 ≤ total s a := sum_nonneg fun n _ => mul_nonneg (ha n) (R_pos n).le
  have hw : 0 ≤ budget t a := sum_nonneg fun n _ =>
    mul_nonneg (ha n) ((R_pos n).le.trans (R_le_adjusted n))
  have hh := recover_sub s t hst hs he a p ha
  have hr := pow_le_pow_left₀ (by positivity) hh 2
  have hu := adjusted_upper t a p ha
  have hk := pow_le_pow_left₀ hw hb 2
  unfold heterodyne
  linarith only [hr,hk,hu,sq_nonneg (total s a)]

theorem Ensemble.robust_fock (e : Ensemble)
    (h : ∀ i ∈ e.index, ∃ s ⊆ e.s i, spaced s ∧ (∀ n ∈ s, 1 ≤ n) ∧
      budget (e.s i) (e.a i) ≤ 129/128 * total s (e.a i)) :
    e.W laguerre ≤ 999/1000 * e.H := by
  apply (e.mix_upper laguerre laguerre_cont (fun _ _ => radial_estimates _)).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e.mix_lower (by norm_num : (0:ℝ) ≤ 999/1000))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨s,hst,hs,he,hb⟩ := h i hi
  exact robust s _ hst hs he _ _ (e.nonneg i) hb

end
end Spaced

#print Spaced.law
#print Spaced.avg
#print Spaced.radius
#print Spaced.R
#print Spaced.spaced
#print Spaced.amplitude
#print Spaced.husimiRing
#print Spaced.heterodyne
#print Spaced.P
#print Spaced.normSq
#print Spaced.profile
#print Spaced.laguerre
#print Spaced.output
#print Spaced.wRing
#print Spaced.wigner
#print Spaced.total
#print Spaced.adjusted
#print Spaced.budget
#print Spaced.Ensemble
#print Spaced.Ensemble.intensity
#print Spaced.Ensemble.w
#print Spaced.Ensemble.h
#print Spaced.Ensemble.W
#print Spaced.Ensemble.H
#check Spaced.recover_sub
#check Spaced.lower_bound
#check Spaced.profile_two
#check Spaced.profile_four
#check Spaced.radial_estimates
#check Spaced.finite_fock
#check Spaced.finite_strict
#check Spaced.robust
#check Spaced.Ensemble.fock
#check Spaced.Ensemble.robust_fock
#print axioms Spaced.expectation
#print axioms Spaced.center_pos
#print axioms Spaced.scale_pos
#print axioms Spaced.R_pos
#print axioms Spaced.radius_nonneg
#print axioms Spaced.radius_moment
#print axioms Spaced.radius_moment_int
#print axioms Spaced.radius_int
#print axioms Spaced.radius_mean
#print axioms Spaced.radial_recur
#print axioms Spaced.moment_integrable
#print axioms Spaced.central_moment
#print axioms Spaced.test_int
#print axioms Spaced.test_mean
#print axioms Spaced.test_le
#print axioms Spaced.location
#print axioms Spaced.window_unique
#print axioms Spaced.window_bound
#print axioms Spaced.B_pos
#print axioms Spaced.radial_sq_eq_B
#print axioms Spaced.B_step
#print axioms Spaced.B_one
#print axioms Spaced.B_two
#print axioms Spaced.diagonal
#print axioms Spaced.tau_pos
#print axioms Spaced.avg_const
#print axioms Spaced.avg_add
#print axioms Spaced.avg_sub
#print axioms Spaced.avg_mul
#print axioms Spaced.avg_mono
#print axioms Spaced.cos_avg
#print axioms Spaced.cos_avg_two
#print axioms Spaced.avg_sum
#print axioms Spaced.phase_zero
#print axioms Spaced.harmonic_two
#print axioms Spaced.harmonic_four
#print axioms Spaced.cosine_poly
#print axioms Spaced.cos_abs_bound
#print axioms Spaced.unit_norm
#print axioms Spaced.unit_sub
#print axioms Spaced.cos_diff
#print axioms Spaced.projection
#print axioms Spaced.amp_cont
#print axioms Spaced.ring_extract
#print axioms Spaced.ring_nonneg
#print axioms Spaced.ring_upper
#print axioms Spaced.continuous_radius
#print axioms Spaced.ring_cont
#print axioms Spaced.ring_int
#print axioms Spaced.recover_sub
#print axioms Spaced.recover
#print axioms Spaced.lower_bound
#print axioms Spaced.loss_same
#print axioms Spaced.loss_other
#print axioms Spaced.loss_nonneg
#print axioms Spaced.entry_bound
#print axioms Spaced.ring_majorant
#print axioms Spaced.envelope_int
#print axioms Spaced.wRing_cont
#print axioms Spaced.wRing_nonneg
#print axioms Spaced.wRing_int
#print axioms Spaced.majorize
#print axioms Spaced.upper_bound
#print axioms Spaced.comparison
#print axioms Spaced.strict
#print axioms Spaced.Ensemble.intensity_cont
#print axioms Spaced.Ensemble.h_cont
#print axioms Spaced.Ensemble.h_angle
#print axioms Spaced.Ensemble.hRing_cont
#print axioms Spaced.Ensemble.h_nonneg
#print axioms Spaced.Ensemble.h_bound
#print axioms Spaced.Ensemble.h_int
#print axioms Spaced.Ensemble.w_cont
#print axioms Spaced.Ensemble.wAbs_cont
#print axioms Spaced.Ensemble.wAbs_nonneg
#print axioms Spaced.Ensemble.wAbs_le
#print axioms Spaced.Ensemble.point_mix
#print axioms Spaced.Ensemble.angle_mix
#print axioms Spaced.Ensemble.mix_lower
#print axioms Spaced.Ensemble.mix_upper
#print axioms Spaced.Ensemble.comparison_mix
#print axioms Spaced.spread_pos
#print axioms Spaced.walk_two
#print axioms Spaced.walk_four
#print axioms Spaced.B_lower
#print axioms Spaced.two_bound
#print axioms Spaced.young_point
#print axioms Spaced.weighted
#print axioms Spaced.P_zero
#print axioms Spaced.P_step
#print axioms Spaced.continuous_P
#print axioms Spaced.orth_int
#print axioms Spaced.orth
#print axioms Spaced.normSq_pos
#print axioms Spaced.walk_integral
#print axioms Spaced.profile_cont
#print axioms Spaced.profile_sq
#print axioms Spaced.profile_moment
#print axioms Spaced.charge
#print axioms Spaced.blend
#print axioms Spaced.reciprocal_two
#print axioms Spaced.integrable_reciprocal_two
#print axioms Spaced.reciprocal_four
#print axioms Spaced.integrable_reciprocal_four
#print axioms Spaced.profile_two
#print axioms Spaced.moment_pos
#print axioms Spaced.profile_four
#print axioms Spaced.laguerre_cont
#print axioms Spaced.laguerre_int
#print axioms Spaced.laguerre_one
#print axioms Spaced.laguerre_two
#print axioms Spaced.radial_estimates
#print axioms Spaced.finite_fock
#print axioms Spaced.finite_strict
#print axioms Spaced.Ensemble.fock
#print axioms Spaced.R_le_adjusted
#print axioms Spaced.cost_zero
#print axioms Spaced.adjusted_entry
#print axioms Spaced.adjusted_upper
#print axioms Spaced.robust
#print axioms Spaced.Ensemble.robust_fock
