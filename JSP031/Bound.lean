/-
Copyright 2026 Peilin Liu
SPDX-License-Identifier: Apache-2.0
-/
import OAI.NumberTheory.ABC.Effective.Statement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Set.Finite.Lattice
import OAI.NumberTheory.ABC.Effective.Rational.Deduction
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing
import OAI.NumberTheory.ABC.Effective.OneTarget

/-! # An effective Fermat–Catalan bound for power values
We use the logarithmic form of OpenAI's effective abc theorem directly.
No qualitative Fermat–Catalan theorem is imported.
-/
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Effective
namespace FermatCatalan

noncomputable def weight (p q r : ℕ) : ℝ :=
  1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)

def height (d : ℕ) : ℕ :=
  2 ^ ((2 ^ ((2 ^ (64000 * (d+2)) : ℕ) ^ 50) : ℕ) ^ 3)

def bound (d : ℕ) : ℕ := 3 ^ height d

private theorem rad_le {x y z p q r : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    radical (x^p*y^q*z^r) ≤ x*y*z := by
  have he : (x^p*y^q*z^r).primeFactors = (x*y*z).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_pow x hp.ne', Nat.primeFactors_pow y hq.ne', Nat.primeFactors_pow z hr.ne',
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity)]
  unfold radical
  rw [he]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

private theorem single_log {x p c : ℕ} (hx : 0 < x) (hp : 0 < p) (h : x^p ≤ c) :
    Real.log x ≤ (1 / (p : ℝ)) * Real.log c := by
  have he : (x : ℝ)^p ≤ (c : ℝ) := by exact_mod_cast h
  have hb := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hb
  rw [one_div, le_inv_mul_iff₀ (by positivity : 0 < (p : ℝ))]
  exact hb

private theorem height_eq (d : ℕ) :
    heightThreshold (1 / ((d:ℝ) + 2)) = height d := by
  have h : (64000 : ℝ) / (1 / ((d : ℝ) + 2)) = ↑(64000 * (d+2) : ℕ) := by
    rw [div_div_eq_mul_div, div_one]
    push_cast
    ring
  unfold heightThreshold digitCount wittLength height
  rw [h, Nat.ceil_natCast]

private theorem log_large {c n : ℕ} (h : 3 ^ n ≤ c) (hc : 0 < c) :
    (n : ℝ) ≤ Real.log c := by
  apply (Real.le_log_iff_exp_le (by positivity : 0 < (c : ℝ))).mpr
  have he : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc
    Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3:ℝ)^n := pow_le_pow_left₀ (Real.exp_pos 1).le he _
    _ ≤ (c : ℝ) := by exact_mod_cast h

/-- A uniform, integer-valued bound for any subfamily with the indicated gap. -/
theorem explicit_bound {x y z p q r d : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (add : x^p + y^q = z^r) (cop : Nat.Coprime (x^p) (y^q))
    (hd : 0 < d) (gap : weight p q r ≤ 1 - 1 / (d:ℝ)) :
    z^r < bound d := by
  let c := z^r
  let R := radical (x^p*y^q*z^r)
  have hc : 0 < c := by unfold c; positivity
  have hrp : 0 < R := by
    unfold R radical
    exact Finset.prod_pos fun i hi => Nat.pos_of_mem_primeFactors hi
  have hlog : Real.log R ≤ weight p q r * Real.log c := by
    have ht : (R : ℝ) ≤ (x : ℝ) * y * z := by
      exact_mod_cast rad_le hx hy hz hp hq hr
    have ht' := Real.log_le_log (by positivity) ht
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at ht'
    have ha : x^p ≤ c := (Nat.le_add_right _ _).trans_eq add
    have hb : y^q ≤ c := (Nat.le_add_left _ _).trans_eq add
    unfold weight
    rw [add_mul, add_mul]
    exact ht'.trans (add_le_add (add_le_add (single_log hx hp ha) (single_log hy hq hb))
      (single_log hz hr (le_refl c)))
  let η := 1 / ((d : ℝ) + 2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by
    have : 0 < (d:ℝ) := by positivity
    linarith)
  have hsmall : η ≤ 1 / (d : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hzero : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast hc)
  by_contra! h
  have hh : (heightThreshold η : ℝ) ≤ Real.log c := by
    rw [height_eq]
    exact log_large h hc
  have hbig : (1-η) * Real.log c < Real.log R :=
    Rational.log_radical_bound_of_nonvanishing Line.nonvanishing one_target
      η hη hη' _ _ _ (by positivity) (by positivity) add cop hh
  exact (not_lt_of_ge (hlog.trans (mul_le_mul_of_nonneg_right
    (gap.trans (sub_le_sub_left hsmall _)) hzero))) hbig

end FermatCatalan

