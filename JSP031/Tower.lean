/-
Copyright 2026 Peilin Liu
SPDX-License-Identifier: Apache-2.0
-/
import JSP031.Signature

namespace FermatCatalan

/-- Iterated binary exponentiation. -/
def tower : ℕ → ℕ → ℕ
  | 0, t => t
  | h+1, t => 2 ^ tower h t

theorem tower_mono (h : ℕ) {x y : ℕ} (e : x ≤ y) :
    tower h x ≤ tower h y := by
  induction h with
  | zero => exact e
  | succ h ih => exact Nat.pow_le_pow_right (by decide : 0 < 2) ih

private theorem tower_step (h x : ℕ) : tower h x ≤ tower (h+1) x :=
  Nat.lt_two_pow_self.le

private theorem convert_base (u : ℕ) :
    3 ^ (2 ^ (2 ^ (2 ^ u * 3) : ℕ) : ℕ) ≤ tower 4 (u+2) := by
  have h1 : 2 ^ u * 3 + 1 ≤ 2 ^ (u + 2) := by
    rw [pow_add]
    have h : 0 < 2 ^ u := by positivity
    norm_num
  have h2 : (2 : ℕ) ^ (2 ^ u * 3) + 1 ≤ 2 ^ (2 ^ (u + 2) : ℕ) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h1)
    rw [pow_succ]
    have h : 0 < 2 ^ (2 ^ u * 3 : ℕ) := by positivity
    omega
  refine (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _).trans ?_
  rw [← pow_mul, mul_comm 2, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h2)

/-- The computable bound has a binary tower majorant of height four. -/
theorem binary_bound (d : ℕ) :
    bound d ≤ tower 4 (3200000 * (d+2) + 2) := by
  unfold bound height
  rw [← pow_mul, ← pow_mul]
  rw [show 3200000 * (d+2) = 64000 * (d+2) * 50 by omega]
  exact convert_base _

theorem paper_bound (d : ℕ) (hd : 0 < d) :
    bound d ≤ tower 6 (10^15 * d) := by
  refine (binary_bound d).trans ((tower_mono 4 ?_).trans
    ((tower_step 4 _).trans (tower_step 5 _)))
  norm_num
  omega

noncomputable def signatureIndex (p q r : ℕ) := ⌈1 / (1 - weight p q r)⌉₊

theorem signature_bounds {x y z p q r : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (add : x^p + y^q = z^r) (cop : Nat.Coprime (x^p) (y^q)) (h : weight p q r < 1) :
    z^r < bound (signatureIndex p q r) ∧ signatureIndex p q r ≤ 42 ∧
      (¬ [p,q,r].Perm [2,3,7] → signatureIndex p q r ≤ 24) := by
  have h0 : 0 < 1 - weight p q r := by linarith
  have hd : 0 < signatureIndex p q r := Nat.ceil_pos.mpr (by positivity)
  have hv : 1 / (signatureIndex p q r : ℝ) ≤ 1 - weight p q r :=
    (one_div_le (by positivity) h0).mpr (Nat.le_ceil _)
  refine ⟨explicit_bound hx hy hz hp hq hr add cop hd (by linarith), ?_, ?_⟩
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ h0).mpr
    push_cast
    linarith [gap42 hp hq hr h]
  · intro hn
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ h0).mpr
    push_cast
    linarith [(signature hp hq hr h).resolve_right hn]

theorem uniform_bound {x y z p q r : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (add : x^p + y^q = z^r) (cop : Nat.Coprime (x^p) (y^q)) (h : weight p q r < 1) :
    z^r < bound 42 :=
  explicit_bound hx hy hz hp hq hr add cop (by decide : 0 < 42)
    (by push_cast; linarith [gap42 hp hq hr h])

end FermatCatalan

