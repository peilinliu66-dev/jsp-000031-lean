/-
Copyright 2026 Peilin Liu
SPDX-License-Identifier: Apache-2.0
-/
import JSP031.Tower

/-! # A finite test for the value triples
The search loops over ordered values and exponents. A unit value can have
arbitrarily large exponents. Truncating each exponent at max(C,128) preserves
the represented power and adds at most 3/128 to the weight, less than 1/42.
The loop uses only natural-number arithmetic.
-/
namespace FermatCatalan

open Finset

def values : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
    ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
      x^p = t.1 ∧ y^q = t.2.1 ∧ z^r = t.2.2 ∧ weight p q r < 1}

private theorem clip {n x p : ℕ} (hx : 0 < x) (h : x^p ≤ n) :
    x ^ min p (max n 128) = x^p := by
  rcases (show 1 ≤ x from hx).eq_or_lt with e|e
  · rw [← e, one_pow, one_pow]
  · rw [min_eq_left ((Nat.lt_pow_self e).le.trans (h.trans (le_max_left n 128)))]

private theorem clip_error {p n : ℕ} (hp : 0 < p) :
    1 / (min p (max n 128) : ℕ) ≤ (1 / (p : ℝ)) + 1 / 128 := by
  rcases le_total p (max n 128) with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    have h' : (128 : ℝ) ≤ ↑(max n 128) := by exact_mod_cast le_max_right n 128
    have h'' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 128) h'
    exact h''.trans (le_add_of_nonneg_left (by positivity))

private theorem nat_test {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    weight p q r < 1 ↔ q*r + p*r + p*q < p*q*r := by
  unfold weight
  have hp' : (0:ℝ) < p := by positivity
  have hq' : (0:ℝ) < q := by positivity
  have hr' : (0:ℝ) < r := by positivity
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  field_simp

def represents (n p : ℕ) : Prop := ∃ x ∈ Icc 1 n, x^p = n

instance (n p : ℕ) : Decidable (represents n p) := by
  unfold represents
  infer_instance

def test (a b c : ℕ) : Prop :=
  a + b = c ∧ Nat.Coprime a b ∧
  ∃ p ∈ Icc 1 (max c 128), ∃ q ∈ Icc 1 (max c 128), ∃ r ∈ Icc 1 (max c 128),
    q*r + p*r + p*q < p*q*r ∧ represents a p ∧ represents b q ∧ represents c r

instance (a b c : ℕ) : Decidable (test a b c) := by
  unfold test
  infer_instance

theorem test_iff (a b c : ℕ) : test a b c ↔ (a,b,c) ∈ values := by
  constructor
  · rintro ⟨e, cop, p, hp, q, hq, r, hr, w, ⟨x,hx,ex⟩, ⟨y,hy,ey⟩, ⟨z,hz,ez⟩⟩
    have hp' : 0 < p := (mem_Icc.mp hp).1
    have hq' : 0 < q := (mem_Icc.mp hq).1
    have hr' : 0 < r := (mem_Icc.mp hr).1
    exact ⟨e,cop,x,y,z,p,q,r,(mem_Icc.mp hx).1,(mem_Icc.mp hy).1,(mem_Icc.mp hz).1,
      hp',hq',hr',ex,ey,ez,(nat_test hp' hq' hr').mpr w⟩
  · rintro ⟨e,cop,x,y,z,p,q,r,hx,hy,hz,hp,hq,hr,ex,ey,ez,w⟩
    change a + b = c at e
    change x^p = a at ex
    change y^q = b at ey
    change z^r = c at ez
    let m := max c 128
    have hm : 0 < m := by unfold m; omega
    have hmem : ∀ k : ℕ, 0 < k → min k m ∈ Icc 1 m :=
      fun k hk => mem_Icc.mpr ⟨le_min hk hm, min_le_right _ _⟩
    have hw : weight (min p m) (min q m) (min r m) < 1 := by
      have hw' := gap42 hp hq hr w
      unfold weight at hw' ⊢
      unfold m
      linarith [clip_error (n:=c) hp, clip_error (n:=c) hq, clip_error (n:=c) hr]
    refine ⟨e,cop,_,hmem p hp,_,hmem q hq,_,hmem r hr,
      (nat_test (lt_min hp hm) (lt_min hq hm) (lt_min hr hm)).mp hw, ?_, ?_, ?_⟩
    · exact ⟨x, mem_Icc.mpr ⟨hx, (Nat.le_self_pow hp.ne' _).trans_eq ex⟩,
        (clip hx (show x^p ≤ c by omega)).trans ex⟩
    · exact ⟨y, mem_Icc.mpr ⟨hy, (Nat.le_self_pow hq.ne' _).trans_eq ey⟩,
        (clip hy (show y^q ≤ c by omega)).trans ey⟩
    · exact ⟨z, mem_Icc.mpr ⟨hz, (Nat.le_self_pow hr.ne' _).trans_eq ez⟩,
        (clip hz ez.le).trans ez⟩

/-- Enumerate ordered power values, with no dependence on a choice of representation. -/
def enumerateBelow (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range N ×ˢ range N ×ˢ range N).filter (fun t => test t.1 t.2.1 t.2.2))

theorem mem_enumerateBelow (N : ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ enumerateBelow N ↔ t ∈ values ∧ t.2.2 < N := by
  rcases t with ⟨a,b,c⟩
  simp only [enumerateBelow, mem_filter, mem_product, mem_range, test_iff]
  constructor
  · exact fun h => ⟨h.2,h.1.2.2⟩
  · rintro ⟨hv,hc⟩
    have he : a + b = c := hv.1
    exact ⟨⟨by omega, by omega, hc⟩,hv⟩

theorem correct : (enumerateBelow (bound 42) : Set (ℕ × ℕ × ℕ)) = values := by
  ext t
  rw [Finset.mem_coe, mem_enumerateBelow]
  refine and_iff_left_of_imp ?_
  rintro ⟨e,cop,x,y,z,p,q,r,hx,hy,hz,hp,hq,hr,ex,ey,ez,w⟩
  rw [← ex, ← ey] at cop
  rw [← ex, ← ey, ← ez] at e
  rw [← ez]
  exact uniform_bound hx hy hz hp hq hr e cop w

theorem finite_values : values.Finite := by
  rw [← correct]
  exact Finset.finite_toSet _

end FermatCatalan

