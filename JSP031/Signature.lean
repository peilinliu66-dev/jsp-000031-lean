/-
Copyright 2026 Peilin Liu
SPDX-License-Identifier: Apache-2.0
-/
import JSP031.Bound

namespace FermatCatalan

private theorem weight_mono {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a ≤ x) (k : b ≤ y) (l : c ≤ z) :
    weight x y z ≤ weight a b c :=
  add_le_add (add_le_add
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h))
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast k)))
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l))

private theorem ordered {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : weight a b c < 1) :
    weight a b c ≤ 23 / 24 ∨ [a,b,c] = [2,3,7] := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have h2 : 2 ≤ a := by
    by_contra! h'
    have hw := weight_mono ha hb hc (show a ≤ 1 by omega) (le_refl b) (le_refl c)
    have : 1 ≤ weight 1 b c := by
      unfold weight
      have h0 : 0 ≤ (1 : ℝ) / b := by positivity
      have h1 : 0 ≤ (1 : ℝ) / c := by positivity
      push_cast
      linarith
    exact (not_lt_of_ge (this.trans hw)) h
  by_cases h3 : 3 ≤ a
  · have hc4 : 4 ≤ c := by
      by_contra! hc'
      have hw := weight_mono ha hb hc (show a ≤ 3 by omega)
        (show b ≤ 3 by omega) (show c ≤ 3 by omega)
      exact (not_lt_of_ge (le_trans (by norm_num [weight]) hw)) h
    exact Or.inl ((weight_mono (by decide) (by decide) (by decide)
      h3 (h3.trans hab) hc4).trans (by norm_num [weight]))
  have hb3 : 3 ≤ b := by
    by_contra! hb'
    have hw := weight_mono ha hb hc (show a ≤ 2 by omega) (show b ≤ 2 by omega) (le_refl c)
    have : 1 ≤ weight 2 2 c := by
      unfold weight
      have h0 : 0 ≤ (1 : ℝ) / c := by positivity
      push_cast
      linarith
    exact (not_lt_of_ge (this.trans hw)) h
  by_cases h4 : 4 ≤ b
  · have hc5 : 5 ≤ c := by
      by_contra! hc'
      have hw := weight_mono ha hb hc (show a ≤ 2 by omega)
        (show b ≤ 4 by omega) (show c ≤ 4 by omega)
      exact (not_lt_of_ge (le_trans (by norm_num [weight]) hw)) h
    exact Or.inl ((weight_mono (by decide) (by decide) (by decide)
      h2 h4 hc5).trans (by norm_num [weight]))
  have hc7 : 7 ≤ c := by
    by_contra! hc'
    have hw := weight_mono ha hb hc (show a ≤ 2 by omega)
      (show b ≤ 3 by omega) (show c ≤ 6 by omega)
    exact (not_lt_of_ge (le_trans (by norm_num [weight]) hw)) h
  rcases hc7.eq_or_lt with he|he
  · right
    rw [show a = 2 by omega, show b = 3 by omega, ← he]
  exact Or.inl ((weight_mono (by decide) (by decide) (by decide)
    h2 hb3 (show 8 ≤ c by omega)).trans (by norm_num [weight]))

private theorem perm_weight {p q r a b c : ℕ} (h : [p,q,r].Perm [a,b,c]) :
    weight p q r = weight a b c := by
  simpa [weight, add_assoc] using (h.map (fun k : ℕ => 1 / (k : ℝ))).sum_eq

theorem signature {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : weight p q r < 1) : weight p q r ≤ 23 / 24 ∨ [p,q,r].Perm [2,3,7] := by
  have aux : ∀ a b c : ℕ, 0 < a → a ≤ b → b ≤ c → [p,q,r].Perm [a,b,c] →
      weight p q r ≤ 23 / 24 ∨ [p,q,r].Perm [2,3,7] := by
    intro a b c ha hab hbc e
    rw [perm_weight e] at h ⊢
    rcases ordered ha hab hbc h with t|t
    · exact .inl t
    · exact .inr (t ▸ e)
  have h1 : [p,q,r].Perm [q,p,r] := List.Perm.swap _ _ _
  have h2 : [p,q,r].Perm [p,r,q] := List.Perm.cons _ (.swap _ _ _)
  rcases le_total p q with pq|qp
  · rcases le_total q r with qr|rq
    · exact aux p q r hp pq qr (.refl _)
    rcases le_total p r with pr|rp
    · exact aux p r q hp pr rq h2
    · exact aux r p q hr rp pq (h2.trans (.swap _ _ _))
  · have h3 : [p,q,r].Perm [q,r,p] := h1.trans (.cons _ (.swap _ _ _))
    rcases le_total p r with pr|rp
    · exact aux q p r hq qp pr h1
    rcases le_total q r with qr|rq
    · exact aux q r p hq qr rp h3
    · exact aux r q p hr rq qp (h3.trans (.swap _ _ _))

theorem gap42 {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : weight p q r < 1) : weight p q r ≤ 41 / 42 := by
  rcases signature hp hq hr h with hw|he
  · linarith
  · rw [perm_weight he]
    norm_num [weight]

end FermatCatalan

