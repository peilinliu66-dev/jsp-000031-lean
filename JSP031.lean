/-
Copyright 2026 Peilin Liu
SPDX-License-Identifier: Apache-2.0
-/
import JSP031.Search

/-! # Fermat–Catalan (JSP-000031)

The `finite_values` theorem settles the problem as posed. Theorem `explicit`
gives a strict four-level tower estimate and the two cutoffs for the signatures.
Theorem `paper` implies the tower inequalities in the mathematical note.
The theorem `correct` gives an exact, finite enumeration of the distinct values.
-/

namespace FermatCatalan

theorem explicit {x y z p q r : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (e : x^p + y^q = z^r) (co : Nat.Coprime (x^p) (y^q)) (s : weight p q r < 1) :
    z^r < tower 4 (3200000 * (signatureIndex p q r + 2) + 2) ∧
    z^r < bound 42 ∧ (¬ [p,q,r].Perm [2,3,7] → z^r < bound 24) := by
  have h := (signature_bounds hx hy hz hp hq hr e co s).1
  refine ⟨h.trans_le (binary_bound _), uniform_bound hx hy hz hp hq hr e co s, ?_⟩
  intro hn
  exact explicit_bound hx hy hz hp hq hr e co (by decide : 0 < 24)
    (by push_cast; linarith [(signature hp hq hr s).resolve_right hn])

theorem paper {x y z p q r : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (e : x^p + y^q = z^r) (co : Nat.Coprime (x^p) (y^q)) (s : weight p q r < 1) :
    z^r < tower 6 (10^15 * signatureIndex p q r) ∧
    tower 6 (10^15 * signatureIndex p q r) ≤ tower 6 (10^15 * 42) ∧
    (¬ [p,q,r].Perm [2,3,7] → z^r < tower 6 (10^15 * 24)) := by
  have hd : 0 < signatureIndex p q r :=
    Nat.ceil_pos.mpr (one_div_pos.mpr (sub_pos.mpr s))
  obtain ⟨h1,h2,h3⟩ := signature_bounds hx hy hz hp hq hr e co s
  have h := h1.trans_le (paper_bound _ hd)
  exact ⟨h, tower_mono 6 (Nat.mul_le_mul_left _ h2), fun hn =>
    h.trans_le (tower_mono 6 (Nat.mul_le_mul_left _ (h3 hn)))⟩

end FermatCatalan

