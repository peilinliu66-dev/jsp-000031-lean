import JSP031

open FermatCatalan

example :
    {t : ℕ × ℕ × ℕ | t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
        x^p = t.1 ∧ y^q = t.2.1 ∧ z^r = t.2.2 ∧
        1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) < 1}.Finite :=
  finite_values

example {x y z p q r : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (e : x^p + y^q = z^r) (co : Nat.Coprime (x^p) (y^q))
    (s : 1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) < 1) :
    z^r < tower 4 (3200000 * (⌈1 / (1 - (1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ)))⌉₊ + 2) + 2) :=
  (explicit hx hy hz hp hq hr e co s).1

#print axioms FermatCatalan.explicit
#print axioms FermatCatalan.paper
#print axioms FermatCatalan.correct
#print axioms FermatCatalan.finite_values

