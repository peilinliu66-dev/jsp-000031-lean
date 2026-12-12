# Effective Fermat–Catalan bounds · JSP-000031

[Peilin Liu](https://github.com/peilinliu66-dev), 13 December 2026. Lean implementation with OpenAI Codex.

[Main theorems](JSP031.lean) · [Finite search](JSP031/Search.lean) · [Expanded statements and checks](Verify031.lean) · [Mathematical note](https://github.com/peilinliu66-dev/number-theory-notes/blob/4f5b3e74d67033b0ef164d6d47e4858dce0059b6/JSP-000031.md)

For positive integers with $A=x^p$, $B=y^q$, $C=z^r$, $A+B=C$, $\gcd(A,B)=1$ and $s=1/p+1/q+1/r<1$, put $d=\lceil 1/(1-s)\rceil$. Write $T_0(t)=t$ and $T_{i+1}(t)=2^{T_i(t)}$.

* `FermatCatalan.finite_values` proves finiteness of the ordered triples $(A,B,C)$. The exponents and bases are existential witnesses.
* `FermatCatalan.explicit` proves the stronger estimate $C<T_4(3200000(d+2)+2)$. The proof bounds the logarithm of the radical by $s\log C$ and applies the logarithmic effective abc theorem at $\eta=1/(d+2)$. See [Bound](JSP031/Bound.lean) and [Tower](JSP031/Tower.lean).
* [Signature](JSP031/Signature.lean) gives $d\le 42$ and $d\le 24$ outside permutations of $(2,3,7)$ via the reciprocal sums. Theorem `FermatCatalan.paper` recovers both six-level estimates of Theorem 1 in the note.
* `FermatCatalan.correct` proves that the computable finite set `enumerateBelow (bound 42)` contains exactly the value triples. The search tests the reciprocals by cross-multiplication and uses bounded witnesses instead of factorization. Each exponent can be truncated at $\max(C,128)$, since nonunit bases already have smaller exponents, and the total increase in the weight is at most $3/128<1/42$. This handles unit values. The search bound is far too large to run exhaustively.

## Dependencies and prior work

This is an independent formalization of the effective bounds. The implication from abc to qualitative finiteness is classical. See the note for earlier work. An [unconditional qualitative Lean proof by Mark Prizmic](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/54bf62b24ebd9ae34f989d375e2a3bff385fca89/lean/openai_unconditional/MarkPort/UnconditionalFermatCatalan.lean) also exists. No code from earlier Fermat–Catalan proofs is included.

The three inputs [Rational.Deduction](OAI/NumberTheory/ABC/Effective/Rational/Deduction.lean), [Line.Nonvanishing](OAI/NumberTheory/ABC/Effective/Line/Nonvanishing.lean) and [OneTarget](OAI/NumberTheory/ABC/Effective/OneTarget.lean) yield the [OpenAI logarithmic radical inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L22-L28). The required OAI modules from this revision are included under the [Apache License 2.0](LICENSE), with their original notices.

## Reproduce

Lean 4.34.1 and the Mathlib revision are pinned. From the repository root on Linux or WSL, run

```bash
export LEAN_NUM_THREADS=5
lake exe cache get $(cat mathlib-imports.txt)
lake build JSP031
lake env lean Verify031.lean
```

The expanded statements and all four local axiom checks passed. The axiom sets were `[propext, Classical.choice, Quot.sound]`.

