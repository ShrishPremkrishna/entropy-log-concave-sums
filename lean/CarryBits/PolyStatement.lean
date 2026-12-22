import CarryBits.Statement

/-!
# Statement of the polynomial theorem

This file states Theorem 2.1 of the paper and contains no proofs. The sections of a polynomial
`F` are the polynomials `G 0, …, G (r-1)` with `F = ∑ j < r, X ^ j * G j (X ^ r)`.
-/

open Polynomial Finset

namespace CarryBits

/-- **Theorem 2.1.** Let `F` be a product of nonzero polynomials of degree at most `r` with
nonnegative coefficients, all but at most two of them log-concave or of the form `α + β X ^ r`.
Then each section of `F` is zero or has only real, nonpositive zeros. -/
def SectionsStatement : Prop :=
  ∀ (n r : ℕ) (P : Fin n → ℝ[X]), 2 ≤ r →
    (∀ i, P i ≠ 0 ∧ (P i).natDegree ≤ r ∧ ∀ k, 0 ≤ (P i).coeff k) →
    (∃ E : Finset (Fin n), E.card ≤ 2 ∧
      ∀ i ∉ E, LogConcave (P i).coeff ∨ ∃ α β : ℝ, P i = C α + C β * X ^ r) →
    ∀ G : ℕ → ℝ[X], ∏ i, P i = ∑ j ∈ range r, X ^ j * (G j).comp (X ^ r) →
      ∀ j < r, G j = 0 ∨ ∀ z : ℂ, aeval z (G j) = 0 → ∃ x : ℝ, x ≤ 0 ∧ z = x

end CarryBits
