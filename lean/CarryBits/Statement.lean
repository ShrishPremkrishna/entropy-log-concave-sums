import Mathlib

/-!
# Statements

Independent random variables `X 0, …, X (n-1)` take values in `{0, …, r}` and have sum `S`.
The carry is `S / r` and the residue is `S % r`. This file states Theorem 1.1 and
Corollary 1.2 of the paper and contains no proofs.
-/

open MeasureTheory ProbabilityTheory

namespace CarryBits

/-- The probability that `Y = k`. -/
noncomputable def law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℕ) (k : ℕ) : ℝ :=
  P.real {ω | Y ω = k}

/-- The support is an interval, and `p (k+1) ^ 2 ≥ p k * p (k+2)`. -/
def LogConcave (p : ℕ → ℝ) : Prop :=
  (∀ a b c, a ≤ b → b ≤ c → p a ≠ 0 → p c ≠ 0 → p b ≠ 0) ∧
    ∀ k, p k * p (k + 2) ≤ p (k + 1) ^ 2

/-- All the mass is on `0` and `r`. -/
def EndpointLaw (r : ℕ) (p : ℕ → ℝ) : Prop :=
  p 0 + p r = 1

/-- The hypotheses on the variables: they are independent with values in `{0, …, r}`, and all
but at most two of them have a log-concave law or an endpoint law. -/
structure Admissible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n r : ℕ)
    (X : Fin n → Ω → ℕ) : Prop where
  measurable : ∀ i, Measurable (X i)
  independent : iIndepFun X P
  le : ∀ i ω, X i ω ≤ r
  shape : ∃ E : Finset (Fin n), E.card ≤ 2 ∧
    ∀ i ∉ E, LogConcave (law P (X i)) ∨ EndpointLaw r (law P (X i))

/-- `p` is the law of a sum of `m` independent variables with values in `{0, 1}`. -/
def IsSumOfBits (m : ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : Fin m → Ω → ℕ),
    IsProbabilityMeasure P ∧ (∀ i, Measurable (B i)) ∧ iIndepFun B P ∧ (∀ i ω, B i ω ≤ 1) ∧
      ∀ k, law P (fun ω => ∑ i, B i ω) k = p k

/-- **Theorem 1.1.** Given a residue `j` of positive probability, the carry is distributed as a
sum of independent bits, `n` of them if `j = 0` and `n - 1` otherwise. -/
def CarryStatement : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n r : ℕ) (X : Fin n → Ω → ℕ), 2 ≤ r → Admissible P n r X →
    ∀ j < r, P {ω | (∑ i, X i ω) % r = j} ≠ 0 →
      IsSumOfBits (if j = 0 then n else n - 1)
        (law (P[|{ω | (∑ i, X i ω) % r = j}]) fun ω => (∑ i, X i ω) / r)

/-- Shannon entropy in nats, `∑ -p log p`. -/
noncomputable def entropy (p : ℕ → ℝ) : ℝ :=
  ∑' k, -(p k * Real.log (p k))

/-- The entropy of the binomial law with parameters `m` and `1/2`. -/
noncomputable def h (m : ℕ) : ℝ :=
  entropy fun k => (m.choose k : ℝ) / 2 ^ m

/-- The number `Z` in the bound. -/
noncomputable def Z (n r : ℕ) : ℝ :=
  Real.exp (h n) + (r - 1) * Real.exp (h (n - 1))

/-- **Corollary 1.2.** The entropy of the sum is at most `log Z`. Equality holds exactly when,
for some index `a`, all the other variables are fair on `{0, r}` and `X a` has the law `q`
of the paper. -/
def EntropyStatement : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n r : ℕ) (X : Fin n → Ω → ℕ), 1 ≤ n → 2 ≤ r → Admissible P n r X →
    entropy (law P fun ω => ∑ i, X i ω) ≤ Real.log (Z n r) ∧
    (entropy (law P fun ω => ∑ i, X i ω) = Real.log (Z n r) ↔
      ∃ a, (∀ i ≠ a, law P (X i) 0 = 1 / 2 ∧ law P (X i) r = 1 / 2) ∧
        law P (X a) 0 = Real.exp (h n) / (2 * Z n r) ∧
        law P (X a) r = Real.exp (h n) / (2 * Z n r) ∧
        ∀ k, 0 < k → k < r → law P (X a) k = Real.exp (h (n - 1)) / Z n r)

/-- The bound is attained: for all `n` and `r` some admissible variables reach it. -/
def AttainedStatement : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 2 ≤ r →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → ℕ),
      IsProbabilityMeasure P ∧ Admissible P n r X ∧
        entropy (law P fun ω => ∑ i, X i ω) = Real.log (Z n r)

end CarryBits
