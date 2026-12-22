# Lean proof of "When the carry is a sum of independent bits"

Lean 4 and Mathlib v4.37.0-rc2. This proves Theorem 1.1, Corollary 1.2 and Theorem 2.1 of the [paper](../paper/carry.pdf) in full, for all
n and r ≥ 2, with the equality cases. The binary theorem of Shepp–Olkin and Mateev is proved here too, not assumed. Remark 2.3, a sketch of a second proof, is
not formalized.

| Lean theorem | Statement | Paper |
| --- | --- | --- |
| `carry_theorem`, in [Main.lean](CarryBits/Main.lean) | `CarryStatement` | Theorem 1.1 |
| `entropy_theorem` | `EntropyStatement` | Corollary 1.2 |
| `attained_theorem` | `AttainedStatement` | the bound is attained for all n ≥ 1 and r ≥ 2 (Section 1) |
| `sections_theorem`, in [PolyMain.lean](CarryBits/PolyMain.lean) | `SectionsStatement` | Theorem 2.1 |

The statements are in [Statement.lean](CarryBits/Statement.lean) and [PolyStatement.lean](CarryBits/PolyStatement.lean). These files have
no proofs. They were written before the proofs and have not changed since.

## How to read the statements

- The variables are functions `X i : Ω → ℕ` on any probability space, measurable, independent in Mathlib's sense
  (`iIndepFun`), with `X i ω ≤ r`. `law P Y k` is the probability that `Y = k`.
- "At most two arbitrary laws" is a set `E` of at most two indices, with every other law log-concave or on `{0, r}`.
- Given the residue, the carry `S / r` has the law of a sum of independent `{0,1}`-valued variables on some probability space.
  Conditioning is Mathlib's `cond`.
- `entropy` is the sum of `-p log p` over all natural numbers, with the natural logarithm. `h m` is the entropy of the
  numbers `m.choose k / 2 ^ m`.

## What is trusted

The definitions in the two statement files, the Lean kernel and Mathlib. The proofs use only the axioms `propext`, `Classical.choice`
and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.

## Files

| File | Contents | Paper |
| --- | --- | --- |
| `Sign` | One sign change per period is preserved by a log-concave factor | Lemma 2.2 |
| `Sections` | Sections of polynomials and their values at negative numbers | (3) |
| `Roots` | Tracking the zeros through a product of positive factors | Theorem 2.1, Step 1 |
| `Bits`, `Limit` | Passage to all nonnegative factors, and the number of bits | Theorem 2.1, Step 2 |
| `Binary` | The binary theorem with its equality case | Lemma 3.1 |
| `Extremal` | Recovering the factors from their product at exp(πi/r) | end of Section 3 |
| `Entropy` | Entropy residue by residue | (6) |
| `Bridge`, `Main` | From random variables to polynomials and back | |
| `PolyMain` | Theorem 2.1 in terms of zeros | Theorem 2.1 |
| `Audit` | Prints the statements and the axioms | |

Two steps differ from the paper. Limits use compactness of the parameters of the bits instead of Hurwitz's theorem. The
equality case of the binary theorem does not use the concavity theorem of Hillion and Johnson: a maximizer exists by
compactness, averaging two unequal parameters increases the entropy, and for equal parameters p ≠ 1/2 thinning a binomial
variable shows that the derivative is not zero.

## Check

With [Elan](https://github.com/leanprover/elan) installed, in this folder:

```sh
lake exe cache get && lake build && lake env lean CarryBits/Audit.lean | diff - audit.txt && echo VERIFIED
```

It downloads a prebuilt Mathlib (several GB), builds the proof and compares the statements and the axioms with [audit.txt](audit.txt). The last
line printed should be `VERIFIED`. While compiling `Binary`, Lean may print "Error in Linarith.normalizeDenominatorsLHS". It is a stray message of a
tactic: the file compiles, and its proofs pass the kernel twice.

With a prebuilt Mathlib elsewhere, a clean build with warnings as errors, the same comparison and a second pass through the kernel, one
module at a time to spare memory:

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

AI systems wrote this proof. No person has checked it.
