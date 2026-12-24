# When the carry is a sum of independent bits

Shrish Premkrishna · December 22, 2026

[Paper (PDF)](paper/carry.pdf) · [LaTeX source](paper/carry.tex) · [Lean proof](lean/README.md)

How large can the entropy of a sum S of n independent variables on {0, …, r} be? Kovačević
([arXiv:2008.01138](https://arxiv.org/abs/2008.01138)) conjectured the exact maximum.

- **The bound (Corollary 1.2).** The conjectured maximum is right, with its equality cases, for all n and r when at most two of
  the variables are arbitrary and each of the others is log-concave or lives on the two endpoints 0 and r.
- **The reason (Theorem 1.1).** Write S = rK + J with 0 ≤ J < r. Given J, the carry K is distributed as a sum of independent bits.
- **Behind it (Theorem 2.1).** Take a product of polynomials of degree at most r with nonnegative coefficients, all but at most two of
  them log-concave or of the form α + βz^r. Its r-sections, the polynomials formed by every r-th coefficient, are zero or have only
  real zeros.

The full conjecture remains open. Kovačević proved the case where all but two variables live on the endpoints, and all of r = 2. Schubr
([preprint](https://doi.org/10.5281/zenodo.25109348)) reports a proof for r ≤ 5, and Badalov
([preprint](https://doi.org/10.6084/m9.figshare.35204350)) one for r = 3. For log-concave or endpoint laws only, the result for r = 3 was already contained in a
[manuscript by LUOLINGc325](https://github.com/LUOLINGc325/EDGE-Public/tree/a38c3db0838a/papers/quaternary-sum-entropy) first posted on November 25, 2026, which we found after the first version was public.
For r = 4 its main theorem gives the bound at once, without the equality cases. The paper says in detail what was known before.

Not yet named in the paper: [Yongxian Zhang](https://github.com/mxym/math/tree/main/research/kovacevic-symmetric-sums) (November 18, 2026) proved
the bound for all n and r when all but one of the variables are symmetric about r/2. That class and ours overlap, and neither contains the other.
We have not checked the proof.

## The Lean proof

Lean checks Theorem 1.1, Corollary 1.2 and Theorem 2.1 in full, as `CarryBits.carry_theorem`, `CarryBits.entropy_theorem` and
`CarryBits.sections_theorem`. It uses the three standard axioms and assumes no result from the literature. **Not in Lean:** Remark 2.3,
a sketch of how Theorem 2.1 also follows from results of Brändén.

With [Elan](https://github.com/leanprover/elan) installed, this rebuilds the proof and compares its statements and axioms with the
recorded ones:

```sh
cd lean && lake exe cache get && lake build && lake env lean CarryBits/Audit.lean | diff - audit.txt && echo VERIFIED
```

The last line it prints should be `VERIFIED`. The first step downloads a prebuilt Mathlib, several GB.

## Provenance and licences

AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the Lean formalization, searched the literature and wrote the
paper. No person has checked the argument. The literature search found no earlier proof beyond the cases named above
but was not exhaustive.

`make pdf` rebuilds the paper. Licences: [CC BY 4.0](paper/LICENSE) for the paper, [MIT](lean/LICENSE) for the Lean code.
