# Entropy of Permutations with Biased Pairwise Comparisons

Project initiated by **Bjoern Z.**

How much randomness can a ranking retain if the order of every pair is biased? This paper gives entropy bounds for random permutations and for the relative order of marked elements in a uniformly sampled linear extension of a finite poset.

**Read the paper:** [English PDF](paper/en/Entropy_of_Permutations_with_Biased_Pairwise_Comparisons.pdf) · [Deutsches PDF](paper/de/Entropie_verzerrter_Permutationen.pdf). The LaTeX sources are available in [English](paper/en/Entropy_of_Permutations_with_Biased_Pairwise_Comparisons.tex) and [German](paper/de/Entropie_verzerrter_Permutationen.tex).

## Results

1. Fix a reference order on $k$ labels and a number $0\le e<1/2$. If each reference pair is reversed with probability at most $e$, the largest possible Shannon entropy divided by $\ln(k!)$ tends to $2e$ as $k$ grows. The coefficient is sharp.
2. If every pair probability differs from $1/2$ by at least a fixed $0<\delta\le 1/2$, the limiting upper bound on that entropy fraction is $1-4\delta^2$. The majority directions may contain cycles.
3. Mark $k\ge 2$ elements of a finite poset and choose a linear extension uniformly. Suppose the less likely orientation of each marked pair has probability at most a fixed $0<q_0<\exp(-1)$. The entropy of the order of those marks is at most $C(q_0)k[1+\ln\ln(k+2)]$, where the constant depends only on $q_0$. There can be arbitrarily many unmarked elements.

## Check the proofs

With [elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The toolchain and dependency manifest pin Lean and mathlib to v4.36.0.

```sh
lake exe cache get
lake build
lake env lean checks/Verify.lean
```

The last command checks that the three proof terms have exactly the types declared for Theorems 1–3 and prints their axiom dependencies. The expected list for each theorem is `propext`, `Classical.choice` and `Quot.sound`.

| Result | Lean proof |
| --- | --- |
| Theorem 1 | [satz1](EntropiePerm/Satz1Abschluss.lean) |
| Theorem 2 | [satz2](EntropiePerm/Satz2Abschluss.lean) |
| Theorem 3 | [satz3](EntropiePerm/Satz3Abschluss.lean) |

The [formal statements](EntropiePerm/Statements.lean) specify the probability laws and quantifiers. The paper and formalization were developed with AI assistance. Independent expert review is pending, and priority remains open.

The proof of Theorem 3 uses Jonathan Ho’s Lean formalization of the Prékopa–Leindler inequality. The adapted files retain their original notices. [Upstream source and exact revision](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f) · [Adaptation notes](HO_QUELLE.md) · [Apache 2.0 license for the Ho modules](LICENSE-Ho-Apache-2.0.txt)
