# Isomorphic Nonembeddings of Nonreflexive Lorentz Spaces at the Threshold q = 1 Under Projective Tensor Products (arXiv:2611.27153)

Lean 4 formalization and companion AMS LaTeX paper resolving the nonreflexive $q = 1$ Lorentz projective-tensor nonembedding problem of Ying Xu, Zhiyao Fang, and Qi Liu (*Isomorphic nonembeddings of Lorentz spaces under tensor products*, [arXiv:2611.27153](https://arxiv.org/abs/2611.27153), Remark 3.10) across all $1 < p < \infty$ (including $p = 2$) over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, together with the complete scalar $L_1(\Omega, \mu; \mathbb{K})$ and $p = 1$ phase diagram.

## Main Formalized Results

All public declarations live in namespace `Arxiv261127153` in `Arxiv261127153.lean` and depend only on `[propext, Classical.choice, Quot.sound]`:

- `exists_isLorentzSpace_one`, `exists_isProjectiveTensor`: unconditional existence of $\mathbb{K}$-Banach spaces realizing $L_{p,1}(\alpha, \mu; \mathbb{K})$ for every $p \ge 1$ and the completed projective tensor product $E \widehat{\otimes}_\pi F$.
- `arxiv_2611_27153`, `stabilizationClass_nonembedding`: for $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every $1 < p < \infty$ (including $p = 2$), any nontrivial $\mathbb{K}$-Banach space $Y$, and any $\mathbb{K}$-Banach space $X$ with an $\ell_1$-FDD — or more generally any $X$ isomorphic to a complemented subspace of a countable $\ell_1$-direct sum of finite-dimensional spaces — $\ell_{p,1}(\mathbb{K}) \widehat{\otimes}_\pi Y \not\hookrightarrow L_{p,1}((0, 1); \mathbb{K}) \widehat{\otimes}_\pi X$.
- `base_lorentz_nonembedding`, `finiteBlock_l1Sum_nonembedding`, `l1_isomorphicallyEmbeds_lorentzSeq`: for every $1 < p < \infty$ (including $p = 2$), $\ell_{p,1}(\mathbb{K}) \not\hookrightarrow L_{p,1}((0, 1); \mathbb{K})$ and $\ell_{p,1}(\mathbb{K}) \not\hookrightarrow \bigl(\bigoplus_{n=0}^\infty \ell_{p,1}^{n+1}(\mathbb{K})\bigr)_{\ell_1}$, while $\ell_1(\mathbb{K}) \hookrightarrow \ell_{p,1}(\mathbb{K})$ for all $p \ge 1$.
- `lorentzSeq_isomorphicallyEmbeds_L1`, `scalar_L1_dichotomy_subquadratic`: for $1 < p < 2$, $\ell_{p,1}(\mathbb{K}) \hookrightarrow L_1((0, 1); \mathbb{K})$, and for every standard Borel probability space $(\Omega, \mu)$, $\ell_{p,1}(\mathbb{K}) \widehat{\otimes}_\pi L_1(\Omega, \mu; \mathbb{K}) \hookrightarrow L_{p,1}((0, 1); \mathbb{K}) \widehat{\otimes}_\pi L_1(\Omega, \mu; \mathbb{K})$ if and only if $\mu$ has a positive nonatomic part.
- `scalar_L1_nonembedding_superquadratic`: for $2 < p < \infty$, every measure space $(\Omega, \mu)$, and every nontrivial $\mathbb{K}$-Banach space $Y$, $\ell_{p,1}(\mathbb{K}) \widehat{\otimes}_\pi Y \not\hookrightarrow L_{p,1}((0, 1); \mathbb{K}) \widehat{\otimes}_\pi L_1(\Omega, \mu; \mathbb{K})$.
- `endpoint_p1_projectiveTensor_embeds`: at $p = 1$, $\ell_{1,1}(\mathbb{K}) \widehat{\otimes}_\pi X \hookrightarrow L_{1,1}((0, 1); \mathbb{K}) \widehat{\otimes}_\pi X$ for every $\mathbb{K}$-Banach space $X$.

## Repository Layout

- `Arxiv261127153.lean` — complete, self-contained Lean 4 development (10 public definitions and 11 public theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — statement-only specification, solution wrapper, and `comparator` configuration.
- `paper/arxiv_2611_27153.tex`, `paper/arxiv_2611_27153.pdf` — 24-page companion AMS LaTeX paper.
- `formalization.yaml` — `v0.4` formalization metadata.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (`LICENSE`).
