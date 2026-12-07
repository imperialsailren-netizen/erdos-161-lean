# Erdős Problem #161 in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24771800.svg)](https://doi.org/10.5281/zenodo.24771800)

Machine-checked Lean 4 formalization (`v4.36.0`, Mathlib `v4.36.0`) of unconditional threshold results and the conditional Hypergraph Nikiforov reduction for **[Erdős Problem #161](https://www.erdosproblems.com/161)**, structured for submission to the [Palomar Registry](https://submit.palomar-registry.org/).

## Summary of Formalized Theorems

Let $F^{(t)}(n, \alpha)$ (`Erdos161.Spec.balancedColoringThreshold n t α`) denote the smallest $m$ such that there exists a $2$-coloring of the $t$-subsets of $[n]$ in which every $X \subseteq [n]$ with $|X| \ge m$ contains $> 0$ and $\ge \alpha \binom{|X|}{t}$ hyperedges of each color.

This repository exports eight zero-`sorry` headline theorems in `Challenge.lean` / `Solution.lean` (and `Erdos161.lean`) listed in `comparator.json`, using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Erdos161.upper_bound`**: Unconditional upper bound $F^{(t)}(n, \alpha) \le C_{t,\alpha}(\log n)^{1/(t-1)}$ for all $t \ge 2$ and $\alpha \in (0, 1/2)$ via Chernoff/KL tilting.
2. **`Erdos161.t3_unconditional`**: Complete unconditional resolution for $t = 3$: $F^{(3)}(n, \alpha) = \Theta_{n \to \infty}(F^{(3)}(n, \beta))$ for all $\alpha, \beta \in (0, 1/2)$.
3. **`Erdos161.cfs08_lower_bound`**: Unconditional Conlon–Fox–Sudakov (2010) polylogarithmic lower bound $F^{(t)}(n, \alpha) \ge c_{t,\alpha}(\log n)^\delta$ for all $t \ge 2$ and $\alpha \in (0, 1/2)$.
4. **`Erdos161.t4_window`**: Unconditional single-jump equivalence at $t = 4$ on the explicit discrepancy window $(343/838, 1/2)$.
5. **`Erdos161.all_t_window`**: Universal unconditional exact-exponent scaling $F^{(t)}(n, \alpha) = \Theta_{t,\alpha}((\log n)^{1/(t-1)})$ and comparability for every $t \ge 4$ on $(1/2 - \Delta_{\mathrm{CFS}}(t), 1/2)$, where $\Delta_{\mathrm{CFS}}(t) = \text{erdos161UniversalGap } t > 0$.
6. **`Erdos161.nikiforov_graphs`**: Unconditional Nikiforov (2008) theorem for all $2$-graphs: $\forall d \ge 2,\ \text{HypergraphNikiforovAt } 2\ d$.
7. **`Erdos161.erdos_1964_diagonal`**: Unconditional Erdős (1964) diagonal multipartite theorem: $\forall t \ge 2,\ \text{HypergraphNikiforovAt } t\ t$.
8. **`Erdos161.of_hypergraph_nikiforov`**: Conditional resolution `HypergraphNikiforovConjecture → TargetStmt` for all $t \ge 3$ and all $\alpha, \beta \in (0, 1/2)$.

## Mathematical Context (Mubayi 2026)

Dhruv Mubayi ([arXiv:2611.33108v1](https://arxiv.org/abs/2611.33108v1), November 2026) subsequently gave an informal proof of `HypergraphNikiforovConjecture` (Theorem 1) and established $F_{\mathrm{strict}}^{(t)}(n, \alpha) = \Theta_{t,\alpha}((\log n)^{1/(t-1)})$ for all $t \ge 2$ and $\alpha \in (0, 1/2)$ (Corollary 3), where $F_{\mathrm{strict}}$ requires strictly more than $\alpha \binom{|X|}{t}$ edges of each color. For each fixed $0 < \alpha < 1/2$,

$$F_{\mathrm{strict}}^{(t)}(n, \alpha/2) \le F^{(t)}(n, \alpha) \le F_{\mathrm{strict}}^{(t)}(n, \alpha)$$

(the $0 < \text{count}$ clause in `balancedColoringThreshold` ensures the lower comparison holds even on subsets with no $t$-edges), so Corollary 3 determines the exact asymptotic order for all positive densities $\alpha \in (0, 1/2)$. Whether there is a jump at $\alpha = 0$ for triples ($t = 3$) remains open. Mubayi's Theorem 1 is not formalized in this repository.

## Repository Modules

| Module | File | Role | Lines |
|---|---|---|---|
| `Challenge` | `Challenge.lean` | Self-contained auditable target statements (`by sorry`) | 160 |
| `Solution` | `Solution.lean` | Proof entrypoints matching `Challenge.lean` | 82 |
| `Erdos161.Spec` | `Erdos161/Spec.lean` | Core problem definitions and target propositions | 118 |
| `Erdos161.UpperBound` | `Erdos161/UpperBound.lean` | Chernoff/KL probabilistic upper bound (`t ≥ 2`) | 467 |
| `Erdos161.T3` | `Erdos161/T3.lean` | Full unconditional `t = 3` proof (`=Θ[atTop]`) | 1652 |
| `Erdos161.CFS08` | `Erdos161/CFS08.lean` | Ramsey supersaturation & Erdős (1964) multipartite base | 1227 |
| `Erdos161.T4Window` | `Erdos161/T4Window.lean` | Bernstein 4-point duality window for `t = 4` | 1166 |
| `Erdos161.AllTWindow` | `Erdos161/AllTWindow.lean` | Universal divided-difference window (`t ≥ 4`) | 1691 |
| `Erdos161.NikiforovReduction` | `Erdos161/NikiforovReduction.lean` | Nikiforov (2008), Erdős (1964), and `HNC → TargetStmt` | 1577 |

## Verification

Requires `elan` (`leanprover/lean4:v4.36.0` from `lean-toolchain`):

```bash
lake exe cache get
./scripts/verify.sh
```

`./scripts/verify.sh` checks:
1. Lean `module` headers, file size / line-count caps, zero project-local imports in `Challenge.lean`, and static anti-cheat scan (zero `sorry`, `admit`, custom `axiom`, `opaque`, `native_decide`, or unsafe compiler escapes across `Erdos161.lean`, `Erdos161/*.lean`, and `Solution.lean`).
2. Full `lake build Erdos161 Challenge Solution`.
3. Kernel type equality and `#print axioms` audit for all eight compared theorems in `Solution.lean` (standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

## Workflow Disclosure

Mathematical decomposition, proof blueprints, and statement auditing were authored in Lean 4 with assistance from automated LLM proof-synthesis and diagnostic workflows; every declaration in `Solution.lean` and `Erdos161.lean` passes Lean 4's kernel type checker with zero `sorry` and standard axioms only.
