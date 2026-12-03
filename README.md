# Erdős Problem #161 in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24771800.svg)](https://doi.org/10.5281/zenodo.24771800)

Machine-checked Lean 4 formalization (`v4.27.0`, Mathlib `v4.27.0`) of unconditional threshold results and the conditional Hypergraph Nikiforov reduction for **[Erdős Problem #161](https://www.erdosproblems.com/161)**.

## Summary of Formalized Theorems

Let $F^{(t)}(n, \alpha)$ (`Erdos161.Spec.balancedColoringThreshold n t α`) denote the smallest $m$ such that there exists a $2$-coloring of the $t$-subsets of $[n]$ in which every $X \subseteq [n]$ with $|X| \ge m$ contains $> 0$ and $\ge \alpha \binom{|X|}{t}$ hyperedges of each color.

This repository exports six zero-`sorry` headline theorems in `Erdos161.lean` using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Erdos161.upper_bound`** (`Spec.TargetStmtUpperBound`): Unconditional upper bound $F^{(t)}(n, \alpha) \le C_{t,\alpha}(\log n)^{1/(t-1)}$ for all $t \ge 2$ and $\alpha \in (0, 1/2)$ via Chernoff/KL tilting.
2. **`Erdos161.t3_unconditional`** (`Spec.TargetStmtT3`): Complete unconditional resolution for $t = 3$: $F^{(3)}(n, \alpha) = \Theta_{n \to \infty}(F^{(3)}(n, \beta))$ for all $\alpha, \beta \in (0, 1/2)$.
3. **`Erdos161.cfs08_lower_bound`** (`Spec.TargetStmtCFS08LowerBound`): Unconditional polylogarithmic lower bound $F^{(t)}(n, \alpha) \ge c_{t,\alpha}(\log n)^\delta$ for all $t \ge 2$ and $\alpha \in (0, 1/2)$.
4. **`Erdos161.t4_window`** (`Spec.TargetStmtT4Window`): Unconditional single-jump equivalence at $t = 4$ on the explicit discrepancy window $(343/838, 1/2)$.
5. **`Erdos161.all_t_window`** (`Spec.TargetStmtAllTWindow`): Universal unconditional exact-exponent scaling $F^{(t)}(n, \alpha) = \Theta_{t,\alpha}((\log n)^{1/(t-1)})$ and comparability for every $t \ge 4$ on $(1/2 - \Delta_{\mathrm{CFS}}(t), 1/2)$, where $\Delta_{\mathrm{CFS}}(t) = \text{erdos161UniversalGap } t > 0$.
6. **`Erdos161.nikiforov_reduction`** (`Spec.TargetStmtNikiforovReduction`):
   - **Unconditional Nikiforov (2008)** for all $2$-graphs: $\forall d \ge 2,\ \text{HypergraphNikiforovAt } 2\ d$.
   - **Unconditional Erdős (1964)** along the diagonal: $\forall t \ge 2,\ \text{HypergraphNikiforovAt } t\ t$.
   - **Full Conditional Resolution**: `HypergraphNikiforovConjecture → TargetStmt` for all $t \ge 3$ and all $\alpha, \beta \in (0, 1/2)$.

The intermediate discrepancy regime for general hypergraphs ($t \ge 4$ away from $0$ and $1/2$) remains an open problem equivalent up to `TargetStmt` to `HypergraphNikiforovConjecture`.

## Repository Modules

| Module | File | Role | Lines | Decls |
|---|---|---|---:|---:|
| `Erdos161.Spec` | `Erdos161/Spec.lean` | Core problem definitions and target propositions | 114 | 12 |
| `Erdos161.UpperBound` | `Erdos161/UpperBound.lean` | Chernoff/KL probabilistic upper bound (`t ≥ 2`) | 463 | 7 |
| `Erdos161.T3` | `Erdos161/T3.lean` | Full unconditional `t = 3` proof (`=Θ[atTop]`) | 1646 | 6 |
| `Erdos161.CFS08` | `Erdos161/CFS08.lean` | Ramsey supersaturation & Erdős (1964) multipartite base | 1223 | 7 |
| `Erdos161.T4Window` | `Erdos161/T4Window.lean` | Bernstein 4-point duality window for `t = 4` | 1163 | 14 |
| `Erdos161.AllTWindow` | `Erdos161/AllTWindow.lean` | Universal divided-difference window (`t ≥ 4`) | 1687 | 12 |
| `Erdos161.NikiforovReduction` | `Erdos161/NikiforovReduction.lean` | Nikiforov (2008), Erdős (1964), and `HNC → TargetStmt` | 1573 | 18 |

Proof code total: **7755** lines across **6** proof modules (**64** lemmas and theorems), plus `Erdos161/Spec.lean` and the root export `Erdos161.lean` (**7869** lines before `Erdos161.lean`).

## Verification

Requires `elan` (`leanprover/lean4:v4.27.0` from `lean-toolchain`):

```bash
lake exe cache get
./scripts/verify.sh
```

`./scripts/verify.sh` performs four checks:
1. Static scan ensuring zero `sorry`, `admit`, custom `axiom`, `opaque`, `native_decide`, or unsafe compiler escapes.
2. Full `lake build Erdos161`.
3. Kernel type equality and `#print axioms` audit for all six theorems in `Erdos161.lean`.
4. Full module replay via `lake exe lean4checker` on all seven `Erdos161.*` submodules.

## Workflow Disclosure & Release Notes

- **AI-assisted formalization**: Mathematical decomposition, proof blueprints, and statement auditing were authored in Lean 4 with assistance from automated LLM proof-synthesis and diagnostic workflows; every declaration passes Lean 4's type checker and independent `lean4checker` kernel replay with zero `sorry` and standard axioms only.
- **Palomar Registry note**: Direct submission to [Palomar](https://submit.palomar-registry.org/) requires `lean-toolchain >= leanprover/lean4:v4.35.0-rc2` (`module` / `public section` header syntax and `Challenge.lean` / `Solution.lean` / `comparator.json`). This release targets `v4.27.0` to match the pinned Mathlib build (`a3a10db0e9d66acbebf76c5e6a135066525ac900`) and can be bumped when upgrading Mathlib for Palomar submission or linking from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/161.lean).
