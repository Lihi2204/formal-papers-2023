# Uniqueness and homogeneity of non-separable Urysohn universal ultrametric spaces

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yoshito Ishiki, *Uniqueness and homogeneity of non-separable Urysohn universal ultrametric spaces* (`arXiv:2302.00306v4`, 2023), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on three localized proof-step slips in Yoshito Ishiki, *Uniqueness and homogeneity of non-separable Urysohn universal ultrametric spaces* (`arXiv:2302.00306v4`, `Unique.tex`), together with Lean 4 counterexamples on the paper's canonical spaces and the repairs used in this formalization.

---

### 1. Transfinite induction ordering in Theorem 3.3 (`Unique.tex`, lines 1481–1496)

#### Source location and statement
In the proof of Theorem 3.3 (`Unique.tex`, lines 1410–1524), the author fixes a well-ordering $\{S_\alpha\}_{\alpha < \kappa}$ of $\mathrm{TEN}(R) \cap [S, R]$ (or $\mathrm{TEN}(R)$) and constructs isometric bijections $g_\alpha \colon \Pi_X(S_\alpha) \to \Pi_Y(S_\alpha)$ by transfinite recursion on $\alpha < \kappa$:
- **Case 1 (`Unique.tex`, lines 1481–1486)**: *"Moreover, for all $\gamma < \kappa$ with $\alpha < \gamma$ such that $S_\gamma \subseteq S_\alpha$, we define $g_\gamma = g_\beta|_{\Pi_X(S_\gamma)}$."*
- **Case 2 (`Unique.tex`, lines 1489–1496)**: When there exists $\beta < \kappa$ with $\Pi_X(S_\alpha) \subseteq \Pi_X(S_\beta)$ (and $S_\alpha \neq S_\beta$), *"Take a minimal ordinal $\beta < \kappa$ such that $S_\alpha \subseteq S_\beta$. Then, at the $\beta$-th step, the map $g_\alpha$ has been already defined by $g_\alpha = g_\beta|_{\Pi_X(S_\alpha)}$."*

#### Note
1. In Case 1, $g_\beta$ is an index typo for $g_\alpha$.
2. In Case 2, the well-ordering $\{S_\alpha\}_{\alpha < \kappa}$ is not assumed to refine set inclusion, so the minimal $\beta < \kappa$ with $S_\alpha \subsetneq S_\beta$ can satisfy $\alpha < \beta$. At stage $\alpha$ of the transfinite recursion, stage $\beta > \alpha$ has not yet been executed, so $g_\beta$ (and hence $g_\beta|_{\Pi_X(S_\alpha)}$) is not yet defined.

#### Lean 4 counterexample
```lean
import Papers.arxiv_2302_00306.Extension

open Papers.arxiv_2302_00306

example :
    let R : Set ℝ := Set.Ici 0
    let S₀ : Set ℝ := {0, 1}
    let S₁ : Set ℝ := {0, 1, 2}
    ∃ (hS₀ : S₀ ∈ tenuousRangeSubsets R) (hS₁ : S₁ ∈ tenuousRangeSubsets R),
      S₀ ⊆ S₁ ∧
      ∀ (seq : Fin 2 → tenuousRangeSubsets R),
        seq 0 = ⟨S₀, hS₀⟩ →
        seq 1 = ⟨S₁, hS₁⟩ →
        ∃ β : Fin 2, (seq 0).1 ⊆ (seq β).1 ∧ (seq 0).1 ≠ (seq β).1 ∧ (0 : Fin 2) < β := by
  intro R S₀ S₁
  have hS₀ : S₀ ∈ tenuousRangeSubsets R := by
    refine ⟨?_, ⟨?_, by simp [S₀]⟩, isTenuous_iff.mpr (Or.inl (Set.toFinite _))⟩ <;>
      intro x hx <;> rcases hx with rfl | rfl <;> simp [R]
  have hS₁ : S₁ ∈ tenuousRangeSubsets R := by
    refine ⟨?_, ⟨?_, by simp [S₁]⟩, isTenuous_iff.mpr (Or.inl (Set.toFinite _))⟩ <;>
      intro x hx <;> rcases hx with rfl | rfl | rfl <;> simp [R]
  refine ⟨hS₀, hS₁, ?_, fun seq h0 h1 ↦ ⟨1, ?_, ?_, Nat.zero_lt_one⟩⟩
  · intro x hx; rcases hx with rfl | rfl <;> simp [S₁]
  · rw [h0, h1]; intro x hx; rcases hx with rfl | rfl <;> simp [S₁]
  · rw [h0, h1]; intro heq
    have h2 : (2 : ℝ) ∈ (⟨S₀, hS₀⟩ : tenuousRangeSubsets R).1 := by
      rw [heq]; simp [S₁]
    rcases h2 with h | h <;> norm_num at h
```

#### Formalization repair
In `Papers/arxiv_2302_00306/Extension.lean` (`exists_isometryEquiv_extension`), we construct $g_T \colon \Pi_X(T) \to \Pi_Y(T)$ for $T \in \mathrm{TEN}(R) \cap [S, R]$ by strong induction on the finite cardinality $|T \setminus S| \in \mathbb{N}$ (which is always finite because $T$ is tenuous and $0 \in S$, so $T \setminus S \subseteq T \cap (0, \infty)$ is discrete and bounded away from $0$ when $S \neq \{0\}$, and for $S = \{0\}$ we first extend to a finite-extension range set containing $S$). Every strict sub-piece $U \subsetneq T$ in $[S, R]$ satisfies $|U \setminus S| < |T \setminus S|$, so all prior maps $g_U$ are already constructed before $g_T$ is glued via Lemma 3.2 (`exists_isometryEquiv_piece_of_compatible`).

---

### 2. Membership of the witness $g \in G(S, \omega_0)$ in Theorem 1.3 (4) (`Unique.tex`, lines 1777–1785)

#### Source location and statement
In the proof of Theorem 1.3 (4) (`Unique.tex`, lines 1736–1792), verifying the petal distance axiom for $(G(R, \omega_0), \triangle)$, the author takes $S \in \mathrm{TEN}(R)$ and $f \in G(R, \omega_0)$ with $T = \{0\} \cup \{x \in R \mid f(x) \neq 0\} \not\subseteq S$, sets $r = \max(T \setminus S)$ (so $r \in T \setminus S$, hence $r \notin S$ and $f(r) \neq 0$), and defines $g \in G(S, \omega_0)$ (`Unique.tex`, lines 1777–1785) by
$$g(x) = \begin{cases} f(x) & \text{if } r < x;\\ f(r) + 1 & \text{if } x = r;\\ 0 & \text{otherwise.} \end{cases}$$

#### Note
Because $f(r) \in \mathbb{N}$, we have $g(r) = f(r) + 1 \ge 1 \neq 0$. Since $r \in T \setminus S$ implies $r \notin S$, it follows that $r \in \{0\} \cup \{x \in R \mid g(x) \neq 0\} \not\subseteq S$, so $g \notin G(S, \omega_0)$.

#### Lean 4 counterexample
```lean
import Papers.arxiv_2302_00306.CofunctionSpace

open Papers.arxiv_2302_00306

example :
    let R : Set ℝ := Set.Ici 0
    let S : Set ℝ := {0}
    let f : Cofunction R := {
      toFun := fun x ↦ if x.1 = 1 then 1 else 0
      map_zero := fun _ ↦ by simp
      isTenuous_support := by
        refine (isTenuous_iff.mpr (Or.inl (Set.toFinite ({0, 1} : Set ℝ)))).rangeSubset
          ?_ ?_ (Set.mem_insert 0 _)
        · intro x hx; rcases hx with rfl | rfl <;> norm_num
        · rintro x (rfl | ⟨_, hne⟩)
          · exact Or.inl rfl
          · split_ifs at hne with h1
            · exact Or.inr h1
            · exact absurd rfl hne }
    let g_paper : Cofunction R := {
      toFun := fun x ↦ if (1 : ℝ) < x.1 then f.toFun x else if x.1 = 1 then f.toFun x + 1 else 0
      map_zero := fun _ ↦ by simp
      isTenuous_support := by
        refine (isTenuous_iff.mpr (Or.inl (Set.toFinite ({0, 1} : Set ℝ)))).rangeSubset
          ?_ ?_ (Set.mem_insert 0 _)
        · intro x hx; rcases hx with rfl | rfl <;> norm_num
        · rintro x (rfl | ⟨_, hne⟩)
          · exact Or.inl rfl
          · split_ifs at hne with hgt h1
            · exact absurd hne (by simp [f, hgt.ne'])
            · exact Or.inr h1
            · exact absurd rfl hne }
    (1 : ℝ) ∈ g_paper.supportSet ∧ (1 : ℝ) ∉ S := by
  intro R S f g_paper
  refine ⟨Or.inr ⟨by simp [R], ?_⟩, by norm_num [S]⟩
  simp [g_paper, f]
```

#### Formalization repair
In `Papers/arxiv_2302_00306/CofunctionSpace.lean` (`isPetaloid_cofunction`), we define $g(x) = f(x)$ for $r < x$ and $g(x) = 0$ for $x \le r$ (in particular $g(r) = 0$). Since $r \in T \setminus S$ and $r \notin S$ (while $0 \in S$), we have $r \neq 0$ and therefore $f(r) \neq 0 = g(r)$, so Claim 4.2 (`cofunctionDist_eq_iff`) still gives $\triangle(f, g) = r$, while $\{0\} \cup \{x \in R \mid g(x) \neq 0\} \subseteq \{0\} \cup (T \cap (r, \infty)) \subseteq S$, ensuring $g \in G(S, \omega_0)$.

---

### 3. Clopen-partition witness $g \in \mathrm{C}_0(\Gamma, S)$ in Theorem 1.3 (1) (`Unique.tex`, lines 1814–1828)

#### Source location and statement
In the proof of Theorem 1.3 (1) (`Unique.tex`, lines 1814–1828), for $S \in \mathrm{TEN}(R)$, $f \in \mathrm{C}_0(\Gamma, R)$ with $T = f(\Gamma) \not\subseteq S$, and $r = \max(T \setminus S)$, the author takes non-empty clopen subsets $A$ and $B$ of $\Gamma$ (written $X$ in the paper) such that $A \cap B = \emptyset$ and $A \cup B = f^{-1}([0, r])$, and defines $g \in \mathrm{C}_0(\Gamma, S)$ by
$$g(x) = \begin{cases} f(x) & \text{if } r < f(x);\\ r & \text{if } x \in A;\\ 0 & \text{if } x \in B. \end{cases}$$

#### Note
1. The fiber $f^{-1}([0, r])$ can be a singleton (for instance, when $f$ takes $0$ at a single point of $\Gamma$ and values $> r$ elsewhere), in which case it cannot be partitioned into two non-empty subsets $A$ and $B$.
2. Even when $A$ is non-empty, $r \in T \setminus S$ implies $r \notin S$, so setting $g(x) = r$ on $A$ yields $r \in g(\Gamma) \not\subseteq S$, and hence $g \notin \mathrm{C}_0(\Gamma, S)$.

#### Formalization repair
In `Papers/arxiv_2302_00306/ContinuousMapsPetaloid.lean` (`isPetaloid_continuousMapZero`), we instead set $g(x) = f(x)$ if $r < f(x)$ and $g(x) = 0$ if $f(x) \le r$. Since $f^{-1}((r, \infty))$ and $f^{-1}([0, r])$ are clopen in the nearly discrete topology, $g$ is continuous; since $0 \in f(\Gamma)$ and $0 \le r$, we have $0 \in g(\Gamma)$; and $g(\Gamma) \subseteq \{0\} \cup (T \cap (r, \infty)) \subseteq S$, so $g \in \mathrm{C}_0(\Gamma, S)$ while $\triangledown(f, g) = r$.

## Source & Attribution

- **Title**: *Uniqueness and homogeneity of non-separable Urysohn universal ultrametric spaces*
- **Author(s)**: Yoshito Ishiki
- **Copyright**: Copyright © 2023 Yoshito Ishiki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.00306 (`arXiv:2302.00306v4`); arXiv math.MG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers Sections 1–4 of `arXiv:2302.00306v4` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without extra axioms:

1. **Range sets, tenuous sets, and $R$-petaloid ultrametric spaces (Sections 1–2)**:
   - Formalizes range sets (`IsRangeSet`), tenuous sets (`IsTenuous`), and their lattice/closure properties (Lemmas 2.4, 2.5, 2.9).
   - Formalizes $\mathscr{N}(R)$-injective (`IsFiniteRUltrametricInjective`), $R$-Urysohn universal (`IsUrysohnUniversalUltrametric`), $R$-ultrahomogeneous (`IsUltrahomogeneous`), compactly $R$-ultrahomogeneous (`IsCompactlyUltrahomogeneous`), and $R$-petaloid (`IsPetaloid`, Definition 1.1) ultrametric spaces.
   - Proves all structural properties of $R$-petaloid spaces (Lemmas 2.1, 2.2, 2.3, 2.6, 2.7, Corollary 2.8, Propositions 2.10, 2.11, 2.12, 2.13, Lemma 2.14).
2. **Back-and-forth uniqueness and compact ultrahomogeneity of separable $R$-Urysohn universal spaces**:
   - Proves that every $R$-Urysohn universal ultrametric space is compactly $R$-ultrahomogeneous (`IsUrysohnUniversalUltrametric.isCompactlyUltrahomogeneous`, `Unique.tex`, line 1569), and any two $R$-Urysohn universal ultrametric spaces are isometric (`IsUrysohnUniversalUltrametric.exists_isometryEquiv`, `Unique.tex`, lines 387–392), extending partial isometries from dense subspaces (`IsometryEquiv.extendOfDense`).
3. **Isometric extension, uniqueness, and homogeneity of $R$-petaloid spaces (Section 3)**:
   - Proves the one-point extension lemma into unions of petals (Lemma 3.1), the piece-matching lemma (Lemma 3.2), transfinite isometric extension (Theorem 3.3), uniqueness up to isometry (Theorem 1.1), and compact $R$-ultrahomogeneity (Theorem 1.2).
4. **Canonical examples for arbitrary (including uncountable) range sets (Section 4)**:
   - Proves that for every range set `R`, all four canonical spaces—`(C₀(Γ, R), ▽)`, `(Cpu(X, R), UD_X^R)`, `(U_R, NA)`, and `(G(R, ω₀), △)`—are $\mathscr{N}(R)$-injective and complete (Theorem 4.1, `finiteRUltrametricInjective_and_completeSpace_examples`), separable and hence $R$-Urysohn universal when `R` is countable (`urysohnUniversalUltrametric_examples`), and $R$-petaloid (Theorem 1.3, `petaloid_examples`), and witnesses unconditional joint non-vacuity on the uncountable range set `[0, ∞)` and `CantorSpace` (`isCompactUltrametrizableWithAccPt_cantorSpace`, `nonVacuous_petaloid_on_Ici_zero`).

## Module Map

| Module | Source Reference | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2302_00306.RangeSet` | Sections 1 & 2 (`Unique.tex`, lines 113–640) | `IsRangeSet`, `IsRValuedDist`, `IsTenuous`, `tenuousRangeSubsets`, `finiteExtensionRangeSubsets`, `exists_isGreatest_of_isTenuous` (Lemma 2.4), `isTenuous_no_reflection` (Lemma 2.5), `isTenuous_union` (Lemma 2.9) |
| `Papers.arxiv_2302_00306.Petaloid` | Section 2 (`Unique.tex`, lines 641–1135) | `IsFiniteRUltrametricInjective`, `IsUrysohnUniversalUltrametric`, `IsUltrahomogeneous`, `IsCompactlyUltrahomogeneous`, `Petal`, `IsPetaloid` (Definition 1.1), `completeSpace_of_isPetaloid` (Proposition 2.11), `isFiniteRUltrametricInjective_of_isPetaloid` (Proposition 2.12), `exists_isometry_of_separableSpace` (Proposition 2.13), `Petal.dense_iUnion_finiteExtension` (Lemma 2.14) |
| `Papers.arxiv_2302_00306.BackAndForth` | Sections 1 & 3 (`Unique.tex`, lines 387–392, 1569) | `IsometryEquiv.extendOfDense`, `IsUrysohnUniversalUltrametric.isCompactlyUltrahomogeneous`, `IsUrysohnUniversalUltrametric.exists_isometryEquiv` |
| `Papers.arxiv_2302_00306.Extension` | Section 3 (`Unique.tex`, lines 1296–1588) | `exists_point_extension_union_petal` (Lemma 3.1), `exists_isometryEquiv_piece_of_compatible` (Lemma 3.2), `exists_isometryEquiv_extension` (Theorem 3.3), `exists_isometryEquiv_of_isPetaloid` (Theorem 1.1), `isCompactlyUltrahomogeneous_of_isPetaloid` / `isUltrahomogeneous_of_isPetaloid` (Theorem 1.2) |
| `Papers.arxiv_2302_00306.CofunctionSpace` | Section 4, Example (4) (`Unique.tex`, lines 1651–1792) | `isFiniteRUltrametricInjective_of_onePoint`, `Cofunction`, `cofunctionDist_eq_iff` (Claim 4.2), `isUrysohnUniversalUltrametric_cofunction` (Theorem 4.1 (4)), `isPetaloid_cofunction` (Theorem 1.3 (4)) |
| `Papers.arxiv_2302_00306.ContinuousMaps` | Section 4, Example (1) (`Unique.tex`, lines 1590–1613, 1678–1684) | `nearlyDiscreteMetricSpace`, `CantorSpace`, `ContinuousMapZero`, `continuousMapZeroDist_eq_iff`, `isUrysohnUniversalUltrametric_continuousMapZero` (Theorem 4.1 (1)) |
| `Papers.arxiv_2302_00306.ContinuousMapsPetaloid` | Section 4, Example (1) (`Unique.tex`, lines 1732, 1806–1835) | `continuousMapZeroSubspace`, `continuousMapZeroSubspaceEquiv`, `continuousMapZeroInfDist_mem`, `isPetaloid_continuousMapZero` (Theorem 1.3 (1)) |
| `Papers.arxiv_2302_00306.UltrametricSpace` | Section 4, Example (2) (`Unique.tex`, lines 1614–1632, 1678–1684) | `ContinuousPseudoUltrametric`, `pseudoUltrametricDist_eq_iff`, `IsCompactUltrametrizableWithAccPt`, `isCompactUltrametrizableWithAccPt_cantorSpace`, `separableSpace_continuousPseudoUltrametric_of_countable` (Theorem 4.1 (2)) |
| `Papers.arxiv_2302_00306.UltrametricSpaceInjective` | Section 4, Example (2) (`Unique.tex`, lines 1678–1733, 1793–1805) | `completeSpace_continuousPseudoUltrametric`, `isFiniteRUltrametricInjective_continuousPseudoUltrametric`, `isUrysohnUniversalUltrametric_continuousPseudoUltrametric` (Theorem 4.1 (2)), `isPetaloid_continuousPseudoUltrametric` (Theorem 1.3 (2)) |
| `Papers.arxiv_2302_00306.GromovHausdorff` | Section 4, Example (3) (`Unique.tex`, lines 1633–1650, 1793–1805) | `BallQuotient`, `UltrametricGHSpace`, `toUltrametricGHSpace`, `naGromovHausdorffDist`, `naGromovHausdorffDist_le_iff_ballQuotient_iso`, `naGromovHausdorffDist_eq_iff`, `metricSpaceUltrametricGHSpace` |
| `Papers.arxiv_2302_00306.GromovHausdorffInjective` | Section 4, Example (3) (`Unique.tex`, lines 1678–1684) | `separableSpace_ultrametricGHSpace_of_countable`, `completeSpace_ultrametricGHSpace`, `isFiniteRUltrametricInjective_ultrametricGHSpace`, `isUrysohnUniversalUltrametric_ultrametricGHSpace` (Theorem 4.1 (3)) |
| `Papers.arxiv_2302_00306.Examples` | Section 4 (`Unique.tex`, lines 1669–1837) | `isPetaloid_ultrametricGHSpace` (Theorem 1.3 (3)), `finiteRUltrametricInjective_and_completeSpace_examples` (Theorem 4.1), `urysohnUniversalUltrametric_examples` (Theorem 4.1), `petaloid_examples` (Theorem 1.3), `nonVacuous_petaloid_on_Ici_zero` |
| `Papers.arxiv_2302_00306` | Umbrella export | Re-exports all twelve modules above. |
