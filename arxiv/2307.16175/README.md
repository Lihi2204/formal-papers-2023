# $\phi$-$\delta$-$S$-primary submodule (`arXiv:2307.16175v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of every definition, intermediate lemma, proposition, theorem, corollary, and concrete example from `main.tex` (`arXiv:2307.16175v1`).

## Formalization Notes

During formalization of `main.tex` (`arXiv:2307.16175v1`), we recorded nine statement discrepancies where the printed claims do not hold in full generality without additional hypotheses or corrected quantifiers/parenthesization. Each item below has a compiling counterexample on genuine modules in [Counterexamples.lean](Papers/arxiv_2307_16175/Counterexamples.lean) and a repaired formalization in the corresponding module, all verified under standard Lean axioms.

---

### 1. Example 2.6(4) (`main.tex:206`): missing properness guard $\delta(N :_R M) \ne R$

- **Printed statement**: A proper submodule $N$ is $\phi$-$\delta$-primary if and only if it is $\phi$-$\delta$-$\{1\}$-primary.
- **Note**: For $S = \{1\}$, the definition of $\phi$-$\delta$-$S$-primary requires $\delta(N :_R M) \cap \{1\} = \emptyset$, i.e., $\delta(N :_R M) \ne R$, whereas a $\phi$-$\delta$-primary submodule can satisfy $\delta(N :_R M) = R$.
- **Counterexample**: `erratum_ex2_6_4_isPhiDeltaPrimary` and `erratum_ex2_6_4_not_isPhiDeltaSPrimary` take $R = M = \mathbb{Z}$, $N = 2\mathbb{Z}$, $\phi = \phi_\emptyset$, and the constant expansion $\delta_\top(I) = \mathbb{Z}$ (`topIdealExpansion`). Then $2\mathbb{Z}$ is $\phi_\emptyset$-$\delta_\top$-primary, yet $\delta_\top(2\mathbb{Z} : \mathbb{Z}) = \mathbb{Z}$ meets $\{1\}$, so $2\mathbb{Z}$ is not $\phi_\emptyset$-$\delta_\top$-$\{1\}$-primary.
- **Amended formalization**: `isPhiDeltaPrimary_iff_isPhiDeltaSPrimary` (`Defs.lean`) adds the guard `δ (N.colon Set.univ) ≠ ⊤`.

---

### 2. Monotonicity in the ideal expansion $\delta$ (`main.tex:222-223`)

- **Printed statement**: If $\delta_1 \le \delta_2$, every $\phi$-$\delta_1$-$S$-primary submodule (and in particular every $\phi$-$S$-primary submodule) is $\phi$-$\delta_2$-$S$-primary.
- **Note**: Enlarging $\delta_1$ to $\delta_2$ can violate the standing disjointness condition $\delta_2(N :_R M) \cap S = \emptyset$.
- **Counterexample**: `erratum_mono_expansion_isPhiDeltaSPrimary` and `erratum_mono_expansion_not_isPhiDeltaSPrimary` take $R = M = \mathbb{Z}$, $N = \{0\}$, $S = \{3^n \mid n \in \mathbb{N}\}$, $\phi = \phi_\emptyset$, $\delta_1 = \delta_{\mathrm{id}}$, and $\delta_2(I) = I + 3\mathbb{Z}$. Here $\delta_1 \le \delta_2$ and $\{0\}$ is $\phi_\emptyset$-$\delta_1$-$S$-primary, yet $3 \in \delta_2(\{0\}) \cap S$, so $\{0\}$ is not $\phi_\emptyset$-$\delta_2$-$S$-primary.
- **Amended formalization**: `IsPhiDeltaSPrimary.mono_expansion` and `IsPhiDeltaSPrimary.of_isPhiSPrimary` (`Defs.lean`) require `Disjoint (δ₂ (N.colon Set.univ) : Set R) (S : Set R)`.

---

### 3. Example 2.9 (`main.tex:219-221`): boundary case $t = 0$ in $\mathbb{Z}_{p^\infty}$

- **Printed statement**: For $M = \mathbb{Z}_{p^\infty}$, $G_t = \langle \frac{1}{p^t} + \mathbb{Z} \rangle$ with $t \ge 0$, and $S = \{q^n\}$ ($p \ne q$), $G_t$ is not $\phi_0$-$\delta_{\mathrm{rad}}$-$S$-primary for every $t$.
- **Note**: At $t = 0$, $\frac{1}{p^0} + \mathbb{Z} = 0$, so $G_0 = \{0\} \le \mathbb{Z}_{p^\infty}$. Whenever $a m \in \{0\}$, we have $a m \in \phi_0(G_0) = \{0\}$, so the implication for $a m \in G_0 \setminus \phi_0(G_0)$ holds vacuously while $\sqrt{(0 : \mathbb{Z}_{p^\infty})} \cap S = \{0\} \cap S = \emptyset$ for $q \ne 0$. (For $t \ge 1$, the negative claim actually holds for every $q \in \mathbb{N}$—even when $q = 0$, where $0 \in S$ breaks disjointness, or when $p \mid q$, by choosing $a = p^{v_p(q^n) + 1}$ and $m = \frac{1}{p^{t + v_p(q^n) + 1}} + \mathbb{Z}$ so $s m \notin G_t$.)
- **Counterexample**: `erratum_ex2_9_zero_isPhiDeltaSPrimary` proves that `pruferSubmodule p 0` IS $\phi_0$-$\delta_{\mathrm{rad}}$-$S$-primary for every prime $p$ and every $q \ne 0$.
- **Amended formalization**: `ex2_9_not_isPhiDeltaSPrimary` (`Examples.lean`) restricts to `1 ≤ t` and holds for every prime `p` and every `q : ℕ`.

---

### 4. Theorem 2.16(2) (`main.tex:278`): $\delta((N : M) : s)$ vs. $(\delta(N : M) : s)$

- **Printed statement**: Clause (2) quantifies over $a \in R \setminus \delta((N : M) : s)$ instead of $a \in R \setminus (\delta(N : M) : s)$ (note that the printed proof already writes $(\delta(N : M) : s)$ in the `(2) ⇒ (3)` step).
- **Note**: In general $\delta((N : M) : s) \ne (\delta(N : M) : s)$, and the implication `(1) ⇒ (2)` fails for $a \in (\delta(N : M) : s) \setminus \delta((N : M) : s)$.
- **Counterexample**: `erratum_thm_IK_2_isPhiDeltaSPrimary` and `erratum_thm_IK_2_printed_fails` take $R = \mathbb{Z}$, $M = \mathbb{Z}_3 \times \mathbb{Z}$, $N = \{0\}$, $S = \{2^n\}$, $s = 2$, $\phi = \phi_\emptyset$, and $\delta(I) = I + 6\mathbb{Z}$. Then $(N : M) = \{0\}$ and $((0 : 2)) = \{0\}$, so $\delta((N : M) : 2) = 6\mathbb{Z}$ whereas $(\delta(N : M) : 2) = (6\mathbb{Z} : 2) = 3\mathbb{Z}$. At $a = 3 \notin 6\mathbb{Z}$, $(N :_M 3) = \mathbb{Z}_3 \times \{0\} \not\subseteq (N :_M 2) = \{0\}$ and $(N :_M 3) \ne \emptyset$.
- **Amended formalization**: `isPhiDeltaSPrimary_tfae` (`ClosureCharacterization.lean`) uses `(s : R) * a ∉ δ (N.colon Set.univ)`.

---

### 5. Theorem 2.17(2) (`main.tex:290`): existential vs. fixed $s \in S$

- **Printed statement**: Clause (1) fixes $s \in S$ ("$P$ is $\phi$-$\delta_R$-$S$-primary associated to $s \in S$"), while clause (2) states "for every submodules $L, N$ with $LN \subseteq P$ and $LN \not\subseteq \phi(P)$, there is $s \in S$ such that $sN \subseteq \delta(P)$ or $sL \subseteq P$."
- **Note**: Moving `∃ s ∈ S` inside `∀ L N` allows $s$ to vary with $(L, N)$ and strictly weakens clause (2), breaking `(2) ⇒ (1)` for the fixed $s \in S$ in (1).
- **Counterexample**: `erratum_thm_2_17_printed_2_holds` and `erratum_thm_2_17_not_isPhiDeltaSPrimary_one` take $R = M = \mathbb{Z} \times \mathbb{Z}_4$, $P = \{0\}$, $S = \{(2, 2)^n\}$, $\phi = \phi_\emptyset$, and $\delta = \delta_{\mathrm{id}}$. For every $L, N$ with $L N = \{0\}$, choosing $s' = (4, 0) = (2, 2)^2 \in S$ satisfies clause (2) (every non-zero product forces either $L$ or $N$ to vanish in the first coordinate), yet $P$ is not $\phi_\emptyset$-$\delta_{\mathrm{id}}$-$S$-primary associated to $s = (1, 1) \in S$ because $(0, 2) \cdot (0, 2) = 0$.
- **Amended formalization**: `isPhiDeltaSPrimary_iff_mulMod_of_isMultiplication` (`ClosureCharacterization.lean`) keeps the same `s : S` in both clauses.

---

### 6. Corollary 2.27 (`main.tex:353-355`): shared $s \in S$ in $\sqrt{N} = \sqrt{\phi(N)}$

- **Printed statement**: "Suppose that $N$ is a $\phi$-$\delta$-$S$-primary submodule of $M$, but is not a $\delta$-$S$-primary submodule of $M$ associated to $s \in S$, then $\sqrt{N} = \sqrt{\phi(N)}$."
- **Note**: Without specifying that the positive $\phi$-$\delta$-$S$-primary assumption is associated to the *same* $s \in S$ as the failure of $\delta$-$S$-primarity, one can have $N$ $\phi$-$\delta$-$S$-primary associated to $s_1 \in S$ and not $\delta$-$S$-primary associated to another $s_2 \in S$, with $\sqrt{\phi(N)} \ne \sqrt{N}$.
- **Counterexample**: `erratum_cor_2_27_isPhiDeltaSPrimary`, `erratum_cor_2_27_not_isDeltaSPrimary`, and `erratum_cor_2_27_primeRadical_ne` take $R = M = \mathbb{Z} \times \mathbb{Z}_6$, $N = \{0\} \times 2\mathbb{Z}_6$ (`erratum6I`), $\phi = \phi_0$, $\delta = \delta_{\mathrm{id}}$, and $S = \{(2, 0)^n\}$. Here $N$ is $\phi_0$-$\delta_{\mathrm{id}}$-$S$-primary associated to $s_1 = (2, 0)$, fails to be $\delta_{\mathrm{id}}$-$S$-primary associated to $s_2 = (1, 1)$, and $\sqrt{\phi_0(N)} = \sqrt{0} \ne \sqrt{N}$ since $(0, 2) \in \sqrt{N}$ is not nilpotent.
- **Amended formalization**: `IsPhiDeltaSPrimary.primeRadical_eq_of_not_isDeltaSPrimary` (`ColonLocalization.lean`) passes the same `s : S` to both hypotheses.

---

### 7. Proposition 2.28(2) (`main.tex:368`): properness and disjointness on $\phi(N)$

- **Printed statement**: For idempotent $\phi \ne \phi_\emptyset$, every $\phi$-$\delta$-$S$-primary submodule is $\delta$-primary iff (2) for every submodule $N$, $\phi(N)$ is $\delta$-primary and every $\delta$-$S$-primary submodule is $\delta$-primary.
- **Note**: In `(1) ⇒ (2)`, the proof asserts that $\phi(N)$ is $\phi$-$\delta$-$S$-primary by default because $\phi(N) \setminus \phi^2(N) = \emptyset$; however, $\phi(N) = L$ is only a valid $\phi$-$\delta$-$S$-primary submodule if $L \ne M$ and $\delta(L :_R M) \cap S = \emptyset$. When $\phi(M) = M$ (e.g., $\phi = \phi_{\mathrm{id}}$) or when $\delta(\phi(N) :_R M)$ meets $S$, clause (2) can fail even while clause (1) holds.
- **Counterexample**: `erratum_prop_2_28_lhs_holds` and `erratum_prop_2_28_rhs_fails` take $R = M = \mathbb{Z}$, $S = \mathbb{Z} \setminus \{0\}$, $\delta = \delta_{\mathrm{id}}$, and $\phi(K) = K \cap 4\mathbb{Z}$ (`inf4Reduction`), which is idempotent and non-empty on every submodule. Clause (1) holds because the only $\phi$-$\delta_{\mathrm{id}}$-$S$-primary submodule of $\mathbb{Z}$ is $\{0\}$ (which is $\delta_{\mathrm{id}}$-primary), yet for $N = 4\mathbb{Z}$, $L = \phi(4\mathbb{Z}) = 4\mathbb{Z} \ne \mathbb{Z}$ is not $\delta_{\mathrm{id}}$-primary because $2 \cdot 2 \in 4\mathbb{Z}$ while $2 \notin 4\mathbb{Z}$.
- **Amended formalization**: `forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff` (`ColonLocalization.lean`) restricts clause (2) to `φ N = some L → L ≠ ⊤ → Disjoint (δ (L.colon Set.univ) : Set R) (S : Set R) → IsDeltaPrimary δ L`.

---

### 8. Theorems 4.1 (`main.tex:515-518`) and 4.2 (`main.tex:529-532`)

- **Printed statements**: Theorem 4.1 places $\phi_2(M_2) \ne M_2$ inside clause (2), and Theorem 4.2 places $\phi_2(M_2) = M_2$ inside clause (1).
- **Note**: In Theorem 4.1, if $\phi_2(M_2) = M_2$, clause (1) can hold while clause (2) fails (both because $\phi_2(M_2) \ne M_2$ fails and because $N_1$ need not be $\delta_1$-$S_1$-primary). Symmetrically in Theorem 4.2, if $\phi_2(M_2) \ne M_2$, clause (2) can hold while clause (1) fails. Both conditions on $\phi_2(M_2)$ are theorem-level standing hypotheses.
- **Counterexamples**: On $R_i = M_i = \mathbb{Z}$, $N_1 = 4\mathbb{Z}$, $M_2 = \mathbb{Z}$, $S_i = \{1\}$, $\delta_i = \delta_{\mathrm{id}}$, and $\phi_1 = \phi_{\mathrm{id}}$:
  - Taking $\phi_2 = \phi_{\mathrm{id}}$ (`erratum_thm_4_1_lhs_holds`, `erratum_thm_4_1_rhs_fails`): $4\mathbb{Z} \times \mathbb{Z}$ is $\phi_\times$-$\delta_{\mathrm{id}}$-$\{(1, 1)\}$-primary, yet $4\mathbb{Z}$ is not $\delta_{\mathrm{id}}$-$\{1\}$-primary.
  - Taking $\phi_2 = \phi_\emptyset$ (`erratum_thm_4_2_rhs_holds`, `erratum_thm_4_2_lhs_fails`): $4\mathbb{Z}$ is $\phi_{\mathrm{id}}$-$\delta_{\mathrm{id}}$-$\{1\}$-primary, yet $4\mathbb{Z} \times \mathbb{Z}$ is not $\phi_\times$-$\delta_{\mathrm{id}}$-$\{(1, 1)\}$-primary because $(2, 1) \cdot (2, 1) \in (4\mathbb{Z} \times \mathbb{Z}) \setminus \emptyset$.
- **Amended formalization**: `isPhiDeltaSPrimary_prodSubmodule_top_iff_of_ne_top` and `isPhiDeltaSPrimary_prodSubmodule_top_iff_of_eq_top` (`DirectProducts.lean`, and symmetrically `isPhiDeltaSPrimary_top_prodSubmodule_iff_of_ne_top` and `isPhiDeltaSPrimary_top_prodSubmodule_iff_of_eq_top` for Remark 3) make `φ₂.evalSet ⊤ ≠ ⊤` / `φ₂.evalSet ⊤ = ⊤` explicit theorem hypotheses.

---

### 9. Monotonicity under submonoid inclusion $S_1 \subseteq S_2$ (`main.tex:385`)

- **Printed statement**: If $S_1 \subseteq S_2$ are multiplicative subsets of $R$ and $N$ is $\phi$-$\delta$-$S_1$-primary associated to $s \in S_1$, then $N$ is $\phi$-$\delta$-$S_2$-primary associated to $s \in S_2$.
- **Note**: Enlarging $S_1$ to $S_2$ can violate the standing disjointness condition $\delta(N :_R M) \cap S_2 = \emptyset$.
- **Counterexample**: `erratum_mono_submonoid_isPhiDeltaSPrimary` and `erratum_mono_submonoid_not_isPhiDeltaSPrimary` take $R = M = \mathbb{Z}$, $N = 2\mathbb{Z}$, $S_1 = \{1\}$, $S_2 = \{2^n \mid n \in \mathbb{N}\}$, $\phi = \phi_\emptyset$, $\delta = \delta_{\mathrm{id}}$, and $s = 1$. Here $S_1 \subseteq S_2$ and $2\mathbb{Z}$ is $\phi_\emptyset$-$\delta_{\mathrm{id}}$-$S_1$-primary associated to $1$, yet $2 \in \delta_{\mathrm{id}}(2\mathbb{Z} : \mathbb{Z}) \cap S_2$, so $2\mathbb{Z}$ is not $\phi_\emptyset$-$\delta_{\mathrm{id}}$-$S_2$-primary.
- **Amended formalization**: `IsPhiDeltaSPrimary.mono_submonoid` (`ColonLocalization.lean`) requires `Disjoint (δ (N.colon Set.univ) : Set R) (S₂ : Set R)`.

---

### Additional Formalization & Typographical Notes

- **Theorem 2.29 (`main.tex:376`)**: Writing $N / \phi(N)$ and $M / \phi(N)$ implicitly presupposes that $\phi(N)$ is a submodule of $M$ (rather than $\emptyset$), formalized as `hφ : φ N = some L` in `isPhiDeltaSPrimary_map_mkQ_zero_iff` (`ColonLocalization.lean`).
- **Theorem 2.34 (`main.tex:433-441`)**: Line 433 writes $S^{-1}(\delta(N:M)) \cap R = \delta(S^{-1}N \cap R)$, whereas line 455 of the proof uses $\delta(S^{-1}(N:M) \cap R)$; clause (3) on line 439 prints "submodule of $S^{-1}N$" for "submodule of $S^{-1}M$", and clauses (3)--(4) on lines 440--441 print "$((N:M):_M t)$" and "$((N:M):_M s)$" for "$((N:M):_R t)$" and "$((N:M):_R s)$". `isPhiDeltaSPrimary_tfae_localized'` (`ColonLocalization.lean`) formalizes the intended statements.
- **Proposition 4.3 proof (`main.tex:553`)**: The symmetric branch prints "associated to $s_2 \in S_2$" for the $M_1$ factor; the statement and `isPhiDeltaSPrimary_or_of_prodSubmodule` (`DirectProducts.lean`) correctly associate $N_1$ to $s_1 \in S_1$.

## Source & Attribution

- **Title**: *$\phi$-$\delta$-$S$-primary submodule*
- **Author(s)**: Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia
- **Copyright**: Copyright © 2023 Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.16175 (`arXiv:2307.16175v1`, 2023-07-30); arXiv math.AC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace isolation**: Every declaration lives strictly inside `namespace Papers.arxiv_2307_16175`.
- **Faithfulness & source repairs**: All compiled definitions and general theorems in Sections 1–4 and all concrete examples are formalized on canonical shared carriers. Nine statement discrepancies identified in `arXiv:2307.16175v1` are formalized in amended form and accompanied by compiling Lean 4 counterexamples in `## Formalization Notes` and [Counterexamples.lean](Papers/arxiv_2307_16175/Counterexamples.lean).

## Module Map

- [MultiplicationModule.lean](Papers/arxiv_2307_16175/MultiplicationModule.lean): `IsMultiplicationModule` (reusing `Module.IsMultiplication`), residual submodule product `mulMod`, submodule `primeRadical` (reusing `Submodule.primeRadical`), and the finiteness-free El-Bast–Smith radical formula $\sqrt{N} = \sqrt{(N :_R M)} M$.
- [Defs.lean](Papers/arxiv_2307_16175/Defs.lean): `IdealExpansion`, `SubmoduleExpansion`, `SubmoduleReduction`, canonical expansions/reductions, `IsDeltaSPrimary`, `IsPhiDeltaSPrimary`, `IsDeltaSPrimaryIdeal`, `IsPhiDeltaSPrimaryIdeal`, specialization equivalences (`IsPrime`, `IsPrimary`, `IsPhiPrime`, `IsPhiDeltaPrimary`, `IsSPrime`, `IsSPrimary`), and monotonicity in $\delta$ and $\phi$.
- [ClosureCharacterization.lean](Papers/arxiv_2307_16175/ClosureCharacterization.lean): Section 2 Part 1 (`directed family union`, finite intersection under `HasInterProp`, scalar and ideal residuals `(N :_M r)` and `(N :_M I)`, characterization Theorem 2.16, multiplication-module characterization, `s²` and radical residual properties, restriction to `K ≤ M`).
- [ColonLocalization.lean](Papers/arxiv_2307_16175/ColonLocalization.lean): Section 2 Part 2 (colon-ideal bridge, `N² ⊆ φ(N)`, radical identity $\sqrt{\phi(N)} = \sqrt{N}$ in multiplication modules, idempotent-$\phi$ characterization, quotient reduction $N / \phi(N)$, saturation $S^*$ via `Submonoid.saturation`, localization preservation, and four-way localization TFAE).
- [HomomorphismsTwinZero.lean](Papers/arxiv_2307_16175/HomomorphismsTwinZero.lean): Section 3 (`IsPhiHom`, preservation under surjective $(\phi, \phi')$-homomorphisms, quotient order isomorphisms `phiDeltaSPrimaryQuotientOrderIso` and `phiDeltaSPrimaryQuotientOrderIsoExists`, `IsTwinZero`, `IsFreeTwinZeroWrt`, `IsFreeTwinZero`, and twin-zero-free characterizations).
- [DirectProducts.lean](Papers/arxiv_2307_16175/DirectProducts.lean): Section 4 (componentwise $(R_1 \times R_2)$-module structure on $M_1 \times M_2$, `prodSubmodule`, `submoduleProdEquiv`, product operators `idealExpansionProd`, `idealReductionProd`, `submoduleReductionProd`, product characterizations on $N_1 \times M_2$ and $M_1 \times N_2$, Proposition 4.3, and Corollary 4.4).
- [Examples.lean](Papers/arxiv_2307_16175/Examples.lean): Formalization of every concrete example from Sections 2 and 4 (`\mathbb{Z}_{18}`, `\mathbb{Q} \times \mathbb{Q}`, Prüfer $p$-group `Rat.PruferGroup p` for $t \ge 1$, `\mathbb{Z}_2 \times \mathbb{Z}_3 \times \mathbb{Z}`, `3\mathbb{Z}`, `\mathbb{Z}_{12}`, `\mathbb{Z}[X]`, and `p\mathbb{Z} \times q\mathbb{Z}`).
- [Counterexamples.lean](Papers/arxiv_2307_16175/Counterexamples.lean): Compiling counterexamples for the nine statement discrepancies in `arXiv:2307.16175v1` alongside joint non-vacuity checks on genuine non-degenerate modules for all repaired main theorems.

## Canonical Upstream Foundations

This formalization builds directly on canonical shared carriers from `Mathlib` (`Ideal R`, `Submodule R M`, `Submonoid R`, `Submonoid.saturation`, `nonZeroDivisors`, `Localization S`, `IsLocalization`, `IsLocalizedModule`, `Ideal.radical`, `Submodule.colon`, `Ideal.prod`, `Polynomial`, `ZMod`) and `PaperLib`:

- `PaperLib.RingTheory.Submodule.Prime` (`Submodule.IsPrime`, `Submodule.colon_univ_*`)
- `PaperLib.RingTheory.Submodule.Primary` (`Submodule.IsPrimary`)
- `PaperLib.RingTheory.Submodule.Multiplication` (`Module.IsMultiplication`, `Submodule.primeRadical`, `Submodule.colon_univ_smul_top_eq`)
- `PaperLib.RingTheory.Submodule.ColonLocalization` (`Submodule.localized'`, `Submodule.colon_univ_localized'`, `Submodule.localized'_ne_top_iff_disjoint_colon_univ_of_finite`)
- `PaperLib.LinearAlgebra.Submodule.Saturation` (`Submodule.saturationBy`)
- `PaperLib.GroupTheory.Torsion.CoHopfian` (`Rat.PruferGroup`, `Rat.pruferGen`)

## Verification

Run the scoped build, linter, module-system, and axiom checks from the repository root:

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2307_16175
lake exe module-system Papers.arxiv_2307_16175
lake exe axioms --module Papers.arxiv_2307_16175.Counterexamples
```
