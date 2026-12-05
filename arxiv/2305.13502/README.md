# Lean 4 Formalization: *(weakly) $(s,n)$-closed hyperideals* (`arXiv:2305.13502`)

## Source & Attribution

- **Title**: *(weakly) (s,n)-closed hyperideals*
- **Author(s)**: Mahdi Anbarloei
- **Copyright**: Copyright © 2023 Mahdi Anbarloei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.13502 (`arXiv:2305.13502`); arXiv math.RA (2023), submitted 2023-05-22
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, examples, remarks, lemmas, propositions, theorems, and corollaries in
`main.tex` (Sections 1–3, lines 84–397; excluding commented-out
LaTeX fragments such as the commented `% \section{ Future work }`) are formalized inside
`namespace Papers.arxiv_2305_13502` strictly under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with **zero `sorry`s, zero extra `axiom`s, and zero
`megatheorem`s**.

- **Canonical carriers**: Built directly on `PaperLib.Algebra.MultiplicativeHyperring`
  (`Hyperring.HyperMul`, `MultiplicativeHyperring`, `CommMultiplicativeHyperring`,
  `HyperringZeroAbsorb`, `IsHyperringIdentity`, `IsScalarHyperringIdentity`,
  `IsStrongDistributive`, `Hyperideal`, `IsCHyperideal`, `IsPrimeHyperideal`, `primeRadical`,
  `QuotHyperring`, `FundamentalRing`, `DiscreteMulHyper`, `ScaledMulHyper`, `HyperringGoodHom`,
  and product hyperrings).
- **Statement discrepancies repaired**: Six compiled statements in `arXiv:2305.13502` have missing
  hypotheses, an unproved sum strengthening, or a reversed inequality (Corollary 5, Theorem 6,
  Theorem 7, Remark 0, Theorem 19, and Theorem `homo` (1)). Each is refuted on a concrete
  hyperring satisfying all stated hypotheses and proved in sharp repaired form in
  [`Errata.lean`](Papers/arxiv_2305_13502/Errata.lean) and documented in [Formalization Notes](#formalization-notes).
- **Clarifications on generality**:
  - *Remark on `rad(Q) = Q ↔ C(Q) = ℕ⁺ × ℕ⁺` (`main.tex:178`)*: proved unconditionally for every
    proper hyperideal `Q` of any commutative multiplicative hyperring (`snClosedSet_eq_univ_of_primeRadical_eq`
    and `remark_primeRadical_eq_iff_snClosedSet_univ`).
  - *Theorem 24 (`main.tex:312–316`)*: formalized without adding a scalar identity hypothesis,
    matching the compiled statement by passing to the strongly distributive quotient
    `QuotHyperring (zeroMulIdeal G)`.
  - *Theorem 25 (`main.tex:357–364`) and Theorem 27 (`main.tex:380–390`)*: assume `[Nontrivial G₁]`
    / `[Nontrivial G₂]` corresponding to the nonzero-identity standing hypothesis at `main.tex:346`;
    Theorem 25 omits the unused `Q₁.IsCHyperideal` assumption.

## Module Map

| Module | File | Role |
| :--- | :--- | :--- |
| Root export | [`Papers/arxiv_2305_13502.lean`](Papers/arxiv_2305_13502/) | Re-exports all modules of `Papers.arxiv_2305_13502` |
| Definitions & calculus | [`Defs.lean`](Papers/arxiv_2305_13502/Defs.lean) | Hyperpowers, hyperideal products/powers, `(s, n)`-closed and weakly `(s, n)`-closed notions, `ω_Q`, `Ω_Q`, tough-zero, nilpotents, regularities, `i`-sets, `gammaTermSet` expansion, `zeroMulIdeal` |
| Section 2 results | [`Closed.lean`](Papers/arxiv_2305_13502/Closed.lean) | `105ℤ` example, Theorems 1–3, Corollary 4, `rad(Q) = Q` equivalence, Theorems 9–16, Corollary 17 |
| Section 3 results | [`WeaklyClosed.lean`](Papers/arxiv_2305_13502/WeaklyClosed.lean) | `390ℤ` example, tough-zero characterization, Theorems 18, 20–24, Theorem `homo` (2), quotient corollary |
| Cartesian products | [`Product.lean`](Papers/arxiv_2305_13502/Product.lean) | Theorem 25, Lemma 26, canonical ideal decomposition, Theorem 27 |
| Counterexamples & repairs | [`Errata.lean`](Papers/arxiv_2305_13502/Errata.lean) | Concrete counterexamples and sharp repaired theorems for Corollary 5, Theorem 6, Theorem 7, Remark 0, Theorem 19, and Theorem `homo` (1) |

## Source-to-Lean Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2305_13502`.

| `main.tex` location | Source item | Lean declaration(s) |
| :--- | :--- | :--- |
| L88–L102 | Section 1 hyperrings, hyperideals, $\mathbf{C}$-hyperideals, identities | `Hyperring.*` (`PaperLib.Algebra.MultiplicativeHyperring`), `IsStrongCHyperideal` (`Defs.lean`) |
| L106–L108 | Definition: $(s, n)$-closed hyperideal | `IsSNClosed`, `isSNClosed_iff` (`Defs.lean`) |
| L109 | Monotonicity in $(s, n)$ | `lem10_isSNClosed_mono` (`Closed.lean`) |
| L110–L112 | Example: $105\mathbb{Z}$ in $\mathbb{Z}_{\{2, 4\}}$ | `example_105_isSNClosed` (`Closed.lean`) |
| L113 | Definition: $n$-absorbing hyperideal | `IsNAbsorbing`, `isNAbsorbing_iff` (`Defs.lean`) |
| L114–L119 | Theorem 1 | `thm1_isSNClosed_of_isNAbsorbing` (`Closed.lean`) |
| L120–L125 | Theorem 2 | `thm2_hyperidealProd_isPrime` (`Closed.lean`) |
| L126–L136 | Theorem 3 (i)–(ii) | `thm3_hyperidealProd`, `thm3_hyperidealInf` (`Closed.lean`) |
| L138–L140 | Corollary 4 | `cor4_iInf_isSNClosed`, `isSNClosed_inf` (`Closed.lean`) |
| L142–L144 | Corollary 5 | `cor5_counterexample`, `cor5_of_identity` (`Errata.lean`) |
| L145–L150 | Theorem 6 | `thm6_counterexample`, `thm6_repaired` (`Errata.lean`) |
| L151–L161 | $\gamma$, $\gamma^*$, and $G / \gamma^*$ | `Hyperring.gammaRel`, `Hyperring.gammaStar`, `Hyperring.FundamentalRing` |
| L163–L172 | Theorem 7 | `thm7_counterexample`, `thm7_of_gammaSat`, `thm7_of_isStrongCHyperideal` (`Errata.lean`) |
| L178 | $\mathfrak{C}(Q)$ and `rad(Q) = Q ↔ C(Q) = univ` | `snClosedSet` (`Defs.lean`), `subset_snClosedSet_of_le`, `snClosedSet_eq_univ_of_primeRadical_eq`, `remark_primeRadical_eq_iff_snClosedSet_univ` (`Closed.lean`) |
| L180–L185 | Theorem 9 | `thm9_snClosedSet_step` (`Closed.lean`) |
| L186–L191 | Lemma 10 | `lem10_isSNClosed_mono` (`Closed.lean`) |
| L192–L203 | Theorem 11 (i)–(ii) | `thm11_part1`, `thm11_part2` (`Closed.lean`) |
| L204 | $\omega_Q$, $\Omega_Q$, bounds, and monotonicity | `omega`, `Omega`, `omega_le_self`, `le_Omega_self` (`Defs.lean`); `omega_mono`, `Omega_mono` (`Closed.lean`) |
| L205–L207 | Remark 0 | `remark0_counterexample`, `remark0_repaired` (`Errata.lean`) |
| L208–L213 | Theorem 12 | `thm12_omega_step` (`Closed.lean`) |
| L214–L220 | Theorem 13 | `thm13_Omega_step` (`Closed.lean`) |
| L221–L233 | Theorem 14 (i)–(ii) | `thm14_omega_inf_le`, `thm14_le_Omega_inf` (`Closed.lean`) |
| L234–L241 | Theorem 15 | `thm15_omega_inf_eq_iff` (`Closed.lean`) |
| L242–L247 | Theorem 16 | `thm16_Omega_inf_eq_iff` (`Closed.lean`) |
| L250–L252 | Corollary 17 | `cor17_omega_iff_Omega` (`Closed.lean`) |
| L258–L260 | Definition: weakly $(s, n)$-closed hyperideal | `IsWeaklySNClosed`, `isWeaklySNClosed_iff` (`Defs.lean`) |
| L261–L263 | Example: $\langle 390 \rangle$ in $\mathbb{Z}_{\{7, 11\}}$ | `example_390_isWeaklySNClosed` (`WeaklyClosed.lean`) |
| L264 | Intersection, right monotonicity, $(s, n)$-tough-zero | `IsSNToughZero` (`Defs.lean`); `iInf_isWeaklySNClosed`, `IsWeaklySNClosed.mono_right`, `not_isSNClosed_iff_exists_isSNToughZero` (`WeaklyClosed.lean`) |
| L265–L270 | Theorem 18 | `thm18_isSNToughZero_add` (`WeaklyClosed.lean`) |
| L271 | Nilpotents $\Upsilon$ | `nilpotents`, `mem_nilpotents_iff` (`Defs.lean`) |
| L272–L277 | Theorem 19 | `thm19_counterexample`, `thm19_of_nilpotents_sub_mem`, `thm19_of_isStrongDistributive` (`Errata.lean`) |
| L278–L286 | Theorem 20 | `thm20_nilpotent_weaklySNClosed_iff` (`WeaklyClosed.lean`) |
| L287–L292 | $(s, n)$-regular, $(s, n)$-Regular, $Z_w(G)$, $U(G)$ | `IsSNRegular`, `IsSNBigRegular`, `IsWeakZeroDivisor`, `weakZeroDivisors` (`Defs.lean`); `Hyperring.IsHyperInvertible` |
| L293–L298 | Theorem 21 | `thm21_isSNRegular_iff` (`WeaklyClosed.lean`) |
| L299–L304 | Theorem 22 | `thm22_isSNBigRegular_succ` (`WeaklyClosed.lean`) |
| L305–L310 | Theorem 23 | `thm23_isSNBigRegular_of_isHyperInvertible` (`WeaklyClosed.lean`) |
| L311 | Definition: $i$-set | `IsISet`, `HasISet` (`Defs.lean`) |
| L312–L321 | Theorem 24 | `thm24_forall_isWeaklySNClosed_iff` (`WeaklyClosed.lean`) |
| L325–L338 | Theorem `homo` (1)–(2) | `thmHomo_left_counterexample`, `isProper_comap_iff_not_range_subset`, `thmHomo_left_repaired` (`Errata.lean`); `thmHomo_right` (`WeaklyClosed.lean`) |
| L339–L344 | Corollary: quotient $Q / P$ | `cor_quot_isWeaklySNClosed` (`WeaklyClosed.lean`) |
| L357–L371 | Theorem 25 | `thm25_prod_univ_iff`, `thm25_univ_prod_iff` (`Product.lean`) |
| L372–L379 | Lemma 26 | `lem26_prod_isCHyperideal_iff` (`Product.lean`) |
| L380–L396 | Theorem 27 | `hyperideal_eq_prod_of_isScalarHyperringIdentity`, `thm27_prod_isWeaklySNClosed_not_isSNClosed_iff` (`Product.lean`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2305_13502'
lake exe axioms --module 'Papers.arxiv_2305_13502'
```

## Formalization Notes

This document records all mathematical statement discrepancies identified while formalizing
Mahdi Anbarloei, *"(weakly) $(s,n)$-closed hyperideals"* (`arXiv:2305.13502`,
`main.tex`) in Lean 4. All counterexamples and sharp repaired
theorems below are proved with zero `sorry`s strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in [`Errata.lean`](Papers/arxiv_2305_13502/Errata.lean).

---

### 1. Corollary 5 (, `main.tex:142–144`): Missing Identity Hypothesis

- **Source statement**: Let $Q_1, \dots, Q_t$ be pairwise coprime $(s, n)$-closed hyperideals of
  $G$ for some $s, n \in \mathbb{Z}^+$. Then $Q_1 \circ \cdots \circ Q_t$ is $(s, n)$-closed.
- **Discrepancy**: The paper's standing setting (`main.tex:102`) only assumes $G$ is a commutative
  multiplicative hyperring, without an identity element (`main.tex:97`). Without an identity
  element, pairwise coprimality ($Q_i + Q_j = G$) does not force
  $Q_1 \circ \cdots \circ Q_t = Q_1 \cap \cdots \cap Q_t$.
- **Counterexample (`Papers.arxiv_2305_13502.cor5_counterexample`)**: In `DiscreteMulHyper` on
  the non-unital commutative ring $2\mathbb{Z}$ (`EvenInt`), $Q_1 = 4\mathbb{Z}$ and
  $Q_2 = 6\mathbb{Z}$ are pairwise coprime ($-4 + 6 = 2$ generates $2\mathbb{Z}$) $(3, 2)$-closed
  strong $\mathbf{C}$-hyperideals, yet their product $Q_1 \circ Q_2 \subseteq 24\mathbb{Z}$ is not
  $(3, 2)$-closed because $6^3 = 216 = 12 \cdot 18 \in Q_1 \circ Q_2$ while
  $6^2 = 36 \notin 24\mathbb{Z}$.
- **Sharp repair (`Papers.arxiv_2305_13502.cor5_of_identity`)**: Assuming a weak hyperring
  identity `[One G] [IsHyperringIdentity G]`, pairwise coprimality yields
  `hyperidealProd Q Qs = Q ⊓ hyperidealProd Q' Qs` inductively and hence $(s, n)$-closedness.

---

### 2. Theorem 6 (, `main.tex:145–150`): Conclusion Too Strong in Characteristic 2

- **Source statement**: Let $P$ and $Q$ be hyperideals of $G$ such that $Q$ is an $(s, 2)$-closed
  strong $\mathbf{C}$-hyperideal. If $P^s \subseteq Q$, then $P^2 + P^2 \subseteq Q$.
- **Discrepancy**: The proof expands $(a + b)^2 \subseteq a^2 + a \circ b + a \circ b + b^2$ for
  $a, b \in P$ and uses strong $\mathbf{C}$-hyperideal absorption to deduce
  $a \circ b + a \circ b \subseteq Q$. That shows $2 \cdot (a \circ b) \subseteq Q$ when $a \circ b$
  is a singleton, which in characteristic $2$ reduces to $0 \subseteq Q$ and does not imply
  $P^2 + P^2 = P^2 \subseteq Q$.
- **Counterexample (`Papers.arxiv_2305_13502.thm6_counterexample`)**: In `DiscreteMulHyper` on
  the $16$-element commutative ring $R = (\mathbb{Z}/2\mathbb{Z})[x, y] / (x^2, y^2)$ (`ZMod2Dual2`),
  $Q = \bot$ is a $(3, 2)$-closed strong $\mathbf{C}$-hyperideal and $P = \langle x, y \rangle$
  satisfies $P^3 \le Q$, yet $x y \in P^2 \setminus Q$, so $P^2 + P^2 \not\le Q$.
- **Sharp repair (`Papers.arxiv_2305_13502.thm6_repaired`)**: Under the exact stated hypotheses,
  $a \circ b + a \circ b \subseteq Q$ for all $a, b \in P$, matching what the manuscript's proof
  establishes.

---

### 3. Theorem 7 (, `main.tex:163–172`): Missing $\gamma^*$-Saturation of $Q$

- **Source statement**: Let $Q$ be a hyperideal of $G$. Then $Q$ is an $(s, n)$-closed hyperideal
  of $(G, +, \circ)$ if and only if $Q / \gamma^*$ is an $(s, n)$-closed ideal of
  $(G / \gamma^*, \oplus, \odot)$.
- **Discrepancy**: For an arbitrary hyperideal (or even a $\mathbf{C}$-hyperideal),
  $\gamma^*(x) \in Q / \gamma^*$ only gives $x \gamma^* q$ for some $q \in Q$, not $x \in Q$.
  Consequently, $\gamma^*(x^s) \in Q / \gamma^*$ does not force $x^s \subseteq Q$ in the forward
  direction, nor does properness of $Q$ force $Q / \gamma^*$ to be proper. (Forming the unital
  fundamental ring `FundamentalRing G` and ideal `Q.toFundamentalIdeal` also relies on an identity
  element `1 : G` with `[IsHyperringIdentity G]`.)
- **Counterexample (`Papers.arxiv_2305_13502.thm7_counterexample`)**: In the scaled hyperring
  `ScaledMulHyper ℤ {1, 3}` (which has weak identity $1$), $Q = 4\mathbb{Z}$ is a proper
  $\mathbf{C}$-hyperideal whose image $Q / \gamma^*$ in $G / \gamma^* \cong \mathbb{Z}/2\mathbb{Z}$
  is the zero ideal $\bot$ (which is proper and $(2, 1)$-closed), yet $Q$ is not $(2, 1)$-closed
  since $2^2 = \{4, 12\} \subseteq 4\mathbb{Z}$ while $2^1 = \{2\} \not\subseteq 4\mathbb{Z}$.
- **Sharp repairs (`Papers.arxiv_2305_13502.thm7_of_gammaSat`, `Papers.arxiv_2305_13502.thm7_of_isStrongCHyperideal`)**:
  The equivalence holds assuming $Q$ is $\gamma^*$-saturated (`∀ a b, gammaStar a b → a ∈ Q → b ∈ Q`)
  — in particular, whenever $Q$ is a strong $\mathbf{C}$-hyperideal — together with
  `[One G] [IsHyperringIdentity G]`.

---

### 4. Remark 0 (, `main.tex:205–207`): Reversed Direction of Inequality for $\omega$

- **Source statement**: For proper hyperideals $P$ and $Q$ of $G$, $\mathfrak{C}(P) \subseteq
  \mathfrak{C}(Q)$ if and only if $\omega_P(s) \le \omega_Q(s)$ for all $s \in \mathbb{Z}^+$ if and
  only if $\Omega_P(n) \le \Omega_Q(n)$ for all $n \in \mathbb{Z}^+$.
- **Discrepancy**: Because $\omega_Q(s) = \min \{n \in \mathbb{Z}^+ \mid (s, n) \in \mathfrak{C}(Q)\}$,
  enlarging the closedness set $\mathfrak{C}(P) \subseteq \mathfrak{C}(Q)$ makes the minimum smaller
  ($\omega_Q(s) \le \omega_P(s)$), not larger.
- **Counterexample (`Papers.arxiv_2305_13502.remark0_counterexample`)**: In `DiscreteMulHyper ℤ`,
  $P = 4\mathbb{Z}$ and $Q = 2\mathbb{Z}$ are proper hyperideals with
  $\mathfrak{C}(P) \subseteq \mathfrak{C}(Q) = \mathbb{Z}^+ \times \mathbb{Z}^+$, yet
  $\omega_P(2) = 2 > 1 = \omega_Q(2)$.
- **Sharp repair (`Papers.arxiv_2305_13502.remark0_repaired`)**: For proper hyperideals $P, Q$,
  $\mathfrak{C}(P) \subseteq \mathfrak{C}(Q) \iff \forall s,\, \omega_Q(s) \le \omega_P(s)$ and
  $\mathfrak{C}(P) \subseteq \mathfrak{C}(Q) \iff \forall n,\, \Omega_P(n) \le \Omega_Q(n)$.

---

### 5. Theorem 19 (, `main.tex:272–277`): Missing Nilpotent Subtraction Closure / Strong Distributivity

- **Source statement**: If $Q$ is a weakly $(s, n)$-closed strong $\mathbf{C}$-hyperideal of $G$
  that is not $(s, t)$-closed, then $Q \subseteq \Upsilon$.
- **Discrepancies**:
  1. "$(s, t)$-closed" is a typographical error for "$(s, n)$-closed" (also at `main.tex:264`).
  2. The proof concludes $a = (x + a) - x \in \Upsilon$ from $x, x + a \in \Upsilon$ by citing
     Theorem 3.5 of Ameri–Kordi–Hoskova-Mayerova (`\cite{ameri}`) that $\Upsilon$ is a hyperideal.
     In a general commutative multiplicative hyperring (even with zero absorption), $\Upsilon$ need
     not be closed under subtraction.
- **Counterexample (`Papers.arxiv_2305_13502.thm19_counterexample`)**: On the $4$-element
  additive group $\mathbb{Z}/4\mathbb{Z}$ (`FourElemHyper`), define $0 \circ x = x \circ 0 = \{0\}$,
  $2 \circ 2 = \{2\}$, and $a \circ b = \{0, 2\}$ for all other nonzero pairs. This defines a
  zero-absorbing commutative multiplicative hyperring in which $Q = \{0, 2\}$ is a weakly
  $(2, 1)$-closed strong $\mathbf{C}$-hyperideal that is not $(2, 1)$-closed (witnessed by
  $1^2 = \{0, 2\} \subseteq Q$ and $1 \notin Q$), yet $2^t = \{2\}$ for all $t \ge 1$ so
  $2 \in Q \setminus \Upsilon$.
- **Sharp repairs (`Papers.arxiv_2305_13502.thm19_of_nilpotents_sub_mem`, `Papers.arxiv_2305_13502.thm19_of_isStrongDistributive`)**:
  The inclusion $Q \subseteq \Upsilon$ holds whenever $\Upsilon$ is closed under subtraction (and in
  particular under `[IsStrongDistributive G] [HyperringZeroAbsorb G]`, where $\Upsilon = r(\bot)$ is
  a hyperideal).

---

### 6. Theorem `homo` (1) (, `main.tex:325–338`): Missing Properness of $\psi^{-1}(Q_2)$

- **Source statement**: Let $\psi : G_1 \to G_2$ be an injective hyperring good homomorphism. If
  $Q_2$ is a weakly $(s, n)$-closed hyperideal of $G_2$, then $\psi^{-1}(Q_2)$ is a weakly
  $(s, n)$-closed hyperideal of $G_1$.
- **Discrepancy**: By definition (`main.tex:259`), a weakly $(s, n)$-closed hyperideal must be
  proper. When $\psi(G_1) \subseteq Q_2$, the preimage $\psi^{-1}(Q_2) = G_1$ is not proper.
- **Counterexample (`Papers.arxiv_2305_13502.thmHomo_left_counterexample`)**: For the injective
  good homomorphism $\psi : \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \times
  \mathbb{Z}/2\mathbb{Z}$ given by $x \mapsto (x, 0)$ (on `DiscreteMulHyper`) and the weakly
  $(2, 1)$-closed hyperideal $Q_2 = \{(0, 0), (1, 0)\}$, we have $\psi^{-1}(Q_2) = \top$, which is
  not proper and hence not weakly $(2, 1)$-closed.
- **Sharp repairs (`Papers.arxiv_2305_13502.isProper_comap_iff_not_range_subset`, `Papers.arxiv_2305_13502.thmHomo_left_repaired`)**:
  $\psi^{-1}(Q_2)$ is proper if and only if $\mathrm{range}(\psi) \not\subseteq Q_2$, and under
  this hypothesis $\psi^{-1}(Q_2)$ is weakly $(s, n)$-closed.

---

### Typographical and Minor Proof Notes

The remaining items below are formalized directly under their intended mathematical statements and
do not require counterexamples:

- **`main.tex:264`**: Writes "not $(s, t)$-closed" where "not $(s, n)$-closed" is intended;
  formalized as `Papers.arxiv_2305_13502.not_isSNClosed_iff_exists_isSNToughZero`.
- **`main.tex:303` (Theorem 22 proof)**: Writes "$(s, t)$-regular" for "$(s, n)$-regular" and forms
  $a^{s-n-1} \circ b^2$; when $s = n + 1$, taking $B = b^2$ avoids a $0$-exponent power, handled
  cleanly in `Papers.arxiv_2305_13502.thm22_isSNBigRegular_succ`.
- **`main.tex:312–321` (Theorem 24)**: The compiled statement omits a scalar identity hypothesis on
  $G$ while the manuscript proof invokes Theorems 20 and 23. Passing to the strongly distributive
  quotient `QuotHyperring (zeroMulIdeal G)` proves `Papers.arxiv_2305_13502.thm24_forall_isWeaklySNClosed_iff`
  faithfully without adding a scalar identity assumption.
- **`main.tex:395` (Theorem 27, `(ii) => (i)`)**: The manuscript proof omits mentioning the use of
  an element $a \in G_1$ with $0 \notin a^s \subseteq Q_1$ when concluding $Q_2$ is $(s, n)$-closed;
  supplied cleanly in `Papers.arxiv_2305_13502.thm27_prod_isWeaklySNClosed_not_isSNClosed_iff`.
