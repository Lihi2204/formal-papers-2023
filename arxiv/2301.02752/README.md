# Finite Normal Subgroups of Strongly Verbally Closed Groups (`arXiv:2301.02752`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of Filipp D. Denissov, *Finite normal subgroups of strongly
verbally closed groups*, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s. All paper declarations live inside
`namespace Papers.arxiv_2301_02752`.

## Formalization Notes

Formalization notes for Filipp D. Denissov, *Finite normal subgroups of strongly verbally closed
groups* (`arXiv:2301.02752`, submitted 2023-01-06; `arxiv_metadata.json` and explicit `vN`
version suffix are absent in `NOTICE`; DOI
`10.1515/jgth-2023-0015`; compiled source `main.tex`). All
counterexamples and amended statements below are formally proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Finite-Normal-Subgroup Theorem (`FinTh`) Requires `T` to Contain All Torsion Elements

- **Source location**: `main.tex` (`arXiv:2301.02752`),
  Section 3, `FinTh` statement (lines 396–398) and proof (line 462).
- **Note**: The theorem states that if `H` is strongly verbally closed, `T ⊴ H` is any finite
  normal subgroup, and `A ≤ T` is any abelian subgroup normal in `H`, then `Z(C_T(A))` is a direct
  factor of `C_T(A)` with an `H`-normal complement. In the proof (`main.tex`, line 462), a
  hypothetical retraction $\hat{\rho} : Q \to H$ is applied to the finite subgroup $L_i \cong L \le T$,
  and the proof asserts $\hat{\rho}(L_i) \le T$. However, $L_i$ is finite, so elements of
  $\hat{\rho}(L_i)$ are guaranteed only to have finite order in `H`, not to belong to `T` unless `T`
  contains all finite-order elements of `H`.
- **Lean counterexample**:
  `Papers.arxiv_2301_02752.finTh_unguarded_counterexample` (supported by
  `isStrongRetract_zmodFourProdPermFinThree` and `isStronglyVerballyClosed_zmodFourProdPermFinThree`
  in `Papers/arxiv_2301_02752/FinThCounterexample.lean`). Take
  $H = (\mathbb{Z}/4\mathbb{Z}) \times S_3$ (`Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)`),
  which is a strong retract and hence strongly verbally closed, the index-$2$ normal subgroup
  $T = \{(a, \sigma) \in H \mid (-1)^a = \mathrm{sgn}(\sigma)\}$ (`finThCounterexampleT`,
  isomorphic to the dicyclic group of order $12$), and $A = \bot \le T$. Then $L = C_T(A) = T$,
  whose center $Z(T) = \langle (2, 1) \rangle$ has order $2$ and admits no complement (and in
  particular no normal complement) in $T$.
- **Formalized statement**:
  `Papers.arxiv_2301_02752.finTh_repaired` (`Papers/arxiv_2301_02752/FiniteNormalSubgroups.lean`)
  adds `htor : ∀ x : H, IsOfFinOrder x → x ∈ T`. Under this assumption (bypassing Lemma 5 via a
  direct finite system over `Fin t × L`), the theorem holds for arbitrary (not necessarily finitely
  generated) strongly verbally closed groups `H : Type u` and without requiring `A` to be abelian.
  Corollaries 1 and 2 (`cons1_not_isStronglyVerballyClosed_of_fg_nilpotent_nonabelian_torsion`,
  `cons2_not_isStronglyVerballyClosed_of_finite_center_not_directFactor`) hold as stated because they
  apply the theorem with `T` equal to the full periodic torsion subgroup (respectively `T = H`).

---

### 2. Lemmas 2 and 5 Require Finite Generation of `H`

- **Source location**: `main.tex` (`arXiv:2301.02752`),
  Section 3, Lemma 2 (lines 335–337, proof lines 341–356) and Lemma 5 (lines 449–451, proof lines
  453–458).
- **Note**: Lemma 2 asserts that for any subgroup $H \le G$ and finite normal subgroup
  $N \trianglelefteq G$, if $G / N$ is finitely presented over $H / (H \cap N)$, then $G$ is
  finitely presented over $H$. In the proof (`line 349`), the relator set $\overline{T}$ omits
  conjugation relations of $\overline{Y}$ by the generators $\overline{X}$ of $H$; restoring them
  keeps the added relator set finite only when $H$ is finitely generated. Lemma 5 invokes Lemma 2
  without assuming $H$ is finitely generated.
- **Lean counterexamples**:
  - For Lemma 2 (`Papers.arxiv_2301_02752.lem2_without_fg_counterexample` and
    `lem2_not_fg_counterexample` in `Papers/arxiv_2301_02752/RelativeFPCounterexamples.lean`):
    take $H = \bigoplus_{\mathbb{N}} (\mathbb{Z}/2\mathbb{Z})$, $N_0 = \mathbb{Z}/3\mathbb{Z}$, and
    $G = H \times N_0$. Then $N = 1 \times N_0$ is finite normal in $G$ and the image of $H \times 1$
    in $G / N \cong H$ is $\top$ (finitely presented over), yet $H \hookrightarrow G$ is not finitely
    presented over in either the pointed or the unpointed sense.
  - For Lemma 5 (`Papers.arxiv_2301_02752.lem5_not_fg_counterexample` and
    `lem5_not_fg_counterexample_unpointed` in `Papers/arxiv_2301_02752/RelativeFPCounterexamples.lean`):
    take $H = \bigl(\bigoplus_{\mathbb{N}} (\mathbb{Z}/2\mathbb{Z})\bigr) \times (\mathbb{Z}/3\mathbb{Z})$
    (abelian, hence strongly verbally closed), $L = 1 \times (\mathbb{Z}/3\mathbb{Z}) \trianglelefteq H$,
    and $Q = P_2(H, L)$ (`Subgroup.fiberedProduct L 2`). Then $L$ is finite normal in $H$, yet $Q$ is
    not finitely presented over $H$ in either the pointed or the unpointed sense.
- **Amended statements**:
  `Papers.arxiv_2301_02752.lem2_finite_normal_extension`,
  `lem2_finite_normal_extension_quotient`, `lem5_fiberedProduct_isFinitelyPresentedOver`, and
  `lem5_fiberedProduct_range_isFinitelyPresentedOver`
  (`Papers/arxiv_2301_02752/RelativePresentations.lean`) restore `[Group.FG H]`.

---

### 3. Lemma 3 Requires Pointed Relative Finite Presentability

- **Source location**: `main.tex` (`arXiv:2301.02752`),
  Section 3, definitions (lines 313, 331–333) and Lemma 3 (lines 361–363, proof lines 365–380).
- **Note**: Lines 313 and 331–333 define relative finite presentability of $G$ over $H$ via
  abstract group isomorphism of presentations (ignoring how $H$ embeds into $G$), whereas Lemma 3
  and its proof (`lines 366–376`) require the presentation of $G$ to extend the given presentation of
  $H$ compatibly with the subgroup inclusion $H \hookrightarrow G$ (pointed relative finite
  presentability).
- **Lean counterexample**:
  `Papers.arxiv_2301_02752.lem3_unpointed_counterexample` (supported by
  `swindleSubgroup ≤ swindleAmbient` built on `Subgroup.finitelySupportedPi` in
  `Papers/arxiv_2301_02752/RelativeFPCounterexamples.lean`). Using an Eilenberg swindle with
  $A = \prod_{k \in \mathbb{N}} (\mathbb{Z}/2^{k+1}\mathbb{Z})$ and
  $B = \bigoplus_{k \in \mathbb{N}} (\mathbb{Z}/2^{k+1}\mathbb{Z}) \le A$, $H = B \times C$ and
  $G = A \times C$ are abstractly isomorphic (so every presentation of $G$ is unpointedly finitely
  presented over every presentation of $H$ with $0$ extra generators and relators) and $H$ is
  relatively algebraically closed in $G$, yet $H$ is neither a retract of $G$ nor pointedly finitely
  presented over inside $G$.
- **Amended statements**:
  `Papers.arxiv_2301_02752.lem3_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver`
  and `lem3_monoidHom_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver`
  (`Papers/arxiv_2301_02752/RelativePresentations.lean`) use pointed relative finite presentability
  (`H.IsFinitelyPresentedOver` / `ι.IsFinitelyPresentedOver`).

---

### 4. Intermediate Proof Step in Proposition 5 (`main.tex`, Line 559)

- **Source location**: `main.tex` (`arXiv:2301.02752`),
  Section 4, proof of Proposition 5 (line 559; statement lines 519–525).
- **Note**: The statement of Proposition 5 holds as written. In its proof, for a normal-form
  word $w(t_1, \dots, t_s) = t_1^m w'(t_1, \dots, t_s)$ ($m \ge 0$, $w' \in F_s'$) and minimal
  exponents $\alpha, n \ge 0$ with $a^\alpha, [a, b]^n \in N$, line 559 concludes from
  $w(h_1', \dots, h_s') = c w_1$ ($c \in H'$, $w_1 \in N$) that $h_1' = [a, b]^\gamma \in H'$ and
  hence $c w_1 \in H'$. When $m > 0$ and $\alpha > 0$, $(h_1')^m \in H' N$ forces only
  $m \cdot x(h_1') \in \alpha \mathbb{Z}$, not $x(h_1') \in \alpha \mathbb{Z}$ or $c w_1 \in H'$.
- **Lean counterexample**:
  `Papers.arxiv_2301_02752.prop5_proof_step_counterexample`
  (`Papers/arxiv_2301_02752/HeisenbergQuotients.lean`) constructs minimal $\alpha = 2$, $n = 2$
  ($\gcd(2, 2) = 2 \neq 1$), $w = t_1^2$ ($m = 2$, $w' = 1$), and
  $h_1' = a = \langle 1, 0, 0 \rangle \in \mathbb{H}(\mathbb{Z})$, giving $w(h_1') = c w_1$ with
  $c = 1 \in H'$ and $w_1 = a^2 \in N$, while $h_1' \notin H'$ and $c w_1 \notin H'$.
- **Amended proof**:
  `Papers.arxiv_2301_02752.isStronglyVerballyClosed_quotient_heisenbergRelatorSubgroup_iff` and
  `isStronglyVerballyClosed_freeNilpotentClassTwo_quotient_iff`
  (`Papers/arxiv_2301_02752/HeisenbergQuotients.lean`) prove Proposition 5 unconditionally via a
  prime-power Chinese Remainder Theorem construction.

## Source & Attribution

- **Title**: *Finite normal subgroups of strongly verbally closed groups*
- **Author(s)**: Filipp D. Denissov
- **Copyright**: Copyright © 2023 Filipp D. Denissov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.02752 (`arXiv:2301.02752v2`, submitted 2023-01-06;
  `arxiv_metadata.json` and explicit `vN` version suffix are absent in
  `NOTICE`); DOI: https://doi.org/10.1515/jgth-2023-0015;
  *Journal of Group Theory* (De Gruyter)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, and corollary from
`main.tex` is formalized under standard Lean axioms:

- **Section 2 (`NilpotentStrongRetracts.lean`)**: Propositions 1–4 and the Nilpotent-strong-retract
  theorem (`RetrTh`) are formalized verbatim, together with concrete positive and negative
  intended-domain witnesses (`Multiplicative ℚ`, `Multiplicative (ZMod 4 × ZMod 9)`,
  `Multiplicative (ZMod 4 × ZMod 2)`, and `DihedralGroup 4`).
- **Section 3 (`RelativePresentations.lean`, `RelativeFPCounterexamples.lean`,
  `FiniteNormalSubgroups.lean`, `FinThCounterexample.lean`)**:
  - Lemma 1 (`RelativePresentations.lean`), the Approximation Lemma, Lemma 4, Corollary 1, and
    Corollary 2 (`FiniteNormalSubgroups.lean`) are formalized verbatim.
  - Lemmas 2 and 5 are formalized with the missing finite-generation assumption `[Group.FG H]`
    (`RelativePresentations.lean`), accompanied by formal counterexamples
    (`lem2_without_fg_counterexample`, `lem2_not_fg_counterexample`, `lem5_not_fg_counterexample`,
    `lem5_not_fg_counterexample_unpointed` in `RelativeFPCounterexamples.lean`) showing they fail
    without `[Group.FG H]` in both the pointed and unpointed senses.
  - Lemma 3 is formalized for pointed relative finite presentability (`H.IsFinitelyPresentedOver`,
    `ι.IsFinitelyPresentedOver` in `RelativePresentations.lean`), accompanied by an Eilenberg-swindle
    counterexample (`lem3_unpointed_counterexample` in `RelativeFPCounterexamples.lean`) showing it
    fails under the unpointed definition.
  - The Finite-normal-subgroup theorem (`FinTh`) is formalized in `FiniteNormalSubgroups.lean`
    with the amended hypothesis that `T` contains all finite-order elements of `H`
    (`∀ x : H, IsOfFinOrder x → x ∈ T`) — proved for arbitrary (not necessarily finitely generated)
    strongly verbally closed `H` and without assuming `A` is abelian — accompanied by a formal
    counterexample (`finTh_unguarded_counterexample` in `FinThCounterexample.lean` on `C₄ × S₃`
    with dicyclic `T` of order 12 and `A = ⊥`) refuting the unguarded statement.
- **Section 4 (`HeisenbergQuotients.lean`, `HeisenbergExamples.lean`)**:
  - Proposition 5 is formalized verbatim in `HeisenbergQuotients.lean` on both
    `TauCeti.HeisenbergGroup ℤ` and
    `FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2`, repairing a
    faulty proof step at `main.tex` line 559 (documented by `prop5_proof_step_counterexample`) via an
    unconditional prime-power Chinese Remainder Theorem argument.
  - Proposition 6 is formalized faithfully in `HeisenbergExamples.lean` for `n ≥ 1` (matching the
    paper's convention `ℕ = {1, 2, ...}`), accompanied by the boundary result
    `isStronglyVerballyClosed_matrixHeisenberg_zero` showing
    `Group.MatrixHeisenbergGroup 0 K ≃* Multiplicative K` is abelian and strongly verbally closed.

See `## Formalization Notes` for full details on the four verified source discrepancies
and repairs.

## Source-to-Module Mapping

| Source item (`main.tex` lines) | Lean declaration(s) (`Papers.arxiv_2301_02752.*`) | Module |
|:--- |:--- |:--- |
| Section 2, Prop. 1 (212–214) | `unbounded_abelian_isStrongRetract_iff_divisible`, `unbounded_abelian_isStrongRetract_iff_addDivisible` | `NilpotentStrongRetracts.lean` |
| Section 2, Prop. 2 (233–240) | `bounded_abelian_isStrongRetract_iff_homocyclic` | `NilpotentStrongRetracts.lean` |
| Section 2, Prop. 3 (280–282) | `center_isDirectFactor_of_isStrongRetract`, `center_isRetract_of_isStrongRetract` | `NilpotentStrongRetracts.lean` |
| Section 2, Prop. 4 (294–296) | `abelian_of_isNilpotent_of_isStrongRetract` | `NilpotentStrongRetracts.lean` |
| Section 2, `RetrTh` (304–307) | `nilpotent_isStrongRetract_iff` | `NilpotentStrongRetracts.lean` |
| Section 3, Lemma 1 (317–319) | `lem1_presentation_invariance_right` | `RelativePresentations.lean` |
| Section 3, Lemma 2 (335–337) | `lem2_finite_normal_extension`, `lem2_finite_normal_extension_quotient`, `lem2_without_fg_counterexample`, `lem2_not_fg_counterexample` | `RelativePresentations.lean`, `RelativeFPCounterexamples.lean` |
| Section 3, Lemma 3 (361–363) | `lem3_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver`, `lem3_monoidHom_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver`, `lem3_unpointed_counterexample` | `RelativePresentations.lean`, `RelativeFPCounterexamples.lean` |
| Section 3, Approx. Lemma (382–389) | `approxLem_pgroup` | `FiniteNormalSubgroups.lean` |
| Section 3, Lemma 4 (411–413) | `lem4_centralizer_mem_conj_eq`, `lem4_centralizer_coset_conj_eq` | `FiniteNormalSubgroups.lean` |
| Section 3, Lemma 5 (449–451) | `lem5_fiberedProduct_isFinitelyPresentedOver`, `lem5_fiberedProduct_range_isFinitelyPresentedOver`, `lem5_not_fg_counterexample`, `lem5_not_fg_counterexample_unpointed` | `RelativePresentations.lean`, `RelativeFPCounterexamples.lean` |
| Section 3, `FinTh` (396–398) | `finTh_repaired`, `finTh_unguarded_counterexample` | `FiniteNormalSubgroups.lean`, `FinThCounterexample.lean` |
| Section 3, Cor. 1 (`Cons`, 500–502) | `cons1_not_isStronglyVerballyClosed_of_fg_nilpotent_nonabelian_torsion` | `FiniteNormalSubgroups.lean` |
| Section 3, Cor. 2 (`Cons2`, 508–510) | `center_exists_normal_isCompl_iff_exists_isCompl`, `cons2_not_isStronglyVerballyClosed_of_finite_center_not_directFactor` | `FiniteNormalSubgroups.lean` |
| Section 4, Prop. 5 (519–525) | `heisenbergRelatorSubgroup`, `mem_heisenbergRelatorSubgroup_iff`, `isStronglyVerballyClosed_quotient_heisenbergRelatorSubgroup_iff`, `isStronglyVerballyClosed_freeNilpotentClassTwo_quotient_iff`, `prop5_proof_step_counterexample` | `HeisenbergQuotients.lean` |
| Section 4, Prop. 6 (578–595) | `not_isStronglyVerballyClosed_matrixHeisenberg`, `isStronglyVerballyClosed_matrixHeisenberg_zero` | `HeisenbergExamples.lean` |

## Supporting Reusable Library Modules

- `PaperLib/GroupTheory/Equations/VerballyClosed/{Basic,Abelian,Witnesses}.lean`: verbally
  closed, relatively/infinitely algebraically closed, and retract hierarchies; strongly verbally
  closed groups; downward Löwenheim–Skolem; KMM criterion; Mazhuga's theorem; separation witnesses
  (including `Subgroup.finitelySupportedPi` for prime-power cyclic families).
- `PaperLib/GroupTheory/Variety/StrongRetract/Basic.lean`: generated varieties, self-central
  products, strong retracts, and same-universe divisible embeddings (`AddCommGroup.exists_injective_divisible`).
- `PaperLib/GroupTheory/Presentation/Relative/Basic.lean`: unpointed and pointed relative
  finite presentations and $t$-fold fibered products (`Subgroup.fiberedProduct`,
  `Subgroup.fiberedProduct.diagHom`).
- `PaperLib/GroupTheory/FiniteAbelian/PGroupApproximation.lean`: Chevalley–Warning coordinate
  approximation for finite elementary abelian $p$-groups over `Subgroup.pi` / `AddSubgroup.pi`.
- `PaperLib/GroupTheory/SpecificGroups/MatrixHeisenberg/{Basic,Words}.lean`: matrix Heisenberg
  groups over arbitrary rings, root surjectivity, faithful linear embeddings, Nielsen normal form,
  $F_2/\gamma_2(F_2) \simeq* \mathbb{H}(\mathbb{Z})$, and commutator verbal closure in
  $\mathbb{H}(\mathbb{Z})$.

## Building

```bash
lake build
```
