# The Finite Sequences and the Partitions Whose Members Are Finite of a Set

Lean 4 formalization of **Palagorn Phansamdaeng and Pimpen Vejjajiva**, *"The finite sequences and the partitions whose members are finite of a set"* (`arXiv:2312.01333v1`).

## Formalization Notes

Source: Palagorn Phansamdaeng and Pimpen Vejjajiva, *"The finite sequences and the partitions whose members are finite of a set"*, `arXiv:2312.01333v1` (2023).

None.

## Source & Attribution

- **Title**: *The finite sequences and the partitions whose members are finite of a set*
- **Author(s)**: Palagorn Phansamdaeng, Pimpen Vejjajiva
- **Copyright**: Copyright © 2023 Palagorn Phansamdaeng, Pimpen Vejjajiva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.01333 (`arXiv:2312.01333v1`); arXiv math.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

To capture Zermelo–Fraenkel ($\mathrm{ZF}$) cardinal comparisons without collapsing them via ambient Choice, set-theoretic equinumerosity $|A| = |B|$ (`CardEq`), cardinal inequality $|A| \le |B|$ (`CardLE`), and strict cardinal inequality $|A| < |B|$ (`CardLT`) are modeled on `ZFSet.{u}` via explicit set-theoretic function graphs (`ZFSet.IsZFBijection` and `ZFSet.IsZFInjection`), with Cantor–Bernstein (`CardEq.of_cardLE_antisymm`) proved constructively via the Tarski–Banach fixed-point decomposition and all $\mathrm{ZF}$ injections and transfinite diagonalizations in Section 2 constructed following the paper's choice-free arguments. Section 3's relative consistency and independence results are formalized directly inside Fraenkel–Mostowski permutation models (`SetTheory.ZFASet.permModel`, `SetTheory.ZFASet.basicFraenkelModel`) over Zermelo–Fraenkel set theory with atoms (`SetTheory.ZFASet.{u} U`) in `PaperLib.SetTheory.PermutationModel`.

*Note on background prose in Section 3*: In `main.tex` (lines 238–239), the authors mention the Jech–Sochor First Embedding Theorem solely as background context explaining how ZFA permutation-model independence transfers metamathematically to $\mathrm{ZF}$; the paper's proved theorem in Section 3 is the permutation-model theorem $\mathcal{V}_{F_0} \vDash |\mathrm{seq}^{1\text{-}1}(A)| \not\le |\mathrm{Part}_{\mathrm{fin}}(A)|$ together with its $\mathrm{seq}(A)$ corollaries, all of which are proved directly in `FraenkelConsistency.lean`.

## Module Map & Result Inventory

All paper declarations reside in `namespace Papers.arxiv_2312_01333` and are exported by `Papers/arxiv_2312_01333.lean`:

1. **`Papers/arxiv_2312_01333/ArrangementBell.lean`** (Sections 1–2 definitions, Theorem 2.1, Corollary 2.2):
   - Arrangement numbers `arrangement` vs. Bell numbers `Nat.bell`: `bell_succ_le_succ_mul`, `bell_lt_arrangement` ($n \neq 0$), `card_finpartition_univ_lt_card_sigma_embedding`.
   - Set-theoretic cardinals and constructors on `ZFSet.{u}`: `zfOfNat`, `CardEq`, `CardLE`, `CardLT`, `CardEq.of_cardLE_antisymm`, `IsFiniteSet`, `IsInfiniteSet`, `IsDedekindInfinite`, `IsDedekindFinite`, `singletons`, `finSubsets`, `seqOfLen`, `seq`, `bddSeq`, `injSeq`, `seqRange`, `IsSetPartition`, `partBlock`, `partSet`, `partFinSet`.
   - **Theorem 2.1**: `cardLT_partSet_injSeq_nat` — for every $n \neq 0$, $|\mathrm{Part}(n)| < |\mathrm{seq}^{1\text{-}1}(n)|$.
   - **Corollary 2.2**: `cardLT_partSet_injSeq_of_isFiniteSet` — for every nonempty finite set $A$, $|\mathrm{Part}(A)| < |\mathrm{seq}^{1\text{-}1}(A)|$.

2. **`Papers/arxiv_2312_01333/OrdinalPartFin.lean`** (Section 2, Theorems 2.3–2.4, Lemma 2.5, Hartogs' theorem):
   - Cantor's theorem on `ZFSet.{u}`: `cardLT_powerset`.
   - **Theorem 2.3**: `cardEq_toZFSet_seq` and `cardEq_ordinal_seq` — for every infinite ordinal $\alpha$, $|\alpha| = |\mathrm{seq}(\alpha)|$.
   - **Theorem 2.4**: `cardEq_partFinSet_powerset_toZFSet` and `cardEq_partFinSet_powerset_of_isOrdinal` — for every infinite ordinal $\alpha$, $|\mathrm{Part}_{\mathrm{fin}}(\alpha)| = 2^{|\alpha|}$; well-ordered consequence `cardLT_seq_partFinSet_of_cardEq_ordinal`.
   - **Lemma 2.5**: `cardEq_sdiff_of_cardEq_powerset_of_cardLE` and `cardEq_sdiff_of_cardEq_powerset_of_isOrdinal` — if $|A| = 2^{|\alpha|}$ and $B \subseteq A$ satisfies $|B| \le |\alpha|$ for an infinite ordinal $\alpha$, then $|A| = |A \setminus B|$, proved via transfinite diagonalization on $\alpha + \alpha$.
   - Hartogs' theorem on `ZFSet.{u}`: `exists_ordinal_not_cardLE` and `not_exists_injective_ordinal_to_zfSet`.

3. **`Papers/arxiv_2312_01333/DedekindInfinite.lean`** (Section 2, Theorem 2.6):
   - Disjoint $\omega$-absorption `cardEq_disjointOmegaCopy_union_omega` and explicit injection `seqToPartFin` (`cardLE_seq_partFinSet_of_isDedekindInfinite`).
   - **Theorem 2.6**: `cardLT_seq_partFinSet_of_isDedekindInfinite` — for every Dedekind-infinite set $A$, $|\mathrm{seq}(A)| < |\mathrm{Part}_{\mathrm{fin}}(A)|$.

4. **`Papers/arxiv_2312_01333/BoundedSeq.lean`** (Section 2, Theorem 2.7):
   - $(n + 2) \times (n + 2)$-grid partition injection `cardLE_bddSeq_partFinSet_of_isInfiniteSet` and least-fresh-entry Dedekind extraction `isDedekindInfinite_of_cardLE_partFinSet_bddSeq`.
   - **Theorem 2.7**: `cardLT_bddSeq_partFinSet_of_isInfiniteSet` — for every infinite set $A$ and every $n \in \mathbb{N}$, $|\mathrm{seq}_{\le n}(A)| < |\mathrm{Part}_{\mathrm{fin}}(A)|$.

5. **`Papers/arxiv_2312_01333/FraenkelConsistency.lean`** (Section 3, Theorem 3.1 & Summary):
   - Relativized ZFA sequence and partition sets (`zfaSeq`, `zfaBddSeq`, `zfaInjSeq`, `zfaPartIn`, `zfaPartFinIn`) and internal cardinal relations (`ZFACardLEIn`, `ZFACardEqIn`, `ZFACardLTIn`) inside permutation models, together with $E$-supported slice restriction (`restrict_supportedSlice_injSeq_partFin`) and atom-transposition singleton-block analysis (`zfaPartBlock_eq_singleton_of_mem_supportedSlice`).
   - **Theorem 3.1**: `basicFraenkel_not_zfaCardLEIn_injSeq_partFin` — in the basic Fraenkel model $\mathcal{V}_{F_0}$ over any infinite atom set, $\mathcal{V}_{F_0} \vDash |\mathrm{seq}^{1\text{-}1}(A)| \not\le |\mathrm{Part}_{\mathrm{fin}}(A)|$.
   - **Independence Corollaries & Denumerable Witness**: `basicFraenkel_not_zfaCardLEIn_seq_partFin`, `basicFraenkel_not_zfaCardLTIn_seq_partFin`, and `basicFraenkel_denumerable_independence_witness` (on `ULift.{u} ℕ`), showing that Dedekind-infiniteness cannot be omitted from Theorem 2.6.

Companion reusable ZFA and permutation-model foundations developed in `PaperLib/SetTheory/PermutationModel/`:
- `PaperLib.SetTheory.PermutationModel.ZFASet`: ZFA pre-sets `SetTheory.PZFA`, extensional quotient `SetTheory.ZFASet`, pure sets `SetTheory.ZFASet.ofPure`, and internal ZFA functions/injections/bijections.
- `PaperLib.SetTheory.PermutationModel.PermAction`: transitive closure, canonical `Equiv.Perm U` action on `SetTheory.ZFASet.{u} U`, and constructor/function equivariance.
- `PaperLib.SetTheory.PermutationModel.Basic`: normal ideals, stabilizers `fixSubgroup` and `symSubgroup`, `E`-supported slices `supportedSlice`, general permutation models `permModel G I` satisfying ZFA, and absoluteness of finiteness.
- `PaperLib.SetTheory.PermutationModel.BasicFraenkel`: the basic Fraenkel model `basicFraenkelModel U` ($\mathcal{V}_{F_0}$), amorphicity and Dedekind-finiteness of the atom set `atomsSet U`, and failure of linear orderability and Choice.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2312_01333'
```
