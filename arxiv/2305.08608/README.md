# Schur Rings over Infinite Dihedral Group (`arXiv:2305.08608v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gang Chen, Jiawei He, and Zhiman Wu, *"Schur rings over infinite dihedral
group"* (`arXiv:2305.08608v1`, *Communications in Algebra*, DOI `10.1080/00927872.2024.2302085`).

## Source & Attribution

- **Title**: *Schur rings over infinite dihedral group*
- **Author(s)**: Gang Chen, Jiawei He, Zhiman Wu
- **Copyright**: Copyright © 2023 Gang Chen, Jiawei He, Zhiman Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.08608 (`arXiv:2305.08608v1`); DOI: https://doi.org/10.1080/00927872.2024.2302085; *Communications in Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, preliminary theorem, and main result in
`main.tex` (`arXiv:2305.08608v1`) is formalized and machine-checked
with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiomatic assumptions and no open-conjecture hypotheses.

## Formalization Notes

- **Proposition 1.1(iii) (`prop_1_1_iii_basicSetOf` vs. `prop_1_1_iii`, `main.tex:260-272`,
  `470-504`)**: In `main.tex:264-272`, the parameters
  $l := \max_{D \in \mathcal{D}} \{ i - j : z^i s, z^j s \in D \}$ and
  $t := \min_{D \in \mathcal{D}} \{ |i - j| : z^i s, z^j s \in D \}$ are stated globally over
  $D \in \mathcal{D}$ without explicitly writing $i \neq j$ in the definition of $t$ (without
  $i \neq j$, every reflection $z^i s$ lies in some basic set $D \in \mathcal{D}$, so taking
  $i = j$ always yields $t = 0$, as proved in
  `Papers.arxiv_2305_08608.global_min_refl_diff_without_ne_eq_zero`), while the proof in
  Section 3 (`main.tex:470-504`) argues locally on $C = A.\mathrm{basicSet}(z)$ with $i \neq j$
  implicitly assumed. Over a field of characteristic $0$, the hypotheses are uninhabited under
  **both** readings:
  - `Papers.arxiv_2305_08608.prop_1_1_iii` matches the global `(l, t)` statement of
    `main.tex:260-272` (including $t$ with $i \neq j$ and $t > 2$), discharged via
    `Papers.arxiv_2305_08608.false_of_odd_global_max_refl_diff`, which shows unconditionally that
    no Schur ring over $\mathcal{D}_\infty$ in characteristic $0$ can have an odd global maximum
    $l$ (even without $t > 2$).
  - `Papers.arxiv_2305_08608.prop_1_1_iii_basicSetOf` localizes $l_C$ and $t_C$ to
    $C = A.\mathrm{basicSet}(z)$ with $i \neq j$ explicit in $t_C$ and directly translates the
    Section 3 proof (`main.tex:470-504`) via `oddSquareSet C`. Its hypotheses are likewise
    uninhabited in characteristic $0$, since `hl_C.1` forces a reflection
    $z^{i_0} s \in A.\mathrm{basicSet}(z)$ whereas the conclusion `A.IsASubgroup rotSubgroup`
    forces $A.\mathrm{basicSet}(z) \subseteq \langle z \rangle$ (proved explicitly in
    `Papers.arxiv_2305_08608.false_of_prop_1_1_iii_basicSetOf_hyps`).

### Formalized Results

1. **General Schur Rings and Infinite Cyclic Classification** (`PaperLib.Algebra.SchurRing.*`):
   - `Algebra.SchurRing`, basic sets, `A`-sets, `A`-subgroups, structure constants, and
     restrictions (`Defs.lean`).
   - Schur--Wielandt principle, singleton translation invariance, Wielandt--BBHMT subalgebra
     characterization, subgroup generation, and Leung--Ma quotients (`BasicExt.lean`).
   - Left stabilizers `finsetLeftStabilizer` and `algebraLeftStabilizer` and finiteness of
     stabilizers of nonempty finite `A`-sets and nonzero elements (`Stabilizer.lean`).
   - Discrete, trivial, tensor-product, orbit, symmetric, wedge-product, and traditional Schur
     rings (`Traditional.lean`).
   - Frobenius multiplier theorem and classification of Schur rings over infinite cyclic groups
     in characteristic zero (`Abelian.lean`).
2. **Infinite Dihedral Group Structure** (`Papers/arxiv_2305_08608/InfiniteDihedral.lean`):
   - Normal forms on `DihedralGroup 0` (`rotGen`, `reflGen`, `rotSubgroup`), flip and shift
     automorphisms (`flipAut`, `shiftAut`), automorphism order obstruction
     (`mulAut_rotGen_zpow_ne_refl`), absence of nontrivial finite normal subgroups
     (`eq_bot_of_normal_of_finite`), reflection centralizers (`centralizer_refl`), and direct
     indecomposability (`not_lt_top_of_isInternalDirectProduct`,
     `eq_bot_or_eq_bot_of_sup_eq_top_of_commute`).
3. **Criteria for `⟨z⟩` to be an `A`-Subgroup (Section 1, Proposition 1.1)**
   (`Papers/arxiv_2305_08608/ASubgroupCriteria.lean`):
   - `Papers.arxiv_2305_08608.prop_1_1_i`
   - `Papers.arxiv_2305_08608.prop_1_1_ii`
   - `Papers.arxiv_2305_08608.prop_1_1_iii_basicSetOf` (using `l_C, t_C` on
     `C = A.basicSet rotGen` via `oddSquareSet`, matching the Section 3 proof) and
     `Papers.arxiv_2305_08608.false_of_prop_1_1_iii_basicSetOf_hyps`
   - `Papers.arxiv_2305_08608.prop_1_1_iii` (global `l`, `t` with `i ≠ j` and `2 < t` over all
     basic sets `D ∈ A.basicSets`), `Papers.arxiv_2305_08608.false_of_odd_global_max_refl_diff`,
     and `Papers.arxiv_2305_08608.global_min_refl_diff_without_ne_eq_zero`
4. **Classification when `⟨z⟩` is an `A`-Subgroup (Section 1, Theorem 1.2)**
   (`Papers/arxiv_2305_08608/ClassificationSubcaseThree.lean`,
   `Papers/arxiv_2305_08608/Classification.lean`):
   - Subcase 2.3 bound `card_basicSet_reflGen_le_two` (with Claim 2
     `structConst_invPair_refl_eq_one` and Claim 3 `ne_two_mul_of_mem_basicSet_reflGen`),
     Case 1 `eq_discrete_of_discrete_restrict`, Subcase 2.2 Claim 1
     `exists_singleton_refl_iff_even`, and the full classification theorems `theorem_1_2_eq`,
     `theorem_1_2` (`i ≠ 0` via `shiftAut`), and `theorem_1_2_algEquiv`, together with rational
     non-vacuity witnesses `nonvacuity_flip_zero` and `nonvacuity_flip_one`.
5. **Nontraditional Schur Ring Example (Section 1, Theorem 1.3)**
   (`Papers/arxiv_2305_08608/NonTraditionalExample.lean`):
   - Explicit partition `nonTraditionalPartition` and Schur ring `nonTraditionalSchurRing`,
     verified to have basic sets `nonTraditionalPartition` over any field, for which
     `rotSubgroup` is not an `A`-subgroup (`not_isASubgroup_rotSubgroup_nonTraditional`) and which
     is not traditional (`not_isTraditional_nonTraditional`), plus rational witnesses
     `nonTraditionalSchurRing_rat_witness` and `discreteSchurRing_rat_witness`.

## Module Map

- [Papers/arxiv_2305_08608/InfiniteDihedral.lean](Papers/arxiv_2305_08608/InfiniteDihedral.lean) — Infinite dihedral group
  structure and automorphisms
- [Papers/arxiv_2305_08608/ASubgroupCriteria.lean](Papers/arxiv_2305_08608/ASubgroupCriteria.lean) — Proposition 1.1
- [Papers/arxiv_2305_08608/ClassificationSubcaseThree.lean](Papers/arxiv_2305_08608/ClassificationSubcaseThree.lean) —
  Theorem 1.2 Subcase 2.3
- [Papers/arxiv_2305_08608/Classification.lean](Papers/arxiv_2305_08608/Classification.lean) — Theorem 1.2 classification
- [Papers/arxiv_2305_08608/NonTraditionalExample.lean](Papers/arxiv_2305_08608/NonTraditionalExample.lean) — Theorem 1.3
  nontraditional Schur ring
- [PaperLib/Algebra/SchurRing/Defs.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/SchurRing/Defs.lean) —
  Schur ring definitions, basic sets, structure constants, and restrictions
- [PaperLib/Algebra/SchurRing/BasicExt.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/SchurRing/BasicExt.lean) —
  Schur--Wielandt principle, Wielandt--BBHMT characterization, and quotients
- [PaperLib/Algebra/SchurRing/Stabilizer.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/SchurRing/Stabilizer.lean) —
  Left stabilizers of finite sets and group-algebra elements
- [PaperLib/Algebra/SchurRing/Traditional.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/SchurRing/Traditional.lean) —
  Discrete, trivial, tensor-product, orbit, symmetric, wedge-product, and traditional Schur rings
- [PaperLib/Algebra/SchurRing/Abelian.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/SchurRing/Abelian.lean) —
  Frobenius multiplier theorem and Schur rings over infinite cyclic groups
