# Combinatory Array Logic with Sums (`arXiv:2311.06582`)

Lean 4 (`v4.36.0`) formalization of Rodrigo Raya, *Combinatory Array Logic with Sums*
(`arXiv:2311.06582`). All definitions, theorems, lemmas, propositions, and corollaries are
formalized in namespace `Papers.arxiv_2311_06582` and proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, zero
`native_decide`, and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *Combinatory Array Logic with Sums*
- **Author(s)**: Rodrigo Raya
- **Copyright**: Copyright © 2023 Rodrigo Raya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.06582 (`arXiv:2311.06582`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

| Source reference (`main.tex`) | Description | Lean declaration(s) (`Papers.arxiv_2311_06582.*`) | Module |
| :--- | :--- | :--- | :--- |
| Abstract (`L84–90`), §4 (`L176–257`) | NP membership of generalised powers with sums | `genPowerSums_mem_NP`, `genPowerSumsSat_nondegenerate_witness` | `SumsNP.lean`, `SumsDecision.lean` |
| §3 Proposition (`L148–153`) | Three-sorted theory of arrays `T_A` and existential prefix reduction | `ArrayStructure`, `ArrayAxioms`, `prop_TA_axiomatic_counterexample`, `prop_TA_semantic_iff`, `prop_TA_axiomatic_sat_iff`, `prop_TA_drop_prefix_sound` | `ArrayTheory.lean` |
| §3 Definition (`L157–163`) | Generalised power structure `P(A, I)` and set expressions | `SetExpr`, `GenPowerRelation` | `ArrayTheory.lean` |
| §3 Theorem 1 (`L165–167`) | Polynomial-time reduction from quantifier-free CAL to `P((ℕ, LIA), ℕ)` | `CALInstance`, `CALSat`, `calToGenPowerCard`, `calToGenPowerCard_sat_iff`, `computableInPolyTime_calToGenPowerCard`, `calToGenPowerCard_polyTime_reduction`, `calQF_mem_NP`, `calSat_nondegenerate_witness` | `CombinatoryArray.lean`, `CombinatoryArrayPolyTime.lean` |
| §3 Theorem 2 (`L169–171`) | NP membership of generalised powers with cardinalities | `GenPowerCardInstance`, `GenPowerCardSat`, `checkGenPowerCard_sound`, `genPowerCard_mem_NP`, `genPowerCardSat_nondegenerate_witness` | `ArrayTheory.lean`, `GenPowerCard.lean` |
| §4 Definition `def:sums` (`L181–189`) | Generalised powers with sums (`FinArraySum`) | `FinArraySum`, `GenPowerSumsInstance`, `GenPowerSumsSat`, `existential_set_interp_encodes_sigma2_presburger` | `SumsDecision.lean` |
| §4 Corollary, Eq. (2) (`L195–204`) | Undecidability with shared free variables (via Hilbert's 10th problem) | `GenPowerSumsFreeInstance`, `GenPowerSumsFreeSat`, `hilbert_tenth_undecidable`, `diophToGenPowerSumsFree`, `diophToGenPowerSumsFree_sat_iff`, `genPowerSumsFree_undecidable`, `genPowerSumsFree_not_isDecidable`, `genPowerSumsFreeSat_nondegenerate_witness` | `DiophantineMPCP.lean`, `HilbertTenth.lean`, `UndecidabilityEncoding.lean`, `Undecidability.lean` |
| §4 Phase 1, App. A (`L208–217`, `L452–481`) | Indicator-array elimination of Boolean algebra & cardinality terms | `phase1_indicator_iff`, `phase1_compl_iff`, `phase1_union_iff`, `phase1_inter_iff`, `phase1_ite_card_eq_sum` | `SumsDecision.lean` |
| §4 Phase 2 (`L219–229`) | Elimination of set interpretations into multiset sums | `phase2_literal_equiv_counterexample`, `phase2_set_elim_iff` | `SumsDecision.lean` |
| §4 Proposition `lem:msetelim`, App. B (`L232–242`, `L484–505`) | Multiset elimination via finite-sum Kleene star | `multiset_elimination_iff` | `SumsDecision.lean` |
| §4 Definition & Proposition `prop:minimal`, Fig. 1 (`L249–255`, `L507–572`) | NP membership of quantifier-free LIA with cardinalities | `LIACardInstance`, `LIACardSat`, `LIACardMultiInstance`, `LIACardMultiSat`, `liaCard_mem_NP`, `liaCardMulti_mem_NP`, `fig1_single_dnf_disjunct_counterexample`, `liaCardSat_nondegenerate_witness` | `LIACard.lean` |
| App. C Lemma `lem:semnf` (`L576–581`) | Semilinear normal form for quantifier-free LIA | `polyhedron_semilinear_decomp`, `semilinear_normal_form` | `IntegerBounds.lean`, `Presburger.lean` |
| App. C Lemma `lem:starelim` (`L585–591`) | Star elimination on linear sets | `star_elim_pow` | `Presburger.lean` |
| App. C Lemma `lem:polsum` (`L595–601`) | Polynomial number of generators for finite sums (Eisenbrand–Shmonin) | `integer_caratheodory`, `poly_generators_for_sums` | `IntegerBounds.lean`, `Presburger.lean` |
| App. C Lemma (`L670–672`) | Papadimitriou's small integer solution bound `n (m a)^{2m+1}` | `papadimitriou_small_solution` | `Papadimitriou.lean` |

## Formalization Notes

During formalization of `arXiv:2311.06582`, four statements in `main.tex` required minor precisions or repairs; each is documented with a compiling witness theorem proved under standard Lean axioms together with the corresponding sharp statement:

1. **Three-sorted theory of arrays `T_A` (`main.tex:148-153`)**: The source Proposition states
   $\mathrm{Th}_{\exists^*}(T_A) = \{ \exists \overline{a}\overline{i}\overline{e}.\,\varphi \mid \varphi \text{ is satisfiable in } T_A \}$
   for the axiomatic theory `T_A`. Because the three-sorted array axioms admit both one-index and
   two-index models, an existential sentence satisfiable in some model of `T_A` (such as
   `∃ i₁ i₂, i₁ ≠ i₂`) need not hold in all models of `T_A` (`Papers.arxiv_2311_06582.prop_TA_axiomatic_counterexample`).
   For any fixed structure `M`, semantic truth of an existential sentence coincides with
   satisfiability of its quantifier-free matrix (`Papers.arxiv_2311_06582.prop_TA_semantic_iff`),
   and for the axiomatic theory `T_A`, existential satisfiability coincides with matrix
   satisfiability (`Papers.arxiv_2311_06582.prop_TA_axiomatic_sat_iff`), with validity still
   implying matrix satisfiability (`Papers.arxiv_2311_06582.prop_TA_drop_prefix_sound`).
2. **Quantifier-free vs. existential Presburger set interpretations (`main.tex:188` vs. `main.tex:85`)**:
   Definition `def:sums` (`main.tex:188`) mentions existential Presburger formulas for
   $\varphi_0, \ldots, \varphi_k$, while the NP decision procedure in Section 4 and Appendices A–C
   decomposes $\varphi_0, \ldots, \varphi_k$ as quantifier-free Presburger formulas. Allowing an
   existential formula $\varphi_1$ together with $S_1 = \emptyset$ encodes arbitrary
   $\Sigma_2$-Presburger sentences $\exists x\,\forall y,\,\psi(x, y)$
   (`Papers.arxiv_2311_06582.existential_set_interp_encodes_sigma2_presburger`), which are
   $\Sigma_2^P$-complete. Accordingly, `GenPowerSumsInstance` and `genPowerSums_mem_NP` take
   quantifier-free LIA formulas $\varphi_0, \ldots, \varphi_k$, matching the proofs in Appendices A–C.
3. **Phase 2 set-interpretation elimination (`main.tex:219-225`, Eq. (3) ↔ Eq. (4))**: Over the
   infinite index set $I = \mathbb{N}$, Eq. (3) requires every index $i \in \mathbb{N}$ to satisfy
   $\bigwedge_j \varphi_j(\overline{c}(i))$ while the sum $\overline{\sigma} = \sum \{\!\{ \overline{c}(i) \mid \varphi_0(\overline{c}(i)) \}\!\}$
   has finite support, which forces the existence of a padding vector $z$ satisfying all $\varphi_j(z)$
   with $\varphi_0(z) \to z = 0$. Without this padding guard, Eq. (3) and Eq. (4) are inequivalent
   (e.g., $\psi(\sigma) \equiv (\sigma_0 = 0)$, $\varphi_0(x) \equiv \top$, and
   $\varphi_1(x) \equiv (1 \le x_0)$ makes Eq. (4) satisfiable via $c \equiv 0$ while Eq. (3) is
   unsatisfiable on $\mathbb{N}$; see
   `Papers.arxiv_2311_06582.phase2_literal_equiv_counterexample`). Adding the existential padding
   condition yields the exact equivalence `Papers.arxiv_2311_06582.phase2_set_elim_iff`.
4. **Single DNF disjunct in Figure 1 (`main.tex:525, 674`)**: Figure 1 describes guessing a single
   DNF disjunct $D$ of $F_i$ for each multiset sum $\sum \{\!\{ z \mid F_i(z) \}\!\}$, which can fail when
   a solution requires summands from two distinct disjuncts (e.g., $F_1(z) \equiv (z = 2 \lor z = 3)$
   with target sum $5$ and cardinality $2$; see `Papers.arxiv_2311_06582.fig1_single_dnf_disjunct_counterexample`).
   Proposition `prop:minimal` itself remains true as stated (`Papers.arxiv_2311_06582.liaCard_mem_NP`):
   the verifier checks each guessed generator directly against `F_i` (allowing generators from
   different DNF disjuncts), preserving polynomial witness size via `integer_caratheodory` and
   `papadimitriou_small_solution`.

## Module Structure

- `Papers/arxiv_2311_06582.lean`: Root export module.
- `Papers/arxiv_2311_06582/Papadimitriou.lean`: Conformal kernel decomposition, Carathéodory on
  rational subspaces, and Papadimitriou's small integer solution theorem.
- `Papers/arxiv_2311_06582/IntegerBounds.lean`: Integer Carathéodory theorem (Eisenbrand–Shmonin)
  and Pottier / Hilbert-basis polyhedron semilinear decomposition.
- `Papers/arxiv_2311_06582/Presburger.lean`: Quantifier-free LIA syntax, polynomial-time evaluation,
  semilinear normal form, star elimination, and polynomial-generator sum bounds.
- `Papers/arxiv_2311_06582/LIACard.lean`: NP membership of LIA with cardinality constraints and
  Figure 1 single-disjunct witness.
- `Papers/arxiv_2311_06582/ArrayTheory.lean`: Three-sorted array theory `T_A`, `SetExpr`,
  `GenPowerRelation`, `GenPowerCardInstance`, and soundness of `checkGenPowerCard`.
- `Papers/arxiv_2311_06582/GenPowerCard.lean`: Polynomial-time computability and completeness of
  `checkGenPowerCard`, establishing `genPowerCard_mem_NP`.
- `Papers/arxiv_2311_06582/CombinatoryArray.lean` & `CombinatoryArrayPolyTime.lean`: Combinatory
  Array Logic syntax, semantics, satisfiability-preserving translation `calToGenPowerCard`,
  polynomial-time reduction, and `calQF_mem_NP`.
- `Papers/arxiv_2311_06582/SumsDecision.lean`: `FinArraySum`, multiset elimination, Phase 1 and
  Phase 2 reductions, `GenPowerSumsInstance`, and verifier soundness/poly-time computability.
- `Papers/arxiv_2311_06582/SumsNP.lean`: Completeness and polynomial certificate bounds yielding
  `genPowerSums_mem_NP`.
- `Papers/arxiv_2311_06582/DiophantineMPCP.lean` & `HilbertTenth.lean`: Self-contained proof of
  undecidability of elementary Diophantine systems (`hilbert_tenth_undecidable`) via Lucas's theorem,
  `Turing.TM0.Universal.M₀'`, and `Cslib.PostCorrespondence.{OfTM0,Rewrite,Substitution}`.
- `Papers/arxiv_2311_06582/UndecidabilityEncoding.lean` & `Undecidability.lean`: `Primcodable`
  instances, computable binary encoding `encGenPowerSumsFree`, and Hilbert's 10th problem reduction
  establishing `genPowerSumsFree_undecidable` and `genPowerSumsFree_not_isDecidable`.
