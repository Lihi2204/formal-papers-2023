module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Akina Kuperus, Natasha
   Morrison, Ashna Wright, "Improved Bounds for Cross-Sperner Systems", arXiv:2302.02516,
   https://arxiv.org/abs/2302.02516, DOI: https://doi.org/10.37236/11860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02516.Defs
public import Papers.arxiv_2302_02516.Comparability
public import Papers.arxiv_2302_02516.PairBounds
public import Papers.arxiv_2302_02516.ProductLower
public import Papers.arxiv_2302_02516.ConjectureDisproof
public import Papers.arxiv_2302_02516.ProductUpper
public import Papers.arxiv_2302_02516.AntichainComp
public import Papers.arxiv_2302_02516.SumLower
public import Papers.arxiv_2302_02516.SumUpper

/-!
# Improved Bounds for Cross-Sperner Systems (`arXiv:2302.02516`)

Formalization of Natalie Behague, Akina Kuperus, Natasha Morrison, and Ashna Wright,
*"Improved Bounds for Cross-Sperner Systems"* (*The Electronic Journal of Combinatorics*,
DOI `https://doi.org/10.37236/11860`, 2024; source `sperner20230201.tex`, `arXiv:2302.02516`).

All definitions, intermediate lemmas, main theorems (`thm:compnum`, `thm:sumpair`, `thm:prodl`,
`thm:produ`, `thm:cleansum`), the disproof of the Gerbner–Lemons–Palmer–Patkós–Szécsi conjecture,
tightness witnesses, and counterexamples to three unguarded intermediate/boundary inequalities
(documented in `README.md#formalization-notes`) are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module structure

- `Papers.arxiv_2302_02516.Defs`: cross-Sperner systems (`IsCrossSperner`,
  `IsCrossSpernerPair`), extremal product $\pi(n, k)$ (`maxCrossSpernerProd`) and sum
  $\sigma(n, k)$ (`maxCrossSpernerSum`), comparability number $c(\mathcal{F})$ (`compNum`) and
  $c(n, m)$ (`minCompNum`), union splitting (`IsCrossSperner.union_split`), and attainment
  witnesses.
- `Papers.arxiv_2302_02516.Comparability`: convexity invariance (`compNum_convexHull`),
  Harris–Kleitman inequality (`harris_kleitman_upset_downset`), comparability lower bound
  `minCompNum_ge` (Theorem `thm:compnum`), and singleton comparability (`compNum_singleton`).
- `Papers.arxiv_2302_02516.PairBounds`: Seymour's inequality
  (`IsCrossSpernerPair.sqrt_card_add_sqrt_card_le`), pair product bound
  (`IsCrossSpernerPair.card_mul_card_le`), exact pair sum bound
  (`IsCrossSpernerPair.card_add_card_le`, Theorem `thm:sumpair`), tightness witnesses, and
  counterexamples/repairs for the Case 1 odd-$n$ and Case 2 $n = 2$ auxiliary inequalities in
  Theorem `thm:sumpair`.
- `Papers.arxiv_2302_02516.ProductLower`: colexicographic lower bound on $\pi(n, k)$
  (`maxCrossSpernerProd_ge_of_gt_mul_logb`), power-of-two refinement
  (`maxCrossSpernerProd_ge_of_pow_two`), asymptotic bound `maxCrossSpernerProd_ge_exp_eventually`
  (Theorem `thm:prodl`), and Example  (`crossSpernerExample63`).
- `Papers.arxiv_2302_02516.ConjectureDisproof`: parameter $\ell^*(k)$ (`glppEllStar`),
  GLPP antichain-extension lower bound (`maxCrossSpernerProd_ge_of_antichain`,
  `maxCrossSpernerProd_ge_glpp_lower`), central binomial bound (`choose_half_le_two_pow_div_sqrt`),
  explicit $(8, 4)$ counterexample (`glpp_counterexample_four_eight`, `not_glppConjecture`), and
  asymptotic exponential disproof (`maxCrossSpernerProd_exponentially_gt_glpp`).
- `Papers.arxiv_2302_02516.ProductUpper`: classical product bounds
  (`maxCrossSpernerProd_le_two_pow`, `maxCrossSpernerProd_le_pow_div`), Theorem `thm:produ`
  (`maxCrossSpernerProd_le_half_pow`), and even/odd specializations
  (`maxCrossSpernerProd_le_even`, `maxCrossSpernerProd_lt_odd`).
- `Papers.arxiv_2302_02516.AntichainComp`: exact comparability number `compNum_starAntichain`
  of the star-like antichain (`starAntichain`, Lemma `lem:antichain`).
- `Papers.arxiv_2302_02516.SumLower`: lower bound `maxCrossSpernerSum_ge_of_ge_sub_logb`
  (Lemma `lem:sumlower`), power-of-two corollaries (`maxCrossSpernerSum_ge_of_pow_two`,
  `maxCrossSpernerSum_ge_of_pow_two_clean`), and the $(n, k, a) = (1, 2, 1)$ counterexample
  (`erratum_sumlower_cor_n_one_counterexample`).
- `Papers.arxiv_2302_02516.SumUpper`: upper bound `maxCrossSpernerSum_le_sub_sqrt`
  (Lemma `lem:sumupper`) and combined bounds `maxCrossSpernerSum_bounds` (Theorem `thm:cleansum`).
-/

@[expose] public section

namespace Papers.arxiv_2302_02516

end Papers.arxiv_2302_02516
