module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anina Gruica, Benjamin Jany, and Alberto Ravagnani, "LRCs: Duality, LP Bounds, and Field Size",
arXiv:2309.03676 (v1), https://arxiv.org/abs/2309.03676. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2309_03676.Defs
public import Papers.arxiv_2309_03676.RefinedWeightDuality

/-!
# Applications and Linear Programming Bounds for Locally Recoverable Codes

This module formalizes Section 4 of Gruica, Jany, and Ravagnani,
*"LRCs: Duality, LP Bounds, and Field Size"* (`arXiv:2309.03676v1`), covering:

* Single-coordinate refined weight distributions $W_i^j(\mathcal{C}) := W_i^{\{j\}}(\mathcal{C})$
  (Notation 4.1) and their vanishing at weight $0$, weight $1$ in the dual of a non-degenerate
  code, and below the minimum Hamming distance.
* The lower bound $\sum_{i=0}^{r+\delta-1} W_i^j(\mathcal{C}^\perp) \ge q^{\delta-1} - q^{\delta-2}$
  for codes with coordinate or all-symbol $(r, \delta)$-locality when $\delta \ge 2$
  (Proposition 4.2).
* The binary $[5, 3]$ counterexample showing that the converse of Proposition 4.2 fails for
  $\delta = 3$ (Example 4.3).
* The necessary and sufficient dual-weight characterization of locality $r$ for non-degenerate
  linear codes via $\sum_{i=2}^{r+1} W_i^j(\mathcal{C}^\perp) \ge q - 1$ (Lemma 4.4).
* The single-element MacWilliams-type duality identity expressing $W_i^l(\mathcal{C})$ in terms of
  $W_j^s(\mathcal{C}^\perp)$ (Corollary 4.5).
* The double-counting identity $W_i(\mathcal{C}) = \sum_{j=1}^n W_i^j(\mathcal{C}) / i$
  (Lemma 4.7).
* The dual linear transform $a_{i, l}^\perp$ (Notation 4.8) and the Linear
  Programming bound $k \le n - \lceil \log_q(1 + \mu^*) \rceil$ for non-degenerate
  $(r, \delta)$-LRCs (Theorem 4.9).

## Main declarations

* `Papers.arxiv_2309_03676.coordWeightDist`, `Papers.arxiv_2309_03676.coordWeightDist_zero`,
  `Papers.arxiv_2309_03676.coordWeightDist_one_euclideanDual_of_isNondegenerate`: Notation 4.1.
* `Papers.arxiv_2309_03676.sum_Icc_coordWeightDist_euclideanDual_ge_of_hasCoordLocality`,
  `Papers.arxiv_2309_03676.sum_coordWeightDist_euclideanDual_ge_of_hasCoordLocality`,
  `Papers.arxiv_2309_03676.sum_Icc_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality`,
  `Papers.arxiv_2309_03676.sum_Icc_min_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality`,
  `Papers.arxiv_2309_03676.sum_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality`:
  Proposition 4.2.
* `Papers.arxiv_2309_03676.example43GeneratorMatrix`,
  `Papers.arxiv_2309_03676.example43ParityMatrix`, `Papers.arxiv_2309_03676.example43Code`,
  `Papers.arxiv_2309_03676.euclideanDual_example43Code`,
  `Papers.arxiv_2309_03676.sum_coordWeightDist_euclideanDual_example43Code`,
  `Papers.arxiv_2309_03676.not_hasCoordLocality_example43Code_zero`,
  `Papers.arxiv_2309_03676.isNondegenerate_example43Code`,
  `Papers.arxiv_2309_03676.not_isTrivialCode_example43Code`,
  `Papers.arxiv_2309_03676.not_hasAllSymbolLocality_example43Code`: Example 4.3 counterexample.
* `Papers.arxiv_2309_03676.hasLocality_iff_sum_coordWeightDist_euclideanDual`: Lemma 4.4.
* `Papers.arxiv_2309_03676.singletonDualCoeff`,
  `Papers.arxiv_2309_03676.coordWeightDist_eq_sum_singletonDualCoeff`,
  `Papers.arxiv_2309_03676.coordWeightDist_macWilliams_singleton`: Corollary 4.5.
* `Papers.arxiv_2309_03676.mul_weightDistribution_eq_sum_coordWeightDist`,
  `Papers.arxiv_2309_03676.weightDistribution_eq_sum_coordWeightDist_div`: Lemma 4.7.
* `Papers.arxiv_2309_03676.lpDualTransform`,
  `Papers.arxiv_2309_03676.lpDualTransform_coordWeightDist_euclideanDual`,
  `Papers.arxiv_2309_03676.lpObjective`, `Papers.arxiv_2309_03676.IsLPFeasible`,
  `Papers.arxiv_2309_03676.isLPFeasible_iff_literal_of_le`,
  `Papers.arxiv_2309_03676.isLPFeasible_coordWeightDist_euclideanDual`,
  `Papers.arxiv_2309_03676.lpObjective_coordWeightDist_euclideanDual`,
  `Papers.arxiv_2309_03676.finrank_le_lp_bound_of_forall_isLPFeasible`,
  `Papers.arxiv_2309_03676.lpOptimalValue`, `Papers.arxiv_2309_03676.finrank_le_lp_bound`,
  `Papers.arxiv_2309_03676.finrank_le_lp_bound_dualMinDist`,
  `Papers.arxiv_2309_03676.finrank_le_lp_bound_of_isNondegenerate`,
  `Papers.arxiv_2309_03676.lp_bound_nonvacuous_simplexCode`,
  `Papers.arxiv_2309_03676.parityCode3_counterexample_lp_bound_delta_one`:
  Notation 4.8 and Theorem 4.9.

## Source correspondence

* `GJR.tex`, Section 4 (lines 670–806):
  * Notation 4.1 (lines 682–684): `coordWeightDist`.
  * Proposition 4.2 (lines 693–703):
    `sum_coordWeightDist_euclideanDual_ge_of_hasCoordLocality`,
    `sum_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality`,
    `sum_Icc_min_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality`.
  * Example 4.3 (lines 707–714): `example43GeneratorMatrix`, `example43ParityMatrix`,
    `example43Code`, `euclideanDual_example43Code`,
    `sum_coordWeightDist_euclideanDual_example43Code`,
    `not_hasCoordLocality_example43Code_zero`, `isNondegenerate_example43Code`,
    `not_isTrivialCode_example43Code`, `not_hasAllSymbolLocality_example43Code`.
  * Lemma 4.4 (lines 718–720):
    `hasLocality_iff_sum_coordWeightDist_euclideanDual`.
  * Corollary 4.5 (lines 725–743): `singletonDualCoeff`,
    `coordWeightDist_eq_sum_singletonDualCoeff`, `coordWeightDist_macWilliams_singleton`.
  * Lemma 4.7 (lines 756–759):
    `mul_weightDistribution_eq_sum_coordWeightDist`,
    `weightDistribution_eq_sum_coordWeightDist_div`.
  * Notation 4.8 (lines 764–770): `lpDualTransform`.
  * Theorem 4.9 (lines 776–795): `lpObjective`, `IsLPFeasible`,
    `isLPFeasible_iff_literal_of_le`, `isLPFeasible_coordWeightDist_euclideanDual`,
    `lpObjective_coordWeightDist_euclideanDual`, `finrank_le_lp_bound_of_forall_isLPFeasible`,
    `lpOptimalValue`, `finrank_le_lp_bound`, `finrank_le_lp_bound_dualMinDist`,
    `finrank_le_lp_bound_of_isNondegenerate`, `lp_bound_nonvacuous_simplexCode`,
    `parityCode3_counterexample_lp_bound_delta_one`.

## Formalization Notes

* In Notation 4.8 (`GJR.tex:765`) and Theorem 4.9 (`GJR.tex:781,787`), the linear program indexes
  variables $a_{ij}$ over $1 \le i \le n + 1$ and $1 \le j \le n$, while the objective, dual
  transform $a_{il}^\perp$, and constraints (i)–(iii) only constrain $1 \le i \le n$, and
  constraint (iv) sums up to $r + \delta - 1$. Whenever $r + \delta - 1 > n$, any unguarded
  variable $a_{ij}$ with $i > n$ would be unconstrained by (i)–(iii) and absent from the
  objective, allowing constraint (iv) to be satisfied without affecting the objective. Since
  $W_i^j(\mathcal{C}^\perp) = 0$ for $i > n$, `IsLPFeasible` truncates constraint (iv) to
  `Finset.Icc 1 (min (r + δ - 1) (Fintype.card ι))` (which agrees literally with
  `Finset.Icc 1 (r + δ - 1)` whenever $r + \delta - 1 \le n$, `isLPFeasible_iff_literal_of_le`).
  Moreover, Theorem 4.9 invokes Proposition 4.2 (line 694) in its proof (line 794), which requires
  `2 ≤ δ` (at `δ = 1`, constraint (iv) contradicts constraint (v), witnessed by
  `parityCode3_counterexample_lp_bound_delta_one`), and `finrank_le_lp_bound_dualMinDist` /
  `finrank_le_lp_bound_of_isNondegenerate` use `[Nonempty ι]` (standing $n \ge 2$, line 265) to
  exclude the degenerate empty-index code $\top$.
* In Corollary 4.5 (`GJR.tex:727–742`), the term
  $\binom{n - 1 - j}{t - 1}$ is $0$ at $j = n, t = 1$, so `singletonDualCoeff` and
  `coordWeightDist_macWilliams_singleton` guard $\binom{n - 1 - j}{t - 1}$ with $j + 1 \le n$ and
  $\binom{n - j}{t - 1}$ with $j \le n$ against natural-number subtraction underflow, and make the
  standing non-trivial code convention (`C ≠ ⊤`, line 274) explicit.
-/

public section

open TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)
open scoped Matrix

namespace Papers.arxiv_2309_03676

/-! ### 1. Single-Coordinate Refined Weight Distribution (Notation 4.1, lines 682–684) -/

section CoordWeightDist

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Notation 4.1 (lines 682–684)**: $W_i^j(\mathcal{C}) := W_i^{\{j\}}(\mathcal{C})$ is the
number of codewords in $\mathcal{C}$ of Hamming weight $i$ whose support contains $j$. -/
noncomputable def coordWeightDist (C : LinearCode F ι) (j : ι) (i : ℕ) : ℕ :=
  refinedWeightDist C {j} i

/-- Definitional expansion of `coordWeightDist`. -/
theorem coordWeightDist_def (C : LinearCode F ι) (j : ι) (i : ℕ) :
    coordWeightDist C j i = refinedWeightDist C {j} i := by rfl

/-- At weight $0$, $W_0^j(\mathcal{C}) = 0$ for every coordinate $j$. -/
@[simp, grind =]
theorem coordWeightDist_zero (C : LinearCode F ι) (j : ι) : coordWeightDist C j 0 = 0 :=
  refinedWeightDist_zero_of_nonempty C (Finset.singleton_nonempty j)

/-- Whenever $i > n$, $W_i^j(\mathcal{C}) = 0$. -/
@[simp]
theorem coordWeightDist_eq_zero_of_card_lt (C : LinearCode F ι) (j : ι) {i : ℕ}
    (hi : Fintype.card ι < i) : coordWeightDist C j i = 0 :=
  refinedWeightDist_eq_zero_of_card_lt C {j} hi

/-- For $1 \le i < d(\mathcal{C})$, $W_i^j(\mathcal{C}) = 0$. -/
theorem coordWeightDist_eq_zero_of_lt_hammingMinDist (C : LinearCode F ι) (j : ι) {i : ℕ}
    (hi0 : 1 ≤ i) (hilt : i < (C : Set (ι → F)).hammingMinDist) : coordWeightDist C j i = 0 :=
  refinedWeightDist_eq_zero_of_lt_hammingMinDist C {j} hi0 hilt

/-- If $\mathcal{C}$ is non-degenerate, then $W_1^j(\mathcal{C}^\perp) = 0$ for every $j$. -/
theorem coordWeightDist_one_euclideanDual_of_isNondegenerate {C : LinearCode F ι}
    (hC : IsNondegenerate C) (j : ι) : coordWeightDist (Submodule.euclideanDual C) j 1 = 0 := by
  rw [coordWeightDist_def, refinedWeightDist_def, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  exact fun x hx ↦ hammingNorm_ne_one_of_mem_euclideanDual hC x (mem_refinedWeightFinset.mp hx).1
    (mem_refinedWeightFinset.mp hx).2.1

end CoordWeightDist

/-! ### 2. Dual Weight Lower Bound for `(r, δ)`-LRCs (Proposition 4.2) -/

section DualWeightLowerBound

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Proposition 4.2 (`Icc` form for coordinate locality)**: if
$\delta \ge 2$ and coordinate $j$ of $\mathcal{C} \le \mathbb{F}_q^n$ has $(r, \delta)$-locality,
then $\sum_{i=1}^{r + \delta - 1} W_i^j(\mathcal{C}^\perp) \ge q^{\delta - 1} - q^{\delta - 2}$. -/
theorem sum_Icc_coordWeightDist_euclideanDual_ge_of_hasCoordLocality {C : LinearCode F ι}
    {j : ι} {r δ : ℕ} (hδ : 2 ≤ δ) (hloc : HasCoordLocality C j r δ) :
    Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) ≤
      ∑ i ∈ Finset.Icc 1 (r + δ - 1), coordWeightDist (Submodule.euclideanDual C) j i := by
  classical
  obtain ⟨S, hjS, hScard, hdist⟩ := hasCoordLocality_iff.mp hloc
  let V : LinearCode F ι := localParitySubcode C (S : Set ι)
  have hdimV : δ - 1 ≤ Module.finrank F V :=
    sub_one_le_finrank_localParitySubcode (by omega : 1 ≤ δ) hdist
  have hj_supp : j ∈ subcodeSupport V :=
    (subcodeSupport_localParitySubcode_eq hδ hdist).symm ▸ Finset.mem_coe.mpr hjS
  obtain ⟨v₀, hv₀V, hv₀j⟩ := mem_subcodeSupport.mp hj_supp
  let φ : V →ₗ[F] F := (LinearMap.proj j).comp V.subtype
  have hrange_pos : 1 ≤ Module.finrank F (LinearMap.range φ) := by
    have hne : LinearMap.range φ ≠ ⊥ := fun hbot ↦
      hv₀j ((Submodule.mem_bot F).mp (hbot ▸ LinearMap.mem_range_self φ ⟨v₀, hv₀V⟩))
    have _ : Nontrivial (LinearMap.range φ) := Submodule.nontrivial_iff_ne_bot.mpr hne
    exact Module.finrank_pos
  have hrange_le : Module.finrank F (LinearMap.range φ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hker_dim : Module.finrank F (LinearMap.ker φ) = Module.finrank F V - 1 := by omega
  have hcardV : Fintype.card V = Fintype.card F ^ Module.finrank F V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := F),
      Module.natCard_eq_pow_finrank (K := F)]
  have hcardKer : Fintype.card (LinearMap.ker φ) = Fintype.card F ^ (Module.finrank F V - 1) := by
    rw [← hker_dim, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := F),
      Module.natCard_eq_pow_finrank (K := F)]
  let U : Finset V := Finset.univ.filter fun v : V ↦ (v : ι → F) j ≠ 0
  have hU_add : U.card + (Finset.univ.filter fun v : V ↦ ¬ (v : ι → F) j ≠ 0).card =
      Fintype.card V := by rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hker_filter : (Finset.univ.filter fun v : V ↦ ¬ (v : ι → F) j ≠ 0).card =
      Fintype.card (LinearMap.ker φ) := by
    rw [Fintype.card_subtype]; congr 1; ext v; simp [φ, LinearMap.mem_ker]
  have hU_card : U.card =
      Fintype.card F ^ Module.finrank F V - Fintype.card F ^ (Module.finrank F V - 1) := by
    rw [hker_filter, hcardV, hcardKer] at hU_add; omega
  have hpow_ge : Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) ≤ U.card := by
    rw [hU_card]
    have h1 : δ - 1 = (δ - 2) + 1 := by omega
    have h2 : Module.finrank F V = (Module.finrank F V - 1) + 1 := by omega
    have hfact1 : Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) =
        Fintype.card F ^ (δ - 2) * (Fintype.card F - 1) := by rw [h1, pow_succ, Nat.mul_sub_one]
    have hfact2 : Fintype.card F ^ Module.finrank F V -
        Fintype.card F ^ (Module.finrank F V - 1) =
        Fintype.card F ^ (Module.finrank F V - 1) * (Fintype.card F - 1) := by
      nth_rw 1 [h2]; rw [pow_succ, Nat.mul_sub_one]
    rw [hfact1, hfact2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos (by omega))
  let W : Finset (ι → F) := (Finset.Icc 1 (r + δ - 1)).biUnion fun i ↦
    refinedWeightFinset (Submodule.euclideanDual C) {j} i
  have hmap_sub : U.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ W := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨v, hvU, rfl⟩
    have hj_v : j ∈ wordSupport (v : ι → F) := mem_wordSupport.mpr (Finset.mem_filter.mp hvU).2
    rcases mem_localParitySubcode.mp v.2 with ⟨hv_dual, hv_out⟩
    have hsupp_sub : wordSupport (v : ι → F) ⊆ S := fun k hk ↦ by
      by_contra hkS; exact (mem_wordSupport.mp hk) (hv_out k hkS)
    have hwt_pos : 1 ≤ hammingNorm (v : ι → F) := by
      rw [← card_wordSupport]; exact Finset.card_pos.mpr ⟨j, hj_v⟩
    have hwt_le : hammingNorm (v : ι → F) ≤ r + δ - 1 := by
      rw [← card_wordSupport]; exact (Finset.card_le_card hsupp_sub).trans hScard
    exact Finset.mem_biUnion.mpr ⟨hammingNorm (v : ι → F),
      Finset.mem_Icc.mpr ⟨hwt_pos, hwt_le⟩,
      mem_refinedWeightFinset.mpr ⟨hv_dual, rfl, Finset.singleton_subset_iff.mpr hj_v⟩⟩
  have hdisj : ((Finset.Icc 1 (r + δ - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i ↦ refinedWeightFinset (Submodule.euclideanDual C) {j} i) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    exact fun _ hx₁ hx₂ ↦ hne ((mem_refinedWeightFinset.mp hx₁).2.1.symm.trans
      (mem_refinedWeightFinset.mp hx₂).2.1)
  have hW_card : W.card =
      ∑ i ∈ Finset.Icc 1 (r + δ - 1), coordWeightDist (Submodule.euclideanDual C) j i := by
    dsimp only [W]
    rw [Finset.card_biUnion hdisj]
    simp_rw [← refinedWeightDist_def, ← coordWeightDist_def]
  exact hpow_ge.trans ((Finset.card_map _).symm.le.trans
    ((Finset.card_le_card hmap_sub).trans hW_card.le))

/-- **Proposition 4.2 (coordinate locality form)**: if $\delta \ge 2$ and
coordinate $j$ of $\mathcal{C} \le \mathbb{F}_q^n$ has $(r, \delta)$-locality, then
$\sum_{i=0}^{r + \delta - 1} W_i^j(\mathcal{C}^\perp) \ge q^{\delta - 1} - q^{\delta - 2}$. -/
theorem sum_coordWeightDist_euclideanDual_ge_of_hasCoordLocality {C : LinearCode F ι}
    {j : ι} {r δ : ℕ} (hδ : 2 ≤ δ) (hloc : HasCoordLocality C j r δ) :
    Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) ≤
      ∑ i ∈ Finset.range (r + δ), coordWeightDist (Submodule.euclideanDual C) j i := by
  refine (sum_Icc_coordWeightDist_euclideanDual_ge_of_hasCoordLocality hδ hloc).trans
    (Finset.sum_le_sum_of_subset fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega

/-- **Proposition 4.2 (`Icc` form for all-symbol locality)**: if
$\delta \ge 2$ and $\mathcal{C} \le \mathbb{F}_q^n$ is an $(r, \delta)$-LRC, then for every
$j \in \iota$,
$\sum_{i=1}^{r + \delta - 1} W_i^j(\mathcal{C}^\perp) \ge q^{\delta - 1} - q^{\delta - 2}$. -/
theorem sum_Icc_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality {C : LinearCode F ι}
    {r δ : ℕ} (hδ : 2 ≤ δ) (hloc : HasAllSymbolLocality C r δ) (j : ι) :
    Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) ≤
      ∑ i ∈ Finset.Icc 1 (r + δ - 1), coordWeightDist (Submodule.euclideanDual C) j i :=
  sum_Icc_coordWeightDist_euclideanDual_ge_of_hasCoordLocality hδ
    (hasAllSymbolLocality_iff.mp hloc j)

/-- **Proposition 4.2 (`min`-truncated `Icc` form for all-symbol
locality)**: since $W_i^j(\mathcal{C}^\perp) = 0$ for all $i > n$, the lower bound also holds
over `Finset.Icc 1 (min (r + δ - 1) (Fintype.card ι))`. -/
theorem sum_Icc_min_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality {C : LinearCode F ι}
    {r δ : ℕ} (hδ : 2 ≤ δ) (hloc : HasAllSymbolLocality C r δ) (j : ι) :
    Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) ≤
      ∑ i ∈ Finset.Icc 1 (min (r + δ - 1) (Fintype.card ι)),
        coordWeightDist (Submodule.euclideanDual C) j i := by
  have hsub : Finset.Icc 1 (min (r + δ - 1) (Fintype.card ι)) ⊆ Finset.Icc 1 (r + δ - 1) :=
    Finset.Icc_subset_Icc_right (Nat.min_le_left _ _)
  have heq :
      ∑ i ∈ Finset.Icc 1 (min (r + δ - 1) (Fintype.card ι)),
        coordWeightDist (Submodule.euclideanDual C) j i =
      ∑ i ∈ Finset.Icc 1 (r + δ - 1), coordWeightDist (Submodule.euclideanDual C) j i := by
    refine Finset.sum_subset hsub fun i hi hnot ↦ ?_
    rw [Finset.mem_Icc] at hi hnot
    exact coordWeightDist_eq_zero_of_card_lt _ j (by omega)
  rw [heq]
  exact sum_Icc_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality hδ hloc j

/-- **Proposition 4.2**: if $\delta \ge 2$ and
$\mathcal{C} \le \mathbb{F}_q^n$ is an $(r, \delta)$-LRC, then for every $j \in \iota$,
$\sum_{i=0}^{r + \delta - 1} W_i^j(\mathcal{C}^\perp) \ge q^{\delta - 1} - q^{\delta - 2}$. -/
theorem sum_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality {C : LinearCode F ι}
    {r δ : ℕ} (hδ : 2 ≤ δ) (hloc : HasAllSymbolLocality C r δ) (j : ι) :
    Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) ≤
      ∑ i ∈ Finset.range (r + δ), coordWeightDist (Submodule.euclideanDual C) j i :=
  sum_coordWeightDist_euclideanDual_ge_of_hasCoordLocality hδ
    (hasAllSymbolLocality_iff.mp hloc j)

omit [Fintype F] [Fintype ι] in
/-- On a nonempty coordinate set, any linear code with all-symbol $(r, \delta)$-locality for
$\delta \ge 2$ is a proper subcode ($\mathcal{C} \ne \top$). -/
theorem ne_top_of_hasAllSymbolLocality [Finite F] [Finite ι] [Nonempty ι] {C : LinearCode F ι}
    {r δ : ℕ} (hδ : 2 ≤ δ) (hloc : HasAllSymbolLocality C r δ) : C ≠ ⊤ := by
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite ι
  intro htop
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hge := sum_Icc_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality hδ hloc j
  have hsum0 : ∑ i ∈ Finset.Icc 1 (r + δ - 1),
      coordWeightDist (Submodule.euclideanDual C) j i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [htop, Submodule.euclideanDual_top_eq_bot, coordWeightDist_def, refinedWeightDist_def,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hx0, hwt, _⟩ := mem_refinedWeightFinset.mp hx
      rw [(Submodule.mem_bot F).mp hx0, hammingNorm_zero] at hwt; omega
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hlt : Fintype.card F ^ (δ - 2) < Fintype.card F ^ (δ - 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end DualWeightLowerBound

/-! ### 3. Counterexample to the Converse of Proposition 4.2 for `δ = 3` (Example 4.3) -/

section Example43

/-- The $3 \times 5$ binary generator matrix $G$ of Example 4.3 (lines 708–710). -/
def example43GeneratorMatrix : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![0, 0, 0, 1, 1]]

/-- Definitional expansion of `example43GeneratorMatrix`. -/
theorem example43GeneratorMatrix_def :
    example43GeneratorMatrix =
      Matrix.of ![![1, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![0, 0, 0, 1, 1]] := by rfl

/-- The $2 \times 5$ binary parity-check matrix $H$ of Example 4.3 (lines 708–710). -/
def example43ParityMatrix : Matrix (Fin 2) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0, 0], ![1, 0, 0, 1, 1]]

/-- Definitional expansion of `example43ParityMatrix`. -/
theorem example43ParityMatrix_def :
    example43ParityMatrix = Matrix.of ![![1, 1, 1, 0, 0], ![1, 0, 0, 1, 1]] := by rfl

/-- The binary $[5, 3]$ linear code $\mathcal{C} = \{x G : x \in \mathbb{F}_2^3\}$ (line 711). -/
noncomputable def example43Code : LinearCode (ZMod 2) (Fin 5) :=
  example43GeneratorMatrix.generatedBy

/-- Definitional expansion of `example43Code`. -/
theorem example43Code_def : example43Code = example43GeneratorMatrix.generatedBy := by rfl

/-- The Euclidean dual $\mathcal{C}^\perp$ of `example43Code` is generated by
`example43ParityMatrix` (Example 4.3, line 711). -/
theorem euclideanDual_example43Code :
    Submodule.euclideanDual example43Code = example43ParityMatrix.generatedBy := by
  ext x
  rw [Submodule.mem_euclideanDual, example43Code_def]
  simp only [Matrix.mem_generatedBy_iff, forall_exists_index, forall_apply_eq_imp_iff]
  revert x; decide

/-- For every coordinate $j \in \mathrm{Fin}\ 5$, $\sum_{i=0}^4 W_i^j(\mathcal{C}^\perp) = 2$
(Example 4.3, line 712). -/
theorem sum_coordWeightDist_euclideanDual_example43Code :
    ∀ j : Fin 5,
      ∑ i ∈ Finset.range 5, coordWeightDist (Submodule.euclideanDual example43Code) j i = 2 := by
  have hmem : ∀ x : Fin 5 → ZMod 2,
      x ∈ Submodule.euclideanDual example43Code ↔
        ∃ v : Fin 2 → ZMod 2, v ᵥ* example43ParityMatrix = x := fun x ↦ by
    rw [euclideanDual_example43Code, Matrix.mem_generatedBy_iff]
  have hcw : ∀ (j : Fin 5) (i : ℕ),
      coordWeightDist (Submodule.euclideanDual example43Code) j i =
        (Finset.univ.filter fun x : Fin 5 → ZMod 2 ↦
          (∃ v : Fin 2 → ZMod 2, v ᵥ* example43ParityMatrix = x) ∧
            hammingNorm x = i ∧ j ∈ wordSupport x).card := fun j i ↦ by
    rw [coordWeightDist_def, refinedWeightDist_def]
    congr 1; ext x; simp [mem_refinedWeightFinset, hmem x]
  simp_rw [hcw]; decide

/-- Coordinate $0 \in \mathrm{Fin}\ 5$ of `example43Code` does not have $(2, 3)$-locality
(Example 4.3, line 713). -/
theorem not_hasCoordLocality_example43Code_zero : ¬ HasCoordLocality example43Code 0 2 3 := by
  rw [hasCoordLocality_iff]
  rintro ⟨S, h0S, hScard, hdist⟩
  have hex : ∀ S : Finset (Fin 5), 0 ∈ S → S.card ≤ 4 →
      ∃ u : Fin 3 → ZMod 2,
        (∃ j ∈ S, (u ᵥ* example43GeneratorMatrix) j ≠ 0) ∧
          (S.filter fun j ↦ (u ᵥ* example43GeneratorMatrix) j ≠ 0).card ≤ 2 := by decide
  obtain ⟨u, ⟨j, hjS, hne⟩, hwt_le⟩ := hex S h0S hScard
  let x : Fin 5 → ZMod 2 := u ᵥ* example43GeneratorMatrix
  have hxC : x ∈ example43Code := by
    rw [example43Code_def, Matrix.mem_generatedBy_iff]; exact ⟨u, rfl⟩
  let y : ↥(S : Set (Fin 5)) → ZMod 2 := (S : Set (Fin 5)).domRestrict x
  have hy_mem : y ∈ puncture example43Code (S : Set (Fin 5)) :=
    mem_puncture.mpr ⟨x, hxC, fun _ ↦ rfl⟩
  have hy_ne : y ≠ 0 := fun h0 ↦ hne (congrFun h0 ⟨j, hjS⟩)
  have hmin : 3 ≤ hammingNorm y := hdist.trans
    (Set.hammingMinDist_le_hammingNorm (puncture example43Code (S : Set (Fin 5))).zero_mem
      hy_mem hy_ne)
  have hnorm_eq : hammingNorm y = (S.filter fun k ↦ x k ≠ 0).card := by
    rw [← card_wordSupport]
    refine Finset.card_bij (fun k _ ↦ k.1)
      (fun k hk ↦ by
        have hyk : y k ≠ 0 := mem_wordSupport.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp k.2, hyk⟩)
      (fun _ _ _ _ hEq ↦ Subtype.ext hEq) fun k hk ↦ ?_
    rcases Finset.mem_filter.mp hk with ⟨hkS, hxk⟩
    have hyk : y ⟨k, hkS⟩ ≠ 0 := hxk
    exact ⟨⟨k, hkS⟩, mem_wordSupport.mpr hyk, rfl⟩
  change (S.filter fun k ↦ x k ≠ 0).card ≤ 2 at hwt_le; omega

/-- `example43Code` is non-degenerate. -/
theorem isNondegenerate_example43Code : IsNondegenerate example43Code := by
  rw [isNondegenerate_iff]
  intro i
  simp only [example43Code_def, Matrix.mem_generatedBy_iff, exists_exists_eq_and]
  revert i; decide

/-- `example43Code` is non-trivial (`example43Code ≠ ⊥` and `example43Code ≠ ⊤`). -/
theorem not_isTrivialCode_example43Code : ¬ IsTrivialCode example43Code := by
  rw [not_isTrivialCode_iff]
  constructor
  · intro hbot
    obtain ⟨x, hx, hxi⟩ := isNondegenerate_iff.mp isNondegenerate_example43Code 0
    rw [hbot, Submodule.mem_bot] at hx
    exact hxi (congrFun hx 0)
  · intro htop
    have h1 : (fun i : Fin 5 ↦ if i = 0 then (1 : ZMod 2) else 0) ∈ example43Code :=
      htop ▸ Submodule.mem_top
    rw [example43Code_def, Matrix.mem_generatedBy_iff] at h1
    revert h1; decide

/-- `example43Code` is not a $(2, 3)$-LRC (Example 4.3, lines 705–714). -/
theorem not_hasAllSymbolLocality_example43Code : ¬ HasAllSymbolLocality example43Code 2 3 :=
  fun h ↦ not_hasCoordLocality_example43Code_zero (hasAllSymbolLocality_iff.mp h 0)

end Example43

/-! ### 4. Dual-Weight Characterization of Locality (Lemma 4.4) -/

section LocalityCharacterization

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Lemma 4.4**: a non-degenerate linear code
$\mathcal{C} \le \mathbb{F}_q^n$ has locality $r$ if and only if
$\sum_{i=2}^{r+1} W_i^j(\mathcal{C}^\perp) \ge q - 1$ for every coordinate $j \in \iota$. -/
theorem hasLocality_iff_sum_coordWeightDist_euclideanDual {C : LinearCode F ι}
    (hC : IsNondegenerate C) (r : ℕ) :
    HasLocality (C : Set (ι → F)) r ↔
      ∀ j : ι, Fintype.card F - 1 ≤
        ∑ i ∈ Finset.Icc 2 (r + 1), coordWeightDist (Submodule.euclideanDual C) j i := by
  constructor
  · intro hloc j
    have hall : HasAllSymbolLocality C r 2 :=
      (hasAllSymbolLocality_two_iff_hasLocality hC r).mpr hloc
    have hge :=
      sum_Icc_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality (by decide : 2 ≤ 2) hall j
    have hpow : Fintype.card F ^ (2 - 1) - Fintype.card F ^ (2 - 2) = Fintype.card F - 1 := by simp
    have hrange_eq : r + 2 - 1 = r + 1 := by omega
    rw [hpow, hrange_eq] at hge
    have hsplit : ∑ i ∈ Finset.Icc 1 (r + 1), coordWeightDist (Submodule.euclideanDual C) j i =
        ∑ i ∈ Finset.Icc 2 (r + 1), coordWeightDist (Submodule.euclideanDual C) j i := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (by decide : 1 ≤ 2)) ?_).symm
      intro i hi hnot; rw [Finset.mem_Icc] at hi hnot; obtain rfl : i = 1 := by omega
      exact coordWeightDist_one_euclideanDual_of_isNondegenerate hC j
    rwa [hsplit] at hge
  · intro hsum
    rw [hasLocality_iff_exists_dual_support]
    intro j
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hpos : 0 < ∑ i ∈ Finset.Icc 2 (r + 1), coordWeightDist (Submodule.euclideanDual C) j i :=
      lt_of_lt_of_le (by omega : 0 < Fintype.card F - 1) (hsum j)
    obtain ⟨i, hi_mem, hi_pos⟩ : ∃ i ∈ Finset.Icc 2 (r + 1),
        0 < coordWeightDist (Submodule.euclideanDual C) j i := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ i ∈ Finset.Icc 2 (r + 1), coordWeightDist (Submodule.euclideanDual C) j i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hnone i hi)
      omega
    rw [coordWeightDist_def, refinedWeightDist_def, Finset.card_pos] at hi_pos
    obtain ⟨x, hx⟩ := hi_pos
    rcases mem_refinedWeightFinset.mp hx with ⟨hx_dual, hwt, hjx⟩
    exact ⟨x, hx_dual, Finset.singleton_subset_iff.mp hjx, hwt ▸ (Finset.mem_Icc.mp hi_mem).2⟩

end LocalityCharacterization

/-! ### 5. Single-Element MacWilliams Identity (Corollary 4.5) -/

section SingleElementMacWilliams

/-- Kernel coefficient in Corollary 4.5 (lines 727–729) and Notation 4.8 (lines 767–769),
guarded against `ℕ`-subtraction underflow when $j \ge n$. -/
noncomputable def singletonDualCoeff (q : ℝ) (n j t : ℕ) (same : Bool) : ℝ :=
  let c1 : ℝ := if j + 1 ≤ n then ((n - 1 - j).choose (t - 1) : ℝ) else 0
  let c0 : ℝ := if j ≤ n then ((n - j).choose (t - 1) : ℝ) else 0
  if same then
    ((1 - (j : ℝ)) / (j : ℝ)) * c1 - (q - 1)⁻¹ * c0
  else
    (1 / (j : ℝ)) * c1

/-- Definitional expansion of `singletonDualCoeff`. -/
theorem singletonDualCoeff_def (q : ℝ) (n j t : ℕ) (same : Bool) :
    singletonDualCoeff q n j t same =
      let c1 : ℝ := if j + 1 ≤ n then ((n - 1 - j).choose (t - 1) : ℝ) else 0
      let c0 : ℝ := if j ≤ n then ((n - j).choose (t - 1) : ℝ) else 0
      if same then
        ((1 - (j : ℝ)) / (j : ℝ)) * c1 - (q - 1)⁻¹ * c0
      else
        (1 / (j : ℝ)) * c1 := by rfl

/-- `singletonDualCoeff` equals the Kronecker-delta exponent product in Corollary 4.5
(lines 727–729) and Notation 4.8 (lines 768–769). -/
theorem singletonDualCoeff_eq_kronecker_pow {ι : Type*} [DecidableEq ι]
    (q : ℝ) (n j t : ℕ) (l s : ι) :
    singletonDualCoeff q n j t (decide (l = s)) =
      let c1 : ℝ := if j + 1 ≤ n then ((n - 1 - j).choose (t - 1) : ℝ) else 0
      let c0 : ℝ := if j ≤ n then ((n - j).choose (t - 1) : ℝ) else 0
      ((1 / (j : ℝ)) * c1) ^ (1 - if l = s then 1 else 0) *
        ((((1 - (j : ℝ)) / (j : ℝ)) * c1 - (q - 1)⁻¹ * c0)) ^
          (if l = s then 1 else 0) := by
  by_cases hls : l = s <;> simp [singletonDualCoeff, hls]

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι]

omit [Fintype ι] in
/-- Evaluation of the inner powerset sum in Corollary 4.5 (Equation (4.1),
lines 737–742) for singleton subsets $S = \{l\}$ and $T = \{s\}$. -/
private lemma sum_powerset_singleton_inter_eq (q : ℝ) {n j t : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (l s : ι) :
    (∑ D ∈ ({l} ∩ ({s} : Finset ι)).powerset, ∑ B ∈ D.powerset,
        (-1 : ℝ) ^ D.card * (q - 1) ^ (-(B.card : ℤ)) *
          (if j ≤ n - 1 + B.card then ((n - 1 + B.card - j).choose (t - 1) : ℝ) else 0) *
          (((j - D.card).choose (1 - D.card) : ℝ)⁻¹)) =
      singletonDualCoeff q n j t (decide (l = s)) := by
  have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle_iff : j ≤ n - 1 ↔ j + 1 ≤ n := by omega
  by_cases hls : l = s
  · subst hls
    have hpow : ({l} : Finset ι).powerset = {∅, {l}} := by
      ext D; simp [Finset.subset_singleton_iff]
    have hne : (∅ : Finset ι) ≠ {l} := Finset.empty_ne_singleton l
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [Finset.inter_self, hpow, Finset.sum_pair hne]
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul, add_zero, tsub_zero, Nat.choose_one_right,
      hpow, Finset.sum_pair hne, Finset.card_singleton, pow_one, Nat.cast_one, zpow_neg_one,
      hn1, Nat.sub_self, Nat.choose_zero_right, inv_one, mul_one, singletonDualCoeff,
      decide_true, ↓reduceIte, hle_iff]
    set c1 : ℝ := if j + 1 ≤ n then ((n - 1 - j).choose (t - 1) : ℝ) else 0
    have hfrac : ((j : ℝ)⁻¹ - 1) = (1 - (j : ℝ)) / (j : ℝ) := by
      rw [sub_div, div_self hjR, one_div]
    linarith [congrArg (· * c1) hfrac]
  · have hinter : ({l} ∩ ({s} : Finset ι)) = ∅ :=
      Finset.singleton_inter_of_notMem (Finset.notMem_singleton.mpr hls)
    rw [hinter, Finset.powerset_empty, Finset.sum_singleton, Finset.powerset_empty,
      Finset.sum_singleton]
    simp only [Finset.card_empty, pow_zero, CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul,
      add_zero, tsub_zero, Nat.choose_one_right, singletonDualCoeff, decide_eq_true_eq,
      hls, ↓reduceIte, one_div, hle_iff]
    ring

/-- **Corollary 4.5 (`singletonDualCoeff` form)**: for any proper
linear code $\mathcal{C} \le \mathbb{F}_q^n$ ($\mathcal{C} \ne \mathbb{F}_q^n$), coordinate
$l \in \iota$, and $1 \le i \le n$, $W_i^l(\mathcal{C})$ is expressed in terms of
$W_j^s(\mathcal{C}^\perp)$ via `singletonDualCoeff`. -/
theorem coordWeightDist_eq_sum_singletonDualCoeff (C : LinearCode F ι) (l : ι) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ Fintype.card ι) (hC : C ≠ ⊤) :
    (coordWeightDist C l i : ℝ) =
      ((Fintype.card ι - 1).choose (i - 1) : ℝ) *
          (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ)) *
          ((Fintype.card F : ℝ) - 1) ^ i +
        (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) - 1) *
          ((Fintype.card F : ℝ) - 1) *
          ∑ j ∈ Finset.Icc (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist
              (Fintype.card ι),
            ∑ s : ι, ∑ t ∈ Finset.Icc 1 i,
              (-1 : ℝ) ^ (i - t) * (Fintype.card F : ℝ) ^ t *
                ((Fintype.card ι - t).choose (i - t) : ℝ) *
                singletonDualCoeff (Fintype.card F : ℝ) (Fintype.card ι) j t (decide (l = s)) *
                (coordWeightDist (Submodule.euclideanDual C) s j : ℝ) := by
  set n := Fintype.card ι
  set q := (Fintype.card F : ℝ)
  set d_perp := (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨l⟩
  have hdual_ne_bot : Submodule.euclideanDual C ≠ ⊥ := fun hbot ↦
    hC (by rw [← Submodule.euclideanDual_euclideanDual C, hbot, Submodule.euclideanDual_bot_eq_top])
  have hd_pos : 1 ≤ d_perp := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne_bot
    exact Set.hammingMinDist_pos_iff.mpr ⟨0, (Submodule.euclideanDual C).zero_mem, v, hv, hv0.symm⟩
  have hcard_l : ({l} : Finset ι).card = 1 := Finset.card_singleton l
  rw [coordWeightDist_def,
    refinedWeightDist_of_card_le_dual_minDist_of_card_le C (hcard_l.symm ▸ hi1) hi hC
      (hcard_l.symm ▸ hd_pos)]
  simp only [hcard_l, Nat.cast_one, pow_one]
  congr 2
  have hT_bij : ∀ (t : ℕ) (j : ℕ), j ∈ Finset.Icc d_perp n →
      (∑ T ∈ Finset.univ.powersetCard 1,
        ∑ D ∈ ({l} ∩ T).powerset, ∑ B ∈ D.powerset,
          (-1 : ℝ) ^ (i - t + D.card) * q ^ t * (q - 1) ^ (-(B.card : ℤ)) *
            ((n - t).choose (i - t) : ℝ) *
            (if j ≤ n - 1 + B.card then ((n - 1 + B.card - j).choose (t - 1) : ℝ) else 0) *
            (((j - D.card).choose (1 - D.card) : ℝ)⁻¹) *
            (refinedWeightDist (Submodule.euclideanDual C) T j : ℝ)) =
      ∑ s : ι,
        (-1 : ℝ) ^ (i - t) * q ^ t * ((n - t).choose (i - t) : ℝ) *
          singletonDualCoeff q n j t (decide (l = s)) *
          (coordWeightDist (Submodule.euclideanDual C) s j : ℝ) := by
    intro t j hj
    have hj1 : 1 ≤ j := hd_pos.trans (Finset.mem_Icc.mp hj).1
    rw [Finset.powersetCard_one, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [← sum_powerset_singleton_inter_eq q hn1 hj1 l s, coordWeightDist_def,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [pow_add]; ring
  rw [Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j hj ↦ hT_bij t j hj,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]

/-- **Corollary 4.5 (exact Kronecker-delta exponent form)**:
single-element MacWilliams identity for $W_i^l(\mathcal{C})$ in terms of
$W_j^s(\mathcal{C}^\perp)$ with Kronecker-delta exponents $1 - \delta(l, s)$ and $\delta(l, s)$
and natural-number subtraction guards. -/
theorem coordWeightDist_macWilliams_singleton (C : LinearCode F ι) (l : ι) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ Fintype.card ι) (hC : C ≠ ⊤) :
    (coordWeightDist C l i : ℝ) =
      ((Fintype.card ι - 1).choose (i - 1) : ℝ) *
          (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ)) *
          ((Fintype.card F : ℝ) - 1) ^ i +
        (Fintype.card F : ℝ) ^ ((Module.finrank F C : ℤ) - (Fintype.card ι : ℤ) - 1) *
          ((Fintype.card F : ℝ) - 1) *
          ∑ j ∈ Finset.Icc (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist
              (Fintype.card ι),
            ∑ s : ι, ∑ t ∈ Finset.Icc 1 i,
              let c1 : ℝ := if j + 1 ≤ Fintype.card ι then
                ((Fintype.card ι - 1 - j).choose (t - 1) : ℝ) else 0
              let c0 : ℝ := if j ≤ Fintype.card ι then
                ((Fintype.card ι - j).choose (t - 1) : ℝ) else 0
              (-1 : ℝ) ^ (i - t) * (Fintype.card F : ℝ) ^ t *
                ((Fintype.card ι - t).choose (i - t) : ℝ) *
                (((1 / (j : ℝ)) * c1) ^ (1 - if l = s then 1 else 0) *
                  ((((1 - (j : ℝ)) / (j : ℝ)) * c1 -
                    ((Fintype.card F : ℝ) - 1)⁻¹ * c0)) ^ (if l = s then 1 else 0)) *
                (coordWeightDist (Submodule.euclideanDual C) s j : ℝ) := by
  rw [coordWeightDist_eq_sum_singletonDualCoeff C l hi1 hi hC]
  simp_rw [singletonDualCoeff_eq_kronecker_pow]

end SingleElementMacWilliams

/-! ### 6. Classical vs. Single-Coordinate Weight Distributions (Lemma 4.7) -/

section WeightDistributionDoubleCount

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Lemma 4.7 (multiplicative form)**:
$i \cdot W_i(\mathcal{C}) = \sum_{j \in \iota} W_i^j(\mathcal{C})$. -/
theorem mul_weightDistribution_eq_sum_coordWeightDist (C : LinearCode F ι) (i : ℕ) :
    i * (C : Set (ι → F)).weightDistribution i = ∑ j : ι, coordWeightDist C j i := by
  classical
  have h := choose_mul_refinedWeightDist_eq_sum C ∅ i 1 (by simp)
  rw [Finset.card_empty, tsub_zero, Nat.choose_one_right,
    refinedWeightDist_empty_eq_weightDistribution,
    Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _),
    Finset.powersetCard_one, Finset.sum_map] at h
  exact h

/-- **Lemma 4.7**: for $1 \le i$,
$W_i(\mathcal{C}) = \left(\sum_{j=1}^n W_i^j(\mathcal{C})\right) / i$. -/
theorem weightDistribution_eq_sum_coordWeightDist_div (C : LinearCode F ι) {i : ℕ} (hi : 1 ≤ i) :
    ((C : Set (ι → F)).weightDistribution i : ℝ) =
      (∑ j : ι, (coordWeightDist C j i : ℝ)) / (i : ℝ) := by
  have hiR : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hiR, mul_comm]
  exact_mod_cast mul_weightDistribution_eq_sum_coordWeightDist C i

end WeightDistributionDoubleCount

/-! ### 7. Dual Linear Transform and LP Bound for `(r, δ)`-LRCs (Notation 4.8, Theorem 4.9) -/

section LinearProgrammingBound

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι]

variable (F) in
omit [Field F] [DecidableEq F] in
/-- **Notation 4.8 (lines 764–770)**: the dual linear combination $a_{i, l}^\perp$ of an array
$a : \mathbb{N} \to \iota \to \mathbb{R}$. -/
noncomputable def lpDualTransform (d_perp : ℕ) (a : ℕ → ι → ℝ) (i : ℕ) (l : ι) : ℝ :=
  ((Fintype.card ι - 1).choose (i - 1) : ℝ) * ((Fintype.card F : ℝ) - 1) ^ i +
    (Fintype.card F : ℝ)⁻¹ * ((Fintype.card F : ℝ) - 1) *
      ∑ j ∈ Finset.Icc d_perp (Fintype.card ι), ∑ s : ι, ∑ t ∈ Finset.Icc 1 i,
        (-1 : ℝ) ^ (i - t) * (Fintype.card F : ℝ) ^ t *
          ((Fintype.card ι - t).choose (i - t) : ℝ) *
          singletonDualCoeff (Fintype.card F : ℝ) (Fintype.card ι) j t (decide (l = s)) *
          a j s

variable (F) in
omit [Field F] [DecidableEq F] in
/-- Definitional expansion of `lpDualTransform`. -/
theorem lpDualTransform_def (d_perp : ℕ) (a : ℕ → ι → ℝ) (i : ℕ) (l : ι) :
    lpDualTransform F d_perp a i l =
      ((Fintype.card ι - 1).choose (i - 1) : ℝ) * ((Fintype.card F : ℝ) - 1) ^ i +
        (Fintype.card F : ℝ)⁻¹ * ((Fintype.card F : ℝ) - 1) *
          ∑ j ∈ Finset.Icc d_perp (Fintype.card ι), ∑ s : ι, ∑ t ∈ Finset.Icc 1 i,
            (-1 : ℝ) ^ (i - t) * (Fintype.card F : ℝ) ^ t *
              ((Fintype.card ι - t).choose (i - t) : ℝ) *
              singletonDualCoeff (Fintype.card F : ℝ) (Fintype.card ι) j t (decide (l = s)) *
              a j s := by rfl

/-- Evaluating `lpDualTransform` on $a_{j, s} = W_j^s(\mathcal{C}^\perp)$ for any
$1 \le d^\perp \le d(\mathcal{C}^\perp)$ yields $q^{n - k} W_i^l(\mathcal{C})$ for
$1 \le i \le n$. -/
theorem lpDualTransform_coordWeightDist_euclideanDual (C : LinearCode F ι) {d_perp : ℕ}
    (hd1 : 1 ≤ d_perp)
    (hd_le : d_perp ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist)
    (hC : C ≠ ⊤) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ Fintype.card ι) (l : ι) :
    lpDualTransform F d_perp
        (fun j s ↦ (coordWeightDist (Submodule.euclideanDual C) s j : ℝ)) i l =
      (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) *
        (coordWeightDist C l i : ℝ) := by
  set n := Fintype.card ι
  set k := Module.finrank F C
  set q := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hkn : k ≤ n := by
    simpa [n, k, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [coordWeightDist_eq_sum_singletonDualCoeff C l hi1 hi hC, lpDualTransform_def]
  have hsum_eq :
      (∑ j ∈ Finset.Icc d_perp n, ∑ s : ι, ∑ t ∈ Finset.Icc 1 i,
        (-1 : ℝ) ^ (i - t) * q ^ t * ((n - t).choose (i - t) : ℝ) *
          singletonDualCoeff q n j t (decide (l = s)) *
          (coordWeightDist (Submodule.euclideanDual C) s j : ℝ)) =
      ∑ j ∈ Finset.Icc (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist n,
        ∑ s : ι, ∑ t ∈ Finset.Icc 1 i,
          (-1 : ℝ) ^ (i - t) * q ^ t * ((n - t).choose (i - t) : ℝ) *
            singletonDualCoeff q n j t (decide (l = s)) *
            (coordWeightDist (Submodule.euclideanDual C) s j : ℝ) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_left hd_le) ?_).symm
    intro j hj hnot
    obtain ⟨hjd, _⟩ := Finset.mem_Icc.mp hj
    have hjlt : j < (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist := by
      rw [Finset.mem_Icc] at hnot; omega
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [coordWeightDist_eq_zero_of_lt_hammingMinDist _ s (hd1.trans hjd) hjlt,
      Nat.cast_zero, mul_zero]
  rw [hsum_eq]
  have hpow1 : q ^ (n - k) * q ^ ((k : ℤ) - (n : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hq0, Nat.cast_sub hkn, sub_add_sub_cancel, sub_self, zpow_zero]
  have hpow2 : q ^ (n - k) * q ^ ((k : ℤ) - (n : ℤ) - 1) = q⁻¹ := by
    have hexp : ((n - k : ℕ) : ℤ) + ((k : ℤ) - (n : ℤ) - 1) = -1 := by
      rw [Nat.cast_sub hkn]; ring
    rw [← zpow_natCast, ← zpow_add₀ hq0, hexp, zpow_neg_one]
  have h1 : ((n - 1).choose (i - 1) : ℝ) * (q - 1) ^ i =
      q ^ (n - k) * (((n - 1).choose (i - 1) : ℝ) * q ^ ((k : ℤ) - (n : ℤ)) * (q - 1) ^ i) := by
    calc
      ((n - 1).choose (i - 1) : ℝ) * (q - 1) ^ i =
          ((n - 1).choose (i - 1) : ℝ) * (q ^ (n - k) * q ^ ((k : ℤ) - (n : ℤ))) *
            (q - 1) ^ i := by rw [hpow1, mul_one]
      _ = _ := by ring
  have h2 : q⁻¹ * (q - 1) = q ^ (n - k) * (q ^ ((k : ℤ) - (n : ℤ) - 1) * (q - 1)) := by
    rw [← mul_assoc, hpow2]
  rw [h1, h2, mul_assoc (q ^ (n - k)), ← mul_add]

omit [Field F] [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- Objective function $\sum_{i=1}^n \left(\sum_{j \in \iota} a_{i, j}\right) / i$ of
Theorem 4.9. -/
noncomputable def lpObjective (a : ℕ → ι → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (Fintype.card ι), (∑ j : ι, a i j) / (i : ℝ)

omit [Field F] [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- Definitional expansion of `lpObjective`. -/
theorem lpObjective_def (a : ℕ → ι → ℝ) :
    lpObjective a = ∑ i ∈ Finset.Icc 1 (Fintype.card ι), (∑ j : ι, a i j) / (i : ℝ) := by rfl

variable (F) in
omit [Field F] [DecidableEq F] in
/-- Feasibility predicate capturing constraints (i)–(v) of Theorem 4.9.
Constraint (iv) is truncated at $\min(r + \delta - 1, n)$ (`Fintype.card ι`) because every codeword
has weight at most $n$ ($W_i^j(\mathcal{C}^\perp) = 0$ for $i > n$) and constraints (i)–(iii) and
the objective only involve indices $1 \le i \le n$ (correcting the `1 \le i \le n + 1` indexing
oversight in `GJR.tex:765,781`). -/
def IsLPFeasible (d_perp d r δ : ℕ) (a : ℕ → ι → ℝ) : Prop :=
  (∀ i ∈ Finset.Icc 1 (Fintype.card ι), ∀ j : ι, 0 ≤ a i j) ∧
  (∀ i ∈ Finset.Icc 1 (Fintype.card ι), ∀ j : ι, 0 ≤ lpDualTransform F d_perp a i j) ∧
  (∀ i ∈ Finset.Icc 1 (min (d - 1) (Fintype.card ι)), ∀ j : ι,
    lpDualTransform F d_perp a i j = 0) ∧
  (∀ j : ι,
    ((Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (min (r + δ - 1) (Fintype.card ι)), a i j) ∧
  (∀ j : ι, a 1 j = 0)

variable (F) in
omit [Field F] [DecidableEq F] in
/-- Definitional expansion of `IsLPFeasible`. -/
theorem isLPFeasible_def (d_perp d r δ : ℕ) (a : ℕ → ι → ℝ) :
    IsLPFeasible F d_perp d r δ a =
      ((∀ i ∈ Finset.Icc 1 (Fintype.card ι), ∀ j : ι, 0 ≤ a i j) ∧
      (∀ i ∈ Finset.Icc 1 (Fintype.card ι), ∀ j : ι, 0 ≤ lpDualTransform F d_perp a i j) ∧
      (∀ i ∈ Finset.Icc 1 (min (d - 1) (Fintype.card ι)), ∀ j : ι,
        lpDualTransform F d_perp a i j = 0) ∧
      (∀ j : ι,
        ((Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.Icc 1 (min (r + δ - 1) (Fintype.card ι)), a i j) ∧
      (∀ j : ι, a 1 j = 0)) := by rfl

variable (F) in
omit [Field F] [DecidableEq F] in
/-- When $r + \delta - 1 \le n$, `IsLPFeasible` agrees identically with the literal Theorem 4.9
constraint (iv) range `Finset.Icc 1 (r + δ - 1)`. -/
theorem isLPFeasible_iff_literal_of_le {d_perp d r δ : ℕ} (hle : r + δ - 1 ≤ Fintype.card ι)
    (a : ℕ → ι → ℝ) :
    IsLPFeasible F d_perp d r δ a ↔
      (∀ i ∈ Finset.Icc 1 (Fintype.card ι), ∀ j : ι, 0 ≤ a i j) ∧
      (∀ i ∈ Finset.Icc 1 (Fintype.card ι), ∀ j : ι, 0 ≤ lpDualTransform F d_perp a i j) ∧
      (∀ i ∈ Finset.Icc 1 (min (d - 1) (Fintype.card ι)), ∀ j : ι,
        lpDualTransform F d_perp a i j = 0) ∧
      (∀ j : ι,
        ((Fintype.card F ^ (δ - 1) - Fintype.card F ^ (δ - 2) : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.Icc 1 (r + δ - 1), a i j) ∧
      (∀ j : ι, a 1 j = 0) := by
  simp only [IsLPFeasible, Nat.min_eq_left hle]

omit [Field F] [DecidableEq F] in
/-- Every feasible assignment `a` has nonnegative objective value `0 ≤ lpObjective a`. -/
theorem lpObjective_nonneg_of_isLPFeasible {d_perp d r δ : ℕ} {a : ℕ → ι → ℝ}
    (ha : IsLPFeasible F d_perp d r δ a) : 0 ≤ lpObjective a := by
  rw [lpObjective_def]
  exact Finset.sum_nonneg fun i hi ↦
    div_nonneg (Finset.sum_nonneg fun j _ ↦ ha.1 i hi j) (Nat.cast_nonneg i)

omit [DecidableEq ι] in
/-- Evaluating `lpObjective` on $a_{i, j} = W_i^j(\mathcal{C}^\perp)$ gives
$|\mathcal{C}^\perp| - 1 = q^{n - k} - 1$ (Theorem 4.9 proof, line 795). -/
theorem lpObjective_coordWeightDist_euclideanDual (C : LinearCode F ι) :
    lpObjective (fun i j ↦ (coordWeightDist (Submodule.euclideanDual C) j i : ℝ)) =
      (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) - 1 := by
  rw [lpObjective_def]
  have hterm : ∀ i ∈ Finset.Icc 1 (Fintype.card ι),
      (∑ j : ι, (coordWeightDist (Submodule.euclideanDual C) j i : ℝ)) / (i : ℝ) =
        ((Submodule.euclideanDual C : Set (ι → F)).weightDistribution i : ℝ) :=
    fun i hi ↦ (weightDistribution_eq_sum_coordWeightDist_div (Submodule.euclideanDual C)
      (Finset.mem_Icc.mp hi).1).symm
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
  have htot := Set.sum_weightDistribution (Set.toFinite (Submodule.euclideanDual C : Set (ι → F)))
  have hIcc : (Finset.range (Fintype.card ι)).image (· + 1) = Finset.Icc 1 (Fintype.card ι) := by
    ext i; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨m, hm, hEq⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hi1, hin⟩ ↦ ⟨i - 1, by omega, by omega⟩⟩
  rw [Finset.sum_range_succ', Set.weightDistribution_zero (Submodule.euclideanDual C).zero_mem,
    ← Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h), hIcc] at htot
  have hcard : Nat.card (Submodule.euclideanDual C : Set (ι → F)) =
      Fintype.card F ^ (Fintype.card ι - Module.finrank F C) := by
    change Nat.card (Submodule.euclideanDual C) = _
    have hdim := Submodule.finrank_add_finrank_euclideanDual C
    have hdual_dim : Module.finrank F (Submodule.euclideanDual C) =
        Fintype.card ι - Module.finrank F C := by omega
    rw [← Nat.card_eq_fintype_card (α := F), Module.natCard_eq_pow_finrank (K := F), hdual_dim]
  rw [hcard] at htot
  have hcast : ((∑ i ∈ Finset.Icc 1 (Fintype.card ι),
      (Submodule.euclideanDual C : Set (ι → F)).weightDistribution i : ℕ) : ℝ) + 1 =
      (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) := by exact_mod_cast htot
  linarith

/-- The dual coordinate weight distribution $a_{i, j} = W_i^j(\mathcal{C}^\perp)$ is LP-feasible
for any non-degenerate $(r, \delta)$-LRC $\mathcal{C} \ne \top$ with $d(\mathcal{C}) \ge d$. -/
theorem isLPFeasible_coordWeightDist_euclideanDual {C : LinearCode F ι} {d_perp d r δ : ℕ}
    (hnd : IsNondegenerate C) (hC_top : C ≠ ⊤) (hd1 : 1 ≤ d_perp)
    (hd_perp : d_perp ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist)
    (hd : d ≤ (C : Set (ι → F)).hammingMinDist) (hδ : 2 ≤ δ)
    (hloc : HasAllSymbolLocality C r δ) :
    IsLPFeasible F d_perp d r δ
      (fun i j ↦ (coordWeightDist (Submodule.euclideanDual C) j i : ℝ)) := by
  refine ⟨fun _ _ _ ↦ Nat.cast_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro i hi j
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    rw [lpDualTransform_coordWeightDist_euclideanDual C hd1 hd_perp hC_top hi1 hin j]
    positivity
  · intro i hi j
    obtain ⟨hi1, himin⟩ := Finset.mem_Icc.mp hi
    have hin : i ≤ Fintype.card ι := himin.trans (Nat.min_le_right _ _)
    have hid1 : i ≤ d - 1 := himin.trans (Nat.min_le_left _ _)
    rw [lpDualTransform_coordWeightDist_euclideanDual C hd1 hd_perp hC_top hi1 hin j,
      coordWeightDist_eq_zero_of_lt_hammingMinDist C j hi1 (by omega), Nat.cast_zero, mul_zero]
  · intro j
    rw [← Nat.cast_sum]
    exact_mod_cast sum_Icc_min_coordWeightDist_euclideanDual_ge_of_hasAllSymbolLocality hδ hloc j
  · intro j; dsimp only
    rw [coordWeightDist_one_euclideanDual_of_isNondegenerate hnd j, Nat.cast_zero]

/-- **Theorem 4.9 (general lower-bound form)**: for any non-degenerate $(r, \delta)$-LRC
$\mathcal{C} \le \mathbb{F}_q^n$ ($\mathcal{C} \ne \top$, $\delta \ge 2$) of minimum distance at
least $d$ and any lower bound $\mu^* \ge -1$ on `lpObjective` over feasible assignments,
$1 + \mu^* \le q^{n - k}$ and $k \le n - \lceil \log_q(1 + \mu^*) \rceil$. -/
theorem finrank_le_lp_bound_of_forall_isLPFeasible {C : LinearCode F ι} {d_perp d r δ : ℕ}
    (hnd : IsNondegenerate C) (hC_top : C ≠ ⊤) (hd1 : 1 ≤ d_perp)
    (hd_perp : d_perp ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist)
    (hd : d ≤ (C : Set (ι → F)).hammingMinDist) (hδ : 2 ≤ δ)
    (hloc : HasAllSymbolLocality C r δ) {μ_star : ℝ} (hμ_ge : -1 ≤ μ_star)
    (hμ : ∀ a : ℕ → ι → ℝ, IsLPFeasible F d_perp d r δ a → μ_star ≤ lpObjective a) :
    (1 : ℝ) + μ_star ≤ (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) ∧
      (Module.finrank F C : ℤ) ≤
        (Fintype.card ι : ℤ) -
          ⌈Real.log (1 + μ_star) / Real.log (Fintype.card F : ℝ)⌉ := by
  have hle := hμ _ (isLPFeasible_coordWeightDist_euclideanDual hnd hC_top hd1 hd_perp hd hδ hloc)
  rw [lpObjective_coordWeightDist_euclideanDual C] at hle
  have hpow_ge : (1 : ℝ) + μ_star ≤
      (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) := by linarith
  refine ⟨hpow_ge, ?_⟩
  set q := (Fintype.card F : ℝ)
  have hlog_q_pos : 0 < Real.log q := Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  have hkn : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hceil_le :
      ⌈Real.log (1 + μ_star) / Real.log q⌉ ≤
        (Fintype.card ι : ℤ) - (Module.finrank F C : ℤ) := by
    rw [← Nat.cast_sub hkn, Int.ceil_le, Int.cast_natCast, div_le_iff₀ hlog_q_pos, ← Real.log_pow]
    rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ 1 + μ_star) with h0 | hpos
    · rw [← h0, Real.log_zero, Real.log_pow]
      exact mul_nonneg (Nat.cast_nonneg _) hlog_q_pos.le
    · exact Real.log_le_log hpos hpow_ge
  omega

variable (F ι) in
omit [Field F] [DecidableEq F] in
/-- The optimal value $\mu^*$ of the linear program in Theorem 4.9. -/
noncomputable def lpOptimalValue (d_perp d r δ : ℕ) : ℝ :=
  sInf (lpObjective '' {a : ℕ → ι → ℝ | IsLPFeasible F d_perp d r δ a})

variable (F ι) in
omit [Field F] [DecidableEq F] in
/-- Definitional expansion of `lpOptimalValue`. -/
theorem lpOptimalValue_def (d_perp d r δ : ℕ) :
    lpOptimalValue F ι d_perp d r δ =
      sInf (lpObjective '' {a : ℕ → ι → ℝ | IsLPFeasible F d_perp d r δ a}) := by rfl

omit [Field F] [DecidableEq F] in
/-- `lpOptimalValue` is always nonnegative (`0 ≤ μ^*`). -/
theorem lpOptimalValue_nonneg (d_perp d r δ : ℕ) : 0 ≤ lpOptimalValue F ι d_perp d r δ := by
  rw [lpOptimalValue_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨a, ha, rfl⟩
  exact lpObjective_nonneg_of_isLPFeasible ha

/-- **Theorem 4.9 (LP bound for $(r, \delta)$-LRCs)**: for any non-degenerate $(r, \delta)$-LRC
$\mathcal{C} \le \mathbb{F}_q^n$ ($\delta \ge 2$) of minimum distance at least $d$, dimension $k$,
and any $1 \le d^\perp \le d(\mathcal{C}^\perp)$, and $\mu^* = \mathrm{lpOptimalValue}$,
$1 + \mu^* \le q^{n - k}$ and $k \le n - \lceil \log_q(1 + \mu^*) \rceil$. -/
theorem finrank_le_lp_bound {C : LinearCode F ι} {d_perp d r δ : ℕ}
    (hnd : IsNondegenerate C) (hd1 : 1 ≤ d_perp)
    (hd_perp : d_perp ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist)
    (hd : d ≤ (C : Set (ι → F)).hammingMinDist) (hδ : 2 ≤ δ)
    (hloc : HasAllSymbolLocality C r δ) :
    (1 : ℝ) + lpOptimalValue F ι d_perp d r δ ≤
        (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) ∧
      (Module.finrank F C : ℤ) ≤
        (Fintype.card ι : ℤ) -
          ⌈Real.log (1 + lpOptimalValue F ι d_perp d r δ) /
            Real.log (Fintype.card F : ℝ)⌉ := by
  have hC_top : C ≠ ⊤ := by
    intro htop
    have hdual_pos : 0 < (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist :=
      lt_of_lt_of_le (by omega) hd_perp
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.hammingMinDist_pos_iff.mp hdual_pos
    rw [htop, Submodule.euclideanDual_top_eq_bot] at hx hy
    exact hxy ((Submodule.mem_bot F).mp hx |>.trans ((Submodule.mem_bot F).mp hy).symm)
  have hnn : -1 ≤ lpOptimalValue F ι d_perp d r δ := by
    have := lpOptimalValue_nonneg (F := F) (ι := ι) d_perp d r δ; linarith
  refine finrank_le_lp_bound_of_forall_isLPFeasible hnd hC_top hd1 hd_perp hd hδ hloc hnn
    fun a ha ↦ ?_
  rw [lpOptimalValue_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, ha, rfl⟩
  rintro _ ⟨b, hb, rfl⟩
  exact lpObjective_nonneg_of_isLPFeasible hb

/-- **Theorem 4.9 (exact `d_perp = d(C^⊥)` form)**: specializing `d_perp` to
`(Submodule.euclideanDual C : Set (ι → F)).hammingMinDist` (where `2 ≤ d(C^⊥)` by
non-degeneracy and `C ≠ ⊤`, guaranteed on a nonempty index set by locality with $\delta \ge 2$). -/
theorem finrank_le_lp_bound_dualMinDist [Nonempty ι] {C : LinearCode F ι} {d r δ : ℕ}
    (hnd : IsNondegenerate C) (hd : d ≤ (C : Set (ι → F)).hammingMinDist)
    (hδ : 2 ≤ δ) (hloc : HasAllSymbolLocality C r δ) :
    let d_perp := (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist
    (1 : ℝ) + lpOptimalValue F ι d_perp d r δ ≤
        (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) ∧
      (Module.finrank F C : ℤ) ≤
        (Fintype.card ι : ℤ) -
          ⌈Real.log (1 + lpOptimalValue F ι d_perp d r δ) /
            Real.log (Fintype.card F : ℝ)⌉ := by
  have hC_top : C ≠ ⊤ := ne_top_of_hasAllSymbolLocality hδ hloc
  have hd2 : 2 ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist :=
    (isNondegenerate_iff_two_le_hammingMinDist_euclideanDual hC_top).mp hnd
  exact finrank_le_lp_bound hnd (by omega) le_rfl hd hδ hloc

/-- **Theorem 4.9 (parameter-only `d_perp = 2` form, Remark 4.6 / Tables 1–5)**: for any
non-degenerate $(r, \delta)$-LRC $\mathcal{C} \le \mathbb{F}_q^n$ with $\iota$ nonempty,
$\delta \ge 2$, and minimum distance at least $d$, setting $d^\perp = 2$ yields an LP upper bound
depending strictly on `(q, n, d, r, δ)`. -/
theorem finrank_le_lp_bound_of_isNondegenerate [Nonempty ι] {C : LinearCode F ι} {d r δ : ℕ}
    (hnd : IsNondegenerate C) (hd : d ≤ (C : Set (ι → F)).hammingMinDist)
    (hδ : 2 ≤ δ) (hloc : HasAllSymbolLocality C r δ) :
    (1 : ℝ) + lpOptimalValue F ι 2 d r δ ≤
        (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) ∧
      (Module.finrank F C : ℤ) ≤
        (Fintype.card ι : ℤ) -
          ⌈Real.log (1 + lpOptimalValue F ι 2 d r δ) /
            Real.log (Fintype.card F : ℝ)⌉ := by
  have hC_top : C ≠ ⊤ := ne_top_of_hasAllSymbolLocality hδ hloc
  have hd2 : 2 ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist :=
    (isNondegenerate_iff_two_le_hammingMinDist_euclideanDual hC_top).mp hnd
  exact finrank_le_lp_bound hnd (by decide) hd2 hd hδ hloc

/-- Non-vacuity witness for **Theorem 4.9**: the binary `[7, 3, 4]`
simplex code (`simplexCode`) jointly satisfies all hypotheses of
`finrank_le_lp_bound_of_isNondegenerate` with `(d, r, δ) = (4, 2, 2)`, and the corresponding LP
optimal value satisfies $7 / 3 \le \mu^* \le 15$ (in particular, the feasible set is nonempty). -/
theorem lp_bound_nonvacuous_simplexCode :
    IsNondegenerate simplexCode ∧
      4 ≤ (simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist ∧
      2 ≤ 2 ∧
      HasAllSymbolLocality simplexCode 2 2 ∧
      7 / 3 ≤ lpOptimalValue (ZMod 2) (Fin 7) 2 4 2 2 ∧
      lpOptimalValue (ZMod 2) (Fin 7) 2 4 2 2 ≤ 15 := by
  have hnd : IsNondegenerate simplexCode := isNondegenerate_simplexCode
  have hd : 4 ≤ (simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist :=
    hammingMinDist_simplexCode.ge
  have hδ : 2 ≤ 2 := le_rfl
  have hloc : HasAllSymbolLocality simplexCode 2 2 :=
    (hasAllSymbolLocality_two_iff_hasLocality hnd 2).mpr hasLocality_simplexCode
  have hC_top : simplexCode ≠ ⊤ := ne_top_of_hasAllSymbolLocality hδ hloc
  have hd2 : 2 ≤ (Submodule.euclideanDual simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist :=
    (isNondegenerate_iff_two_le_hammingMinDist_euclideanDual hC_top).mp hnd
  have hfeas : IsLPFeasible (ZMod 2) 2 4 2 2
      (fun i j ↦ (coordWeightDist (Submodule.euclideanDual simplexCode) j i : ℝ)) :=
    isLPFeasible_coordWeightDist_euclideanDual hnd hC_top (by decide) hd2 hd hδ hloc
  have hne : (lpObjective ''
      {a : ℕ → Fin 7 → ℝ | IsLPFeasible (ZMod 2) 2 4 2 2 a}).Nonempty :=
    ⟨_, _, hfeas, rfl⟩
  have hlower : 7 / 3 ≤ lpOptimalValue (ZMod 2) (Fin 7) 2 4 2 2 := by
    rw [lpOptimalValue_def]
    refine le_csInf hne ?_
    rintro _ ⟨a, ha, rfl⟩
    rcases (isLPFeasible_def (ZMod 2) 2 4 2 2 a).mp ha with ⟨ha_nonneg, _, _, ha_loc, ha_one⟩
    have ha_sum : ∀ j : Fin 7, 1 ≤ a 2 j + a 3 j := fun j ↦ by
      have hj := ha_loc j
      have hpow : (Fintype.card (ZMod 2) ^ (2 - 1) - Fintype.card (ZMod 2) ^ (2 - 2) : ℕ) = 1 := by
        rw [ZMod.card 2]; decide
      have hIcc3 : Finset.Icc 1 (min (2 + 2 - 1) (Fintype.card (Fin 7))) = {1, 2, 3} := by
        rw [Fintype.card_fin]; decide
      rw [hpow, Nat.cast_one, hIcc3,
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), ha_one j, zero_add] at hj
      exact hj
    have hsub : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 1 (Fintype.card (Fin 7)) := by
      rw [Fintype.card_fin]; decide
    have hobj_ge :
        ∑ i ∈ ({2, 3} : Finset ℕ), (∑ j : Fin 7, a i j) / (i : ℝ) ≤ lpObjective a := by
      rw [lpObjective_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
        div_nonneg (Finset.sum_nonneg fun j _ ↦ ha_nonneg i hi j) (Nat.cast_nonneg i)
    rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at hobj_ge
    push_cast at hobj_ge
    have hterm : (∑ j : Fin 7, a 2 j) / (2 : ℝ) + (∑ j : Fin 7, a 3 j) / (3 : ℝ) =
        ∑ j : Fin 7, (a 2 j / 2 + a 3 j / 3) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    have hsum7 : (7 : ℝ) / 3 ≤ ∑ j : Fin 7, (a 2 j / 2 + a 3 j / 3) := by
      have h7 : (7 : ℝ) / 3 = ∑ _j : Fin 7, ((1 : ℝ) / 3) := by
        simp [Finset.sum_const, Fintype.card_fin]; ring
      rw [h7]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have ha2 : 0 ≤ a 2 j := ha_nonneg 2 (hsub (by decide)) j
      have ha3 : 0 ≤ a 3 j := ha_nonneg 3 (hsub (by decide)) j
      have hj := ha_sum j
      linarith
    linarith
  have hupper : lpOptimalValue (ZMod 2) (Fin 7) 2 4 2 2 ≤ 15 := by
    have hbound := (finrank_le_lp_bound_of_isNondegenerate hnd hd hδ hloc).1
    rw [ZMod.card 2, Fintype.card_fin, finrank_simplexCode] at hbound
    norm_num at hbound
    linarith
  exact ⟨hnd, hd, hδ, hloc, hlower, hupper⟩

/-- Necessity of `2 ≤ δ` in **Proposition 4.2** and **Theorem 4.9**: the non-degenerate,
non-trivial $[3, 2, 2]$ binary single-parity-check code `singleParityCheckCode (ZMod 2) (Fin 3)`
is an $(1, 1)$-LRC (`HasAllSymbolLocality C 1 1`), yet at $\delta = 1$ (with real exponents
$q^{\delta - 1} - q^{\delta - 2} = 1 - 1 / 2 = 1 / 2$), its dual weight sum
$\sum_{i=1}^{r+\delta-1} W_i^j(\mathcal{C}^\perp) = W_1^j(\mathcal{C}^\perp) = 0 < 1 / 2$
violates Proposition 4.2, and LP constraints (iv)–(v) of Theorem 4.9 cannot hold simultaneously. -/
theorem parityCode3_counterexample_lp_bound_delta_one :
    let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
    IsNondegenerate C ∧
      ¬ IsTrivialCode C ∧
      HasAllSymbolLocality C 1 1 ∧
      (∀ j : Fin 3,
        (∑ i ∈ Finset.Icc 1 (1 + 1 - 1),
          (coordWeightDist (Submodule.euclideanDual C) j i : ℝ)) <
          (Fintype.card (ZMod 2) : ℝ) ^ ((1 : ℤ) - 1) -
            (Fintype.card (ZMod 2) : ℝ) ^ ((1 : ℤ) - 2)) ∧
      (∀ a : ℕ → Fin 3 → ℝ,
        ¬ ((∀ j : Fin 3,
            (Fintype.card (ZMod 2) : ℝ) ^ ((1 : ℤ) - 1) -
              (Fintype.card (ZMod 2) : ℝ) ^ ((1 : ℤ) - 2) ≤
              ∑ i ∈ Finset.Icc 1 (1 + 1 - 1), a i j) ∧
          (∀ j : Fin 3, a 1 j = 0))) := by
  let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    simp [C, finrank_singleParityCheckCode]
  have hbot : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have htop : C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim; omega
  have hnd : IsNondegenerate C := by
    rw [isNondegenerate_iff_two_le_hammingMinDist_euclideanDual htop]
    have hdual : Submodule.euclideanDual C = repetitionCode (ZMod 2) (Fin 3) := by
      dsimp only [C]
      rw [← euclideanDual_repetitionCode (ZMod 2) (Fin 3), Submodule.euclideanDual_euclideanDual]
    rw [hdual, hammingMinDist_repetitionCode, Fintype.card_fin]
    omega
  have hloc : HasAllSymbolLocality C 1 1 := by
    rw [hasAllSymbolLocality_iff_forall_exists_isRDeltaRecoverySet]
    intro i
    refine ⟨∅, isRDeltaRecoverySet_iff.mpr ⟨Finset.notMem_empty i, by simp, ?_⟩⟩
    have hne_bot : puncture C ((insert i ∅ : Finset (Fin 3)) : Set (Fin 3)) ≠ ⊥ := by
      intro h0
      obtain ⟨x, hxC, hxi⟩ := isNondegenerate_iff.mp hnd i
      let y : ↥((insert i ∅ : Finset (Fin 3)) : Set (Fin 3)) → ZMod 2 :=
        ((insert i ∅ : Finset (Fin 3)) : Set (Fin 3)).domRestrict x
      have hy_mem : y ∈ puncture C ((insert i ∅ : Finset (Fin 3)) : Set (Fin 3)) :=
        mem_puncture.mpr ⟨x, hxC, fun _ ↦ rfl⟩
      rw [h0, Submodule.mem_bot] at hy_mem
      exact hxi (congrFun hy_mem ⟨i, Finset.mem_coe.mpr (Finset.mem_insert_self i ∅)⟩)
    obtain ⟨y, hy_mem, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact Set.hammingMinDist_pos_iff.mpr ⟨0, (puncture C _).zero_mem, y, hy_mem, hy0.symm⟩
  have hbound :
      (0 : ℝ) < (Fintype.card (ZMod 2) : ℝ) ^ ((1 : ℤ) - 1) -
        (Fintype.card (ZMod 2) : ℝ) ^ ((1 : ℤ) - 2) := by
    rw [ZMod.card 2]; norm_num
  refine ⟨hnd, not_isTrivialCode_iff.mpr ⟨hbot, htop⟩, hloc, ?_, ?_⟩
  · intro j
    have hIcc : Finset.Icc 1 (1 + 1 - 1) = {1} := by decide
    rw [hIcc, Finset.sum_singleton, coordWeightDist_one_euclideanDual_of_isNondegenerate hnd j,
      Nat.cast_zero]
    exact hbound
  · intro a ⟨h4, h5⟩
    have hj := h4 0
    have hIcc : Finset.Icc 1 (1 + 1 - 1) = {1} := by decide
    rw [hIcc, Finset.sum_singleton, h5 0] at hj
    linarith

end LinearProgrammingBound

end Papers.arxiv_2309_03676
