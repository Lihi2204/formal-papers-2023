module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Linear Codes with
   Prescribed Hull Dimension and Minimum Distance", arXiv:2305.07140,
   https://arxiv.org/abs/2305.07140v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Ghurumuruhan Ganesan,
  "Linear Codes with Prescribed Hull Dimension and Minimum Distance",
  arXiv:2305.07140 (v1), https://arxiv.org/abs/2305.07140v1.
Original paper copyright (c) 2023 Ghurumuruhan Ganesan, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_07140/README.md.
-/

public import Papers.arxiv_2305_07140.Defs
public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Step 1: Mutually Orthogonal Minimum-Distance Bases and Entropy Rate Thresholds

Formalizes Step 1 of Theorem 1 (`\label{thm_main}`, lines 336–392) and the binomial-unimodality /
binary-entropy sufficiency discussion (`\label{q_cond_inf}`, lines 323–330) from Section 2 of
Ghurumuruhan Ganesan, *"Linear Codes with Prescribed Hull Dimension and Minimum Distance"*
(`arXiv:2305.07140v1`), using canonical `Module.finrank`, `Set.hammingMinDist`, and
`Real.qaryEntropyBase 2`:

1. **Extension along `Fin.snoc` (`SnocExtension`, lines 341–378)**: events $D_{i+1}$, $E_{i+1}$,
   and $F_{i+1}$, plus the kernel bridge `mem_euclideanDual_span_rows_iff_mulVec_eq_zero`
   ($B v = 0$, Equations (`\ref{bi_def}`)–(`\ref{g_eq}`)).
2. **Fiber counting (`FiberCounting`, lines 344–384)**: `spanFinset`,
   `euclideanDualSpanFinset`, `badDistFinset`, and
   `validExtensionFinset`.
3. **Unnumbered $\mathbb{P}(J_k)$ bound and Step 1 existence (`StepOneMain`, lines 336–391)**:
   `goodBasisFinset`, base case $J_1 = F_1$ (`le_card_goodBasisFinset_one`), inductive step
   `le_card_goodBasisFinset_succ`, probabilistic lower bound `le_prob_goodBasisFinset` (lines
   388–390), and `exists_mutuallyOrthogonal_basis_minDist` /
   `exists_mutuallyOrthogonal_matrix_minDist`.
4. **Binomial unimodality & asymptotic threshold (`BinomialUnimodality`, `EntropyRateThreshold`,
   lines 323–330)**: `one_add_hullTheta_lt_of_choose_lt` (deducing $2k + d \le m + 2$),
   `qaryEntropyBase_two_eq`, `hullRateThreshold`,
   `rpow_qaryEntropyBase_lt_iff_lt_hullRateThreshold`, and
   `eventually_choose_lt_of_lt_hullRateThreshold`.

## Main declarations

* `Papers.arxiv_2305_07140.range_snoc`, `Papers.arxiv_2305_07140.linearIndependent_snoc_iff`,
  `Papers.arxiv_2305_07140.linearIndependent_snoc_of_notMem_span`,
  `Papers.arxiv_2305_07140.mem_euclideanDual_span_range_iff`,
  `Papers.arxiv_2305_07140.mem_euclideanDual_span_rows_iff_mulVec_eq_zero`,
  `Papers.arxiv_2305_07140.isMutuallyOrthogonal_snoc_iff`,
  `Papers.arxiv_2305_07140.forall_le_hammingNorm_span_snoc_of_forall`.
* `Papers.arxiv_2305_07140.natCard_span_eq_pow`, `Papers.arxiv_2305_07140.spanFinset`,
  `Papers.arxiv_2305_07140.card_compl_spanFinset_eq_sub`,
  `Papers.arxiv_2305_07140.finrank_euclideanDual_span`,
  `Papers.arxiv_2305_07140.natCard_euclideanDual_span`,
  `Papers.arxiv_2305_07140.euclideanDualSpanFinset`,
  `Papers.arxiv_2305_07140.card_euclideanDualSpanFinset`.
* `Papers.arxiv_2305_07140.badDistFinset`,
  `Papers.arxiv_2305_07140.forall_le_hammingNorm_span_snoc_of_notMem`,
  `Papers.arxiv_2305_07140.le_hammingMinDist_span_snoc_of_notMem`,
  `Papers.arxiv_2305_07140.card_badDistFinset_le`,
  `Papers.arxiv_2305_07140.card_badDistFinset_le_hullTheta`,
  `Papers.arxiv_2305_07140.validExtensionFinset`,
  `Papers.arxiv_2305_07140.snoc_of_mem_validExtensionFinset`,
  `Papers.arxiv_2305_07140.le_card_validExtensionFinset`,
  `Papers.arxiv_2305_07140.validExtensionFinset_nonempty`,
  `Papers.arxiv_2305_07140.mul_pow_lt_pow_sub_of_one_add_hullTheta_lt`.
* `Papers.arxiv_2305_07140.goodBasisFinset`,
  `Papers.arxiv_2305_07140.mem_goodBasisFinset_iff_hammingMinDist`,
  `Papers.arxiv_2305_07140.badDistFinset_elim0`,
  `Papers.arxiv_2305_07140.spanFinset_elim0_union_badDistFinset_elim0`,
  `Papers.arxiv_2305_07140.le_card_validExtensionFinset_elim0`,
  `Papers.arxiv_2305_07140.le_card_goodBasisFinset_one`,
  `Papers.arxiv_2305_07140.le_card_goodBasisFinset_succ`,
  `Papers.arxiv_2305_07140.le_prob_goodBasisFinset`,
  `Papers.arxiv_2305_07140.goodBasisFinset_nonempty`,
  `Papers.arxiv_2305_07140.exists_mutuallyOrthogonal_basis_minDist`,
  `Papers.arxiv_2305_07140.exists_mutuallyOrthogonal_matrix_minDist`.
* `Papers.arxiv_2305_07140.choose_le_choose_of_two_mul_le`,
  `Papers.arxiv_2305_07140.one_add_hullTheta_le_mul_choose`,
  `Papers.arxiv_2305_07140.one_add_hullTheta_le_mul_pow_choose`,
  `Papers.arxiv_2305_07140.one_add_hullTheta_lt_of_mul_pow_choose_lt`,
  `Papers.arxiv_2305_07140.one_add_hullTheta_lt_of_choose_lt`,
  `Papers.arxiv_2305_07140.exists_mutuallyOrthogonal_basis_minDist_of_choose_lt`,
  `Papers.arxiv_2305_07140.qaryEntropyBase_two_eq`,
  `Papers.arxiv_2305_07140.hullRateThreshold`,
  `Papers.arxiv_2305_07140.rpow_qaryEntropyBase_lt_iff_lt_hullRateThreshold`,
  `Papers.arxiv_2305_07140.eventually_choose_lt_of_lt_hullRateThreshold`.

## Source correspondence

* `main.tex` (`arXiv:2305.07140v1`), Section 2:
  * Lines 323–328 (binomial unimodality and `\label{q_cond_inf}`):
    `choose_le_choose_of_two_mul_le`, `one_add_hullTheta_le_mul_choose`,
    `one_add_hullTheta_le_mul_pow_choose`, `one_add_hullTheta_lt_of_mul_pow_choose_lt`,
    `one_add_hullTheta_lt_of_choose_lt`,
    `exists_mutuallyOrthogonal_basis_minDist_of_choose_lt`.
  * Lines 328–330 (binary entropy $H(\delta)$ and asymptotic threshold $\epsilon_0(\delta, q)$):
    `qaryEntropyBase_two_eq`, `hullRateThreshold`,
    `rpow_qaryEntropyBase_lt_iff_lt_hullRateThreshold`,
    `eventually_choose_lt_of_lt_hullRateThreshold`.
  * Lines 336–349 (Step 1 events $D_i, E_i, F_i, J_i$ and `\label{pek}`):
    `linearIndependent_snoc_iff`, `natCard_span_eq_pow`, `spanFinset`,
    `card_spanFinset_eq_pow`, `card_compl_spanFinset_eq_sub`.
  * Lines 351–366:
    `mem_euclideanDual_span_range_iff`, `mem_euclideanDual_span_rows_iff_mulVec_eq_zero`,
    `isMutuallyOrthogonal_snoc_iff`, `finrank_euclideanDual_span`, `natCard_euclideanDual_span`,
    `euclideanDualSpanFinset`, `card_euclideanDualSpanFinset`.
  * Lines 372–378: `forall_le_hammingNorm_span_snoc_of_forall`,
    `badDistFinset`, `forall_le_hammingNorm_span_snoc_of_notMem`,
    `le_hammingMinDist_span_snoc_of_notMem`, `card_badDistFinset_le`,
    `card_badDistFinset_le_hullTheta`.
  * Lines 380–387 (`\label{pdk}` and inductive step): `validExtensionFinset`,
    `snoc_of_mem_validExtensionFinset`, `le_card_validExtensionFinset`,
    `validExtensionFinset_nonempty`, `mul_pow_lt_pow_sub_of_one_add_hullTheta_lt`,
    `le_card_goodBasisFinset_succ`.
  * Lines 341, 388–392 (base step $J_1 = F_1$, unnumbered $\mathbb{P}(J_k)$ display bound,
    and Step 1 basis/matrix existence): `goodBasisFinset`,
    `mem_goodBasisFinset_iff_hammingMinDist`, `le_card_validExtensionFinset_elim0`,
    `le_card_goodBasisFinset_one`, `le_prob_goodBasisFinset`, `goodBasisFinset_nonempty`,
    `exists_mutuallyOrthogonal_basis_minDist`, `exists_mutuallyOrthogonal_matrix_minDist`.

## Formalization Notes

* Lines 372–373 contain minor notational slips calling the rows of $B_i$ (defined in
  Eq. (2.5)) "columns" and writing $y_i$ in place of $y_j$ in the $j$-th
  coordinate relation; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Finset Function Matrix Module Set
open scoped Matrix

namespace Papers.arxiv_2305_07140

/-! ### Extension of linear independence, mutual orthogonality, and minimum distance -/

section SnocExtension

variable {F : Type*} [Field F] {i m : ℕ}

/-- The range of `Fin.snoc g v` is `insert v (Set.range g)`. -/
theorem range_snoc {α : Type*} (g : Fin i → α) (v : α) :
    Set.range (Fin.snoc g v) = insert v (Set.range g) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Fin.lastCases (Or.inl (by simp)) (fun k ↦ Or.inr ⟨k, by simp⟩) j,
    fun h ↦ h.elim (fun h0 ↦ ⟨Fin.last i, by simp [h0]⟩)
      (fun ⟨k, hk⟩ ↦ ⟨Fin.castSucc k, by simp [hk]⟩)⟩

/-- `Fin.snoc g v` is linearly independent iff `g` is linearly independent and
`v ∉ Submodule.span F (Set.range g)`. -/
theorem linearIndependent_snoc_iff {g : Fin i → Fin m → F} {v : Fin m → F} :
    LinearIndependent F (Fin.snoc g v) ↔
      LinearIndependent F g ∧ v ∉ Submodule.span F (Set.range g) := by
  constructor
  · intro hli
    have hli_g : LinearIndependent F g := by
      have hcomp := hli.comp Fin.castSucc (Fin.castSucc_injective i)
      rwa [show Fin.snoc g v ∘ Fin.castSucc = g by ext j; simp] at hcomp
    refine ⟨hli_g, fun hv ↦ ?_⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
    let c : Fin (i + 1) → F := Fin.snoc a (-1)
    have hsum : ∑ j : Fin (i + 1), c j • Fin.snoc (α := fun _ ↦ Fin m → F) g v j = 0 := by
      rw [Fin.sum_univ_castSucc]; simp [c, ha]
    have hlast := Fintype.linearIndependent_iff.mp hli c hsum (Fin.last i)
    simp [c] at hlast
  · rintro ⟨hli_g, hv⟩
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_castSucc] at hc; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hclast : c (Fin.last i) = 0 := by
      by_contra hne; apply hv; rw [Submodule.mem_span_range_iff_exists_fun F]
      refine ⟨fun j ↦ -(c (Fin.last i))⁻¹ * c (Fin.castSucc j), ?_⟩
      have h2 := congrArg ((c (Fin.last i))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hc)
      rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
      exact (Finset.sum_congr rfl fun j _ ↦ by simp [smul_smul, neg_mul]).trans h2.symm
    rw [hclast, zero_smul, add_zero] at hc
    exact Fin.lastCases hclast (Fintype.linearIndependent_iff.mp hli_g _ hc)

/-- Appending $v \notin \mathrm{span}_F(\mathrm{range}\,g)$ to a linearly independent tuple $g$
yields a linearly independent tuple `Fin.snoc g v`. -/
theorem linearIndependent_snoc_of_notMem_span {g : Fin i → Fin m → F} {v : Fin m → F}
    (hli : LinearIndependent F g) (hv : v ∉ Submodule.span F (Set.range g)) :
    LinearIndependent F (Fin.snoc g v) :=
  linearIndependent_snoc_iff.mpr ⟨hli, hv⟩

/-- `v ∈ (Submodule.span F (Set.range g)).euclideanDual` iff `g j ⬝ᵥ v = 0` for every
`j : Fin i`. -/
theorem mem_euclideanDual_span_range_iff {g : Fin i → Fin m → F} {v : Fin m → F} :
    v ∈ (Submodule.span F (Set.range g)).euclideanDual ↔ ∀ j : Fin i, g j ⬝ᵥ v = 0 := by
  rw [Submodule.mem_euclideanDual_span]; simp

/-- A vector `v` lies in the Euclidean dual of the row span of `B` iff `B *ᵥ v = 0`. -/
theorem mem_euclideanDual_span_rows_iff_mulVec_eq_zero {ι κ : Type*} [Fintype ι]
    {B : Matrix κ ι F} {v : ι → F} :
    v ∈ (Submodule.span F (Set.range B.row)).euclideanDual ↔ B *ᵥ v = 0 := by
  rw [Submodule.mem_euclideanDual_span, Set.forall_mem_range, funext_iff]
  simp [Matrix.mulVec, dotProduct]

/-- `Fin.snoc g v` is mutually orthogonal iff `g` is mutually orthogonal and
`v ∈ (Submodule.span F (Set.range g)).euclideanDual`. -/
theorem isMutuallyOrthogonal_snoc_iff {g : Fin i → Fin m → F} {v : Fin m → F} :
    IsMutuallyOrthogonal (Fin.snoc g v) ↔
      IsMutuallyOrthogonal g ∧ v ∈ (Submodule.span F (Set.range g)).euclideanDual := by
  rw [isMutuallyOrthogonal_iff, isMutuallyOrthogonal_iff, mem_euclideanDual_span_range_iff]
  refine ⟨fun h ↦ ⟨fun j₁ j₂ hne ↦ by simpa using h _ _ ((Fin.castSucc_injective i).ne hne),
      fun j ↦ by simpa using h (Fin.castSucc j) (Fin.last i) (Fin.castSucc_ne_last j)⟩, ?_⟩
  rintro ⟨hg, hv⟩ a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact False.elim (hab rfl)
    | cast j₂ => simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [dotProduct_comm]; exact hv j₂
  | cast j₁ =>
    induction b using Fin.lastCases with
    | last => simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hv j₁
    | cast j₂ => simp only [Fin.snoc_castSucc]; exact hg j₁ j₂ fun h ↦ hab (congrArg _ h)

/-- If nonzero words in `Submodule.span F (Set.range g)` have weight at least `d` and
`d ≤ hammingDist u v` for all `u ∈ Submodule.span F (Set.range g)`, then nonzero words in
`Submodule.span F (Set.range (Fin.snoc g v))` have weight at least `d`. -/
theorem forall_le_hammingNorm_span_snoc_of_forall [DecidableEq F] {d : ℕ}
    {g : Fin i → Fin m → F} {v : Fin m → F}
    (hd : ∀ x ∈ Submodule.span F (Set.range g), x ≠ 0 → d ≤ hammingNorm x)
    (hv : ∀ u ∈ Submodule.span F (Set.range g), d ≤ hammingDist u v) :
    ∀ x ∈ Submodule.span F (Set.range (Fin.snoc g v)), x ≠ 0 → d ≤ hammingNorm x := by
  intro w hw hw0
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hw
  rw [Fin.sum_univ_castSucc] at hw0 ⊢; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hw0 ⊢
  set u : Fin m → F := ∑ j : Fin i, c (Fin.castSucc j) • g j
  have hu : u ∈ Submodule.span F (Set.range g) :=
    (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨fun j ↦ c (Fin.castSucc j), rfl⟩
  by_cases hc : c (Fin.last i) = 0
  · rw [hc, zero_smul, add_zero] at hw0 ⊢; exact hd u hu hw0
  · let u' : Fin m → F := -(c (Fin.last i))⁻¹ • u
    have hdist : d ≤ hammingDist u' v := hv u' (Submodule.smul_mem _ _ hu)
    have hsub : -u' + v = (c (Fin.last i))⁻¹ • (u + c (Fin.last i) • v) := by
      simp only [u', ← neg_smul, neg_neg, smul_add, inv_smul_smul₀ hc]
    have hnorm : hammingDist u' v = hammingNorm (u + c (Fin.last i) • v) := by
      rw [hammingDist_eq_hammingNorm, hsub]; simp [hammingNorm, inv_ne_zero hc]
    rwa [← hnorm]

end SnocExtension

/-! ### Cardinality and fiber-counting bounds -/

section FiberCounting

variable {F : Type*} [Field F] {i m : ℕ}

/-- Cardinality of the span of `i` linearly independent vectors:
`Nat.card (Submodule.span F (Set.range g)) = q ^ i`. -/
theorem natCard_span_eq_pow [Fintype F] {g : Fin i → Fin m → F} (hli : LinearIndependent F g) :
    Nat.card (Submodule.span F (Set.range g)) = Fintype.card F ^ i := by
  rw [natCard_eq_pow_finrank, finrank_span_of_linearIndependent hli]

/-- The finset of vectors in $\mathrm{span}_F(\mathrm{range}\,g) \subseteq \mathbb{F}_q^m$. -/
def spanFinset [Fintype F] (g : Fin i → Fin m → F) : Finset (Fin m → F) := by classical
  exact Finset.univ.filter fun u ↦ u ∈ Submodule.span F (Set.range g)

/-- Definitional expansion of `spanFinset`. -/
theorem spanFinset_def [Fintype F] (g : Fin i → Fin m → F) :
    spanFinset g = by classical
      exact Finset.univ.filter fun u ↦ u ∈ Submodule.span F (Set.range g) := by rfl

/-- Membership characterization of `spanFinset g`. -/
@[simp, grind =]
theorem mem_spanFinset [Fintype F] {g : Fin i → Fin m → F} {u : Fin m → F} :
    u ∈ spanFinset g ↔ u ∈ Submodule.span F (Set.range g) := by
  classical rw [spanFinset_def, Finset.mem_filter]; simp

/-- Finset cardinality of `spanFinset g`. -/
theorem card_spanFinset_eq_natCard [Fintype F] (g : Fin i → Fin m → F) :
    (spanFinset g).card = Nat.card (Submodule.span F (Set.range g)) := by
  classical
  have heq : spanFinset g = (Submodule.span F (Set.range g) : Set (Fin m → F)).toFinset := by
    ext u; simp
  rw [heq, Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl

/-- Finset cardinality form of `natCard_span_eq_pow`. -/
theorem card_spanFinset_eq_pow [Fintype F] {g : Fin i → Fin m → F}
    (hli : LinearIndependent F g) : (spanFinset g).card = Fintype.card F ^ i := by
  rw [card_spanFinset_eq_natCard, natCard_span_eq_pow hli]

/-- There are `q ^ m - q ^ i` vectors outside `spanFinset g` when `g` is linearly independent. -/
theorem card_compl_spanFinset_eq_sub [Fintype F] [DecidableEq F] {g : Fin i → Fin m → F}
    (hli : LinearIndependent F g) :
    (Finset.univ \ spanFinset g).card = Fintype.card F ^ m - Fintype.card F ^ i := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_spanFinset_eq_pow hli]

/-- For linearly independent `g : Fin i → Fin m → F`,
`Module.finrank F (Submodule.span F (Set.range g)).euclideanDual = m - i`. -/
theorem finrank_euclideanDual_span {g : Fin i → Fin m → F} (hli : LinearIndependent F g) :
    Module.finrank F (Submodule.span F (Set.range g)).euclideanDual = m - i := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual (Submodule.span F (Set.range g))
  rw [finrank_span_of_linearIndependent hli, Fintype.card_fin] at hsum; omega

/-- Cardinality of the Euclidean dual of `Submodule.span F (Set.range g)` equals
`Fintype.card F ^ (m - i)`. -/
theorem natCard_euclideanDual_span [Fintype F] {g : Fin i → Fin m → F}
    (hli : LinearIndependent F g) :
    Nat.card (Submodule.span F (Set.range g)).euclideanDual = Fintype.card F ^ (m - i) := by
  rw [natCard_eq_pow_finrank, finrank_euclideanDual_span hli]

/-- The finset of vectors in $\mathrm{span}_F(\mathrm{range}\,g)^\perp \subseteq
\mathbb{F}_q^m$. -/
def euclideanDualSpanFinset [Fintype F] (g : Fin i → Fin m → F) : Finset (Fin m → F) := by
  classical
  exact Finset.univ.filter fun u ↦ u ∈ (Submodule.span F (Set.range g)).euclideanDual

/-- Definitional expansion of `euclideanDualSpanFinset`. -/
theorem euclideanDualSpanFinset_def [Fintype F] (g : Fin i → Fin m → F) :
    euclideanDualSpanFinset g = by classical
      exact Finset.univ.filter fun u ↦
        u ∈ (Submodule.span F (Set.range g)).euclideanDual := by rfl

/-- Membership characterization of `euclideanDualSpanFinset g`. -/
@[simp, grind =]
theorem mem_euclideanDualSpanFinset [Fintype F] {g : Fin i → Fin m → F} {u : Fin m → F} :
    u ∈ euclideanDualSpanFinset g ↔ u ∈ (Submodule.span F (Set.range g)).euclideanDual := by
  classical rw [euclideanDualSpanFinset_def, Finset.mem_filter]; simp

/-- Finset cardinality form of `natCard_euclideanDual_span`. -/
theorem card_euclideanDualSpanFinset [Fintype F] {g : Fin i → Fin m → F}
    (hli : LinearIndependent F g) :
    (euclideanDualSpanFinset g).card = Fintype.card F ^ (m - i) := by
  classical
  have heq : euclideanDualSpanFinset g =
      ((Submodule.span F (Set.range g)).euclideanDual : Set (Fin m → F)).toFinset := by
    ext u; simp
  rw [heq, Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact natCard_euclideanDual_span hli

variable [Fintype F] [DecidableEq F]

/-- Distance-violating vectors within Hamming distance `d - 1` of `Submodule.span F (Set.range g)`.
-/
def badDistFinset (g : Fin i → Fin m → F) (d : ℕ) : Finset (Fin m → F) :=
  (spanFinset g).biUnion fun u ↦ TauCeti.hammingBall u (d - 1)

/-- Definitional expansion of `badDistFinset`. -/
theorem badDistFinset_def (g : Fin i → Fin m → F) (d : ℕ) :
    badDistFinset g d = (spanFinset g).biUnion fun u ↦ TauCeti.hammingBall u (d - 1) := by rfl

/-- Membership characterization of `badDistFinset g d`. -/
@[simp, grind =]
theorem mem_badDistFinset {g : Fin i → Fin m → F} {d : ℕ} {v : Fin m → F} :
    v ∈ badDistFinset g d ↔
      ∃ u ∈ Submodule.span F (Set.range g), hammingDist u v ≤ d - 1 := by
  rw [badDistFinset_def, Finset.mem_biUnion]; simp

/-- Weight preservation under appending `v ∉ badDistFinset g d`. -/
theorem forall_le_hammingNorm_span_snoc_of_notMem {d : ℕ} {g : Fin i → Fin m → F}
    {v : Fin m → F}
    (hd : ∀ x ∈ Submodule.span F (Set.range g), x ≠ 0 → d ≤ hammingNorm x)
    (hv : v ∉ badDistFinset g d) :
    ∀ x ∈ Submodule.span F (Set.range (Fin.snoc g v)), x ≠ 0 → d ≤ hammingNorm x := by
  refine forall_le_hammingNorm_span_snoc_of_forall hd fun u hu ↦ ?_
  by_contra hlt; apply hv; rw [mem_badDistFinset]; exact ⟨u, hu, by omega⟩

/-- Minimum-distance preservation under appending `v ∉ badDistFinset g d` (forcing `v ≠ 0`). -/
theorem le_hammingMinDist_span_snoc_of_notMem {d : ℕ} {g : Fin i → Fin m → F} {v : Fin m → F}
    (hd : ∀ x ∈ Submodule.span F (Set.range g), x ≠ 0 → d ≤ hammingNorm x)
    (hv : v ∉ badDistFinset g d) :
    d ≤ (Submodule.span F (Set.range (Fin.snoc g v)) : Set (Fin m → F)).hammingMinDist := by
  have hv0 : v ≠ 0 := by
    rintro rfl; apply hv; rw [mem_badDistFinset]; exact ⟨0, Submodule.zero_mem _, by simp⟩
  have hv_mem : v ∈ Submodule.span F (Set.range (Fin.snoc g v)) :=
    Submodule.subset_span ⟨Fin.last i, by simp⟩
  exact (Set.le_hammingMinDist_iff ⟨v, hv_mem, 0, Submodule.zero_mem _, hv0⟩).mpr
    (forall_le_hammingDist_iff_forall_le_hammingNorm.mpr
      (forall_le_hammingNorm_span_snoc_of_notMem hd hv))

/-- Union bound `(badDistFinset g d).card ≤ q ^ i * TauCeti.hammingBallVolume q m (d - 1)`. -/
theorem card_badDistFinset_le (g : Fin i → Fin m → F) (d : ℕ) :
    (badDistFinset g d).card ≤
      Fintype.card F ^ i * TauCeti.hammingBallVolume (Fintype.card F) m (d - 1) := by
  rw [badDistFinset_def]
  have hbi : ((spanFinset g).biUnion fun u ↦ TauCeti.hammingBall u (d - 1)).card ≤
      (spanFinset g).card * TauCeti.hammingBallVolume (Fintype.card F) m (d - 1) :=
    Finset.card_biUnion_le.trans (by simp [TauCeti.card_hammingBall, Fintype.card_fin])
  have hdim : Module.finrank F (Submodule.span F (Set.range g)) ≤ i :=
    (finrank_range_le_card g).trans_eq (Fintype.card_fin i)
  have hcard : (spanFinset g).card ≤ Fintype.card F ^ i := by
    rw [card_spanFinset_eq_natCard, natCard_eq_pow_finrank]
    exact Nat.pow_le_pow_right Fintype.card_pos hdim
  exact hbi.trans (Nat.mul_le_mul_right _ hcard)

/-- For `d ≥ 1`, `(badDistFinset g d).card ≤ hullTheta q m d * q ^ i`. -/
theorem card_badDistFinset_le_hullTheta (g : Fin i → Fin m → F) {d : ℕ} (hd : 1 ≤ d) :
    (badDistFinset g d).card ≤ hullTheta (Fintype.card F) m d * Fintype.card F ^ i := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hvol :
      TauCeti.hammingBallVolume (Fintype.card F) m (d - 1) ≤ hullTheta (Fintype.card F) m d := by
    rw [hullTheta_eq_mul_hammingBallVolume hd]
    simpa using Nat.mul_le_mul_right (TauCeti.hammingBallVolume (Fintype.card F) m (d - 1))
      (show 1 ≤ Fintype.card F - 1 by omega)
  exact (card_badDistFinset_le g d).trans ((Nat.mul_le_mul_left _ hvol).trans_eq (mul_comm _ _))

/-- Valid next basis vectors in `euclideanDualSpanFinset g` outside
`spanFinset g ∪ badDistFinset g d`. -/
def validExtensionFinset (g : Fin i → Fin m → F) (d : ℕ) : Finset (Fin m → F) :=
  euclideanDualSpanFinset g \ (spanFinset g ∪ badDistFinset g d)

/-- Definitional expansion of `validExtensionFinset`. -/
theorem validExtensionFinset_def (g : Fin i → Fin m → F) (d : ℕ) :
    validExtensionFinset g d =
      euclideanDualSpanFinset g \ (spanFinset g ∪ badDistFinset g d) := by rfl

/-- Membership characterization of `validExtensionFinset g d`. -/
@[simp, grind =]
theorem mem_validExtensionFinset {g : Fin i → Fin m → F} {d : ℕ} {v : Fin m → F} :
    v ∈ validExtensionFinset g d ↔
      v ∈ (Submodule.span F (Set.range g)).euclideanDual ∧
        v ∉ Submodule.span F (Set.range g) ∧ v ∉ badDistFinset g d := by
  rw [validExtensionFinset_def, Finset.mem_sdiff, Finset.mem_union, not_or,
    mem_euclideanDualSpanFinset, mem_spanFinset]

/-- Extending $g$ by $v \in \mathrm{validExtensionFinset}\,g\,d$ preserves linear independence,
mutual orthogonality, and nonzero-word weight $\ge d$. -/
theorem snoc_of_mem_validExtensionFinset {d : ℕ} {g : Fin i → Fin m → F} {v : Fin m → F}
    (hli : LinearIndependent F g) (horth : IsMutuallyOrthogonal g)
    (hd : ∀ x ∈ Submodule.span F (Set.range g), x ≠ 0 → d ≤ hammingNorm x)
    (hv : v ∈ validExtensionFinset g d) :
    LinearIndependent F (Fin.snoc g v) ∧ IsMutuallyOrthogonal (Fin.snoc g v) ∧
      ∀ x ∈ Submodule.span F (Set.range (Fin.snoc g v)), x ≠ 0 → d ≤ hammingNorm x := by
  obtain ⟨hv_dual, hv_span, hv_bad⟩ := mem_validExtensionFinset.mp hv
  exact ⟨linearIndependent_snoc_iff.mpr ⟨hli, hv_span⟩,
    isMutuallyOrthogonal_snoc_iff.mpr ⟨horth, hv_dual⟩,
    forall_le_hammingNorm_span_snoc_of_notMem hd hv_bad⟩

/-- Fiber lower bound for `validExtensionFinset g d`: for `d ≥ 1` and linearly independent `g`,
`q ^ (m - i) - (1 + hullTheta q m d) * q ^ i ≤ (validExtensionFinset g d).card`. -/
theorem le_card_validExtensionFinset {d : ℕ} {g : Fin i → Fin m → F}
    (hli : LinearIndependent F g) (hd : 1 ≤ d) :
    Fintype.card F ^ (m - i) - (1 + hullTheta (Fintype.card F) m d) * Fintype.card F ^ i ≤
      (validExtensionFinset g d).card := by
  rw [validExtensionFinset_def]
  have hsdiff : (euclideanDualSpanFinset g).card - (spanFinset g ∪ badDistFinset g d).card ≤
      (euclideanDualSpanFinset g \ (spanFinset g ∪ badDistFinset g d)).card := by
    have := Finset.card_sdiff_add_card_inter (euclideanDualSpanFinset g)
      (spanFinset g ∪ badDistFinset g d)
    have : (euclideanDualSpanFinset g ∩ (spanFinset g ∪ badDistFinset g d)).card ≤
        (spanFinset g ∪ badDistFinset g d).card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hunion : (spanFinset g ∪ badDistFinset g d).card ≤
      (1 + hullTheta (Fintype.card F) m d) * Fintype.card F ^ i := by
    calc (spanFinset g ∪ badDistFinset g d).card
      _ ≤ (spanFinset g).card + (badDistFinset g d).card := Finset.card_union_le _ _
      _ ≤ Fintype.card F ^ i + hullTheta (Fintype.card F) m d * Fintype.card F ^ i := by
        rw [card_spanFinset_eq_pow hli]
        exact Nat.add_le_add_left (card_badDistFinset_le_hullTheta g hd) _
      _ = (1 + hullTheta (Fintype.card F) m d) * Fintype.card F ^ i := by rw [add_mul, one_mul]
  rw [card_euclideanDualSpanFinset hli] at hsdiff
  exact (Nat.sub_le_sub_left hunion _).trans hsdiff

/-- If $d \ge 1$ and $(1 + \theta(q, m, d)) q^i < q^{m - i}$, then `validExtensionFinset g d` is
nonempty. -/
theorem validExtensionFinset_nonempty {d : ℕ} {g : Fin i → Fin m → F}
    (hli : LinearIndependent F g) (hd : 1 ≤ d)
    (hlt : (1 + hullTheta (Fintype.card F) m d) * Fintype.card F ^ i <
      Fintype.card F ^ (m - i)) :
    (validExtensionFinset g d).Nonempty := by
  rw [← Finset.card_pos]; have := le_card_validExtensionFinset hli hd; omega

/-- Stepwise fiber positivity: for `q ≥ 2`, `d ≥ 1`, `i < k`, and
`1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`, we have
`(1 + hullTheta q m d) * q ^ i < q ^ (m - i)`. -/
theorem mul_pow_lt_pow_sub_of_one_add_hullTheta_lt {q m k d i : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hik : i < k) (hcond : 1 + hullTheta q m d < q ^ (m + 2 - 2 * k)) :
    (1 + hullTheta q m d) * q ^ i < q ^ (m - i) := by
  have h2k : 2 * k ≤ m := two_mul_le_of_one_add_hullTheta_lt hq hd hcond
  have hlt := one_add_hullTheta_lt_pow_sub_of_le hq hd (Nat.succ_le_of_lt hik) hcond
  have hmul := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega : 0 < q) (n := i))
  rwa [← Nat.pow_add, show m + 2 - 2 * (i + 1) + i = m - i by omega] at hmul

end FiberCounting

/-! ### Probabilistic lower bound on good `k`-tuples and basis existence -/

section StepOneMain

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Finset of `k`-tuples `g : Fin k → Fin m → F` whose rows are linearly independent, mutually
orthogonal, and span a linear code whose nonzero codewords all have Hamming weight at least `d`.
-/
def goodBasisFinset (k m d : ℕ) : Finset (Fin k → Fin m → F) := by classical
  exact Finset.univ.filter fun g ↦
    LinearIndependent F g ∧ IsMutuallyOrthogonal g ∧
      ∀ x ∈ Submodule.span F (Set.range g), x ≠ 0 → d ≤ hammingNorm x

/-- Definitional expansion of `goodBasisFinset`. -/
theorem goodBasisFinset_def (k m d : ℕ) :
    (goodBasisFinset k m d : Finset (Fin k → Fin m → F)) = by classical
      exact Finset.univ.filter fun g ↦
        LinearIndependent F g ∧ IsMutuallyOrthogonal g ∧
          ∀ x ∈ Submodule.span F (Set.range g), x ≠ 0 → d ≤ hammingNorm x := by rfl

/-- Membership characterization of `goodBasisFinset k m d`. -/
@[simp, grind =]
theorem mem_goodBasisFinset {k m d : ℕ} {g : Fin k → Fin m → F} :
    g ∈ goodBasisFinset k m d ↔
      LinearIndependent F g ∧ IsMutuallyOrthogonal g ∧
        ∀ x ∈ Submodule.span F (Set.range g), x ≠ 0 → d ≤ hammingNorm x := by
  classical rw [goodBasisFinset_def, Finset.mem_filter]; simp

/-- When $1 \le k$, membership in `goodBasisFinset k m d` is equivalent to linear independence,
mutual orthogonality, and `Set.hammingMinDist` at least $d$. -/
theorem mem_goodBasisFinset_iff_hammingMinDist {k m d : ℕ} (hk : 1 ≤ k)
    {g : Fin k → Fin m → F} :
    g ∈ goodBasisFinset k m d ↔
      LinearIndependent F g ∧ IsMutuallyOrthogonal g ∧
        d ≤ (Submodule.span F (Set.range g) : Set (Fin m → F)).hammingMinDist := by
  rw [mem_goodBasisFinset]
  refine and_congr_right fun hli ↦ and_congr_right fun _ ↦ ?_
  have hdim : 1 ≤ Module.finrank F (Submodule.span F (Set.range g)) := by
    rw [finrank_span_of_linearIndependent hli]; exact hk
  exact (le_hammingMinDist_iff_hammingNorm hdim).symm

/-- For the empty tuple `Fin.elim0`, `badDistFinset Fin.elim0 d` equals the Hamming ball
`TauCeti.hammingBall 0 (d - 1)`. -/
theorem badDistFinset_elim0 (m d : ℕ) :
    badDistFinset (Fin.elim0 : Fin 0 → Fin m → F) d = TauCeti.hammingBall 0 (d - 1) := by
  ext v; simp [Set.range_eq_empty]

/-- `spanFinset Fin.elim0 ∪ badDistFinset Fin.elim0 d = TauCeti.hammingBall 0 (d - 1)`. -/
theorem spanFinset_elim0_union_badDistFinset_elim0 (m d : ℕ) :
    spanFinset (Fin.elim0 : Fin 0 → Fin m → F) ∪
        badDistFinset (Fin.elim0 : Fin 0 → Fin m → F) d =
      TauCeti.hammingBall 0 (d - 1) := by
  ext v; simp only [Finset.mem_union, mem_spanFinset, badDistFinset_elim0, Set.range_eq_empty,
    Submodule.span_empty, Submodule.mem_bot, TauCeti.mem_hammingBall]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ h0 ▸ by simp) id, Or.inr⟩

/-- For `d ≥ 1`, the valid extension set of the empty tuple satisfies
`q ^ m - hullTheta q m d ≤ (validExtensionFinset Fin.elim0 d).card`. -/
theorem le_card_validExtensionFinset_elim0 {m d : ℕ} (hd : 1 ≤ d) :
    Fintype.card F ^ m - hullTheta (Fintype.card F) m d ≤
      (validExtensionFinset (Fin.elim0 : Fin 0 → Fin m → F) d).card := by
  have hdual : euclideanDualSpanFinset (Fin.elim0 : Fin 0 → Fin m → F) = Finset.univ := by
    ext v; simp
  rw [validExtensionFinset_def, hdual, spanFinset_elim0_union_badDistFinset_elim0,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, TauCeti.card_hammingBall,
    Fintype.card_fin, hullTheta_eq_mul_hammingBallVolume hd]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hvol : TauCeti.hammingBallVolume (Fintype.card F) m (d - 1) ≤
      (Fintype.card F - 1) * TauCeti.hammingBallVolume (Fintype.card F) m (d - 1) := by
    simpa using Nat.mul_le_mul_right _ (show 1 ≤ Fintype.card F - 1 by omega)
  exact Nat.sub_le_sub_left hvol _

/-- Base cardinality bound for `1`-tuples: for `d ≥ 1`,
`q ^ m - hullTheta q m d ≤ (goodBasisFinset 1 m d).card`. -/
theorem le_card_goodBasisFinset_one {m d : ℕ} (hd : 1 ≤ d) :
    Fintype.card F ^ m - hullTheta (Fintype.card F) m d ≤
      (goodBasisFinset (F := F) 1 m d).card := by
  refine (le_card_validExtensionFinset_elim0 (F := F) hd).trans
    (Finset.card_le_card_of_injOn (fun v ↦ Fin.snoc (Fin.elim0 : Fin 0 → Fin m → F) v) ?_ ?_)
  · intro v hv; rw [Finset.mem_coe, mem_goodBasisFinset]
    refine snoc_of_mem_validExtensionFinset linearIndependent_empty_type
      (by rw [isMutuallyOrthogonal_iff]; exact fun a _ _ ↦ Fin.elim0 a) (fun x hx hx0 ↦ ?_) hv
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx
    exact False.elim (hx0 hx)
  · intro v₁ _ v₂ _ heq
    have h0 := congrFun heq (Fin.last 0); simp only [Fin.snoc_last] at h0; exact h0

/-- Inductive fiber-counting step for `goodBasisFinset`: for `d ≥ 1`,
`(q ^ (m - i) - (1 + hullTheta q m d) * q ^ i) * (goodBasisFinset i m d).card ≤
(goodBasisFinset (i + 1) m d).card`. -/
theorem le_card_goodBasisFinset_succ {i m d : ℕ} (hd : 1 ≤ d) :
    (Fintype.card F ^ (m - i) -
        (1 + hullTheta (Fintype.card F) m d) * Fintype.card F ^ i) *
        (goodBasisFinset (F := F) i m d).card ≤
      (goodBasisFinset (F := F) (i + 1) m d).card := by
  let S := (goodBasisFinset (F := F) i m d).sigma fun g ↦ validExtensionFinset g d
  have hsum : (Fintype.card F ^ (m - i) -
      (1 + hullTheta (Fintype.card F) m d) * Fintype.card F ^ i) *
      (goodBasisFinset (F := F) i m d).card ≤ S.card := by
    rw [Finset.card_sigma, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun g hg ↦
      le_card_validExtensionFinset (mem_goodBasisFinset.mp hg).1 hd
  refine hsum.trans (Finset.card_le_card_of_injOn (fun p ↦ Fin.snoc p.1 p.2) ?_ ?_)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_sigma, mem_goodBasisFinset] at hp
    rw [Finset.mem_coe, mem_goodBasisFinset]
    exact snoc_of_mem_validExtensionFinset hp.1.1 hp.1.2.1 hp.1.2.2 hp.2
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1 = p₂.1 := by ext j l; simpa using congrFun (congrFun heq (Fin.castSucc j)) l
    have h2 : p₁.2 = p₂.2 := by simpa using congrFun heq (Fin.last i)
    cases p₁; cases p₂; simp only at h1 h2; subst h1 h2; rfl

private lemma step_factor_eq_sub_div {q m d n : ℕ} (hq0 : (0 : ℝ) < q) (h2n : 2 * n ≤ m)
    (hmul : (1 + hullTheta q m d) * q ^ n < q ^ (m - n)) :
    (q : ℝ) ^ (-(n : ℤ)) *
        (1 - ((1 + hullTheta q m d : ℕ) : ℝ) / (q : ℝ) ^ (m - 2 * n)) =
      ((q ^ (m - n) - (1 + hullTheta q m d) * q ^ n : ℕ) : ℝ) / (q : ℝ) ^ m := by
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq0 m
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) ^ (m - 2 * n) := pow_pos hq0 _
  rw [Nat.cast_sub hmul.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, eq_div_iff hqm_pos.ne']
  have hz : (q : ℝ) ^ m * (q : ℝ) ^ (-(n : ℤ)) = (q : ℝ) ^ (m - n) := by
    rw [← zpow_natCast, ← zpow_add₀ hq0.ne',
      show (m : ℤ) + -(n : ℤ) = ((m - n : ℕ) : ℤ) by omega, zpow_natCast]
  have hsplit : (q : ℝ) ^ (m - n) = (q : ℝ) ^ n * (q : ℝ) ^ (m - 2 * n) := by
    rw [← pow_add]; congr 1; omega
  rw [mul_right_comm, mul_comm ((q : ℝ) ^ (-(n : ℤ))), hz, mul_sub, mul_one, hsplit,
    mul_div_assoc', mul_right_comm ((q : ℝ) ^ n), mul_div_cancel_right₀ _ hq_sub_pos.ne']
  ring

/-- Product lower bound and positivity for the fraction of good `k`-tuples: for `1 ≤ k`,
`1 ≤ d`, and `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`,
`0 < q ^ (-(k.choose 2)) * (∏ i ∈ Finset.Ico 1 k, (1 - (1 + hullTheta q m d) / q ^ (m - 2 * i)))
* (1 - hullTheta q m d / q ^ m) ≤ (goodBasisFinset k m d).card / q ^ (m * k)`. -/
theorem le_prob_goodBasisFinset {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k)) :
    0 < (Fintype.card F : ℝ) ^ (-(k.choose 2 : ℤ)) *
        (∏ i ∈ Finset.Ico 1 k,
          (1 - ((1 + hullTheta (Fintype.card F) m d : ℕ) : ℝ) /
            (Fintype.card F : ℝ) ^ (m - 2 * i))) *
        (1 - (hullTheta (Fintype.card F) m d : ℝ) / (Fintype.card F : ℝ) ^ m) ∧
      (Fintype.card F : ℝ) ^ (-(k.choose 2 : ℤ)) *
        (∏ i ∈ Finset.Ico 1 k,
          (1 - ((1 + hullTheta (Fintype.card F) m d : ℕ) : ℝ) /
            (Fintype.card F : ℝ) ^ (m - 2 * i))) *
        (1 - (hullTheta (Fintype.card F) m d : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
        ((goodBasisFinset (F := F) k m d).card : ℝ) / (Fintype.card F : ℝ) ^ (m * k) := by
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < q := by positivity
  have h2k : 2 * k ≤ m := two_mul_le_of_one_add_hullTheta_lt hq hd hcond
  let L : ℕ → ℝ := fun n ↦ (q : ℝ) ^ (-(n.choose 2 : ℤ)) *
    (∏ i ∈ Finset.Ico 1 n, (1 - ((1 + hullTheta q m d : ℕ) : ℝ) / (q : ℝ) ^ (m - 2 * i))) *
    (1 - (hullTheta q m d : ℝ) / (q : ℝ) ^ m)
  suffices h : ∀ n, 1 ≤ n → n ≤ k →
      0 < L n ∧ L n ≤ ((goodBasisFinset (F := F) n m d).card : ℝ) / (q : ℝ) ^ (m * n) from
    h k hk le_rfl
  intro n hn1 hnk
  induction n, hn1 using Nat.le_induction with
  | base =>
    have htheta_lt : hullTheta q m d < q ^ m := by
      have := hcond.trans_le (Nat.pow_le_pow_right (by omega) (by omega : m + 2 - 2 * k ≤ m))
      omega
    have hqm : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq0 m
    have hpos : 0 < 1 - (hullTheta q m d : ℝ) / (q : ℝ) ^ m :=
      sub_pos.mpr ((div_lt_one hqm).mpr (by exact_mod_cast htheta_lt))
    have hcard : ((q ^ m - hullTheta q m d : ℕ) : ℝ) ≤
        ((goodBasisFinset (F := F) 1 m d).card : ℝ) := by
      exact_mod_cast le_card_goodBasisFinset_one (F := F) hd
    rw [Nat.cast_sub htheta_lt.le, Nat.cast_pow] at hcard
    have hle : 1 - (hullTheta q m d : ℝ) / (q : ℝ) ^ m ≤
        ((goodBasisFinset (F := F) 1 m d).card : ℝ) / (q : ℝ) ^ (m * 1) := by
      rw [mul_one, le_div_iff₀ hqm, sub_mul, one_mul, div_mul_cancel₀ _ hqm.ne']; exact hcard
    exact ⟨by simpa [L, Nat.choose_self] using hpos, by simpa [L, Nat.choose_self] using hle⟩
  | succ n hn1 ih =>
    obtain ⟨ih_pos, ih_le⟩ := ih (Nat.le_of_succ_le hnk)
    have h2n : 2 * n ≤ m := by omega
    have hstep_nat : 1 + hullTheta q m d < q ^ (m - 2 * n) := by
      rw [← show m + 2 - 2 * (n + 1) = m - 2 * n by omega]
      exact one_add_hullTheta_lt_pow_sub_of_le hq hd hnk hcond
    have hfac_pos : 0 < (q : ℝ) ^ (-(n : ℤ)) *
        (1 - ((1 + hullTheta q m d : ℕ) : ℝ) / (q : ℝ) ^ (m - 2 * n)) :=
      mul_pos (zpow_pos hq0 _) (sub_pos.mpr ((div_lt_one (pow_pos hq0 _)).mpr
        (by exact_mod_cast hstep_nat)))
    have hLHS_eq : L (n + 1) = L n * ((q : ℝ) ^ (-(n : ℤ)) *
        (1 - ((1 + hullTheta q m d : ℕ) : ℝ) / (q : ℝ) ^ (m - 2 * n))) := by
      dsimp only [L]
      rw [show (n + 1).choose 2 = n.choose 2 + n by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm],
        Nat.cast_add, neg_add, zpow_add₀ hq0.ne', Finset.prod_Ico_succ_top hn1]; ring
    have hfac_eq := step_factor_eq_sub_div hq0 h2n
      (mul_pow_lt_pow_sub_of_one_add_hullTheta_lt hq hd hnk hcond)
    have hcount : (((q ^ (m - n) - (1 + hullTheta q m d) * q ^ n) *
        (goodBasisFinset (F := F) n m d).card : ℕ) : ℝ) ≤
        ((goodBasisFinset (F := F) (n + 1) m d).card : ℝ) := by
      exact_mod_cast le_card_goodBasisFinset_succ (F := F) (i := n) (m := m) (d := d) hd
    refine ⟨hLHS_eq ▸ mul_pos ih_pos hfac_pos, hLHS_eq ▸ ?_⟩
    calc L n * _ ≤ ((goodBasisFinset (F := F) n m d).card : ℝ) / (q : ℝ) ^ (m * n) * _ :=
          mul_le_mul_of_nonneg_right ih_le hfac_pos.le
      _ = (((q ^ (m - n) - (1 + hullTheta q m d) * q ^ n) *
            (goodBasisFinset (F := F) n m d).card : ℕ) : ℝ) / (q : ℝ) ^ (m * (n + 1)) := by
          rw [hfac_eq, Nat.cast_mul, mul_add, mul_one, pow_add]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcount (pow_pos hq0 _).le

/-- Under `1 ≤ k`, `1 ≤ d`, and `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`,
`goodBasisFinset k m d` is nonempty. -/
theorem goodBasisFinset_nonempty {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k)) :
    (goodBasisFinset (F := F) k m d).Nonempty := by
  obtain ⟨hpos, hle⟩ := le_prob_goodBasisFinset (F := F) hk hd hcond
  have hden : (0 : ℝ) < (Fintype.card F : ℝ) ^ (m * k) := pow_pos (by positivity) _
  exact Finset.card_pos.mp
    (by exact_mod_cast (div_pos_iff_of_pos_right hden).mp (hpos.trans_le hle))

/-- Existence of a linearly independent, mutually orthogonal `k`-tuple spanning a linear code of
minimum Hamming distance at least `d` whenever `1 ≤ k`, `1 ≤ d`, and
`1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`. -/
theorem exists_mutuallyOrthogonal_basis_minDist {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k)) :
    ∃ g : Fin k → Fin m → F,
      LinearIndependent F g ∧ IsMutuallyOrthogonal g ∧
        d ≤ (Submodule.span F (Set.range g) : Set (Fin m → F)).hammingMinDist := by
  obtain ⟨g, hg⟩ := goodBasisFinset_nonempty (F := F) hk hd hcond
  exact ⟨g, (mem_goodBasisFinset_iff_hammingMinDist hk).mp hg⟩

/-- Existence of a `k × m` matrix `B` with linearly independent, mutually orthogonal rows such
that `Module.finrank F B.generatedBy = k` and `d ≤ (B.generatedBy : Set (Fin m → F)).hammingMinDist`
whenever `1 ≤ k`, `1 ≤ d`, and `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`. -/
theorem exists_mutuallyOrthogonal_matrix_minDist {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hcond : 1 + hullTheta (Fintype.card F) m d < Fintype.card F ^ (m + 2 - 2 * k)) :
    ∃ B : Matrix (Fin k) (Fin m) F,
      LinearIndependent F B.row ∧ IsMutuallyOrthogonal B.row ∧
        Module.finrank F B.generatedBy = k ∧
        d ≤ (B.generatedBy : Set (Fin m → F)).hammingMinDist := by
  obtain ⟨g, hli, horth, hdist⟩ := exists_mutuallyOrthogonal_basis_minDist (F := F) hk hd hcond
  refine ⟨Matrix.of g, hli, horth, finrank_generatedBy_of_linearIndependent hli, ?_⟩
  rwa [Matrix.generatedBy_eq_span_rows]

end StepOneMain

/-! ### Binomial unimodality bounds -/

section BinomialUnimodality

/-- Monotonicity of binomial coefficients below the midpoint: if `j ≤ r` and `2 * r ≤ m`, then
`m.choose j ≤ m.choose r`. -/
theorem choose_le_choose_of_two_mul_le {m j r : ℕ} (hjr : j ≤ r) (hrm : 2 * r ≤ m) :
    m.choose j ≤ m.choose r := by
  induction hjr with
  | refl => exact le_rfl
  | @step k hjk ih =>
    refine (ih (by omega)).trans ?_
    have hmul : m.choose k * (k + 1) ≤ m.choose (k + 1) * (k + 1) := by
      rw [Nat.choose_succ_right_eq]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

/-- Binomial unimodality upper bound on `1 + hullTheta q m d` for `q ≥ 2`, `d ≥ 1`, and
`2 * (d - 1) ≤ m`. -/
theorem one_add_hullTheta_le_mul_choose {q m d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm : 2 * (d - 1) ≤ m) :
    1 + hullTheta q m d ≤ (d + 1) * (q - 1) ^ d * m.choose (d - 1) := by
  have hq1 : 1 ≤ q - 1 := by omega
  have h1 : 1 ≤ (q - 1) ^ d * m.choose (d - 1) :=
    Nat.mul_pos (Nat.pow_pos hq1) (Nat.choose_pos (by omega))
  have hsum : hullTheta q m d ≤ d * ((q - 1) ^ d * m.choose (d - 1)) := by
    rw [hullTheta_def]
    calc ∑ j ∈ Finset.range d, (q - 1) ^ (j + 1) * m.choose j
      _ ≤ ∑ _j ∈ Finset.range d, (q - 1) ^ d * m.choose (d - 1) :=
        Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul
          (Nat.pow_le_pow_right hq1 (by rw [Finset.mem_range] at hj; omega))
          (choose_le_choose_of_two_mul_le (by rw [Finset.mem_range] at hj; omega) hm)
      _ = d * ((q - 1) ^ d * m.choose (d - 1)) := by simp
  calc 1 + hullTheta q m d
    _ ≤ (q - 1) ^ d * m.choose (d - 1) + d * ((q - 1) ^ d * m.choose (d - 1)) :=
      Nat.add_le_add h1 hsum
    _ = (d + 1) * (q - 1) ^ d * m.choose (d - 1) := by ring

/-- Simplified `q ^ d` binomial upper bound on `1 + hullTheta q m d` for `q ≥ 2`, `d ≥ 1`, and
`2 * (d - 1) ≤ m`. -/
theorem one_add_hullTheta_le_mul_pow_choose {q m d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm : 2 * (d - 1) ≤ m) :
    1 + hullTheta q m d ≤ (d + 1) * q ^ d * m.choose (d - 1) :=
  (one_add_hullTheta_le_mul_choose hq hd hm).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le q 1) d)))

/-- Sufficiency of `(d + 1) * q ^ d * m.choose (d - 1) < q ^ (m + 2 - 2 * k)` for
`1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`. -/
theorem one_add_hullTheta_lt_of_mul_pow_choose_lt {q m k d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm : 2 * (d - 1) ≤ m) (hlt : (d + 1) * q ^ d * m.choose (d - 1) < q ^ (m + 2 - 2 * k)) :
    1 + hullTheta q m d < q ^ (m + 2 - 2 * k) :=
  (one_add_hullTheta_le_mul_pow_choose hq hd hm).trans_lt hlt

/-- Sufficiency of `(d + 1) * m.choose (d - 1) < q ^ (m + 2 - 2 * k - d)` (deducing
`2 * k + d ≤ m + 2`) for `1 + hullTheta q m d < q ^ (m + 2 - 2 * k)`. -/
theorem one_add_hullTheta_lt_of_choose_lt {q m k d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm : 2 * (d - 1) ≤ m) (hlt : (d + 1) * m.choose (d - 1) < q ^ (m + 2 - 2 * k - d)) :
    1 + hullTheta q m d < q ^ (m + 2 - 2 * k) := by
  have hkd : 2 * k + d ≤ m + 2 := by
    by_contra hlt_kd
    have hzero : m + 2 - 2 * k - d = 0 := by omega
    rw [hzero, pow_zero] at hlt
    have : 1 ≤ (d + 1) * m.choose (d - 1) := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    omega
  refine one_add_hullTheta_lt_of_mul_pow_choose_lt hq hd hm ?_
  have hmul := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega : 0 < q) (n := d))
  rw [← Nat.pow_add, show m + 2 - 2 * k - d + d = m + 2 - 2 * k by omega] at hmul
  linarith

/-- Existence of a linearly independent, mutually orthogonal `k`-tuple spanning a code of minimum
distance at least `d` under `(d + 1) * m.choose (d - 1) < q ^ (m + 2 - 2 * k - d)`. -/
theorem exists_mutuallyOrthogonal_basis_minDist_of_choose_lt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hm : 2 * (d - 1) ≤ m)
    (hlt : (d + 1) * m.choose (d - 1) < Fintype.card F ^ (m + 2 - 2 * k - d)) :
    ∃ g : Fin k → Fin m → F,
      LinearIndependent F g ∧ IsMutuallyOrthogonal g ∧
        d ≤ (Submodule.span F (Set.range g) : Set (Fin m → F)).hammingMinDist :=
  exists_mutuallyOrthogonal_basis_minDist hk hd
    (one_add_hullTheta_lt_of_choose_lt Fintype.one_lt_card hd hm hlt)

end BinomialUnimodality

/-! ### Binary entropy and asymptotic rate threshold `hullRateThreshold` -/

section EntropyRateThreshold

/-- Base-`2` formula for `Real.qaryEntropyBase 2`:
`Real.qaryEntropyBase 2 δ = -δ * Real.logb 2 δ - (1 - δ) * Real.logb 2 (1 - δ)`. -/
theorem qaryEntropyBase_two_eq (δ : ℝ) :
    Real.qaryEntropyBase 2 δ = -δ * Real.logb 2 δ - (1 - δ) * Real.logb 2 (1 - δ) := by
  rw [Real.qaryEntropyBase_eq_logb]; norm_num

/-- Asymptotic hull-code rate threshold
`hullRateThreshold δ q = (1 - δ - Real.qaryEntropyBase 2 δ / Real.logb 2 q) / 2`. -/
def hullRateThreshold (δ q : ℝ) : ℝ :=
  (1 - δ - Real.qaryEntropyBase 2 δ / Real.logb 2 q) / 2

/-- Definitional expansion of `hullRateThreshold`. -/
theorem hullRateThreshold_def (δ q : ℝ) :
    hullRateThreshold δ q = (1 - δ - Real.qaryEntropyBase 2 δ / Real.logb 2 q) / 2 := by rfl

/-- Asymptotic rate threshold equivalence: for `1 < q`,
`(2 : ℝ) ^ Real.qaryEntropyBase 2 δ < q ^ (1 - 2 * ε - δ)` iff `ε < hullRateThreshold δ q`. -/
theorem rpow_qaryEntropyBase_lt_iff_lt_hullRateThreshold {q : ℝ} (hq : 1 < q) (δ ε : ℝ) :
    (2 : ℝ) ^ Real.qaryEntropyBase 2 δ < q ^ (1 - 2 * ε - δ) ↔ ε < hullRateThreshold δ q := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlog_pos : 0 < Real.logb 2 q := Real.logb_pos h2 hq
  have hq_rpow : q ^ (1 - 2 * ε - δ) = (2 : ℝ) ^ (Real.logb 2 q * (1 - 2 * ε - δ)) := by
    have hbase : (2 : ℝ) ^ Real.logb 2 q = q :=
      Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans hq)
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hbase]
  rw [hq_rpow, Real.rpow_lt_rpow_left_iff h2, ← div_lt_iff₀' hlog_pos, hullRateThreshold_def]
  constructor <;> intro h <;> linarith

/-- Asymptotic sufficiency of `ε < hullRateThreshold δ q`: for `2 ≤ q`, `0 < δ < 1 / 2`, and
`0 ≤ ε < hullRateThreshold δ q`, all sufficiently large `m` satisfy `1 ≤ ⌊δ * m⌋₊`,
`2 * (⌊δ * m⌋₊ - 1) ≤ m`, `2 * ⌊ε * m⌋₊ + ⌊δ * m⌋₊ ≤ m`, and
`(⌊δ * m⌋₊ + 1) * m.choose (⌊δ * m⌋₊ - 1) < q ^ (m + 2 - 2 * ⌊ε * m⌋₊ - ⌊δ * m⌋₊)`. -/
theorem eventually_choose_lt_of_lt_hullRateThreshold {q : ℕ} (hq : 2 ≤ q) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 ≤ ε) (hε : ε < hullRateThreshold δ q) :
    ∃ M : ℕ, ∀ m ≥ M,
      1 ≤ ⌊δ * m⌋₊ ∧ 2 * (⌊δ * m⌋₊ - 1) ≤ m ∧ 2 * ⌊ε * m⌋₊ + ⌊δ * m⌋₊ ≤ m ∧
        (⌊δ * m⌋₊ + 1) * m.choose (⌊δ * m⌋₊ - 1) <
          q ^ (m + 2 - 2 * ⌊ε * m⌋₊ - ⌊δ * m⌋₊) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  set A : ℝ := (2 : ℝ) ^ Real.qaryEntropyBase 2 δ
  set B : ℝ := (q : ℝ) ^ (1 - 2 * ε - δ)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hAB : A < B := (rpow_qaryEntropyBase_lt_iff_lt_hullRateThreshold hq1 δ ε).mpr hε
  have hB_pos : 0 < B := hA_pos.trans hAB
  have hA_gt_one : 1 < A := Real.one_lt_rpow (by norm_num)
    (Real.qaryEntropyBase_pos (by decide : 2 ≤ 2) hδ0 (by linarith))
  have hrate_pos : 0 < 1 - 2 * ε - δ := by
    by_contra hle
    have : B ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1.le (not_lt.mp hle)
    linarith [hA_gt_one.trans hAB]
  have hlim := tendsto_self_mul_const_pow_of_lt_one (div_nonneg hA_pos.le hB_pos.le)
    ((div_lt_one hB_pos).mpr hAB)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 hlim).2 (1 / 2) (by norm_num))
  refine ⟨max 1 (max ⌈1 / δ⌉₊ M₂), fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_ceil : ⌈1 / δ⌉₊ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_M₂ : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hd1 : 1 ≤ ⌊δ * m⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by
    simpa using (div_le_iff₀' hδ0).mp ((Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)))
  have hd_floor : (⌊δ * m⌋₊ : ℝ) ≤ δ * m := Nat.floor_le (by positivity)
  have he_floor : (⌊ε * m⌋₊ : ℝ) ≤ ε * m := Nat.floor_le (by positivity)
  have h2d_le : 2 * ⌊δ * m⌋₊ ≤ m :=
    (by exact_mod_cast (by nlinarith : (2 * ⌊δ * m⌋₊ : ℝ) < m) : 2 * ⌊δ * m⌋₊ < m).le
  have h2k_d_le : 2 * ⌊ε * m⌋₊ + ⌊δ * m⌋₊ ≤ m :=
    (by exact_mod_cast (by push_cast; nlinarith :
      ((2 * ⌊ε * m⌋₊ + ⌊δ * m⌋₊ : ℕ) : ℝ) < m) : 2 * ⌊ε * m⌋₊ + ⌊δ * m⌋₊ < m).le
  refine ⟨hd1, by omega, h2k_d_le, ?_⟩
  have hchoose_r : (m.choose (⌊δ * m⌋₊ - 1) : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 (((⌊δ * m⌋₊ - 1 : ℕ) : ℝ) / m)) := by
    simpa [TauCeti.hammingSphereVolume_def] using
      TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) (by decide) hm1
        (by omega : ⌊δ * m⌋₊ - 1 ≤ m)
  have hmono_ent :
      Real.qaryEntropyBase 2 (((⌊δ * m⌋₊ - 1 : ℕ) : ℝ) / m) ≤ Real.qaryEntropyBase 2 δ := by
    set x : ℝ := ((⌊δ * m⌋₊ - 1 : ℕ) : ℝ) / m
    have hxm : x ≤ (⌊δ * m⌋₊ : ℝ) / m :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le ⌊δ * m⌋₊ 1) hm_pos.le
    exact (Real.qaryEntropyBase_strictMonoOn (by decide : 2 ≤ 2)).monotoneOn
      ⟨by positivity, by linarith [hxm.trans ((div_le_iff₀ hm_pos).mpr hd_floor)]⟩
      ⟨hδ0.le, by linarith⟩ (hxm.trans ((div_le_iff₀ hm_pos).mpr hd_floor))
  have hpow_ent :
      (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 (((⌊δ * m⌋₊ - 1 : ℕ) : ℝ) / m)) ≤ A ^ m := by
    calc _ ≤ (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hmono_ent hm_pos.le)
      _ = A ^ m := by rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hLHS_le : (((⌊δ * m⌋₊ + 1) * m.choose (⌊δ * m⌋₊ - 1) : ℕ) : ℝ) ≤ 2 * (m : ℝ) * A ^ m := by
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast (by omega : ⌊δ * m⌋₊ + 1 ≤ 2 * m))
      (hchoose_r.trans hpow_ent) (by positivity) (by positivity)
  have hsmall : 2 * (m : ℝ) * A ^ m < B ^ m := by
    have hBm_pos : 0 < B ^ m := pow_pos hB_pos m
    calc 2 * (m : ℝ) * A ^ m = 2 * ((m : ℝ) * (A / B) ^ m) * B ^ m := by
          rw [div_pow]; field_simp [hBm_pos.ne']
      _ < 1 * B ^ m := mul_lt_mul_of_pos_right (by linarith [hM₂ m hm_M₂]) hBm_pos
      _ = B ^ m := one_mul _
  have hB_le_RHS : B ^ m ≤ (q ^ (m + 2 - 2 * ⌊ε * m⌋₊ - ⌊δ * m⌋₊) : ℝ) := by
    have hexp : (1 - 2 * ε - δ) * (m : ℝ) ≤ ((m + 2 - 2 * ⌊ε * m⌋₊ - ⌊δ * m⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
    calc B ^ m = (q : ℝ) ^ ((1 - 2 * ε - δ) * (m : ℝ)) := by
          dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ ≤ (q : ℝ) ^ ((m + 2 - 2 * ⌊ε * m⌋₊ - ⌊δ * m⌋₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le hexp
      _ = (q ^ (m + 2 - 2 * ⌊ε * m⌋₊ - ⌊δ * m⌋₊) : ℝ) := by rw [Real.rpow_natCast]
  exact_mod_cast (hLHS_le.trans_lt (hsmall.trans_le hB_le_RHS))

end EntropyRateThreshold

end Papers.arxiv_2305_07140
