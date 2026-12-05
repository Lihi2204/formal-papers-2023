module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Poisson-like cohomologies associated with some Lie superalgebras",
   arXiv:2306.17409 (v1), https://arxiv.org/abs/2306.17409v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2306_17409.CoboundaryCohomology

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Alternating Block Betti Sum Invariance for Generalized Poisson-Like Cohomology

This module formalizes the alternating block Betti number invariance theorem and its degree-`1`
Euler characteristic specialization in Section 2 of Kentaro Mikami, Tadayoshi Mizutani, and Hajime
Sato, *Poisson-like cohomologies associated with some Lie superalgebras* (`arXiv:2306.17409v1`),
under standard Lean axioms:

1. **Alternating `|p|`-block Betti and graded-dimension sums**: defines `alternatingBlockBettiSum`
   and `alternatingBlockDimSum` via `∑ᶠ k : ℤ` (`finsum`) together with their block summands,
   proves finite-support guards whenever `p ≠ 0` on finite-length `ℤ`-graded vector spaces
   (`ℒ i = ⊥` for `|i| > b`), and establishes explicit finite-interval formulas over
   `Finset.Icc (-(b + 1 : ℤ)) (b + 1 : ℤ)` and `Finset.Icc (-(b : ℤ)) (b : ℤ)`.
2. **Operator-independence and equality with the graded-dimension invariant**: proves
   `alternatingBlockBettiSum_eq_dimSum` for every integer degree `p : ℤ` (`p = 0` via empty
   half-open blocks and `p ≠ 0` via rank-nullity and signed `p = ±|p|` block telescoping),
   deduces operator-independence `alternatingBlockBettiSum_eq`, and specializes to odd-degree
   Poisson-like coboundary operators `coboundaryOp bracket π` on `ℤ`-graded Lie superalgebras.
3. **Degree-`1` Euler characteristic specialization and non-vacuity**: proves that at `p = 1` the
   alternating block Betti sum reduces to the alternating Euler sum
   `∑ i ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), (-1)^i * dim_K (ℒ i)`, and constructs an explicit
   finite-length Lie superalgebra over any field `K` with odd degree `p = 3` and nonzero
   coboundary operator `Φ = coboundaryOp bracket π ≠ 0` whose invariant equals `-1 ≠ 0`.

## Main declarations

- `Papers.arxiv_2306_17409.alternatingBlockBettiSummand`,
  `Papers.arxiv_2306_17409.alternatingBlockDimSummand`,
  `Papers.arxiv_2306_17409.alternatingBlockBettiSum`,
  `Papers.arxiv_2306_17409.alternatingBlockDimSum`.
- `Papers.arxiv_2306_17409.finite_support_alternatingBlockBettiSummand`,
  `Papers.arxiv_2306_17409.finite_support_alternatingBlockDimSummand`,
  `Papers.arxiv_2306_17409.alternatingBlockBettiSum_eq_sum_Icc`,
  `Papers.arxiv_2306_17409.alternatingBlockDimSum_eq_sum_Icc`.
- `Papers.arxiv_2306_17409.alternatingBlockBettiSum_eq_dimSum`,
  `Papers.arxiv_2306_17409.alternatingBlockBettiSum_eq`,
  `Papers.arxiv_2306_17409.alternatingBlockBettiSum_coboundaryOp_eq_dimSum`.
- `Papers.arxiv_2306_17409.alternatingBlockBettiSum_one_eq_finsum`,
  `Papers.arxiv_2306_17409.alternatingBlockBettiSum_one_eq_eulerSum`,
  `Papers.arxiv_2306_17409.exists_degree_three_alternatingBlockBettiSum_ne_zero`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - ,  (`lines 350–437`):
    `alternatingBlockBettiSum`, `alternatingBlockDimSum`, `alternatingBlockBettiSum_eq_dimSum`,
    `alternatingBlockBettiSum_eq`, `alternatingBlockBettiSum_coboundaryOp_eq_dimSum`.
  - Section 2 Remark on the Euler number at `p = 1` (`lines 439–442`):
    `alternatingBlockBettiSum_one_eq_finsum`, `alternatingBlockDimSum_one_eq_eulerSum`,
    `alternatingBlockBettiSum_one_eq_eulerSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_17409

/-! ### 1. Alternating `|p|`-block Betti and dimension sums and finite-support guards -/

section DefinitionsAndSupport

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- The `k`-th signed `|p|`-block summand of Betti numbers for `GeneralizedPoissonCohomology`:
`(-1)^k * ∑_{k|p| ≤ i < (k+1)|p|} dim_K H^{i, p}(Φ)`. -/
noncomputable def alternatingBlockBettiSummand (ℒ : ℤ → Submodule K L) (p : ℤ) (Φ : L →ₗ[K] L)
    (hΦ : IsCoboundaryOp ℒ p Φ) (k : ℤ) : ℤ :=
  (k.negOnePow : ℤ) *
    ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
      (Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) : ℤ)

/-- Unapplied definitional formula for `alternatingBlockBettiSummand`. -/
theorem alternatingBlockBettiSummand_def (ℒ : ℤ → Submodule K L) (p : ℤ) (Φ : L →ₗ[K] L)
    (hΦ : IsCoboundaryOp ℒ p Φ) :
    alternatingBlockBettiSummand ℒ p Φ hΦ = fun k : ℤ ↦
      (k.negOnePow : ℤ) *
        ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
          (Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) : ℤ) := by rfl

@[simp, grind =]
theorem alternatingBlockBettiSummand_apply (ℒ : ℤ → Submodule K L) (p : ℤ) (Φ : L →ₗ[K] L)
    (hΦ : IsCoboundaryOp ℒ p Φ) (k : ℤ) :
    alternatingBlockBettiSummand ℒ p Φ hΦ k =
      (k.negOnePow : ℤ) *
        ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
          (Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) : ℤ) := by rfl

/-- The `k`-th signed `|p|`-block summand of homogeneous dimensions:
`(-1)^k * ∑_{k|p| ≤ i < (k+1)|p|} dim_K (ℒ i)`. -/
noncomputable def alternatingBlockDimSummand (ℒ : ℤ → Submodule K L) (p : ℤ) (k : ℤ) : ℤ :=
  (k.negOnePow : ℤ) *
    ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
      (Module.finrank K (ℒ i) : ℤ)

/-- Unapplied definitional formula for `alternatingBlockDimSummand`. -/
theorem alternatingBlockDimSummand_def (ℒ : ℤ → Submodule K L) (p : ℤ) :
    alternatingBlockDimSummand ℒ p = fun k : ℤ ↦
      (k.negOnePow : ℤ) *
        ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
          (Module.finrank K (ℒ i) : ℤ) := by rfl

@[simp, grind =]
theorem alternatingBlockDimSummand_apply (ℒ : ℤ → Submodule K L) (p : ℤ) (k : ℤ) :
    alternatingBlockDimSummand ℒ p k =
      (k.negOnePow : ℤ) *
        ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
          (Module.finrank K (ℒ i) : ℤ) := by rfl

/-- The alternating `|p|`-block sum of generalized Poisson-like Betti numbers:
`∑ᶠ k : ℤ, (-1)^k * ∑_{k|p| ≤ i < (k+1)|p|} dim_K H^{i, p}(Φ)`. -/
noncomputable def alternatingBlockBettiSum (ℒ : ℤ → Submodule K L) (p : ℤ) (Φ : L →ₗ[K] L)
    (hΦ : IsCoboundaryOp ℒ p Φ) : ℤ :=
  ∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
    ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
      (Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) : ℤ)

/-- Definitional `finsum` formula for `alternatingBlockBettiSum`. -/
theorem alternatingBlockBettiSum_def (ℒ : ℤ → Submodule K L) (p : ℤ) (Φ : L →ₗ[K] L)
    (hΦ : IsCoboundaryOp ℒ p Φ) :
    alternatingBlockBettiSum ℒ p Φ hΦ =
      ∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
        ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
          (Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) : ℤ) := by rfl

/-- Expression of `alternatingBlockBettiSum` in terms of `alternatingBlockBettiSummand`. -/
theorem alternatingBlockBettiSum_eq_finsum_summand (ℒ : ℤ → Submodule K L) (p : ℤ)
    (Φ : L →ₗ[K] L) (hΦ : IsCoboundaryOp ℒ p Φ) :
    alternatingBlockBettiSum ℒ p Φ hΦ =
      ∑ᶠ k : ℤ, alternatingBlockBettiSummand ℒ p Φ hΦ k := by rfl

/-- The alternating `|p|`-block sum of homogeneous graded dimensions:
`∑ᶠ k : ℤ, (-1)^k * ∑_{k|p| ≤ i < (k+1)|p|} dim_K (ℒ i)`. -/
noncomputable def alternatingBlockDimSum (ℒ : ℤ → Submodule K L) (p : ℤ) : ℤ :=
  ∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
    ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
      (Module.finrank K (ℒ i) : ℤ)

/-- Definitional `finsum` formula for `alternatingBlockDimSum`. -/
theorem alternatingBlockDimSum_def (ℒ : ℤ → Submodule K L) (p : ℤ) :
    alternatingBlockDimSum ℒ p =
      ∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
        ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
          (Module.finrank K (ℒ i) : ℤ) := by rfl

/-- Expression of `alternatingBlockDimSum` in terms of `alternatingBlockDimSummand`. -/
theorem alternatingBlockDimSum_eq_finsum_summand (ℒ : ℤ → Submodule K L) (p : ℤ) :
    alternatingBlockDimSum ℒ p = ∑ᶠ k : ℤ, alternatingBlockDimSummand ℒ p k := by rfl

@[simp]
theorem alternatingBlockBettiSum_zero_deg (ℒ : ℤ → Submodule K L) (Φ : L →ₗ[K] L)
    (hΦ : IsCoboundaryOp ℒ 0 Φ) :
    alternatingBlockBettiSum ℒ 0 Φ hΦ = 0 := by
  simp [alternatingBlockBettiSum]

@[simp]
theorem alternatingBlockDimSum_zero_deg (ℒ : ℤ → Submodule K L) :
    alternatingBlockDimSum ℒ 0 = 0 := by
  simp [alternatingBlockDimSum]

private lemma blockSummand_eq_zero_of_abs_gt {b : ℕ} {p : ℤ} (hp : p ≠ 0) {f : ℤ → ℤ}
    (hf : ∀ i : ℤ, (b : ℤ) < |i| → f i = 0) {k : ℤ} (hk : (b : ℤ) < |k|) :
    (k.negOnePow : ℤ) *
      ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)), f i = 0 := by
  let a : ℤ := p.natAbs
  have ha : (1 : ℤ) ≤ a := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hp)
  have hsum : ∑ i ∈ Finset.Ico (k * a) ((k + 1) * a), f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ hf i ?_
    rw [Finset.mem_Ico] at hi
    rcases le_or_gt 0 k with hk0 | hk0
    · rw [abs_of_nonneg hk0] at hk
      have h1 : k * 1 ≤ k * a := mul_le_mul_of_nonneg_left ha hk0
      have hi_pos : 0 < i := by omega
      rw [abs_of_pos hi_pos]
      omega
    · rw [abs_of_neg hk0] at hk
      have h1 : (-k - 1) * 1 ≤ (-k - 1) * a := mul_le_mul_of_nonneg_left ha (by omega)
      have h2 : (k + 1) * a = -((-k - 1) * a) := by ring
      have hi_neg : i < 0 := by omega
      rw [abs_of_neg hi_neg]
      omega
  change (k.negOnePow : ℤ) * ∑ i ∈ Finset.Ico (k * a) ((k + 1) * a), f i = 0
  rw [hsum, mul_zero]

private lemma support_blockSummand_subset_Icc {b M : ℕ} (hbM : b ≤ M) {p : ℤ} (hp : p ≠ 0)
    {f : ℤ → ℤ} (hf : ∀ i : ℤ, (b : ℤ) < |i| → f i = 0) :
    Function.support (fun k : ℤ ↦ (k.negOnePow : ℤ) *
      ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)), f i) ⊆
      ↑(Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
  intro k hk
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  have habs : (b : ℤ) < |k| := by
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  exact hk (blockSummand_eq_zero_of_abs_gt hp hf habs)

private lemma finrank_piece_eq_zero_of_abs_gt {ℒ : ℤ → Submodule K L} {b : ℕ}
    (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥) {i : ℤ} (hi : (b : ℤ) < |i|) :
    (Module.finrank K (ℒ i) : ℤ) = 0 := by
  have hbot : ℒ i = ⊥ := hb i hi
  have : Subsingleton (ℒ i) := hbot ▸ inferInstanceAs (Subsingleton (⊥ : Submodule K L))
  simp [Module.finrank_zero_of_subsingleton]

private lemma finrank_cohom_eq_zero_of_abs_gt {ℒ : ℤ → Submodule K L} {b : ℕ}
    (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥) {p : ℤ} {Φ : L →ₗ[K] L}
    (hΦ : IsCoboundaryOp ℒ p Φ) {i : ℤ} (hi : (b : ℤ) < |i|) :
    (Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) : ℤ) = 0 := by
  have hbot : ℒ i = ⊥ := hb i hi
  have : Subsingleton (ℒ i) := hbot ▸ inferInstanceAs (Subsingleton (⊥ : Submodule K L))
  have : Subsingleton (GeneralizedPoissonCohomology ℒ p Φ hΦ i) :=
    GeneralizedPoissonCohomology.subsingleton_of_subsingleton
  simp [Module.finrank_zero_of_subsingleton]

/-- For any nonzero degree `p ≠ 0` on a finite-length `ℤ`-graded vector space (`ℒ i = ⊥` for
`|i| > b`), the block Betti summand `alternatingBlockBettiSummand ℒ p Φ hΦ` has finite support. -/
theorem finite_support_alternatingBlockBettiSummand {ℒ : ℤ → Submodule K L} {b : ℕ}
    (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥) {p : ℤ} (hp : p ≠ 0) (Φ : L →ₗ[K] L)
    (hΦ : IsCoboundaryOp ℒ p Φ) :
    Set.Finite (Function.support (alternatingBlockBettiSummand ℒ p Φ hΦ)) :=
  (Finset.finite_toSet (Finset.Icc (-(b : ℤ)) (b : ℤ))).subset
    (support_blockSummand_subset_Icc le_rfl hp fun _ hi ↦ finrank_cohom_eq_zero_of_abs_gt hb hΦ hi)

/-- For any nonzero degree `p ≠ 0` on a finite-length `ℤ`-graded vector space (`ℒ i = ⊥` for
`|i| > b`), the block dimension summand `alternatingBlockDimSummand ℒ p` has finite support. -/
theorem finite_support_alternatingBlockDimSummand {ℒ : ℤ → Submodule K L} {b : ℕ}
    (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥) {p : ℤ} (hp : p ≠ 0) :
    Set.Finite (Function.support (alternatingBlockDimSummand ℒ p)) :=
  (Finset.finite_toSet (Finset.Icc (-(b : ℤ)) (b : ℤ))).subset
    (support_blockSummand_subset_Icc le_rfl hp fun _ hi ↦ finrank_piece_eq_zero_of_abs_gt hb hi)

/-- Explicit finite-sum evaluation of `alternatingBlockDimSum ℒ p` over
`Finset.Icc (-(b + 1 : ℤ)) (b + 1 : ℤ)` when `p ≠ 0` and `ℒ i = ⊥` for `|i| > b`. -/
theorem alternatingBlockDimSum_eq_sum_Icc {ℒ : ℤ → Submodule K L} {b : ℕ}
    (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥) {p : ℤ} (hp : p ≠ 0) :
    alternatingBlockDimSum ℒ p =
      ∑ k ∈ Finset.Icc (-(b + 1 : ℤ)) (b + 1 : ℤ), alternatingBlockDimSummand ℒ p k := by
  have hsub := support_blockSummand_subset_Icc (Nat.le_succ b) hp
    fun _ hi ↦ finrank_piece_eq_zero_of_abs_gt hb hi
  rw [alternatingBlockDimSum_eq_finsum_summand]
  have heq : Finset.Icc (-((b + 1 : ℕ) : ℤ)) ((b + 1 : ℕ) : ℤ) =
      Finset.Icc (-(b + 1 : ℤ)) (b + 1 : ℤ) := by push_cast; ring_nf
  rw [← heq]
  exact finsum_eq_sum_of_support_subset _ hsub

/-- Explicit finite-sum evaluation of `alternatingBlockBettiSum ℒ p Φ hΦ` over
`Finset.Icc (-(b + 1 : ℤ)) (b + 1 : ℤ)` when `p ≠ 0` and `ℒ i = ⊥` for `|i| > b`. -/
theorem alternatingBlockBettiSum_eq_sum_Icc {ℒ : ℤ → Submodule K L} {b : ℕ}
    (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥) {p : ℤ} (hp : p ≠ 0) (Φ : L →ₗ[K] L)
    (hΦ : IsCoboundaryOp ℒ p Φ) :
    alternatingBlockBettiSum ℒ p Φ hΦ =
      ∑ k ∈ Finset.Icc (-(b + 1 : ℤ)) (b + 1 : ℤ), alternatingBlockBettiSummand ℒ p Φ hΦ k := by
  have hsub := support_blockSummand_subset_Icc (Nat.le_succ b) hp
    fun _ hi ↦ finrank_cohom_eq_zero_of_abs_gt hb hΦ hi
  rw [alternatingBlockBettiSum_eq_finsum_summand]
  have heq : Finset.Icc (-((b + 1 : ℕ) : ℤ)) ((b + 1 : ℕ) : ℤ) =
      Finset.Icc (-(b + 1 : ℤ)) (b + 1 : ℤ) := by push_cast; ring_nf
  rw [← heq]
  exact finsum_eq_sum_of_support_subset _ hsub

/-- Tight finite-sum evaluation of `alternatingBlockDimSum ℒ p` over
`Finset.Icc (-(b : ℤ)) (b : ℤ)` when `p ≠ 0` and `ℒ i = ⊥` for `|i| > b`. -/
theorem alternatingBlockDimSum_eq_sum_Icc_tight {ℒ : ℤ → Submodule K L} {b : ℕ}
    (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥) {p : ℤ} (hp : p ≠ 0) :
    alternatingBlockDimSum ℒ p =
      ∑ k ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), alternatingBlockDimSummand ℒ p k :=
  finsum_eq_sum_of_support_subset _
    (support_blockSummand_subset_Icc le_rfl hp fun _ hi ↦ finrank_piece_eq_zero_of_abs_gt hb hi)

end DefinitionsAndSupport

/-! ### 2. Alternating block Betti sum invariance -/

section AlternatingBettiTheorem

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

private lemma negOnePow_cast_succ (k : ℤ) :
    ((k + 1).negOnePow : ℤ) = -((k.negOnePow : ℤ)) :=
  congrArg (fun u : ℤˣ ↦ (u : ℤ)) (Int.negOnePow_succ k)

private lemma negOnePow_cast_sub_one (k : ℤ) :
    ((k - 1).negOnePow : ℤ) = -((k.negOnePow : ℤ)) := by
  have h := negOnePow_cast_succ (k - 1)
  rw [sub_add_cancel] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private lemma sum_Icc_block_add_shift_eq_zero {b M : ℕ} (hbM : b < M) {p : ℤ} (hp : p ≠ 0)
    (r : ℤ → ℤ) (hr : ∀ j : ℤ, (b : ℤ) < |j| → r j = 0) :
    (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (k.negOnePow : ℤ) *
        ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
          (r i + r (i - p))) = 0 := by
  let a : ℤ := p.natAbs
  have hp_cases : p = a ∨ p = -a := Int.natAbs_eq p
  let F : ℤ → ℤ := fun k ↦
    (k.negOnePow : ℤ) * ∑ i ∈ Finset.Ico (k * a) ((k + 1) * a), r i
  have hF_zero : ∀ k : ℤ, (b : ℤ) < |k| → F k = 0 :=
    fun k hk ↦ blockSummand_eq_zero_of_abs_gt hp hr hk
  have hterm : ∀ k : ℤ,
      (k.negOnePow : ℤ) * ∑ i ∈ Finset.Ico (k * a) ((k + 1) * a), (r i + r (i - p)) =
        F k - F (k - (if p = a then 1 else -1)) := by
    intro k
    rw [Finset.sum_add_distrib, mul_add, sub_eq_add_neg]
    congr 1
    rcases hp_cases with hp_eq | hp_eq
    · simp only [hp_eq, ↓reduceIte, F]
      have hre : (∑ i ∈ Finset.Ico (k * a) ((k + 1) * a), r (i - a)) =
          ∑ j ∈ Finset.Ico ((k - 1) * a) (k * a), r j := by
        have h1 : (k - 1) * a = k * a - a := by ring
        have h2 : (k + 1) * a = k * a + a := by ring
        refine Finset.sum_bij (fun i _ ↦ i - a) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ sub_left_injective h)
          (fun j hj ↦ ⟨j + a, ?_, add_sub_cancel_right j a⟩) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Ico] at hi ⊢; rw [h2] at hi; rw [h1]; omega
        · rw [Finset.mem_Ico] at hj ⊢; rw [h1] at hj; rw [h2]; omega
      have hpow : (k.negOnePow : ℤ) = -(((k - 1).negOnePow : ℤ)) := by
        rw [negOnePow_cast_sub_one, neg_neg]
      rw [hre, hpow, neg_mul]
      congr 1
      simp only [sub_add_cancel]
    · have hp_ne : ¬(p = a) := by
        have ha_pos : (0 : ℤ) < a := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hp)
        omega
      simp only [hp_ne, ↓reduceIte, sub_neg_eq_add, F]
      have hre : (∑ i ∈ Finset.Ico (k * a) ((k + 1) * a), r (i - p)) =
          ∑ j ∈ Finset.Ico ((k + 1) * a) (((k + 1) + 1) * a), r j := by
        have h1 : (k + 1) * a = k * a - p := by rw [hp_eq]; ring
        have h2 : ((k + 1) + 1) * a = (k + 1) * a - p := by rw [hp_eq]; ring
        refine Finset.sum_bij (fun i _ ↦ i - p) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ sub_left_injective h)
          (fun j hj ↦ ⟨j + p, ?_, add_sub_cancel_right j p⟩) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Ico] at hi ⊢; rw [h1, h2]; omega
        · rw [Finset.mem_Ico] at hj ⊢; rw [h1, h2] at hj; omega
      have hpow : (k.negOnePow : ℤ) = -(((k + 1).negOnePow : ℤ)) := by
        rw [negOnePow_cast_succ, neg_neg]
      rw [hre, hpow, neg_mul]
  let Z : ℤ := M
  change (∑ k ∈ Finset.Icc (-Z) Z,
    (k.negOnePow : ℤ) * ∑ i ∈ Finset.Ico (k * a) ((k + 1) * a), (r i + r (i - p))) = 0
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib]
  rcases hp_cases with hp_eq | hp_eq
  · simp only [hp_eq, ↓reduceIte]
    have hshift : (∑ k ∈ Finset.Icc (-Z) Z, F (k - 1)) =
        ∑ k ∈ Finset.Icc (-Z - 1) (Z - 1), F k := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ sub_left_injective h)
        (fun j hj ↦ ⟨j + 1, ?_, add_sub_cancel_right j 1⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hj ⊢; omega
    have htop : Finset.Icc (-Z) Z = insert Z (Finset.Icc (-Z) (Z - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hbot : Finset.Icc (-Z - 1) (Z - 1) = insert (-Z - 1) (Finset.Icc (-Z) (Z - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : Z ∉ Finset.Icc (-Z) (Z - 1) := by simp
    have hm2 : -Z - 1 ∉ Finset.Icc (-Z) (Z - 1) := by simp
    rw [hshift, htop, hbot, Finset.sum_insert hm1, Finset.sum_insert hm2]
    rw [hF_zero Z (by rw [abs_of_pos (by omega)]; omega),
      hF_zero (-Z - 1) (by rw [abs_of_neg (by omega)]; omega), zero_add, sub_self]
  · have hp_ne : ¬(p = a) := by
      have ha_pos : (0 : ℤ) < a := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hp)
      omega
    simp only [hp_ne, ↓reduceIte, sub_neg_eq_add]
    have hshift : (∑ k ∈ Finset.Icc (-Z) Z, F (k + 1)) =
        ∑ k ∈ Finset.Icc (-Z + 1) (Z + 1), F k := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ add_left_injective (1 : ℤ) h)
        (fun j hj ↦ ⟨j - 1, ?_, sub_add_cancel j 1⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hj ⊢; omega
    have hbot : Finset.Icc (-Z) Z = insert (-Z) (Finset.Icc (-Z + 1) Z) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have htop : Finset.Icc (-Z + 1) (Z + 1) = insert (Z + 1) (Finset.Icc (-Z + 1) Z) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : -Z ∉ Finset.Icc (-Z + 1) Z := by simp
    have hm2 : Z + 1 ∉ Finset.Icc (-Z + 1) Z := by simp
    rw [hshift, hbot, htop, Finset.sum_insert hm1, Finset.sum_insert hm2]
    rw [hF_zero (-Z) (by rw [abs_of_neg (by omega)]; omega),
      hF_zero (Z + 1) (by rw [abs_of_pos (by omega)]; omega), zero_add, sub_self]

/-- On any finite-length `ℤ`-graded vector space `(L, ℒ)` over a field `K` (`ℒ i = ⊥` for
`|i| > b`) with finite-dimensional graded pieces, the alternating `|p|`-block sum of generalized
Poisson-like Betti numbers for any degree-`p` coboundary operator `Φ` equals the alternating
`|p|`-block sum of homogeneous dimensions `dim_K (ℒ i)`. -/
theorem alternatingBlockBettiSum_eq_dimSum {ℒ : ℤ → Submodule K L}
    [∀ i : ℤ, Module.Finite K (ℒ i)] {b : ℕ} (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥)
    (p : ℤ) (Φ : L →ₗ[K] L) (hΦ : IsCoboundaryOp ℒ p Φ) :
    alternatingBlockBettiSum ℒ p Φ hΦ = alternatingBlockDimSum ℒ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · let M : ℕ := b + p.natAbs + 1
    have hbM : b ≤ M := by omega
    have hbM_lt : b < M := by omega
    have hBetti : alternatingBlockBettiSum ℒ p Φ hΦ =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), alternatingBlockBettiSummand ℒ p Φ hΦ k :=
      finsum_eq_sum_of_support_subset _
        (support_blockSummand_subset_Icc hbM hp fun _ hi ↦ finrank_cohom_eq_zero_of_abs_gt hb hΦ hi)
    have hDim : alternatingBlockDimSum ℒ p =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), alternatingBlockDimSummand ℒ p k :=
      finsum_eq_sum_of_support_subset _
        (support_blockSummand_subset_Icc hbM hp fun _ hi ↦ finrank_piece_eq_zero_of_abs_gt hb hi)
    rw [hBetti, hDim]
    let r : ℤ → ℤ := fun j ↦
      (Module.finrank K (LinearMap.range (gradedPieceHom ℒ p Φ hΦ.map_mem j)) : ℤ)
    have hr : ∀ j : ℤ, (b : ℤ) < |j| → r j = 0 := by
      intro j hj
      have hbot : ℒ j = ⊥ := hb j hj
      have : Subsingleton (ℒ j) := hbot ▸ inferInstanceAs (Subsingleton (⊥ : Submodule K L))
      have : Subsingleton (LinearMap.range (gradedPieceHom ℒ p Φ hΦ.map_mem j)) :=
        ⟨fun x y ↦ Subtype.ext <| by
          obtain ⟨u, hu⟩ := x.2
          obtain ⟨v, hv⟩ := y.2
          rw [← hu, ← hv, Subsingleton.elim u v]⟩
      simp [r, Module.finrank_zero_of_subsingleton]
    have hsplit : ∀ k : ℤ,
        alternatingBlockBettiSummand ℒ p Φ hΦ k =
          alternatingBlockDimSummand ℒ p k -
            (k.negOnePow : ℤ) *
              ∑ i ∈ Finset.Ico (k * (p.natAbs : ℤ)) ((k + 1) * (p.natAbs : ℤ)),
                (r i + r (i - p)) := by
      intro k
      simp only [alternatingBlockBettiSummand_apply, alternatingBlockDimSummand_apply]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [finrank_generalizedPoissonCohomology hΦ i]
      dsimp [r]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_sub_distrib,
      sum_Icc_block_add_shift_eq_zero hbM_lt hp r hr, sub_zero]

/-- Operator-independence of the alternating `|p|`-block Betti sum: any two generalized coboundary
operators `Φ₁` and `Φ₂` of degree `p` on `(L, ℒ)` yield the same alternating block Betti sum. -/
theorem alternatingBlockBettiSum_eq {ℒ : ℤ → Submodule K L}
    [∀ i : ℤ, Module.Finite K (ℒ i)] {b : ℕ} (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥)
    (p : ℤ) (Φ₁ : L →ₗ[K] L) (hΦ₁ : IsCoboundaryOp ℒ p Φ₁)
    (Φ₂ : L →ₗ[K] L) (hΦ₂ : IsCoboundaryOp ℒ p Φ₂) :
    alternatingBlockBettiSum ℒ p Φ₁ hΦ₁ = alternatingBlockBettiSum ℒ p Φ₂ hΦ₂ := by
  rw [alternatingBlockBettiSum_eq_dimSum hb p Φ₁ hΦ₁,
    alternatingBlockBettiSum_eq_dimSum hb p Φ₂ hΦ₂]

/-- Specialization of `alternatingBlockBettiSum_eq_dimSum` to an odd-degree Poisson-like element
`π ∈ ℒ p` with `[π, π] = 0` in a torsion-free finite-length `ℤ`-graded Lie superalgebra. -/
theorem alternatingBlockBettiSum_coboundaryOp_eq_dimSum {ℒ : ℤ → Submodule K L}
    [DirectSum.Decomposition ℒ] {bracket : L →ₗ[K] L →ₗ[K] L}
    [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket] [IsAddTorsionFree L]
    [∀ i : ℤ, Module.Finite K (ℒ i)] {b : ℕ} (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥)
    {p : ℤ} (hp : Odd p) {π : L} (hπ : π ∈ ℒ p) (hππ : bracket π π = 0) :
    alternatingBlockBettiSum ℒ p (coboundaryOp bracket π)
      (IsCoboundaryOp.ofOddBracket hL hp hπ hππ) = alternatingBlockDimSum ℒ p :=
  alternatingBlockBettiSum_eq_dimSum hb p _ _

end AlternatingBettiTheorem

/-! ### 3. Degree-`1` Euler characteristic specialization and non-vacuity witness -/

section EulerAndWitness

section Euler

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

private lemma ico_mul_one_eq_singleton (k : ℤ) :
    Finset.Ico (k * ((1 : ℤ).natAbs : ℤ)) ((k + 1) * ((1 : ℤ).natAbs : ℤ)) = {k} := by
  ext x
  simp only [Int.natAbs_one, Nat.cast_one, mul_one, Finset.mem_Ico, Finset.mem_singleton]
  omega

/-- At degree `p = 1`, `alternatingBlockBettiSum ℒ 1 Φ hΦ` reduces to the alternating Betti sum
`∑ᶠ k : ℤ, (-1)^k * dim_K H^{k, 1}(Φ)`. -/
theorem alternatingBlockBettiSum_one_eq_finsum (ℒ : ℤ → Submodule K L) (Φ : L →ₗ[K] L)
    (hΦ : IsCoboundaryOp ℒ 1 Φ) :
    alternatingBlockBettiSum ℒ 1 Φ hΦ =
      ∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
        (Module.finrank K (GeneralizedPoissonCohomology ℒ 1 Φ hΦ k) : ℤ) := by
  rw [alternatingBlockBettiSum_def]
  refine finsum_congr fun k ↦ ?_
  rw [ico_mul_one_eq_singleton, Finset.sum_singleton]

/-- At degree `p = 1`, `alternatingBlockDimSum ℒ 1` reduces to the Euler characteristic
`∑ i ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), (-1)^i * dim_K (ℒ i)` when `ℒ i = ⊥` for `|i| > b`. -/
theorem alternatingBlockDimSum_one_eq_eulerSum {ℒ : ℤ → Submodule K L} {b : ℕ}
    (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥) :
    alternatingBlockDimSum ℒ 1 =
      ∑ i ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
        (i.negOnePow : ℤ) * (Module.finrank K (ℒ i) : ℤ) := by
  rw [alternatingBlockDimSum_eq_sum_Icc_tight hb one_ne_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alternatingBlockDimSummand_apply, ico_mul_one_eq_singleton, Finset.sum_singleton]

/-- At degree `p = 1`, the alternating Betti sum of any degree-`1` coboundary operator `Φ` on a
finite-length `ℤ`-graded vector space equals the Euler characteristic
`∑ i ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), (-1)^i * dim_K (ℒ i)`. -/
theorem alternatingBlockBettiSum_one_eq_eulerSum {ℒ : ℤ → Submodule K L}
    [∀ i : ℤ, Module.Finite K (ℒ i)] {b : ℕ} (hb : ∀ i : ℤ, (b : ℤ) < |i| → ℒ i = ⊥)
    (Φ : L →ₗ[K] L) (hΦ : IsCoboundaryOp ℒ 1 Φ) :
    alternatingBlockBettiSum ℒ 1 Φ hΦ =
      ∑ i ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
        (i.negOnePow : ℤ) * (Module.finrank K (ℒ i) : ℤ) := by
  rw [alternatingBlockBettiSum_eq_dimSum hb 1 Φ hΦ, alternatingBlockDimSum_one_eq_eulerSum hb]

end Euler

universe u

private def degThreeWitnessGrading (K : Type u) [Field K] (i : ℤ) : Submodule K (Fin 3 → K) :=
  if i = 1 then Submodule.span K {![1, 0, 0]}
  else if i = 3 then Submodule.span K {![0, 1, 0]}
  else if i = 4 then Submodule.span K {![0, 0, 1]}
  else ⊥

private lemma degThreeWitnessGrading_eq_bot {K : Type u} [Field K] {i : ℤ}
    (h1 : i ≠ 1) (h3 : i ≠ 3) (h4 : i ≠ 4) :
    degThreeWitnessGrading K i = ⊥ := by
  simp [degThreeWitnessGrading, h1, h3, h4]

private lemma degThreeWitnessGrading_mem_coords {K : Type u} [Field K] {i : ℤ} {x : Fin 3 → K}
    (hx : x ∈ degThreeWitnessGrading K i) :
    (i ≠ 1 → x 0 = 0) ∧ (i ≠ 3 → x 1 = 0) ∧ (i ≠ 4 → x 2 = 0) := by
  rcases eq_or_ne i 1 with rfl | h1
  · simp only [degThreeWitnessGrading, ↓reduceIte, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨fun h ↦ absurd rfl h, fun _ ↦ by simp, fun _ ↦ by simp⟩
  · rcases eq_or_ne i 3 with rfl | h3
    · simp only [degThreeWitnessGrading, show (3 : ℤ) ≠ 1 by decide, ↓reduceIte,
        Submodule.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      exact ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h, fun _ ↦ by simp⟩
    · rcases eq_or_ne i 4 with rfl | h4
      · simp only [degThreeWitnessGrading, show (4 : ℤ) ≠ 1 by decide, show (4 : ℤ) ≠ 3 by decide,
          ↓reduceIte, Submodule.mem_span_singleton] at hx
        obtain ⟨a, rfl⟩ := hx
        exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun h ↦ absurd rfl h⟩
      · rw [degThreeWitnessGrading_eq_bot h1 h3 h4, Submodule.mem_bot] at hx
        subst hx
        exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def degThreeWitnessBracket (K : Type u) [Field K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x y : Fin 3 → K ↦ ![0, 0, x 1 * y 0 + x 0 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)

private lemma degThreeWitness_isGradedLieAlgebra (K : Type u) [Field K] :
    TauCeti.IsGradedLieAlgebra (degThreeWitnessGrading K) 0 (degThreeWitnessBracket K) where
  bracket_mem {p q x y} hx hy := by
    obtain ⟨hx0, hx1, _⟩ := degThreeWitnessGrading_mem_coords hx
    obtain ⟨hy0, hy1, _⟩ := degThreeWitnessGrading_mem_coords hy
    rcases eq_or_ne p 1 with rfl | hp1
    · rcases eq_or_ne q 3 with rfl | hq3
      · simp only [show (1 + 3 + 0 : ℤ) = 4 by norm_num, degThreeWitnessGrading,
          show (4 : ℤ) ≠ 1 by decide, show (4 : ℤ) ≠ 3 by decide, ↓reduceIte,
          Submodule.mem_span_singleton]
        refine ⟨x 0 * y 1, ?_⟩
        ext i; fin_cases i <;> simp [degThreeWitnessBracket, hx1 (by decide), hy0 (by decide)]
      · have h0 : degThreeWitnessBracket K x y = 0 := by
          ext i; fin_cases i <;> simp [degThreeWitnessBracket, hx1 (by decide), hy1 hq3]
        rw [h0]; exact zero_mem _
    · rcases eq_or_ne p 3 with rfl | hp3
      · rcases eq_or_ne q 1 with rfl | hq1
        · simp only [show (3 + 1 + 0 : ℤ) = 4 by norm_num, degThreeWitnessGrading,
            show (4 : ℤ) ≠ 1 by decide, show (4 : ℤ) ≠ 3 by decide, ↓reduceIte,
            Submodule.mem_span_singleton]
          refine ⟨x 1 * y 0, ?_⟩
          ext i; fin_cases i <;> simp [degThreeWitnessBracket, hx0 (by decide), hy1 (by decide)]
        · have h0 : degThreeWitnessBracket K x y = 0 := by
            ext i; fin_cases i <;> simp [degThreeWitnessBracket, hx0 (by decide), hy0 hq1]
          rw [h0]; exact zero_mem _
      · have h0 : degThreeWitnessBracket K x y = 0 := by
          ext i; fin_cases i <;> simp [degThreeWitnessBracket, hx0 hp1, hx1 hp3]
        rw [h0]; exact zero_mem _
  skew {p q x y} hx hy := by
    obtain ⟨hx0, hx1, _⟩ := degThreeWitnessGrading_mem_coords hx
    obtain ⟨hy0, hy1, _⟩ := degThreeWitnessGrading_mem_coords hy
    simp only [add_zero]
    rcases Int.even_or_odd p with hp | hp
    · have hp1 : p ≠ 1 := fun h ↦ by subst h; exact (by decide : ¬ Even (1 : ℤ)) hp
      have hp3 : p ≠ 3 := fun h ↦ by subst h; exact (by decide : ¬ Even (3 : ℤ)) hp
      ext i; fin_cases i <;> simp [degThreeWitnessBracket, hx0 hp1, hx1 hp3]
    · rcases Int.even_or_odd q with hq | hq
      · have hq1 : q ≠ 1 := fun h ↦ by subst h; exact (by decide : ¬ Even (1 : ℤ)) hq
        have hq3 : q ≠ 3 := fun h ↦ by subst h; exact (by decide : ¬ Even (3 : ℤ)) hq
        ext i; fin_cases i <;> simp [degThreeWitnessBracket, hy0 hq1, hy1 hq3]
      · rw [Int.negOnePow_odd _ (hp.mul hq), Units.neg_smul, one_smul, neg_neg]
        ext i; fin_cases i <;> simp [degThreeWitnessBracket]; ring
  jacobi {_ _ _ _ _ _} _ _ _ := by
    have h0 : ∀ u v w : Fin 3 → K,
        degThreeWitnessBracket K u (degThreeWitnessBracket K v w) = 0 := by
      intro u v w; ext i; fin_cases i <;> simp [degThreeWitnessBracket]
    have h0' : ∀ u v w : Fin 3 → K,
        degThreeWitnessBracket K (degThreeWitnessBracket K u v) w = 0 := by
      intro u v w; ext i; fin_cases i <;> simp [degThreeWitnessBracket]
    simp [h0, h0']

private lemma finrank_span_stdBasis {K : Type u} [Field K] (v : Fin 3 → K) (hv : v ≠ 0) :
    Module.finrank K (Submodule.span K {v}) = 1 :=
  finrank_span_singleton hv

/-- Non-vacuity witness at odd degree `p = 3`: over any field `K : Type u`, there exists a
finite-length `ℤ`-graded Lie superalgebra `(L, ℒ, bracket)` (`ℒ i = ⊥` for `|i| > 4`) with
finite-dimensional graded pieces and a nonzero odd-degree element `π ∈ ℒ 3` with `[π, π] = 0`
such that `Φ = coboundaryOp bracket π ≠ 0` is a degree-`3` coboundary operator and
`alternatingBlockBettiSum ℒ 3 Φ hΦ = -1 ≠ 0`. -/
theorem exists_degree_three_alternatingBlockBettiSum_ne_zero (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L)
      (ℒ : ℤ → Submodule K L) (_ : ∀ i : ℤ, Module.Finite K (ℒ i))
      (bracket : L →ₗ[K] L →ₗ[K] L) (π : L)
      (hΦ : IsCoboundaryOp ℒ 3 (coboundaryOp bracket π)),
      TauCeti.IsGradedLieAlgebra ℒ 0 bracket ∧
      (∀ i : ℤ, ((4 : ℕ) : ℤ) < |i| → ℒ i = ⊥) ∧
      π ∈ ℒ 3 ∧
      bracket π π = 0 ∧
      coboundaryOp bracket π ≠ 0 ∧
      alternatingBlockBettiSum ℒ 3 (coboundaryOp bracket π) hΦ = -1 := by
  let ℒ := degThreeWitnessGrading K
  let bracket := degThreeWitnessBracket K
  have hL := degThreeWitness_isGradedLieAlgebra K
  have hFD : ∀ i : ℤ, Module.Finite K (ℒ i) := fun i ↦
    Module.Finite.of_injective (ℒ i).subtype Subtype.val_injective
  have hb : ∀ i : ℤ, ((4 : ℕ) : ℤ) < |i| → ℒ i = ⊥ := fun i hi ↦
    degThreeWitnessGrading_eq_bot (by rintro rfl; norm_num at hi)
      (by rintro rfl; norm_num at hi) (by rintro rfl; norm_num at hi)
  let π : Fin 3 → K := ![0, 1, 0]
  have hπ : π ∈ ℒ 3 := by
    simp only [ℒ, degThreeWitnessGrading, show (3 : ℤ) ≠ 1 by decide, ↓reduceIte,
      Submodule.mem_span_singleton]
    exact ⟨1, by simp [π]⟩
  have hΦ : IsCoboundaryOp ℒ 3 (coboundaryOp bracket π) :=
    { map_mem := fun {i u} hu ↦ coboundaryOp_mem hL hπ hu
      comp_self := LinearMap.ext fun u ↦ by
        ext j; fin_cases j <;> simp [coboundaryOp_apply, bracket, degThreeWitnessBracket, π] }
  refine ⟨Fin 3 → K, inferInstance, inferInstance, ℒ, hFD, bracket, π, hΦ, hL, hb, hπ, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [bracket, degThreeWitnessBracket, π]
  · intro h0
    have hval := congrArg (fun f : (Fin 3 → K) →ₗ[K] (Fin 3 → K) ↦ f ![1, 0, 0] 2) h0
    simp [coboundaryOp_apply, bracket, degThreeWitnessBracket, π] at hval
  · rw [alternatingBlockBettiSum_eq_dimSum hb 3 (coboundaryOp bracket π) hΦ,
      alternatingBlockDimSum_eq_sum_Icc_tight hb (by decide)]
    have hbot : ∀ i : ℤ, i ≠ 1 → i ≠ 3 → i ≠ 4 → (Module.finrank K (ℒ i) : ℤ) = 0 := by
      intro i h1 h3 h4
      have hb_i : ℒ i = ⊥ := degThreeWitnessGrading_eq_bot h1 h3 h4
      have : Subsingleton (ℒ i) := hb_i ▸ inferInstanceAs (Subsingleton (⊥ : Submodule K _))
      simp [Module.finrank_zero_of_subsingleton]
    have hd1 : (Module.finrank K (ℒ 1) : ℤ) = 1 := by
      have h : ℒ 1 = Submodule.span K {![1, 0, 0]} := by simp [ℒ, degThreeWitnessGrading]
      rw [h, finrank_span_stdBasis _ (fun hc ↦ by simpa using congrFun hc 0)]
      rfl
    have hd3 : (Module.finrank K (ℒ 3) : ℤ) = 1 := by
      have h : ℒ 3 = Submodule.span K {![0, 1, 0]} := by simp [ℒ, degThreeWitnessGrading]
      rw [h, finrank_span_stdBasis _ (fun hc ↦ by simpa using congrFun hc 1)]
      rfl
    have hd4 : (Module.finrank K (ℒ 4) : ℤ) = 1 := by
      have h : ℒ 4 = Submodule.span K {![0, 0, 1]} := by simp [ℒ, degThreeWitnessGrading]
      rw [h, finrank_span_stdBasis _ (fun hc ↦ by simpa using congrFun hc 2)]
      rfl
    have hsum_k : ∀ k : ℤ, k ≠ 0 → k ≠ 1 → alternatingBlockDimSummand ℒ 3 k = 0 := by
      intro k hk0 hk1
      rw [alternatingBlockDimSummand_apply]
      have hs : (∑ i ∈ Finset.Ico (k * ((3 : ℤ).natAbs : ℤ))
          ((k + 1) * ((3 : ℤ).natAbs : ℤ)), (Module.finrank K (ℒ i) : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have h3 : (((3 : ℤ).natAbs : ℕ) : ℤ) = 3 := rfl
        rw [h3, Finset.mem_Ico] at hi
        exact hbot i (by omega) (by omega) (by omega)
      rw [hs, mul_zero]
    have hk0 : alternatingBlockDimSummand ℒ 3 0 = 1 := by
      rw [alternatingBlockDimSummand_apply]
      have hIco : Finset.Ico ((0 : ℤ) * ((3 : ℤ).natAbs : ℤ))
          (((0 : ℤ) + 1) * ((3 : ℤ).natAbs : ℤ)) = {0, 1, 2} := by decide
      rw [hIco]
      simp [Int.negOnePow_zero, hbot 0 (by decide) (by decide) (by decide), hd1,
        hbot 2 (by decide) (by decide) (by decide)]
    have hk1 : alternatingBlockDimSummand ℒ 3 1 = -2 := by
      rw [alternatingBlockDimSummand_apply]
      have hIco : Finset.Ico ((1 : ℤ) * ((3 : ℤ).natAbs : ℤ))
          (((1 : ℤ) + 1) * ((3 : ℤ).natAbs : ℤ)) = {3, 4, 5} := by decide
      have hp1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
      rw [hIco, hp1]
      simp [hd3, hd4, hbot 5 (by decide) (by decide) (by decide)]
    rw [← Finset.sum_subset (s₁ := {0, 1}) (by decide) fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hsum_k k hk.1 hk.2]
    rw [Finset.sum_pair (by decide), hk0, hk1]
    norm_num

end EulerAndWitness

end Papers.arxiv_2306_17409
