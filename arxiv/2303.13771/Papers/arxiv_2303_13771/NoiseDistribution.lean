module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parastoo Sadeghi, Chien-Hung Chien, "On the
   connection between the ABS perturbation methodology and differential privacy",
   arXiv:2303.13771 (v1), https://arxiv.org/abs/2303.13771. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetric TableBuilder Noise Distribution and Maximum-Entropy Variance Characterization

This module formalizes the system model, counting-query additive noise mechanism, and analytical
derivation of the symmetric Australian Bureau of Statistics (ABS) TableBuilder perturbation noise
distribution from Sadeghi and Chien (`arXiv:2303.13771v1`):

1. **Counting queries and additive noise mechanisms**: unit-sensitivity integer counting queries
   `IsCountingQuery` and independent integer noise mechanisms `additiveNoiseMechanism`.
2. **Symmetric TableBuilder distribution**: symmetric integer support `[-D, D]`, normalizing
   partition function `tableBuilderZ`, normalization constant `tableBuilderNormConst`, real and
   `PMF ℤ` mass functions `tableBuilderPmfReal` and `tableBuilderPMF`, zero-bias symmetry, and
   exact variance `tableBuilderVar`.
3. **Global Shannon maximum-entropy optimality**: closed-form Shannon entropy on `[-D, D]`, bridge
   to `InformationTheory.pmfShannonEntropyReal`, Gibbs-inequality proof that `tableBuilderPmfReal`
   globally maximizes Shannon entropy subject to the second-moment bound `E[Z^2] ≤ V`, and strict
   uniqueness when `γ > 0`.
4. **Variance polynomial and parameter existence/uniqueness**: the sparse variance polynomial
   `variancePoly` in `x = exp (-γ)`, strict monotonicity of `tableBuilderVar` in `γ`, variance
   bounds `0 < V < D (D + 1) / 3` for unimodal symmetric noise (`γ > 0`), unique parameter
   recovery via the intermediate value theorem, and the uniform distribution benchmark at `γ = 0`.

## Main declarations

- `Papers.arxiv_2303_13771.IsCountingQuery`,
  `Papers.arxiv_2303_13771.additiveNoiseMechanism`: counting queries and additive mechanisms.
- `Papers.arxiv_2303_13771.supportInterval`, `Papers.arxiv_2303_13771.tableBuilderZ`,
  `Papers.arxiv_2303_13771.tableBuilderNormConst`,
  `Papers.arxiv_2303_13771.tableBuilderPmfReal`,
  `Papers.arxiv_2303_13771.tableBuilderPMF`: symmetric support and TableBuilder noise PMF.
- `Papers.arxiv_2303_13771.sum_mul_tableBuilderPmfReal_eq_zero`,
  `Papers.arxiv_2303_13771.tableBuilderVar`: zero bias and noise variance.
- `Papers.arxiv_2303_13771.intervalShannonEntropy`,
  `Papers.arxiv_2303_13771.intervalShannonEntropy_eq_pmfShannonEntropyReal`,
  `Papers.arxiv_2303_13771.intervalShannonEntropy_tableBuilder`,
  `Papers.arxiv_2303_13771.tableBuilder_max_entropy`,
  `Papers.arxiv_2303_13771.tableBuilder_max_entropy_eq_iff`: Shannon entropy and global
  maximum-entropy optimality.
- `Papers.arxiv_2303_13771.variancePoly`,
  `Papers.arxiv_2303_13771.tableBuilderVar_eq_iff_variancePoly_eq_zero`,
  `Papers.arxiv_2303_13771.tableBuilderPmfReal_strictAnti_abs_iff`,
  `Papers.arxiv_2303_13771.tableBuilderVar_strictAnti`,
  `Papers.arxiv_2303_13771.tableBuilderVar_zero`,
  `Papers.arxiv_2303_13771.tendsto_tableBuilderVar_atTop`,
  `Papers.arxiv_2303_13771.proposition_1_variance_bounds`,
  `Papers.arxiv_2303_13771.proposition_1_existsUnique_gamma`,
  `Papers.arxiv_2303_13771.proposition_1_iff`,
  `Papers.arxiv_2303_13771.existsUnique_max_entropy_of_var`,
  `Papers.arxiv_2303_13771.tableBuilderPmfReal_zero`,
  `Papers.arxiv_2303_13771.intervalShannonEntropy_zero`,
  `Papers.arxiv_2303_13771.uniform_max_entropy_on_supportInterval`: variance polynomial, strict
  monotonicity, variance range, unique parameter recovery, and uniform benchmark.

## Source correspondence

In `ARXIV.tex` (`arXiv:2303.13771v1`):
- Section 2, Eq. `\eqref{eq:mechanism}`: `IsCountingQuery`,
  `additiveNoiseMechanism`.
- Section 3.1:
  - Eq. `\eqref{ABS:optD}`: `intervalShannonEntropy`, `tableBuilder_max_entropy`,
    `tableBuilder_max_entropy_eq_iff`, `existsUnique_max_entropy_of_var`.
  - Eqs. `\eqref{eq:pz11}`, `\eqref{eq:C1}`: `supportInterval`, `tableBuilderZ`,
    `tableBuilderNormConst`, `tableBuilderPmfReal`, `tableBuilderPMF`,
    `sum_mul_tableBuilderPmfReal_eq_zero`.
  - Eqs. `\eqref{eq:V1}`, `\eqref{eq:gamma1}`, `\eqref{eq:gammax1}`: `tableBuilderVar`,
    `variancePoly`, `tableBuilderVar_eq_iff_variancePoly_eq_zero`.
  - Proposition 1 and uniform benchmark:
    `tableBuilderPmfReal_strictAnti_abs_iff`, `tableBuilderVar_strictAnti`,
    `tableBuilderVar_zero`, `tendsto_tableBuilderVar_atTop`, `proposition_1_variance_bounds`,
    `proposition_1_existsUnique_gamma`, `proposition_1_iff`, `existsUnique_max_entropy_of_var`,
    `tableBuilderPmfReal_zero`, `intervalShannonEntropy_zero`,
    `uniform_max_entropy_on_supportInterval`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Filter Topology

namespace Papers.arxiv_2303_13771

section CountingQueryAndMechanism

/-- A query `q : X → ℤ` is a counting query (unit sensitivity) with respect to dataset
adjacency `Adj` if `|q x - q x'| ≤ 1` for all adjacent datasets `x, x'`. -/
def IsCountingQuery {X : Type*} (Adj : X → X → Prop) (q : X → ℤ) : Prop :=
  ∀ ⦃x x' : X⦄, Adj x x' → |q x - q x'| ≤ 1

/-- Definitional unfolding of `IsCountingQuery`. -/
lemma isCountingQuery_def {X : Type*} (Adj : X → X → Prop) (q : X → ℤ) :
    IsCountingQuery Adj q = ∀ ⦃x x' : X⦄, Adj x x' → |q x - q x'| ≤ 1 := rfl

/-- Characterization of `IsCountingQuery Adj q`. -/
lemma isCountingQuery_iff {X : Type*} (Adj : X → X → Prop) (q : X → ℤ) :
    IsCountingQuery Adj q ↔ ∀ ⦃x x' : X⦄, Adj x x' → |q x - q x'| ≤ 1 := Iff.rfl

/-- Additive discrete noise mechanism `M(x) = q(x) + Z` adding independent integer noise
`Z : PMF ℤ` to the integer-valued query `q : X → ℤ`. -/
noncomputable def additiveNoiseMechanism {X : Type*} (q : X → ℤ) (Z : PMF ℤ) (x : X) :
    PMF ℤ :=
  Z.map (fun z ↦ q x + z)

/-- Definitional unfolding of `additiveNoiseMechanism`. -/
lemma additiveNoiseMechanism_def {X : Type*} (q : X → ℤ) (Z : PMF ℤ) (x : X) :
    additiveNoiseMechanism q Z x = Z.map (fun z ↦ q x + z) := rfl

/-- Pointwise evaluation of `additiveNoiseMechanism q Z x` at output `y : ℤ`. -/
@[simp, grind =]
lemma additiveNoiseMechanism_apply {X : Type*} (q : X → ℤ) (Z : PMF ℤ) (x : X) (y : ℤ) :
    additiveNoiseMechanism q Z x y = Z (y - q x) := by
  classical
  rw [additiveNoiseMechanism_def, PMF.map_apply]
  refine (tsum_eq_single (y - q x) fun z hz ↦ ?_).trans ?_
  · have hne : y ≠ q x + z := fun h ↦ hz (by omega)
    simp [hne]
  · simp

end CountingQueryAndMechanism

section SupportInterval

/-- Symmetric integer support interval `[-D, D] = {-(D : ℤ), ..., (D : ℤ)}`. -/
def supportInterval (D : ℕ) : Finset ℤ := Finset.Icc (-(D : ℤ)) (D : ℤ)

/-- Definitional unfolding of `supportInterval`. -/
lemma supportInterval_def (D : ℕ) :
    supportInterval D = Finset.Icc (-(D : ℤ)) (D : ℤ) := rfl

/-- Membership in `supportInterval D` characterizes integers in `[-(D : ℤ), (D : ℤ)]`. -/
@[simp, grind =]
lemma mem_supportInterval_iff (D : ℕ) (z : ℤ) :
    z ∈ supportInterval D ↔ -(D : ℤ) ≤ z ∧ z ≤ (D : ℤ) :=
  Finset.mem_Icc

/-- Cardinality of `supportInterval D` is `2 * D + 1`. -/
lemma card_supportInterval (D : ℕ) : (supportInterval D).card = 2 * D + 1 := by
  rw [supportInterval_def, Int.card_Icc]
  omega

/-- Zero always belongs to the symmetric support interval `supportInterval D`. -/
lemma zero_mem_supportInterval (D : ℕ) : (0 : ℤ) ∈ supportInterval D := by
  simp

/-- The symmetric support interval `supportInterval D` is closed under negation. -/
lemma neg_mem_supportInterval {D : ℕ} {z : ℤ} (hz : z ∈ supportInterval D) :
    -z ∈ supportInterval D := by
  rw [mem_supportInterval_iff] at hz ⊢
  omega

private lemma sum_supportInterval (D : ℕ) (f : ℤ → ℝ) :
    ∑ z ∈ supportInterval D, f z =
      f 0 + ∑ n ∈ Finset.Icc 1 D, (f (n : ℤ) + f (-(n : ℤ))) := by
  let S_pos : Finset ℤ := (Finset.Icc 1 D).image (fun n : ℕ ↦ (n : ℤ))
  let S_neg : Finset ℤ := (Finset.Icc 1 D).image (fun n : ℕ ↦ -(n : ℤ))
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [S_pos, S_neg, Finset.mem_image, Finset.mem_Icc] at hz₁ hz₂
    omega
  have hzero : (0 : ℤ) ∉ S_pos ∪ S_neg := by
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    omega
  have hdecomp : supportInterval D = insert 0 (S_pos ∪ S_neg) := by
    ext z
    simp only [supportInterval_def, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
      S_pos, S_neg, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · right; right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨n, ⟨hn1, hn2⟩, rfl⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩) <;> omega
  have hinj_pos : Set.InjOn (fun n : ℕ ↦ (n : ℤ)) (Finset.Icc 1 D : Set ℕ) :=
    fun a _ b _ h ↦ Nat.cast_injective h
  have hinj_neg : Set.InjOn (fun n : ℕ ↦ -(n : ℤ)) (Finset.Icc 1 D : Set ℕ) :=
    fun a _ b _ h ↦ Nat.cast_injective (neg_inj.mp h)
  rw [hdecomp, Finset.sum_insert hzero, Finset.sum_union hdisj,
    Finset.sum_image hinj_pos, Finset.sum_image hinj_neg, ← Finset.sum_add_distrib]

end SupportInterval

section TableBuilderPMF

/-- Partition function `Z(γ, D) = 2 ∑_{z=1}^D exp(-γ z^2) + 1` normalizing the symmetric
TableBuilder noise distribution on `[-D, D]`. -/
noncomputable def tableBuilderZ (γ : ℝ) (D : ℕ) : ℝ :=
  2 * (∑ z ∈ Finset.Icc 1 D, Real.exp (-γ * (z : ℝ) ^ 2)) + 1

/-- Definitional unfolding of `tableBuilderZ`. -/
lemma tableBuilderZ_def (γ : ℝ) (D : ℕ) :
    tableBuilderZ γ D = 2 * (∑ z ∈ Finset.Icc 1 D, Real.exp (-γ * (z : ℝ) ^ 2)) + 1 := rfl

/-- The partition function `tableBuilderZ γ D` is always at least `1`. -/
lemma one_le_tableBuilderZ (γ : ℝ) (D : ℕ) : 1 ≤ tableBuilderZ γ D := by
  rw [tableBuilderZ_def]
  have hsum : 0 ≤ ∑ z ∈ Finset.Icc 1 D, Real.exp (-γ * (z : ℝ) ^ 2) :=
    Finset.sum_nonneg fun z _ ↦ (Real.exp_pos _).le
  linarith

/-- The partition function `tableBuilderZ γ D` is strictly positive. -/
lemma tableBuilderZ_pos (γ : ℝ) (D : ℕ) : 0 < tableBuilderZ γ D :=
  lt_of_lt_of_le zero_lt_one (one_le_tableBuilderZ γ D)

/-- At `γ = 0`, `tableBuilderZ 0 D` equals `2 * D + 1`. -/
lemma tableBuilderZ_zero (D : ℕ) : tableBuilderZ 0 D = 2 * (D : ℝ) + 1 := by
  rw [tableBuilderZ_def]
  have hsum : ∑ z ∈ Finset.Icc 1 D, Real.exp (-(0 : ℝ) * (z : ℝ) ^ 2) = (D : ℝ) := by
    simp [Nat.card_Icc]
  rw [hsum]

/-- The sum of `exp(-γ z^2)` over the symmetric interval `supportInterval D` equals
`tableBuilderZ γ D`. -/
lemma sum_exp_supportInterval (γ : ℝ) (D : ℕ) :
    ∑ z ∈ supportInterval D, Real.exp (-γ * (z : ℝ) ^ 2) = tableBuilderZ γ D := by
  rw [sum_supportInterval, tableBuilderZ_def]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, Int.cast_natCast, Int.cast_neg, neg_sq]
  simp_rw [← two_mul]
  rw [← Finset.mul_sum, add_comm]

/-- Normalization constant `C(γ, D) = (tableBuilderZ γ D)⁻¹` of the symmetric TableBuilder
noise distribution. -/
noncomputable def tableBuilderNormConst (γ : ℝ) (D : ℕ) : ℝ :=
  (tableBuilderZ γ D)⁻¹

/-- Definitional unfolding of `tableBuilderNormConst`. -/
lemma tableBuilderNormConst_def (γ : ℝ) (D : ℕ) :
    tableBuilderNormConst γ D = (tableBuilderZ γ D)⁻¹ := rfl

/-- The normalization constant `tableBuilderNormConst γ D` is strictly positive. -/
lemma tableBuilderNormConst_pos (γ : ℝ) (D : ℕ) : 0 < tableBuilderNormConst γ D :=
  inv_pos.mpr (tableBuilderZ_pos γ D)

/-- The normalization constant `tableBuilderNormConst γ D` is at most `1`. -/
lemma tableBuilderNormConst_le_one (γ : ℝ) (D : ℕ) : tableBuilderNormConst γ D ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_tableBuilderZ γ D)

/-- Fractional form `1 / tableBuilderZ γ D` of `tableBuilderNormConst γ D`. -/
lemma tableBuilderNormConst_eq_one_div (γ : ℝ) (D : ℕ) :
    tableBuilderNormConst γ D = 1 / tableBuilderZ γ D :=
  (one_div _).symm

/-- At `γ = 0`, `tableBuilderNormConst 0 D` equals `(2 * D + 1)⁻¹`. -/
lemma tableBuilderNormConst_zero (D : ℕ) :
    tableBuilderNormConst 0 D = (2 * (D : ℝ) + 1)⁻¹ := by
  rw [tableBuilderNormConst_def, tableBuilderZ_zero]

/-- Real-valued probability mass function `p(z) = C exp(-γ z^2)` for `z ∈ [-D, D]` and `0`
otherwise. -/
noncomputable def tableBuilderPmfReal (γ : ℝ) (D : ℕ) (z : ℤ) : ℝ :=
  if z ∈ supportInterval D then tableBuilderNormConst γ D * Real.exp (-γ * (z : ℝ) ^ 2) else 0

/-- Definitional unfolding of `tableBuilderPmfReal`. -/
lemma tableBuilderPmfReal_def (γ : ℝ) (D : ℕ) (z : ℤ) :
    tableBuilderPmfReal γ D z =
      if z ∈ supportInterval D then tableBuilderNormConst γ D * Real.exp (-γ * (z : ℝ) ^ 2)
      else 0 := rfl

/-- Evaluation of `tableBuilderPmfReal γ D z` on `z ∈ supportInterval D`. -/
@[simp, grind =]
lemma tableBuilderPmfReal_of_mem {γ : ℝ} {D : ℕ} {z : ℤ} (hz : z ∈ supportInterval D) :
    tableBuilderPmfReal γ D z = tableBuilderNormConst γ D * Real.exp (-γ * (z : ℝ) ^ 2) := by
  simp [tableBuilderPmfReal_def, hz]

/-- Evaluation of `tableBuilderPmfReal γ D z` outside `supportInterval D`. -/
@[simp, grind =]
lemma tableBuilderPmfReal_of_notMem {γ : ℝ} {D : ℕ} {z : ℤ} (hz : z ∉ supportInterval D) :
    tableBuilderPmfReal γ D z = 0 := by
  simp [tableBuilderPmfReal_def, hz]

/-- Every probability mass `tableBuilderPmfReal γ D z` is nonnegative. -/
lemma tableBuilderPmfReal_nonneg (γ : ℝ) (D : ℕ) (z : ℤ) : 0 ≤ tableBuilderPmfReal γ D z := by
  by_cases hz : z ∈ supportInterval D
  · rw [tableBuilderPmfReal_of_mem hz]
    exact mul_nonneg (tableBuilderNormConst_pos γ D).le (Real.exp_pos _).le
  · rw [tableBuilderPmfReal_of_notMem hz]

/-- On `supportInterval D`, `tableBuilderPmfReal γ D z` is strictly positive. -/
lemma tableBuilderPmfReal_pos_of_mem {γ : ℝ} {D : ℕ} {z : ℤ} (hz : z ∈ supportInterval D) :
    0 < tableBuilderPmfReal γ D z := by
  rw [tableBuilderPmfReal_of_mem hz]
  exact mul_pos (tableBuilderNormConst_pos γ D) (Real.exp_pos _)

/-- Symmetry `p(-z) = p(z)` of the TableBuilder noise mass function. -/
lemma tableBuilderPmfReal_neg (γ : ℝ) (D : ℕ) (z : ℤ) :
    tableBuilderPmfReal γ D (-z) = tableBuilderPmfReal γ D z := by
  by_cases hz : z ∈ supportInterval D
  · rw [tableBuilderPmfReal_of_mem (neg_mem_supportInterval hz), tableBuilderPmfReal_of_mem hz]
    simp
  · have hneg : -z ∉ supportInterval D := fun h ↦ hz (by simpa using neg_mem_supportInterval h)
    rw [tableBuilderPmfReal_of_notMem hneg, tableBuilderPmfReal_of_notMem hz]

/-- The real-valued TableBuilder pmf sums to `1` over `supportInterval D`. -/
lemma sum_tableBuilderPmfReal (γ : ℝ) (D : ℕ) :
    ∑ z ∈ supportInterval D, tableBuilderPmfReal γ D z = 1 := by
  calc
    ∑ z ∈ supportInterval D, tableBuilderPmfReal γ D z
      = ∑ z ∈ supportInterval D, tableBuilderNormConst γ D * Real.exp (-γ * (z : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun _ hz ↦ tableBuilderPmfReal_of_mem hz
    _ = tableBuilderNormConst γ D * ∑ z ∈ supportInterval D, Real.exp (-γ * (z : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ = (tableBuilderZ γ D)⁻¹ * tableBuilderZ γ D := by
        rw [tableBuilderNormConst_def, sum_exp_supportInterval]
    _ = 1 := inv_mul_cancel₀ (tableBuilderZ_pos γ D).ne'

/-- Infinite-sum normalization `HasSum (tableBuilderPmfReal γ D) 1` on `ℤ`. -/
lemma hasSum_tableBuilderPmfReal (γ : ℝ) (D : ℕ) :
    HasSum (tableBuilderPmfReal γ D) 1 :=
  (sum_tableBuilderPmfReal γ D) ▸
    hasSum_sum_of_ne_finset_zero fun _ hz ↦ tableBuilderPmfReal_of_notMem hz

/-- Symmetric TableBuilder noise distribution packaged as a `PMF ℤ`. -/
noncomputable def tableBuilderPMF (γ : ℝ) (D : ℕ) : PMF ℤ :=
  PMF.ofFinset (fun z ↦ ENNReal.ofReal (tableBuilderPmfReal γ D z)) (supportInterval D)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ tableBuilderPmfReal_nonneg γ D z),
        sum_tableBuilderPmfReal, ENNReal.ofReal_one])
    (fun z hz ↦ by simp [hz])

/-- Definitional unfolding of `tableBuilderPMF`. -/
lemma tableBuilderPMF_def (γ : ℝ) (D : ℕ) :
    tableBuilderPMF γ D =
      PMF.ofFinset (fun z ↦ ENNReal.ofReal (tableBuilderPmfReal γ D z)) (supportInterval D)
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ tableBuilderPmfReal_nonneg γ D z),
            sum_tableBuilderPmfReal, ENNReal.ofReal_one])
        (fun z hz ↦ by simp [hz]) := rfl

/-- Pointwise `ℝ≥0∞` evaluation of `tableBuilderPMF γ D`. -/
@[simp, grind =]
lemma tableBuilderPMF_apply (γ : ℝ) (D : ℕ) (z : ℤ) :
    tableBuilderPMF γ D z = ENNReal.ofReal (tableBuilderPmfReal γ D z) := rfl

/-- Real-valued pointwise evaluation `(tableBuilderPMF γ D z).toReal` equals
`tableBuilderPmfReal γ D z`. -/
@[grind =]
lemma toReal_tableBuilderPMF_apply (γ : ℝ) (D : ℕ) (z : ℤ) :
    (tableBuilderPMF γ D z).toReal = tableBuilderPmfReal γ D z :=
  ENNReal.toReal_ofReal (tableBuilderPmfReal_nonneg γ D z)

/-- The support of `tableBuilderPMF γ D` is the symmetric interval `supportInterval D`. -/
@[simp]
lemma support_tableBuilderPMF (γ : ℝ) (D : ℕ) :
    (tableBuilderPMF γ D).support = (supportInterval D : Set ℤ) := by
  ext z
  simp only [PMF.mem_support_iff, tableBuilderPMF_apply, Finset.mem_coe, ne_eq,
    ENNReal.ofReal_eq_zero, not_le]
  exact ⟨fun hz ↦ by_contra fun hmem ↦ (hz.ne' (tableBuilderPmfReal_of_notMem hmem)).elim,
    tableBuilderPmfReal_pos_of_mem⟩

end TableBuilderPMF

section BiasAndVariance

/-- Zero-bias property `∑_{z=-D}^D z p(z) = 0` of the symmetric TableBuilder noise. -/
theorem sum_mul_tableBuilderPmfReal_eq_zero (γ : ℝ) (D : ℕ) :
    ∑ z ∈ supportInterval D, (z : ℝ) * tableBuilderPmfReal γ D z = 0 := by
  rw [sum_supportInterval]
  simp only [Int.cast_zero, zero_mul, Int.cast_natCast, Int.cast_neg, tableBuilderPmfReal_neg]
  simp

/-- Variance `∑_{z=-D}^D z^2 p(z)` of the zero-mean symmetric TableBuilder noise distribution. -/
noncomputable def tableBuilderVar (γ : ℝ) (D : ℕ) : ℝ :=
  ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * tableBuilderPmfReal γ D z

/-- Definitional unfolding of `tableBuilderVar`. -/
lemma tableBuilderVar_def (γ : ℝ) (D : ℕ) :
    tableBuilderVar γ D = ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * tableBuilderPmfReal γ D z := rfl

/-- Half-range identity `Var(γ, D) = 2 C(γ, D) ∑_{z=1}^D z^2 exp(-γ z^2)`. -/
theorem tableBuilderVar_eq_two_mul (γ : ℝ) (D : ℕ) :
    tableBuilderVar γ D =
      2 * tableBuilderNormConst γ D *
        ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2) := by
  rw [tableBuilderVar_def, sum_supportInterval]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add, Int.cast_natCast, Int.cast_neg, neg_sq, tableBuilderPmfReal_neg]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hmem : (n : ℤ) ∈ supportInterval D := by
    rw [Finset.mem_Icc] at hn
    rw [mem_supportInterval_iff]
    omega
  rw [tableBuilderPmfReal_of_mem hmem, Int.cast_natCast]
  ring

/-- The variance `tableBuilderVar γ D` is always nonnegative. -/
lemma tableBuilderVar_nonneg (γ : ℝ) (D : ℕ) : 0 ≤ tableBuilderVar γ D :=
  Finset.sum_nonneg fun z _ ↦ mul_nonneg (sq_nonneg _) (tableBuilderPmfReal_nonneg γ D z)

/-- For `1 ≤ D`, the symmetric TableBuilder noise variance is strictly positive. -/
lemma tableBuilderVar_pos {γ : ℝ} {D : ℕ} (hD : 1 ≤ D) : 0 < tableBuilderVar γ D := by
  rw [tableBuilderVar_eq_two_mul]
  refine mul_pos (mul_pos two_pos (tableBuilderNormConst_pos γ D)) ?_
  have h1 : 1 ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨le_rfl, hD⟩
  have hpos1 : 0 < ((1 : ℕ) : ℝ) ^ 2 * Real.exp (-γ * ((1 : ℕ) : ℝ) ^ 2) := by positivity
  exact lt_of_lt_of_le hpos1
    (Finset.single_le_sum (f := fun z : ℕ ↦ (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2))
      (fun _ _ ↦ by positivity) h1)

end BiasAndVariance

section ShannonEntropyOptimality

/-- Shannon entropy (in nats) `∑_{z=-D}^D -p(z) log p(z)` of a real-valued mass function `p` on
`[-D, D]`. -/
noncomputable def intervalShannonEntropy (D : ℕ) (p : ℤ → ℝ) : ℝ :=
  ∑ z ∈ supportInterval D, Real.negMulLog (p z)

/-- Definitional unfolding of `intervalShannonEntropy`. -/
lemma intervalShannonEntropy_def (D : ℕ) (p : ℤ → ℝ) :
    intervalShannonEntropy D p = ∑ z ∈ supportInterval D, Real.negMulLog (p z) := rfl

/-- Bridge between `intervalShannonEntropy` and `InformationTheory.pmfShannonEntropyReal` for any
`PMF ℤ` whose support is contained in `supportInterval D`. -/
theorem intervalShannonEntropy_eq_pmfShannonEntropyReal (D : ℕ) (P : PMF ℤ)
    (hP : P.support ⊆ (supportInterval D : Set ℤ)) :
    intervalShannonEntropy D (fun z ↦ (P z).toReal) =
      InformationTheory.pmfShannonEntropyReal
        (PMF.ofFintype (fun z : ↥(supportInterval D) ↦ P z.1) (by
          rw [Finset.sum_coe_sort]
          have hsum : ∑' z : ℤ, P z = ∑ z ∈ supportInterval D, P z :=
            tsum_eq_sum fun z hz ↦ (P.apply_eq_zero_iff z).2 fun hmem ↦ hz (hP hmem)
          exact hsum.symm.trans P.tsum_coe)) := by
  rw [intervalShannonEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  exact (Finset.sum_coe_sort (supportInterval D) (fun z ↦ Real.negMulLog (P z).toReal)).symm

/-- Closed-form Shannon entropy `log Z(γ, D) + γ * Var(γ, D)` of the symmetric TableBuilder
noise distribution. -/
theorem intervalShannonEntropy_tableBuilder (γ : ℝ) (D : ℕ) :
    intervalShannonEntropy D (tableBuilderPmfReal γ D) =
      Real.log (tableBuilderZ γ D) + γ * tableBuilderVar γ D := by
  rw [intervalShannonEntropy_def, tableBuilderVar_def]
  have hZ_pos : 0 < tableBuilderZ γ D := tableBuilderZ_pos γ D
  have hterm : ∀ z ∈ supportInterval D,
      Real.negMulLog (tableBuilderPmfReal γ D z) =
        Real.log (tableBuilderZ γ D) * tableBuilderPmfReal γ D z +
          γ * ((z : ℝ) ^ 2 * tableBuilderPmfReal γ D z) := by
    intro z hz
    rw [Real.negMulLog, tableBuilderPmfReal_of_mem hz, tableBuilderNormConst_def,
      Real.log_mul (inv_ne_zero hZ_pos.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_tableBuilderPmfReal, mul_one]

private lemma negMulLog_le_neg_mul_log_add_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ -p * Real.log q + q - p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [hq.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    rw [Real.log_div hq.ne' hp_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    have hdiv : p * (q / p - 1) = q - p := by
      have := hp_pos.ne'
      field_simp
    rw [Real.negMulLog]
    linarith

private lemma negMulLog_eq_neg_mul_log_add_sub_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p = -p * Real.log q + q - p ↔ p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rw [Real.negMulLog]; ring⟩
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp at heq
    linarith
  · by_contra hne
    have hdiv_ne : q / p ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hp_pos.ne').mp h1).symm
    have hlog_ne : Real.log (q / p) ≠ 0 := by
      intro h0
      apply hdiv_ne
      have := congrArg Real.exp h0
      rwa [Real.exp_log (div_pos hq hp_pos), Real.exp_zero] at this
    have hlt : Real.log (q / p) < q / p - 1 := by
      linarith [Real.add_one_lt_exp hlog_ne, Real.exp_log (div_pos hq hp_pos)]
    rw [Real.log_div hq.ne' hp_pos.ne'] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hp_pos
    have hdiv : p * (q / p - 1) = q - p := by
      have := hp_pos.ne'
      field_simp
    rw [Real.negMulLog] at heq
    linarith

private lemma sum_gibbs_upper_eq (γ : ℝ) (D : ℕ) (p : ℤ → ℝ)
    (hp_sum : ∑ z ∈ supportInterval D, p z = 1) :
    ∑ z ∈ supportInterval D,
        (-p z * Real.log (tableBuilderPmfReal γ D z) + tableBuilderPmfReal γ D z - p z) =
      Real.log (tableBuilderZ γ D) + γ * ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z := by
  have hZ_pos : 0 < tableBuilderZ γ D := tableBuilderZ_pos γ D
  have hrewrite : ∀ z ∈ supportInterval D,
      -p z * Real.log (tableBuilderPmfReal γ D z) + tableBuilderPmfReal γ D z - p z =
        (Real.log (tableBuilderZ γ D) * p z + γ * ((z : ℝ) ^ 2 * p z)) +
          tableBuilderPmfReal γ D z - p z := by
    intro z hz
    rw [tableBuilderPmfReal_of_mem hz, tableBuilderNormConst_def,
      Real.log_mul (inv_ne_zero hZ_pos.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, sum_tableBuilderPmfReal]
  ring

/-- Global maximum-entropy optimality of the symmetric TableBuilder noise distribution: for `0 ≤ γ`,
any probability mass function `p` on `[-D, D]` with second moment at most `tableBuilderVar γ D`
has Shannon entropy at most that of `tableBuilderPmfReal γ D`. -/
theorem tableBuilder_max_entropy {γ : ℝ} {D : ℕ} (hγ : 0 ≤ γ) (p : ℤ → ℝ)
    (hp_nonneg : ∀ z ∈ supportInterval D, 0 ≤ p z)
    (hp_sum : ∑ z ∈ supportInterval D, p z = 1)
    (hp_var : ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z ≤ tableBuilderVar γ D) :
    intervalShannonEntropy D p ≤ intervalShannonEntropy D (tableBuilderPmfReal γ D) := by
  have hgibbs : intervalShannonEntropy D p ≤
      ∑ z ∈ supportInterval D,
        (-p z * Real.log (tableBuilderPmfReal γ D z) + tableBuilderPmfReal γ D z - p z) :=
    Finset.sum_le_sum fun z hz ↦
      negMulLog_le_neg_mul_log_add_sub (hp_nonneg z hz) (tableBuilderPmfReal_pos_of_mem hz)
  rw [sum_gibbs_upper_eq γ D p hp_sum] at hgibbs
  rw [intervalShannonEntropy_tableBuilder]
  linarith [mul_le_mul_of_nonneg_left hp_var hγ]

/-- Equality characterization in global maximum-entropy optimality: for `0 < γ`, equality holds
if and only if `p` coincides with `tableBuilderPmfReal γ D` on `supportInterval D` and attains the
variance constraint `tableBuilderVar γ D`. -/
theorem tableBuilder_max_entropy_eq_iff {γ : ℝ} {D : ℕ} (hγ : 0 < γ) (p : ℤ → ℝ)
    (hp_nonneg : ∀ z ∈ supportInterval D, 0 ≤ p z)
    (hp_sum : ∑ z ∈ supportInterval D, p z = 1)
    (hp_var : ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z ≤ tableBuilderVar γ D) :
    intervalShannonEntropy D p = intervalShannonEntropy D (tableBuilderPmfReal γ D) ↔
      (∀ z ∈ supportInterval D, p z = tableBuilderPmfReal γ D z) ∧
        ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z = tableBuilderVar γ D := by
  refine ⟨fun heq ↦ ?_, fun ⟨hp_eq, _⟩ ↦
    Finset.sum_congr rfl fun z hz ↦ by rw [hp_eq z hz]⟩
  have hle_term : ∀ z ∈ supportInterval D,
      Real.negMulLog (p z) ≤
        -p z * Real.log (tableBuilderPmfReal γ D z) + tableBuilderPmfReal γ D z - p z :=
    fun z hz ↦ negMulLog_le_neg_mul_log_add_sub (hp_nonneg z hz) (tableBuilderPmfReal_pos_of_mem hz)
  have hgibbs : intervalShannonEntropy D p ≤
      Real.log (tableBuilderZ γ D) + γ * ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z := by
    rw [← sum_gibbs_upper_eq γ D p hp_sum]
    exact Finset.sum_le_sum hle_term
  have hvar_mul : γ * ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z ≤ γ * tableBuilderVar γ D :=
    mul_le_mul_of_nonneg_left hp_var hγ.le
  rw [intervalShannonEntropy_tableBuilder] at heq
  have hsum_eq : intervalShannonEntropy D p =
      ∑ z ∈ supportInterval D,
        (-p z * Real.log (tableBuilderPmfReal γ D z) + tableBuilderPmfReal γ D z - p z) := by
    rw [sum_gibbs_upper_eq γ D p hp_sum]
    linarith
  have hterm_eq : ∀ z ∈ supportInterval D,
      Real.negMulLog (p z) =
        -p z * Real.log (tableBuilderPmfReal γ D z) + tableBuilderPmfReal γ D z - p z :=
    (Finset.sum_eq_sum_iff_of_le hle_term).mp hsum_eq
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · exact (negMulLog_eq_neg_mul_log_add_sub_iff (hp_nonneg z hz)
      (tableBuilderPmfReal_pos_of_mem hz)).mp (hterm_eq z hz)
  · nlinarith

end ShannonEntropyOptimality

section VariancePolynomialAndProposition1

/-- Sparse variance polynomial `f(x) = ∑_{z=1}^D (2 z^2 - 2 V) x^{z^2} - V` in `x = exp (-γ)`. -/
noncomputable def variancePoly (V : ℝ) (D : ℕ) (x : ℝ) : ℝ :=
  ∑ z ∈ Finset.Icc 1 D, (2 * (z : ℝ) ^ 2 - 2 * V) * x ^ (z ^ 2) - V

/-- Definitional unfolding of `variancePoly`. -/
lemma variancePoly_def (V : ℝ) (D : ℕ) (x : ℝ) :
    variancePoly V D x =
      ∑ z ∈ Finset.Icc 1 D, (2 * (z : ℝ) ^ 2 - 2 * V) * x ^ (z ^ 2) - V := rfl

/-- Evaluation of `variancePoly V D` at `x = 0` gives `-V`. -/
lemma variancePoly_zero (V : ℝ) (D : ℕ) : variancePoly V D 0 = -V := by
  rw [variancePoly_def]
  have hsum : ∑ z ∈ Finset.Icc 1 D, (2 * (z : ℝ) ^ 2 - 2 * V) * (0 : ℝ) ^ (z ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hz1 : 1 ≤ z := (Finset.mem_Icc.mp hz).1
    have hpow : z ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    simp [zero_pow hpow]
  rw [hsum, zero_sub]

private lemma sum_sq_Icc (D : ℕ) :
    ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 = (D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) / 6 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos D), ih]
    push_cast
    ring

/-- Evaluation of `variancePoly V D` at `x = 1` gives `(2 D + 1) (D (D + 1) / 3 - V)`. -/
lemma variancePoly_one (V : ℝ) (D : ℕ) :
    variancePoly V D 1 = (2 * (D : ℝ) + 1) * ((D : ℝ) * ((D : ℝ) + 1) / 3 - V) := by
  rw [variancePoly_def]
  have hrewrite : ∑ z ∈ Finset.Icc 1 D, (2 * (z : ℝ) ^ 2 - 2 * V) * (1 : ℝ) ^ (z ^ 2) =
      2 * (∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2) - 2 * V * (D : ℝ) := by
    have h1 : ∀ z ∈ Finset.Icc 1 D,
        (2 * (z : ℝ) ^ 2 - 2 * V) * (1 : ℝ) ^ (z ^ 2) = 2 * (z : ℝ) ^ 2 - 2 * V := by
      intro z _
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc]
    simp [mul_comm]
  rw [hrewrite, sum_sq_Icc]
  ring

/-- The variance equation `tableBuilderVar γ D = V` holds if and only if `x = exp (-γ)` is a
root of `variancePoly V D`. -/
theorem tableBuilderVar_eq_iff_variancePoly_eq_zero (γ : ℝ) (D : ℕ) (V : ℝ) :
    tableBuilderVar γ D = V ↔ variancePoly V D (Real.exp (-γ)) = 0 := by
  have hZ_pos : 0 < tableBuilderZ γ D := tableBuilderZ_pos γ D
  have hexp_pow : ∀ z : ℕ, (Real.exp (-γ)) ^ (z ^ 2) = Real.exp (-γ * (z : ℝ) ^ 2) := by
    intro z
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [tableBuilderVar_eq_two_mul, tableBuilderNormConst_def, variancePoly_def]
  have hpoly : ∑ z ∈ Finset.Icc 1 D, (2 * (z : ℝ) ^ 2 - 2 * V) * (Real.exp (-γ)) ^ (z ^ 2) - V =
      2 * (∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)) -
        V * tableBuilderZ γ D := by
    have hterm : ∀ z ∈ Finset.Icc 1 D,
        (2 * (z : ℝ) ^ 2 - 2 * V) * (Real.exp (-γ)) ^ (z ^ 2) =
          2 * ((z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)) -
            2 * V * Real.exp (-γ * (z : ℝ) ^ 2) := by
      intro z _
      rw [hexp_pow]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      tableBuilderZ_def]
    ring
  rw [hpoly]
  constructor
  · intro h
    have hmul := congrArg (fun t ↦ tableBuilderZ γ D * t) h
    have hcancel : tableBuilderZ γ D *
        (2 * (tableBuilderZ γ D)⁻¹ *
          ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)) =
        2 * ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2) := by
      calc
        tableBuilderZ γ D *
            (2 * (tableBuilderZ γ D)⁻¹ *
              ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2))
          = (tableBuilderZ γ D * (tableBuilderZ γ D)⁻¹) *
              (2 * ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)) := by ring
        _ = 1 * (2 * ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)) := by
            rw [mul_inv_cancel₀ hZ_pos.ne']
        _ = 2 * ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2) := one_mul _
    linarith
  · intro h
    have heq : 2 * ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2) =
        V * tableBuilderZ γ D := by linarith
    have := hZ_pos.ne'
    calc
      2 * (tableBuilderZ γ D)⁻¹ *
          ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)
        = (tableBuilderZ γ D)⁻¹ *
            (2 * ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)) := by ring
      _ = (tableBuilderZ γ D)⁻¹ * (V * tableBuilderZ γ D) := by rw [heq]
      _ = V := by field_simp

/-- For `1 ≤ D`, the symmetric TableBuilder pmf is strictly decreasing in `|z|` on `[-D, D]`
if and only if `0 < γ`. -/
theorem tableBuilderPmfReal_strictAnti_abs_iff {γ : ℝ} {D : ℕ} (hD : 1 ≤ D) :
    (∀ z₁ ∈ supportInterval D, ∀ z₂ ∈ supportInterval D,
      |z₁| < |z₂| → tableBuilderPmfReal γ D z₂ < tableBuilderPmfReal γ D z₁) ↔ 0 < γ := by
  constructor
  · intro hdec
    have h0 : (0 : ℤ) ∈ supportInterval D := zero_mem_supportInterval D
    have h1 : (1 : ℤ) ∈ supportInterval D := by
      rw [mem_supportInterval_iff]
      omega
    have habs : |(0 : ℤ)| < |(1 : ℤ)| := by norm_num
    have hlt := hdec 0 h0 1 h1 habs
    rw [tableBuilderPmfReal_of_mem h1, tableBuilderPmfReal_of_mem h0] at hlt
    have hexp : Real.exp (-γ * ((1 : ℤ) : ℝ) ^ 2) < Real.exp (-γ * ((0 : ℤ) : ℝ) ^ 2) :=
      lt_of_mul_lt_mul_left hlt (tableBuilderNormConst_pos γ D).le
    rw [Real.exp_lt_exp] at hexp
    simp only [Int.cast_one, one_pow, mul_one, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at hexp
    linarith
  · intro hγ z₁ hz₁ z₂ hz₂ habs
    rw [tableBuilderPmfReal_of_mem hz₂, tableBuilderPmfReal_of_mem hz₁]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (tableBuilderNormConst_pos γ D)
    have habs_r : (|z₁| : ℝ) < (|z₂| : ℝ) := by exact_mod_cast habs
    have habs_nn : 0 ≤ (|z₁| : ℝ) := by positivity
    have hsq : ((|z₁| : ℝ)) ^ 2 < ((|z₂| : ℝ)) ^ 2 := by nlinarith
    have hcast1 : ((|z₁| : ℝ)) ^ 2 = (z₁ : ℝ) ^ 2 := by exact_mod_cast sq_abs z₁
    have hcast2 : ((|z₂| : ℝ)) ^ 2 = (z₂ : ℝ) ^ 2 := by exact_mod_cast sq_abs z₂
    rw [hcast1, hcast2] at hsq
    nlinarith

/-- For `1 ≤ D`, the variance `tableBuilderVar γ D` is strictly decreasing in `γ`. -/
theorem tableBuilderVar_strictAnti {D : ℕ} (hD : 1 ≤ D) :
    StrictAnti (fun γ ↦ tableBuilderVar γ D) := by
  intro γ₁ γ₂ hγ
  let S : Finset ℤ := supportInterval D
  let e₁ : ℤ → ℝ := fun z ↦ Real.exp (-γ₁ * (z : ℝ) ^ 2)
  let e₂ : ℤ → ℝ := fun z ↦ Real.exp (-γ₂ * (z : ℝ) ^ 2)
  have hZ₁_eq : tableBuilderZ γ₁ D = ∑ z ∈ S, e₁ z := (sum_exp_supportInterval γ₁ D).symm
  have hZ₂_eq : tableBuilderZ γ₂ D = ∑ z ∈ S, e₂ z := (sum_exp_supportInterval γ₂ D).symm
  have hZ₁_pos : 0 < ∑ z ∈ S, e₁ z := hZ₁_eq ▸ tableBuilderZ_pos γ₁ D
  have hZ₂_pos : 0 < ∑ z ∈ S, e₂ z := hZ₂_eq ▸ tableBuilderZ_pos γ₂ D
  have hV₁ : tableBuilderVar γ₁ D = (∑ z ∈ S, e₁ z)⁻¹ * ∑ z ∈ S, (z : ℝ) ^ 2 * e₁ z := by
    rw [← hZ₁_eq, tableBuilderVar_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [tableBuilderPmfReal_of_mem hz, tableBuilderNormConst_def]
    dsimp only [e₁]
    ring
  have hV₂ : tableBuilderVar γ₂ D = (∑ z ∈ S, e₂ z)⁻¹ * ∑ z ∈ S, (z : ℝ) ^ 2 * e₂ z := by
    rw [← hZ₂_eq, tableBuilderVar_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [tableBuilderPmfReal_of_mem hz, tableBuilderNormConst_def]
    dsimp only [e₂]
    ring
  let diff : ℝ := ∑ z ∈ S, ∑ w ∈ S, ((z : ℝ) ^ 2 - (w : ℝ) ^ 2) * (e₁ z * e₂ w)
  let term : ℤ → ℤ → ℝ := fun z w ↦ ((z : ℝ) ^ 2 - (w : ℝ) ^ 2) * (e₁ z * e₂ w - e₁ w * e₂ z)
  have hterm_nn : ∀ z w : ℤ, 0 ≤ term z w := by
    intro z w
    dsimp only [term, e₁, e₂]
    rw [← Real.exp_add, ← Real.exp_add]
    rcases lt_trichotomy ((z : ℝ) ^ 2) ((w : ℝ) ^ 2) with hlt | heq | hgt
    · have hexp_lt :
          Real.exp (-γ₁ * (z : ℝ) ^ 2 + -γ₂ * (w : ℝ) ^ 2) <
            Real.exp (-γ₁ * (w : ℝ) ^ 2 + -γ₂ * (z : ℝ) ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp [heq]
    · have hexp_lt :
          Real.exp (-γ₁ * (w : ℝ) ^ 2 + -γ₂ * (z : ℝ) ^ 2) <
            Real.exp (-γ₁ * (z : ℝ) ^ 2 + -γ₂ * (w : ℝ) ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      exact mul_nonneg (by linarith) (by linarith)
  have hterm_10 : 0 < term 1 0 := by
    dsimp only [term, e₁, e₂]
    rw [← Real.exp_add, ← Real.exp_add]
    simp only [Int.cast_one, one_pow, mul_one, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_add, add_zero, one_mul]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have h1_mem : (1 : ℤ) ∈ S := by
    dsimp only [S]
    rw [mem_supportInterval_iff]
    omega
  have h0_mem : (0 : ℤ) ∈ S := zero_mem_supportInterval D
  have hsum_term_pos : 0 < ∑ z ∈ S, ∑ w ∈ S, term z w := by
    have hinner : term 1 0 ≤ ∑ w ∈ S, term 1 w :=
      Finset.single_le_sum (fun w _ ↦ hterm_nn 1 w) h0_mem
    have houter : (∑ w ∈ S, term 1 w) ≤ ∑ z ∈ S, ∑ w ∈ S, term z w :=
      Finset.single_le_sum (fun z _ ↦ Finset.sum_nonneg fun w _ ↦ hterm_nn z w) h1_mem
    linarith
  have hdiff_swap : diff = ∑ z ∈ S, ∑ w ∈ S, ((w : ℝ) ^ 2 - (z : ℝ) ^ 2) * (e₁ w * e₂ z) := by
    dsimp only [diff]
    rw [Finset.sum_comm]
  have htwice : diff + diff = ∑ z ∈ S, ∑ w ∈ S, term z w := by
    calc
      diff + diff
        = (∑ z ∈ S, ∑ w ∈ S, ((w : ℝ) ^ 2 - (z : ℝ) ^ 2) * (e₁ w * e₂ z)) +
            ∑ z ∈ S, ∑ w ∈ S, ((z : ℝ) ^ 2 - (w : ℝ) ^ 2) * (e₁ z * e₂ w) := by
          rw [← hdiff_swap]
      _ = ∑ z ∈ S, ∑ w ∈ S, term z w := by
          dsimp only [term]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          ring
  have hdiff_pos : 0 < diff := by linarith
  have hprod_lt :
      (∑ w ∈ S, (w : ℝ) ^ 2 * e₂ w) * (∑ z ∈ S, e₁ z) <
        (∑ z ∈ S, (z : ℝ) ^ 2 * e₁ z) * (∑ w ∈ S, e₂ w) := by
    have hdiff_eq :
        (∑ z ∈ S, (z : ℝ) ^ 2 * e₁ z) * (∑ w ∈ S, e₂ w) -
          (∑ w ∈ S, (w : ℝ) ^ 2 * e₂ w) * (∑ z ∈ S, e₁ z) = diff := by
      have hp1 : (∑ z ∈ S, (z : ℝ) ^ 2 * e₁ z) * (∑ w ∈ S, e₂ w) =
          ∑ z ∈ S, ∑ w ∈ S, (z : ℝ) ^ 2 * (e₁ z * e₂ w) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring
      have hp2 : (∑ w ∈ S, (w : ℝ) ^ 2 * e₂ w) * (∑ z ∈ S, e₁ z) =
          ∑ z ∈ S, ∑ w ∈ S, (w : ℝ) ^ 2 * (e₁ z * e₂ w) := by
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring
      rw [hp1, hp2]
      dsimp only [diff]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    linarith
  dsimp only
  rw [hV₂, hV₁]
  have h1ne : (∑ z ∈ S, e₁ z) ≠ 0 := hZ₁_pos.ne'
  have h2ne : (∑ z ∈ S, e₂ z) ≠ 0 := hZ₂_pos.ne'
  have hmul := mul_lt_mul_of_pos_left hprod_lt
    (mul_pos (inv_pos.mpr hZ₁_pos) (inv_pos.mpr hZ₂_pos))
  have hl : (∑ z ∈ S, e₁ z)⁻¹ * (∑ z ∈ S, e₂ z)⁻¹ *
      ((∑ w ∈ S, (w : ℝ) ^ 2 * e₂ w) * (∑ z ∈ S, e₁ z)) =
      (∑ z ∈ S, e₂ z)⁻¹ * ∑ z ∈ S, (z : ℝ) ^ 2 * e₂ z := by
    field_simp
  have hr : (∑ z ∈ S, e₁ z)⁻¹ * (∑ z ∈ S, e₂ z)⁻¹ *
      ((∑ z ∈ S, (z : ℝ) ^ 2 * e₁ z) * (∑ w ∈ S, e₂ w)) =
      (∑ z ∈ S, e₁ z)⁻¹ * ∑ z ∈ S, (z : ℝ) ^ 2 * e₁ z := by
    field_simp
  linarith

/-- At `γ = 0`, the variance of the uniform distribution on `[-D, D]` is `D (D + 1) / 3`. -/
theorem tableBuilderVar_zero (D : ℕ) :
    tableBuilderVar 0 D = (D : ℝ) * ((D : ℝ) + 1) / 3 := by
  rw [tableBuilderVar_eq_iff_variancePoly_eq_zero, neg_zero, Real.exp_zero, variancePoly_one]
  ring

/-- As `γ → +∞`, the variance `tableBuilderVar γ D` converges to `0`. -/
theorem tendsto_tableBuilderVar_atTop {D : ℕ} (hD : 1 ≤ D) :
    Tendsto (fun γ ↦ tableBuilderVar γ D) atTop (nhds 0) := by
  let K : ℝ := 2 * ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2
  have hK_nn : 0 ≤ K := mul_nonneg two_pos.le (Finset.sum_nonneg fun z _ ↦ sq_nonneg _)
  have hbound : ∀ᶠ γ : ℝ in atTop, tableBuilderVar γ D ≤ K * Real.exp (-γ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with γ hγ
    rw [tableBuilderVar_eq_two_mul]
    have hsum_le : ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2) ≤
        (∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2) * Real.exp (-γ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hz1 : (1 : ℝ) ≤ (z : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hz).1
      have hz_sq : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
      have hexp_le : Real.exp (-γ * (z : ℝ) ^ 2) ≤ Real.exp (-γ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
    have hnorm_le : 2 * tableBuilderNormConst γ D ≤ 2 := by
      linarith [tableBuilderNormConst_le_one γ D]
    have hsum_nn : 0 ≤ ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2) :=
      Finset.sum_nonneg fun z _ ↦ by positivity
    calc
      2 * tableBuilderNormConst γ D *
          ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2)
        ≤ 2 * ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hnorm_le hsum_nn
      _ ≤ 2 * ((∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2) * Real.exp (-γ)) :=
          mul_le_mul_of_nonneg_left hsum_le two_pos.le
      _ = K * Real.exp (-γ) := by dsimp only [K]; ring
  have hupper : Tendsto (fun γ : ℝ ↦ K * Real.exp (-γ)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun γ ↦ (tableBuilderVar_pos hD).le) hbound

/-- For `1 ≤ D` and `0 < γ`, the symmetric TableBuilder noise variance satisfies
`0 < tableBuilderVar γ D < D (D + 1) / 3`. -/
theorem proposition_1_variance_bounds {D : ℕ} {γ : ℝ} (hD : 1 ≤ D) (hγ : 0 < γ) :
    0 < tableBuilderVar γ D ∧ tableBuilderVar γ D < (D : ℝ) * ((D : ℝ) + 1) / 3 := by
  refine ⟨tableBuilderVar_pos hD, ?_⟩
  rw [← tableBuilderVar_zero D]
  exact tableBuilderVar_strictAnti hD hγ

/-- For `1 ≤ D` and any target variance `0 < V < D (D + 1) / 3`, there exists a unique `γ > 0`
whose symmetric TableBuilder noise distribution has variance `V`. -/
theorem proposition_1_existsUnique_gamma {D : ℕ} {V : ℝ} (hD : 1 ≤ D) (hV_pos : 0 < V)
    (hV_lt : V < (D : ℝ) * ((D : ℝ) + 1) / 3) :
    ∃! γ : ℝ, 0 < γ ∧ tableBuilderVar γ D = V := by
  have hcont : Continuous (variancePoly V D) := by
    have hfn : variancePoly V D =
        fun x ↦ ∑ z ∈ Finset.Icc 1 D, (2 * (z : ℝ) ^ 2 - 2 * V) * x ^ (z ^ 2) - V :=
      funext (variancePoly_def V D)
    rw [hfn]
    refine Continuous.sub ?_ continuous_const
    refine Finset.induction_on (Finset.Icc 1 D) (by simp [continuous_const]) ?_
    intro a s ha ih
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_pow (a ^ 2))).add ih
  have hf0 : variancePoly V D 0 < 0 := by
    rw [variancePoly_zero]
    linarith
  have hf1 : 0 < variancePoly V D 1 := by
    rw [variancePoly_one]
    have h2D : (0 : ℝ) < 2 * (D : ℝ) + 1 := by positivity
    exact mul_pos h2D (by linarith)
  have hmem : (0 : ℝ) ∈ Set.Icc (variancePoly V D 0) (variancePoly V D 1) :=
    ⟨hf0.le, hf1.le⟩
  obtain ⟨x, ⟨hx0, hx1⟩, hx_root⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx0 with rfl | hlt
    · linarith
    · exact hlt
  have hx_lt_one : x < 1 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨-Real.log x, ⟨neg_pos.mpr (Real.log_neg hx_pos hx_lt_one), ?_⟩, ?_⟩
  · rw [tableBuilderVar_eq_iff_variancePoly_eq_zero, neg_neg, Real.exp_log hx_pos]
    exact hx_root
  · intro γ ⟨_, hγ_var⟩
    have hvar_eq : tableBuilderVar (-Real.log x) D = V := by
      rw [tableBuilderVar_eq_iff_variancePoly_eq_zero, neg_neg, Real.exp_log hx_pos]
      exact hx_root
    rcases lt_trichotomy γ (-Real.log x) with hlt | heq | hgt
    · have hanti : tableBuilderVar (-Real.log x) D < tableBuilderVar γ D :=
        tableBuilderVar_strictAnti hD hlt
      exact False.elim (hanti.ne (hvar_eq.trans hγ_var.symm))
    · exact heq
    · have hanti : tableBuilderVar γ D < tableBuilderVar (-Real.log x) D :=
        tableBuilderVar_strictAnti hD hgt
      exact False.elim (hanti.ne (hγ_var.trans hvar_eq.symm))

/-- For `1 ≤ D`, there exists a parameter `γ : ℝ` for which the TableBuilder pmf is strictly
decreasing in `|z|` on `[-D, D]` and has variance `V` if and only if `0 < V < D (D + 1) / 3`. -/
theorem proposition_1_iff {D : ℕ} {V : ℝ} (hD : 1 ≤ D) :
    (∃ γ : ℝ,
      (∀ z₁ ∈ supportInterval D, ∀ z₂ ∈ supportInterval D,
        |z₁| < |z₂| → tableBuilderPmfReal γ D z₂ < tableBuilderPmfReal γ D z₁) ∧
      tableBuilderVar γ D = V) ↔
    0 < V ∧ V < (D : ℝ) * ((D : ℝ) + 1) / 3 := by
  constructor
  · rintro ⟨γ, hdec, rfl⟩
    exact proposition_1_variance_bounds hD ((tableBuilderPmfReal_strictAnti_abs_iff hD).mp hdec)
  · rintro ⟨hV_pos, hV_lt⟩
    obtain ⟨γ, ⟨hγ, hvar⟩, _⟩ := proposition_1_existsUnique_gamma hD hV_pos hV_lt
    exact ⟨γ, (tableBuilderPmfReal_strictAnti_abs_iff hD).mpr hγ, hvar⟩

/-- Uniform distribution benchmark at `γ = 0`: `tableBuilderPmfReal 0 D` assigns probability
`(2 D + 1)⁻¹` to every integer in `[-D, D]`. -/
lemma tableBuilderPmfReal_zero (D : ℕ) (z : ℤ) :
    tableBuilderPmfReal 0 D z = if z ∈ supportInterval D then (2 * (D : ℝ) + 1)⁻¹ else 0 := by
  rw [tableBuilderPmfReal_def]
  split_ifs with hz
  · simp [tableBuilderNormConst_zero]
  · rfl

/-- Uniform distribution benchmark at `γ = 0`: the Shannon entropy of `tableBuilderPmfReal 0 D`
equals `log (2 D + 1)`. -/
theorem intervalShannonEntropy_zero (D : ℕ) :
    intervalShannonEntropy D (tableBuilderPmfReal 0 D) = Real.log (2 * (D : ℝ) + 1) := by
  rw [intervalShannonEntropy_tableBuilder, tableBuilderZ_zero, zero_mul, add_zero]

/-- Among all probability mass functions supported on `[-D, D]`, the uniform distribution achieves
the maximum Shannon entropy `log (2 D + 1)`, with equality if and only if `p` is constant equal to
`(2 D + 1)⁻¹` on `[-D, D]`. -/
theorem uniform_max_entropy_on_supportInterval (D : ℕ) (p : ℤ → ℝ)
    (hp_nonneg : ∀ z ∈ supportInterval D, 0 ≤ p z)
    (hp_sum : ∑ z ∈ supportInterval D, p z = 1) :
    intervalShannonEntropy D p ≤ Real.log (2 * (D : ℝ) + 1) ∧
      (intervalShannonEntropy D p = Real.log (2 * (D : ℝ) + 1) ↔
        ∀ z ∈ supportInterval D, p z = (2 * (D : ℝ) + 1)⁻¹) := by
  let q : ℝ := (2 * (D : ℝ) + 1)⁻¹
  have h2D_pos : 0 < 2 * (D : ℝ) + 1 := by positivity
  have hq_pos : 0 < q := inv_pos.mpr h2D_pos
  have hsum_upper :
      ∑ z ∈ supportInterval D, (-p z * Real.log q + q - p z) =
        Real.log (2 * (D : ℝ) + 1) := by
    have hsplit :
        ∑ z ∈ supportInterval D, (-p z * Real.log q + q - p z) =
          -(∑ z ∈ supportInterval D, p z) * Real.log q +
            (supportInterval D).card • q - ∑ z ∈ supportInterval D, p z := by
      simp_rw [sub_eq_add_neg, neg_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, Finset.sum_const, Finset.sum_neg_distrib]
    rw [hsplit, hp_sum, card_supportInterval, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    dsimp only [q]
    rw [Real.log_inv, mul_inv_cancel₀ h2D_pos.ne']
    ring
  have hle_term : ∀ z ∈ supportInterval D,
      Real.negMulLog (p z) ≤ -p z * Real.log q + q - p z :=
    fun z hz ↦ negMulLog_le_neg_mul_log_add_sub (hp_nonneg z hz) hq_pos
  have hle : intervalShannonEntropy D p ≤ Real.log (2 * (D : ℝ) + 1) := by
    rw [intervalShannonEntropy_def, ← hsum_upper]
    exact Finset.sum_le_sum hle_term
  refine ⟨hle, ?_⟩
  rw [intervalShannonEntropy_def, ← hsum_upper, Finset.sum_eq_sum_iff_of_le hle_term]
  exact ⟨fun h z hz ↦ (negMulLog_eq_neg_mul_log_add_sub_iff (hp_nonneg z hz) hq_pos).mp (h z hz),
    fun h z hz ↦ (negMulLog_eq_neg_mul_log_add_sub_iff (hp_nonneg z hz) hq_pos).mpr (h z hz)⟩

/-- Combined existence, uniqueness, zero bias, target variance, and global Shannon
maximum-entropy optimality for the symmetric TableBuilder noise distribution when `1 ≤ D` and
`0 < V < D (D + 1) / 3`. -/
theorem existsUnique_max_entropy_of_var {D : ℕ} {V : ℝ} (hD : 1 ≤ D)
    (hV_pos : 0 < V) (hV_lt : V < (D : ℝ) * ((D : ℝ) + 1) / 3) :
    ∃! γ : ℝ, 0 < γ ∧
      (∑ z ∈ supportInterval D, (z : ℝ) * tableBuilderPmfReal γ D z = 0) ∧
      tableBuilderVar γ D = V ∧
      (∀ p : ℤ → ℝ,
        (∀ z ∈ supportInterval D, 0 ≤ p z) →
        ∑ z ∈ supportInterval D, p z = 1 →
        ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z ≤ V →
        intervalShannonEntropy D p ≤ intervalShannonEntropy D (tableBuilderPmfReal γ D)) := by
  obtain ⟨γ, ⟨hγ_pos, hγ_var⟩, hγ_uniq⟩ := proposition_1_existsUnique_gamma hD hV_pos hV_lt
  refine ⟨γ, ⟨hγ_pos, sum_mul_tableBuilderPmfReal_eq_zero γ D, hγ_var,
      fun p hp_nn hp_sum hp_var ↦ ?_⟩,
    fun γ' ⟨hγ'_pos, _, hγ'_var, _⟩ ↦ hγ_uniq γ' ⟨hγ'_pos, hγ'_var⟩⟩
  exact tableBuilder_max_entropy hγ_pos.le p hp_nn hp_sum (hγ_var ▸ hp_var)

end VariancePolynomialAndProposition1

end Papers.arxiv_2303_13771
