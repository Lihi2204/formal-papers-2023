module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Complex
   symmetric weighted composition operators on the space $\mathcal{H}^2_2(\mathbb{D})$",
   arXiv:2311.15192, https://arxiv.org/abs/2311.15192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.DiskBridges
public import Papers.arxiv_2311_15192.Space

/-!
# Derivative $H^2$/$A^2$ Characterization of $\mathcal{H}^2_2(\mathbb{D})$ and
$\mathcal{S}^2(\mathbb{D})$ Comparison

Formalizes the Hardy/Bergman derivative norm and inner-product characterization of
$\mathcal{H}^2_2(\mathbb{D})$, the strict inclusion $\mathcal{H}^2_2(\mathbb{D}) \subsetneq
H^2(\mathbb{D})$ of Proposition 2.1, and the counterexample refuting norm equivalence with
$\mathcal{S}^2(\mathbb{D})$ in Molla Basir Ahamed and Taimur Rahman, *Complex symmetric weighted
composition operators on the space $\mathcal{H}^2_2(\mathbb{D})$* (`arXiv:2311.15192`,
`main.tex`, Sections 1–2, lines 75–157):

1. **Derivative $H^2$/$A^2$ norm and inner-product characterization**: continuous embeddings
   `toDiskHardyTwo`, `derivToDiskHardyTwo`, `secondDerivToDiskHardyTwo`, `toDiskBergmanTwo`,
   `derivToDiskBergmanTwo`, `secondDerivToDiskBergmanTwo`, exact norm and inner-product
   identities (`norm_sq_eq_hardy_bergman`, `inner_eq_hardy_bergman`,
   `inner_eq_hardy_bergman_areaIntegral`), `mkOfDerivsInHardyBergman`, and
   `mem_h22_iff_secondDeriv_in_diskHardyTwo`.
2. **Strict inclusion in $H^2(\mathbb{D})$**: `prop_2_1_strict_inclusion`.
3. **Erratum counterexample for $\mathcal{S}^2(\mathbb{D})$ norm equivalence**: `S2Space` with
   weight $1 + n^2$ and `s2ErratumWitness` showing non-inclusion (`erratum_s2_not_subset_h22`)
   and norm inequivalence (`erratum_s2_norm_not_equiv`).

## Main declarations

* `Papers.arxiv_2311_15192.h22Weight_algebraic_eq`, `Papers.arxiv_2311_15192.toDiskHardyTwo`,
  `Papers.arxiv_2311_15192.derivToDiskHardyTwo`,
  `Papers.arxiv_2311_15192.secondDerivToDiskHardyTwo`,
  `Papers.arxiv_2311_15192.toDiskBergmanTwo`,
  `Papers.arxiv_2311_15192.derivToDiskBergmanTwo`,
  `Papers.arxiv_2311_15192.secondDerivToDiskBergmanTwo`,
  `Papers.arxiv_2311_15192.norm_sq_eq_hardy_bergman`,
  `Papers.arxiv_2311_15192.inner_eq_hardy_bergman`,
  `Papers.arxiv_2311_15192.mkOfDerivsInHardyBergman`,
  `Papers.arxiv_2311_15192.mem_h22_iff_secondDeriv_in_diskHardyTwo`.
* `Papers.arxiv_2311_15192.prop_2_1_strict_inclusion`.
* `Papers.arxiv_2311_15192.s2Weight`, `Papers.arxiv_2311_15192.S2Space`,
  `Papers.arxiv_2311_15192.s2DerivToDiskHardyTwo`,
  `Papers.arxiv_2311_15192.s2Norm_equiv_derivHardy`,
  `Papers.arxiv_2311_15192.s2ErratumWitness`,
  `Papers.arxiv_2311_15192.erratum_s2_not_subset_h22`,
  `Papers.arxiv_2311_15192.erratum_s2_norm_not_equiv`.

## Source correspondence

* `main.tex` (Sections 1–2, lines 75–157):
  - Derivative norm and inner-product identities (lines 107–113):
    `h22Weight_algebraic_eq`, `norm_sq_eq_hardy_bergman`, `inner_eq_hardy_bergman`,
    `inner_eq_hardy_bergman_areaIntegral`.
  - Proposition `\label{pro-2.1}` (c) (lines 142–157): `prop_2_1_strict_inclusion`.

## Formalization Notes

* Abstract and Section 1 (`lines 75, 106` of `arXiv:2311.15192`): the source describes
  $\mathcal{H}^2_2(\mathbb{D})$ as an equivalent norm on $\mathcal{S}^2(\mathbb{D})$ (functions
  with $f' \in \mathcal{H}^2(\mathbb{D})$). Because `h22Weight n` grows like $n^4$ while
  `s2Weight n = 1 + n^2` grows like $n^2$, $\mathcal{H}^2_2(\mathbb{D}) \subsetneq
  \mathcal{S}^2(\mathbb{D})$ (`erratum_s2_not_subset_h22`) and the norms are inequivalent even
  on monomials (`erratum_s2_norm_not_equiv`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2311_15192

/-! ### 1. Derivative $H^2$/$A^2$ Norm and Inner-Product Characterization -/

section DerivativeCharacterization

/-- Algebraic decomposition of `h22Weight n` into Hardy and Bergman derivative weights. -/
theorem h22Weight_algebraic_eq (n : ℕ) :
    31 + 41 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 + ((n : ℝ) + 1)⁻¹ +
        49 * (n : ℝ) + 11 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) =
      h22Weight n := by
  rw [h22Weight_def]; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]; ring

private lemma h22Weight_algebraic_complex_eq (n : ℕ) :
    (31 + 41 * (n : ℂ) ^ 2 + (n : ℂ) ^ 2 * ((n : ℂ) - 1) ^ 2 + ((n : ℂ) + 1)⁻¹ +
        49 * (n : ℂ) + 11 * (n : ℂ) ^ 2 * ((n : ℂ) - 1)) = (h22Weight n : ℂ) := by
  rw [h22Weight_def]; push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn]; ring

private lemma weight_11_mul_nonneg (n : ℕ) : 0 ≤ 11 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
  cases n with
  | zero => norm_num
  | succ m =>
    have hm : (0 : ℝ) ≤ (m + 1 : ℕ) - 1 := by push_cast; linarith
    positivity

private lemma norm_nat_add_real (k m : ℕ) : ‖((k : ℂ) + (m : ℂ))‖ = (k : ℝ) + (m : ℝ) := by
  rw [show (k : ℂ) + (m : ℂ) = (((k : ℝ) + (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]

private lemma le_h22Weight_31 (n : ℕ) : (31 : ℝ) ≤ h22Weight n := by
  have h11 := weight_11_mul_nonneg n; rw [← h22Weight_algebraic_eq n]
  linarith [show 0 ≤ 41 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 +
    ((n : ℝ) + 1)⁻¹ + 49 * (n : ℝ) by positivity]

private lemma le_h22Weight_41 (n : ℕ) : 41 * (n : ℝ) ^ 2 ≤ h22Weight n := by
  have h11 := weight_11_mul_nonneg n; rw [← h22Weight_algebraic_eq n]
  linarith [show 0 ≤ 31 + (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 +
    ((n : ℝ) + 1)⁻¹ + 49 * (n : ℝ) by positivity]

private lemma le_h22Weight_sq_pred (n : ℕ) : (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 ≤ h22Weight n := by
  have h11 := weight_11_mul_nonneg n; rw [← h22Weight_algebraic_eq n]
  linarith [show 0 ≤ 31 + 41 * (n : ℝ) ^ 2 + ((n : ℝ) + 1)⁻¹ + 49 * (n : ℝ) by positivity]

private lemma le_h22Weight_bergman (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≤ h22Weight n := by
  have h11 := weight_11_mul_nonneg n; rw [← h22Weight_algebraic_eq n]
  linarith [show 0 ≤ 31 + 41 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 +
    49 * (n : ℝ) by positivity]

private lemma le_h22Weight_49 (n : ℕ) : 49 * (n : ℝ) ≤ h22Weight n := by
  have h11 := weight_11_mul_nonneg n; rw [← h22Weight_algebraic_eq n]
  linarith [show 0 ≤ 31 + 41 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 +
    ((n : ℝ) + 1)⁻¹ by positivity]

private lemma le_h22Weight_11 (n : ℕ) : 11 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ≤ h22Weight n := by
  rw [← h22Weight_algebraic_eq n]
  linarith [show 0 ≤ 31 + 41 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 +
    ((n : ℝ) + 1)⁻¹ + 49 * (n : ℝ) by positivity]

private lemma differentiableOn_deriv_of_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) := hf.deriv isOpen_ball

private lemma differentiableOn_iteratedDeriv_two_of_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (iteratedDeriv 2 f) (ball (0 : ℂ) 1) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  exact (hf.deriv isOpen_ball).deriv isOpen_ball

private lemma coeff_deriv_eq (f : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ) =
      ((k : ℂ) + 1) * (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ)) := by
  rw [← iteratedDeriv_succ' (n := k) (f := f), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hkfac]

private lemma coeff_iteratedDeriv_two_eq (f : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (iteratedDeriv 2 f) 0 / (k.factorial : ℂ) =
      ((k : ℂ) + 2) * ((k : ℂ) + 1) *
        (iteratedDeriv (k + 2) f 0 / ((k + 2).factorial : ℂ)) := by
  have hid : iteratedDeriv k (iteratedDeriv 2 f) = iteratedDeriv (k + 2) f := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      ← iteratedDeriv_succ' (n := k) (f := deriv f),
      ← iteratedDeriv_succ' (n := k + 1) (f := f)]
  rw [hid, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  push_cast
  rw [show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring]
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
  field_simp [hk1, hk2]

private lemma norm_sq_coeff_deriv (f : ℂ → ℂ) (k : ℕ) :
    ‖iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ)‖ ^ 2 =
      ((k : ℝ) + 1) ^ 2 * ‖iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ)‖ ^ 2 := by
  rw [coeff_deriv_eq, norm_mul, mul_pow,
    show ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 by simpa using norm_nat_add_real k 1]

private lemma norm_sq_coeff_secondDeriv (f : ℂ → ℂ) (k : ℕ) :
    ‖iteratedDeriv k (iteratedDeriv 2 f) 0 / (k.factorial : ℂ)‖ ^ 2 =
      ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2 *
        ‖iteratedDeriv (k + 2) f 0 / ((k + 2).factorial : ℂ)‖ ^ 2 := by
  rw [coeff_iteratedDeriv_two_eq, norm_mul, norm_mul, mul_pow, mul_pow,
    show ‖(k : ℂ) + 2‖ = (k : ℝ) + 2 by simpa using norm_nat_add_real k 2,
    show ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 by simpa using norm_nat_add_real k 1]

private lemma summable_shift_one_le_h22 {u : ℕ → ℝ} (hu_nn : ∀ k : ℕ, 0 ≤ u k) (f : H22Space)
    (hle : ∀ k : ℕ, u k ≤ ‖f.coeff (k + 1)‖ ^ 2 * h22Weight (k + 1)) :
    Summable u ∧ (∑' k : ℕ, u k) ≤ ‖f‖ ^ 2 := by
  have hs := ((summable_nat_add_iff 1).mpr f.summable_norm_sq_mul).of_nonneg_of_le hu_nn hle
  refine ⟨hs, (hs.tsum_le_tsum hle ((summable_nat_add_iff 1).mpr f.summable_norm_sq_mul)).trans ?_⟩
  rw [Complex.WeightedHardySpace.norm_sq_eq_tsum, f.summable_norm_sq_mul.tsum_eq_zero_add]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (h22Weight_nonneg 0))

private lemma summable_shift_two_le_h22 {u : ℕ → ℝ} (hu_nn : ∀ k : ℕ, 0 ≤ u k) (f : H22Space)
    (hle : ∀ k : ℕ, u k ≤ ‖f.coeff (k + 2)‖ ^ 2 * h22Weight (k + 2)) :
    Summable u ∧ (∑' k : ℕ, u k) ≤ ‖f‖ ^ 2 := by
  have hs := ((summable_nat_add_iff 2).mpr f.summable_norm_sq_mul).of_nonneg_of_le hu_nn hle
  refine ⟨hs, (hs.tsum_le_tsum hle ((summable_nat_add_iff 2).mpr f.summable_norm_sq_mul)).trans ?_⟩
  rw [Complex.WeightedHardySpace.norm_sq_eq_tsum, f.summable_norm_sq_mul.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr f.summable_norm_sq_mul).tsum_eq_zero_add]
  have hshift : (∑' k : ℕ, ‖f.coeff (k + 1 + 1)‖ ^ 2 * h22Weight (k + 1 + 1)) =
      ∑' k : ℕ, ‖f.coeff (k + 2)‖ ^ 2 * h22Weight (k + 2) :=
    tsum_congr fun k ↦ by ring_nf
  rw [hshift]
  linarith [mul_nonneg (sq_nonneg ‖f.coeff 0‖) (h22Weight_nonneg 0),
    mul_nonneg (sq_nonneg ‖f.coeff (0 + 1)‖) (h22Weight_nonneg 1)]

private lemma hardy_terms_bound_h22 (f : H22Space) :
    (Summable fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * (1 : ℝ)) ∧
    (∑' n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * (1 : ℝ)) ≤ ‖f‖ ^ 2 := by
  have hle : ∀ n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * (1 : ℝ) ≤
      ‖f.coeff n‖ ^ 2 * h22Weight n := fun n ↦ by
    rw [mul_one, ← f.coeff_eq_iteratedDeriv n]
    exact le_mul_of_one_le_right (sq_nonneg _)
      ((by norm_num : (1 : ℝ) ≤ 31).trans (le_h22Weight_31 n))
  have hs := f.summable_norm_sq_mul.of_nonneg_of_le (fun _ ↦ by positivity) hle
  rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
  exact ⟨hs, hs.tsum_le_tsum hle f.summable_norm_sq_mul⟩

private lemma deriv_hardy_terms_bound_h22 (f : H22Space) :
    (Summable fun k : ℕ ↦
      ‖iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ)‖ ^ 2 * (1 : ℝ)) ∧
    (∑' k : ℕ, ‖iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ)‖ ^ 2 * (1 : ℝ)) ≤ ‖f‖ ^ 2 := by
  refine summable_shift_one_le_h22 (fun _ ↦ by positivity) f fun k ↦ ?_
  rw [mul_one, norm_sq_coeff_deriv, ← f.coeff_eq_iteratedDeriv (k + 1), mul_comm]
  have hw : ((k : ℝ) + 1) ^ 2 ≤ h22Weight (k + 1) :=
    (by push_cast; linarith [sq_nonneg ((k : ℝ) + 1)] :
      ((k : ℝ) + 1) ^ 2 ≤ 41 * ((k + 1 : ℕ) : ℝ) ^ 2).trans (le_h22Weight_41 (k + 1))
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

private lemma secondDeriv_hardy_terms_bound_h22 (f : H22Space) :
    (Summable fun k : ℕ ↦
      ‖iteratedDeriv k (iteratedDeriv 2 f) 0 / (k.factorial : ℂ)‖ ^ 2 * (1 : ℝ)) ∧
    (∑' k : ℕ, ‖iteratedDeriv k (iteratedDeriv 2 f) 0 / (k.factorial : ℂ)‖ ^ 2 * (1 : ℝ)) ≤
      ‖f‖ ^ 2 := by
  refine summable_shift_two_le_h22 (fun _ ↦ by positivity) f fun k ↦ ?_
  rw [mul_one, norm_sq_coeff_secondDeriv, ← f.coeff_eq_iteratedDeriv (k + 2), mul_comm]
  have hw : ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ h22Weight (k + 2) := by
    convert le_h22Weight_sq_pred (k + 2) using 1; push_cast; ring
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

private lemma bergman_terms_bound_h22 (f : H22Space) :
    (Summable fun n : ℕ ↦
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * ((n : ℝ) + 1)⁻¹) ∧
    (∑' n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * ((n : ℝ) + 1)⁻¹) ≤ ‖f‖ ^ 2 := by
  have hle : ∀ n : ℕ, ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * ((n : ℝ) + 1)⁻¹ ≤
      ‖f.coeff n‖ ^ 2 * h22Weight n := fun n ↦ by
    rw [← f.coeff_eq_iteratedDeriv n]
    exact mul_le_mul_of_nonneg_left (le_h22Weight_bergman n) (sq_nonneg _)
  have hs := f.summable_norm_sq_mul.of_nonneg_of_le (fun _ ↦ by positivity) hle
  rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
  exact ⟨hs, hs.tsum_le_tsum hle f.summable_norm_sq_mul⟩

private lemma deriv_bergman_terms_bound_h22 (f : H22Space) :
    (Summable fun k : ℕ ↦
      ‖iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ)‖ ^ 2 * ((k : ℝ) + 1)⁻¹) ∧
    (∑' k : ℕ, ‖iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ)‖ ^ 2 * ((k : ℝ) + 1)⁻¹) ≤
      ‖f‖ ^ 2 := by
  refine summable_shift_one_le_h22 (fun _ ↦ by positivity) f fun k ↦ ?_
  rw [norm_sq_coeff_deriv, ← f.coeff_eq_iteratedDeriv (k + 1)]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((k : ℝ) + 1) ^ 2 * ‖f.coeff (k + 1)‖ ^ 2 * ((k : ℝ) + 1)⁻¹ =
      ‖f.coeff (k + 1)‖ ^ 2 * ((k : ℝ) + 1) by field_simp [hk1]]
  have hw : (k : ℝ) + 1 ≤ h22Weight (k + 1) :=
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k] :
      (k : ℝ) + 1 ≤ 49 * ((k + 1 : ℕ) : ℝ)).trans (le_h22Weight_49 (k + 1))
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

private lemma secondDeriv_bergman_terms_bound_h22 (f : H22Space) :
    (Summable fun k : ℕ ↦
      ‖iteratedDeriv k (iteratedDeriv 2 f) 0 / (k.factorial : ℂ)‖ ^ 2 * ((k : ℝ) + 1)⁻¹) ∧
    (∑' k : ℕ, ‖iteratedDeriv k (iteratedDeriv 2 f) 0 / (k.factorial : ℂ)‖ ^ 2 *
      ((k : ℝ) + 1)⁻¹) ≤ ‖f‖ ^ 2 := by
  refine summable_shift_two_le_h22 (fun _ ↦ by positivity) f fun k ↦ ?_
  rw [norm_sq_coeff_secondDeriv, ← f.coeff_eq_iteratedDeriv (k + 2)]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2 * ‖f.coeff (k + 2)‖ ^ 2 * ((k : ℝ) + 1)⁻¹ =
      ‖f.coeff (k + 2)‖ ^ 2 * (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1)) by field_simp [hk1]]
  have hw : ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ≤ h22Weight (k + 2) := by
    have h1 : ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ≤
        11 * ((k + 2 : ℕ) : ℝ) ^ 2 * (((k + 2 : ℕ) : ℝ) - 1) := by
      push_cast; linarith [show 0 ≤ ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) by positivity]
    exact h1.trans (le_h22Weight_11 (k + 2))
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

private lemma norm_symm_mkHardy_le {w : ℕ → ℝ} [Complex.IsDiscWeight w]
    (f : Complex.WeightedHardySpace w) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hs : Summable fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * (1 : ℝ))
    (hle : (∑' n : ℕ, ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * (1 : ℝ)) ≤ ‖f‖ ^ 2) :
    ‖Complex.WeightedHardySpace.diskHardyTwoEquiv.symm
      (Complex.WeightedHardySpace.ofHolomorphicOn (β := fun _ : ℕ ↦ (1 : ℝ)) g hg hs)‖ ≤
        1 * ‖f‖ := by
  rw [LinearIsometryEquiv.norm_map, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
  rwa [tsum_congr fun n ↦ by rw [Complex.WeightedHardySpace.coeff_ofHolomorphicOn]]

private lemma norm_symm_mkBergman_le {w : ℕ → ℝ} [Complex.IsDiscWeight w]
    (f : Complex.WeightedHardySpace w) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hs : Summable fun n : ℕ ↦
      ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * ((n : ℝ) + 1)⁻¹)
    (hle : (∑' n : ℕ, ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * ((n : ℝ) + 1)⁻¹) ≤
      ‖f‖ ^ 2) :
    ‖Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm
      (Complex.WeightedHardySpace.ofHolomorphicOn
        (β := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) g hg hs)‖ ≤ 1 * ‖f‖ := by
  rw [LinearIsometryEquiv.norm_map, one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
  rwa [tsum_congr fun n ↦ by rw [Complex.WeightedHardySpace.coeff_ofHolomorphicOn]]

private lemma deriv_add_on_ball {w : ℕ → ℝ} [Complex.IsDiscWeight w]
    (f g : Complex.WeightedHardySpace w) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun w ↦ (f + g) w) z = deriv f z + deriv g z :=
  deriv_add (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
    (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))

private lemma deriv_smul_on_ball {w : ℕ → ℝ} [Complex.IsDiscWeight w]
    (c : ℂ) (f : Complex.WeightedHardySpace w)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun w ↦ (c • f) w) z = c * deriv f z :=
  deriv_const_mul c (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))

private lemma iteratedDeriv_two_add_on_ball (f g : H22Space) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (fun w ↦ (f + g) w) z = iteratedDeriv 2 f z + iteratedDeriv 2 g z :=
  iteratedDeriv_add ((f.analyticOnNhd z hz).contDiffAt.of_le le_top)
    ((g.analyticOnNhd z hz).contDiffAt.of_le le_top)

/-- Continuous inclusion $f \mapsto f$ from `H22Space` into `Complex.DiskHardySpace 2`. -/
def toDiskHardyTwo : H22Space →L[ℂ] Complex.DiskHardySpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Complex.WeightedHardySpace.diskHardyTwoEquiv.symm
        (Complex.WeightedHardySpace.ofHolomorphicOn (β := fun _ : ℕ ↦ (1 : ℝ)) f
          f.differentiableOn (by exact (hardy_terms_bound_h22 f).1))
      map_add' := fun _ _ ↦ Complex.DiskHardySpace.ext fun z hz ↦ by simp [hz]
      map_smul' := fun _ _ ↦ Complex.DiskHardySpace.ext fun z hz ↦ by simp [hz] }
    1 fun f ↦ by
      exact norm_symm_mkHardy_le f f f.differentiableOn (hardy_terms_bound_h22 f).1
        (hardy_terms_bound_h22 f).2

/-- Continuous derivative operator $f \mapsto f'$ from `H22Space` into `Complex.DiskHardySpace 2`.
-/
def derivToDiskHardyTwo : H22Space →L[ℂ] Complex.DiskHardySpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Complex.WeightedHardySpace.diskHardyTwoEquiv.symm
        (Complex.WeightedHardySpace.ofHolomorphicOn (β := fun _ : ℕ ↦ (1 : ℝ)) (deriv f)
          (by exact differentiableOn_deriv_of_ball f.differentiableOn)
          (by exact (deriv_hardy_terms_bound_h22 f).1))
      map_add' := fun f g ↦ Complex.DiskHardySpace.ext fun z hz ↦ by
        simp only [Complex.WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun,
          Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          Complex.DiskHardySpace.add_apply]
        exact deriv_add_on_ball f g hz
      map_smul' := fun c f ↦ Complex.DiskHardySpace.ext fun z hz ↦ by
        simp only [Complex.WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun,
          Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          RingHom.id_apply, Complex.DiskHardySpace.smul_apply]
        exact deriv_smul_on_ball c f hz }
    1 fun f ↦ by
      exact norm_symm_mkHardy_le f (deriv f) (differentiableOn_deriv_of_ball f.differentiableOn)
        (deriv_hardy_terms_bound_h22 f).1 (deriv_hardy_terms_bound_h22 f).2

/-- Continuous second-derivative operator $f \mapsto f''$ from `H22Space` into
`Complex.DiskHardySpace 2`. -/
def secondDerivToDiskHardyTwo : H22Space →L[ℂ] Complex.DiskHardySpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Complex.WeightedHardySpace.diskHardyTwoEquiv.symm
        (Complex.WeightedHardySpace.ofHolomorphicOn (β := fun _ : ℕ ↦ (1 : ℝ))
          (iteratedDeriv 2 f)
          (by exact differentiableOn_iteratedDeriv_two_of_ball f.differentiableOn)
          (by exact (secondDeriv_hardy_terms_bound_h22 f).1))
      map_add' := fun f g ↦ Complex.DiskHardySpace.ext fun z hz ↦ by
        simp only [Complex.WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun,
          Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          Complex.DiskHardySpace.add_apply]
        exact iteratedDeriv_two_add_on_ball f g hz
      map_smul' := fun c f ↦ Complex.DiskHardySpace.ext fun z hz ↦ by
        simp only [Complex.WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun,
          Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          RingHom.id_apply, Complex.DiskHardySpace.smul_apply]
        exact iteratedDeriv_const_mul_field (n := 2) c (f := (f : ℂ → ℂ)) (x := z) }
    1 fun f ↦ by
      exact norm_symm_mkHardy_le f (iteratedDeriv 2 f)
        (differentiableOn_iteratedDeriv_two_of_ball f.differentiableOn)
        (secondDeriv_hardy_terms_bound_h22 f).1 (secondDeriv_hardy_terms_bound_h22 f).2

/-- Continuous inclusion $f \mapsto f$ from `H22Space` into `Complex.DiskBergmanSpace 2`. -/
def toDiskBergmanTwo : H22Space →L[ℂ] Complex.DiskBergmanSpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm
        (Complex.WeightedHardySpace.ofHolomorphicOn (β := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) f
          f.differentiableOn (by exact (bergman_terms_bound_h22 f).1))
      map_add' := fun _ _ ↦ Complex.DiskBergmanSpace.ext fun z hz ↦ by simp [hz]
      map_smul' := fun _ _ ↦ Complex.DiskBergmanSpace.ext fun z hz ↦ by simp [hz] }
    1 fun f ↦ by
      exact norm_symm_mkBergman_le f f f.differentiableOn (bergman_terms_bound_h22 f).1
        (bergman_terms_bound_h22 f).2

/-- Continuous derivative operator $f \mapsto f'$ from `H22Space` into `Complex.DiskBergmanSpace 2`.
-/
def derivToDiskBergmanTwo : H22Space →L[ℂ] Complex.DiskBergmanSpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm
        (Complex.WeightedHardySpace.ofHolomorphicOn (β := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
          (deriv f) (by exact differentiableOn_deriv_of_ball f.differentiableOn)
          (by exact (deriv_bergman_terms_bound_h22 f).1))
      map_add' := fun f g ↦ Complex.DiskBergmanSpace.ext fun z hz ↦ by
        simp only [Complex.WeightedHardySpace.diskBergmanTwoEquiv_symm_apply_fun,
          Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          Complex.DiskBergmanSpace.add_apply]
        exact deriv_add_on_ball f g hz
      map_smul' := fun c f ↦ Complex.DiskBergmanSpace.ext fun z hz ↦ by
        simp only [Complex.WeightedHardySpace.diskBergmanTwoEquiv_symm_apply_fun,
          Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          RingHom.id_apply, Complex.DiskBergmanSpace.smul_apply]
        exact deriv_smul_on_ball c f hz }
    1 fun f ↦ by
      exact norm_symm_mkBergman_le f (deriv f) (differentiableOn_deriv_of_ball f.differentiableOn)
        (deriv_bergman_terms_bound_h22 f).1 (deriv_bergman_terms_bound_h22 f).2

/-- Continuous second-derivative operator $f \mapsto f''$ from `H22Space` into
`Complex.DiskBergmanSpace 2`. -/
def secondDerivToDiskBergmanTwo : H22Space →L[ℂ] Complex.DiskBergmanSpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm
        (Complex.WeightedHardySpace.ofHolomorphicOn (β := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
          (iteratedDeriv 2 f)
          (by exact differentiableOn_iteratedDeriv_two_of_ball f.differentiableOn)
          (by exact (secondDeriv_bergman_terms_bound_h22 f).1))
      map_add' := fun f g ↦ Complex.DiskBergmanSpace.ext fun z hz ↦ by
        simp only [Complex.WeightedHardySpace.diskBergmanTwoEquiv_symm_apply_fun,
          Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          Complex.DiskBergmanSpace.add_apply]
        exact iteratedDeriv_two_add_on_ball f g hz
      map_smul' := fun c f ↦ Complex.DiskBergmanSpace.ext fun z hz ↦ by
        simp only [Complex.WeightedHardySpace.diskBergmanTwoEquiv_symm_apply_fun,
          Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          RingHom.id_apply, Complex.DiskBergmanSpace.smul_apply]
        exact iteratedDeriv_const_mul_field (n := 2) c (f := (f : ℂ → ℂ)) (x := z) }
    1 fun f ↦ by
      exact norm_symm_mkBergman_le f (iteratedDeriv 2 f)
        (differentiableOn_iteratedDeriv_two_of_ball f.differentiableOn)
        (secondDeriv_bergman_terms_bound_h22 f).1 (secondDeriv_bergman_terms_bound_h22 f).2

/-- Pointwise evaluation of `toDiskHardyTwo f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem toDiskHardyTwo_apply_of_mem (f : H22Space) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : toDiskHardyTwo f z = f z := by
  change Complex.WeightedHardySpace.diskHardyTwoEquiv.symm _ z = f z; simp [hz]

/-- Pointwise evaluation of `derivToDiskHardyTwo f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem derivToDiskHardyTwo_apply_of_mem (f : H22Space) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : derivToDiskHardyTwo f z = deriv f z := by
  change Complex.WeightedHardySpace.diskHardyTwoEquiv.symm _ z = deriv f z; simp [hz]

/-- Pointwise evaluation of `secondDerivToDiskHardyTwo f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem secondDerivToDiskHardyTwo_apply_of_mem (f : H22Space) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : secondDerivToDiskHardyTwo f z = iteratedDeriv 2 f z := by
  change Complex.WeightedHardySpace.diskHardyTwoEquiv.symm _ z = iteratedDeriv 2 f z; simp [hz]

/-- Pointwise evaluation of `toDiskBergmanTwo f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem toDiskBergmanTwo_apply_of_mem (f : H22Space) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : toDiskBergmanTwo f z = f z := by
  change Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm _ z = f z; simp [hz]

/-- Pointwise evaluation of `derivToDiskBergmanTwo f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem derivToDiskBergmanTwo_apply_of_mem (f : H22Space) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : derivToDiskBergmanTwo f z = deriv f z := by
  change Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm _ z = deriv f z; simp [hz]

/-- Pointwise evaluation of `secondDerivToDiskBergmanTwo f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem secondDerivToDiskBergmanTwo_apply_of_mem (f : H22Space) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : secondDerivToDiskBergmanTwo f z = iteratedDeriv 2 f z := by
  change WeightedHardySpace.diskBergmanTwoEquiv.symm _ z = iteratedDeriv 2 f z; simp [hz]

/-- The inclusion `toDiskHardyTwo : H22Space →L[ℂ] Complex.DiskHardySpace 2` is injective. -/
theorem toDiskHardyTwo_injective : Function.Injective toDiskHardyTwo := by
  intro f g hfg; ext z hz
  have hval := congrArg (fun u : Complex.DiskHardySpace 2 ↦ u z) hfg
  simpa [hz] using hval

/-- Taylor coefficients of `toDiskHardyTwo f` agree with those of `f`. -/
theorem coeff_toDiskHardyTwo (f : H22Space) (n : ℕ) :
    (Complex.WeightedHardySpace.diskHardyTwoEquiv (toDiskHardyTwo f)).coeff n =
      f.coeff n := by
  change (Complex.WeightedHardySpace.diskHardyTwoEquiv
    (Complex.WeightedHardySpace.diskHardyTwoEquiv.symm _)).coeff n = _
  rw [LinearIsometryEquiv.apply_symm_apply,
    Complex.WeightedHardySpace.coeff_ofHolomorphicOn,
    f.coeff_eq_iteratedDeriv n]

/-- Taylor coefficient shift identity for `derivToDiskHardyTwo f`. -/
theorem coeff_derivToDiskHardyTwo (f : H22Space) (n : ℕ) :
    (Complex.WeightedHardySpace.diskHardyTwoEquiv (derivToDiskHardyTwo f)).coeff n =
      ((n : ℂ) + 1) * f.coeff (n + 1) := by
  change (Complex.WeightedHardySpace.diskHardyTwoEquiv
    (Complex.WeightedHardySpace.diskHardyTwoEquiv.symm _)).coeff n = _
  rw [LinearIsometryEquiv.apply_symm_apply,
    Complex.WeightedHardySpace.coeff_ofHolomorphicOn,
    coeff_deriv_eq, f.coeff_eq_iteratedDeriv (n + 1)]

/-- Taylor coefficient shift identity for `secondDerivToDiskHardyTwo f`. -/
theorem coeff_secondDerivToDiskHardyTwo (f : H22Space) (n : ℕ) :
    (Complex.WeightedHardySpace.diskHardyTwoEquiv
      (secondDerivToDiskHardyTwo f)).coeff n =
        ((n : ℂ) + 2) * ((n : ℂ) + 1) * f.coeff (n + 2) := by
  change (Complex.WeightedHardySpace.diskHardyTwoEquiv
    (Complex.WeightedHardySpace.diskHardyTwoEquiv.symm _)).coeff n = _
  rw [LinearIsometryEquiv.apply_symm_apply,
    Complex.WeightedHardySpace.coeff_ofHolomorphicOn,
    coeff_iteratedDeriv_two_eq, f.coeff_eq_iteratedDeriv (n + 2)]

/-- Taylor coefficients of `toDiskBergmanTwo f` agree with those of `f`. -/
theorem coeff_toDiskBergmanTwo (f : H22Space) (n : ℕ) :
    (Complex.WeightedHardySpace.diskBergmanTwoEquiv (toDiskBergmanTwo f)).coeff n =
      f.coeff n := by
  change (Complex.WeightedHardySpace.diskBergmanTwoEquiv
    (Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm _)).coeff n = _
  rw [LinearIsometryEquiv.apply_symm_apply,
    Complex.WeightedHardySpace.coeff_ofHolomorphicOn,
    f.coeff_eq_iteratedDeriv n]

/-- Taylor coefficient shift identity for `derivToDiskBergmanTwo f`. -/
theorem coeff_derivToDiskBergmanTwo (f : H22Space) (n : ℕ) :
    (Complex.WeightedHardySpace.diskBergmanTwoEquiv (derivToDiskBergmanTwo f)).coeff n =
      ((n : ℂ) + 1) * f.coeff (n + 1) := by
  change (Complex.WeightedHardySpace.diskBergmanTwoEquiv
    (Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm _)).coeff n = _
  rw [LinearIsometryEquiv.apply_symm_apply,
    Complex.WeightedHardySpace.coeff_ofHolomorphicOn,
    coeff_deriv_eq, f.coeff_eq_iteratedDeriv (n + 1)]

/-- Taylor coefficient shift identity for `secondDerivToDiskBergmanTwo f`. -/
theorem coeff_secondDerivToDiskBergmanTwo (f : H22Space) (n : ℕ) :
    (Complex.WeightedHardySpace.diskBergmanTwoEquiv
      (secondDerivToDiskBergmanTwo f)).coeff n =
        ((n : ℂ) + 2) * ((n : ℂ) + 1) * f.coeff (n + 2) := by
  change (Complex.WeightedHardySpace.diskBergmanTwoEquiv
    (Complex.WeightedHardySpace.diskBergmanTwoEquiv.symm _)).coeff n = _
  rw [LinearIsometryEquiv.apply_symm_apply,
    Complex.WeightedHardySpace.coeff_ofHolomorphicOn,
    coeff_iteratedDeriv_two_eq, f.coeff_eq_iteratedDeriv (n + 2)]

private lemma summable_weighted_inner_term (f g : H22Space) {c : ℕ → ℝ}
    (hc_nn : ∀ n : ℕ, 0 ≤ c n) (hc : ∀ n : ℕ, c n ≤ h22Weight n) :
    Summable fun n : ℕ ↦ (c n : ℂ) * star (f.coeff n) * g.coeff n := by
  refine ((f.summable_norm_sq_mul.add g.summable_norm_sq_mul).div_const 2).of_norm_bounded
    fun n ↦ ?_
  have hnorm : ‖(c n : ℂ) * star (f.coeff n) * g.coeff n‖ ≤
      (‖f.coeff n‖ * ‖g.coeff n‖) * h22Weight n := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hc_nn n), norm_star,
      show c n * ‖f.coeff n‖ * ‖g.coeff n‖ = (‖f.coeff n‖ * ‖g.coeff n‖) * c n by ring]
    exact mul_le_mul_of_nonneg_left (hc n)
      (mul_nonneg (norm_nonneg (f.coeff n)) (norm_nonneg (g.coeff n)))
  have hamgm : ‖f.coeff n‖ * ‖g.coeff n‖ ≤
      (‖f.coeff n‖ ^ 2 + ‖g.coeff n‖ ^ 2) / 2 := by
    linarith [sq_nonneg (‖f.coeff n‖ - ‖g.coeff n‖)]
  calc
    ‖(c n : ℂ) * star (f.coeff n) * g.coeff n‖
        ≤ ((‖f.coeff n‖ ^ 2 + ‖g.coeff n‖ ^ 2) / 2) * h22Weight n :=
          hnorm.trans (mul_le_mul_of_nonneg_right hamgm (h22Weight_nonneg n))
    _ = (‖f.coeff n‖ ^ 2 * h22Weight n + ‖g.coeff n‖ ^ 2 * h22Weight n) / 2 := by ring

private lemma tsum_shift_one_eq {u : ℕ → ℂ} (h0 : u 0 = 0) (hs : Summable u) :
    (∑' k : ℕ, u (k + 1)) = ∑' n : ℕ, u n := by rw [hs.tsum_eq_zero_add, h0, zero_add]

private lemma tsum_shift_two_eq {u : ℕ → ℂ} (h0 : u 0 = 0) (h1 : u 1 = 0) (hs : Summable u) :
    (∑' k : ℕ, u (k + 2)) = ∑' n : ℕ, u n := by
  rw [hs.tsum_eq_zero_add, h0, zero_add,
    ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add, h1, zero_add]

/-- Exact inner-product expansion on `H22Space` in terms of Hardy and Bergman inner products
of $f$, $f'$, and $f''$. -/
theorem inner_eq_hardy_bergman (f g : H22Space) :
    ⟪f, g⟫_ℂ =
      31 * ⟪WeightedHardySpace.diskHardyTwoEquiv (toDiskHardyTwo f),
        WeightedHardySpace.diskHardyTwoEquiv (toDiskHardyTwo g)⟫_ℂ +
      41 * ⟪WeightedHardySpace.diskHardyTwoEquiv (derivToDiskHardyTwo f),
        WeightedHardySpace.diskHardyTwoEquiv (derivToDiskHardyTwo g)⟫_ℂ +
      ⟪WeightedHardySpace.diskHardyTwoEquiv (secondDerivToDiskHardyTwo f),
        WeightedHardySpace.diskHardyTwoEquiv (secondDerivToDiskHardyTwo g)⟫_ℂ +
      ⟪WeightedHardySpace.diskBergmanTwoEquiv (toDiskBergmanTwo f),
        WeightedHardySpace.diskBergmanTwoEquiv (toDiskBergmanTwo g)⟫_ℂ +
      49 * ⟪WeightedHardySpace.diskBergmanTwoEquiv (derivToDiskBergmanTwo f),
        WeightedHardySpace.diskBergmanTwoEquiv (derivToDiskBergmanTwo g)⟫_ℂ +
      11 * ⟪WeightedHardySpace.diskBergmanTwoEquiv (secondDerivToDiskBergmanTwo f),
        WeightedHardySpace.diskBergmanTwoEquiv (secondDerivToDiskBergmanTwo g)⟫_ℂ := by
  have ht1 := summable_weighted_inner_term f g (fun _ ↦ by positivity) le_h22Weight_31
  have ht2 := summable_weighted_inner_term f g (fun _ ↦ by positivity) le_h22Weight_41
  have ht3 := summable_weighted_inner_term f g (fun _ ↦ by positivity) le_h22Weight_sq_pred
  have ht4 := summable_weighted_inner_term f g (fun _ ↦ by positivity) le_h22Weight_bergman
  have ht5 := summable_weighted_inner_term f g (fun _ ↦ by positivity) le_h22Weight_49
  have ht6 := summable_weighted_inner_term f g weight_11_mul_nonneg le_h22Weight_11
  have hterm1 : 31 * ⟪WeightedHardySpace.diskHardyTwoEquiv (toDiskHardyTwo f),
      WeightedHardySpace.diskHardyTwoEquiv (toDiskHardyTwo g)⟫_ℂ =
      ∑' n : ℕ, ((31 : ℝ) : ℂ) * star (f.coeff n) * g.coeff n := by
    rw [WeightedHardySpace.inner_def, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      simp only [coeff_toDiskHardyTwo, Complex.ofReal_one, mul_one, Complex.ofReal_ofNat]
      change 31 * (starRingEnd ℂ (f.coeff n) * g.coeff n) = _
      rw [Complex.star_def]; ring
  have hterm2 : 41 * ⟪WeightedHardySpace.diskHardyTwoEquiv (derivToDiskHardyTwo f),
      WeightedHardySpace.diskHardyTwoEquiv (derivToDiskHardyTwo g)⟫_ℂ =
      ∑' n : ℕ, ((41 * (n : ℝ) ^ 2 : ℝ) : ℂ) * star (f.coeff n) * g.coeff n := by
    rw [WeightedHardySpace.inner_def, ← tsum_mul_left, ← tsum_shift_one_eq (by simp) ht2]
    exact tsum_congr fun k ↦ by
      simp only [coeff_derivToDiskHardyTwo, Complex.ofReal_one, mul_one]
      change 41 * (starRingEnd ℂ (((k : ℂ) + 1) * f.coeff (k + 1)) *
        (((k : ℂ) + 1) * g.coeff (k + 1))) = _
      simp only [map_mul, map_add, map_natCast, map_one, Complex.star_def]; push_cast; ring
  have hterm3 : ⟪WeightedHardySpace.diskHardyTwoEquiv (secondDerivToDiskHardyTwo f),
      WeightedHardySpace.diskHardyTwoEquiv (secondDerivToDiskHardyTwo g)⟫_ℂ =
      ∑' n : ℕ, (((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 : ℝ) : ℂ) *
        star (f.coeff n) * g.coeff n := by
    rw [WeightedHardySpace.inner_def, ← tsum_shift_two_eq (by simp) (by simp) ht3]
    exact tsum_congr fun k ↦ by
      simp only [coeff_secondDerivToDiskHardyTwo, Complex.ofReal_one, mul_one,
        map_mul, map_add, map_natCast, map_one, map_ofNat, Complex.star_def]
      push_cast; ring
  have hterm4 : ⟪WeightedHardySpace.diskBergmanTwoEquiv (toDiskBergmanTwo f),
      WeightedHardySpace.diskBergmanTwoEquiv (toDiskBergmanTwo g)⟫_ℂ =
      ∑' n : ℕ, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * star (f.coeff n) * g.coeff n := by
    rw [WeightedHardySpace.inner_def]
    exact tsum_congr fun n ↦ by
      simp only [coeff_toDiskBergmanTwo, Complex.star_def]; ring
  have hterm5 : 49 * ⟪WeightedHardySpace.diskBergmanTwoEquiv (derivToDiskBergmanTwo f),
      WeightedHardySpace.diskBergmanTwoEquiv (derivToDiskBergmanTwo g)⟫_ℂ =
      ∑' n : ℕ, ((49 * (n : ℝ) : ℝ) : ℂ) * star (f.coeff n) * g.coeff n := by
    rw [WeightedHardySpace.inner_def, ← tsum_mul_left, ← tsum_shift_one_eq (by simp) ht5]
    exact tsum_congr fun k ↦ by
      simp only [coeff_derivToDiskBergmanTwo]
      change 49 * (starRingEnd ℂ (((k : ℂ) + 1) * f.coeff (k + 1)) *
        (((k : ℂ) + 1) * g.coeff (k + 1)) * ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) = _
      simp only [map_mul, map_add, map_natCast, map_one, Complex.star_def]; push_cast
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp [hk1]
  have hterm6 :
      11 * ⟪WeightedHardySpace.diskBergmanTwoEquiv (secondDerivToDiskBergmanTwo f),
        WeightedHardySpace.diskBergmanTwoEquiv (secondDerivToDiskBergmanTwo g)⟫_ℂ =
      ∑' n : ℕ, ((11 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) : ℝ) : ℂ) *
        star (f.coeff n) * g.coeff n := by
    rw [WeightedHardySpace.inner_def, ← tsum_mul_left,
      ← tsum_shift_two_eq (by simp) (by simp) ht6]
    exact tsum_congr fun k ↦ by
      simp only [coeff_secondDerivToDiskBergmanTwo]
      change 11 * (starRingEnd ℂ (((k : ℂ) + 2) * ((k : ℂ) + 1) * f.coeff (k + 2)) *
        (((k : ℂ) + 2) * ((k : ℂ) + 1) * g.coeff (k + 2)) * ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) = _
      simp only [map_mul, map_add, map_natCast, map_one, map_ofNat, Complex.star_def]; push_cast
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp [hk1]; ring
  rw [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6,
    ← ht1.tsum_add ht2, ← (ht1.add ht2).tsum_add ht3,
    ← ((ht1.add ht2).add ht3).tsum_add ht4,
    ← (((ht1.add ht2).add ht3).add ht4).tsum_add ht5,
    ← ((((ht1.add ht2).add ht3).add ht4).add ht5).tsum_add ht6,
    WeightedHardySpace.inner_def]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.star_def, ← h22Weight_algebraic_complex_eq n]; push_cast; ring

/-- Exact inner-product expansion on `H22Space` expressing the Bergman terms directly as
normalized area integrals. -/
theorem inner_eq_hardy_bergman_areaIntegral (f g : H22Space) :
    ⟪f, g⟫_ℂ =
      31 * ⟪WeightedHardySpace.diskHardyTwoEquiv (toDiskHardyTwo f),
        WeightedHardySpace.diskHardyTwoEquiv (toDiskHardyTwo g)⟫_ℂ +
      41 * ⟪WeightedHardySpace.diskHardyTwoEquiv (derivToDiskHardyTwo f),
        WeightedHardySpace.diskHardyTwoEquiv (derivToDiskHardyTwo g)⟫_ℂ +
      ⟪WeightedHardySpace.diskHardyTwoEquiv (secondDerivToDiskHardyTwo f),
        WeightedHardySpace.diskHardyTwoEquiv (secondDerivToDiskHardyTwo g)⟫_ℂ +
      (∫ z, star (toDiskBergmanTwo f z) * toDiskBergmanTwo g z ∂diskAreaMeasure) +
      49 * (∫ z, star (derivToDiskBergmanTwo f z) *
        derivToDiskBergmanTwo g z ∂diskAreaMeasure) +
      11 * (∫ z, star (secondDerivToDiskBergmanTwo f z) *
        secondDerivToDiskBergmanTwo g z ∂diskAreaMeasure) := by
  rw [inner_eq_hardy_bergman, WeightedHardySpace.integral_star_mul_eq_inner_diskBergmanTwoEquiv,
    WeightedHardySpace.integral_star_mul_eq_inner_diskBergmanTwoEquiv,
    WeightedHardySpace.integral_star_mul_eq_inner_diskBergmanTwoEquiv]

/-- Exact norm-squared decomposition on `H22Space`. -/
theorem norm_sq_eq_hardy_bergman (f : H22Space) :
    ‖f‖ ^ 2 =
      31 * ‖toDiskHardyTwo f‖ ^ 2 + 41 * ‖derivToDiskHardyTwo f‖ ^ 2 +
      ‖secondDerivToDiskHardyTwo f‖ ^ 2 + ‖toDiskBergmanTwo f‖ ^ 2 +
      49 * ‖derivToDiskBergmanTwo f‖ ^ 2 + 11 * ‖secondDerivToDiskBergmanTwo f‖ ^ 2 := by
  have hre := congrArg Complex.re (inner_eq_hardy_bergman f f)
  have hmul : ∀ (c : ℝ) (z : ℂ), ((c : ℂ) * z).re = c * z.re := fun c z ↦ by simp
  simp only [Complex.add_re,
    show (31 : ℂ) = ((31 : ℝ) : ℂ) by norm_num, show (41 : ℂ) = ((41 : ℝ) : ℂ) by norm_num,
    show (49 : ℂ) = ((49 : ℝ) : ℂ) by norm_num, show (11 : ℂ) = ((11 : ℝ) : ℂ) by norm_num,
    hmul] at hre
  simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map] at hre
  exact hre

private lemma coeff_diskHardy_eq_of_eqOn {h : Complex.DiskHardySpace 2} {g : ℂ → ℂ}
    (hg : ∀ z ∈ ball (0 : ℂ) 1, h z = g z) (n : ℕ) :
    (Complex.WeightedHardySpace.diskHardyTwoEquiv h).coeff n =
      iteratedDeriv n g 0 / (n.factorial : ℂ) := by
  have hev : (h : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hg
  rw [Complex.WeightedHardySpace.coeff_eq_iteratedDeriv,
    Complex.WeightedHardySpace.diskHardyTwoEquiv_apply, hev.iteratedDeriv_eq n]

private lemma coeff_diskBergman_eq_of_eqOn {b : Complex.DiskBergmanSpace 2} {g : ℂ → ℂ}
    (hg : ∀ z ∈ ball (0 : ℂ) 1, b z = g z) (n : ℕ) :
    (Complex.WeightedHardySpace.diskBergmanTwoEquiv b).coeff n =
      iteratedDeriv n g 0 / (n.factorial : ℂ) := by
  have hev : (b : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hg
  rw [Complex.WeightedHardySpace.coeff_eq_iteratedDeriv,
    Complex.WeightedHardySpace.diskBergmanTwoEquiv_def, hev.iteratedDeriv_eq n]

private lemma summable_h22_of_hardy_bergman (f : ℂ → ℂ)
    (h0 : Complex.DiskHardySpace 2) (hh0 : ∀ z ∈ ball (0 : ℂ) 1, h0 z = f z)
    (h1 : Complex.DiskHardySpace 2) (hh1 : ∀ z ∈ ball (0 : ℂ) 1, h1 z = deriv f z)
    (h2 : Complex.DiskHardySpace 2) (hh2 : ∀ z ∈ ball (0 : ℂ) 1, h2 z = iteratedDeriv 2 f z)
    (b0 : Complex.DiskBergmanSpace 2) (hb0 : ∀ z ∈ ball (0 : ℂ) 1, b0 z = f z)
    (b1 : Complex.DiskBergmanSpace 2) (hb1 : ∀ z ∈ ball (0 : ℂ) 1, b1 z = deriv f z)
    (b2 : Complex.DiskBergmanSpace 2) (hb2 : ∀ z ∈ ball (0 : ℂ) 1, b2 z = iteratedDeriv 2 f z) :
    Summable fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * h22Weight n := by
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
  have hs_h0 : Summable fun n : ℕ ↦ 31 * ‖a n‖ ^ 2 :=
    ((Complex.WeightedHardySpace.diskHardyTwoEquiv h0).summable_norm_sq_mul.mul_left 31).congr
      fun n ↦ by rw [mul_one, coeff_diskHardy_eq_of_eqOn hh0]
  have hs_h1 : Summable fun n : ℕ ↦ 41 * (n : ℝ) ^ 2 * ‖a n‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    refine ((Complex.WeightedHardySpace.diskHardyTwoEquiv h1).summable_norm_sq_mul.mul_left
      41).congr fun k ↦ ?_
    rw [mul_one, coeff_diskHardy_eq_of_eqOn hh1, norm_sq_coeff_deriv]
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hs_h2 : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ‖a n‖ ^ 2 := by
    rw [← summable_nat_add_iff 2]
    refine (Complex.WeightedHardySpace.diskHardyTwoEquiv h2).summable_norm_sq_mul.congr fun k ↦ ?_
    rw [mul_one, coeff_diskHardy_eq_of_eqOn hh2, norm_sq_coeff_secondDeriv]
    simp only [a, Nat.cast_add, Nat.cast_ofNat]; ring
  have hs_b0 : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖a n‖ ^ 2 :=
    (Complex.WeightedHardySpace.diskBergmanTwoEquiv b0).summable_norm_sq_mul.congr fun n ↦ by
      rw [coeff_diskBergman_eq_of_eqOn hb0, mul_comm]
  have hs_b1 : Summable fun n : ℕ ↦ 49 * (n : ℝ) * ‖a n‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    refine ((Complex.WeightedHardySpace.diskBergmanTwoEquiv b1).summable_norm_sq_mul.mul_left
      49).congr fun k ↦ ?_
    rw [coeff_diskBergman_eq_of_eqOn hb1, norm_sq_coeff_deriv]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [a, Nat.cast_add, Nat.cast_one]; field_simp [hk1]
  have hs_b2 : Summable fun n : ℕ ↦ 11 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ‖a n‖ ^ 2 := by
    rw [← summable_nat_add_iff 2]
    refine ((Complex.WeightedHardySpace.diskBergmanTwoEquiv b2).summable_norm_sq_mul.mul_left
      11).congr fun k ↦ ?_
    rw [coeff_diskBergman_eq_of_eqOn hb2, norm_sq_coeff_secondDeriv]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [a, Nat.cast_add, Nat.cast_ofNat]; field_simp [hk1]; ring
  refine (((((hs_h0.add hs_h1).add hs_h2).add hs_b0).add hs_b1).add hs_b2).congr fun n ↦ ?_
  change _ = ‖a n‖ ^ 2 * h22Weight n; rw [← h22Weight_algebraic_eq n]; ring

/-- Construct an element of `H22Space` from a holomorphic function on `Metric.ball (0 : ℂ) 1`
whose derivatives up to order two belong to `Complex.DiskHardySpace 2` and
`Complex.DiskBergmanSpace 2`. -/
def mkOfDerivsInHardyBergman (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (h0 : Complex.DiskHardySpace 2) (hh0 : ∀ z ∈ ball (0 : ℂ) 1, h0 z = f z)
    (h1 : Complex.DiskHardySpace 2) (hh1 : ∀ z ∈ ball (0 : ℂ) 1, h1 z = deriv f z)
    (h2 : Complex.DiskHardySpace 2) (hh2 : ∀ z ∈ ball (0 : ℂ) 1, h2 z = iteratedDeriv 2 f z)
    (b0 : Complex.DiskBergmanSpace 2) (hb0 : ∀ z ∈ ball (0 : ℂ) 1, b0 z = f z)
    (b1 : Complex.DiskBergmanSpace 2) (hb1 : ∀ z ∈ ball (0 : ℂ) 1, b1 z = deriv f z)
    (b2 : Complex.DiskBergmanSpace 2) (hb2 : ∀ z ∈ ball (0 : ℂ) 1, b2 z = iteratedDeriv 2 f z) :
    H22Space :=
  Complex.WeightedHardySpace.ofHolomorphicOn (β := h22Weight) f hf
    (by exact summable_h22_of_hardy_bergman f h0 hh0 h1 hh1 h2 hh2 b0 hb0 b1 hb1 b2 hb2)

/-- Pointwise evaluation of `mkOfDerivsInHardyBergman` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem mkOfDerivsInHardyBergman_apply_of_mem (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (h0 : Complex.DiskHardySpace 2) (hh0 : ∀ z ∈ ball (0 : ℂ) 1, h0 z = f z)
    (h1 : Complex.DiskHardySpace 2) (hh1 : ∀ z ∈ ball (0 : ℂ) 1, h1 z = deriv f z)
    (h2 : Complex.DiskHardySpace 2) (hh2 : ∀ z ∈ ball (0 : ℂ) 1, h2 z = iteratedDeriv 2 f z)
    (b0 : Complex.DiskBergmanSpace 2) (hb0 : ∀ z ∈ ball (0 : ℂ) 1, b0 z = f z)
    (b1 : Complex.DiskBergmanSpace 2) (hb1 : ∀ z ∈ ball (0 : ℂ) 1, b1 z = deriv f z)
    (b2 : Complex.DiskBergmanSpace 2) (hb2 : ∀ z ∈ ball (0 : ℂ) 1, b2 z = iteratedDeriv 2 f z)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDerivsInHardyBergman f hf h0 hh0 h1 hh1 h2 hh2 b0 hb0 b1 hb1 b2 hb2 z = f z :=
  Complex.WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz

private lemma eventuallyEq_ball {F f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hF : ∀ w ∈ ball (0 : ℂ) 1, F w = f w) : F =ᶠ[𝓝 z] f :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hF

/-- A holomorphic function on `Metric.ball (0 : ℂ) 1` admits an `H22Space` representative if and
only if it and its first two derivatives belong to `Complex.DiskHardySpace 2` and
`Complex.DiskBergmanSpace 2`. -/
theorem mem_h22_iff_hardy_bergman (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    (∃ F : H22Space, ∀ z ∈ ball (0 : ℂ) 1, F z = f z) ↔
      (∃ h0 : Complex.DiskHardySpace 2, ∀ z ∈ ball (0 : ℂ) 1, h0 z = f z) ∧
      (∃ h1 : Complex.DiskHardySpace 2, ∀ z ∈ ball (0 : ℂ) 1, h1 z = deriv f z) ∧
      (∃ h2 : Complex.DiskHardySpace 2, ∀ z ∈ ball (0 : ℂ) 1, h2 z = iteratedDeriv 2 f z) ∧
      (∃ b0 : Complex.DiskBergmanSpace 2, ∀ z ∈ ball (0 : ℂ) 1, b0 z = f z) ∧
      (∃ b1 : Complex.DiskBergmanSpace 2, ∀ z ∈ ball (0 : ℂ) 1, b1 z = deriv f z) ∧
      (∃ b2 : Complex.DiskBergmanSpace 2, ∀ z ∈ ball (0 : ℂ) 1, b2 z = iteratedDeriv 2 f z) := by
  constructor
  · rintro ⟨F, hF⟩
    have hd : ∀ z ∈ ball (0 : ℂ) 1, deriv F z = deriv f z := fun z hz ↦
      (eventuallyEq_ball hz hF).deriv_eq
    have hd2 : ∀ z ∈ ball (0 : ℂ) 1, iteratedDeriv 2 F z = iteratedDeriv 2 f z := fun z hz ↦
      (eventuallyEq_ball hz hF).iteratedDeriv_eq 2
    exact ⟨⟨toDiskHardyTwo F, fun z hz ↦ by simp [hz, hF z hz]⟩,
      ⟨derivToDiskHardyTwo F, fun z hz ↦ by simp [hz, hd z hz]⟩,
      ⟨secondDerivToDiskHardyTwo F, fun z hz ↦ by simp [hz, hd2 z hz]⟩,
      ⟨toDiskBergmanTwo F, fun z hz ↦ by simp [hz, hF z hz]⟩,
      ⟨derivToDiskBergmanTwo F, fun z hz ↦ by simp [hz, hd z hz]⟩,
      ⟨secondDerivToDiskBergmanTwo F, fun z hz ↦ by simp [hz, hd2 z hz]⟩⟩
  · rintro ⟨⟨h0, hh0⟩, ⟨h1, hh1⟩, ⟨h2, hh2⟩, ⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩⟩
    exact ⟨mkOfDerivsInHardyBergman f hf h0 hh0 h1 hh1 h2 hh2 b0 hb0 b1 hb1 b2 hb2,
      fun z hz ↦ mkOfDerivsInHardyBergman_apply_of_mem f hf h0 hh0 h1 hh1 h2 hh2
        b0 hb0 b1 hb1 b2 hb2 hz⟩

/-- A holomorphic function on `Metric.ball (0 : ℂ) 1` admits an `H22Space` representative iff
its second derivative agrees on `Metric.ball (0 : ℂ) 1` with some element of
`Complex.DiskHardySpace 2`. -/
theorem mem_h22_iff_secondDeriv_in_diskHardyTwo (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    (∃ F : H22Space, ∀ z ∈ ball (0 : ℂ) 1, F z = f z) ↔
      ∃ g : Complex.DiskHardySpace 2, ∀ z ∈ ball (0 : ℂ) 1, g z = iteratedDeriv 2 f z := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨secondDerivToDiskHardyTwo F, fun z hz ↦ ?_⟩
    rw [secondDerivToDiskHardyTwo_apply_of_mem F hz]
    exact (eventuallyEq_ball hz hF).iteratedDeriv_eq 2
  · rintro ⟨g, hg⟩
    have hs2 : Summable fun k : ℕ ↦
        ‖iteratedDeriv (k + 2) f 0 / ((k + 2).factorial : ℂ)‖ ^ 2 * h22Weight (k + 2) := by
      refine ((WeightedHardySpace.diskHardyTwoEquiv g).summable_norm_sq_mul.mul_left
        128).of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (h22Weight_nonneg _)) fun k ↦ ?_
      rw [mul_one, coeff_diskHardy_eq_of_eqOn hg, norm_sq_coeff_secondDeriv]
      have hwt : h22Weight (k + 2) ≤ 128 * (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
        rw [h22Weight_def]; push_cast
        rw [show (k : ℝ) + 2 + 1 = (k : ℝ) + 3 by ring,
          show (k : ℝ) + 2 + 2 = (k : ℝ) + 4 by ring, div_le_iff₀ (by positivity)]
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h1 : (k : ℝ) + 4 ≤ 2 * ((k : ℝ) + 3) := by linarith
        have h2 : (k : ℝ) + 4 ≤ 2 * ((k : ℝ) + 2) := by linarith
        have h3 : (k : ℝ) + 4 ≤ 4 * ((k : ℝ) + 1) := by linarith
        have hpow : ((k : ℝ) + 4) ^ 5 ≤
            (2 * ((k : ℝ) + 3)) * ((2 * ((k : ℝ) + 2)) ^ 2 * (4 * ((k : ℝ) + 1)) ^ 2) := by
          rw [show ((k : ℝ) + 4) ^ 5 = ((k : ℝ) + 4) * (((k : ℝ) + 4) ^ 2 * ((k : ℝ) + 4) ^ 2) by
            ring]
          gcongr
        linarith
      calc
        ‖iteratedDeriv (k + 2) f 0 / ((k + 2).factorial : ℂ)‖ ^ 2 * h22Weight (k + 2)
            ≤ ‖iteratedDeriv (k + 2) f 0 / ((k + 2).factorial : ℂ)‖ ^ 2 *
                (128 * (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left hwt (sq_nonneg _)
        _ = 128 * (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2 *
              ‖iteratedDeriv (k + 2) f 0 / ((k + 2).factorial : ℂ)‖ ^ 2) := by ring
    exact ⟨WeightedHardySpace.ofHolomorphicOn (β := h22Weight) f hf
      ((summable_nat_add_iff 2).mp hs2), fun z hz ↦
      WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz⟩

end DerivativeCharacterization

/-! ### 2. Strict Inclusion in $H^2(\mathbb{D})$ and $\mathcal{S}^2(\mathbb{D})$ Norm Comparison -/

section S2Comparison

/-- Strict inclusion of `H22Space` inside `Complex.DiskHardySpace 2`. -/
theorem prop_2_1_strict_inclusion :
    Function.Injective toDiskHardyTwo ∧
      ¬ ∃ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, g z = exampleNotInH22Hardy z := by
  refine ⟨toDiskHardyTwo_injective, ?_⟩
  rintro ⟨g, hg⟩
  have hev : (g : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] exampleNotInH22Hardy :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hg
  have hcoeff : ∀ n : ℕ, g.coeff n =
      (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 5) : ℂ) := fun n ↦ by
    rw [g.coeff_eq_iteratedDeriv n, hev.iteratedDeriv_eq n,
      ← WeightedHardySpace.diskHardyTwoEquiv_apply,
      ← (WeightedHardySpace.diskHardyTwoEquiv exampleNotInH22Hardy).coeff_eq_iteratedDeriv n,
      coeff_exampleNotInH22Hardy]
  have hsum_one : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine g.summable_norm_sq_mul.congr fun n ↦ ?_
    rw [hcoeff n, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      h22Weight_def]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsum_one.tendsto_atTop_zero
  norm_num at h10

/-- Weight sequence $w_n = 1 + n^2$ defining the space $\mathcal{S}^2(\mathbb{D})$. -/
def s2Weight (n : ℕ) : ℝ := 1 + (n : ℝ) ^ 2

/-- Definitional expansion of `s2Weight`. -/
theorem s2Weight_def (n : ℕ) : s2Weight n = 1 + (n : ℝ) ^ 2 := rfl

/-- `s2Weight` is an admissible disc weight. -/
theorem isDiscWeight_s2Weight : Complex.IsDiscWeight s2Weight :=
  Complex.isDiscWeight_iff_eventually_pow_le.mpr
    ⟨fun n ↦ by rw [s2Weight_def]; positivity, fun r hr ↦
      Filter.Eventually.of_forall fun n ↦
        (pow_le_one₀ hr.1 hr.2.le).trans (by rw [s2Weight_def]; linarith [sq_nonneg (n : ℝ)])⟩

/-- Canonical `IsDiscWeight` instance for `s2Weight`. -/
instance instIsDiscWeightS2 : Complex.IsDiscWeight s2Weight := isDiscWeight_s2Weight

/-- The space $\mathcal{S}^2(\mathbb{D})$ with weight $1 + n^2$. -/
abbrev S2Space := Complex.WeightedHardySpace s2Weight

private lemma deriv_hardy_terms_bound_s2 (f : S2Space) :
    (Summable fun k : ℕ ↦ ‖iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ)‖ ^ 2 * (1 : ℝ)) ∧
    (∑' k : ℕ, ‖iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ)‖ ^ 2 * (1 : ℝ)) ≤ ‖f‖ ^ 2 := by
  have hle : ∀ k : ℕ, ‖iteratedDeriv k (deriv f) 0 / (k.factorial : ℂ)‖ ^ 2 * (1 : ℝ) ≤
      ‖f.coeff (k + 1)‖ ^ 2 * s2Weight (k + 1) := fun k ↦ by
    rw [mul_one, norm_sq_coeff_deriv, ← f.coeff_eq_iteratedDeriv (k + 1), mul_comm]
    exact mul_le_mul_of_nonneg_left (by rw [s2Weight_def]; push_cast; linarith) (sq_nonneg _)
  have hs := ((summable_nat_add_iff 1).mpr f.summable_norm_sq_mul).of_nonneg_of_le
    (fun _ ↦ by positivity) hle
  refine ⟨hs, (hs.tsum_le_tsum hle ((summable_nat_add_iff 1).mpr f.summable_norm_sq_mul)).trans ?_⟩
  rw [WeightedHardySpace.norm_sq_eq_tsum, f.summable_norm_sq_mul.tsum_eq_zero_add]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (by rw [s2Weight_def]; positivity))

/-- Continuous derivative map $f \mapsto f'$ from `S2Space` into `Complex.DiskHardySpace 2`. -/
def s2DerivToDiskHardyTwo : S2Space →L[ℂ] Complex.DiskHardySpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WeightedHardySpace.diskHardyTwoEquiv.symm
        (WeightedHardySpace.ofHolomorphicOn (β := fun _ : ℕ ↦ (1 : ℝ)) (deriv f)
          (by exact differentiableOn_deriv_of_ball f.differentiableOn)
          (by exact (deriv_hardy_terms_bound_s2 f).1))
      map_add' := fun f g ↦ DiskHardySpace.ext fun z hz ↦ by
        simp only [WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun,
          WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          DiskHardySpace.add_apply]
        exact deriv_add_on_ball f g hz
      map_smul' := fun c f ↦ DiskHardySpace.ext fun z hz ↦ by
        simp only [WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun,
          WeightedHardySpace.ofHolomorphicOn_apply_of_mem _ _ _ hz,
          RingHom.id_apply, DiskHardySpace.smul_apply]
        exact deriv_smul_on_ball c f hz }
    1 fun f ↦ by
      exact norm_symm_mkHardy_le f (deriv f) (differentiableOn_deriv_of_ball f.differentiableOn)
        (deriv_hardy_terms_bound_s2 f).1 (deriv_hardy_terms_bound_s2 f).2

/-- Pointwise evaluation of `s2DerivToDiskHardyTwo f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem s2DerivToDiskHardyTwo_apply_of_mem (f : S2Space) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : s2DerivToDiskHardyTwo f z = deriv f z := by
  change WeightedHardySpace.diskHardyTwoEquiv.symm _ z = deriv f z; simp [hz]

/-- The norm on `S2Space` is equivalent (within $\sqrt{2}$) to
$\sqrt{|f(0)|^2 + \|f'\|_{H^2}^2}$. -/
theorem s2Norm_equiv_derivHardy (f : S2Space) :
    ‖f 0‖ ^ 2 + ‖s2DerivToDiskHardyTwo f‖ ^ 2 ≤ ‖f‖ ^ 2 ∧
      ‖f‖ ^ 2 ≤ 2 * (‖f 0‖ ^ 2 + ‖s2DerivToDiskHardyTwo f‖ ^ 2) := by
  have hf0 : ‖f 0‖ ^ 2 = ‖f.coeff 0‖ ^ 2 * s2Weight 0 := by
    rw [WeightedHardySpace.apply_zero, s2Weight_def]; norm_num
  have hderiv_sq : ‖s2DerivToDiskHardyTwo f‖ ^ 2 =
      ∑' k : ℕ, ‖f.coeff (k + 1)‖ ^ 2 * ((k : ℝ) + 1) ^ 2 := by
    rw [← WeightedHardySpace.diskHardyTwoEquiv.norm_map (s2DerivToDiskHardyTwo f),
      WeightedHardySpace.norm_sq_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    change ‖(WeightedHardySpace.diskHardyTwoEquiv
      (WeightedHardySpace.diskHardyTwoEquiv.symm _)).coeff k‖ ^ 2 * (1 : ℝ) = _
    rw [LinearIsometryEquiv.apply_symm_apply,
      WeightedHardySpace.coeff_ofHolomorphicOn, mul_one,
      norm_sq_coeff_deriv, ← f.coeff_eq_iteratedDeriv (k + 1), mul_comm]
  have hs_deriv : Summable fun k : ℕ ↦ ‖f.coeff (k + 1)‖ ^ 2 * ((k : ℝ) + 1) ^ 2 :=
    ((summable_nat_add_iff 1).mpr f.summable_norm_sq_mul).of_nonneg_of_le (fun _ ↦ by positivity)
      fun k ↦ mul_le_mul_of_nonneg_left (by rw [s2Weight_def]; push_cast; linarith) (sq_nonneg _)
  have hs_tail := (summable_nat_add_iff 1).mpr f.summable_norm_sq_mul
  rw [WeightedHardySpace.norm_sq_eq_tsum, f.summable_norm_sq_mul.tsum_eq_zero_add, hf0, hderiv_sq]
  refine ⟨?_, ?_⟩
  · linarith [hs_deriv.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
      (by rw [s2Weight_def]; push_cast; linarith) (sq_nonneg _)) hs_tail]
  · have hle := hs_tail.tsum_le_tsum (fun k ↦ by
      have hw : s2Weight (k + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
        rw [s2Weight_def]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        ‖f.coeff (k + 1)‖ ^ 2 * s2Weight (k + 1)
            ≤ ‖f.coeff (k + 1)‖ ^ 2 * (2 * ((k : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hw (sq_nonneg _)
        _ = 2 * (‖f.coeff (k + 1)‖ ^ 2 * ((k : ℝ) + 1) ^ 2) := by ring) (hs_deriv.mul_left 2)
    rw [tsum_mul_left] at hle
    linarith [mul_nonneg (sq_nonneg ‖f.coeff 0‖)
      (by rw [s2Weight_def]; positivity : 0 ≤ s2Weight 0)]

private lemma norm_add_one_zpow_neg_two (n : ℕ) :
    ‖((n + 1 : ℂ) ^ (-2 : ℤ))‖ = (((n : ℝ) + 1) ^ 2)⁻¹ := by
  rw [norm_zpow, show ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 by simpa using norm_nat_add_real n 1,
    zpow_neg, zpow_two, ← sq]

private lemma s2Erratum_summable :
    Summable fun n : ℕ ↦ ‖((n + 1 : ℂ) ^ (-2 : ℤ))‖ ^ 2 * s2Weight n := by
  have hp : Summable fun n : ℕ ↦ ((n : ℝ))⁻¹ ^ 2 :=
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).congr fun n ↦ by
      rw [one_div, inv_pow]
  have hp2 : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ :=
    ((summable_nat_add_iff 1).mpr hp).congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
  refine hp2.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (by rw [s2Weight_def]; positivity))
    fun n ↦ ?_
  rw [norm_add_one_zpow_neg_two, inv_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, s2Weight_def]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 + (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    (((n : ℝ) + 1) ^ 4)⁻¹ * (1 + (n : ℝ) ^ 2)
        ≤ (((n : ℝ) + 1) ^ 4)⁻¹ * ((n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (((n : ℝ) + 1) ^ 2)⁻¹ := by field_simp [hn1.ne']

/-- Counterexample witness $f(z) = \sum_{n=0}^\infty (n + 1)^{-2} z^n$ in `S2Space`. -/
def s2ErratumWitness : S2Space :=
  WeightedHardySpace.ofCoeff (fun n : ℕ ↦ ((n + 1 : ℂ) ^ (-2 : ℤ))) (by exact s2Erratum_summable)

/-- Pointwise evaluation of `s2ErratumWitness` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem s2ErratumWitness_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    s2ErratumWitness z = ∑' n : ℕ, ((n + 1 : ℂ) ^ (-2 : ℤ)) * z ^ n := by
  rw [s2ErratumWitness, WeightedHardySpace.ofCoeff_apply_of_mem _ _ hz]

/-- Taylor coefficients of `s2ErratumWitness` at `0`. -/
@[simp] theorem coeff_s2ErratumWitness (n : ℕ) :
    s2ErratumWitness.coeff n = ((n + 1 : ℂ) ^ (-2 : ℤ)) := rfl

/-- `s2ErratumWitness ∈ S2Space` admits no representative in `H22Space`. -/
theorem erratum_s2_not_subset_h22 :
    ¬ ∃ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, g z = s2ErratumWitness z := by
  rintro ⟨g, hg⟩
  have hev : (g : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] s2ErratumWitness :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hg
  have hcoeff : ∀ n : ℕ, g.coeff n = ((n + 1 : ℂ) ^ (-2 : ℤ)) := fun n ↦ by
    rw [g.coeff_eq_iteratedDeriv n, hev.iteratedDeriv_eq n,
      ← WeightedHardySpace.coeff_eq_iteratedDeriv, coeff_s2ErratumWitness]
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖g.coeff n‖ ^ 2 * h22Weight n := fun n ↦ by
    rw [hcoeff n, norm_add_one_zpow_neg_two, inv_pow, ← pow_mul, show 2 * 2 = 4 by norm_num,
      h22Weight_def, ← one_div, div_mul_div_comm, one_mul, one_le_div (by positivity)]
    have hpow : ((n : ℝ) + 1) ^ 5 ≤ ((n : ℝ) + 2) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    have hmul : ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ 5 := by ring
    linarith [hmul, hpow]
  have h10 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto g.summable_norm_sq_mul.tendsto_atTop_zero (Eventually.of_forall hge1)
  norm_num at h10

/-- The `H22Space` norm is not bounded by any constant multiple of the `S2Space` norm even on
monomials. -/
theorem erratum_s2_norm_not_equiv :
    ∀ C : ℝ, ∃ n : ℕ, C * ‖WeightedHardySpace.monomial s2Weight n‖ < ‖h22Monomial n‖ := by
  intro C; obtain ⟨n, hn⟩ := exists_nat_gt C; refine ⟨n, ?_⟩
  have hs2_pos : 0 < ‖WeightedHardySpace.monomial s2Weight n‖ := by
    rw [WeightedHardySpace.norm_monomial, s2Weight_def]; positivity
  have hratio : ((n : ℝ) + 2) * ‖WeightedHardySpace.monomial s2Weight n‖ ≤
      ‖h22Monomial n‖ := by
    rw [WeightedHardySpace.norm_monomial, h22Monomial_def,
      WeightedHardySpace.norm_monomial,
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n + 2), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [s2Weight_def, h22Weight_def, le_div_iff₀ (by positivity)]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : ((n : ℝ) + 1) * (1 + (n : ℝ) ^ 2) ≤ ((n : ℝ) + 2) ^ 3 := by
      have hdiff : ((n : ℝ) + 2) ^ 3 - ((n : ℝ) + 1) * (1 + (n : ℝ) ^ 2) =
          5 * (n : ℝ) ^ 2 + 11 * (n : ℝ) + 7 := by ring
      nlinarith [sq_nonneg (n : ℝ)]
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ((n : ℝ) + 2))]
  calc
    C * ‖WeightedHardySpace.monomial s2Weight n‖
        < (n : ℝ) * ‖WeightedHardySpace.monomial s2Weight n‖ :=
          mul_lt_mul_of_pos_right hn hs2_pos
    _ ≤ ((n : ℝ) + 2) * ‖WeightedHardySpace.monomial s2Weight n‖ :=
          mul_le_mul_of_nonneg_right (by linarith) hs2_pos.le
    _ ≤ ‖h22Monomial n‖ := hratio

end S2Comparison

end Papers.arxiv_2311_15192
