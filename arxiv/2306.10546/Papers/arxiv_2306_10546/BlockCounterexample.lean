module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari,
   "Correction Factor of FWER for Normal Distribution in Nearly Independent Setup",
   arXiv:2306.10546 (v1), https://arxiv.org/abs/2306.10546. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10546.ProblemSetup

import PaperLib.Probability.GaussianTail.MultivariateMills
import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block-Equicorrelated Model, Subcritical Counterexample, and Phase Transition

This module formalizes in Lean with standard axioms the $n^2 \times n^2$ block-equicorrelated
correlation model $\Sigma_n(\rho)$ and its phase transition across $\rho$:

1. **Block-equicorrelated matrix**: `blockEquicorrMatrix`, symmetry, positive (semi)definiteness,
   and correlation criteria.
2. **Exact summary statistics and $O(1/n)$ decay**: closed forms for `offDiagSum`, `meanCorr`,
   `meanAbsCorr`, `meanSqCorr`, `rmsCorr`, and `maxOffDiagAbs`, showing `meanAbsCorr` and
   `meanSqCorr` are $O(1/n)$ and `rmsCorr → 0`.
3. **Exact block-product $\mathrm{FWER}$ identity**: $1 - \mathrm{FWER}(\Sigma_n(\rho), c) =
   (1 - \mathrm{FWER}(M_n(\rho), c))^n$.
4. **Subcritical regime $0 \le \rho < 1/3$**: $\mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha)) \to
   1 - e^{-\alpha}$, refuting `blockDisplayedLowerBound` $\to e^{-\alpha(1 - \rho)}$ and
   $\mathrm{FWER} \le \alpha(1 - \rho)$ (witnessed at $\rho = 1/4$, $\alpha = 1/10$).
5. **Supercritical regime $1/2 < \rho \le 1$**: $\mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha)) \to
   0 \ne 1 - e^{-\alpha}$, confirming the counterexample to $\mathrm{RMS}$-based penalties.

## Main declarations

- `Papers.«arxiv-2306.10546».blockEquicorrMatrix`, `posSemidef_blockEquicorrMatrix`,
  `posDef_blockEquicorrMatrix`, `isCorrelationMatrix_blockEquicorrMatrix`
- `offDiagSum_blockEquicorrMatrix`, `meanCorr_blockEquicorrMatrix`,
  `meanAbsCorr_blockEquicorrMatrix`, `meanAbsCorr_blockEquicorrMatrix_choose`,
  `meanSqCorr_blockEquicorrMatrix`, `rmsCorr_blockEquicorrMatrix`,
  `maxOffDiagAbs_blockEquicorrMatrix`
- `isBigO_meanAbsCorr_blockEquicorrMatrix`, `isBigO_meanSqCorr_blockEquicorrMatrix`,
  `tendsto_rmsCorr_blockEquicorrMatrix_zero`
- `one_sub_fwer_blockEquicorrMatrix`, `blockDisplayedLowerBound`,
  `tendsto_blockDisplayedLowerBound`, `tendsto_fwer_blockEquicorrMatrix_of_lt_one_third`,
  `not_eventually_one_sub_fwer_ge_blockDisplayedLowerBound`, `errata_blockEquicorr_counterexample`
- `fwer_equicorrMatrix_one_eq_gaussianQ`, `tendsto_fwer_blockEquicorrMatrix_zero_one_corr`,
  `tendsto_fwer_blockEquicorrMatrix_zero_of_half_lt`,
  `not_tendsto_fwer_blockEquicorrMatrix_indep_of_half_lt`

## Source correspondence

`main.tex` (`arXiv:2306.10546v1`), Section 3 (lines 97–129):
- Lines 103–118: `blockEquicorrMatrix`, `one_sub_fwer_blockEquicorrMatrix`.
- Lines 120–123: `blockDisplayedLowerBound`, `tendsto_blockDisplayedLowerBound`, disproved for
  $0 < \rho < 1/3$ by `tendsto_fwer_blockEquicorrMatrix_of_lt_one_third`,
  `not_eventually_one_sub_fwer_ge_blockDisplayedLowerBound`, `errata_blockEquicorr_counterexample`.
- Lines 125–127: `meanAbsCorr_blockEquicorrMatrix_choose`, `isBigO_*`, `tendsto_rmsCorr_*`,
  `maxOffDiagAbs_blockEquicorrMatrix`, `not_tendsto_fwer_blockEquicorrMatrix_indep_of_half_lt`.

## Regime analysis

Although `blockDisplayedLowerBound n α ρ` converges to $e^{-\alpha(1 - \rho)}$, in the subcritical
regime $0 < \rho < 1/3$ and $\alpha > 0$ the true family-wise error rate satisfies
$\mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha)) \to 1 - e^{-\alpha}$, so both the displayed lower
bound on $1 - \mathrm{FWER}$ and the asymptotic inequality $\mathrm{FWER} \le \alpha(1 - \rho)$
fail (for instance at $\rho = 1/4$, $\alpha = 1/10$). In the supercritical regime
$1/2 < \rho \le 1$, $\mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha)) \to 0$, establishing the
intended counterexample against $\mathrm{RMS}$-based correlation penalties. See `README.md` for
detailed formalization notes.
-/

public section

namespace Papers.arxiv_2306_10546

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal RealInnerProductSpace

noncomputable section

/-! ### 1. The $n^2 \times n^2$ Block-Equicorrelated Correlation Matrix -/

/-- The $n^2 \times n^2$ block-diagonal correlation matrix consisting of $n$ independent
equicorrelated $n \times n$ blocks $M_n(\rho)$ along the diagonal. -/
def blockEquicorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.1 / n = j.1 / n then ρ else 0

/-- Definitional unfolding of `blockEquicorrMatrix`. -/
theorem blockEquicorrMatrix_def (n : ℕ) (ρ : ℝ) :
    blockEquicorrMatrix n ρ =
      Matrix.of fun i j ↦ if i = j then 1 else if i.1 / n = j.1 / n then ρ else 0 := by rfl

/-- Entrywise formula for `blockEquicorrMatrix`. -/
theorem blockEquicorrMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin (n ^ 2)) :
    blockEquicorrMatrix n ρ i j =
      if i = j then 1 else if i.1 / n = j.1 / n then ρ else 0 := by rfl

/-- Every diagonal entry of `blockEquicorrMatrix n ρ` equals $1$. -/
@[simp, grind =]
theorem blockEquicorrMatrix_apply_self (n : ℕ) (ρ : ℝ) (i : Fin (n ^ 2)) :
    blockEquicorrMatrix n ρ i i = 1 := by simp [blockEquicorrMatrix_apply]

/-- Off-diagonal entries within the same block of `blockEquicorrMatrix n ρ` equal $\rho$. -/
theorem blockEquicorrMatrix_apply_same_block {n : ℕ} (ρ : ℝ) {i j : Fin (n ^ 2)}
    (hne : i ≠ j) (hblk : i.1 / n = j.1 / n) : blockEquicorrMatrix n ρ i j = ρ := by
  simp [blockEquicorrMatrix_apply, hne, hblk]

/-- Entries in distinct blocks of `blockEquicorrMatrix n ρ` vanish. -/
theorem blockEquicorrMatrix_apply_diff_block {n : ℕ} (ρ : ℝ) {i j : Fin (n ^ 2)}
    (hblk : i.1 / n ≠ j.1 / n) : blockEquicorrMatrix n ρ i j = 0 := by
  have hne : i ≠ j := fun h ↦ hblk (congrArg (fun k : Fin (n ^ 2) ↦ k.1 / n) h)
  simp [blockEquicorrMatrix_apply, hne, hblk]

/-- At $\rho = 0$, the block-equicorrelation matrix is the $n^2 \times n^2$ identity matrix. -/
@[simp, grind =]
theorem blockEquicorrMatrix_zero_corr (n : ℕ) : blockEquicorrMatrix n 0 = 1 := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [blockEquicorrMatrix_apply, *]

/-- The block-equicorrelation matrix is symmetric. -/
theorem isSymm_blockEquicorrMatrix (n : ℕ) (ρ : ℝ) : (blockEquicorrMatrix n ρ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · by_cases hblk : i.1 / n = j.1 / n
    · rw [blockEquicorrMatrix_apply_same_block ρ (Ne.symm hij) hblk.symm,
        blockEquicorrMatrix_apply_same_block ρ hij hblk]
    · rw [blockEquicorrMatrix_apply_diff_block ρ (Ne.symm hblk),
        blockEquicorrMatrix_apply_diff_block ρ hblk]

/-- The block-equicorrelation matrix is Hermitian. -/
theorem isHermitian_blockEquicorrMatrix (n : ℕ) (ρ : ℝ) :
    (blockEquicorrMatrix n ρ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_blockEquicorrMatrix n ρ)

private def blockEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n ^ 2) :=
  finProdFinEquiv.trans (finCongr (sq n).symm)

private lemma blockEquiv_symm_fst_eq_iff (n : ℕ) (i j : Fin (n ^ 2)) :
    ((blockEquiv n).symm i).1 = ((blockEquiv n).symm j).1 ↔ i.1 / n = j.1 / n := Fin.ext_iff

private lemma blockEquicorrMatrix_apply_eq_ite (n : ℕ) (ρ : ℝ) (i j : Fin (n ^ 2)) :
    blockEquicorrMatrix n ρ i j =
      if ((blockEquiv n).symm i).1 = ((blockEquiv n).symm j).1 then
        equicorrMatrix n ρ ((blockEquiv n).symm i).2 ((blockEquiv n).symm j).2
      else 0 := by
  by_cases hij : i = j
  · subst hij; simp [equicorrMatrix_apply_self]
  · have hsymm := (blockEquiv n).symm.injective.ne hij
    by_cases hblk : i.1 / n = j.1 / n
    · have hfst := (blockEquiv_symm_fst_eq_iff n i j).mpr hblk
      rw [blockEquicorrMatrix_apply_same_block ρ hij hblk,
        equicorrMatrix_apply_of_ne ρ fun h ↦ hsymm (Prod.ext hfst h)]; simp [hfst]
    · rw [blockEquicorrMatrix_apply_diff_block ρ hblk]
      simp [mt (blockEquiv_symm_fst_eq_iff n i j).mp hblk]

private lemma blockEquicorrMatrix_blockEquiv (n : ℕ) (ρ : ℝ) (k₁ r₁ k₂ r₂ : Fin n) :
    blockEquicorrMatrix n ρ (blockEquiv n (k₁, r₁)) (blockEquiv n (k₂, r₂)) =
      if k₁ = k₂ then equicorrMatrix n ρ r₁ r₂ else 0 := by
  rw [blockEquicorrMatrix_apply_eq_ite, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma dotProduct_mulVec_blockEquicorrMatrix {n : ℕ} (ρ : ℝ) (x : Fin (n ^ 2) → ℝ) :
    x ⬝ᵥ (blockEquicorrMatrix n ρ *ᵥ x) =
      ∑ k : Fin n, (fun r : Fin n ↦ x (blockEquiv n (k, r))) ⬝ᵥ
        (equicorrMatrix n ρ *ᵥ fun r : Fin n ↦ x (blockEquiv n (k, r))) := by
  simp only [dotProduct, mulVec]
  rw [Fintype.sum_equiv (blockEquiv n).symm _ (fun p ↦ x (blockEquiv n p) *
      ∑ j : Fin (n ^ 2), blockEquicorrMatrix n ρ (blockEquiv n p) j * x j) fun i ↦ by simp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
  congr 1; rw [Fintype.sum_equiv (blockEquiv n).symm _ (fun q ↦
      blockEquicorrMatrix n ρ (blockEquiv n (k, r₁)) (blockEquiv n q) * x (blockEquiv n q))
    fun j ↦ by simp, Fintype.sum_prod_type]
  simp_rw [blockEquicorrMatrix_blockEquiv]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r₂ _ ↦ by simp [Finset.sum_ite_eq]

/-- The block-equicorrelation matrix is positive semidefinite whenever the single-block
equicorrelation matrix $M_n(\rho)$ is positive semidefinite. -/
theorem posSemidef_blockEquicorrMatrix {n : ℕ} {ρ : ℝ}
    (hpsd : (equicorrMatrix n ρ).PosSemidef) : (blockEquicorrMatrix n ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_blockEquicorrMatrix n ρ)
    fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (blockEquicorrMatrix n ρ *ᵥ x); rw [dotProduct_mulVec_blockEquicorrMatrix]
  exact Finset.sum_nonneg fun k _ ↦ by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (fun r ↦ x (blockEquiv n (k, r)))

/-- For $\rho \in [0, 1]$, the block-equicorrelation matrix is positive semidefinite. -/
theorem posSemidef_blockEquicorrMatrix_of_nonneg {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    (blockEquicorrMatrix n ρ).PosSemidef :=
  posSemidef_blockEquicorrMatrix (posSemidef_equicorrMatrix_of_nonneg hρ₀ hρ₁)

/-- The block-equicorrelation matrix is positive definite whenever $M_n(\rho)$ is positive
definite. -/
theorem posDef_blockEquicorrMatrix {n : ℕ} {ρ : ℝ} (hpd : (equicorrMatrix n ρ).PosDef) :
    (blockEquicorrMatrix n ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_blockEquicorrMatrix n ρ)
    fun x hx ↦ ?_
  change 0 < x ⬝ᵥ (blockEquicorrMatrix n ρ *ᵥ x); rw [dotProduct_mulVec_blockEquicorrMatrix]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  let k₀ := ((blockEquiv n).symm i₀).1; let r₀ := ((blockEquiv n).symm i₀).2
  have hy_ne : (fun r : Fin n ↦ x (blockEquiv n (k₀, r))) ≠ 0 := fun hz ↦
    hi₀ (by simpa [k₀, r₀] using congrFun hz r₀)
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · simpa [star_trivial] using hpd.posSemidef.dotProduct_mulVec_nonneg _
  · simpa [star_trivial] using hpd.dotProduct_mulVec_pos hy_ne

/-- For $\rho \in [0, 1)$, the block-equicorrelation matrix is strictly positive definite. -/
theorem posDef_blockEquicorrMatrix_of_nonneg {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (blockEquicorrMatrix n ρ).PosDef :=
  posDef_blockEquicorrMatrix (posDef_equicorrMatrix_of_nonneg hρ₀ hρ₁)

/-- The block-equicorrelation matrix is a correlation matrix whenever $\rho \le 1$ and
$0 \le 1 + (n - 1)\rho$. -/
theorem isCorrelationMatrix_blockEquicorrMatrix {n : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ 1)
    (hρ₂ : 0 ≤ 1 + ((n : ℝ) - 1) * ρ) : IsCorrelationMatrix (blockEquicorrMatrix n ρ) :=
  ⟨posSemidef_blockEquicorrMatrix (posSemidef_equicorrMatrix hρ₁ hρ₂),
    blockEquicorrMatrix_apply_self n ρ⟩

/-- For $\rho \in [0, 1]$, the block-equicorrelation matrix is a correlation matrix. -/
theorem isCorrelationMatrix_blockEquicorrMatrix_of_nonneg {n : ℕ} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : IsCorrelationMatrix (blockEquicorrMatrix n ρ) :=
  ⟨posSemidef_blockEquicorrMatrix_of_nonneg hρ₀ hρ₁, blockEquicorrMatrix_apply_self n ρ⟩

/-! ### 2. Exact Correlation Summary Statistics and $O(1/n)$ Decay -/

private lemma sum_offDiag_blockEquicorrMatrix {n : ℕ} (ρ : ℝ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    (∑ i : Fin (n ^ 2), ∑ j ∈ Finset.univ.erase i, f (blockEquicorrMatrix n ρ i j)) =
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) * f ρ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hrewrite (i : Fin (n ^ 2)) :
        (∑ j ∈ Finset.univ.erase i, f (blockEquicorrMatrix n ρ i j)) =
          (∑ j : Fin (n ^ 2), f (blockEquicorrMatrix n ρ i j)) - f 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f (blockEquicorrMatrix n ρ i j))
        (Finset.mem_univ i), blockEquicorrMatrix_apply_self]; ring
    simp_rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Fintype.sum_equiv (blockEquiv n).symm _ (fun p ↦
        ∑ j : Fin (n ^ 2), f (blockEquicorrMatrix n ρ (blockEquiv n p) j)) fun i ↦ by simp,
      Fintype.sum_prod_type]
    have hblock (k₁ r₁ : Fin n) :
        (∑ j : Fin (n ^ 2), f (blockEquicorrMatrix n ρ (blockEquiv n (k₁, r₁)) j)) =
          f 1 + ((n : ℝ) - 1) * f ρ := by
      rw [Fintype.sum_equiv (blockEquiv n).symm _ (fun q ↦
          f (blockEquicorrMatrix n ρ (blockEquiv n (k₁, r₁)) (blockEquiv n q))) fun j ↦ by simp,
        Fintype.sum_prod_type, Finset.sum_eq_single k₁ (fun k₂ _ hk ↦ Finset.sum_eq_zero fun r₂ _ ↦
          by simp [blockEquicorrMatrix_blockEquiv, Ne.symm hk, hf0])
          (fun hk ↦ absurd (Finset.mem_univ k₁) hk),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ r₁), blockEquicorrMatrix_blockEquiv]
      simp only [ite_true, equicorrMatrix_apply_self]
      have hc : ∀ r₂ ∈ Finset.univ.erase r₁,
          f (blockEquicorrMatrix n ρ (blockEquiv n (k₁, r₁)) (blockEquiv n (k₁, r₂))) = f ρ :=
        fun r₂ hr ↦ by simp [blockEquicorrMatrix_blockEquiv,
          equicorrMatrix_apply_of_ne ρ (Finset.ne_of_mem_erase hr).symm]
      rw [Finset.sum_congr rfl hc, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    simp_rw [hblock, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

/-- Closed form $\sum_{i \neq j} (\Sigma_n(\rho))_{ij} = n^2 (n - 1) \rho$. -/
@[simp, grind =]
theorem offDiagSum_blockEquicorrMatrix (n : ℕ) (ρ : ℝ) :
    offDiagSum (blockEquicorrMatrix n ρ) = (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ρ := by
  rw [offDiagSum_def]; exact sum_offDiag_blockEquicorrMatrix ρ id rfl

private lemma block_pair_count_factor (n : ℕ) :
    ((n ^ 2 : ℕ) : ℝ) * (((n ^ 2 : ℕ) : ℝ) - 1) =
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1) := by push_cast; ring

private lemma block_ratio_div {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    (n : ℝ) ^ 2 * ((n : ℝ) - 1) * y / (((n ^ 2 : ℕ) : ℝ) * (((n ^ 2 : ℕ) : ℝ) - 1)) =
      y / ((n : ℝ) + 1) := by
  rw [block_pair_count_factor]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  field_simp [hn0, hn1]

/-- For $n \ge 2$, the mean off-diagonal correlation of $\Sigma_n(\rho)$ is $\rho / (n + 1)$. -/
@[simp, grind =]
theorem meanCorr_blockEquicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    meanCorr (blockEquicorrMatrix n ρ) = ρ / ((n : ℝ) + 1) := by
  rw [meanCorr_def, offDiagSum_blockEquicorrMatrix, block_ratio_div hn]

/-- For $n \ge 2$, the mean absolute correlation of $\Sigma_n(\rho)$ is $|\rho| / (n + 1)$. -/
@[simp, grind =]
theorem meanAbsCorr_blockEquicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    meanAbsCorr (blockEquicorrMatrix n ρ) = |ρ| / ((n : ℝ) + 1) := by
  rw [meanAbsCorr_def, sum_offDiag_blockEquicorrMatrix ρ abs abs_zero, block_ratio_div hn]

private lemma two_mul_choose_two (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hm) with rfl | hk
    · simp
    · rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      have := ih hk; push_cast; linarith

/-- For $n \ge 2$, the mean absolute correlation equals $n \binom{n}{2} |\rho| / \binom{n^2}{2}$. -/
theorem meanAbsCorr_blockEquicorrMatrix_choose {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    meanAbsCorr (blockEquicorrMatrix n ρ) =
      (n : ℝ) * (Nat.choose n 2 : ℝ) * |ρ| / (Nat.choose (n ^ 2) 2 : ℝ) := by
  rw [meanAbsCorr_blockEquicorrMatrix hn]
  have hn1 : 1 ≤ n := by omega
  have hc1 := two_mul_choose_two n hn1
  have hc2 := two_mul_choose_two (n ^ 2) (Nat.one_le_pow 2 n hn1)
  have hcnt_pos : 0 < ((n ^ 2 : ℕ) : ℝ) * (((n ^ 2 : ℕ) : ℝ) - 1) := by
    rw [block_pair_count_factor]; have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hc2_pos : 0 < (Nat.choose (n ^ 2) 2 : ℝ) := by linarith
  rw [div_eq_div_iff (by positivity) hc2_pos.ne']; push_cast at hc2
  linear_combination (1 / 2 : ℝ) * |ρ| * hc2 - (1 / 2 : ℝ) * (n : ℝ) * |ρ| * ((n : ℝ) + 1) * hc1

/-- For $n \ge 2$, the mean squared correlation of $\Sigma_n(\rho)$ is $\rho^2 / (n + 1)$. -/
@[simp, grind =]
theorem meanSqCorr_blockEquicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    meanSqCorr (blockEquicorrMatrix n ρ) = ρ ^ 2 / ((n : ℝ) + 1) := by
  rw [meanSqCorr_def, sum_offDiag_blockEquicorrMatrix ρ (fun x ↦ x ^ 2) (by norm_num),
    block_ratio_div hn]

/-- For $n \ge 2$, the $\mathrm{RMS}$ correlation of $\Sigma_n(\rho)$ is
$|\rho| / \sqrt{n + 1}$. -/
@[simp, grind =]
theorem rmsCorr_blockEquicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    rmsCorr (blockEquicorrMatrix n ρ) = |ρ| / Real.sqrt ((n : ℝ) + 1) := by
  rw [rmsCorr_def, meanSqCorr_blockEquicorrMatrix hn, Real.sqrt_div (sq_nonneg ρ),
    Real.sqrt_sq_eq_abs]

/-- For $n \ge 2$, the maximum absolute off-diagonal entry of $\Sigma_n(\rho)$ equals $|\rho|$. -/
@[simp, grind =]
theorem maxOffDiagAbs_blockEquicorrMatrix {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    maxOffDiagAbs (blockEquicorrMatrix n ρ) = |ρ| := by
  refine le_antisymm ((maxOffDiagAbs_le_iff (abs_nonneg ρ)).mpr fun i j hij ↦ ?_) ?_
  · by_cases hblk : i.1 / n = j.1 / n
    · rw [blockEquicorrMatrix_apply_same_block ρ hij hblk]
    · rw [blockEquicorrMatrix_apply_diff_block ρ hblk, abs_zero]; exact abs_nonneg ρ
  · let i₀ := blockEquiv n (⟨0, by omega⟩, ⟨0, by omega⟩)
    let i₁ := blockEquiv n (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hne : i₀ ≠ i₁ := (blockEquiv n).injective.ne fun h ↦ by
      have h01 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) h; simp at h01
    have hblk : i₀.1 / n = i₁.1 / n := by rw [← blockEquiv_symm_fst_eq_iff]; simp [i₀, i₁]
    have hle := abs_apply_le_maxOffDiagAbs (blockEquicorrMatrix n ρ) hne
    rwa [blockEquicorrMatrix_apply_same_block ρ hne hblk] at hle

private lemma isBigO_div_add_one {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ n ≥ 2, f n = c / ((n : ℝ) + 1)) :
    f =O[Filter.atTop] fun n : ℕ ↦ 1 / (n : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨c, Filter.eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [hf n hn, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_left hc hn_pos (by linarith)).trans_eq (by ring)

/-- The mean absolute correlation of $\Sigma_n(\rho)$ is $O(1 / n)$ as $n \to \infty$. -/
theorem isBigO_meanAbsCorr_blockEquicorrMatrix (ρ : ℝ) :
    (fun n : ℕ ↦ meanAbsCorr (blockEquicorrMatrix n ρ)) =O[Filter.atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) :=
  isBigO_div_add_one (abs_nonneg ρ) fun _ hn ↦ meanAbsCorr_blockEquicorrMatrix hn ρ

/-- The mean squared correlation of $\Sigma_n(\rho)$ is $O(1 / n)$ as $n \to \infty$. -/
theorem isBigO_meanSqCorr_blockEquicorrMatrix (ρ : ℝ) :
    (fun n : ℕ ↦ meanSqCorr (blockEquicorrMatrix n ρ)) =O[Filter.atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) :=
  isBigO_div_add_one (sq_nonneg ρ) fun _ hn ↦ meanSqCorr_blockEquicorrMatrix hn ρ

/-- The $\mathrm{RMS}$ correlation of $\Sigma_n(\rho)$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_rmsCorr_blockEquicorrMatrix_zero (ρ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ rmsCorr (blockEquicorrMatrix n ρ)) Filter.atTop (nhds 0) := by
  have hadd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ((tendsto_const_nhds (x := |ρ|)).div_atTop
    (Real.tendsto_sqrt_atTop.comp hadd)).congr'
    (Filter.eventually_ge_atTop 2 |>.mono fun n hn ↦ (rmsCorr_blockEquicorrMatrix hn ρ).symm)

/-! ### 3. Exact Block-Product $\mathrm{FWER}$ Identity -/

/-- Exact block-product $\mathrm{FWER}$ identity: whenever $M_n(\rho)$ is positive semidefinite,
$1 - \mathrm{FWER}(\Sigma_n(\rho), c) = (1 - \mathrm{FWER}(M_n(\rho), c))^n$. -/
theorem one_sub_fwer_blockEquicorrMatrix {n : ℕ} {ρ : ℝ}
    (hpsd : (equicorrMatrix n ρ).PosSemidef) (c : ℝ) :
    1 - fwer (blockEquicorrMatrix n ρ) c = (1 - fwer (equicorrMatrix n ρ) c) ^ n := by
  let μ_block : Measure (Fin n → EuclideanSpace ℝ (Fin n)) :=
    Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 (equicorrMatrix n ρ)
  let flatten : (Fin n → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin (n ^ 2)) :=
    fun y ↦ WithLp.toLp 2 fun i : Fin (n ^ 2) ↦
      y ((blockEquiv n).symm i).1 ((blockEquiv n).symm i).2
  have hflat_meas : Measurable flatten :=
    (MeasurableEquiv.toLp 2 (Fin (n ^ 2) → ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦
      (EuclideanSpace.proj ((blockEquiv n).symm i).2).continuous.measurable.comp
        (measurable_pi_apply ((blockEquiv n).symm i).1))
  have hmap : μ_block.map flatten =
      ProbabilityTheory.multivariateGaussian 0 (blockEquicorrMatrix n ρ) := by
    refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin (n ^ 2))) (funext fun t ↦ ?_)
    let g : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
      WithLp.toLp 2 fun r : Fin n ↦ t (blockEquiv n (k, r))
    have hinner (y : Fin n → EuclideanSpace ℝ (Fin n)) :
        ⟪flatten y, t⟫ = ∑ k : Fin n, ⟪y k, g k⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fintype.sum_equiv (blockEquiv n).symm _ (fun p ↦ t.ofLp (blockEquiv n p) * y p.1 p.2)
        fun i ↦ by simp [flatten], Fintype.sum_prod_type]
    have hquad : t.ofLp ⬝ᵥ (blockEquicorrMatrix n ρ *ᵥ t.ofLp) =
        ∑ k : Fin n, (g k).ofLp ⬝ᵥ (equicorrMatrix n ρ *ᵥ (g k).ofLp) := by
      simpa [g] using dotProduct_mulVec_blockEquicorrMatrix ρ t.ofLp
    rw [charFun_apply, integral_map hflat_meas.aemeasurable (by fun_prop)]
    have hexp_prod (y : Fin n → EuclideanSpace ℝ (Fin n)) :
        Complex.exp ((⟪flatten y, t⟫ : ℂ) * Complex.I) =
          ∏ k : Fin n, Complex.exp ((⟪y k, g k⟫ : ℂ) * Complex.I) := by
      rw [hinner y, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp_rw [hexp_prod]
    rw [integral_fintype_prod_eq_prod (f := fun k u ↦ Complex.exp ((⟪u, g k⟫ : ℂ) * Complex.I))]
    simp_rw [← charFun_apply, charFun_multivariateGaussian hpsd]
    rw [charFun_multivariateGaussian (posSemidef_blockEquicorrMatrix hpsd)]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_sum,
      Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum, hquad]
  have hmeas_set :
      MeasurableSet {x : EuclideanSpace ℝ (Fin (n ^ 2)) | ∀ i : Fin (n ^ 2), x i ≤ c} := by
    rw [show {x : EuclideanSpace ℝ (Fin (n ^ 2)) | ∀ i : Fin (n ^ 2), x i ≤ c} =
        ⋂ i : Fin (n ^ 2), (fun x : EuclideanSpace ℝ (Fin (n ^ 2)) ↦ x i) ⁻¹' Set.Iic c by
      ext x; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (by fun_prop)
  have hpre : flatten ⁻¹' {x : EuclideanSpace ℝ (Fin (n ^ 2)) | ∀ i : Fin (n ^ 2), x i ≤ c} =
      Set.univ.pi (fun _ : Fin n ↦ {u : EuclideanSpace ℝ (Fin n) | ∀ r : Fin n, u r ≤ c}) := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h k r ↦ by simpa [flatten] using h (blockEquiv n (k, r)), fun h i ↦ h _ _⟩
  rw [one_sub_fwer_eq_forall_le, ← hmap, MeasureTheory.map_measureReal_apply hflat_meas hmeas_set,
    hpre, MeasureTheory.measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← MeasureTheory.measureReal_def, ← one_sub_fwer_eq_forall_le]

/-- For $\rho \in [0, 1]$, $1 - \mathrm{FWER}(\Sigma_n(\rho), c) =
(1 - \mathrm{FWER}(M_n(\rho), c))^n$. -/
theorem one_sub_fwer_blockEquicorrMatrix_of_nonneg {n : ℕ} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (c : ℝ) :
    1 - fwer (blockEquicorrMatrix n ρ) c = (1 - fwer (equicorrMatrix n ρ) c) ^ n :=
  one_sub_fwer_blockEquicorrMatrix (posSemidef_equicorrMatrix_of_nonneg hρ₀ hρ₁) c

/-! ### 4. Subcritical Regime $0 \le \rho < 1/3$ and Disproof of Displayed Bounds -/

/-- The displayed lower-bound expression on $1 - \mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha))$
for the $n^2 \times n^2$ block-equicorrelated model. -/
def blockDisplayedLowerBound (n : ℕ) (α ρ : ℝ) : ℝ :=
  ((1 - α / (n : ℝ) ^ 2) -
    (1 - ρ) * ((1 - α / (n : ℝ) ^ 2) - (1 - α / (n : ℝ) ^ 2) ^ n)) ^ n

/-- Definitional unfolding of `blockDisplayedLowerBound`. -/
theorem blockDisplayedLowerBound_def (n : ℕ) (α ρ : ℝ) :
    blockDisplayedLowerBound n α ρ =
      ((1 - α / (n : ℝ) ^ 2) -
        (1 - ρ) * ((1 - α / (n : ℝ) ^ 2) - (1 - α / (n : ℝ) ^ 2) ^ n)) ^ n := by rfl

private lemma tendsto_zero_of_tendsto_mul {p : ℕ → ℝ} {L : ℝ}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) Filter.atTop (nhds L)) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  have hprod := hp.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hprod
  refine hprod.congr' (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  dsimp only [Function.comp_apply]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]

private lemma tendsto_one_sub_pow_of_tendsto_mul {p : ℕ → ℝ} {L : ℝ}
    (hp_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) Filter.atTop (nhds L))
    (hp_pos : ∀ᶠ n in Filter.atTop, 0 < p n) (hp_lt_one : ∀ᶠ n in Filter.atTop, p n < 1) :
    Filter.Tendsto (fun n : ℕ ↦ (1 - p n) ^ n) Filter.atTop (nhds (Real.exp (-L))) := by
  have hderiv : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1) 0 :=
    ((Real.hasDerivAt_log (by norm_num)).comp 0
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ)))).congr_deriv (by ring)
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 - t))
      (nhdsWithin 0 {0}ᶜ) (nhds (-1)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr'
      (Filter.Eventually.of_forall fun t ↦ by simp [smul_eq_mul])
  have hp_nhdsWithin : Filter.Tendsto p Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_of_tendsto_mul hp_lim,
      hp_pos.mono fun _ hn ↦ Set.mem_compl_singleton_iff.mpr hn.ne'⟩
  have hlog_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - p n))
      Filter.atTop (nhds (-L)) := by
    have hmul := hp_lim.mul (hslope.comp hp_nhdsWithin); rw [mul_neg_one] at hmul
    refine hmul.congr' (hp_pos.mono fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]; field_simp [hn.ne']
  refine ((Real.continuous_exp.tendsto (-L)).comp hlog_lim).congr' (hp_lt_one.mono fun n hn ↦ ?_)
  dsimp only [Function.comp_apply]; rw [← Real.log_pow, Real.exp_log (pow_pos (sub_pos.mpr hn) n)]

private lemma sub_pow_bounds_of_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {n : ℕ} (hn : 2 ≤ n) :
    (1 - x) * x * (((n : ℝ) - 1) * (1 - ((n : ℝ) - 1) * x)) ≤ (1 - x) - (1 - x) ^ n ∧
      (1 - x) - (1 - x) ^ n ≤ x * ((n : ℝ) - 1) := by
  have hq0 : 0 ≤ 1 - x := by linarith
  have hq1 : 1 - x ≤ 1 := by linarith
  have hgeom : 1 - (1 - x) ^ (n - 1) = x * ∑ k ∈ Finset.range (n - 1), (1 - x) ^ k := by
    have h := geom_sum_mul (1 - x) (n - 1); linear_combination h
  have hfactor : (1 - x) - (1 - x) ^ n = (1 - x) * (1 - (1 - x) ^ (n - 1)) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    ring
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_ge : ((n : ℝ) - 1) * (1 - ((n : ℝ) - 1) * x) ≤
      ∑ k ∈ Finset.range (n - 1), (1 - x) ^ k := by
    rw [← hn1, show ((n - 1 : ℕ) : ℝ) * (1 - ((n - 1 : ℕ) : ℝ) * x) =
        ∑ _k ∈ Finset.range (n - 1), (1 - ((n - 1 : ℕ) : ℝ) * x) by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x) (n - 1)
    exact (by simpa [sub_eq_add_neg, neg_mul] using hb :
      1 - ((n - 1 : ℕ) : ℝ) * x ≤ (1 - x) ^ (n - 1)).trans
      (pow_le_pow_of_le_one hq0 hq1 (Finset.mem_range.mp hk).le)
  have hsum_le : ∑ k ∈ Finset.range (n - 1), (1 - x) ^ k ≤ (n : ℝ) - 1 := by
    rw [← hn1]; exact (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ hq0 hq1).trans (by simp)
  rw [hfactor, hgeom]
  exact ⟨by nlinarith [mul_nonneg hq0 hx0], (mul_le_of_le_one_left (mul_nonneg hx0
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _)) hq1).trans
    (mul_le_mul_of_nonneg_left hsum_le hx0)⟩

/-- For $\alpha > 0$ and $\rho \in [0, 1]$, `blockDisplayedLowerBound n α ρ` converges to
$\exp(-\alpha(1 - \rho))$ as $n \to \infty$. -/
theorem tendsto_blockDisplayedLowerBound {α ρ : ℝ} (hα : 0 < α) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    Filter.Tendsto (fun n : ℕ ↦ blockDisplayedLowerBound n α ρ)
      Filter.atTop (nhds (Real.exp (-α * (1 - ρ)))) := by
  let x : ℕ → ℝ := fun n ↦ α / (n : ℝ) ^ 2; let q : ℕ → ℝ := fun n ↦ 1 - x n
  let p : ℕ → ℝ := fun n ↦ x n + (1 - ρ) * (q n - q n ^ n)
  have h1p (n : ℕ) : blockDisplayedLowerBound n α ρ = (1 - p n) ^ n := by
    rw [blockDisplayedLowerBound_def]; congr 1; dsimp only [p, q, x]; ring
  have hx_lim : Filter.Tendsto x Filter.atTop (nhds 0) := (tendsto_const_nhds (x := α)).div_atTop
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hnx_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * x n) Filter.atTop (nhds 0) :=
    ((tendsto_const_nhds (x := α)).div_atTop tendsto_natCast_atTop_atTop).congr'
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        dsimp only [x]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)])
  have hn_q_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n - q n ^ n))
      Filter.atTop (nhds α) := by
    have hdiv_lim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      exact h1.congr' (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0])
    have hlo_lim : Filter.Tendsto
        (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ) * α * q n * (1 - ((n : ℝ) - 1) * x n))
        Filter.atTop (nhds α) := by
      have hq_lim : Filter.Tendsto q Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx_lim
      have hbern : Filter.Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) - 1) * x n) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((hnx_lim.sub hx_lim).congr fun n ↦ by ring)
      simpa using (((hdiv_lim.mul_const α).mul hq_lim).mul hbern)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim (by simpa using hdiv_lim.mul_const α)
      (by filter_upwards [Filter.eventually_ge_atTop 2, hx_lim.eventually (gt_mem_nhds zero_lt_one)]
          with n hn hx1
          have hbd := (sub_pow_bounds_of_unit (by dsimp only [x]; positivity) hx1 hn).1
          exact (show ((n : ℝ) - 1) / (n : ℝ) * α * q n * (1 - ((n : ℝ) - 1) * x n) =
              (n : ℝ) * ((1 - x n) * x n * (((n : ℝ) - 1) * (1 - ((n : ℝ) - 1) * x n))) by
            dsimp only [q, x]; field_simp [(by positivity : (n : ℝ) ≠ 0)]) ▸
            mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg n))
      (by filter_upwards [Filter.eventually_ge_atTop 2, hx_lim.eventually (gt_mem_nhds zero_lt_one)]
          with n hn hx1
          have hbd := (sub_pow_bounds_of_unit (by dsimp only [x]; positivity) hx1 hn).2
          exact (show ((n : ℝ) - 1) / (n : ℝ) * α = (n : ℝ) * (x n * ((n : ℝ) - 1)) by
            dsimp only [x]; field_simp [(by positivity : (n : ℝ) ≠ 0)]) ▸
            mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg n))
  have hnp_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) Filter.atTop (nhds (α * (1 - ρ))) := by
    have hlim := hnx_lim.add (hn_q_lim.const_mul (1 - ρ))
    rw [zero_add, mul_comm (1 - ρ) α] at hlim
    exact hlim.congr fun n ↦ by dsimp only [p]; ring
  have hp_ev : (∀ᶠ n in Filter.atTop, 0 < p n) ∧ (∀ᶠ n in Filter.atTop, p n < 1) := by
    have hx_small := hx_lim.eventually (gt_mem_nhds zero_lt_one)
    refine ⟨?_, ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop 2, hx_small] with n hn hx1
      have hx_pos : 0 < x n := by dsimp only [x]; positivity
      have hqn_le : q n ^ n ≤ q n := (pow_le_pow_of_le_one (by dsimp only [q]; linarith)
        (by dsimp only [q]; linarith) (by omega)).trans_eq (pow_one _)
      have hsub_nn : 0 ≤ (1 - ρ) * (q n - q n ^ n) :=
        mul_nonneg (sub_nonneg.mpr hρ₁) (sub_nonneg.mpr hqn_le)
      dsimp only [p]; linarith
    · filter_upwards [Filter.eventually_ge_atTop 2, hx_small,
        hnx_lim.eventually (gt_mem_nhds zero_lt_one)] with n hn hx1 hnx1
      have hx_nn : 0 ≤ x n := by dsimp only [x]; positivity
      have hbd := (sub_pow_bounds_of_unit hx_nn hx1 hn).2
      have hqn_nn : 0 ≤ q n - q n ^ n := sub_nonneg.mpr ((pow_le_pow_of_le_one
        (by dsimp only [q]; linarith) (by dsimp only [q]; linarith) (by omega)).trans_eq
        (pow_one _))
      have h1ρ_le : 1 - ρ ≤ 1 := sub_le_self 1 hρ₀
      have hp_le : p n ≤ (n : ℝ) * x n := calc
        p n ≤ x n + 1 * (q n - q n ^ n) := by dsimp only [p]; nlinarith
        _ ≤ x n + x n * ((n : ℝ) - 1) := by dsimp only [q]; linarith
        _ = (n : ℝ) * x n := by ring
      exact hp_le.trans_lt hnx1
  have hexp := tendsto_one_sub_pow_of_tendsto_mul hnp_lim hp_ev.1 hp_ev.2
  rw [show -(α * (1 - ρ)) = -α * (1 - ρ) by ring] at hexp
  exact hexp.congr fun n ↦ (h1p n).symm

private lemma equicorrMatrix_submatrix_two {n : ℕ} (ρ : ℝ) {f : Fin 2 → Fin n}
    (hf : Function.Injective f) : (equicorrMatrix n ρ).submatrix f f = equicorrMatrix 2 ρ := by
  ext i j; rw [Matrix.submatrix_apply, equicorrMatrix_apply, equicorrMatrix_apply]
  rcases eq_or_ne i j with rfl | hij <;> simp [*, hf.ne]

private lemma inv_equicorrMatrix_two {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (equicorrMatrix 2 ρ)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 / (1 - ρ ^ 2) else -ρ / (1 - ρ ^ 2) := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  refine Matrix.inv_eq_right_inv ?_; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [equicorrMatrix_apply] <;> field_simp [h1ρ] <;> ring

private lemma bivariate_equicorr_joint_tail_bound {ρ c : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hc : 0 < c) :
    ProbabilityTheory.multivariateGaussianQ (equicorrMatrix 2 ρ)
        (WithLp.toLp 2 fun _ : Fin 2 ↦ c) <
      ((1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) / (2 * Real.pi) * (1 + ρ) ^ 2) *
        c ^ (-2 : ℝ) * Real.exp (-c ^ 2 / (1 + ρ)) := by
  set V := equicorrMatrix 2 ρ; set a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ c
  have hV : V.PosDef := posDef_equicorrMatrix_of_nonneg hρ₀ hρ₁
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1add : 0 < 1 + ρ := by linarith
  have hinv := inv_equicorrMatrix_two hρ₀ hρ₁
  have hdrift (i : Fin 2) : ProbabilityTheory.multivariateMillsDrift V⁻¹ a i = c / (1 + ρ) := by
    rw [ProbabilityTheory.multivariateMillsDrift_apply, hinv, Fin.sum_univ_two]
    fin_cases i <;> simp [a] <;> field_simp [h1ρ.ne', h1add.ne'] <;> ring
  have hsav := ProbabilityTheory.multivariateGaussianQ_lt_pdf_mul_inv_prod_drift hV
    (fun i ↦ by rw [hdrift i]; exact div_pos hc h1add)
  have hdet : V.det = 1 - ρ ^ 2 := by rw [Matrix.det_fin_two]; simp [V, equicorrMatrix_apply]; ring
  have hdet_inv : (V⁻¹).det ^ ((1 : ℝ) / 2) = (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hdet, Real.inv_rpow h1ρ.le,
      ← Real.rpow_neg h1ρ.le]; congr 1; ring
  have hquad : -(1 / 2 : ℝ) * (a.ofLp ⬝ᵥ (V⁻¹).mulVec a.ofLp) = -c ^ 2 / (1 + ρ) := by
    have hmul (i : Fin 2) : (V⁻¹).mulVec a.ofLp i = c / (1 + ρ) := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hinv]
      fin_cases i <;> simp [a] <;> field_simp [h1ρ.ne', h1add.ne'] <;> ring
    simp only [dotProduct, Fin.sum_univ_two, hmul, a]; field_simp [h1add.ne']; ring
  have hpdf : TauCeti.Probability.multivariateGaussianPDFReal 0 V a =
      (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) / (2 * Real.pi) * Real.exp (-c ^ 2 / (1 + ρ)) := by
    rw [ProbabilityTheory.multivariateGaussianPDFReal_zero_eq_inv_det hV a, hdet_inv, hquad]
    simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num
  have hprod : (∏ i : Fin 2, ProbabilityTheory.multivariateMillsDrift V⁻¹ a i)⁻¹ =
      (1 + ρ) ^ 2 * c ^ (-2 : ℝ) := by
    rw [Fin.prod_univ_two, hdrift 0, hdrift 1, Real.rpow_neg hc.le, Real.rpow_two]
    field_simp [hc.ne', h1add.ne']
  rw [hpdf, hprod] at hsav; linarith

private lemma gaussianQ_bonferroniThreshold_sq {α : ℝ} {n : ℕ} (hα : 0 < α)
    (hn : Real.sqrt α + 1 < n) :
    ProbabilityTheory.gaussianQ (bonferroniThreshold α (n ^ 2)) = α / (n : ℝ) ^ 2 := by
  have hsq : α < (n : ℝ) ^ 2 := calc
    α = (Real.sqrt α) ^ 2 := (Real.sq_sqrt hα.le).symm
    _ < (n : ℝ) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg α]) (by linarith)
  have h := gaussianQ_bonferroniThreshold hα (by exact_mod_cast hsq : α < ((n ^ 2 : ℕ) : ℝ))
  push_cast at h; exact h

private lemma exp_neg_sq_div_two_le_of_bonferroni {α : ℝ} {n : ℕ} (hα : 0 < α)
    (hn : Real.sqrt α + 1 < n) (hc1 : 1 ≤ bonferroniThreshold α (n ^ 2)) :
    Real.exp (-(bonferroniThreshold α (n ^ 2)) ^ 2 / 2) ≤
      2 * Real.sqrt (2 * Real.pi) * α * bonferroniThreshold α (n ^ 2) / (n : ℝ) ^ 2 := by
  set c := bonferroniThreshold α (n ^ 2); have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hdiv : 1 / (2 * c) ≤ c / (c ^ 2 + 1) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hlt := hdiv.trans_lt (ProbabilityTheory.div_add_one_lt_millsRatio c)
  rw [ProbabilityTheory.millsRatio_def, lt_div_iff₀ (gaussianPDFReal_pos 0 1 c one_ne_zero),
    TauCeti.Probability.gaussianPDFReal_zero_one, show -(c ^ 2 / 2) = -c ^ 2 / 2 by ring,
    gaussianQ_bonferroniThreshold_sq hα hn] at hlt
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hmul := mul_lt_mul_of_pos_right hlt (mul_pos (by positivity : 0 < 2 * c) hsqrt_pos)
  exact ((show 1 / (2 * c) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / 2)) *
      (2 * c * Real.sqrt (2 * Real.pi)) = Real.exp (-c ^ 2 / 2) by
    field_simp [hc_pos.ne', hsqrt_pos.ne']) ▸
    (show α / (n : ℝ) ^ 2 * (2 * c * Real.sqrt (2 * Real.pi)) =
      2 * Real.sqrt (2 * Real.pi) * α * c / (n : ℝ) ^ 2 by ring) ▸ hmul).le

/-- Subcritical limit theorem: for every $0 \le \rho < 1 / 3$ and $\alpha > 0$,
$\mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha)) \to 1 - e^{-\alpha}$ as $n \to \infty$, matching
the asymptotic $\mathrm{FWER}$ under independence. -/
theorem tendsto_fwer_blockEquicorrMatrix_of_lt_one_third {α ρ : ℝ}
    (hα : 0 < α) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1 / 3) :
    Filter.Tendsto
      (fun n : ℕ ↦ fwer (blockEquicorrMatrix n ρ) (bonferroniThreshold α (n ^ 2)))
      Filter.atTop (nhds (1 - Real.exp (-α))) := by
  have hρ_lt1 : ρ < 1 := by linarith
  have hR : ∀ n, IsCorrelationMatrix (equicorrMatrix n ρ) := fun n ↦
    isCorrelationMatrix_equicorrMatrix_of_nonneg hρ₀ hρ_lt1.le
  let c : ℕ → ℝ := fun n ↦ bonferroniThreshold α (n ^ 2)
  have hc_top : Filter.Tendsto c Filter.atTop Filter.atTop :=
    (tendsto_bonferroniThreshold_atTop hα).comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)
  let P2 : ℝ → ℝ := fun t ↦
    ProbabilityTheory.multivariateGaussianQ (equicorrMatrix 2 ρ) (WithLp.toLp 2 fun _ : Fin 2 ↦ t)
  let C₀ : ℝ := (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) / (2 * Real.pi) * (1 + ρ) ^ 2
  let K : ℝ := 2 * Real.sqrt (2 * Real.pi) * α; let p_exp : ℝ := 2 / (1 + ρ)
  have hp_pos : 0 < p_exp := by dsimp only [p_exp]; positivity
  have hrem_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ((Nat.choose n 2 : ℝ) * P2 (c n)))
      Filter.atTop (nhds 0) := by
    let C_all : ℝ := C₀ * K ^ p_exp
    have hexp_pos : 0 < 4 / (1 + ρ) - 3 := by
      have : (3 : ℝ) < 4 / (1 + ρ) := by rw [lt_div_iff₀ (by linarith)]; linarith
      linarith
    have hrpow_lim : Filter.Tendsto (fun n : ℕ ↦ C_all * (n : ℝ) ^ (3 - 4 / (1 + ρ)))
        Filter.atTop (nhds 0) := by
      simpa [show -(4 / (1 + ρ) - 3) = 3 - 4 / (1 + ρ) by ring] using
        ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul C_all
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n)
      (mul_nonneg (Nat.cast_nonneg _) (ProbabilityTheory.multivariateGaussianQ_nonneg _ _)))
      ?_ hrpow_lim
    filter_upwards [Filter.eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.sqrt α + 1),
      hc_top.eventually_ge_atTop 1] with n hn hnα hc1
    have hc_pos : 0 < c n := lt_of_lt_of_le zero_lt_one hc1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hpow_le : Real.exp (-(c n) ^ 2 / (1 + ρ)) ≤ (K * c n / (n : ℝ) ^ 2) ^ p_exp :=
      (by rw [← Real.exp_mul]; congr 1; dsimp only [p_exp]; ring :
        (Real.exp (-(c n) ^ 2 / 2)) ^ p_exp = Real.exp (-(c n) ^ 2 / (1 + ρ))) ▸
      Real.rpow_le_rpow (Real.exp_pos _).le (exp_neg_sq_div_two_le_of_bonferroni hα hnα hc1)
        hp_pos.le
    have hsplit : (K * c n / (n : ℝ) ^ 2) ^ p_exp =
        K ^ p_exp * (c n) ^ p_exp * (n : ℝ) ^ (-4 / (1 + ρ)) := by
      have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
      have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      rw [Real.div_rpow (mul_nonneg hK_nn hc_pos.le) hn2_nn, Real.mul_rpow hK_nn hc_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hn2_nn, ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul hn_pos.le]; congr 2; dsimp only [p_exp]; ring
    have hchoose : (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h2 := two_mul_choose_two n (by omega); nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hc_comb : c n ^ (-2 : ℝ) * c n ^ p_exp ≤ 1 := by
      rw [← Real.rpow_add hc_pos, show (-2 : ℝ) + p_exp = p_exp - 2 by ring]
      refine Real.rpow_le_one_of_one_le_of_nonpos hc1 ?_
      dsimp only [p_exp]; rw [sub_nonpos, div_le_iff₀ (by linarith)]; linarith
    have hC0_nn : 0 ≤ C₀ := by
      have : 0 ≤ (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by nlinarith) _
      dsimp only [C₀]; positivity
    have hP2_le : P2 (c n) ≤ C_all * (n : ℝ) ^ (-4 / (1 + ρ)) := calc
      P2 (c n) ≤ C₀ * c n ^ (-2 : ℝ) * Real.exp (-(c n) ^ 2 / (1 + ρ)) :=
          (bivariate_equicorr_joint_tail_bound hρ₀ hρ_lt1 hc_pos).le
      _ ≤ C₀ * c n ^ (-2 : ℝ) * (K ^ p_exp * c n ^ p_exp * (n : ℝ) ^ (-4 / (1 + ρ))) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans_eq hsplit)
            (mul_nonneg hC0_nn (Real.rpow_nonneg hc_pos.le _))
      _ = C_all * (c n ^ (-2 : ℝ) * c n ^ p_exp) * (n : ℝ) ^ (-4 / (1 + ρ)) := by
          dsimp only [C_all]; ring
      _ ≤ C_all * (n : ℝ) ^ (-4 / (1 + ρ)) := by
          simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_comb
            (mul_nonneg hC0_nn (Real.rpow_nonneg (by dsimp only [K]; positivity) _)))
            (Real.rpow_nonneg hn_pos.le _)
    have hn3 : (n : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (-4 / (1 + ρ)) = (n : ℝ) ^ (3 - 4 / (1 + ρ)) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, Nat.cast_ofNat,
        show (n : ℝ) * (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 : ℝ) by simp,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    calc (n : ℝ) * ((Nat.choose n 2 : ℝ) * P2 (c n))
        ≤ (n : ℝ) * ((n : ℝ) ^ 2 * (C_all * (n : ℝ) ^ (-4 / (1 + ρ)))) := by
          gcongr; exact ProbabilityTheory.multivariateGaussianQ_nonneg _ _
      _ = C_all * (n : ℝ) ^ (3 - 4 / (1 + ρ)) := by rw [← hn3]; ring
  have hsingle_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * fwer (equicorrMatrix n ρ) (c n))
      Filter.atTop (nhds α) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := α)).sub hrem_lim) tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2,
        tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.sqrt α + 1)] with n hn hnα
      have hbonf2 := fwerTruncated_le_fwer_of_even even_two (equicorrMatrix n ρ) (c n)
      have htrunc2 : fwerTruncated 2 (equicorrMatrix n ρ) (c n) =
          (n : ℝ) * ProbabilityTheory.gaussianQ (c n) - (Nat.choose n 2 : ℝ) * P2 (c n) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, fwerTruncated_succ, fwerTruncated_one_step (hR n)]
        have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            subsetJointTail (equicorrMatrix n ρ) (c n) S = P2 (c n) := fun S hS ↦ by
          have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
          rw [subsetJointTail_eq_orderEmbOfFin (hR n).posSemidef (c n) hScard,
            equicorrMatrix_submatrix_two ρ (S.orderEmbOfFin hScard).injective]
          dsimp only [P2]; rw [ProbabilityTheory.multivariateGaussianQ_def]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_one, neg_one_mul]; ring
      rw [htrunc2, gaussianQ_bonferroniThreshold_sq hα hnα] at hbonf2
      have hmul_le := mul_le_mul_of_nonneg_left hbonf2 (Nat.cast_nonneg (α := ℝ) n)
      have hmul_eq : (n : ℝ) * ((n : ℝ) * (α / (n : ℝ) ^ 2) - (Nat.choose n 2 : ℝ) * P2 (c n)) =
          α - (n : ℝ) * ((Nat.choose n 2 : ℝ) * P2 (c n)) := by
        field_simp [(by positivity : (n : ℝ) ≠ 0)]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 2,
        tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.sqrt α + 1)] with n hn hnα
      have hup := fwer_le_mul_gaussianQ (hR n) (c n)
      rw [gaussianQ_bonferroniThreshold_sq hα hnα] at hup
      have hmul_le := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (α := ℝ) n)
      have hmul_eq : (n : ℝ) * ((n : ℝ) * (α / (n : ℝ) ^ 2)) = α := by
        field_simp [(by positivity : (n : ℝ) ≠ 0)]
      linarith
  have hp_pos_ev : ∀ᶠ n in Filter.atTop, 0 < fwer (equicorrMatrix n ρ) (c n) :=
    ((Filter.eventually_ge_atTop 1).and
      (hsingle_lim.eventually (lt_mem_nhds (half_lt_self hα)))).mono
      fun n ⟨hn, hgt⟩ ↦ pos_of_mul_pos_right
        (by linarith : 0 < (n : ℝ) * fwer (equicorrMatrix n ρ) (c n)) (by positivity)
  have hp_lt_one_ev : ∀ᶠ n in Filter.atTop, fwer (equicorrMatrix n ρ) (c n) < 1 :=
    (tendsto_zero_of_tendsto_mul hsingle_lim).eventually (gt_mem_nhds zero_lt_one)
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_sub_pow_of_tendsto_mul hsingle_lim hp_pos_ev hp_lt_one_ev)).congr fun n ↦ ?_
  dsimp only [c]
  linarith [one_sub_fwer_blockEquicorrMatrix_of_nonneg (n := n) hρ₀ hρ_lt1.le (c n)]

/-- Disproof of the displayed block lower bound for every $0 < \rho < 1/3$ and $\alpha > 0$:
all sufficiently large $\Sigma_n(\rho)$ are strictly positive-definite correlation matrices for
which $1 - \mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha)) < \mathrm{blockDisplayedLowerBound}(n,
\alpha, \rho)$. -/
theorem not_eventually_one_sub_fwer_ge_blockDisplayedLowerBound {α ρ : ℝ}
    (hα : 0 < α) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1 / 3) :
    ∃ N : ℕ, ∀ n ≥ N,
      (blockEquicorrMatrix n ρ).PosDef ∧ IsCorrelationMatrix (blockEquicorrMatrix n ρ) ∧
      1 - fwer (blockEquicorrMatrix n ρ) (bonferroniThreshold α (n ^ 2)) <
        blockDisplayedLowerBound n α ρ := by
  have hρ_lt1 : ρ < 1 := by linarith
  have h1_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - fwer (blockEquicorrMatrix n ρ) (bonferroniThreshold α (n ^ 2)))
      Filter.atTop (nhds (Real.exp (-α))) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_fwer_blockEquicorrMatrix_of_lt_one_third hα hρ₀.le hρ₁)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((tendsto_blockDisplayedLowerBound hα hρ₀.le hρ_lt1.le).sub h1_lim).eventually
      (lt_mem_nhds (sub_pos.mpr (by rw [Real.exp_lt_exp]; nlinarith))) |>.mono
      fun _ hn ↦ sub_pos.mp hn)
  exact ⟨N, fun n hn ↦ ⟨posDef_blockEquicorrMatrix_of_nonneg hρ₀.le hρ_lt1,
    isCorrelationMatrix_blockEquicorrMatrix_of_nonneg hρ₀.le hρ_lt1.le, hN n hn⟩⟩

/-- Explicit counterexample to the asymptotic bound $\mathrm{FWER} \le \alpha(1 - \rho)$: at
$\rho = 1/4$ and $\alpha = 1/10$, all $\Sigma_n(1/4)$ are strictly positive-definite correlation
matrices yet $\mathrm{FWER}(\Sigma_n(1/4), c_{n^2}(1/10)) > (1/10)(1 - 1/4)$ for all sufficiently
large $n$. -/
theorem errata_blockEquicorr_counterexample :
    ∃ N : ℕ, ∀ n ≥ N,
      (blockEquicorrMatrix n (1 / 4)).PosDef ∧
      IsCorrelationMatrix (blockEquicorrMatrix n (1 / 4)) ∧
      (1 / 10 : ℝ) * (1 - 1 / 4) <
        fwer (blockEquicorrMatrix n (1 / 4)) (bonferroniThreshold (1 / 10) (n ^ 2)) := by
  have hexp_ub : Real.exp (-(1 / 10 : ℝ)) ≤ 181 / 200 := by
    have ht := Real.exp_neg_le_expNegTaylorPoly_odd 1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hpoly : Real.expNegTaylorPoly (2 * 1 + 1) (1 / 10) = 181 / 200 := by
      simp [Real.expNegTaylorPoly_def, Finset.sum_range_succ]; norm_num
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_fwer_blockEquicorrMatrix_of_lt_one_third
    (by norm_num) (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1 / 3)).eventually
    (lt_mem_nhds (by linarith : (1 / 10 : ℝ) * (1 - 1 / 4) < 1 - Real.exp (-(1 / 10 : ℝ)))))
  exact ⟨N, fun n hn ↦ ⟨posDef_blockEquicorrMatrix_of_nonneg (by norm_num) (by norm_num),
    isCorrelationMatrix_blockEquicorrMatrix_of_nonneg (by norm_num) (by norm_num), hN n hn⟩⟩

/-! ### 5. Supercritical Regime $1/2 < \rho \le 1$ -/

private lemma one_sub_one_sub_pow_le {p : ℝ} (m : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (1 - p) ^ m ≤ (m : ℝ) * p := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ, Nat.cast_succ]; nlinarith

/-- For every $n \ge 1$, the $n$-dimensional equicorrelated Gaussian with $\rho = 1$ collapses to a
common scalar standard normal variable, so $\mathrm{FWER}(M_n(1), c) = Q(c)$. -/
theorem fwer_equicorrMatrix_one_eq_gaussianQ {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    fwer (equicorrMatrix n 1) c = ProbabilityTheory.gaussianQ c := by
  let diagMap : ℝ → EuclideanSpace ℝ (Fin n) := fun z ↦ WithLp.toLp 2 fun _ : Fin n ↦ z
  have hdiag_meas : Measurable diagMap := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hpsd : (equicorrMatrix n 1).PosSemidef :=
    posSemidef_equicorrMatrix_of_nonneg zero_le_one le_rfl
  have hmap : (ProbabilityTheory.gaussianReal 0 1).map diagMap =
      ProbabilityTheory.multivariateGaussian 0 (equicorrMatrix n 1) := by
    refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin n)) (funext fun t ↦ ?_)
    have hinner (z : ℝ) : ⟪diagMap z, t⟫ = (∑ i : Fin n, t i) * z := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagMap]
      rw [← Finset.sum_mul, mul_comm]
    have hquad : t.ofLp ⬝ᵥ (equicorrMatrix n 1 *ᵥ t.ofLp) = (∑ i : Fin n, t i) ^ 2 := by
      rw [dotProduct_mulVec_equicorrMatrix]; ring
    rw [charFun_apply, integral_map hdiag_meas.aemeasurable (by fun_prop)]
    simp_rw [hinner, Complex.ofReal_mul, ← charFun_apply_real, charFun_gaussianReal]
    rw [charFun_multivariateGaussian hpsd]; simp [hquad]
  have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i} := by
    rw [show {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i} =
        ⋃ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioi c by ext x; simp]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_Ioi.preimage (by fun_prop)
  have hpre : diagMap ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i} = Set.Ioi c := by
    ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, diagMap]
    exact ⟨fun ⟨_, hi⟩ ↦ hi, fun h ↦ ⟨⟨0, hn⟩, h⟩⟩
  rw [fwer_def, ← hmap, MeasureTheory.map_measureReal_apply hdiag_meas hmeas_set, hpre,
    ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]

/-- At $\rho = 1$, $\mathrm{FWER}(\Sigma_n(1), c_{n^2}(\alpha)) \to 0$ as $n \to \infty$ for every
$\alpha > 0$. -/
theorem tendsto_fwer_blockEquicorrMatrix_zero_one_corr {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun n : ℕ ↦ fwer (blockEquicorrMatrix n 1) (bonferroniThreshold α (n ^ 2)))
      Filter.atTop (nhds 0) := by
  have hp_lim : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) * fwer (equicorrMatrix n 1) (bonferroniThreshold α (n ^ 2)))
      Filter.atTop (nhds 0) := by
    refine ((tendsto_const_nhds (x := α)).div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.sqrt α + 1)] with n hn hnα
    rw [fwer_equicorrMatrix_one_eq_gaussianQ hn, gaussianQ_bonferroniThreshold_sq hα hnα]
    field_simp [(by positivity : (n : ℝ) ≠ 0)]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ fwer_nonneg _ _)
    (Filter.Eventually.of_forall fun n ↦ ?_) hp_lim
  have hid := one_sub_fwer_blockEquicorrMatrix_of_nonneg (n := n) zero_le_one le_rfl
    (bonferroniThreshold α (n ^ 2))
  have hle := one_sub_one_sub_pow_le n
    (fwer_nonneg (equicorrMatrix n 1) (bonferroniThreshold α (n ^ 2)))
    (fwer_le_one (equicorrMatrix n 1) (bonferroniThreshold α (n ^ 2)))
  linarith

/-- Factor representation of $\mathcal{N}(0, M_n(\rho))$ for $\rho \in [0, 1]$. -/
theorem map_factor_eq_multivariateGaussian_equicorrMatrix (n : ℕ) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ((ProbabilityTheory.gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)).map
      (fun p : ℝ × (Fin n → ℝ) ↦ WithLp.toLp 2 fun i : Fin n ↦
        Real.sqrt ρ * p.1 + Real.sqrt (1 - ρ) * p.2 i) =
      ProbabilityTheory.multivariateGaussian 0 (equicorrMatrix n ρ) := by
  let factorMap : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦
    WithLp.toLp 2 fun i : Fin n ↦ Real.sqrt ρ * p.1 + Real.sqrt (1 - ρ) * p.2 i
  have hf_meas : Measurable factorMap := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_const.mul measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))
  refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin n)) (funext fun t ↦ ?_)
  have hinner (p : ℝ × (Fin n → ℝ)) : ⟪factorMap p, t⟫ =
      (∑ i : Fin n, Real.sqrt ρ * t i) * p.1 + ∑ i : Fin n, (Real.sqrt (1 - ρ) * t i) * p.2 i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, factorMap]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [charFun_apply, integral_map hf_meas.aemeasurable (by fun_prop)]
  have hexp_split (p : ℝ × (Fin n → ℝ)) :
      Complex.exp ((⟪factorMap p, t⟫ : ℂ) * Complex.I) =
        Complex.exp (((∑ i : Fin n, Real.sqrt ρ * t i) * p.1 : ℂ) * Complex.I) *
          ∏ i : Fin n, Complex.exp ((↑(Real.sqrt (1 - ρ) * t i * p.2 i) : ℂ) * Complex.I) := by
    rw [hinner p, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
    congr 1; rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp_split]
  rw [MeasureTheory.integral_prod_mul
    (f := fun z : ℝ ↦ Complex.exp (((∑ i : Fin n, Real.sqrt ρ * t i) * z : ℂ) * Complex.I))
    (g := fun w : Fin n → ℝ ↦
      ∏ i : Fin n, Complex.exp ((↑(Real.sqrt (1 - ρ) * t i * w i) : ℂ) * Complex.I)),
    integral_fintype_prod_eq_prod
      (f := fun i y ↦ Complex.exp ((↑(Real.sqrt (1 - ρ) * t i * y) : ℂ) * Complex.I))]
  have hcf_z : (∫ z : ℝ, Complex.exp (((∑ i : Fin n, Real.sqrt ρ * t i) * z : ℂ) * Complex.I)
      ∂ProbabilityTheory.gaussianReal 0 1) =
      Complex.exp (-(↑(∑ i : Fin n, Real.sqrt ρ * t i) : ℂ) ^ 2 / 2) := by
    simpa [charFun_apply_real, neg_div] using
      charFun_gaussianReal (μ := 0) (v := 1) (∑ i : Fin n, Real.sqrt ρ * t i)
  have hcf_w (i : Fin n) : (∫ y : ℝ,
      Complex.exp ((↑(Real.sqrt (1 - ρ) * t i * y) : ℂ) * Complex.I)
      ∂ProbabilityTheory.gaussianReal 0 1) =
      Complex.exp (-(↑(Real.sqrt (1 - ρ) * t i) : ℂ) ^ 2 / 2) := by
    simpa [charFun_apply_real, mul_assoc, neg_div] using
      charFun_gaussianReal (μ := 0) (v := 1) (Real.sqrt (1 - ρ) * t i)
  simp_rw [hcf_z, hcf_w, ← Complex.exp_sum, ← Complex.exp_add]
  rw [charFun_multivariateGaussian (posSemidef_equicorrMatrix_of_nonneg hρ₀ hρ₁)]; congr 1
  have hquad : t.ofLp ⬝ᵥ (equicorrMatrix n ρ *ᵥ t.ofLp) =
      (∑ i : Fin n, Real.sqrt ρ * t i) ^ 2 + ∑ i : Fin n, (Real.sqrt (1 - ρ) * t i) ^ 2 := by
    rw [dotProduct_mulVec_equicorrMatrix, add_comm,
      show (∑ i : Fin n, Real.sqrt ρ * t i) ^ 2 = ρ * (∑ i : Fin n, t i) ^ 2 by
        rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt hρ₀]]
    simp_rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hρ₁), ← Finset.mul_sum]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad]
  push_cast; simp only [Finset.sum_neg_distrib, ← Finset.sum_div]; ring

private lemma pi_gaussian_coord_gt_eq (n : ℕ) (b : ℝ) (i : Fin n) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).real
      {w : Fin n → ℝ | b < w i} = ProbabilityTheory.gaussianQ b := by
  have hpre : {w : Fin n → ℝ | b < w i} =
      Set.univ.pi (fun j : Fin n ↦ if j = i then Set.Ioi b else Set.univ) := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h j ↦ by split_ifs with hji <;> [exact hji ▸ h; trivial], fun h ↦ by simpa using h i⟩
  rw [hpre, MeasureTheory.measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod : (∏ j : Fin n,
      ((ProbabilityTheory.gaussianReal 0 1) (if j = i then Set.Ioi b else Set.univ)).toReal) =
      ∏ j : Fin n, if j = i then ProbabilityTheory.gaussianQ b else 1 :=
    Finset.prod_congr rfl fun j _ ↦ by
      split_ifs <;> [rw [← MeasureTheory.measureReal_def,
        ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]; simp]
  rw [hprod, Finset.prod_ite_eq']; simp

private lemma factor_prod_rect_le {n : ℕ} (a b : ℝ) :
    ((ProbabilityTheory.gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)).real
      {p : ℝ × (Fin n → ℝ) | a < p.1 ∧ ∃ i : Fin n, b < p.2 i} ≤
      (n : ℝ) * ProbabilityTheory.gaussianQ a * ProbabilityTheory.gaussianQ b := by
  rw [show {p : ℝ × (Fin n → ℝ) | a < p.1 ∧ ∃ i : Fin n, b < p.2 i} =
      Set.Ioi a ×ˢ (⋃ i : Fin n, {w : Fin n → ℝ | b < w i}) by ext p; simp,
    MeasureTheory.measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def,
    ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
  have hunion : (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).real
      (⋃ i : Fin n, {w : Fin n → ℝ | b < w i}) ≤ (n : ℝ) * ProbabilityTheory.gaussianQ b :=
    (MeasureTheory.measureReal_iUnion_fintype_le _).trans (by simp [pi_gaussian_coord_gt_eq])
  nlinarith [mul_le_mul_of_nonneg_left hunion (ProbabilityTheory.gaussianQ_nonneg a)]

private lemma factor_snd_exists_gt_le {n : ℕ} (b : ℝ) :
    ((ProbabilityTheory.gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)).real
      {p : ℝ × (Fin n → ℝ) | ∃ i : Fin n, b < p.2 i} ≤ (n : ℝ) * ProbabilityTheory.gaussianQ b := by
  rw [show {p : ℝ × (Fin n → ℝ) | ∃ i : Fin n, b < p.2 i} =
      ⋃ i : Fin n, Set.univ ×ˢ {w : Fin n → ℝ | b < w i} by ext p; simp]
  refine (MeasureTheory.measureReal_iUnion_fintype_le _).trans ?_
  have hterm (i : Fin n) : ((ProbabilityTheory.gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)).real
      (Set.univ ×ˢ {w : Fin n → ℝ | b < w i}) = ProbabilityTheory.gaussianQ b := by
    rw [MeasureTheory.measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      show ((ProbabilityTheory.gaussianReal 0 1) Set.univ).toReal = 1 by simp, one_mul,
      ← MeasureTheory.measureReal_def, pi_gaussian_coord_gt_eq]
  simp [hterm]

private lemma exists_mem_bin_of_pos_of_le {M : ℕ} (hM : 1 ≤ M) {a z : ℝ}
    (hz0 : 0 < z) (hza : z ≤ a) :
    ∃ m ∈ Finset.range M, (m : ℝ) * (a / (M : ℝ)) < z ∧
      z ≤ ((m + 1 : ℕ) : ℝ) * (a / (M : ℝ)) := by
  let S : Finset ℕ := (Finset.range M).filter fun m ↦ z ≤ ((m + 1 : ℕ) : ℝ) * (a / (M : ℝ))
  have hS_ne : S.Nonempty := ⟨M - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    rw [show M - 1 + 1 = M by omega]
    simpa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega) : (M : ℝ) ≠ 0)] using hza⟩⟩
  let m := S.min' hS_ne; have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
  refine ⟨m, (Finset.mem_filter.mp hm_mem).1, ?_, (Finset.mem_filter.mp hm_mem).2⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simpa [hm0] using hz0
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hk_not : k ∉ S := fun hm ↦ Nat.not_succ_le_self k (hk ▸ Finset.min'_le S k hm)
    exact hk ▸ lt_of_not_ge fun hle ↦ hk_not (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1; omega),
       hle⟩)

private lemma log_le_rpow_div {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) : Real.log u ≤ u ^ δ / δ := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu δ)
  rw [Real.log_rpow hu] at h; rw [le_div_iff₀ hδ]; linarith

private lemma bonferroniThreshold_asymptotic_band {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 - ε) * Real.sqrt (Real.log (n : ℝ)) ≤ bonferroniThreshold α (n ^ 2) ∧
      bonferroniThreshold α (n ^ 2) ≤ (2 + ε) * Real.sqrt (Real.log (n : ℝ)) := by
  let c : ℕ → ℝ := fun n ↦ bonferroniThreshold α (n ^ 2)
  have hc_top : Filter.Tendsto c Filter.atTop Filter.atTop :=
    (tendsto_bonferroniThreshold_atTop hα).comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup_ev : ∀ᶠ n : ℕ in Filter.atTop, c n ≤ (2 + ε) * Real.sqrt (Real.log (n : ℝ)) := by
    have hC_lim : Filter.Tendsto (fun n : ℕ ↦ (-2 * Real.log (2 * α)) / Real.log (n : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog_top
    filter_upwards [Filter.eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.sqrt α + 1),
      hc_top.eventually_ge_atTop 0, hlog_top.eventually_gt_atTop 1,
      hC_lim.eventually (gt_mem_nhds (by positivity : 0 < 4 * ε + ε ^ 2))]
      with n hn hnα hc0 hlog1 hC
    have hchern := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hc0
    rw [gaussianQ_bonferroniThreshold_sq hα hnα] at hchern
    have hrec : Real.exp (c n ^ 2 / 2) ≤ (n : ℝ) ^ 2 / (2 * α) := by
      have hexp_mul : Real.exp (c n ^ 2 / 2) * Real.exp (-(c n) ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, show c n ^ 2 / 2 + -(c n) ^ 2 / 2 = 0 by ring, Real.exp_zero]
      have hstep : α / (n : ℝ) ^ 2 * Real.exp (c n ^ 2 / 2) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right hchern (Real.exp_pos _).le).trans_eq
          (by rw [mul_assoc, mul_comm (Real.exp (-(c n) ^ 2 / 2)), hexp_mul, mul_one])
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hmul_n : (n : ℝ) ^ 2 * (α / (n : ℝ) ^ 2 * Real.exp (c n ^ 2 / 2)) =
          α * Real.exp (c n ^ 2 / 2) := by field_simp [hn_pos.ne']
      rw [div_eq_mul_inv ((n : ℝ) ^ 2) (2 * α), le_mul_inv_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hstep hn_pos.le]
    have hlog_le := Real.log_le_log (Real.exp_pos _) hrec
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Nat.cast_ofNat] at hlog_le
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hC_mul := (div_lt_iff₀ hlog_pos).mp hC
    have hsq_bound : c n ^ 2 ≤ ((2 + ε) * Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlog_pos.le]; linarith
    exact (Real.le_sqrt_of_sq_le hsq_bound).trans (by rw [Real.sqrt_sq (by positivity)])
  have hlo_ev : ∀ᶠ n : ℕ in Filter.atTop, (2 - ε) * Real.sqrt (Real.log (n : ℝ)) ≤ c n := by
    by_cases h2ε : 2 - ε ≤ 0
    · exact (hc_top.eventually_ge_atTop 0).mono fun n hc0 ↦
        (mul_nonpos_of_nonpos_of_nonneg h2ε (Real.sqrt_nonneg _)).trans hc0
    · have h2ε_pos : 0 < 2 - ε := lt_of_not_ge h2ε; have hδ_pos : 0 < 4 * ε - ε ^ 2 := by nlinarith
      let C2 : ℝ := 2 * Real.sqrt (2 * Real.pi) * α * (2 + ε)
      have hC2_pos : 0 < C2 := by positivity
      have hlog_log_lim : Filter.Tendsto
          (fun n : ℕ ↦ (2 * Real.log C2 + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ))
          Filter.atTop (nhds 0) := by
        have hlog_div : Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) := by
          refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun y hy ↦
            div_nonneg (Real.log_nonneg hy) (by linarith)⟩)
            (Filter.eventually_atTop.mpr ⟨1, fun y hy ↦ by
              have hy_pos : 0 < y := by linarith
              calc Real.log y / y ≤ (y ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) / y :=
                  div_le_div_of_nonneg_right (log_le_rpow_div (by norm_num) hy_pos) hy_pos.le
                _ = 2 * y ^ (-(1 / 2 : ℝ)) := by
                  rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hy_pos,
                    Real.rpow_one]; ring⟩)
            (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2)
        have hadd := ((tendsto_const_nhds (x := 2 * Real.log C2)).div_atTop hlog_top).add
          (hlog_div.comp hlog_top)
        rw [add_zero] at hadd; exact hadd.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
      filter_upwards [Filter.eventually_ge_atTop 3,
        tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.sqrt α + 1),
        hc_top.eventually_ge_atTop 1, hup_ev, hlog_top.eventually_gt_atTop 1,
        hlog_log_lim.eventually (gt_mem_nhds hδ_pos)] with n hn hnα hc1 hup hlog1 hrem
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hexp_le2 :
          Real.exp (-(c n) ^ 2 / 2) ≤ C2 * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ 2 :=
        ((exp_neg_sq_div_two_le_of_bonferroni hα hnα hc1).trans (by gcongr :
          2 * Real.sqrt (2 * Real.pi) * α * c n / (n : ℝ) ^ 2 ≤
            2 * Real.sqrt (2 * Real.pi) * α * ((2 + ε) * Real.sqrt (Real.log (n : ℝ))) /
              (n : ℝ) ^ 2)).trans_eq (by dsimp only [C2]; ring)
      have hlog_le := Real.log_le_log (Real.exp_pos _) hexp_le2
      rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
        Real.log_mul hC2_pos.ne' (Real.sqrt_pos.mpr hlog_pos).ne',
        Real.sqrt_eq_rpow, Real.log_rpow hlog_pos, Real.log_pow, Nat.cast_ofNat] at hlog_le
      have hrem_mul := (div_lt_iff₀ hlog_pos).mp hrem
      have hsq_lo : ((2 - ε) * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ c n ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlog_pos.le]; linarith
      exact (abs_of_nonneg (mul_nonneg h2ε_pos.le (Real.sqrt_nonneg _))) ▸
        (abs_of_nonneg (zero_le_one.trans hc1)) ▸ (sq_le_sq.mp hsq_lo)
  exact hlo_ev.and hup_ev

private lemma rpow_mul_gaussianQ_le {t k m r : ℝ} {n : ℕ} (hn : 1 ≤ n) (ht : 0 ≤ t)
    (hsq : k * Real.log (n : ℝ) ≤ t ^ 2 / 2) (hr : m - k ≤ r) :
    (n : ℝ) ^ m * ProbabilityTheory.gaussianQ t ≤ (1 / 2 : ℝ) * (n : ℝ) ^ r := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hch := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two ht
  rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring] at hch
  have hexp : Real.exp (-(t ^ 2 / 2)) ≤ (n : ℝ) ^ (-k) :=
    (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.rpow_def_of_pos hn_pos (-k)).symm
  have hpow : (n : ℝ) ^ m * (n : ℝ) ^ (-k) ≤ (n : ℝ) ^ r := by
    rw [← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  exact (mul_le_mul_of_nonneg_left (hch.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
    (Real.rpow_nonneg hn_pos.le _)).trans ((by ring :
      (n : ℝ) ^ m * ((1 / 2) * (n : ℝ) ^ (-k)) = (1 / 2 : ℝ) * ((n : ℝ) ^ m * (n : ℝ) ^ (-k))) ▸
    mul_le_mul_of_nonneg_left hpow (by norm_num))

private lemma supercritical_piece1 {ρ ε δ c : ℝ} {n : ℕ} (hρ₀ : 1 / 2 < ρ) (hρ₁ : ρ < 1)
    (hε_half : ε ≤ 1 / 2) (hδ_quarter : δ ≤ 1 / 4) (hn : 1 ≤ n) (hlog1 : 1 < Real.log (n : ℝ))
    (hclo : (2 - ε) * Real.sqrt (Real.log (n : ℝ)) ≤ c) :
    (n : ℝ) * ((n : ℝ) * ProbabilityTheory.gaussianQ (c / Real.sqrt (1 - ρ))) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hc_nn : 0 ≤ c :=
    le_trans (mul_nonneg (by linarith) (Real.sqrt_pos.mpr (by linarith)).le) hclo
  have hc_sq : (9 / 4 : ℝ) * Real.log (n : ℝ) ≤ c ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) (by nlinarith : (3 / 2 : ℝ) *
      Real.sqrt (Real.log (n : ℝ)) ≤ c) 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h; linarith
  have hsq_ge : (9 / 4 : ℝ) * Real.log (n : ℝ) ≤ (c / Real.sqrt (1 - ρ)) ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt h1ρ_pos.le, div_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith : (1 - ρ) * 2 ≤ 1) (by positivity)).trans
      (by linarith [hc_sq])
  have hbd := rpow_mul_gaussianQ_le (m := 2) (k := 9 / 4) (r := -(δ / 2)) hn
    (div_nonneg hc_nn (Real.sqrt_nonneg _)) hsq_ge (by linarith)
  rwa [Real.rpow_two, sq, mul_assoc] at hbd

private lemma supercritical_piece2 {ρ ε δ c : ℝ} {n : ℕ} (hρ₀ : 1 / 2 < ρ) (hρ₁ : ρ < 1)
    (hε_nn : 0 ≤ ε) (hε_sq : ε ≤ (1 - Real.sqrt (2 * (1 - ρ))) ^ 2 / 4)
    (hδ_le : δ / 2 ≤ (1 - Real.sqrt (2 * (1 - ρ))) ^ 2 / (2 * ρ))
    (hn : 1 ≤ n) (hlog1 : 1 < Real.log (n : ℝ))
    (hclo : (2 - ε) * Real.sqrt (Real.log (n : ℝ)) ≤ c) :
    (n : ℝ) * ProbabilityTheory.gaussianQ
        ((c - Real.sqrt (2 * (1 - ρ)) * Real.sqrt (Real.log (n : ℝ))) / Real.sqrt ρ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by
  set s := Real.sqrt (2 * (1 - ρ)); set L := Real.sqrt (Real.log (n : ℝ))
  set δ₁ := (1 - s) ^ 2 / (2 * ρ); have hρ_pos : 0 < ρ := by linarith
  have hs_lt1 : s < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hs_sq : s ^ 2 = 2 * (1 - ρ) := Real.sq_sqrt (by positivity)
  have hε_lt : ε ≤ 1 / 4 :=
    by linarith [show (1 - s) ^ 2 ≤ 1 by nlinarith [Real.sqrt_nonneg (2 * (1 - ρ))]]
  have h2s_pos : 0 < 2 - s - ε := by linarith
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have hlin : (2 - s - ε) * L ≤ c - s * L := by linarith
  have haM_nn : 0 ≤ (c - s * L) / Real.sqrt ρ :=
    div_nonneg (le_trans (mul_nonneg h2s_pos.le hL_pos.le) hlin) (Real.sqrt_nonneg ρ)
  have hsq_num : (2 - s - ε) ^ 2 * Real.log (n : ℝ) ≤ (c - s * L) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg h2s_pos.le hL_pos.le) hlin 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h; linarith
  have hcoeff : 2 * ρ * (1 + δ₁) ≤ (2 - s - ε) ^ 2 := by
    have heps_mul : 2 * (2 - s) * ε ≤ 4 * ε := by nlinarith [Real.sqrt_nonneg (2 * (1 - ρ))]
    have h2ρ : 2 * ρ = 2 - s ^ 2 := by linarith [hs_sq]
    have hδ1_eq : 2 * ρ * δ₁ = (1 - s) ^ 2 := by dsimp only [δ₁]; field_simp [hρ_pos.ne']
    nlinarith [sq_nonneg ε]
  have hsq_ge : (1 + δ₁) * Real.log (n : ℝ) ≤ ((c - s * L) / Real.sqrt ρ) ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt hρ_pos.le, div_div, le_div_iff₀ (by positivity)]; nlinarith
  simpa [Real.rpow_one] using rpow_mul_gaussianQ_le (m := 1) (k := 1 + δ₁) (r := -(δ / 2))
    hn haM_nn hsq_ge (by linarith)

private lemma supercritical_bin_term {ρ ε δ C_exp c : ℝ} {M n m : ℕ}
    (hρ₀ : 1 / 2 < ρ) (hρ₁ : ρ < 1) (hε_sq : ε ≤ (1 - Real.sqrt (2 * (1 - ρ))) ^ 2 / 4)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (1 - Real.sqrt (2 * (1 - ρ))) ^ 2 / (2 * ρ) / 4)
    (hC_nn : 0 ≤ C_exp) (hM : 1 ≤ M)
    (hM_bd : 18 / (ρ * (M : ℝ)) ≤ (1 - Real.sqrt (2 * (1 - ρ))) ^ 2 / (2 * ρ) / 2)
    (hm : m < M) (hn : 1 ≤ n) (hlog1 : 1 < Real.log (n : ℝ))
    (hcup : c ≤ (2 + ε) * Real.sqrt (Real.log (n : ℝ)))
    (hc_lo : Real.sqrt (2 * (1 - ρ)) * Real.sqrt (Real.log (n : ℝ)) < c)
    (hexp_c : Real.exp (-c ^ 2 / 2) ≤ C_exp * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ 2) :
    let a_M := (c - Real.sqrt (2 * (1 - ρ)) * Real.sqrt (Real.log (n : ℝ))) / Real.sqrt ρ
    (n : ℝ) * ((n : ℝ) * ProbabilityTheory.gaussianQ ((m : ℝ) * (a_M / (M : ℝ))) *
      ProbabilityTheory.gaussianQ
        ((c - Real.sqrt ρ * (((m + 1 : ℕ) : ℝ) * (a_M / (M : ℝ)))) / Real.sqrt (1 - ρ))) ≤
      (1 / 4 : ℝ) * C_exp * δ ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(δ / 2)) := by
  intro a_M
  set s := Real.sqrt (2 * (1 - ρ)); set L := Real.sqrt (Real.log (n : ℝ))
  set δ₂ := (1 - s) ^ 2 / (2 * ρ); have hρ_pos : 0 < ρ := by linarith only [hρ₀]
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hsqrtρ_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
  have hsqrt1ρ_pos : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr h1ρ_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog1]
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hlog_pos
  have hL_sq : L ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlog_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_lt1 : s < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith only [hρ₀])
  have hs_sq : s ^ 2 = 2 * (1 - ρ) := Real.sq_sqrt (by positivity)
  have haM_pos : 0 < a_M := div_pos (sub_pos.mpr hc_lo) hsqrtρ_pos
  set z_m : ℝ := (m : ℝ) * (a_M / (M : ℝ))
  set z_next : ℝ := ((m + 1 : ℕ) : ℝ) * (a_M / (M : ℝ))
  set w_next : ℝ := (c - Real.sqrt ρ * z_next) / Real.sqrt (1 - ρ)
  have hz_next_le : z_next ≤ a_M :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m + 1 ≤ M) : ((m + 1 : ℕ) : ℝ) ≤ M)
      (by positivity)).trans_eq (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)))
  have hwnext_pos : 0 < w_next := by
    have hmul : Real.sqrt ρ * z_next ≤ c - s * L := by
      have h1 := mul_le_mul_of_nonneg_left hz_next_le hsqrtρ_pos.le
      dsimp only [a_M] at h1; rwa [mul_div_cancel₀ _ hsqrtρ_pos.ne'] at h1
    exact div_pos (by linarith only [hmul, mul_pos hs_pos hL_pos]) hsqrt1ρ_pos
  have horth : z_next ^ 2 + w_next ^ 2 =
      c ^ 2 + ((Real.sqrt ρ * c - z_next) / Real.sqrt (1 - ρ)) ^ 2 := by
    dsimp only [w_next]; rw [div_pow, div_pow, Real.sq_sqrt h1ρ_pos.le]; field_simp [h1ρ_pos.ne']
    linear_combination (z_next ^ 2 - c ^ 2) * Real.sq_sqrt hρ_pos.le
  have hrem_lb : δ₂ * Real.log (n : ℝ) ≤
      ((Real.sqrt ρ * c - z_next) / Real.sqrt (1 - ρ)) ^ 2 := by
    have hdiff : (s * L - (1 - ρ) * c) / Real.sqrt ρ ≤ Real.sqrt ρ * c - z_next := by
      have hmul_sub : Real.sqrt ρ * c - (c - s * L) / Real.sqrt ρ =
          (s * L - (1 - ρ) * c) / Real.sqrt ρ := by
        field_simp [hsqrtρ_pos.ne']; linear_combination c * Real.sq_sqrt hρ_pos.le
      linarith only [hmul_sub, hz_next_le]
    have hbound2 : (1 - s) * (s / 2) ≤ s - (2 + ε) * (1 - ρ) := by
      have heps_bd : ε ≤ (1 - s) / 4 :=
        by linarith only [show (1 - s) ^ 2 ≤ 1 - s by nlinarith only [hs_pos, hs_lt1], hε_sq]
      have hrem_nn : 0 ≤ s * (1 - s - ε * s) / 2 :=
        div_nonneg (mul_nonneg hs_pos.le (by nlinarith only [hs_pos, hs_lt1, heps_bd])) zero_le_two
      rw [show 1 - ρ = s ^ 2 / 2 by linarith only [hs_sq]]; linarith only [hrem_nn]
    have hc_gap : (1 - s) * L * (Real.sqrt (1 - ρ) / Real.sqrt 2) ≤ s * L - (1 - ρ) * c := by
      rw [(eq_div_iff (Real.sqrt_ne_zero'.mpr two_pos)).mpr
        (by rw [← Real.sqrt_mul h1ρ_pos.le, mul_comm] : Real.sqrt (1 - ρ) * Real.sqrt 2 = s)]
      have hs_mul_eq : (1 - s) * L * (s / Real.sqrt 2 / Real.sqrt 2) = (1 - s) * (s / 2) * L := by
        rw [div_div, ← sq, Real.sq_sqrt zero_le_two]; ring
      nlinarith only [hs_mul_eq, mul_le_mul_of_nonneg_left hcup h1ρ_pos.le,
        mul_le_mul_of_nonneg_right hbound2 hL_pos.le]
    have hdiv_lb : (1 - s) * L / (Real.sqrt 2 * Real.sqrt ρ) ≤
        (Real.sqrt ρ * c - z_next) / Real.sqrt (1 - ρ) := by
      rw [le_div_iff₀ hsqrt1ρ_pos]
      have hrew : (1 - s) * L / (Real.sqrt 2 * Real.sqrt ρ) * Real.sqrt (1 - ρ) =
          (1 - s) * L * (Real.sqrt (1 - ρ) / Real.sqrt 2) / Real.sqrt ρ := by ring
      linarith only [div_le_div_of_nonneg_right hc_gap hsqrtρ_pos.le, hrew, hdiff]
    have hlhs_eq : ((1 - s) * L / (Real.sqrt 2 * Real.sqrt ρ)) ^ 2 = δ₂ * Real.log (n : ℝ) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hρ_pos.le, hL_sq]
      dsimp only [δ₂]; ring
    linarith only [pow_le_pow_left₀ (by positivity) hdiv_lb 2, hlhs_eq]
  have hz_gap : z_next ^ 2 - z_m ^ 2 ≤ (δ₂ / 2) * Real.log (n : ℝ) := by
    have hε_le1 : ε ≤ 1 :=
      by linarith only [show (1 - s) ^ 2 ≤ 1 by nlinarith only [hs_pos, hs_lt1], hε_sq]
    have hc3 : c ≤ 3 * L :=
      hcup.trans (mul_le_mul_of_nonneg_right (by linarith only [hε_le1]) hL_pos.le)
    have haM_ub : a_M ≤ 3 * L / Real.sqrt ρ :=
      div_le_div_of_nonneg_right (by linarith only [hc3, mul_nonneg hs_pos.le hL_pos.le])
        hsqrtρ_pos.le
    have hdiff_eq : z_next - z_m = a_M / (M : ℝ) := by dsimp only [z_next, z_m]; push_cast; ring
    have hzm_le : z_m ≤ z_next := by dsimp only [z_m, z_next]; gcongr; exact_mod_cast Nat.le_succ m
    have haM_sq_ub : a_M ^ 2 ≤ 9 / ρ * Real.log (n : ℝ) :=
      (pow_le_pow_left₀ haM_pos.le haM_ub 2).trans_eq
        (by rw [div_pow, mul_pow, Real.sq_sqrt hρ_pos.le, hL_sq]; ring)
    calc z_next ^ 2 - z_m ^ 2 = (z_next + z_m) * (z_next - z_m) := by ring
      _ ≤ (2 * a_M) * (a_M / (M : ℝ)) := by
          rw [hdiff_eq]
          exact mul_le_mul (by linarith only [hzm_le, hz_next_le]) le_rfl
            (div_nonneg haM_pos.le (Nat.cast_nonneg M)) (by positivity)
      _ ≤ 2 * (9 / ρ * Real.log (n : ℝ)) / (M : ℝ) := by
          rw [show (2 * a_M) * (a_M / (M : ℝ)) = 2 * a_M ^ 2 / (M : ℝ) by ring]; gcongr
      _ ≤ (δ₂ / 2) * Real.log (n : ℝ) := by
          rw [show 2 * (9 / ρ * Real.log (n : ℝ)) / (M : ℝ) =
            (18 / (ρ * (M : ℝ))) * Real.log (n : ℝ) by ring]; gcongr
  have hsum_sq : c ^ 2 + (δ₂ / 2) * Real.log (n : ℝ) ≤ z_m ^ 2 + w_next ^ 2 := by
    linarith only [horth, hrem_lb, hz_gap]
  have hexp_bin : Real.exp (-z_m ^ 2 / 2) * Real.exp (-w_next ^ 2 / 2) ≤
      Real.exp (-c ^ 2 / 2) * (n : ℝ) ^ (-(δ₂ / 4)) := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [hsum_sq] :
      -z_m ^ 2 / 2 + -w_next ^ 2 / 2 ≤ -c ^ 2 / 2 + Real.log (n : ℝ) * (-(δ₂ / 4)))).trans_eq
      (by rw [Real.exp_add, ← Real.rpow_def_of_pos hn_pos])
  have hL_rpow_le : L ≤ δ ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (δ / 2) :=
    (Real.sqrt_le_sqrt (log_le_rpow_div hδ_pos hn_pos)).trans_eq (by
      rw [Real.sqrt_div (Real.rpow_nonneg hn_pos.le δ), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn_pos.le, mul_one_div, div_eq_mul_inv, Real.rpow_neg hδ_pos.le,
        Real.sqrt_eq_rpow, mul_comm])
  have hpow_comb : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(δ₂ / 4)) ≤ (n : ℝ) ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith only [hδ_le])
  have hzw : ProbabilityTheory.gaussianQ z_m * ProbabilityTheory.gaussianQ w_next ≤
      (1 / 4 : ℝ) * (Real.exp (-z_m ^ 2 / 2) * Real.exp (-w_next ^ 2 / 2)) :=
    (mul_le_mul
      (ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity : 0 ≤ z_m))
      (ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hwnext_pos.le)
      (ProbabilityTheory.gaussianQ_nonneg _) (by positivity)).trans_eq (by ring)
  have hnd_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-(δ₂ / 4)) := Real.rpow_nonneg hn_pos.le _
  have h1 : (n : ℝ) * ((n : ℝ) * ProbabilityTheory.gaussianQ z_m *
      ProbabilityTheory.gaussianQ w_next) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ 2 * (Real.exp (-c ^ 2 / 2) * (n : ℝ) ^ (-(δ₂ / 4))) := by
    have ha := mul_le_mul_of_nonneg_left hzw (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    have hb := mul_le_mul_of_nonneg_left hexp_bin
      (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 2)
    rw [show (n : ℝ) * ((n : ℝ) * ProbabilityTheory.gaussianQ z_m *
      ProbabilityTheory.gaussianQ w_next) =
      (n : ℝ) ^ 2 * (ProbabilityTheory.gaussianQ z_m * ProbabilityTheory.gaussianQ w_next) by ring]
    exact ha.trans ((by ring : (n : ℝ) ^ 2 * ((1 / 4 : ℝ) * (Real.exp (-z_m ^ 2 / 2) *
      Real.exp (-w_next ^ 2 / 2))) = (1 / 4 : ℝ) * (n : ℝ) ^ 2 *
      (Real.exp (-z_m ^ 2 / 2) * Real.exp (-w_next ^ 2 / 2))) ▸ hb)
  have h2 : (1 / 4 : ℝ) * (n : ℝ) ^ 2 * (Real.exp (-c ^ 2 / 2) * (n : ℝ) ^ (-(δ₂ / 4))) ≤
      ((1 / 4 : ℝ) * C_exp) * (L * (n : ℝ) ^ (-(δ₂ / 4))) := by
    have hcancel : (n : ℝ) ^ 2 * (C_exp * L / (n : ℝ) ^ 2) = C_exp * L := by field_simp [hn_pos.ne']
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_c hnd_nn)
      (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 2)).trans_eq
      (by rw [show (1 / 4 : ℝ) * (n : ℝ) ^ 2 * (C_exp * L / (n : ℝ) ^ 2 * (n : ℝ) ^ (-(δ₂ / 4))) =
        (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * (C_exp * L / (n : ℝ) ^ 2) * (n : ℝ) ^ (-(δ₂ / 4))) by ring,
        hcancel]; ring)
  have h3 : ((1 / 4 : ℝ) * C_exp) * (L * (n : ℝ) ^ (-(δ₂ / 4))) ≤
      (1 / 4 : ℝ) * C_exp * δ ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(δ / 2)) :=
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_rpow_le hnd_nn)
      (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hpow_comb
        (mul_nonneg (by positivity) (Real.rpow_nonneg hδ_pos.le _)))
  exact h1.trans (h2.trans h3)

/-- Supercritical vanishing theorem: for every $1 / 2 < \rho < 1$ and $\alpha > 0$,
$\mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha)) \to 0$ as $n \to \infty$, even though every
$\Sigma_n(\rho)$ is strictly positive definite and has $\mathrm{RMS}(\Sigma_n(\rho)) \to 0$. -/
theorem tendsto_fwer_blockEquicorrMatrix_zero_of_half_lt {α ρ : ℝ}
    (hα : 0 < α) (hρ₀ : 1 / 2 < ρ) (hρ₁ : ρ < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ fwer (blockEquicorrMatrix n ρ) (bonferroniThreshold α (n ^ 2)))
      Filter.atTop (nhds 0) := by
  let c : ℕ → ℝ := fun n ↦ bonferroniThreshold α (n ^ 2); let s : ℝ := Real.sqrt (2 * (1 - ρ))
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hs_lt1 : s < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  let ε : ℝ := min (1 / 2) ((1 - s) ^ 2 / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hρ_pos : 0 < ρ := by linarith
  have hsqrtρ_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
  have hsqrt1ρ_pos : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr h1ρ_pos
  let δ₂ : ℝ := (1 - s) ^ 2 / (2 * ρ); have hδ2_pos : 0 < δ₂ := by positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (36 / (ρ * δ₂) + 1)
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) < M := lt_of_le_of_lt (by linarith [show 0 ≤ 36 / (ρ * δ₂) by positivity]) hM_gt
    exact_mod_cast this.le
  have hM_bd : 18 / (ρ * (M : ℝ)) ≤ δ₂ / 2 := by
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_ge1
    have hmul : 36 / (ρ * δ₂) < M := by linarith
    rw [div_lt_iff₀ (mul_pos hρ_pos hδ2_pos)] at hmul
    rw [div_le_div_iff₀ (mul_pos hρ_pos hM_pos) two_pos]; linarith
  let δ : ℝ := min (1 / 4) (δ₂ / 4); have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let C_exp : ℝ := 2 * Real.sqrt (2 * Real.pi) * α * (2 + ε)
  let C_big : ℝ := 1 / 2 + 1 / 2 + (M : ℝ) / 4 * C_exp * δ ^ (-(1 / 2 : ℝ))
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc_top : Filter.Tendsto c Filter.atTop Filter.atTop :=
    (tendsto_bonferroniThreshold_atTop hα).comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)
  have hmaj_lim : Filter.Tendsto (fun n : ℕ ↦ C_big * (n : ℝ) ^ (-(δ / 2)))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < δ / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul C_big
  have hterm_zero : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * fwer (equicorrMatrix n ρ) (c n))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      mul_nonneg (Nat.cast_nonneg n) (fwer_nonneg _ _)) ?_ hmaj_lim
    filter_upwards [Filter.eventually_ge_atTop 3,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.sqrt α + 1),
      hc_top.eventually_ge_atTop 1, hlog_top.eventually_gt_atTop 1,
      bonferroniThreshold_asymptotic_band hα hε_pos] with n hn hnα hc1 hlog1 ⟨hclo, hcup⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    let P : Measure (ℝ × (Fin n → ℝ)) := (ProbabilityTheory.gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)
    let factorMap : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦
      WithLp.toLp 2 fun i : Fin n ↦ Real.sqrt ρ * p.1 + Real.sqrt (1 - ρ) * p.2 i
    have hf_meas : Measurable factorMap := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_const.mul measurable_fst).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))
    have hmeas_evt : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c n < x i} := by
      rw [show {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c n < x i} =
          ⋃ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioi (c n) by ext x; simp]
      exact MeasurableSet.iUnion fun i ↦ measurableSet_Ioi.preimage (by fun_prop)
    have hfwer_eq : fwer (equicorrMatrix n ρ) (c n) =
        P.real {p : ℝ × (Fin n → ℝ) | ∃ i : Fin n, c n < Real.sqrt ρ * p.1 +
          Real.sqrt (1 - ρ) * p.2 i} := by
      rw [fwer_def, ← map_factor_eq_multivariateGaussian_equicorrMatrix n (by linarith) hρ₁.le,
        MeasureTheory.map_measureReal_apply hf_meas hmeas_evt]; rfl
    let a_M : ℝ := (c n - s * Real.sqrt (Real.log (n : ℝ))) / Real.sqrt ρ
    have hc_lo_s : s * Real.sqrt (Real.log (n : ℝ)) < c n := by
      have hL_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by linarith only [hlog1])
      have : s < 2 - ε := by linarith only [hs_lt1, min_le_left (1 / 2 : ℝ) ((1 - s) ^ 2 / 4)]
      nlinarith only [this, hclo, hL_pos]
    let A₁ : Set (ℝ × (Fin n → ℝ)) := {p | ∃ i : Fin n, c n / Real.sqrt (1 - ρ) < p.2 i}
    let A₂ : Set (ℝ × (Fin n → ℝ)) := {p | a_M < p.1}
    let B : ℕ → Set (ℝ × (Fin n → ℝ)) := fun m ↦
      {p | (m : ℝ) * (a_M / (M : ℝ)) < p.1 ∧ ∃ i : Fin n,
        (c n - Real.sqrt ρ * (((m + 1 : ℕ) : ℝ) * (a_M / (M : ℝ)))) / Real.sqrt (1 - ρ) < p.2 i}
    have hcov : {p : ℝ × (Fin n → ℝ) | ∃ i : Fin n, c n < Real.sqrt ρ * p.1 +
          Real.sqrt (1 - ρ) * p.2 i} ⊆ A₁ ∪ (A₂ ∪ ⋃ m ∈ Finset.range M, B m) := by
      intro p ⟨i, hi⟩
      rcases le_or_gt p.1 0 with hp0 | hp0
      · left; exact ⟨i, (div_lt_iff₀ hsqrt1ρ_pos).mpr
          (by nlinarith only [hi, mul_nonpos_of_nonneg_of_nonpos hsqrtρ_pos.le hp0])⟩
      · rcases lt_or_ge a_M p.1 with hgt | hle
        · exact Or.inr (Or.inl hgt)
        · obtain ⟨m, hm_range, hm_lo, hm_hi⟩ := exists_mem_bin_of_pos_of_le hM_ge1 hp0 hle
          exact Or.inr (Or.inr (Set.mem_biUnion hm_range ⟨hm_lo, ⟨i, (div_lt_iff₀ hsqrt1ρ_pos).mpr
            (by nlinarith only [hi, mul_le_mul_of_nonneg_left hm_hi hsqrtρ_pos.le])⟩⟩))
    have hp2 : P.real A₂ = ProbabilityTheory.gaussianQ a_M := by
      rw [show A₂ = Set.Ioi a_M ×ˢ Set.univ by ext p; simp [A₂],
        MeasureTheory.measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
        show ((Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)
          Set.univ).toReal = 1 by simp, mul_one, ← MeasureTheory.measureReal_def,
        ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
    have hunion_le : P.real {p : ℝ × (Fin n → ℝ) | ∃ i : Fin n, c n < Real.sqrt ρ * p.1 +
          Real.sqrt (1 - ρ) * p.2 i} ≤
        (n : ℝ) * ProbabilityTheory.gaussianQ (c n / Real.sqrt (1 - ρ)) +
        ProbabilityTheory.gaussianQ a_M +
        ∑ m ∈ Finset.range M, (n : ℝ) * ProbabilityTheory.gaussianQ ((m : ℝ) * (a_M / (M : ℝ))) *
          ProbabilityTheory.gaussianQ ((c n - Real.sqrt ρ * (((m + 1 : ℕ) : ℝ) *
            (a_M / (M : ℝ)))) / Real.sqrt (1 - ρ)) := by
      have hm := (measureReal_mono hcov (measure_ne_top P _)).trans (measureReal_union_le (μ := P)
        A₁ (A₂ ∪ ⋃ m ∈ Finset.range M, B m))
      have hm2 := measureReal_union_le (μ := P) A₂ (⋃ m ∈ Finset.range M, B m)
      have hm3 := measureReal_biUnion_finset_le (μ := P) (Finset.range M) B
      linarith only [hm, hm2, hm3, factor_snd_exists_gt_le (n := n) (c n / Real.sqrt (1 - ρ)), hp2,
        Finset.sum_le_sum (s := Finset.range M) fun m _ ↦ factor_prod_rect_le (n := n)
          ((m : ℝ) * (a_M / (M : ℝ)))
          ((c n - Real.sqrt ρ * (((m + 1 : ℕ) : ℝ) * (a_M / (M : ℝ)))) / Real.sqrt (1 - ρ))]
    have hp1_bd := supercritical_piece1 (δ := δ) hρ₀ hρ₁ (min_le_left _ _) (min_le_left _ _)
      (by omega) hlog1 hclo
    have hδ_le_δ2 : δ / 2 ≤ δ₂ := by
      linarith only [min_le_right (1 / 4 : ℝ) (δ₂ / 4), show δ₂ / 4 ≤ δ₂ by linarith only [hδ2_pos]]
    have hp2_bd := supercritical_piece2 hρ₀ hρ₁ hε_pos.le (min_le_right _ _)
      hδ_le_δ2 (by omega) hlog1 hclo
    have hexp_c_le : Real.exp (-(c n) ^ 2 / 2) ≤
        C_exp * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ 2 :=
      ((exp_neg_sq_div_two_le_of_bonferroni hα hnα hc1).trans (by gcongr :
        2 * Real.sqrt (2 * Real.pi) * α * c n / (n : ℝ) ^ 2 ≤
          2 * Real.sqrt (2 * Real.pi) * α * ((2 + ε) * Real.sqrt (Real.log (n : ℝ))) /
            (n : ℝ) ^ 2)).trans_eq (by dsimp only [C_exp]; ring)
    have hp3_bd : (n : ℝ) * (∑ m ∈ Finset.range M, (n : ℝ) *
          ProbabilityTheory.gaussianQ ((m : ℝ) * (a_M / (M : ℝ))) *
          ProbabilityTheory.gaussianQ ((c n - Real.sqrt ρ * (((m + 1 : ℕ) : ℝ) *
            (a_M / (M : ℝ)))) / Real.sqrt (1 - ρ))) ≤
        ((M : ℝ) / 4 * C_exp * δ ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (-(δ / 2)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun m hm ↦ supercritical_bin_term hρ₀ hρ₁ (min_le_right _ _)
        hδ_pos (min_le_right _ _) (by dsimp only [C_exp]; positivity) hM_ge1 hM_bd
        (Finset.mem_range.mp hm) (by omega) hlog1 hcup hc_lo_s hexp_c_le).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hmul_tot := mul_le_mul_of_nonneg_left hunion_le hn_pos.le
    rw [← hfwer_eq] at hmul_tot
    linarith only [hmul_tot, hp1_bd, hp2_bd, hp3_bd, show C_big * (n : ℝ) ^ (-(δ / 2)) =
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(δ / 2)) + (1 / 2 : ℝ) * (n : ℝ) ^ (-(δ / 2)) +
      ((M : ℝ) / 4 * C_exp * δ ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ (-(δ / 2)) by
      dsimp only [C_big]; ring]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ fwer_nonneg _ _)
    (Filter.Eventually.of_forall fun n ↦ ?_) hterm_zero
  have hid := one_sub_fwer_blockEquicorrMatrix_of_nonneg (n := n) (by linarith : 0 ≤ ρ) hρ₁.le (c n)
  calc fwer (blockEquicorrMatrix n ρ) (bonferroniThreshold α (n ^ 2))
      = 1 - (1 - fwer (equicorrMatrix n ρ) (c n)) ^ n := by dsimp only [c]; linarith only [hid]
    _ ≤ (n : ℝ) * fwer (equicorrMatrix n ρ) (c n) := one_sub_one_sub_pow_le n
        (fwer_nonneg (equicorrMatrix n ρ) (c n)) (fwer_le_one (equicorrMatrix n ρ) (c n))

/-- Combined supercritical vanishing theorem across the entire regime $1 / 2 < \rho \le 1$:
$\mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha)) \to 0$ as $n \to \infty$ for every $\alpha > 0$. -/
theorem tendsto_fwer_blockEquicorrMatrix_zero_of_half_lt_le {α ρ : ℝ}
    (hα : 0 < α) (hρ₀ : 1 / 2 < ρ) (hρ₁ : ρ ≤ 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ fwer (blockEquicorrMatrix n ρ) (bonferroniThreshold α (n ^ 2)))
      Filter.atTop (nhds 0) :=
  (eq_or_lt_of_le hρ₁).elim (fun h ↦ h ▸ tendsto_fwer_blockEquicorrMatrix_zero_one_corr hα)
    (tendsto_fwer_blockEquicorrMatrix_zero_of_half_lt hα hρ₀)

/-- Non-convergence to the independence limit: for every $1 / 2 < \rho \le 1$ and $\alpha > 0$,
$\mathrm{FWER}(\Sigma_n(\rho), c_{n^2}(\alpha))$ does not converge to $1 - e^{-\alpha}$, even
though $\mathrm{RMS}(\Sigma_n(\rho)) \to 0$ and $\mathrm{meanAbsCorr}(\Sigma_n(\rho)) = O(1/n)$. -/
theorem not_tendsto_fwer_blockEquicorrMatrix_indep_of_half_lt {α ρ : ℝ}
    (hα : 0 < α) (hρ₀ : 1 / 2 < ρ) (hρ₁ : ρ ≤ 1) :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ fwer (blockEquicorrMatrix n ρ) (bonferroniThreshold α (n ^ 2)))
      Filter.atTop (nhds (1 - Real.exp (-α))) := fun hlim ↦ by
  have heq : (0 : ℝ) = 1 - Real.exp (-α) :=
    tendsto_nhds_unique (tendsto_fwer_blockEquicorrMatrix_zero_of_half_lt_le hα hρ₀ hρ₁) hlim
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)]

end

end Papers.arxiv_2306_10546
