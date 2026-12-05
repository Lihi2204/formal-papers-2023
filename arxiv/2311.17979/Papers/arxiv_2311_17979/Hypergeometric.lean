module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Gallinger, Lea Popovic, "Asymmetric
   autocatalytic reactions and their stationary distribution", arXiv:2311.17979,
   https://arxiv.org/abs/2311.17979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import Papers.arxiv_2311_17979.ApproxStationary

/-!
# Two-Species Hypergeometric Representation and Balance Residual

This module formalizes under standard Lean axioms the $d = 2$ hypergeometric reduction of the
Moran partition function $u(\alpha, \kappa, n)$, the conditional stationary PMF $\tilde{\pi}_n$,
the grouped residual decomposition $(R_n, L_{n-1}, L_n, L_{n+1})$, the six nearest-neighbor
PMF ratios of Appendix A, the exact hypergeometric formula for the global-balance residual
$\mathcal{B}^*(a)$, comparison with the printed form of `\eqref{DBeqn}`, and the symmetric
Chu–Vandermonde cancellation $\kappa_0 = \kappa_1 \implies \mathcal{B}^*(a) = 0$, following
Section 3.1 and Appendix A of Cameron Gallinger and Lea Popovic, *Asymmetric autocatalytic
reactions and their stationary distribution* (`arXiv:2311.17979`).

## Main declarations

* `Papers.arxiv_2311_17979.hypergeoF`, `Papers.arxiv_2311_17979.hypergeoF_pos`,
  `Papers.arxiv_2311_17979.hypergeoF_one`: the terminating hypergeometric normalizing factor
  ${}_2F_1(-n, \alpha_1; 1 - \alpha_2 - n; z)$, its strict positivity for all
  $\alpha_1, \alpha_2 > 0$ and $z \ge 0$, and Chu–Vandermonde evaluation at $z = 1$.
* `Papers.arxiv_2311_17979.partitionMoran_two_eq_hypergeoF`,
  `Papers.arxiv_2311_17979.tkLevelPMF_two_eq`,
  `Papers.arxiv_2311_17979.tkLevelPMF_two_apply`: two-species partition function and
  conditional stationary PMF.
* `Papers.arxiv_2311_17979.twoDimR`, `Papers.arxiv_2311_17979.twoDimLm`,
  `Papers.arxiv_2311_17979.twoDimL0`, `Papers.arxiv_2311_17979.twoDimLp`,
  `Papers.arxiv_2311_17979.tkBalanceResidual_two_eq_grouped`: grouped decomposition of
  $\mathcal{B}^*(a)$ and ratio identities for `twoDimLm`, `twoDimL0`, and `twoDimLp`.
* `Papers.arxiv_2311_17979.tkLevelPMF_two_sub_zero_div` and five companion Appendix A
  nearest-neighbor PMF ratio theorems.
* `Papers.arxiv_2311_17979.tkBalanceResidual_two_eq_hypergeoF`,
  `Papers.arxiv_2311_17979.printedDBResidual`,
  `Papers.arxiv_2311_17979.printedDBResidual_eq_neg_of_lam_eq`,
  `Papers.arxiv_2311_17979.tkBalanceResidual_two_eq_zero_of_symm`: repaired hypergeometric
  residual identity, comparison with printed `\eqref{DBeqn}`, symmetric cancellation, and
  non-vacuity witnesses.

## Source correspondence

All references correspond to `CG_paper.tex`:

* Section 3.1 (`\eqref{pid=2}`, lines 251–279): `hypergeoF`, `hypergeoF_pos`, `hypergeoF_one`,
  `partitionMoran_two_eq_hypergeoF`, `tkLevelPMF_two_eq`, `tkLevelPMF_two_apply`.
* Section 3.1 and Appendix A (lines 222–230, 704–789): `twoDimR`, `twoDimLm`, `twoDimL0`,
  `twoDimLp`, `tkBalanceResidual_two_eq_grouped`, the six `tkLevelPMF_two_*_div` lemmas,
  `twoDimLm_div_tkLevelPMF`, `twoDimL0_div_tkLevelPMF`, `twoDimLp_div_tkLevelPMF`.
* Section 3.1 and Appendix A (`\eqref{DBeqn}`, lines 290–301, 790–798):
  `tkBalanceResidual_two_eq_hypergeoF`, `printedDBResidual`,
  `printedDBResidual_eq_neg_of_lam_eq`, `tkBalanceResidual_two_eq_zero_of_symm`.

## Formalization Notes

* `CG_paper.tex`, Section 3.1 (line 279): the text restricts the ${}_2F_1$ representation to
  $|z| < 1$ and $\alpha_2 \notin \mathbb{N} - n$, whereas `hypergeoF_pos` proves the terminating
  polynomial is strictly positive for all $\alpha_1, \alpha_2 > 0$ and $z \ge 0$ (witnessed at
  $z = 2$ in `hypergeoF_pos_witness`).
* `CG_paper.tex`, Section 3.1 (`\eqref{DBeqn}`, lines 292–295) and Appendix A (lines 722, 724,
  787, 790–797): Appendix A contains denominator/index typos in the fourth and sixth PMF ratios
  (lines 722 and 724), line 787 replaces $(\kappa_1/\kappa_2)\alpha_1$ by $\alpha_2$ (valid
  only when $\lambda_1 = \lambda_2$), and line 790 prints the combination with an inverted overall
  sign (`printedDBResidual_eq_neg_of_lam_eq`).
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Nat

namespace Papers.arxiv_2311_17979

/-! ### 1. Terminating Hypergeometric Normalizing Factor and `d = 2` PMF -/

section HypergeometricFactor

/-- Terminating Gauss ordinary hypergeometric normalizing factor
${}_2F_1(-n, \alpha_1; 1 - \alpha_2 - n; z)$. -/
noncomputable def hypergeoF (α₁ α₂ z : ℝ) (n : ℕ) : ℝ :=
  ordinaryHypergeometric (-(n : ℝ)) α₁ (1 - α₂ - (n : ℝ)) z

/-- Definitional expansion of `hypergeoF`. -/
lemma hypergeoF_def (α₁ α₂ z : ℝ) (n : ℕ) :
    hypergeoF α₁ α₂ z n = ordinaryHypergeometric (-(n : ℝ)) α₁ (1 - α₂ - (n : ℝ)) z := rfl

/-- At total count $0$, `hypergeoF` evaluates to $1$. -/
@[simp]
theorem hypergeoF_zero (α₁ α₂ z : ℝ) : hypergeoF α₁ α₂ z 0 = 1 := by
  rw [hypergeoF_def, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose]
  simp

/-- Signed binomial finite-sum representation of `hypergeoF`. -/
theorem hypergeoF_eq_sum_choose (α₁ α₂ z : ℝ) (n : ℕ) :
    hypergeoF α₁ α₂ z n =
      ∑ i ∈ range (n + 1),
        (-1 : ℝ) ^ i * (n.choose i : ℝ) *
          ((ascPochhammer ℝ i).eval α₁ / (ascPochhammer ℝ i).eval (1 - α₂ - (n : ℝ))) *
          z ^ i := by
  rw [hypergeoF_def, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose]

/-- Pole-free Gamma-weighted convolution representation of `hypergeoF` for positive parameters
$\alpha_1, \alpha_2 > 0$. -/
theorem hypergeoF_eq_gammaConvolutionPoly {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (z : ℝ) (n : ℕ) :
    hypergeoF α₁ α₂ z n =
      (Real.Gamma (n + 1) / (Real.Gamma α₁ * Real.Gamma (n + α₂))) *
        Hypergeometric.gammaConvolutionPoly α₁ α₂ n z := by
  rw [hypergeoF_def,
    show 1 - α₂ - (n : ℝ) = 1 - (n : ℝ) - α₂ by ring,
    Hypergeometric.gammaConvolutionPoly_eq_ordinaryHypergeometric hα₁ hα₂ n z]
  field_simp [(Real.Gamma_pos_of_pos hα₁).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + α₂)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 1)).ne']

/-- Strict positivity of `hypergeoF` for all $\alpha_1, \alpha_2 > 0$, $z \ge 0$, and
$n \in \mathbb{N}$ (without requiring $z < 1$ or $\alpha_2 \notin \mathbb{N} - n$). -/
theorem hypergeoF_pos {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 ≤ z)
    (n : ℕ) : 0 < hypergeoF α₁ α₂ z n := by
  rw [hypergeoF_eq_gammaConvolutionPoly hα₁ hα₂ z n, Hypergeometric.gammaConvolutionPoly_def]
  have hpre : 0 < Real.Gamma (n + 1) / (Real.Gamma α₁ * Real.Gamma (n + α₂)) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (Real.Gamma_pos_of_pos hα₁) (Real.Gamma_pos_of_pos (by positivity)))
  have hsum : 0 < ∑ k ∈ range (n + 1),
      (Real.Gamma (k + α₁) / Real.Gamma (k + 1)) *
        (Real.Gamma ((n : ℝ) - k + α₂) / Real.Gamma ((n : ℝ) - k + 1)) * z ^ k := by
    have hnn : ∀ k ∈ range (n + 1),
        0 ≤ (Real.Gamma (k + α₁) / Real.Gamma (k + 1)) *
          (Real.Gamma ((n : ℝ) - k + α₂) / Real.Gamma ((n : ℝ) - k + 1)) * z ^ k := by
      intro k hk
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
      refine mul_nonneg (mul_nonneg ?_ ?_) (pow_nonneg hz k)
      · exact (div_pos (Real.Gamma_pos_of_pos (by positivity))
          (Real.Gamma_pos_of_pos (by positivity))).le
      · exact (div_pos (Real.Gamma_pos_of_pos (by linarith))
          (Real.Gamma_pos_of_pos (by linarith))).le
    have h0 : 0 < (Real.Gamma ((0 : ℕ) + α₁) / Real.Gamma ((0 : ℕ) + 1)) *
        (Real.Gamma ((n : ℝ) - (0 : ℕ) + α₂) / Real.Gamma ((n : ℝ) - (0 : ℕ) + 1)) *
        z ^ 0 := by
      simp only [Nat.cast_zero, zero_add, sub_zero, Real.Gamma_one, div_one, pow_zero, mul_one]
      exact mul_pos (Real.Gamma_pos_of_pos hα₁)
        (div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum hnn (mem_range.mpr (Nat.succ_pos n)))
  exact mul_pos hpre hsum

/-- Chu–Vandermonde evaluation of `hypergeoF` at $z = 1$. -/
theorem hypergeoF_one {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (n : ℕ) :
    hypergeoF α₁ α₂ 1 n =
      Real.Gamma α₂ * Real.Gamma (n + α₁ + α₂) /
        (Real.Gamma (α₁ + α₂) * Real.Gamma (n + α₂)) := by
  rw [hypergeoF_def, show 1 - α₂ - (n : ℝ) = 1 - (n : ℝ) - α₂ by ring]
  exact Hypergeometric.ordinaryHypergeometric_neg_natCast_one_gamma hα₁ hα₂ n

private lemma piAntidiag_fin2_eq_image (n : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin 2)) n =
      (range (n + 1)).image fun i ↦ ![i, n - i] := by
  ext a
  simp only [mem_piAntidiag, mem_univ, implies_true, and_true, Fin.sum_univ_two, mem_image,
    mem_range]
  constructor
  · intro ha
    refine ⟨a 0, by omega, ?_⟩
    ext k
    fin_cases k
    · rfl
    · dsimp; omega
  · rintro ⟨i, hi, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega

private lemma multinomial_fin2 {n i : ℕ} (hi : i ≤ n) :
    (Nat.multinomial Finset.univ (![i, n - i] : Fin 2 → ℕ) : ℝ) = (n.choose i : ℝ) := by
  have hm := Nat.multinomial_spec Finset.univ (![i, n - i] : Fin 2 → ℕ)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm
  rw [Nat.add_sub_cancel' hi] at hm
  have hc := Nat.choose_mul_factorial_mul_factorial hi
  have hprod : i ! * (n - i)! ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hnat : Nat.multinomial Finset.univ (![i, n - i] : Fin 2 → ℕ) = n.choose i := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hprod)
    calc Nat.multinomial Finset.univ (![i, n - i] : Fin 2 → ℕ) * (i ! * (n - i)!)
      _ = i ! * (n - i)! * Nat.multinomial Finset.univ (![i, n - i] : Fin 2 → ℕ) := by ring
      _ = n ! := hm
      _ = n.choose i * (i ! * (n - i)!) := by rw [← mul_assoc, hc]
  exact_mod_cast hnat

/-- Closed-form evaluation of the $d = 2$ Moran partition function $u(\alpha, \kappa, n)$ in
terms of `hypergeoF`. -/
theorem partitionMoran_two_eq_hypergeoF {α κ : Fin 2 → ℝ} (hα : ∀ i, 0 < α i)
    (hκ₁ : κ 1 ≠ 0) (n : ℕ) :
    partitionMoran α κ n =
      (Real.Gamma (α 0 + α 1) / Real.Gamma (n + α 0 + α 1)) *
        (Real.Gamma (α 1 + n) / Real.Gamma (α 1)) * (κ 1) ^ n *
        hypergeoF (α 0) (α 1) (κ 0 / κ 1) n := by
  rw [partitionMoran_eq_sum_moments (by decide : 0 < 2) hα κ n, piAntidiag_fin2_eq_image,
    sum_image (fun i _ j _ hij ↦ congrFun hij 0)]
  rw [hypergeoF_eq_gammaConvolutionPoly (hα 0) (hα 1),
    Hypergeometric.gammaConvolutionPoly_def]
  simp_rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hκpow : κ 0 ^ k * κ 1 ^ (n - k) = κ 1 ^ n * (κ 0 / κ 1) ^ k := by
    rw [← pow_sub_mul_pow (κ 1) hkn, div_pow]
    field_simp [hκ₁]
  have hΓn1 : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) := Real.Gamma_nat_eq_factorial n
  have hΓk1 : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := Real.Gamma_nat_eq_factorial k
  have hΓnk1 : Real.Gamma ((n : ℝ) - k + 1) = ((n - k)! : ℝ) := by
    rw [show (n : ℝ) - k + 1 = ((n - k : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hkn]]
    exact Real.Gamma_nat_eq_factorial (n - k)
  have hfac : ((n.choose k * k ! * (n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hfac
  rw [Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_two, multinomial_fin2 hkn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hκpow, Nat.cast_sub hkn, hΓn1, hΓk1, hΓnk1, ← hfac,
    show α 0 + α 1 + n = n + α 0 + α 1 by ring,
    show (k : ℝ) + α 0 = α 0 + k by ring,
    show (n : ℝ) - k + α 1 = α 1 + ((n : ℝ) - k) by ring,
    show (n : ℝ) + α 1 = α 1 + n by ring]
  have hΓ0_ne : Real.Gamma (α 0) ≠ 0 := (Real.Gamma_pos_of_pos (hα 0)).ne'
  have hΓ1_ne : Real.Gamma (α 1) ≠ 0 := (Real.Gamma_pos_of_pos (hα 1)).ne'
  have hΓ1n_ne : Real.Gamma (α 1 + (n : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα 1) (Nat.cast_nonneg n))).ne'
  have hΓsum_ne : Real.Gamma ((n : ℝ) + α 0 + α 1) ≠ 0 := by
    have hp : 0 < (n : ℝ) + α 0 + α 1 := by
      linarith [hα 0, hα 1, (Nat.cast_nonneg (α := ℝ) n)]
    exact (Real.Gamma_pos_of_pos hp).ne'
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  field_simp [hΓ0_ne, hΓ1_ne, hΓ1n_ne, hΓsum_ne, hk_ne, hnk_ne]

/-- Exact $d = 2$ hypergeometric evaluation of `tkLevelPMF` on `![i, n - i]` for $i \le n$. -/
theorem tkLevelPMF_two_eq {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) {i n : ℕ} (hi : i ≤ n) :
    tkLevelPMF κ lam δ n ![i, n - i] =
      (1 / hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) n) *
        (κ 0 / κ 1) ^ i * (n.choose i : ℝ) *
        ((Real.Gamma (tkAlpha κ lam δ 0 + i) *
            Real.Gamma (tkAlpha κ lam δ 1 + ((n - i : ℕ) : ℝ))) /
          (Real.Gamma (tkAlpha κ lam δ 0) * Real.Gamma (tkAlpha κ lam δ 1 + n))) := by
  have hα : ∀ j, 0 < tkAlpha κ lam δ j := fun j ↦ tkAlpha_pos hδ hκ hlam j
  have hsum : ∑ j : Fin 2, (![i, n - i] : Fin 2 → ℕ) j = n := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  have hsum_real : ∑ j : Fin 2, ((![i, n - i] : Fin 2 → ℕ) j : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_sum, hsum]
  rw [tkLevelPMF_of_sum_eq κ lam δ hsum, moranWeight_def, hsum_real,
    partitionMoran_two_eq_hypergeoF hα (hκ 1).ne' n]
  rw [Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_two, multinomial_fin2 hi]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hκpow : κ 0 ^ i * κ 1 ^ (n - i) = κ 1 ^ n * (κ 0 / κ 1) ^ i := by
    rw [← pow_sub_mul_pow (κ 1) hi, div_pow]
    field_simp [(hκ 1).ne']
  have hF_ne : hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) n ≠ 0 :=
    (hypergeoF_pos (hα 0) (hα 1) (div_pos (hκ 0) (hκ 1)).le n).ne'
  rw [hκpow, show tkAlpha κ lam δ 0 + tkAlpha κ lam δ 1 + n =
    n + tkAlpha κ lam δ 0 + tkAlpha κ lam δ 1 by ring]
  have hΓ0_ne : Real.Gamma (tkAlpha κ lam δ 0) ≠ 0 := (Real.Gamma_pos_of_pos (hα 0)).ne'
  have hΓ1_ne : Real.Gamma (tkAlpha κ lam δ 1) ≠ 0 := (Real.Gamma_pos_of_pos (hα 1)).ne'
  have hΓ01_ne : Real.Gamma (tkAlpha κ lam δ 0 + tkAlpha κ lam δ 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos (hα 0) (hα 1))).ne'
  have hΓ1n_ne : Real.Gamma (tkAlpha κ lam δ 1 + (n : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα 1) (Nat.cast_nonneg n))).ne'
  have hΓtot_ne : Real.Gamma ((n : ℝ) + tkAlpha κ lam δ 0 + tkAlpha κ lam δ 1) ≠ 0 := by
    have hp : 0 < (n : ℝ) + tkAlpha κ lam δ 0 + tkAlpha κ lam δ 1 := by
      linarith [hα 0, hα 1, (Nat.cast_nonneg (α := ℝ) n)]
    exact (Real.Gamma_pos_of_pos hp).ne'
  field_simp [hF_ne, (hκ 1).ne', hΓ0_ne, hΓ1_ne, hΓ01_ne, hΓ1n_ne, hΓtot_ne]

/-- Evaluation of `tkLevelPMF` at an arbitrary two-species state $a : \mathrm{Fin}\ 2 \to
\mathbb{N}$. -/
theorem tkLevelPMF_two_apply {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin 2 → ℕ) :
    tkLevelPMF κ lam δ (a 0 + a 1) a =
      (1 / hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1)) *
        (κ 0 / κ 1) ^ a 0 * ((a 0 + a 1).choose (a 0) : ℝ) *
        ((Real.Gamma (tkAlpha κ lam δ 0 + a 0) * Real.Gamma (tkAlpha κ lam δ 1 + a 1)) /
          (Real.Gamma (tkAlpha κ lam δ 0) *
            Real.Gamma (tkAlpha κ lam δ 1 + ((a 0 + a 1 : ℕ) : ℝ)))) := by
  have ha_eq : a = ![a 0, (a 0 + a 1) - a 0] := by
    ext k
    fin_cases k
    · rfl
    · simp
  conv_lhs => rhs; rw [ha_eq]
  rw [tkLevelPMF_two_eq hδ hκ hlam (Nat.le_add_right (a 0) (a 1)), Nat.add_sub_cancel_left]

end HypergeometricFactor

/-! ### 2. Two-Species Residual Grouping and Appendix A Ratios -/

section ResidualGroupingAndRatios

private lemma fin2_sum (f : Fin 2 → ℕ) : ∑ k : Fin 2, f k = f 0 + f 1 := Fin.sum_univ_two f

private lemma fin2_sum_real (f : Fin 2 → ℝ) : ∑ k : Fin 2, f k = f 0 + f 1 := Fin.sum_univ_two f

private lemma fin2_add_sub_comm (a : Fin 2 → ℕ) :
    a + unitVec 0 - unitVec 1 = a - unitVec 1 + unitVec 0 := by
  ext k
  fin_cases k <;> simp [unitVec_apply]

private lemma fin2_sub_add_comm (a : Fin 2 → ℕ) :
    a + unitVec 1 - unitVec 0 = a - unitVec 0 + unitVec 1 := by
  ext k
  fin_cases k <;> simp [unitVec_apply]

private lemma fin2_sub_unitVec0 (a : Fin 2 → ℕ) : a - unitVec 0 = ![a 0 - 1, a 1] := by
  ext k; fin_cases k <;> simp [unitVec_apply]

private lemma fin2_sub_unitVec1 (a : Fin 2 → ℕ) : a - unitVec 1 = ![a 0, a 1 - 1] := by
  ext k; fin_cases k <;> simp [unitVec_apply]

private lemma fin2_add_unitVec0 (a : Fin 2 → ℕ) : a + unitVec 0 = ![a 0 + 1, a 1] := by
  ext k; fin_cases k <;> simp [unitVec_apply]

private lemma fin2_add_unitVec1 (a : Fin 2 → ℕ) : a + unitVec 1 = ![a 0, a 1 + 1] := by
  ext k; fin_cases k <;> simp [unitVec_apply]

private lemma fin2_add0_sub1 (a : Fin 2 → ℕ) :
    a + unitVec 0 - unitVec 1 = ![a 0 + 1, a 1 - 1] := by
  ext k; fin_cases k <;> simp [unitVec_apply]

private lemma fin2_sub0_add1 (a : Fin 2 → ℕ) :
    a - unitVec 0 + unitVec 1 = ![a 0 - 1, a 1 + 1] := by
  ext k; fin_cases k <;> simp [unitVec_apply]

private lemma fin2_tkRate_incoming_add (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ)
    (i : Fin 2) :
    tkRate κ lam δ (a + unitVec i) a = δ * ((a i + 1 : ℕ) : ℝ) := by
  have hsub : (a + unitVec i) - unitVec i = a := by
    ext k
    by_cases hk : k = i <;> simp [Pi.add_apply, Pi.sub_apply, unitVec_apply, hk]
  nth_rw 2 [← hsub]
  rw [tkRate_sub_unitVec]
  simp [Pi.add_apply, unitVec_apply]

private lemma fin2_tkRate_incoming_sub (κ lam : Fin 2 → ℝ) (δ : ℝ) {a : Fin 2 → ℕ} {i : Fin 2}
    (hi : 1 ≤ a i) :
    tkRate κ lam δ (a - unitVec i) a = lam i := by
  have hadd : (a - unitVec i) + unitVec i = a := by
    ext k
    by_cases hk : k = i
    · subst hk; simp only [Pi.add_apply, Pi.sub_apply, unitVec_apply, ↓reduceIte]; omega
    · simp [Pi.add_apply, Pi.sub_apply, unitVec_apply, hk]
  nth_rw 2 [← hadd]
  exact tkRate_add_unitVec κ lam δ (a - unitVec i) i

private lemma fin2_tkRate_incoming_swap (κ lam : Fin 2 → ℝ) (δ : ℝ) {a : Fin 2 → ℕ}
    {i j : Fin 2} (hij : i ≠ j) (hi : 1 ≤ a i) :
    tkRate κ lam δ (a + unitVec j - unitVec i) a =
      κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) := by
  have hj : 1 ≤ (a + unitVec j - unitVec i) j := by
    simp [Pi.sub_apply, Pi.add_apply, unitVec_apply, hij.symm]
  have hcancel : (a + unitVec j - unitVec i) - unitVec j + unitVec i = a := by
    ext k
    by_cases hki : k = i
    · subst hki; simp only [Pi.add_apply, Pi.sub_apply, unitVec_apply, ↓reduceIte, hij]; omega
    · by_cases hkj : k = j
      · subst hkj; simp [Pi.add_apply, Pi.sub_apply, unitVec_apply, Ne.symm hij]
      · simp [Pi.add_apply, Pi.sub_apply, unitVec_apply, hki, hkj]
  nth_rw 2 [← hcancel]
  rw [tkRate_swap_unitVec κ lam δ hij hj]
  simp [Pi.sub_apply, Pi.add_apply, unitVec_apply, hij, hij.symm]

private lemma fin2_tkRate_outgoing_swap (κ lam : Fin 2 → ℝ) (δ : ℝ) {a : Fin 2 → ℕ}
    {i j : Fin 2} (hij : i ≠ j) (hi : 1 ≤ a i) :
    tkRate κ lam δ a (a + unitVec j - unitVec i) = κ j * (a j : ℝ) * (a i : ℝ) := by
  have hcomm : a + unitVec j - unitVec i = a - unitVec i + unitVec j := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [Pi.add_apply, Pi.sub_apply, unitVec_apply, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Pi.add_apply, Pi.sub_apply, unitVec_apply, hij.symm]
      · simp [Pi.add_apply, Pi.sub_apply, unitVec_apply, hki, hkj]
  rw [hcomm]
  exact tkRate_swap_unitVec κ lam δ hij.symm hi

/-- Outgoing probability-flux term $R_n(a)$ in the $d = 2$ residual grouping. -/
noncomputable def twoDimR (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) : ℝ :=
  (lam 0 + lam 1 + ((a 0 + a 1 : ℕ) : ℝ) * δ + (κ 0 + κ 1) * (a 0 : ℝ) * (a 1 : ℝ)) *
    tkLevelPMF κ lam δ (a 0 + a 1) a

/-- Definitional expansion of `twoDimR`. -/
lemma twoDimR_def (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) :
    twoDimR κ lam δ a =
      (lam 0 + lam 1 + ((a 0 + a 1 : ℕ) : ℝ) * δ + (κ 0 + κ 1) * (a 0 : ℝ) * (a 1 : ℝ)) *
        tkLevelPMF κ lam δ (a 0 + a 1) a := rfl

/-- Guarded lower-level incoming contribution $L_{n-1}(a)$ in the $d = 2$ residual grouping. -/
noncomputable def twoDimLm (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) : ℝ :=
  (if 1 ≤ a 0 then
      (((a 0 + a 1 : ℕ) : ℝ) * δ * lam 0 / (lam 0 + lam 1)) *
        tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 0)
    else 0) +
  (if 1 ≤ a 1 then
      (((a 0 + a 1 : ℕ) : ℝ) * δ * lam 1 / (lam 0 + lam 1)) *
        tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 1)
    else 0)

/-- Definitional expansion of `twoDimLm`. -/
lemma twoDimLm_def (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) :
    twoDimLm κ lam δ a =
      (if 1 ≤ a 0 then
          (((a 0 + a 1 : ℕ) : ℝ) * δ * lam 0 / (lam 0 + lam 1)) *
            tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 0)
        else 0) +
      (if 1 ≤ a 1 then
          (((a 0 + a 1 : ℕ) : ℝ) * δ * lam 1 / (lam 0 + lam 1)) *
            tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 1)
        else 0) := rfl

/-- Guarded same-level incoming autocatalytic contribution $L_n(a)$ in the $d = 2$ residual
grouping. -/
noncomputable def twoDimL0 (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) : ℝ :=
  (if 1 ≤ a 1 then
      κ 1 * ((a 0 : ℝ) + 1) * ((a 1 : ℝ) - 1) *
        tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec 0 - unitVec 1)
    else 0) +
  (if 1 ≤ a 0 then
      κ 0 * ((a 0 : ℝ) - 1) * ((a 1 : ℝ) + 1) *
        tkLevelPMF κ lam δ (a 0 + a 1) (a - unitVec 0 + unitVec 1)
    else 0)

/-- Definitional expansion of `twoDimL0`. -/
lemma twoDimL0_def (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) :
    twoDimL0 κ lam δ a =
      (if 1 ≤ a 1 then
          κ 1 * ((a 0 : ℝ) + 1) * ((a 1 : ℝ) - 1) *
            tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec 0 - unitVec 1)
        else 0) +
      (if 1 ≤ a 0 then
          κ 0 * ((a 0 : ℝ) - 1) * ((a 1 : ℝ) + 1) *
            tkLevelPMF κ lam δ (a 0 + a 1) (a - unitVec 0 + unitVec 1)
        else 0) := rfl

/-- Upper-level incoming outflow contribution $L_{n+1}(a)$ in the $d = 2$ residual grouping. -/
noncomputable def twoDimLp (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) : ℝ :=
  ((lam 0 + lam 1) / ((a 0 + a 1 + 1 : ℕ) : ℝ)) * ((a 0 : ℝ) + 1) *
      tkLevelPMF κ lam δ (a 0 + a 1 + 1) (a + unitVec 0) +
    ((lam 0 + lam 1) / ((a 0 + a 1 + 1 : ℕ) : ℝ)) * ((a 1 : ℝ) + 1) *
      tkLevelPMF κ lam δ (a 0 + a 1 + 1) (a + unitVec 1)

/-- Definitional expansion of `twoDimLp`. -/
lemma twoDimLp_def (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) :
    twoDimLp κ lam δ a =
      ((lam 0 + lam 1) / ((a 0 + a 1 + 1 : ℕ) : ℝ)) * ((a 0 : ℝ) + 1) *
          tkLevelPMF κ lam δ (a 0 + a 1 + 1) (a + unitVec 0) +
        ((lam 0 + lam 1) / ((a 0 + a 1 + 1 : ℕ) : ℝ)) * ((a 1 : ℝ) + 1) *
          tkLevelPMF κ lam δ (a 0 + a 1 + 1) (a + unitVec 1) := rfl

/-- Grouped two-species representation of `tkBalanceResidual`:
$\mathcal{B}^*(a) = (L_{n-1}(a) + L_n(a) + L_{n+1}(a) - R_n(a)) / \tilde{\pi}_n(a)$. -/
theorem tkBalanceResidual_two_eq_grouped {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin 2 → ℕ) :
    tkBalanceResidual κ lam δ a =
      (1 / tkLevelPMF κ lam δ (a 0 + a 1) a) *
        (twoDimLm κ lam δ a + twoDimL0 κ lam δ a + twoDimLp κ lam δ a - twoDimR κ lam δ a) := by
  have hpi_pos : 0 < tkLevelPMF κ lam δ (a 0 + a 1) a :=
    tkLevelPMF_pos (by decide : 0 < 2) hδ hκ hlam (fin2_sum a)
  have hpi_ne : tkLevelPMF κ lam δ (a 0 + a 1) a ≠ 0 := hpi_pos.ne'
  have hL_pos : 0 < lam 0 + lam 1 := add_pos (hlam 0) (hlam 1)
  have hn1_ne : ((a 0 + a 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [tkBalanceResidual_eq (by decide : 0 < 2) hδ hκ hlam a]
  have hsum_a : ∑ k : Fin 2, a k = a 0 + a 1 := fin2_sum a
  have hsum_lam : ∑ j : Fin 2, lam j = lam 0 + lam 1 := fin2_sum_real lam
  rw [hsum_a, hsum_lam, twoDimLm_def, twoDimL0_def, twoDimLp_def, twoDimR_def]
  have hs0 : (∑ i : Fin 2, ∑ j : Fin 2, if i ≠ j ∧ 1 ≤ a i then
      tkRate κ lam δ (a + unitVec j - unitVec i) a *
          (tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec j - unitVec i) /
            tkLevelPMF κ lam δ (a 0 + a 1) a) -
        tkRate κ lam δ a (a + unitVec j - unitVec i) else 0) =
      (if 1 ≤ a 0 then
          κ 0 * ((a 0 : ℝ) - 1) * ((a 1 : ℝ) + 1) *
            (tkLevelPMF κ lam δ (a 0 + a 1) (a - unitVec 0 + unitVec 1) /
              tkLevelPMF κ lam δ (a 0 + a 1) a) -
          κ 1 * (a 1 : ℝ) * (a 0 : ℝ) else 0) +
      (if 1 ≤ a 1 then
          κ 1 * ((a 1 : ℝ) - 1) * ((a 0 : ℝ) + 1) *
            (tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec 0 - unitVec 1) /
              tkLevelPMF κ lam δ (a 0 + a 1) a) -
          κ 0 * (a 0 : ℝ) * (a 1 : ℝ) else 0) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [ite_eq_right (by simp : ¬ ((0 : Fin 2) ≠ 0 ∧ 1 ≤ a 0)),
      ite_eq_right (by simp : ¬ ((1 : Fin 2) ≠ 1 ∧ 1 ≤ a 1)), zero_add, add_zero]
    congr 1
    · by_cases h0 : 1 ≤ a 0
      · rw [ite_eq_left ⟨by decide, h0⟩, ite_eq_left h0,
          fin2_tkRate_incoming_swap κ lam δ (by decide : (0 : Fin 2) ≠ 1) h0,
          fin2_tkRate_outgoing_swap κ lam δ (by decide : (0 : Fin 2) ≠ 1) h0,
          fin2_sub_add_comm, Nat.cast_sub h0]
        push_cast; rfl
      · simp [h0]
    · by_cases h1 : 1 ≤ a 1
      · rw [ite_eq_left ⟨by decide, h1⟩, ite_eq_left h1,
          fin2_tkRate_incoming_swap κ lam δ (by decide : (1 : Fin 2) ≠ 0) h1,
          fin2_tkRate_outgoing_swap κ lam δ (by decide : (1 : Fin 2) ≠ 0) h1,
          Nat.cast_sub h1]
        push_cast; rfl
      · simp [h1]
  have hs_out0 : (if 1 ≤ a 0 then κ 1 * (a 1 : ℝ) * (a 0 : ℝ) else 0) =
      κ 1 * (a 0 : ℝ) * (a 1 : ℝ) := by
    by_cases h0 : 1 ≤ a 0
    · rw [ite_eq_left h0]; ring
    · have ha0 : a 0 = 0 := by omega
      simp [ha0]
  have hs_out1 : (if 1 ≤ a 1 then κ 0 * (a 0 : ℝ) * (a 1 : ℝ) else 0) =
      κ 0 * (a 0 : ℝ) * (a 1 : ℝ) := by
    by_cases h1 : 1 ≤ a 1
    · rw [ite_eq_left h1]
    · have ha1 : a 1 = 0 := by omega
      simp [ha1]
  have hs0' : (∑ i : Fin 2, ∑ j : Fin 2, if i ≠ j ∧ 1 ≤ a i then
      tkRate κ lam δ (a + unitVec j - unitVec i) a *
          (tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec j - unitVec i) /
            tkLevelPMF κ lam δ (a 0 + a 1) a) -
        tkRate κ lam δ a (a + unitVec j - unitVec i) else 0) =
      (1 / tkLevelPMF κ lam δ (a 0 + a 1) a) *
        ((if 1 ≤ a 1 then
            κ 1 * ((a 0 : ℝ) + 1) * ((a 1 : ℝ) - 1) *
              tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec 0 - unitVec 1)
          else 0) +
        (if 1 ≤ a 0 then
            κ 0 * ((a 0 : ℝ) - 1) * ((a 1 : ℝ) + 1) *
              tkLevelPMF κ lam δ (a 0 + a 1) (a - unitVec 0 + unitVec 1)
          else 0)) -
        (κ 0 + κ 1) * (a 0 : ℝ) * (a 1 : ℝ) := by
    rw [hs0]
    have hsplit0 : (if 1 ≤ a 0 then
        κ 0 * ((a 0 : ℝ) - 1) * ((a 1 : ℝ) + 1) *
          (tkLevelPMF κ lam δ (a 0 + a 1) (a - unitVec 0 + unitVec 1) /
            tkLevelPMF κ lam δ (a 0 + a 1) a) -
        κ 1 * (a 1 : ℝ) * (a 0 : ℝ) else 0) =
        (if 1 ≤ a 0 then
          κ 0 * ((a 0 : ℝ) - 1) * ((a 1 : ℝ) + 1) *
            (tkLevelPMF κ lam δ (a 0 + a 1) (a - unitVec 0 + unitVec 1) /
              tkLevelPMF κ lam δ (a 0 + a 1) a) else 0) -
        (if 1 ≤ a 0 then κ 1 * (a 1 : ℝ) * (a 0 : ℝ) else 0) := by
      split_ifs <;> ring
    have hsplit1 : (if 1 ≤ a 1 then
        κ 1 * ((a 1 : ℝ) - 1) * ((a 0 : ℝ) + 1) *
          (tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec 0 - unitVec 1) /
            tkLevelPMF κ lam δ (a 0 + a 1) a) -
        κ 0 * (a 0 : ℝ) * (a 1 : ℝ) else 0) =
        (if 1 ≤ a 1 then
          κ 1 * ((a 1 : ℝ) - 1) * ((a 0 : ℝ) + 1) *
            (tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec 0 - unitVec 1) /
              tkLevelPMF κ lam δ (a 0 + a 1) a) else 0) -
        (if 1 ≤ a 1 then κ 0 * (a 0 : ℝ) * (a 1 : ℝ) else 0) := by
      split_ifs <;> ring
    rw [hsplit0, hsplit1, hs_out0, hs_out1]
    by_cases h0 : 1 ≤ a 0 <;> by_cases h1 : 1 ≤ a 1 <;>
      simp [h0, h1] <;> field_simp [hpi_ne] <;> ring
  have hsp : (∑ i : Fin 2,
      (tkRate κ lam δ (a + unitVec i) a * ((lam 0 + lam 1) / (δ * ((a 0 + a 1 + 1 : ℕ) : ℝ))) *
          (tkLevelPMF κ lam δ (a 0 + a 1 + 1) (a + unitVec i) /
            tkLevelPMF κ lam δ (a 0 + a 1) a) -
        tkRate κ lam δ a (a + unitVec i))) =
      (1 / tkLevelPMF κ lam δ (a 0 + a 1) a) *
        (((lam 0 + lam 1) / ((a 0 + a 1 + 1 : ℕ) : ℝ)) * ((a 0 : ℝ) + 1) *
            tkLevelPMF κ lam δ (a 0 + a 1 + 1) (a + unitVec 0) +
          ((lam 0 + lam 1) / ((a 0 + a 1 + 1 : ℕ) : ℝ)) * ((a 1 : ℝ) + 1) *
            tkLevelPMF κ lam δ (a 0 + a 1 + 1) (a + unitVec 1)) -
        (lam 0 + lam 1) := by
    rw [Fin.sum_univ_two, fin2_tkRate_incoming_add, fin2_tkRate_incoming_add,
      tkRate_add_unitVec, tkRate_add_unitVec]
    push_cast
    field_simp [hδ.ne', hn1_ne, hpi_ne]
    ring
  have hsm : (if 1 ≤ a 0 + a 1 then
      ∑ i : Fin 2,
        ((if 1 ≤ a i then
            tkRate κ lam δ (a - unitVec i) a * (δ * ((a 0 + a 1 : ℕ) : ℝ) / (lam 0 + lam 1)) *
              (tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec i) /
                tkLevelPMF κ lam δ (a 0 + a 1) a)
          else 0) -
          tkRate κ lam δ a (a - unitVec i)) else 0) =
      (1 / tkLevelPMF κ lam δ (a 0 + a 1) a) *
        ((if 1 ≤ a 0 then
            (((a 0 + a 1 : ℕ) : ℝ) * δ * lam 0 / (lam 0 + lam 1)) *
              tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 0)
          else 0) +
        (if 1 ≤ a 1 then
            (((a 0 + a 1 : ℕ) : ℝ) * δ * lam 1 / (lam 0 + lam 1)) *
              tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 1)
          else 0)) -
        ((a 0 + a 1 : ℕ) : ℝ) * δ := by
    by_cases hn : 1 ≤ a 0 + a 1
    · rw [ite_eq_left hn, Fin.sum_univ_two, tkRate_sub_unitVec, tkRate_sub_unitVec]
      by_cases h0 : 1 ≤ a 0 <;> by_cases h1 : 1 ≤ a 1
      · simp only [h0, h1, ↓reduceIte, fin2_tkRate_incoming_sub κ lam δ h0,
          fin2_tkRate_incoming_sub κ lam δ h1]
        push_cast
        field_simp [hL_pos.ne', hpi_ne]
        ring
      · have ha1 : a 1 = 0 := by omega
        simp only [h0, ↓reduceIte, fin2_tkRate_incoming_sub κ lam δ h0, ha1, Nat.cast_zero,
          mul_zero, sub_zero, add_zero]
        push_cast
        field_simp [hL_pos.ne', hpi_ne]
        ring
      · have ha0 : a 0 = 0 := by omega
        simp only [h1, ↓reduceIte, fin2_tkRate_incoming_sub κ lam δ h1, ha0, Nat.cast_zero,
          mul_zero, zero_add]
        push_cast
        field_simp [hL_pos.ne', hpi_ne]
        ring
      · omega
    · have ha0 : a 0 = 0 := by omega
      have ha1 : a 1 = 0 := by omega
      simp [ha0, ha1]
  rw [hs0', hsp, hsm]
  field_simp [hpi_ne]
  ring

private lemma choose_add_eq_factorial_div (i j : ℕ) :
    ((i + j).choose i : ℝ) = ((i + j)! : ℝ) / ((i ! : ℝ) * (j ! : ℝ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at h
  have hcast : (((i + j).choose i : ℝ) * (i ! : ℝ) * (j ! : ℝ)) = ((i + j)! : ℝ) := by
    exact_mod_cast h
  have hne : (i ! : ℝ) * (j ! : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr i.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  exact eq_div_of_mul_eq hne (by linear_combination hcast)

/-- First nearest-neighbor PMF ratio: $\tilde{\pi}_{n-1}(a - e_0) / \tilde{\pi}_n(a)$ for
$a_0 \ge 1$. -/
theorem tkLevelPMF_two_sub_zero_div {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) {a : Fin 2 → ℕ} (ha0 : 1 ≤ a 0) :
    tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 0) / tkLevelPMF κ lam δ (a 0 + a 1) a =
      ((a 0 : ℝ) / ((a 0 + a 1 : ℕ) : ℝ)) *
        ((((a 0 + a 1 : ℕ) : ℝ) - 1 + tkAlpha κ lam δ 1) /
          ((a 0 : ℝ) - 1 + tkAlpha κ lam δ 0)) *
        (κ 1 / κ 0) *
        (hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1) /
          hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 - 1)) := by
  let α₀ := tkAlpha κ lam δ 0
  let α₁ := tkAlpha κ lam δ 1
  have hα₀ : 0 < α₀ := tkAlpha_pos hδ hκ hlam 0
  have hα₁ : 0 < α₁ := tkAlpha_pos hδ hκ hlam 1
  have hn_sub : (a 0 - 1) + a 1 = a 0 + a 1 - 1 := by omega
  have hsub_app := tkLevelPMF_two_apply hδ hκ hlam ![a 0 - 1, a 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsub_app
  rw [choose_add_eq_factorial_div (a 0 - 1) (a 1), hn_sub] at hsub_app
  rw [fin2_sub_unitVec0 a, hsub_app, tkLevelPMF_two_apply hδ hκ hlam a,
    choose_add_eq_factorial_div (a 0) (a 1)]
  have ha0_eq : a 0 = (a 0 - 1) + 1 := by omega
  have hn_eq : a 0 + a 1 = (a 0 + a 1 - 1) + 1 := by omega
  have hfac_a0 : ((a 0)! : ℝ) = (a 0 : ℝ) * (((a 0 - 1)! : ℝ)) := by
    nth_rw 1 [ha0_eq]; rw [Nat.factorial_succ, Nat.cast_mul]; rw [← ha0_eq]
  have hfac_n : ((a 0 + a 1)! : ℝ) = ((a 0 + a 1 : ℕ) : ℝ) * (((a 0 + a 1 - 1)! : ℝ)) := by
    nth_rw 1 [hn_eq]; rw [Nat.factorial_succ, Nat.cast_mul]; rw [← hn_eq]
  have hpow : (κ 0 / κ 1) ^ (a 0) = (κ 0 / κ 1) * (κ 0 / κ 1) ^ (a 0 - 1) := by
    nth_rw 1 [ha0_eq, pow_succ']
  have hΓ0_pos : 0 < α₀ + ((a 0 - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hα₀ (Nat.cast_nonneg _)
  have hΓ0_eq : Real.Gamma (α₀ + (a 0 : ℝ)) =
      ((a 0 : ℝ) - 1 + α₀) * Real.Gamma (α₀ + ((a 0 - 1 : ℕ) : ℝ)) := by
    have heq : α₀ + (a 0 : ℝ) = (α₀ + ((a 0 - 1 : ℕ) : ℝ)) + 1 := by
      rw [Nat.cast_sub ha0]; push_cast; ring
    rw [heq, Real.Gamma_add_one hΓ0_pos.ne', Nat.cast_sub ha0]; push_cast; ring
  have hΓn_pos : 0 < α₁ + ((a 0 + a 1 - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _)
  have hΓn_eq : Real.Gamma (α₁ + ((a 0 + a 1 : ℕ) : ℝ)) =
      (((a 0 + a 1 : ℕ) : ℝ) - 1 + α₁) * Real.Gamma (α₁ + ((a 0 + a 1 - 1 : ℕ) : ℝ)) := by
    have h1 : 1 ≤ a 0 + a 1 := by omega
    have heq : α₁ + ((a 0 + a 1 : ℕ) : ℝ) = (α₁ + ((a 0 + a 1 - 1 : ℕ) : ℝ)) + 1 := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [heq, Real.Gamma_add_one hΓn_pos.ne', Nat.cast_sub h1]; push_cast; ring
  have hF1_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1)).ne'
  have hF0_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1 - 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1 - 1)).ne'
  have hz_ne : (κ 0 / κ 1) ^ (a 0 - 1) ≠ 0 := pow_ne_zero _ (div_pos (hκ 0) (hκ 1)).ne'
  have ha0_ne : (a 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : ((a 0 + a 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hda0_ne : (a 0 : ℝ) - 1 + α₀ ≠ 0 := by
    have : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha0
    linarith
  have hΓ0_ne : Real.Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
  have hΓ1a1_ne : Real.Gamma (α₁ + (a 1 : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _))).ne'
  have hfa0m_ne : ((a 0 - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfa1_ne : ((a 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfnm_ne : ((a 0 + a 1 - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [α₀, α₁] at *
  rw [hfac_a0, hfac_n, hpow, hΓ0_eq, hΓn_eq]
  field_simp [hF1_ne, hF0_ne, hz_ne, ha0_ne, hn_ne, hda0_ne, hΓ0_ne, hΓ1a1_ne,
    (Real.Gamma_pos_of_pos hΓ0_pos).ne', (Real.Gamma_pos_of_pos hΓn_pos).ne',
    hfa0m_ne, hfa1_ne, hfnm_ne, (hκ 0).ne', (hκ 1).ne']

/-- Second nearest-neighbor PMF ratio: $\tilde{\pi}_{n-1}(a - e_1) / \tilde{\pi}_n(a)$ for
$a_1 \ge 1$. -/
theorem tkLevelPMF_two_sub_one_div {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) {a : Fin 2 → ℕ} (ha1 : 1 ≤ a 1) :
    tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 1) / tkLevelPMF κ lam δ (a 0 + a 1) a =
      ((a 1 : ℝ) / ((a 0 + a 1 : ℕ) : ℝ)) *
        ((((a 0 + a 1 : ℕ) : ℝ) - 1 + tkAlpha κ lam δ 1) /
          ((a 1 : ℝ) - 1 + tkAlpha κ lam δ 1)) *
        (hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1) /
          hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 - 1)) := by
  let α₀ := tkAlpha κ lam δ 0
  let α₁ := tkAlpha κ lam δ 1
  have hα₀ : 0 < α₀ := tkAlpha_pos hδ hκ hlam 0
  have hα₁ : 0 < α₁ := tkAlpha_pos hδ hκ hlam 1
  have hn_sub : a 0 + (a 1 - 1) = a 0 + a 1 - 1 := by omega
  have hsub_app := tkLevelPMF_two_apply hδ hκ hlam ![a 0, a 1 - 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsub_app
  rw [choose_add_eq_factorial_div (a 0) (a 1 - 1), hn_sub] at hsub_app
  rw [fin2_sub_unitVec1 a, hsub_app, tkLevelPMF_two_apply hδ hκ hlam a,
    choose_add_eq_factorial_div (a 0) (a 1)]
  have ha1_eq : a 1 = (a 1 - 1) + 1 := by omega
  have hn_eq : a 0 + a 1 = (a 0 + a 1 - 1) + 1 := by omega
  have hfac_a1 : ((a 1)! : ℝ) = (a 1 : ℝ) * (((a 1 - 1)! : ℝ)) := by
    nth_rw 1 [ha1_eq]; rw [Nat.factorial_succ, Nat.cast_mul]; rw [← ha1_eq]
  have hfac_n : ((a 0 + a 1)! : ℝ) = ((a 0 + a 1 : ℕ) : ℝ) * (((a 0 + a 1 - 1)! : ℝ)) := by
    nth_rw 1 [hn_eq]; rw [Nat.factorial_succ, Nat.cast_mul]; rw [← hn_eq]
  have hΓ1_pos : 0 < α₁ + ((a 1 - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _)
  have hΓ1_eq : Real.Gamma (α₁ + (a 1 : ℝ)) =
      ((a 1 : ℝ) - 1 + α₁) * Real.Gamma (α₁ + ((a 1 - 1 : ℕ) : ℝ)) := by
    have heq : α₁ + (a 1 : ℝ) = (α₁ + ((a 1 - 1 : ℕ) : ℝ)) + 1 := by
      rw [Nat.cast_sub ha1]; push_cast; ring
    rw [heq, Real.Gamma_add_one hΓ1_pos.ne', Nat.cast_sub ha1]; push_cast; ring
  have hΓn_pos : 0 < α₁ + ((a 0 + a 1 - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _)
  have hΓn_eq : Real.Gamma (α₁ + ((a 0 + a 1 : ℕ) : ℝ)) =
      (((a 0 + a 1 : ℕ) : ℝ) - 1 + α₁) * Real.Gamma (α₁ + ((a 0 + a 1 - 1 : ℕ) : ℝ)) := by
    have h1 : 1 ≤ a 0 + a 1 := by omega
    have heq : α₁ + ((a 0 + a 1 : ℕ) : ℝ) = (α₁ + ((a 0 + a 1 - 1 : ℕ) : ℝ)) + 1 := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [heq, Real.Gamma_add_one hΓn_pos.ne', Nat.cast_sub h1]; push_cast; ring
  have hF1_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1)).ne'
  have hF0_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1 - 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1 - 1)).ne'
  have hz_ne : (κ 0 / κ 1) ^ (a 0) ≠ 0 := pow_ne_zero _ (div_pos (hκ 0) (hκ 1)).ne'
  have ha1_ne : (a 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : ((a 0 + a 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hda1_ne : (a 1 : ℝ) - 1 + α₁ ≠ 0 := by
    have : (1 : ℝ) ≤ a 1 := by exact_mod_cast ha1
    linarith
  have hΓ0_ne : Real.Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
  have hΓ0a0_ne : Real.Gamma (α₀ + (a 0 : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hα₀ (Nat.cast_nonneg _))).ne'
  have hfa0_ne : ((a 0)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfa1m_ne : ((a 1 - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfnm_ne : ((a 0 + a 1 - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [α₀, α₁] at *
  rw [hfac_a1, hfac_n, hΓ1_eq, hΓn_eq]
  field_simp [hF1_ne, hF0_ne, hz_ne, ha1_ne, hn_ne, hda1_ne, hΓ0_ne, hΓ0a0_ne,
    (Real.Gamma_pos_of_pos hΓ1_pos).ne', (Real.Gamma_pos_of_pos hΓn_pos).ne',
    hfa0_ne, hfa1m_ne, hfnm_ne]

/-- Third nearest-neighbor PMF ratio: $\tilde{\pi}_n(a + e_0 - e_1) / \tilde{\pi}_n(a)$ for
$a_1 \ge 1$. -/
theorem tkLevelPMF_two_add_zero_sub_one_div {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) {a : Fin 2 → ℕ} (ha1 : 1 ≤ a 1) :
    tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec 0 - unitVec 1) /
        tkLevelPMF κ lam δ (a 0 + a 1) a =
      ((a 1 : ℝ) / ((a 0 : ℝ) + 1)) *
        (((a 0 : ℝ) + tkAlpha κ lam δ 0) / ((a 1 : ℝ) - 1 + tkAlpha κ lam δ 1)) *
        (κ 0 / κ 1) := by
  let α₀ := tkAlpha κ lam δ 0
  let α₁ := tkAlpha κ lam δ 1
  have hα₀ : 0 < α₀ := tkAlpha_pos hδ hκ hlam 0
  have hα₁ : 0 < α₁ := tkAlpha_pos hδ hκ hlam 1
  have hn_eq : (a 0 + 1) + (a 1 - 1) = a 0 + a 1 := by omega
  have hswap_app := tkLevelPMF_two_apply hδ hκ hlam ![a 0 + 1, a 1 - 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hswap_app
  rw [choose_add_eq_factorial_div (a 0 + 1) (a 1 - 1), hn_eq] at hswap_app
  rw [fin2_add0_sub1 a, hswap_app, tkLevelPMF_two_apply hδ hκ hlam a,
    choose_add_eq_factorial_div (a 0) (a 1)]
  have ha1_eq : a 1 = (a 1 - 1) + 1 := by omega
  have hfac_a0 : (((a 0 + 1)! : ℕ) : ℝ) = ((a 0 : ℝ) + 1) * ((a 0)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hfac_a1 : ((a 1)! : ℝ) = (a 1 : ℝ) * (((a 1 - 1)! : ℝ)) := by
    nth_rw 1 [ha1_eq]; rw [Nat.factorial_succ, Nat.cast_mul]; rw [← ha1_eq]
  have hΓ0_pos : 0 < α₀ + (a 0 : ℝ) := add_pos_of_pos_of_nonneg hα₀ (Nat.cast_nonneg _)
  have hΓ0_eq : Real.Gamma (α₀ + ((a 0 + 1 : ℕ) : ℝ)) =
      ((a 0 : ℝ) + α₀) * Real.Gamma (α₀ + (a 0 : ℝ)) := by
    rw [show α₀ + ((a 0 + 1 : ℕ) : ℝ) = (α₀ + (a 0 : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hΓ0_pos.ne']
    ring
  have hΓ1_pos : 0 < α₁ + ((a 1 - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _)
  have hΓ1_eq : Real.Gamma (α₁ + (a 1 : ℝ)) =
      ((a 1 : ℝ) - 1 + α₁) * Real.Gamma (α₁ + ((a 1 - 1 : ℕ) : ℝ)) := by
    have heq : α₁ + (a 1 : ℝ) = (α₁ + ((a 1 - 1 : ℕ) : ℝ)) + 1 := by
      rw [Nat.cast_sub ha1]; push_cast; ring
    rw [heq, Real.Gamma_add_one hΓ1_pos.ne', Nat.cast_sub ha1]; push_cast; ring
  have hF_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1)).ne'
  have hz_ne : (κ 0 / κ 1) ^ (a 0) ≠ 0 := pow_ne_zero _ (div_pos (hκ 0) (hκ 1)).ne'
  have ha01_ne : (a 0 : ℝ) + 1 ≠ 0 := by positivity
  have hda1_ne : (a 1 : ℝ) - 1 + α₁ ≠ 0 := by
    have : (1 : ℝ) ≤ a 1 := by exact_mod_cast ha1
    linarith
  have hΓ0_ne : Real.Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
  have hΓ1n_ne : Real.Gamma (α₁ + ((a 0 + a 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _))).ne'
  have hfa0_ne : ((a 0)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfa1m_ne : ((a 1 - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn_ne : ((a 0 + a 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [α₀, α₁] at *
  rw [pow_succ, hfac_a0, hfac_a1, hΓ0_eq, hΓ1_eq]
  field_simp [hF_ne, hz_ne, ha01_ne, hda1_ne, hΓ0_ne, hΓ1n_ne,
    (Real.Gamma_pos_of_pos hΓ0_pos).ne', (Real.Gamma_pos_of_pos hΓ1_pos).ne',
    hfa0_ne, hfa1m_ne, hfn_ne, (hκ 1).ne']

/-- Fourth nearest-neighbor PMF ratio: $\tilde{\pi}_n(a - e_0 + e_1) / \tilde{\pi}_n(a)$ for
$a_0 \ge 1$. -/
theorem tkLevelPMF_two_sub_zero_add_one_div {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) {a : Fin 2 → ℕ} (ha0 : 1 ≤ a 0) :
    tkLevelPMF κ lam δ (a 0 + a 1) (a - unitVec 0 + unitVec 1) /
        tkLevelPMF κ lam δ (a 0 + a 1) a =
      ((a 0 : ℝ) / ((a 1 : ℝ) + 1)) *
        (((a 1 : ℝ) + tkAlpha κ lam δ 1) / ((a 0 : ℝ) - 1 + tkAlpha κ lam δ 0)) *
        (κ 1 / κ 0) := by
  let α₀ := tkAlpha κ lam δ 0
  let α₁ := tkAlpha κ lam δ 1
  have hα₀ : 0 < α₀ := tkAlpha_pos hδ hκ hlam 0
  have hα₁ : 0 < α₁ := tkAlpha_pos hδ hκ hlam 1
  have hn_eq : (a 0 - 1) + (a 1 + 1) = a 0 + a 1 := by omega
  have hswap_app := tkLevelPMF_two_apply hδ hκ hlam ![a 0 - 1, a 1 + 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hswap_app
  rw [choose_add_eq_factorial_div (a 0 - 1) (a 1 + 1), hn_eq] at hswap_app
  rw [fin2_sub0_add1 a, hswap_app, tkLevelPMF_two_apply hδ hκ hlam a,
    choose_add_eq_factorial_div (a 0) (a 1)]
  have ha0_eq : a 0 = (a 0 - 1) + 1 := by omega
  have hfac_a0 : ((a 0)! : ℝ) = (a 0 : ℝ) * (((a 0 - 1)! : ℝ)) := by
    nth_rw 1 [ha0_eq]; rw [Nat.factorial_succ, Nat.cast_mul]; rw [← ha0_eq]
  have hfac_a1 : (((a 1 + 1)! : ℕ) : ℝ) = ((a 1 : ℝ) + 1) * ((a 1)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hpow : (κ 0 / κ 1) ^ (a 0) = (κ 0 / κ 1) * (κ 0 / κ 1) ^ (a 0 - 1) := by
    nth_rw 1 [ha0_eq, pow_succ']
  have hΓ0_pos : 0 < α₀ + ((a 0 - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hα₀ (Nat.cast_nonneg _)
  have hΓ0_eq : Real.Gamma (α₀ + (a 0 : ℝ)) =
      ((a 0 : ℝ) - 1 + α₀) * Real.Gamma (α₀ + ((a 0 - 1 : ℕ) : ℝ)) := by
    have heq : α₀ + (a 0 : ℝ) = (α₀ + ((a 0 - 1 : ℕ) : ℝ)) + 1 := by
      rw [Nat.cast_sub ha0]; push_cast; ring
    rw [heq, Real.Gamma_add_one hΓ0_pos.ne', Nat.cast_sub ha0]; push_cast; ring
  have hΓ1_pos : 0 < α₁ + (a 1 : ℝ) := add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _)
  have hΓ1_eq : Real.Gamma (α₁ + ((a 1 + 1 : ℕ) : ℝ)) =
      ((a 1 : ℝ) + α₁) * Real.Gamma (α₁ + (a 1 : ℝ)) := by
    rw [show α₁ + ((a 1 + 1 : ℕ) : ℝ) = (α₁ + (a 1 : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hΓ1_pos.ne']
    ring
  have hF_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1)).ne'
  have hz_ne : (κ 0 / κ 1) ^ (a 0 - 1) ≠ 0 := pow_ne_zero _ (div_pos (hκ 0) (hκ 1)).ne'
  have ha11_ne : (a 1 : ℝ) + 1 ≠ 0 := by positivity
  have hda0_ne : (a 0 : ℝ) - 1 + α₀ ≠ 0 := by
    have : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha0
    linarith
  have hΓ0_ne : Real.Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
  have hΓ1n_ne : Real.Gamma (α₁ + ((a 0 + a 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _))).ne'
  have hfa0m_ne : ((a 0 - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfa1_ne : ((a 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn_ne : ((a 0 + a 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [α₀, α₁] at *
  rw [hpow, hfac_a0, hfac_a1, hΓ0_eq, hΓ1_eq]
  field_simp [hF_ne, hz_ne, ha11_ne, hda0_ne, hΓ0_ne, hΓ1n_ne,
    (Real.Gamma_pos_of_pos hΓ0_pos).ne', (Real.Gamma_pos_of_pos hΓ1_pos).ne',
    hfa0m_ne, hfa1_ne, hfn_ne, (hκ 0).ne', (hκ 1).ne']

/-- Fifth nearest-neighbor PMF ratio: $\tilde{\pi}_{n+1}(a + e_0) / \tilde{\pi}_n(a)$. -/
theorem tkLevelPMF_two_add_zero_div {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin 2 → ℕ) :
    tkLevelPMF κ lam δ (a 0 + a 1 + 1) (a + unitVec 0) / tkLevelPMF κ lam δ (a 0 + a 1) a =
      (((a 0 + a 1 + 1 : ℕ) : ℝ) / ((a 0 : ℝ) + 1)) *
        (((a 0 : ℝ) + tkAlpha κ lam δ 0) / (((a 0 + a 1 : ℕ) : ℝ) + tkAlpha κ lam δ 1)) *
        (κ 0 / κ 1) *
        (hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1) /
          hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 + 1)) := by
  let α₀ := tkAlpha κ lam δ 0
  let α₁ := tkAlpha κ lam δ 1
  have hα₀ : 0 < α₀ := tkAlpha_pos hδ hκ hlam 0
  have hα₁ : 0 < α₁ := tkAlpha_pos hδ hκ hlam 1
  have hn_eq : (a 0 + 1) + a 1 = a 0 + a 1 + 1 := by omega
  have hadd_app := tkLevelPMF_two_apply hδ hκ hlam ![a 0 + 1, a 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hadd_app
  rw [choose_add_eq_factorial_div (a 0 + 1) (a 1), hn_eq] at hadd_app
  rw [fin2_add_unitVec0 a, hadd_app, tkLevelPMF_two_apply hδ hκ hlam a,
    choose_add_eq_factorial_div (a 0) (a 1)]
  have hfac_a0 : (((a 0 + 1)! : ℕ) : ℝ) = ((a 0 : ℝ) + 1) * ((a 0)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hfac_n : (((a 0 + a 1 + 1)! : ℕ) : ℝ) =
      ((a 0 + a 1 + 1 : ℕ) : ℝ) * ((a 0 + a 1)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hΓ0_pos : 0 < α₀ + (a 0 : ℝ) := add_pos_of_pos_of_nonneg hα₀ (Nat.cast_nonneg _)
  have hΓ0_eq : Real.Gamma (α₀ + ((a 0 + 1 : ℕ) : ℝ)) =
      ((a 0 : ℝ) + α₀) * Real.Gamma (α₀ + (a 0 : ℝ)) := by
    rw [show α₀ + ((a 0 + 1 : ℕ) : ℝ) = (α₀ + (a 0 : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hΓ0_pos.ne']
    ring
  have hΓn_pos : 0 < α₁ + ((a 0 + a 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _)
  have hΓn_eq : Real.Gamma (α₁ + ((a 0 + a 1 + 1 : ℕ) : ℝ)) =
      (((a 0 + a 1 : ℕ) : ℝ) + α₁) * Real.Gamma (α₁ + ((a 0 + a 1 : ℕ) : ℝ)) := by
    rw [show α₁ + ((a 0 + a 1 + 1 : ℕ) : ℝ) = (α₁ + ((a 0 + a 1 : ℕ) : ℝ)) + 1 by
        push_cast; ring,
      Real.Gamma_add_one hΓn_pos.ne']
    ring
  have hF0_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1)).ne'
  have hF1_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1 + 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1 + 1)).ne'
  have hz_ne : (κ 0 / κ 1) ^ (a 0) ≠ 0 := pow_ne_zero _ (div_pos (hκ 0) (hκ 1)).ne'
  have ha01_ne : (a 0 : ℝ) + 1 ≠ 0 := by positivity
  have hnα_ne : ((a 0 + a 1 : ℕ) : ℝ) + α₁ ≠ 0 := by positivity
  have hΓ0_ne : Real.Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
  have hΓ1a1_ne : Real.Gamma (α₁ + (a 1 : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _))).ne'
  have hfa0_ne : ((a 0)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfa1_ne : ((a 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn_ne : ((a 0 + a 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [α₀, α₁] at *
  rw [pow_succ, hfac_a0, hfac_n, hΓ0_eq, hΓn_eq]
  field_simp [hF0_ne, hF1_ne, hz_ne, ha01_ne, hnα_ne, hΓ0_ne, hΓ1a1_ne,
    (Real.Gamma_pos_of_pos hΓ0_pos).ne', (Real.Gamma_pos_of_pos hΓn_pos).ne',
    hfa0_ne, hfa1_ne, hfn_ne, (hκ 1).ne']

/-- Sixth nearest-neighbor PMF ratio: $\tilde{\pi}_{n+1}(a + e_1) / \tilde{\pi}_n(a)$. -/
theorem tkLevelPMF_two_add_one_div {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin 2 → ℕ) :
    tkLevelPMF κ lam δ (a 0 + a 1 + 1) (a + unitVec 1) / tkLevelPMF κ lam δ (a 0 + a 1) a =
      (((a 0 + a 1 + 1 : ℕ) : ℝ) / ((a 1 : ℝ) + 1)) *
        (((a 1 : ℝ) + tkAlpha κ lam δ 1) / (((a 0 + a 1 : ℕ) : ℝ) + tkAlpha κ lam δ 1)) *
        (hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1) /
          hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 + 1)) := by
  let α₀ := tkAlpha κ lam δ 0
  let α₁ := tkAlpha κ lam δ 1
  have hα₀ : 0 < α₀ := tkAlpha_pos hδ hκ hlam 0
  have hα₁ : 0 < α₁ := tkAlpha_pos hδ hκ hlam 1
  have hn_eq : a 0 + (a 1 + 1) = a 0 + a 1 + 1 := by omega
  have hadd_app := tkLevelPMF_two_apply hδ hκ hlam ![a 0, a 1 + 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hadd_app
  rw [choose_add_eq_factorial_div (a 0) (a 1 + 1), hn_eq] at hadd_app
  rw [fin2_add_unitVec1 a, hadd_app, tkLevelPMF_two_apply hδ hκ hlam a,
    choose_add_eq_factorial_div (a 0) (a 1)]
  have hfac_a1 : (((a 1 + 1)! : ℕ) : ℝ) = ((a 1 : ℝ) + 1) * ((a 1)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hfac_n : (((a 0 + a 1 + 1)! : ℕ) : ℝ) =
      ((a 0 + a 1 + 1 : ℕ) : ℝ) * ((a 0 + a 1)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hΓ1_pos : 0 < α₁ + (a 1 : ℝ) := add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _)
  have hΓ1_eq : Real.Gamma (α₁ + ((a 1 + 1 : ℕ) : ℝ)) =
      ((a 1 : ℝ) + α₁) * Real.Gamma (α₁ + (a 1 : ℝ)) := by
    rw [show α₁ + ((a 1 + 1 : ℕ) : ℝ) = (α₁ + (a 1 : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hΓ1_pos.ne']
    ring
  have hΓn_pos : 0 < α₁ + ((a 0 + a 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hα₁ (Nat.cast_nonneg _)
  have hΓn_eq : Real.Gamma (α₁ + ((a 0 + a 1 + 1 : ℕ) : ℝ)) =
      (((a 0 + a 1 : ℕ) : ℝ) + α₁) * Real.Gamma (α₁ + ((a 0 + a 1 : ℕ) : ℝ)) := by
    rw [show α₁ + ((a 0 + a 1 + 1 : ℕ) : ℝ) = (α₁ + ((a 0 + a 1 : ℕ) : ℝ)) + 1 by
        push_cast; ring,
      Real.Gamma_add_one hΓn_pos.ne']
    ring
  have hF0_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1)).ne'
  have hF1_ne : hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1 + 1) ≠ 0 :=
    (hypergeoF_pos hα₀ hα₁ (div_pos (hκ 0) (hκ 1)).le (a 0 + a 1 + 1)).ne'
  have hz_ne : (κ 0 / κ 1) ^ (a 0) ≠ 0 := pow_ne_zero _ (div_pos (hκ 0) (hκ 1)).ne'
  have ha11_ne : (a 1 : ℝ) + 1 ≠ 0 := by positivity
  have hnα_ne : ((a 0 + a 1 : ℕ) : ℝ) + α₁ ≠ 0 := by positivity
  have hΓ0_ne : Real.Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
  have hΓ0a0_ne : Real.Gamma (α₀ + (a 0 : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hα₀ (Nat.cast_nonneg _))).ne'
  have hfa0_ne : ((a 0)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfa1_ne : ((a 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn_ne : ((a 0 + a 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [α₀, α₁] at *
  rw [hfac_a1, hfac_n, hΓ1_eq, hΓn_eq]
  field_simp [hF0_ne, hF1_ne, hz_ne, ha11_ne, hnα_ne, hΓ0_ne, hΓ0a0_ne,
    (Real.Gamma_pos_of_pos hΓ1_pos).ne', (Real.Gamma_pos_of_pos hΓn_pos).ne',
    hfa0_ne, hfa1_ne, hfn_ne]

/-- Normalized lower-level incoming ratio $L_{n-1}(a) / \tilde{\pi}_n(a)$ in terms of
`hypergeoF` (valid for general $\lambda_0, \lambda_1 > 0$). -/
theorem twoDimLm_div_tkLevelPMF {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin 2 → ℕ) :
    twoDimLm κ lam δ a / tkLevelPMF κ lam δ (a 0 + a 1) a =
      if a 0 + a 1 = 0 then 0 else
        let α₀ := tkAlpha κ lam δ 0
        let α₁ := tkAlpha κ lam δ 1
        let t₀ : ℝ := if a 0 = 0 then 0 else (a 0 : ℝ) * α₀ / ((a 0 : ℝ) - 1 + α₀)
        let t₁ : ℝ := if a 1 = 0 then 0 else (a 1 : ℝ) * α₁ / ((a 1 : ℝ) - 1 + α₁)
        κ 1 * (((a 0 + a 1 : ℕ) : ℝ) - 1 + α₁) *
          (hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1) /
            hypergeoF α₀ α₁ (κ 0 / κ 1) (a 0 + a 1 - 1)) * (t₀ + t₁) := by
  by_cases hn : a 0 + a 1 = 0
  · have ha0 : a 0 = 0 := by omega
    have ha1 : a 1 = 0 := by omega
    simp [twoDimLm_def, ha0, ha1]
  · simp only [hn, ↓reduceIte]
    have hα₀ : 0 < tkAlpha κ lam δ 0 := tkAlpha_pos hδ hκ hlam 0
    have hα₁ : 0 < tkAlpha κ lam δ 1 := tkAlpha_pos hδ hκ hlam 1
    have hL : 0 < lam 0 + lam 1 := add_pos (hlam 0) (hlam 1)
    have hkα0 : κ 0 * tkAlpha κ lam δ 0 = δ * lam 0 / (lam 0 + lam 1) := by
      rw [tkAlpha_apply, fin2_sum_real]
      field_simp [(hκ 0).ne', hL.ne']
    have hkα1 : κ 1 * tkAlpha κ lam δ 1 = δ * lam 1 / (lam 0 + lam 1) := by
      rw [tkAlpha_apply, fin2_sum_real]
      field_simp [(hκ 1).ne', hL.ne']
    rw [twoDimLm_def, add_div]
    have hterm0 : (if 1 ≤ a 0 then
          (((a 0 + a 1 : ℕ) : ℝ) * δ * lam 0 / (lam 0 + lam 1)) *
            tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 0)
        else 0) / tkLevelPMF κ lam δ (a 0 + a 1) a =
        κ 1 * (((a 0 + a 1 : ℕ) : ℝ) - 1 + tkAlpha κ lam δ 1) *
          (hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1) /
            hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 - 1)) *
          (if a 0 = 0 then (0 : ℝ) else
            (a 0 : ℝ) * tkAlpha κ lam δ 0 / ((a 0 : ℝ) - 1 + tkAlpha κ lam δ 0)) := by
      by_cases h0 : 1 ≤ a 0
      · have hne0 : a 0 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        rw [ite_eq_left h0, mul_div_assoc, tkLevelPMF_two_sub_zero_div hδ hκ hlam h0]
        have hn_ne : ((a 0 + a 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd_ne : (a 0 : ℝ) - 1 + tkAlpha κ lam δ 0 ≠ 0 := by
          have : (1 : ℝ) ≤ a 0 := by exact_mod_cast h0
          linarith
        have hlam0_eq : δ * lam 0 / (lam 0 + lam 1) = κ 0 * tkAlpha κ lam δ 0 := hkα0.symm
        rw [show ((a 0 + a 1 : ℕ) : ℝ) * δ * lam 0 / (lam 0 + lam 1) =
          ((a 0 + a 1 : ℕ) : ℝ) * (δ * lam 0 / (lam 0 + lam 1)) by ring, hlam0_eq]
        field_simp [hn_ne, hd_ne, (hκ 0).ne']
      · have ha0 : a 0 = 0 := by omega
        simp [ha0]
    have hterm1 : (if 1 ≤ a 1 then
          (((a 0 + a 1 : ℕ) : ℝ) * δ * lam 1 / (lam 0 + lam 1)) *
            tkLevelPMF κ lam δ (a 0 + a 1 - 1) (a - unitVec 1)
        else 0) / tkLevelPMF κ lam δ (a 0 + a 1) a =
        κ 1 * (((a 0 + a 1 : ℕ) : ℝ) - 1 + tkAlpha κ lam δ 1) *
          (hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1) /
            hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 - 1)) *
          (if a 1 = 0 then (0 : ℝ) else
            (a 1 : ℝ) * tkAlpha κ lam δ 1 / ((a 1 : ℝ) - 1 + tkAlpha κ lam δ 1)) := by
      by_cases h1 : 1 ≤ a 1
      · have hne1 : a 1 ≠ 0 := by omega
        simp only [hne1, ↓reduceIte]
        rw [ite_eq_left h1, mul_div_assoc, tkLevelPMF_two_sub_one_div hδ hκ hlam h1]
        have hn_ne : ((a 0 + a 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd_ne : (a 1 : ℝ) - 1 + tkAlpha κ lam δ 1 ≠ 0 := by
          have : (1 : ℝ) ≤ a 1 := by exact_mod_cast h1
          linarith
        have hlam1_eq : δ * lam 1 / (lam 0 + lam 1) = κ 1 * tkAlpha κ lam δ 1 := hkα1.symm
        rw [show ((a 0 + a 1 : ℕ) : ℝ) * δ * lam 1 / (lam 0 + lam 1) =
          ((a 0 + a 1 : ℕ) : ℝ) * (δ * lam 1 / (lam 0 + lam 1)) by ring, hlam1_eq]
        field_simp [hn_ne, hd_ne]
      · have ha1 : a 1 = 0 := by omega
        simp [ha1]
    rw [hterm0, hterm1]
    ring

/-- Normalized same-level incoming autocatalytic ratio $L_n(a) / \tilde{\pi}_n(a)$ (valid for
general $\lambda_0, \lambda_1 > 0$). -/
theorem twoDimL0_div_tkLevelPMF {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin 2 → ℕ) :
    twoDimL0 κ lam δ a / tkLevelPMF κ lam δ (a 0 + a 1) a =
      let α₀ := tkAlpha κ lam δ 0
      let α₁ := tkAlpha κ lam δ 1
      let t₀ : ℝ := if a 0 = 0 then 0 else (a 0 : ℝ) * α₀ / ((a 0 : ℝ) - 1 + α₀)
      let t₁ : ℝ := if a 1 = 0 then 0 else (a 1 : ℝ) * α₁ / ((a 1 : ℝ) - 1 + α₁)
      (κ 0 + κ 1) * (a 0 : ℝ) * (a 1 : ℝ) + ((a 0 + a 1 : ℕ) : ℝ) * δ -
        κ 1 * (((a 0 + a 1 : ℕ) : ℝ) - 1 + α₁) * (t₀ + t₁) +
        κ 1 * (t₀ + t₁) * ((a 0 : ℝ) * (1 - κ 0 / κ 1) - (κ 0 / κ 1) * α₀) +
        κ 1 * t₀ * (κ 0 / κ 1 - 1) := by
  let α₀ := tkAlpha κ lam δ 0
  let α₁ := tkAlpha κ lam δ 1
  let z := κ 0 / κ 1
  let t₀ : ℝ := if a 0 = 0 then 0 else (a 0 : ℝ) * α₀ / ((a 0 : ℝ) - 1 + α₀)
  let t₁ : ℝ := if a 1 = 0 then 0 else (a 1 : ℝ) * α₁ / ((a 1 : ℝ) - 1 + α₁)
  have hα₀ : 0 < α₀ := tkAlpha_pos hδ hκ hlam 0
  have hα₁ : 0 < α₁ := tkAlpha_pos hδ hκ hlam 1
  have hsumα : κ 0 * α₀ + κ 1 * α₁ = δ := by
    have hL : ∑ j : Fin 2, lam j ≠ 0 := by
      rw [fin2_sum_real]
      exact (add_pos (hlam 0) (hlam 1)).ne'
    have hs := sum_mul_tkAlpha (fun i ↦ (hκ i).ne') hL δ
    rw [Fin.sum_univ_two] at hs
    exact hs
  have hterm1 : (if 1 ≤ a 1 then
        κ 1 * ((a 0 : ℝ) + 1) * ((a 1 : ℝ) - 1) *
          tkLevelPMF κ lam δ (a 0 + a 1) (a + unitVec 0 - unitVec 1)
      else 0) / tkLevelPMF κ lam δ (a 0 + a 1) a =
      κ 0 * ((a 0 : ℝ) + α₀) * (a 1 : ℝ) - κ 0 * ((a 0 : ℝ) + α₀) * t₁ := by
    by_cases h1 : 1 ≤ a 1
    · have hne1 : a 1 ≠ 0 := by omega
      rw [ite_eq_left h1, mul_div_assoc, tkLevelPMF_two_add_zero_sub_one_div hδ hκ hlam h1]
      have ha01_ne : (a 0 : ℝ) + 1 ≠ 0 := by positivity
      have hd1_ne : (a 1 : ℝ) - 1 + α₁ ≠ 0 := by
        have : (1 : ℝ) ≤ a 1 := by exact_mod_cast h1
        linarith
      dsimp only [α₀, α₁, t₁] at *
      simp only [hne1, ↓reduceIte]
      field_simp [ha01_ne, hd1_ne, (hκ 1).ne']
      ring
    · have ha1 : a 1 = 0 := by omega
      simp [ha1, t₁]
  have hterm2 : (if 1 ≤ a 0 then
        κ 0 * ((a 0 : ℝ) - 1) * ((a 1 : ℝ) + 1) *
          tkLevelPMF κ lam δ (a 0 + a 1) (a - unitVec 0 + unitVec 1)
      else 0) / tkLevelPMF κ lam δ (a 0 + a 1) a =
      κ 1 * ((a 1 : ℝ) + α₁) * (a 0 : ℝ) - κ 1 * ((a 1 : ℝ) + α₁) * t₀ := by
    by_cases h0 : 1 ≤ a 0
    · have hne0 : a 0 ≠ 0 := by omega
      rw [ite_eq_left h0, mul_div_assoc, tkLevelPMF_two_sub_zero_add_one_div hδ hκ hlam h0]
      have ha11_ne : (a 1 : ℝ) + 1 ≠ 0 := by positivity
      have hd0_ne : (a 0 : ℝ) - 1 + α₀ ≠ 0 := by
        have : (1 : ℝ) ≤ a 0 := by exact_mod_cast h0
        linarith
      dsimp only [α₀, α₁, t₀] at *
      simp only [hne0, ↓reduceIte]
      field_simp [ha11_ne, hd0_ne, (hκ 0).ne']
      ring
    · have ha0 : a 0 = 0 := by omega
      simp [ha0, t₀]
  have ht0_mul : ((a 0 : ℝ) - 1 + α₀) * t₀ = (a 0 : ℝ) * α₀ := by
    by_cases h0 : 1 ≤ a 0
    · have hne0 : a 0 ≠ 0 := by omega
      have hd0_ne : (a 0 : ℝ) - 1 + α₀ ≠ 0 := by
        have : (1 : ℝ) ≤ a 0 := by exact_mod_cast h0
        linarith
      dsimp only [t₀]
      simp only [hne0, ↓reduceIte]
      exact mul_div_cancel₀ _ hd0_ne
    · have ha0 : a 0 = 0 := by omega
      simp [ha0, t₀]
  have ht1_mul : ((a 1 : ℝ) - 1 + α₁) * t₁ = (a 1 : ℝ) * α₁ := by
    by_cases h1 : 1 ≤ a 1
    · have hne1 : a 1 ≠ 0 := by omega
      have hd1_ne : (a 1 : ℝ) - 1 + α₁ ≠ 0 := by
        have : (1 : ℝ) ≤ a 1 := by exact_mod_cast h1
        linarith
      dsimp only [t₁]
      simp only [hne1, ↓reduceIte]
      exact mul_div_cancel₀ _ hd1_ne
    · have ha1 : a 1 = 0 := by omega
      simp [ha1, t₁]
  have hz_mul : κ 1 * z = κ 0 := mul_div_cancel₀ _ (hκ 1).ne'
  have halg : ∀ T₀ T₁ Z : ℝ,
      ((a 0 : ℝ) - 1 + α₀) * T₀ = (a 0 : ℝ) * α₀ →
      ((a 1 : ℝ) - 1 + α₁) * T₁ = (a 1 : ℝ) * α₁ →
      κ 1 * Z = κ 0 →
      κ 0 * ((a 0 : ℝ) + α₀) * (a 1 : ℝ) - κ 0 * ((a 0 : ℝ) + α₀) * T₁ +
          (κ 1 * ((a 1 : ℝ) + α₁) * (a 0 : ℝ) - κ 1 * ((a 1 : ℝ) + α₁) * T₀) =
        (κ 0 + κ 1) * (a 0 : ℝ) * (a 1 : ℝ) + ((a 0 : ℝ) + (a 1 : ℝ)) * δ -
          κ 1 * (((a 0 : ℝ) + (a 1 : ℝ)) - 1 + α₁) * (T₀ + T₁) +
          κ 1 * (T₀ + T₁) * ((a 0 : ℝ) * (1 - Z) - Z * α₀) + κ 1 * T₀ * (Z - 1) :=
    fun T₀ T₁ Z hT0 hT1 hZ ↦ by
      linear_combination ((a 0 : ℝ) + (a 1 : ℝ)) * hsumα + κ 0 * hT0 + κ 1 * hT1 +
        (((a 0 : ℝ) - 1 + α₀) * T₀ + ((a 0 : ℝ) + α₀) * T₁) * hZ
  rw [twoDimL0_def, add_div, hterm1, hterm2]
  change κ 0 * ((a 0 : ℝ) + α₀) * (a 1 : ℝ) - κ 0 * ((a 0 : ℝ) + α₀) * t₁ +
      (κ 1 * ((a 1 : ℝ) + α₁) * (a 0 : ℝ) - κ 1 * ((a 1 : ℝ) + α₁) * t₀) =
    (κ 0 + κ 1) * (a 0 : ℝ) * (a 1 : ℝ) + ((a 0 + a 1 : ℕ) : ℝ) * δ -
      κ 1 * (((a 0 + a 1 : ℕ) : ℝ) - 1 + α₁) * (t₀ + t₁) +
      κ 1 * (t₀ + t₁) * ((a 0 : ℝ) * (1 - z) - z * α₀) + κ 1 * t₀ * (z - 1)
  push_cast
  exact halg t₀ t₁ z ht0_mul ht1_mul hz_mul

/-- Normalized upper-level incoming outflow ratio $L_{n+1}(a) / \tilde{\pi}_n(a)$ (valid for
general $\lambda_0, \lambda_1 > 0$). -/
theorem twoDimLp_div_tkLevelPMF {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin 2 → ℕ) :
    twoDimLp κ lam δ a / tkLevelPMF κ lam δ (a 0 + a 1) a =
      (lam 0 + lam 1) *
          (hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1) /
            hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 + 1)) +
        ((lam 0 + lam 1) / (((a 0 + a 1 : ℕ) : ℝ) + tkAlpha κ lam δ 1)) *
          (hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1) /
            hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 + 1)) *
          ((a 0 : ℝ) * (κ 0 / κ 1 - 1) + (κ 0 / κ 1) * tkAlpha κ lam δ 0) := by
  have hα₁ : 0 < tkAlpha κ lam δ 1 := tkAlpha_pos hδ hκ hlam 1
  have hn1_ne : ((a 0 + a 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have ha01_ne : (a 0 : ℝ) + 1 ≠ 0 := by positivity
  have ha11_ne : (a 1 : ℝ) + 1 ≠ 0 := by positivity
  have hnα_ne : ((a 0 + a 1 : ℕ) : ℝ) + tkAlpha κ lam δ 1 ≠ 0 := by positivity
  rw [twoDimLp_def, add_div, mul_div_assoc, mul_div_assoc,
    tkLevelPMF_two_add_zero_div hδ hκ hlam a, tkLevelPMF_two_add_one_div hδ hκ hlam a]
  field_simp [hn1_ne, ha01_ne, ha11_ne, hnα_ne, (hκ 1).ne']
  push_cast
  ring

end ResidualGroupingAndRatios

/-! ### 3. Repaired Hypergeometric Residual Identity, Symmetric Cancellation, and Witnesses -/

section HypergeometricBalance

/-- Exact hypergeometric formula for the $d = 2$ global-balance residual $\mathcal{B}^*(a)$
(valid for general positive inflow rates $\lambda_0, \lambda_1 > 0$). -/
theorem tkBalanceResidual_two_eq_hypergeoF {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin 2 → ℕ) :
    tkBalanceResidual κ lam δ a =
      let n : ℕ := a 0 + a 1
      let α₀ := tkAlpha κ lam δ 0
      let α₁ := tkAlpha κ lam δ 1
      let z := κ 0 / κ 1
      let t₀ : ℝ := if a 0 = 0 then 0 else (a 0 : ℝ) * α₀ / ((a 0 : ℝ) - 1 + α₀)
      let t₁ : ℝ := if a 1 = 0 then 0 else (a 1 : ℝ) * α₁ / ((a 1 : ℝ) - 1 + α₁)
      let tsum : ℝ := t₀ + t₁
      (lam 0 + lam 1) *
          (hypergeoF α₀ α₁ z n / hypergeoF α₀ α₁ z (n + 1) - 1) +
        (if n = 0 then (0 : ℝ) else
          κ 1 * ((n : ℝ) - 1 + α₁) * tsum *
            (hypergeoF α₀ α₁ z n / hypergeoF α₀ α₁ z (n - 1) - 1)) +
        κ 1 * tsum * ((a 0 : ℝ) * (1 - z) - z * α₀) +
        κ 1 * t₀ * (z - 1) +
        ((lam 0 + lam 1) / ((n : ℝ) + α₁)) *
          (hypergeoF α₀ α₁ z n / hypergeoF α₀ α₁ z (n + 1)) *
          ((a 0 : ℝ) * (z - 1) + z * α₀) := by
  rw [tkBalanceResidual_two_eq_grouped hδ hκ hlam a]
  have hsub : (1 / tkLevelPMF κ lam δ (a 0 + a 1) a) *
      (twoDimLm κ lam δ a + twoDimL0 κ lam δ a + twoDimLp κ lam δ a - twoDimR κ lam δ a) =
    twoDimLm κ lam δ a / tkLevelPMF κ lam δ (a 0 + a 1) a +
      twoDimL0 κ lam δ a / tkLevelPMF κ lam δ (a 0 + a 1) a +
      twoDimLp κ lam δ a / tkLevelPMF κ lam δ (a 0 + a 1) a -
      twoDimR κ lam δ a / tkLevelPMF κ lam δ (a 0 + a 1) a := by ring
  have hR : twoDimR κ lam δ a / tkLevelPMF κ lam δ (a 0 + a 1) a =
      lam 0 + lam 1 + ((a 0 + a 1 : ℕ) : ℝ) * δ + (κ 0 + κ 1) * (a 0 : ℝ) * (a 1 : ℝ) := by
    have hpi_ne := (tkLevelPMF_pos (by decide : 0 < 2) hδ hκ hlam (fin2_sum a)).ne'
    rw [twoDimR_def, mul_div_cancel_right₀ _ hpi_ne]
  rw [hsub, twoDimLm_div_tkLevelPMF hδ hκ hlam a, twoDimL0_div_tkLevelPMF hδ hκ hlam a,
    twoDimLp_div_tkLevelPMF hδ hκ hlam a, hR]
  dsimp only
  by_cases hn : a 0 + a 1 = 0
  · have ha0 : a 0 = 0 := by omega
    have ha1 : a 1 = 0 := by omega
    simp only [ha0, ha1, ↓reduceIte, add_zero, zero_add]
    ring
  · simp only [hn, ↓reduceIte]
    ring

/-- Printed hypergeometric residual expression from the source display for $\mathcal{B}^*(a)$
(with overall sign inversion and $(\kappa_0/\kappa_1)\alpha_0$ replaced by $\alpha_1$). -/
noncomputable def printedDBResidual (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) : ℝ :=
  let n : ℕ := a 0 + a 1
  let α₁ := tkAlpha κ lam δ 0
  let α₂ := tkAlpha κ lam δ 1
  let z := κ 0 / κ 1
  let tsum := (a 0 : ℝ) * α₁ / ((a 0 : ℝ) - 1 + α₁) +
    (a 1 : ℝ) * α₂ / ((a 1 : ℝ) - 1 + α₂)
  (lam 0 + lam 1) *
      (1 - ordinaryHypergeometric (-(n : ℝ)) α₁ (1 - α₂ - (n : ℝ)) z /
        ordinaryHypergeometric (-1 - (n : ℝ)) α₁ (-α₂ - (n : ℝ)) z) -
    κ 1 * ((n : ℝ) - 1 + α₂) * tsum *
      (ordinaryHypergeometric (-(n : ℝ)) α₁ (1 - α₂ - (n : ℝ)) z /
        ordinaryHypergeometric (1 - (n : ℝ)) α₁ (2 - α₂ - (n : ℝ)) z - 1) -
    κ 1 * tsum * ((a 0 : ℝ) * (1 - z) - α₂) -
    κ 1 * ((a 0 : ℝ) * α₁ / ((a 0 : ℝ) - 1 + α₁)) * (z - 1) -
    ((lam 0 + lam 1) / ((n : ℝ) + α₂)) *
      (ordinaryHypergeometric (-(n : ℝ)) α₁ (1 - α₂ - (n : ℝ)) z /
        ordinaryHypergeometric (-1 - (n : ℝ)) α₁ (-α₂ - (n : ℝ)) z) *
      ((a 0 : ℝ) * (z - 1) + α₂)

/-- Definitional expansion of `printedDBResidual`. -/
lemma printedDBResidual_def (κ lam : Fin 2 → ℝ) (δ : ℝ) (a : Fin 2 → ℕ) :
    printedDBResidual κ lam δ a =
      let n : ℕ := a 0 + a 1
      let α₁ := tkAlpha κ lam δ 0
      let α₂ := tkAlpha κ lam δ 1
      let z := κ 0 / κ 1
      let tsum := (a 0 : ℝ) * α₁ / ((a 0 : ℝ) - 1 + α₁) +
        (a 1 : ℝ) * α₂ / ((a 1 : ℝ) - 1 + α₂)
      (lam 0 + lam 1) *
          (1 - ordinaryHypergeometric (-(n : ℝ)) α₁ (1 - α₂ - (n : ℝ)) z /
            ordinaryHypergeometric (-1 - (n : ℝ)) α₁ (-α₂ - (n : ℝ)) z) -
        κ 1 * ((n : ℝ) - 1 + α₂) * tsum *
          (ordinaryHypergeometric (-(n : ℝ)) α₁ (1 - α₂ - (n : ℝ)) z /
            ordinaryHypergeometric (1 - (n : ℝ)) α₁ (2 - α₂ - (n : ℝ)) z - 1) -
        κ 1 * tsum * ((a 0 : ℝ) * (1 - z) - α₂) -
        κ 1 * ((a 0 : ℝ) * α₁ / ((a 0 : ℝ) - 1 + α₁)) * (z - 1) -
        ((lam 0 + lam 1) / ((n : ℝ) + α₂)) *
          (ordinaryHypergeometric (-(n : ℝ)) α₁ (1 - α₂ - (n : ℝ)) z /
            ordinaryHypergeometric (-1 - (n : ℝ)) α₁ (-α₂ - (n : ℝ)) z) *
          ((a 0 : ℝ) * (z - 1) + α₂) := rfl

/-- When $\lambda_0 = \lambda_1$ (under the non-degeneracy conditions $1 \le a_0 + a_1$ and
$a_i = 0 \implies \alpha_i \neq 1$ ensuring terminating series and nonzero denominators in the
printed formula), `printedDBResidual` equals the negated residual $-\mathcal{B}^*(a)$. -/
theorem printedDBResidual_eq_neg_of_lam_eq {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (hlam_eq : lam 0 = lam 1) {a : Fin 2 → ℕ}
    (hn : 1 ≤ a 0 + a 1) (ha0 : a 0 = 0 → tkAlpha κ lam δ 0 ≠ 1)
    (ha1 : a 1 = 0 → tkAlpha κ lam δ 1 ≠ 1) :
    printedDBResidual κ lam δ a = -tkBalanceResidual κ lam δ a := by
  have hL : 0 < lam 0 + lam 1 := add_pos (hlam 0) (hlam 1)
  have hzα : (κ 0 / κ 1) * tkAlpha κ lam δ 0 = tkAlpha κ lam δ 1 := by
    rw [tkAlpha_apply, tkAlpha_apply, fin2_sum_real, hlam_eq]
    field_simp [(hκ 0).ne', (hκ 1).ne', hL.ne']
  have hF0 : ordinaryHypergeometric (-((a 0 + a 1 : ℕ) : ℝ)) (tkAlpha κ lam δ 0)
      (1 - tkAlpha κ lam δ 1 - ((a 0 + a 1 : ℕ) : ℝ)) (κ 0 / κ 1) =
      hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1) := rfl
  have hFp : ordinaryHypergeometric (-1 - ((a 0 + a 1 : ℕ) : ℝ)) (tkAlpha κ lam δ 0)
      (-tkAlpha κ lam δ 1 - ((a 0 + a 1 : ℕ) : ℝ)) (κ 0 / κ 1) =
      hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 + 1) := by
    rw [hypergeoF_def]
    congr 1 <;> push_cast <;> ring
  have hFm : ordinaryHypergeometric (1 - ((a 0 + a 1 : ℕ) : ℝ)) (tkAlpha κ lam δ 0)
      (2 - tkAlpha κ lam δ 1 - ((a 0 + a 1 : ℕ) : ℝ)) (κ 0 / κ 1) =
      hypergeoF (tkAlpha κ lam δ 0) (tkAlpha κ lam δ 1) (κ 0 / κ 1) (a 0 + a 1 - 1) := by
    rw [hypergeoF_def, Nat.cast_sub hn]
    congr 1 <;> push_cast <;> ring
  have ht0 : (if a 0 = 0 then (0 : ℝ) else
      (a 0 : ℝ) * tkAlpha κ lam δ 0 / ((a 0 : ℝ) - 1 + tkAlpha κ lam δ 0)) =
      (a 0 : ℝ) * tkAlpha κ lam δ 0 / ((a 0 : ℝ) - 1 + tkAlpha κ lam δ 0) := by
    by_cases h0 : a 0 = 0
    · have hne : ((0 : ℕ) : ℝ) - 1 + tkAlpha κ lam δ 0 ≠ 0 := by
        rw [Nat.cast_zero, zero_sub]
        intro heq
        exact ha0 h0 (by linarith)
      simp only [h0, ↓reduceIte]
      exact eq_div_of_mul_eq hne (by simp)
    · simp [h0]
  have ht1 : (if a 1 = 0 then (0 : ℝ) else
      (a 1 : ℝ) * tkAlpha κ lam δ 1 / ((a 1 : ℝ) - 1 + tkAlpha κ lam δ 1)) =
      (a 1 : ℝ) * tkAlpha κ lam δ 1 / ((a 1 : ℝ) - 1 + tkAlpha κ lam δ 1) := by
    by_cases h1 : a 1 = 0
    · have hne : ((0 : ℕ) : ℝ) - 1 + tkAlpha κ lam δ 1 ≠ 0 := by
        rw [Nat.cast_zero, zero_sub]
        intro heq
        exact ha1 h1 (by linarith)
      simp only [h1, ↓reduceIte]
      exact eq_div_of_mul_eq hne (by simp)
    · simp [h1]
  have hn0 : a 0 + a 1 ≠ 0 := by omega
  rw [printedDBResidual_def, tkBalanceResidual_two_eq_hypergeoF hδ hκ hlam a]
  dsimp only
  simp only [hn0, ↓reduceIte]
  rw [hF0, hFp, hFm, hzα, ht0, ht1]
  ring

/-- Symmetric detailed balance: when $\kappa_0 = \kappa_1$, the $d = 2$ global-balance residual
vanishes identically by Chu–Vandermonde evaluation (`hypergeoF_one`). -/
theorem tkBalanceResidual_two_eq_zero_of_symm {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (hκ_eq : κ 0 = κ 1)
    (a : Fin 2 → ℕ) :
    tkBalanceResidual κ lam δ a = 0 := by
  by_cases hn : 1 ≤ a 0 + a 1
  · let α₁ := tkAlpha κ lam δ 0
    let α₂ := tkAlpha κ lam δ 1
    have hα₁ : 0 < α₁ := tkAlpha_pos hδ hκ hlam 0
    have hα₂ : 0 < α₂ := tkAlpha_pos hδ hκ hlam 1
    have hz : κ 0 / κ 1 = 1 := by rw [hκ_eq, div_self (hκ 1).ne']
    have hFp_ratio : hypergeoF α₁ α₂ 1 (a 0 + a 1) / hypergeoF α₁ α₂ 1 (a 0 + a 1 + 1) =
        (((a 0 + a 1 : ℕ) : ℝ) + α₂) / (((a 0 + a 1 : ℕ) : ℝ) + α₁ + α₂) := by
      rw [hypergeoF_one hα₁ hα₂ (a 0 + a 1), hypergeoF_one hα₁ hα₂ (a 0 + a 1 + 1)]
      have hpos1 : 0 < ((a 0 + a 1 : ℕ) : ℝ) + α₁ + α₂ := by positivity
      have hpos2 : 0 < ((a 0 + a 1 : ℕ) : ℝ) + α₂ := by positivity
      have hΓ1 : Real.Gamma (((a 0 + a 1 + 1 : ℕ) : ℝ) + α₁ + α₂) =
          (((a 0 + a 1 : ℕ) : ℝ) + α₁ + α₂) *
            Real.Gamma (((a 0 + a 1 : ℕ) : ℝ) + α₁ + α₂) := by
        rw [show ((a 0 + a 1 + 1 : ℕ) : ℝ) + α₁ + α₂ =
          (((a 0 + a 1 : ℕ) : ℝ) + α₁ + α₂) + 1 by push_cast; ring,
          Real.Gamma_add_one hpos1.ne']
      have hΓ2 : Real.Gamma (((a 0 + a 1 + 1 : ℕ) : ℝ) + α₂) =
          (((a 0 + a 1 : ℕ) : ℝ) + α₂) * Real.Gamma (((a 0 + a 1 : ℕ) : ℝ) + α₂) := by
        rw [show ((a 0 + a 1 + 1 : ℕ) : ℝ) + α₂ =
          (((a 0 + a 1 : ℕ) : ℝ) + α₂) + 1 by push_cast; ring,
          Real.Gamma_add_one hpos2.ne']
      rw [hΓ1, hΓ2]
      field_simp [(Real.Gamma_pos_of_pos hα₂).ne',
        (Real.Gamma_pos_of_pos (add_pos hα₁ hα₂)).ne',
        (Real.Gamma_pos_of_pos hpos1).ne', (Real.Gamma_pos_of_pos hpos2).ne']
    have hFm_ratio : hypergeoF α₁ α₂ 1 (a 0 + a 1) / hypergeoF α₁ α₂ 1 (a 0 + a 1 - 1) =
        (((a 0 + a 1 : ℕ) : ℝ) - 1 + α₁ + α₂) / (((a 0 + a 1 : ℕ) : ℝ) - 1 + α₂) := by
      rw [hypergeoF_one hα₁ hα₂ (a 0 + a 1), hypergeoF_one hα₁ hα₂ (a 0 + a 1 - 1)]
      have hpos1 : 0 < ((a 0 + a 1 - 1 : ℕ) : ℝ) + α₁ + α₂ := by positivity
      have hpos2 : 0 < ((a 0 + a 1 - 1 : ℕ) : ℝ) + α₂ := by positivity
      have hΓ1 : Real.Gamma (((a 0 + a 1 : ℕ) : ℝ) + α₁ + α₂) =
          (((a 0 + a 1 : ℕ) : ℝ) - 1 + α₁ + α₂) *
            Real.Gamma (((a 0 + a 1 - 1 : ℕ) : ℝ) + α₁ + α₂) := by
        rw [show ((a 0 + a 1 : ℕ) : ℝ) + α₁ + α₂ =
          (((a 0 + a 1 - 1 : ℕ) : ℝ) + α₁ + α₂) + 1 by rw [Nat.cast_sub hn]; push_cast; ring,
          Real.Gamma_add_one hpos1.ne', Nat.cast_sub hn]
        push_cast; ring
      have hΓ2 : Real.Gamma (((a 0 + a 1 : ℕ) : ℝ) + α₂) =
          (((a 0 + a 1 : ℕ) : ℝ) - 1 + α₂) *
            Real.Gamma (((a 0 + a 1 - 1 : ℕ) : ℝ) + α₂) := by
        rw [show ((a 0 + a 1 : ℕ) : ℝ) + α₂ =
          (((a 0 + a 1 - 1 : ℕ) : ℝ) + α₂) + 1 by rw [Nat.cast_sub hn]; push_cast; ring,
          Real.Gamma_add_one hpos2.ne', Nat.cast_sub hn]
        push_cast; ring
      rw [hΓ1, hΓ2]
      field_simp [(Real.Gamma_pos_of_pos hα₂).ne',
        (Real.Gamma_pos_of_pos (add_pos hα₁ hα₂)).ne',
        (Real.Gamma_pos_of_pos hpos1).ne', (Real.Gamma_pos_of_pos hpos2).ne']
    have hn0 : a 0 + a 1 ≠ 0 := by omega
    have hsum_ne : ((a 0 + a 1 : ℕ) : ℝ) + α₁ + α₂ ≠ 0 := by positivity
    have hden_ne : ((a 0 + a 1 : ℕ) : ℝ) + α₂ ≠ 0 := by positivity
    have hm_ne : ((a 0 + a 1 : ℕ) : ℝ) - 1 + α₂ ≠ 0 := by
      have : (1 : ℝ) ≤ ((a 0 + a 1 : ℕ) : ℝ) := by exact_mod_cast hn
      linarith
    rw [tkBalanceResidual_two_eq_hypergeoF hδ hκ hlam a]
    dsimp only
    simp only [hn0, ↓reduceIte, hz]
    dsimp only [α₁, α₂] at hFp_ratio hFm_ratio hsum_ne hden_ne hm_ne
    rw [hFp_ratio, hFm_ratio]
    field_simp [hsum_ne, hden_ne, hm_ne]
    ring
  · have ha0 : a 0 = 0 := by omega
    have ha1 : a 1 = 0 := by omega
    have ha_zero : a = 0 := by ext k; fin_cases k <;> simp [ha0, ha1]
    rw [ha_zero]
    exact tkBalanceResidual_two_zero hδ hκ hlam

/-! #### Non-vacuity witnesses -/

/-- Non-vacuity witness showing `hypergeoF_pos` holds outside $|z| < 1$ (specifically at $z = 2$)
and evaluating `hypergeoF` at the asymmetric benchmark parameters. -/
theorem hypergeoF_pos_witness :
    0 < hypergeoF (1 / 2) (1 / 4) 2 2 ∧
      hypergeoF (1 / 2) (1 / 4) (1 / 2) 1 = 2 ∧
      hypergeoF (1 / 2) (1 / 4) (1 / 2) 2 = 2 := by
  have hpos : 0 < hypergeoF (1 / 2) (1 / 4) 2 2 :=
    hypergeoF_pos (by norm_num) (by norm_num) (by norm_num) 2
  have hpoch2 : ∀ x : ℝ, (ascPochhammer ℝ 2).eval x = x * (x + 1) := by
    intro x
    rw [ascPochhammer_succ_right]
    simp
  have h1 : hypergeoF (1 / 2) (1 / 4) (1 / 2) 1 = 2 := by
    rw [hypergeoF_eq_sum_choose, sum_range_succ, sum_range_one]
    simp
    norm_num
  have h2 : hypergeoF (1 / 2) (1 / 4) (1 / 2) 2 = 2 := by
    rw [hypergeoF_eq_sum_choose, sum_range_succ, sum_range_succ, sum_range_one]
    simp [hpoch2]
    norm_num
  exact ⟨hpos, h1, h2⟩

/-- Cross-check at $\kappa = (1, 2), \lambda = (1, 1), \delta = 1, a = (1, 0)$ verifying that
`tkBalanceResidual_two_eq_hypergeoF` yields $-2/5$ (matching `tkApproxPi_asymmetric_witness`) and
`printedDBResidual` yields $+2/5$. -/
theorem tkBalanceResidual_two_asymmetric_witness :
    tkBalanceResidual ![1, 2] ![1, 1] 1 ![1, 0] = -2 / 5 ∧
      printedDBResidual ![1, 2] ![1, 1] 1 ![1, 0] = 2 / 5 := by
  have hδ : (0 : ℝ) < 1 := by norm_num
  have hκ : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hlam : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hα0 : tkAlpha ![1, 2] ![1, 1] 1 0 = 1 / 2 := by
    rw [tkAlpha_apply, Fin.sum_univ_two]; norm_num
  have hα1 : tkAlpha ![1, 2] ![1, 1] 1 1 = 1 / 4 := by
    rw [tkAlpha_apply, Fin.sum_univ_two]; norm_num
  have hres : tkBalanceResidual ![1, 2] ![1, 1] 1 ![1, 0] = -2 / 5 := by
    rw [tkBalanceResidual_two_eq_hypergeoF hδ hκ hlam ![1, 0]]
    dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd, Nat.reduceSub,
      one_ne_zero, ↓reduceIte, Nat.cast_one, hα0, hα1]
    norm_num [hypergeoF_zero, hypergeoF_pos_witness.2.1, hypergeoF_pos_witness.2.2]
  have hpr : printedDBResidual ![1, 2] ![1, 1] 1 ![1, 0] = 2 / 5 := by
    have ha0 : (1 : ℕ) = 0 → tkAlpha ![1, 2] ![1, 1] 1 0 ≠ 1 := fun h ↦ by cases h
    have ha1 : (0 : ℕ) = 0 → tkAlpha ![1, 2] ![1, 1] 1 1 ≠ 1 := fun _ ↦ by
      rw [hα1]; norm_num
    rw [printedDBResidual_eq_neg_of_lam_eq hδ hκ hlam (by norm_num) (by decide) ha0 ha1, hres]
    norm_num
  exact ⟨hres, hpr⟩

end HypergeometricBalance

end Papers.arxiv_2311_17979

end
