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

public import Papers.arxiv_2311_17979.Scaling

/-!
# Source Discrepancy Witnesses and Joint Non-Vacuity

This module consolidates Lean-verified counterexamples on genuine carriers for the source
statement discrepancies documented in `README.md#formalization-notes` (with respect to
`CG_paper.tex`, `arXiv:2311.17979`), together with an end-to-end
joint intended-domain non-vacuity theorem exercising both the discrete bimodal DIT regime and the
large-volume unimodal ODE regime on the paper's actual asymmetric parameter values.

## Main declarations

* `Papers.arxiv_2311_17979.erratum_partition_dirichletMultinomial_general`: general-$d$,
  general-$n$ evaluation showing `Dirichlet-multinomial(n, α)` yields $n^n \kappa_0^n \neq
  \kappa_0^n$ ($n \ge 2$) for the neutral partition expectation.
* `Papers.arxiv_2311_17979.erratum_dbResidual_general_lam_witness`: general-$\lambda$ mismatch
  showing printed `\eqref{DBeqn}` gives $1 / 3 \neq 0$ at $\kappa = (1, 1)$, $\lambda = (1, 3)$,
  $\delta = 1$, $a = (1, 1)$.
* `Papers.arxiv_2311_17979.erratum_appendixA_ratios_witness`: concrete numerical verification of
  the denominator and index shifts in Appendix A (`CG_paper.tex`, lines 722, 724, 759, 764, 776).
* `Papers.arxiv_2311_17979.erratum_hypergeo_validity_witness`: concrete witness at $z = 2 > 1$
  and $\alpha_2 = 1 \in \mathbb{N}$ ($1 - \alpha_2 - n = -2$) confirming that the hypergeometric
  formulas hold without $|z| < 1$ or $\alpha_2 \notin \mathbb{N} - n$.
* `Papers.arxiv_2311_17979.erratum_printedBV_symm_and_asym_witness`: symmetric and asymmetric
  witnesses separating printed `\eqref{BV}` from both $+\mathcal{B}^*_V$ and $-\mathcal{B}^*_V$.
* `Papers.arxiv_2311_17979.erratum_small_D_hypergeo_ratio_and_ray_witness`: exact hypergeometric
  ratios $F_0 / F_1 = 1/2$, $F_1 / F_0 = 2$, $F_1 / F_2 \to 4/3 \neq 1$, together with ray
  breakdown of $\mathcal{B}^*_V = O(D)$ versus unconditional $O(D)$ decay of
  $\mathcal{A}^* \tilde{\Pi}_V$.
* `Papers.arxiv_2311_17979.erratum_mixed_regime_threshold_witness`: mixed-threshold witness at
  $D V = 3 > 2$ with $\alpha_0 > 1 > \alpha_1$ and monotone boundary-skewed conditional PMF.
* `Papers.arxiv_2311_17979.erratum_deterministicODE_scaling_witness`: volume-scaling contrast for
  the deterministic ODE fixed points at $D = 0.01$, $V = 2000$, $\kappa' = (1, 1.001)$ and
  $(1, 1.1)$.
* `Papers.arxiv_2311_17979.joint_intended_domain_nonvacuity`: simultaneous intended-domain
  witness linking the Markov generator/Moran law, bimodal DIT regime ($D = 0.01, V = 20$), and
  unimodal ODE regime ($D = 0.01, V = 2000$) at $\kappa' = (1, 1.1)$.

## Source correspondence

* `CG_paper.tex` Section 3 (lines 163–165, 234–237), Section 3.1 (lines 279, 290–297, 338–357),
  Section 3.2 (lines 405–408, 471–485), Appendix A (lines 718–759, 761–766, 768–798), and
  Appendix B (lines 818–832).
-/

@[expose] public section

noncomputable section

open Asymptotics Finset Filter MeasureTheory ProbabilityTheory Real
open scoped Nat Topology

namespace Papers.arxiv_2311_17979

/-! ### 1. Discrepancy Witnesses -/

section DiscrepancyWitnesses

/-- General-$d$, general-$n$ witness for the Section 3 partition-function discrepancy
(`CG_paper.tex` lines 163–165, 234–237): integrating $(\sum_i \kappa_0 \xi_i)^n$ against
`Dirichlet-multinomial(n, α)` yields $n^n \kappa_0^n$ (since $\sum_i \xi_i = n$), whereas
`partitionMoran α (fun _ ↦ κ₀) n = κ₀ ^ n`; for $n \ge 2$ and $\kappa_0 > 0$, these disagree. -/
theorem erratum_partition_dirichletMultinomial_general {d : ℕ} (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (n : ℕ) :
    ∫ ξ : Fin d → ℕ, (∑ i, κ₀ * (ξ i : ℝ)) ^ n
        ∂(@TauCeti.Probability.dirichletMultinomialMeasure (Fin d) _ ⟨⟨0, hd⟩⟩ n α) =
      (n : ℝ) ^ n * κ₀ ^ n ∧
    partitionMoran α (fun _ ↦ κ₀) n = κ₀ ^ n ∧
    (2 ≤ n → (n : ℝ) ^ n * κ₀ ^ n ≠ κ₀ ^ n) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let μ := @TauCeti.Probability.dirichletMultinomialMeasure (Fin d) _ ⟨⟨0, hd⟩⟩ n α
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure hα n
  have hint : ∫ ξ : Fin d → ℕ, (∑ i, κ₀ * (ξ i : ℝ)) ^ n ∂μ = (n : ℝ) ^ n * κ₀ ^ n := by
    rw [TauCeti.Probability.integral_dirichletMultinomialMeasure]
    have hprob := TauCeti.Probability.integral_dirichletMultinomialMeasure
      (fun _ : Fin d → ℕ ↦ (1 : ℝ)) (a := α) n
    simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at hprob
    refine (Finset.sum_congr
      (g := fun k ↦ μ.real {k} * ((n : ℝ) ^ n * κ₀ ^ n)) rfl fun k hk ↦ ?_).trans ?_
    · have hksum : ∑ i : Fin d, k i = n := (Finset.mem_piAntidiag.mp (by convert hk)).1
      rw [smul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum, hksum, mul_pow, mul_comm (κ₀ ^ n)]
    · rw [← Finset.sum_mul, ← hprob, one_mul]
  refine ⟨hint, partitionMoran_const hd hα κ₀ n, fun hn heq ↦ ?_⟩
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpow : (1 : ℝ) < (n : ℝ) ^ n := one_lt_pow₀ h1 (by omega)
  have hκn : 0 < κ₀ ^ n := pow_pos hκ₀ n
  nlinarith

/-- General-$\lambda$ discrepancy in `\eqref{DBeqn}` (`CG_paper.tex` lines 292–295 and Appendix A
lines 761–766, 768, 787): at $\kappa = (1, 1)$, $\lambda = (1, 3)$, $\delta = 1$, $a = (1, 1)$, the
true residual vanishes (`tkBalanceResidual = 0`), while `printedDBResidual = 1 / 3 ≠ 0`. -/
theorem erratum_dbResidual_general_lam_witness :
    let κ : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 2 → ℝ := ![1, 3]
    tkBalanceResidual κ lam 1 ![1, 1] = 0 ∧
      printedDBResidual κ lam 1 ![1, 1] = 1 / 3 ∧
      printedDBResidual κ lam 1 ![1, 1] ≠ tkBalanceResidual κ lam 1 ![1, 1] ∧
      printedDBResidual κ lam 1 ![1, 1] ≠ -tkBalanceResidual κ lam 1 ![1, 1] := by
  intro κ lam
  have hκ : ∀ i : Fin 2, 0 < κ i := Fin.forall_fin_two.mpr ⟨by norm_num [κ], by norm_num [κ]⟩
  have hlam : ∀ i : Fin 2, 0 < lam i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [lam], by norm_num [lam]⟩
  have hzero : tkBalanceResidual κ lam 1 ![1, 1] = 0 :=
    tkBalanceResidual_two_eq_zero_of_symm one_pos hκ hlam rfl ![1, 1]
  have hα0 : tkAlpha κ lam 1 0 = 1 / 4 := by
    rw [tkAlpha_apply, Fin.sum_univ_two]; norm_num [κ, lam]
  have hα1 : tkAlpha κ lam 1 1 = 3 / 4 := by
    rw [tkAlpha_apply, Fin.sum_univ_two]; norm_num [κ, lam]
  have hΓ0 : Real.Gamma (3 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hΓ1 : Real.Gamma (7 / 4 : ℝ) = 3 / 4 * Real.Gamma (3 / 4) := by
    rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hΓ2 : Real.Gamma (11 / 4 : ℝ) = 21 / 16 * Real.Gamma (3 / 4) := by
    rw [show (11 / 4 : ℝ) = 7 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hΓ1]; ring
  have hΓ3 : Real.Gamma (15 / 4 : ℝ) = 231 / 64 * Real.Gamma (3 / 4) := by
    rw [show (15 / 4 : ℝ) = 11 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hΓ2]; ring
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  have hG4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG3]; norm_num
  have hF1 : hypergeoF (1 / 4) (3 / 4) 1 1 = 4 / 3 := by
    rw [hypergeoF_one (by norm_num) (by norm_num) 1]
    norm_num [Real.Gamma_one, Real.Gamma_two, hΓ1]
    field_simp [hΓ0]
  have hF2 : hypergeoF (1 / 4) (3 / 4) 1 2 = 32 / 21 := by
    rw [hypergeoF_one (by norm_num) (by norm_num) 2]
    norm_num [Real.Gamma_one, hG3, hΓ2]
    field_simp [hΓ0]
    norm_num
  have hF3 : hypergeoF (1 / 4) (3 / 4) 1 3 = 128 / 77 := by
    rw [hypergeoF_one (by norm_num) (by norm_num) 3]
    norm_num [Real.Gamma_one, hG4, hΓ3]
    field_simp [hΓ0]
    norm_num
  have hpr : printedDBResidual κ lam 1 ![1, 1] = 1 / 3 := by
    rw [printedDBResidual_def]
    dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd, Nat.cast_one,
      Nat.cast_ofNat]
    rw [hα0, hα1]
    have h1' : ordinaryHypergeometric (1 - (2 : ℝ)) (1 / 4)
        (2 - 3 / 4 - (2 : ℝ)) (κ 0 / κ 1) = hypergeoF (1 / 4) (3 / 4) 1 1 := by
      rw [hypergeoF_def, show κ 0 / κ 1 = 1 by norm_num [κ]]
      congr 1 <;> push_cast <;> ring
    have h2' : ordinaryHypergeometric (-(2 : ℝ)) (1 / 4)
        (1 - 3 / 4 - (2 : ℝ)) (κ 0 / κ 1) = hypergeoF (1 / 4) (3 / 4) 1 2 := by
      rw [hypergeoF_def, show κ 0 / κ 1 = 1 by norm_num [κ]]
      congr 1
    have h3' : ordinaryHypergeometric (-1 - (2 : ℝ)) (1 / 4)
        (-(3 / 4) - (2 : ℝ)) (κ 0 / κ 1) = hypergeoF (1 / 4) (3 / 4) 1 3 := by
      rw [hypergeoF_def, show κ 0 / κ 1 = 1 by norm_num [κ]]
      congr 1 <;> push_cast <;> ring
    rw [h1', h2', h3', hF1, hF2, hF3]
    norm_num [κ, lam]
  exact ⟨hzero, hpr, by rw [hzero, hpr]; norm_num, by rw [hzero, hpr]; norm_num⟩

/-- Appendix A typographical witnesses at $\kappa = (1, 2)$, $\lambda = (1, 1)$, $\delta = 1$
(`CG_paper.tex` lines 722, 724, 759, 764, 776): denominator shift in the fourth PMF ratio (line
722), missing $+e_2$ in the sixth ratio (line 724), denominator slips (lines 759, 764), and
omitted $\kappa_2$ factor in $-\alpha_2$ (line 776). -/
theorem erratum_appendixA_ratios_witness :
    let κ : Fin 2 → ℝ := ![1, 2]
    let lam : Fin 2 → ℝ := ![1, 1]
    tkLevelPMF κ lam 1 2 (![1, 1] - unitVec 0 + unitVec 1) /
        tkLevelPMF κ lam 1 2 ![1, 1] = 5 / 2 ∧
      tkLevelPMF κ lam 1 2 (![1, 1] - unitVec 0 + unitVec 1) /
        tkLevelPMF κ lam 1 2 (![1, 1] + unitVec 0 - unitVec 1) = 5 / 3 ∧
      tkLevelPMF κ lam 1 2 ![1, 0] / tkLevelPMF κ lam 1 1 ![1, 0] = 0 ∧
      tkLevelPMF κ lam 1 2 (![1, 0] + unitVec 1) / tkLevelPMF κ lam 1 1 ![1, 0] = 2 / 5 ∧
      (1 : ℝ) * (κ 1 - κ 0) - tkAlpha κ lam 1 1 ≠
        (1 : ℝ) * (κ 1 - κ 0) - κ 1 * tkAlpha κ lam 1 1 ∧
      ((2 : ℝ) - 2 + tkAlpha κ lam 1 1 ≠ (2 : ℝ) - 1 + tkAlpha κ lam 1 1) ∧
      ((2 : ℝ) - 1 + tkAlpha κ lam 1 1 ≠ (2 : ℝ) - 1 + tkAlpha κ lam 1 0) := by
  intro κ lam
  have hκ : ∀ i : Fin 2, 0 < κ i := Fin.forall_fin_two.mpr ⟨by norm_num [κ], by norm_num [κ]⟩
  have hlam : ∀ i : Fin 2, 0 < lam i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [lam], by norm_num [lam]⟩
  have hα0 : tkAlpha κ lam 1 0 = 1 / 2 := by
    rw [tkAlpha_apply, Fin.sum_univ_two]; norm_num [κ, lam]
  have hα1 : tkAlpha κ lam 1 1 = 1 / 4 := by
    rw [tkAlpha_apply, Fin.sum_univ_two]; norm_num [κ, lam]
  have hz : κ 0 / κ 1 = 1 / 2 := by norm_num [κ]
  have hr4 : tkLevelPMF κ lam 1 2 (![1, 1] - unitVec 0 + unitVec 1) /
      tkLevelPMF κ lam 1 2 ![1, 1] = 5 / 2 := by
    have h := tkLevelPMF_two_sub_zero_add_one_div (a := ![1, 1]) one_pos hκ hlam (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd, Nat.cast_one] at h
    rw [h, hα0, hα1]
    norm_num [κ]
  have hr3 : tkLevelPMF κ lam 1 2 (![1, 1] + unitVec 0 - unitVec 1) /
      tkLevelPMF κ lam 1 2 ![1, 1] = 3 / 2 := by
    have h := tkLevelPMF_two_add_zero_sub_one_div (a := ![1, 1]) one_pos hκ hlam (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd, Nat.cast_one] at h
    rw [h, hα0, hα1]
    norm_num [κ]
  have hr_bad : tkLevelPMF κ lam 1 2 (![1, 1] - unitVec 0 + unitVec 1) /
      tkLevelPMF κ lam 1 2 (![1, 1] + unitVec 0 - unitVec 1) = 5 / 3 := by
    have h11_ne : tkLevelPMF κ lam 1 2 ![1, 1] ≠ 0 :=
      (tkLevelPMF_pos (by decide : 0 < 2) one_pos hκ hlam (by rw [Fin.sum_univ_two]; decide)).ne'
    have h20_ne : tkLevelPMF κ lam 1 2 (![1, 1] + unitVec 0 - unitVec 1) ≠ 0 := by
      refine (tkLevelPMF_pos (by decide : 0 < 2) one_pos hκ hlam ?_).ne'
      have heq : (![1, 1] : Fin 2 → ℕ) + unitVec 0 - unitVec 1 = ![2, 0] := by
        ext k; fin_cases k <;> decide
      rw [heq, Fin.sum_univ_two]
      decide
    rw [← div_div_div_cancel_right₀ h11_ne, hr4, hr3]
    norm_num
  have hmiss : tkLevelPMF κ lam 1 2 ![1, 0] / tkLevelPMF κ lam 1 1 ![1, 0] = 0 := by
    have hzero : tkLevelPMF κ lam 1 2 ![1, 0] = 0 :=
      tkLevelPMF_of_sum_ne κ lam 1 (by rw [Fin.sum_univ_two]; decide)
    rw [hzero, zero_div]
  have hadd1 : tkLevelPMF κ lam 1 2 (![1, 0] + unitVec 1) / tkLevelPMF κ lam 1 1 ![1, 0] =
      2 / 5 := by
    have h := tkLevelPMF_two_add_one_div (a := ![1, 0]) one_pos hκ hlam
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_zero, Nat.reduceAdd,
      Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_ofNat] at h
    rw [h, hα0, hα1, hz, hypergeoF_pos_witness.2.1, hypergeoF_pos_witness.2.2]
    norm_num
  refine ⟨hr4, hr_bad, hmiss, hadd1, ?_, ?_, ?_⟩
  · rw [hα1]; norm_num [κ]
  · rw [hα1]; norm_num
  · rw [hα0, hα1]; norm_num

/-- Concrete witness for the line 279 hypergeometric-validity discrepancy (`CG_paper.tex` Section
3.1): at $\kappa = (2, 1)$, $\lambda = (1, 1)$, $\delta = 2$, $n = 2$, $a = (1, 1)$, both
restrictions stated on line 279 fail ($z = \kappa_0 / \kappa_1 = 2 > 1$ and $\alpha_1 = 1 \in
\mathbb{N}$ makes $1 - \alpha_1 - n = -2$ a non-positive integer), yet every terminating
Pochhammer denominator for $i \le 2$ is nonzero, `hypergeoF = 7 / 2 > 0`, and
`partitionMoran_two_eq_hypergeoF`, `tkLevelPMF_two_eq`, and `tkBalanceResidual_two_eq_hypergeoF`
all hold identically. -/
theorem erratum_hypergeo_validity_witness :
    let κ : Fin 2 → ℝ := ![2, 1]
    let lam : Fin 2 → ℝ := ![1, 1]
    let α := tkAlpha κ lam 2
    1 < κ 0 / κ 1 ∧
      α 1 = 1 ∧
      1 - α 1 - (2 : ℝ) = -2 ∧
      (∀ i ≤ 2, (ascPochhammer ℝ i).eval (1 - α 1 - (2 : ℝ)) ≠ 0) ∧
      hypergeoF (α 0) (α 1) (κ 0 / κ 1) 2 = 7 / 2 ∧
      partitionMoran α κ 2 =
        (Real.Gamma (α 0 + α 1) / Real.Gamma ((2 : ℕ) + α 0 + α 1)) *
          (Real.Gamma (α 1 + (2 : ℕ)) / Real.Gamma (α 1)) * (κ 1) ^ 2 *
          hypergeoF (α 0) (α 1) (κ 0 / κ 1) 2 ∧
      tkLevelPMF κ lam 2 2 ![1, 1] =
        (1 / hypergeoF (α 0) (α 1) (κ 0 / κ 1) 2) * (κ 0 / κ 1) ^ 1 * ((2 : ℕ).choose 1 : ℝ) *
          ((Real.Gamma (α 0 + (1 : ℕ)) * Real.Gamma (α 1 + (2 - 1 : ℕ))) /
            (Real.Gamma (α 0) * Real.Gamma (α 1 + (2 : ℕ)))) ∧
      tkBalanceResidual κ lam 2 ![1, 1] =
        (lam 0 + lam 1) * (hypergeoF (α 0) (α 1) 2 2 / hypergeoF (α 0) (α 1) 2 3 - 1) +
          κ 1 * (1 + α 1) * (α 0 / α 0 + α 1 / α 1) *
            (hypergeoF (α 0) (α 1) 2 2 / hypergeoF (α 0) (α 1) 2 1 - 1) +
          κ 1 * (α 0 / α 0 + α 1 / α 1) * (1 * (1 - 2) - 2 * α 0) +
          κ 1 * (α 0 / α 0) * (2 - 1) +
          ((lam 0 + lam 1) / (2 + α 1)) *
            (hypergeoF (α 0) (α 1) 2 2 / hypergeoF (α 0) (α 1) 2 3) *
            (1 * (2 - 1) + 2 * α 0) := by
  intro κ lam α
  have hδ : (0 : ℝ) < 2 := by norm_num
  have hκ : ∀ i : Fin 2, 0 < κ i := Fin.forall_fin_two.mpr ⟨by norm_num [κ], by norm_num [κ]⟩
  have hlam : ∀ i : Fin 2, 0 < lam i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [lam], by norm_num [lam]⟩
  have hα0 : α 0 = 1 / 2 := by
    dsimp only [α]; rw [tkAlpha_apply, Fin.sum_univ_two]; norm_num [κ, lam]
  have hα1 : α 1 = 1 := by
    dsimp only [α]; rw [tkAlpha_apply, Fin.sum_univ_two]; norm_num [κ, lam]
  have hz : κ 0 / κ 1 = 2 := by norm_num [κ]
  have hpoch_ne : ∀ i ≤ 2, (ascPochhammer ℝ i).eval (1 - α 1 - (2 : ℝ)) ≠ 0 := by
    intro i hi
    rw [show 1 - α 1 - (2 : ℝ) = 1 - ((2 : ℕ) : ℝ) - α 1 by push_cast; ring]
    exact Hypergeometric.ascPochhammer_eval_one_sub_nat_sub_ne_zero (by rw [hα1]; exact one_pos) hi
  have hF2 : hypergeoF (α 0) (α 1) (κ 0 / κ 1) 2 = 7 / 2 := by
    have hpoch2 : ∀ x : ℝ, (ascPochhammer ℝ 2).eval x = x * (x + 1) := fun x ↦ by
      rw [ascPochhammer_succ_right]; simp
    rw [hα0, hα1, hz, hypergeoF_eq_sum_choose, sum_range_succ, sum_range_succ, sum_range_one]
    simp [hpoch2]
    norm_num
  have hpart := partitionMoran_two_eq_hypergeoF (fun i ↦ tkAlpha_pos hδ hκ hlam i)
    (hκ 1).ne' 2
  have hpmf := tkLevelPMF_two_eq hδ hκ hlam (i := 1) (n := 2) (by decide)
  have hpmf' : tkLevelPMF κ lam 2 2 ![1, 1] =
      (1 / hypergeoF (α 0) (α 1) (κ 0 / κ 1) 2) * (κ 0 / κ 1) ^ 1 * ((2 : ℕ).choose 1 : ℝ) *
        ((Real.Gamma (α 0 + (1 : ℕ)) * Real.Gamma (α 1 + (2 - 1 : ℕ))) /
          (Real.Gamma (α 0) * Real.Gamma (α 1 + (2 : ℕ)))) := by
    simpa [α, show (2 - 1 : ℕ) = 1 by rfl] using hpmf
  have hbal := tkBalanceResidual_two_eq_hypergeoF hδ hκ hlam ![1, 1]
  dsimp only at hbal
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd, Nat.reduceSub,
    one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat, one_mul, hz]
    at hbal
  have hbal' : tkBalanceResidual κ lam 2 ![1, 1] =
      (lam 0 + lam 1) * (hypergeoF (α 0) (α 1) 2 2 / hypergeoF (α 0) (α 1) 2 3 - 1) +
        κ 1 * (1 + α 1) * (α 0 / α 0 + α 1 / α 1) *
          (hypergeoF (α 0) (α 1) 2 2 / hypergeoF (α 0) (α 1) 2 1 - 1) +
        κ 1 * (α 0 / α 0 + α 1 / α 1) * (1 * (1 - 2) - 2 * α 0) +
        κ 1 * (α 0 / α 0) * (2 - 1) +
        ((lam 0 + lam 1) / (2 + α 1)) *
          (hypergeoF (α 0) (α 1) 2 2 / hypergeoF (α 0) (α 1) 2 3) *
          (1 * (2 - 1) + 2 * α 0) := by
    simpa [α, show (1 : ℝ) + α 1 = 2 - 1 + α 1 by ring,
      show (2 : ℝ) - 1 = 1 by ring] using hbal
  refine ⟨by norm_num [κ], hα1, by rw [hα1]; norm_num, hpoch_ne, hF2, hpart, hpmf', hbal'⟩

/-- Discrepancy witness for `\eqref{BV}` (`CG_paper.tex` lines 338–341 and Appendix B lines
827–830): (a) even at symmetric interior $\kappa' = (2, 2)$ ($D = 2, V = 2, a = (1, 1)$) where
`scaledBalanceResidual = 0`, `printedBVResidual = 4 ≠ 0` due to the omitted $1 / V$ and
$1 / \kappa'_1$ factors; (b) at asymmetric $\kappa' = (1, 2)$ ($D = 1, V = 2, a = (1, 0)$),
`scaledBalanceResidual = -4 / 7` whereas `printedBVResidual = 15 / 14`. -/
theorem erratum_printedBV_symm_and_asym_witness :
    (scaledBalanceResidual ![2, 2] 2 2 ![1, 1] = 0 ∧
      printedBVResidual ![2, 2] 2 2 ![1, 1] = 4 ∧
      printedBVResidual ![2, 2] 2 2 ![1, 1] ≠ 0) ∧
    (scaledBalanceResidual ![1, 2] 1 2 ![1, 0] = -4 / 7 ∧
      printedBVResidual ![1, 2] 1 2 ![1, 0] = 15 / 14 ∧
      printedBVResidual ![1, 2] 1 2 ![1, 0] ≠ scaledBalanceResidual ![1, 2] 1 2 ![1, 0] ∧
      printedBVResidual ![1, 2] 1 2 ![1, 0] ≠ -scaledBalanceResidual ![1, 2] 1 2 ![1, 0]) := by
  have hκs : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hsymm_res : scaledBalanceResidual ![2, 2] 2 2 ![1, 1] = 0 :=
    scaledBalanceResidual_eq_zero_of_symm (by norm_num) (by norm_num) hκs rfl ![1, 1]
  have hsymm_pr : printedBVResidual ![2, 2] 2 2 ![1, 1] = 4 := by
    have ha0 : (![1, 1] : Fin 2 → ℕ) 0 = 0 → scaledAlpha ![2, 2] 2 2 0 ≠ 1 :=
      fun h ↦ by simp at h
    have ha1 : (![1, 1] : Fin 2 → ℕ) 1 = 0 → scaledAlpha ![2, 2] 2 2 1 ≠ 1 :=
      fun h ↦ by simp at h
    rw [printedBVResidual_eq_neg_add (by norm_num) (by norm_num) hκs (by decide) ha0 ha1,
      hsymm_res]
    have hα0 : scaledAlpha ![2, 2] 2 2 0 = 1 := by rw [scaledAlpha_apply]; norm_num
    have hα1 : scaledAlpha ![2, 2] 2 2 1 = 1 := by rw [scaledAlpha_apply]; norm_num
    have hF : ∀ n : ℕ, hypergeoF (1 : ℝ) 1 1 n = (n + 1 : ℕ) := fun n ↦ by
      rw [hypergeoF_one one_pos one_pos, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_one,
        Real.Gamma_two, one_mul, one_mul, show (n : ℝ) + 1 + 1 = ((n : ℝ) + 1) + 1 by ring,
        Real.Gamma_add_one (by positivity), mul_div_cancel_right₀ _
          (Real.Gamma_pos_of_pos (by positivity)).ne']
      push_cast; ring
    dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd, Nat.reduceSub, hα0, hα1]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, hF 2, hF 1]
    norm_num
  exact ⟨⟨hsymm_res, hsymm_pr, by rw [hsymm_pr]; norm_num⟩,
    scaledBalanceResidual_asymmetric_witness⟩

/-- Small-$D$ hypergeometric-ratio and boundary-ray witnesses (`CG_paper.tex` lines 345 and 355):
unconditionally $F_0 / F_1 = 1 / 2$ and $F_1 / F_0 = 2$; at $\kappa' = (1, 2), V = 1$,
$F_1 / F_2 \to 4 / 3 \neq 1$ as $D \to 0^+$; off the two rays $\mathcal{B}^*_V(2, 0) = O(D)$,
whereas on `![2, 1]` and `![1, 2]` the relative residual converges to $4 / 3$ and $-2 / 3$ (not
$O(D)$) while the unnormalized adjoint $\mathcal{A}^* \tilde{\Pi}_V$ is $O(D)$ at both rays. -/
theorem erratum_small_D_hypergeo_ratio_and_ray_witness {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i : Fin 2, 0 < κ' i) :
    let F := fun n ↦ hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) n
    F 0 / F 1 = 1 / 2 ∧ F 1 / F 0 = 2 ∧
      Tendsto (fun d ↦
          hypergeoF (scaledAlpha ![1, 2] d 1 0) (scaledAlpha ![1, 2] d 1 1) (1 / 2) 1 /
            hypergeoF (scaledAlpha ![1, 2] d 1 0) (scaledAlpha ![1, 2] d 1 1) (1 / 2) 2)
        (𝓝[>] 0) (𝓝 (4 / 3)) ∧
      (fun d ↦ scaledBalanceResidual ![1, 2] d 1 ![2, 0]) =O[𝓝[>] 0] (fun d ↦ d) ∧
      (fun d ↦ tkAdjoint (scaledKappa ![1, 2] 1) (scaledLam (d := 2) d 1) d
          (scaledApproxPi ![1, 2] d 1) ![1, 2]) =O[𝓝[>] 0] (fun d ↦ d) ∧
      Tendsto (fun d ↦ scaledBalanceResidual ![1, 2] d 1 ![2, 1]) (𝓝[>] 0) (𝓝 (4 / 3)) ∧
      Tendsto (fun d ↦ scaledBalanceResidual ![1, 2] d 1 ![1, 2]) (𝓝[>] 0) (𝓝 (-2 / 3)) ∧
      ¬ (fun d ↦ scaledBalanceResidual ![1, 2] d 1 ![2, 1]) =O[𝓝[>] 0] (fun d ↦ d) ∧
      ¬ (fun d ↦ scaledBalanceResidual ![1, 2] d 1 ![1, 2]) =O[𝓝[>] 0] (fun d ↦ d) := by
  intro F
  have hF0 : F 0 = 1 := hypergeoF_zero _ _ _
  have hF1 : F 1 = 2 := scaledHypergeoF_one hD hV hκ'
  have hκ12 : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hz12 : ((![1, 2] : Fin 2 → ℝ) 0 / (![1, 2] : Fin 2 → ℝ) 1) = 1 / 2 := by norm_num
  have ht1 : Tendsto (fun d ↦ hypergeoF (scaledAlpha ![1, 2] d 1 0)
      (scaledAlpha ![1, 2] d 1 1) (1 / 2) 1) (𝓝[>] 0) (𝓝 2) := by
    have h := scaledHypergeoF_tendsto_zero (κ' := ![1, 2]) one_pos hκ12 (n := 1) le_rfl
    rw [hz12, show (1 : ℝ) + (1 / 2 : ℝ) ^ (1 - 1) = 2 by norm_num] at h
    exact h
  have ht2 : Tendsto (fun d ↦ hypergeoF (scaledAlpha ![1, 2] d 1 0)
      (scaledAlpha ![1, 2] d 1 1) (1 / 2) 2) (𝓝[>] 0) (𝓝 (3 / 2)) := by
    have h := scaledHypergeoF_tendsto_zero (κ' := ![1, 2]) one_pos hκ12 (n := 2) (by decide)
    rw [hz12, show (1 : ℝ) + (1 / 2 : ℝ) ^ (2 - 1) = 3 / 2 by norm_num] at h
    exact h
  have hrat : Tendsto (fun d ↦
      hypergeoF (scaledAlpha ![1, 2] d 1 0) (scaledAlpha ![1, 2] d 1 1) (1 / 2) 1 /
        hypergeoF (scaledAlpha ![1, 2] d 1 0) (scaledAlpha ![1, 2] d 1 1) (1 / 2) 2)
      (𝓝[>] 0) (𝓝 (4 / 3)) := by
    have hd := ht1.div ht2 (by norm_num)
    rw [show (2 : ℝ) / (3 / 2) = 4 / 3 by norm_num] at hd
    exact hd
  obtain ⟨hray1, hray2, hno1, hno2, _⟩ := scaledBalanceResidual_ray_witness
  exact ⟨by rw [hF0, hF1], by rw [hF0, hF1]; norm_num, hrat,
    scaledBalanceResidual_isBigO_off_rays one_pos hκ12 (by decide) (by decide),
    tkAdjoint_scaledApproxPi_isBigO one_pos hκ12 ![1, 2], hray1, hray2, hno1, hno2⟩

/-- Mixed-regime threshold witness (`CG_paper.tex` lines 405–408, 471–473): at $D = 1, V = 3,
\kappa' = (1, 2)$, one has $D V = 3 > 2$, yet $\alpha_0 = 3 / 2 > 1 > 3 / 4 = \alpha_1$ and at
level $n = 2$ the conditional PMF is strictly monotone decreasing toward $(0, 2)$ rather than
interior-unimodal ($\tilde{\pi}_{2,V}(2, 0) < \tilde{\pi}_{2,V}(1, 1) < \tilde{\pi}_{2,V}(0, 2)$).
-/
theorem erratum_mixed_regime_threshold_witness :
    let κ' : Fin 2 → ℝ := ![1, 2]
    2 < (1 : ℝ) * 3 ∧
      1 < scaledAlpha κ' 1 3 0 ∧
      scaledAlpha κ' 1 3 1 < 1 ∧
      scaledLevelPMF κ' 1 3 2 ![2, 0] < scaledLevelPMF κ' 1 3 2 ![1, 1] ∧
      scaledLevelPMF κ' 1 3 2 ![1, 1] < scaledLevelPMF κ' 1 3 2 ![0, 2] := by
  intro κ'
  have hκ' : ∀ i : Fin 2, 0 < κ' i := Fin.forall_fin_two.mpr ⟨by norm_num [κ'], by norm_num [κ']⟩
  have hα0 : scaledAlpha κ' 1 3 0 = 3 / 2 := by rw [scaledAlpha_apply]; norm_num [κ']
  have hα1 : scaledAlpha κ' 1 3 1 = 3 / 4 := by rw [scaledAlpha_apply]; norm_num [κ']
  have hr0 := scaledLevelPMF_two_ratio (D := 1) (V := 3) one_pos (by norm_num) hκ'
    (i := 0) (n := 2) (by decide)
  have hr1 := scaledLevelPMF_two_ratio (D := 1) (V := 3) one_pos (by norm_num) hκ'
    (i := 1) (n := 2) (by decide)
  have hp0 : 0 < scaledLevelPMF κ' 1 3 2 ![0, 2] :=
    scaledLevelPMF_pos (by decide) one_pos (by norm_num) hκ' (by rw [Fin.sum_univ_two]; decide)
  have hp1 : 0 < scaledLevelPMF κ' 1 3 2 ![1, 1] :=
    scaledLevelPMF_pos (by decide) one_pos (by norm_num) hκ' (by rw [Fin.sum_univ_two]; decide)
  have hr0_val : scaledLevelPMF κ' 1 3 2 ![1, 1] / scaledLevelPMF κ' 1 3 2 ![0, 2] = 6 / 7 := by
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      hα0, hα1] at hr0
    rw [hr0]
    norm_num [κ']
  have hr1_val : scaledLevelPMF κ' 1 3 2 ![2, 0] / scaledLevelPMF κ' 1 3 2 ![1, 1] = 5 / 6 := by
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, hα0, hα1] at hr1
    rw [hr1]
    norm_num [κ']
  exact ⟨by norm_num, by linarith, by linarith,
    (div_lt_one hp1).mp (by rw [hr1_val]; norm_num),
    (div_lt_one hp0).mp (by rw [hr0_val]; norm_num)⟩

/-- Deterministic ODE parameter-scaling witness (`CG_paper.tex` Section 3.2, lines 476–477 vs 484):
re-exposes `odeFixedPoint_erratum_contrast` showing that substituting unscaled
$(\kappa'_1, \kappa'_2)$ yields $x_1 < 5$ rather than the reported $1801.96$, and substituting
unscaled $(D, D, D)$ gives total mass $2 \neq 4000$. -/
theorem erratum_deterministicODE_scaling_witness :
    odeFixedPoint₁ 1 (1001 / 1000) 20 20 (1 / 100) < 5 ∧
      1801.95 < odeFixedPoint₁ (1 / 2000) ((1001 / 1000) / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₁ 1 (1001 / 1000) (1 / 100) (1 / 100) (1 / 100) +
        odeFixedPoint₂ 1 (1001 / 1000) (1 / 100) (1 / 100) (1 / 100) = 2 ∧
      (2 : ℝ) ≠ 4000 :=
  odeFixedPoint_erratum_contrast

end DiscrepancyWitnesses

/-! ### 2. End-to-End Joint Intended-Domain Non-Vacuity -/

section JointNonVacuity

/-- End-to-end joint intended-domain non-vacuity witness at the paper's benchmark asymmetric
rates $\kappa' = (1, 1.1)$ and $D = 0.01$: simultaneously establishes (1) at volume $V = 20$
(level $n = 40$, bimodal DIT regime): probability normalization (`HasSum ... 1`), exact Moran
reversibility (`IsJumpReversible`) on `LevelState 2 40`, $\alpha_0, \alpha_1 < 1$, strict U-shaped
dominance by $(0, 40)$, Poisson total-mass mode at $40$, strict positivity of `hypergeoF`, and
$O(D)$ adjoint decay at $(20, 20)$; and (2) at volume $V = 2000$ (level $n = 4000$, unimodal ODE
regime): probability normalization, $\alpha_0, \alpha_1 > 1$, strict unimodality with mode $i^* \le
2000$, and the exact mass-action ODE fixed point $(x_1, x_2)$ satisfying $0 < x_1 < 2000 < x_2 <
4000$ and the paper's numerical bounds $97.49 < x_1 < 97.51$, $3902.49 < x_2 < 3902.51$. -/
theorem joint_intended_domain_nonvacuity :
    let κ' : Fin 2 → ℝ := ![1, 11 / 10]
    let D : ℝ := 1 / 100
    let V_dit : ℝ := 20
    let V_ode : ℝ := 2000
    let x₁ := odeFixedPoint₁ (κ' 0 / V_ode) (κ' 1 / V_ode) (D * V_ode) (D * V_ode) D
    let x₂ := odeFixedPoint₂ (κ' 0 / V_ode) (κ' 1 / V_ode) (D * V_ode) (D * V_ode) D
    HasSum (scaledApproxPi κ' D V_dit) 1 ∧
      IsProbabilityMeasure (moranStationaryMeasure (scaledAlpha κ' D V_dit)
        (scaledKappa κ' V_dit) 40) ∧
      ProbabilityTheory.IsJumpReversible
        (moranStationaryMeasure (scaledAlpha κ' D V_dit) (scaledKappa κ' V_dit) 40)
        (moranRate (scaledKappa κ' V_dit) (1 / 4000) ![1 / 2, 1 / 2]) ∧
      scaledAlpha κ' D V_dit 0 < 1 ∧ scaledAlpha κ' D V_dit 1 < 1 ∧
      (∀ i, 1 ≤ i → i ≤ 40 →
        scaledLevelPMF κ' D V_dit 40 ![i, 40 - i] < scaledLevelPMF κ' D V_dit 40 ![0, 40]) ∧
      (∀ n, tkPoissonLevel (scaledLam (d := 2) D V_dit) D n ≤
        tkPoissonLevel (scaledLam (d := 2) D V_dit) D 40) ∧
      0 < hypergeoF (scaledAlpha κ' D V_dit 0) (scaledAlpha κ' D V_dit 1) (κ' 0 / κ' 1) 40 ∧
      (fun d ↦ tkAdjoint (scaledKappa κ' V_dit) (scaledLam (d := 2) d V_dit) d
        (scaledApproxPi κ' d V_dit) ![20, 20]) =O[𝓝[>] 0] (fun d ↦ d) ∧
      HasSum (scaledApproxPi κ' D V_ode) 1 ∧
      1 < scaledAlpha κ' D V_ode 0 ∧ 1 < scaledAlpha κ' D V_ode 1 ∧
      (∃ i₀ ≤ 4000,
        (∀ i j, i < j → j ≤ i₀ →
          scaledLevelPMF κ' D V_ode 4000 ![i, 4000 - i] <
            scaledLevelPMF κ' D V_ode 4000 ![j, 4000 - j]) ∧
        (∀ i j, i₀ ≤ i → i < j → j ≤ 4000 →
          (i = i₀ ∧ j = i₀ + 1 →
            scaledLevelPMF κ' D V_ode 4000 ![j, 4000 - j] ≤
              scaledLevelPMF κ' D V_ode 4000 ![i, 4000 - i]) ∧
          (i₀ + 1 ≤ i →
            scaledLevelPMF κ' D V_ode 4000 ![j, 4000 - j] <
              scaledLevelPMF κ' D V_ode 4000 ![i, 4000 - i]))) ∧
      (∀ iStar ≤ 4000,
        (∀ j ≤ 4000, scaledLevelPMF κ' D V_ode 4000 ![j, 4000 - j] ≤
          scaledLevelPMF κ' D V_ode 4000 ![iStar, 4000 - iStar]) →
        2 * iStar ≤ 4000) ∧
      odeRHS (κ' 0 / V_ode) (κ' 1 / V_ode) (D * V_ode) (D * V_ode) D (x₁, x₂) = (0, 0) ∧
      (0 < x₁ ∧ x₁ < V_ode ∧ V_ode < x₂ ∧ x₂ < 2 * V_ode) ∧
      (97.49 < x₁ ∧ x₁ < 97.51 ∧ 3902.49 < x₂ ∧ x₂ < 3902.51) := by
  intro κ' D V_dit V_ode x₁ x₂
  have hD : 0 < D := by norm_num [D]
  have hV_dit : 0 < V_dit := by norm_num [V_dit]
  have hV_ode : 0 < V_ode := by norm_num [V_ode]
  have hκ' : ∀ i : Fin 2, 0 < κ' i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [κ'], by norm_num [κ']⟩
  have hκ_lt : κ' 0 < κ' 1 := by norm_num [κ']
  have hκs_dit : ∀ i : Fin 2, 0 < scaledKappa κ' V_dit i := fun i ↦ div_pos (hκ' i) hV_dit
  have hlam_dit : ∀ i : Fin 2, 0 < scaledLam (d := 2) D V_dit i := fun _ ↦ mul_pos hD hV_dit
  have hκs_ode : ∀ i : Fin 2, 0 < scaledKappa κ' V_ode i := fun i ↦ div_pos (hκ' i) hV_ode
  have hlam_ode : ∀ i : Fin 2, 0 < scaledLam (d := 2) D V_ode i := fun _ ↦ mul_pos hD hV_ode
  have hhas_dit : HasSum (scaledApproxPi κ' D V_dit) 1 := by
    rw [funext (scaledApproxPi_def κ' D V_dit)]
    exact hasSum_tkApproxPi (by decide) hD hκs_dit hlam_dit
  have hhas_ode : HasSum (scaledApproxPi κ' D V_ode) 1 := by
    rw [funext (scaledApproxPi_def κ' D V_ode)]
    exact hasSum_tkApproxPi (by decide) hD hκs_ode hlam_ode
  have hα_dit_pos : ∀ i : Fin 2, 0 < scaledAlpha κ' D V_dit i :=
    fun i ↦ scaledAlpha_pos (by decide) hD hV_dit hκ' i
  have hprob_moran := isProbabilityMeasure_moranStationaryMeasure (by decide) hα_dit_pos
    hκs_dit 40
  have hp_moran : ∀ i : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hmα_eq : moranAlpha (scaledKappa κ' V_dit) (1 / 4000) ![1 / 2, 1 / 2] 40 =
      scaledAlpha κ' D V_dit := by
    ext i
    rw [moranAlpha_def]
    dsimp only
    rw [scaledKappa_apply, scaledAlpha_apply]
    fin_cases i <;> norm_num [κ', D, V_dit]
  have hrev_moran : ProbabilityTheory.IsJumpReversible
      (moranStationaryMeasure (scaledAlpha κ' D V_dit) (scaledKappa κ' V_dit) 40)
      (moranRate (scaledKappa κ' V_dit) (1 / 4000) ![1 / 2, 1 / 2]) := by
    rw [← hmα_eq]
    exact moranRate_isJumpReversible (by decide) (by decide) hκs_dit (by norm_num) hp_moran
  have hα_dit_lt := scaledAlpha_lt_one_of_scaled (κ' := κ') (D := D) (V := V_dit)
    (by norm_num [κ']) (by norm_num [κ']) (by norm_num [D, V_dit])
  have hbimod : ∀ i, 1 ≤ i → i ≤ 40 →
      scaledLevelPMF κ' D V_dit 40 ![i, 40 - i] < scaledLevelPMF κ' D V_dit 40 ![0, 40] :=
    fun i hi1 hi40 ↦ scaledLevelPMF_two_bimodal_max_zero hD hV_dit hκ' hκ_lt
      hα_dit_lt.1 hα_dit_lt.2 (by decide) hi40 (by omega)
  have hpois_mode : ∀ n, tkPoissonLevel (scaledLam (d := 2) D V_dit) D n ≤
      tkPoissonLevel (scaledLam (d := 2) D V_dit) D 40 := by
    have hm := (tkPoissonLevel_scaled_mode hD hV_dit).2.2.2.2
    have hfl : ⌊2 * V_dit⌋₊ = 40 := by
      have h40 : 2 * V_dit = ((40 : ℕ) : ℝ) := by norm_num [V_dit]
      rw [h40, Nat.floor_natCast]
    rwa [hfl] at hm
  have hF_pos : 0 < hypergeoF (scaledAlpha κ' D V_dit 0) (scaledAlpha κ' D V_dit 1)
      (κ' 0 / κ' 1) 40 :=
    hypergeoF_pos (hα_dit_pos 0) (hα_dit_pos 1) (div_pos (hκ' 0) (hκ' 1)).le 40
  have hadj_O : (fun d ↦ tkAdjoint (scaledKappa κ' V_dit) (scaledLam (d := 2) d V_dit) d
      (scaledApproxPi κ' d V_dit) ![20, 20]) =O[𝓝[>] 0] (fun d ↦ d) :=
    tkAdjoint_scaledApproxPi_isBigO hV_dit hκ' ![20, 20]
  have hα_ode0 : 1 < scaledAlpha κ' D V_ode 0 := by
    rw [scaledAlpha_apply]; norm_num [κ', D, V_ode]
  have hα_ode1 : 1 < scaledAlpha κ' D V_ode 1 := by
    rw [scaledAlpha_apply]; norm_num [κ', D, V_ode]
  have huni := scaledLevelPMF_two_unimodal hD hV_ode hκ' hα_ode0 hα_ode1 4000
  have hhalf : ∀ iStar ≤ 4000,
      (∀ j ≤ 4000, scaledLevelPMF κ' D V_ode 4000 ![j, 4000 - j] ≤
        scaledLevelPMF κ' D V_ode 4000 ![iStar, 4000 - iStar]) →
      2 * iStar ≤ 4000 :=
    (scaledLevelPMF_two_mode_le_half hD hV_ode hκ' hκ_lt (by norm_num [κ', D, V_ode])).2
      (by decide)
  have hode_zero := (odeFixedPoint_eq_zero hD (mul_pos hD hV_ode) (mul_pos hD hV_ode)
    (κ₁ := κ' 0 / V_ode) (κ₂ := κ' 1 / V_ode)).1
  have hode_bds := odeFixedPoint_asymmetry_bounds hD hV_ode
    (div_lt_div_of_pos_right hκ_lt hV_ode)
  have hode_num : 97.49 < x₁ ∧ x₁ < 97.51 ∧ 3902.49 < x₂ ∧ x₂ < 3902.51 := by
    have hn := odeFixedPoint_num_11
    have hx1_eq : x₁ = odeFixedPoint₁ (1 / 2000) ((11 / 10) / 2000) 20 20 (1 / 100) := by
      dsimp only [x₁]; norm_num [κ', D, V_ode]
    have hx2_eq : x₂ = odeFixedPoint₂ (1 / 2000) ((11 / 10) / 2000) 20 20 (1 / 100) := by
      dsimp only [x₂]; norm_num [κ', D, V_ode]
    rwa [← hx1_eq, ← hx2_eq] at hn
  exact ⟨hhas_dit, hprob_moran, hrev_moran, hα_dit_lt.1, hα_dit_lt.2, hbimod, hpois_mode,
    hF_pos, hadj_O, hhas_ode, hα_ode0, hα_ode1, huni, hhalf, hode_zero, hode_bds, hode_num⟩

end JointNonVacuity

end Papers.arxiv_2311_17979

end
