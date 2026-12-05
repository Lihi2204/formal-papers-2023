module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards, "Complete
   Asymptotic Expansions and the High-Dimensional Bingham Distributions", arXiv:2303.10290,
   https://arxiv.org/abs/2303.10290v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2303_10290.CovarianceExpansion
public import Papers.arxiv_2303_10290.Defs
public import Papers.arxiv_2303_10290.MatrixGradient
public import Papers.arxiv_2303_10290.PochhammerBounds
public import Papers.arxiv_2303_10290.ZonalExpansion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Main Asymptotic Expansions and Cutoff Criterion for High-Dimensional Bingham Distributions

Theorem `th_cov_matrix` giving the complete asymptotic expansion of $\mathrm{Cov}(X)$ up to
arbitrary degree in $\Sigma$, explicit $l = 2, m = 3$ and trace-zero specializations, Section 4
cutoff criterion, non-vacuous instantiation on a rank-1 symmetric matrix family, and asymptotic
counterexample to the line-352 display in `arXiv:2303.10290` under standard Lean axioms.

## Main declarations

- `bingham_cov_asymptotic_expansion` and `bingham_cov_asymptotic_expansion_cases`: Theorem
  `th_cov_matrix`.
- `bingham_cov_expansion_l2_m3` and `bingham_cov_expansion_l2_m3_trace_zero`: explicit
  $l = 2, m = 3$ expansion and its $\mathrm{tr}(\Sigma) = 0$ specialization.
- `bingham_cutoff_criterion`: Section 4 error cutoff bound.
- `bingham_cov_asymptotic_nonvacuous`: non-vacuous joint instantiation on a non-zero symmetric
  matrix family.
- `erratum_l2_m3_asymptotic_counterexample`: asymptotic disproof of the line-352 formula.

## Source correspondence

- `main.tex` (`arXiv:2303.10290` v1), Sections 3–4 and Appendix A.2:
  `\label{th_cov_matrix}`, lines 351–359, and Section 4 cutoff criterion
  at line 508.
-/

public section

open Filter Asymptotics MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2303_10290

/-! ### Theorem `th_cov_matrix`: Asymptotic Expansion of $\mathrm{Cov}(X)$ -/

private lemma rpow_atTop_isBigO_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun d : ℕ ↦ (d : ℝ) ^ a) =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) ^ b := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hd0 a),
    Real.norm_of_nonneg (Real.rpow_nonneg hd0 b), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hd1 hab

/-- Theorem `th_cov_matrix`: asymptotic expansion of the covariance
matrix $\mathrm{Cov}(X)$ up to arbitrary degree in $\Sigma$, for $l, m \ge 2$ and
$\|\Sigma_d\|_F \le \gamma_0 d^{r/2}$ with $\gamma_0 > 0$ and $r < 1$ (strictly generalizing the
paper's $0 \le r < 1$). -/
theorem bingham_cov_asymptotic_expansion {l m : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    (S : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ d, 2 ≤ d → (S d).IsSymm)
    (hnorm : ∀ d, 2 ≤ d → ‖S d‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : (d : ℕ) → Measure (Ω d))
    (X : (d : ℕ) → Ω d → EuclideanSpace ℝ (Fin d))
    (hX : ∀ d, 2 ≤ d →
      ProbabilityTheory.HasLaw (X d) ((binghamMeasure d (S d)).map Subtype.val) (P d)) :
    (fun d : ℕ ↦
      ‖TauCeti.covMatrix (Measure.map (X d) (P d)) -
        (1 - ∑ j ∈ Finset.Ico 1 l,
          (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
            (zonalPolyOnePart j (S d) / (j.factorial : ℝ))) •
          (∑ k ∈ Finset.Ico 1 m,
            ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
              zonalPolyGradOnePart k (S d))‖) =O[Filter.atTop]
      fun d : ℕ ↦
        (d : ℝ) ^ (-((1 / 2 : ℝ) * min (3 - 2 * r) (1 + ((m - 1 : ℕ) : ℝ) * (1 - r)))) := by
  let S' : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ := fun d ↦ if 2 ≤ d then S d else 0
  have hS' : ∀ d, (S' d).IsSymm := fun d ↦ by
    by_cases hd : 2 ≤ d
    · simpa [S', hd] using hS d hd
    · simp [S', hd]
  have hnorm' : ∀ d, ‖S' d‖ ≤ γ0 * (d : ℝ) ^ (r / 2) := fun d ↦ by
    by_cases hd : 2 ≤ d
    · simpa [S', hd] using hnorm d hd
    · simp only [S', hd, ↓reduceIte, norm_zero]
      positivity
  let α : ℝ := (1 / 2 : ℝ) * min (3 - 2 * r) (1 + ((m - 1 : ℕ) : ℝ) * (1 - r))
  have hα_le1 : -(3 - 2 * r) / 2 ≤ -α := by
    dsimp only [α]
    linarith [min_le_left (3 - 2 * r) (1 + ((m - 1 : ℕ) : ℝ) * (1 - r))]
  have hα_le2 : -(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2 ≤ -α := by
    dsimp only [α]
    linarith [min_le_right (3 - 2 * r) (1 + ((m - 1 : ℕ) : ℝ) * (1 - r))]
  let A_l : ℕ → ℝ := fun d ↦
    ∑ j ∈ Finset.Ico 1 l,
      (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
        (zonalPolyOnePart j (S' d) / (j.factorial : ℝ))
  let P_l : ℕ → ℝ := fun d ↦ 1 - A_l d
  let Q_m : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ := fun d ↦
    ∑ k ∈ Finset.Ico 1 m,
      ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
        zonalPolyGradOnePart k (S' d)
  let E₁ : ℕ → ℝ := fun d ↦ (binghamNormalizingConst d (S' d))⁻¹ - P_l d
  let E₂ : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ := fun d ↦ binghamGradTailRemainder d m (S' d)
  have hE1_inv : E₁ =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) ^ (-(1 - r)) :=
    binghamNormalizingConst_inv_isBigO hl hγ0 hr1 S' (fun d _ ↦ hS' d) (fun d _ ↦ hnorm' d)
  have hE1_bd : E₁ =O[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine hE1_inv.trans ?_
    simpa only [Real.rpow_zero] using
      rpow_atTop_isBigO_of_le (b := 0) (by linarith : -(1 - r) ≤ 0)
  have hE2_bd : (fun d : ℕ ↦ ‖E₂ d‖) =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) ^ (-α) :=
    (binghamGradTailRemainder_isBigO hm hγ0 hr1 S'
      (fun d _ ↦ hS' d) (fun d _ ↦ hnorm' d)).trans
      (rpow_atTop_isBigO_of_le hα_le2)
  have hA_l_rate : A_l =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) ^ (-(1 - r) / 2) := by
    have hR1 :
        (fun d : ℕ ↦ binghamTailRemainder d 1 (S' d)) =O[Filter.atTop]
          fun d : ℕ ↦ (d : ℝ) ^ (-(1 - r) / 2) := by
      simpa using binghamTailRemainder_isBigO (by omega : 1 ≤ 1) hγ0 hr1 S'
        (fun d _ ↦ hS' d) (fun d _ ↦ hnorm' d)
    have hRl :
        (fun d : ℕ ↦ binghamTailRemainder d l (S' d)) =O[Filter.atTop]
          fun d : ℕ ↦ (d : ℝ) ^ (-(1 - r) / 2) := by
      refine (binghamTailRemainder_isBigO (by omega : 1 ≤ l) hγ0 hr1 S'
        (fun d _ ↦ hS' d) (fun d _ ↦ hnorm' d)).trans ?_
      refine rpow_atTop_isBigO_of_le (b := -(1 - r) / 2) ?_
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      nlinarith [show 0 ≤ 1 - r by linarith]
    have hsub := hR1.sub hRl
    refine hsub.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with d hd1
    have : NeZero d := ⟨by omega⟩
    have hpsi1 := binghamNormalizingConst_eq_partial_sum_add_remainder (hS' d) 1
    have hpsil := binghamNormalizingConst_eq_partial_sum_add_remainder (hS' d) l
    dsimp only [A_l]
    rw [Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ l)]
    simp only [Finset.range_one, Finset.sum_singleton, risingFactorial_zero, div_self one_ne_zero,
      zonalPolyOnePart_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at hpsi1 hpsil ⊢
    linarith
  have hA_l_bd : A_l =O[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine hA_l_rate.trans ?_
    simpa only [Real.rpow_zero] using
      rpow_atTop_isBigO_of_le (b := 0) (by linarith : -(1 - r) / 2 ≤ 0)
  have hQ_m_rate :
      (fun d : ℕ ↦ ‖Q_m d‖) =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h1 : (fun d : ℕ ↦ ‖((risingFactorial (1 / 2) 1 / risingFactorial ((d : ℝ) / 2) 1) /
        (Nat.factorial 1 : ℝ)) • zonalPolyGradOnePart 1 (S' d)‖) =O[Filter.atTop]
        fun d : ℕ ↦ (d : ℝ) ^ (-(1 : ℝ) / 2) := by
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with d hd1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      rw [zonalPolyGradOnePart_one_term_frobNorm hd1,
        Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _), one_mul]
    have h2 :
        (fun d : ℕ ↦ ‖binghamGradTailRemainder d 2 (S' d)‖) =O[Filter.atTop]
          fun d : ℕ ↦ (d : ℝ) ^ (-(1 : ℝ) / 2) := by
      refine (binghamGradTailRemainder_isBigO (m := 2) le_rfl hγ0 hr1 S'
        (fun d _ ↦ hS' d) (fun d _ ↦ hnorm' d)).trans ?_
      refine rpow_atTop_isBigO_of_le (b := -(1 : ℝ) / 2) ?_
      have h1mr : 0 ≤ 1 - r := by linarith
      norm_num
      linarith
    have hm_le :
        (fun d : ℕ ↦ ‖binghamGradTailRemainder d m (S' d)‖) =O[Filter.atTop]
          fun d : ℕ ↦ (d : ℝ) ^ (-(1 : ℝ) / 2) := by
      refine (binghamGradTailRemainder_isBigO hm hγ0 hr1 S'
        (fun d _ ↦ hS' d) (fun d _ ↦ hnorm' d)).trans ?_
      refine rpow_atTop_isBigO_of_le (b := -(1 : ℝ) / 2) ?_
      have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ m - 1)
      have h1mr : 0 ≤ 1 - r := by linarith
      nlinarith
    obtain ⟨c1, hc1⟩ := isBigO_iff.mp h1
    obtain ⟨c2, hc2⟩ := isBigO_iff.mp h2
    obtain ⟨cm, hcm⟩ := isBigO_iff.mp hm_le
    refine isBigO_iff.mpr ⟨c1 + c2 + cm, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hc1, hc2, hcm] with d hd1 h1d h2d hmd
    have : NeZero d := ⟨by omega⟩
    have h2eq := symMatrixGrad_binghamNormalizingConst_eq_partial_sum_add_remainder (hS' d)
      (m := 2) (by omega)
    have hmeq := symMatrixGrad_binghamNormalizingConst_eq_partial_sum_add_remainder (hS' d)
      (m := m) (by omega)
    have hQ_eq :
        Q_m d =
          ((risingFactorial (1 / 2) 1 / risingFactorial ((d : ℝ) / 2) 1) /
            (Nat.factorial 1 : ℝ)) • zonalPolyGradOnePart 1 (S' d) +
            binghamGradTailRemainder d 2 (S' d) - binghamGradTailRemainder d m (S' d) := by
      have hico : Finset.Ico 1 2 = ({1} : Finset ℕ) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hico, Finset.sum_singleton] at h2eq
      dsimp only [Q_m]
      rw [h2eq] at hmeq
      exact eq_sub_of_add_eq hmeq.symm
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hnorm_sum :
        ‖Q_m d‖ ≤
          ‖((risingFactorial (1 / 2) 1 / risingFactorial ((d : ℝ) / 2) 1) /
            (Nat.factorial 1 : ℝ)) • zonalPolyGradOnePart 1 (S' d)‖ +
          ‖binghamGradTailRemainder d 2 (S' d)‖ +
          ‖binghamGradTailRemainder d m (S' d)‖ := by
      rw [hQ_eq]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1d h2d hmd
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _)] at h1d h2d hmd ⊢
    linarith
  have hE1Q_bd : (fun d : ℕ ↦ ‖E₁ d‖ * ‖Q_m d‖) =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) ^ (-α) := by
    have hmul :
        (fun d : ℕ ↦ ‖E₁ d‖ * ‖Q_m d‖) =O[Filter.atTop]
          fun d : ℕ ↦ (d : ℝ) ^ (-(1 - r)) * (d : ℝ) ^ (-(1 : ℝ) / 2) := by
      simpa only [Real.norm_eq_abs, abs_norm] using (hE1_inv.norm_left.mul hQ_m_rate)
    have hexp :
        (fun d : ℕ ↦ (d : ℝ) ^ (-(1 - r)) * (d : ℝ) ^ (-(1 : ℝ) / 2)) =O[Filter.atTop]
          fun d : ℕ ↦ (d : ℝ) ^ (-α) := by
      refine (rpow_atTop_isBigO_of_le hα_le1).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with d hd1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      rw [← Real.rpow_add hd_pos]
      congr 1
      ring
    exact hmul.trans hexp
  have hAlE2_bd : (fun d : ℕ ↦ ‖A_l d‖ * ‖E₂ d‖) =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) ^ (-α) := by
    simpa only [one_mul, Real.norm_eq_abs, abs_norm] using (hA_l_bd.norm_left.mul hE2_bd)
  have hE1E2_bd : (fun d : ℕ ↦ ‖E₁ d‖ * ‖E₂ d‖) =O[Filter.atTop] fun d : ℕ ↦ (d : ℝ) ^ (-α) := by
    simpa only [one_mul, Real.norm_eq_abs, abs_norm] using (hE1_bd.norm_left.mul hE2_bd)
  obtain ⟨c1, hc1⟩ := isBigO_iff.mp hE1Q_bd
  obtain ⟨c2, hc2⟩ := isBigO_iff.mp hE2_bd
  obtain ⟨c3, hc3⟩ := isBigO_iff.mp hAlE2_bd
  obtain ⟨c4, hc4⟩ := isBigO_iff.mp hE1E2_bd
  refine isBigO_iff.mpr ⟨c1 + c2 + c3 + c4, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hc1, hc2, hc3, hc4] with d hd2 h1d h2d h3d h4d
  have : NeZero d := ⟨by omega⟩
  have hS'_eq : S' d = S d := ite_eq_left_iff.mpr fun h ↦ absurd hd2 h
  have hcov := covMatrix_bingham_eq (hX d hd2)
  have hgrad := symMatrixGrad_binghamNormalizingConst_eq_partial_sum_add_remainder
    (hS d hd2) (m := m) (by omega)
  have hdiff_eq :
      TauCeti.covMatrix (Measure.map (X d) (P d)) - P_l d • Q_m d =
        E₁ d • Q_m d + E₂ d - A_l d • E₂ d + E₁ d • E₂ d := by
    have hS'_eq1 : (binghamNormalizingConst d (S d))⁻¹ = P_l d + E₁ d := by
      simp [E₁, hS'_eq]
    have hS'_eq2 :
        (∑ k ∈ Finset.Ico 1 m,
          ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) /
            (k.factorial : ℝ)) • zonalPolyGradOnePart k (S d)) = Q_m d := by
      simp [Q_m, hS'_eq]
    have hS'_eq3 : binghamGradTailRemainder d m (S d) = E₂ d := by
      simp [E₂, hS'_eq]
    rw [hcov, hgrad, hS'_eq1, hS'_eq2, hS'_eq3]
    have hP : P_l d = 1 - A_l d := rfl
    rw [hP]
    module
  have hPQ_eq :
      (1 - ∑ j ∈ Finset.Ico 1 l,
        (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
          (zonalPolyOnePart j (S d) / (j.factorial : ℝ))) •
        (∑ k ∈ Finset.Ico 1 m,
          ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
            zonalPolyGradOnePart k (S d)) =
      P_l d • Q_m d := by
    simp [P_l, A_l, Q_m, hS'_eq]
  have hnorm_total :
      ‖TauCeti.covMatrix (Measure.map (X d) (P d)) - P_l d • Q_m d‖ ≤
        ‖E₁ d‖ * ‖Q_m d‖ + ‖E₂ d‖ + ‖A_l d‖ * ‖E₂ d‖ + ‖E₁ d‖ * ‖E₂ d‖ := by
    rw [hdiff_eq]
    have h1 := norm_add_le (E₁ d • Q_m d + E₂ d - A_l d • E₂ d) (E₁ d • E₂ d)
    have h2 := norm_sub_le (E₁ d • Q_m d + E₂ d) (A_l d • E₂ d)
    have h3 := norm_add_le (E₁ d • Q_m d) (E₂ d)
    rw [norm_smul] at h1 h2 h3
    linarith
  rw [hPQ_eq, Real.norm_of_nonneg (norm_nonneg _)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1d h3d h4d
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h2d
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _)] at h1d h2d h3d h4d ⊢
  linarith

/-- Piecewise exponent form of Theorem `th_cov_matrix`: the
remainder rate is $O(d^{-(2-r)/2})$ for $m = 2$ and $O(d^{-(3-2r)/2})$ for $m \ge 3$. -/
theorem bingham_cov_asymptotic_expansion_cases {l m : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    (S : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ d, 2 ≤ d → (S d).IsSymm)
    (hnorm : ∀ d, 2 ≤ d → ‖S d‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : (d : ℕ) → Measure (Ω d))
    (X : (d : ℕ) → Ω d → EuclideanSpace ℝ (Fin d))
    (hX : ∀ d, 2 ≤ d →
      ProbabilityTheory.HasLaw (X d) ((binghamMeasure d (S d)).map Subtype.val) (P d)) :
    (fun d : ℕ ↦
      ‖TauCeti.covMatrix (Measure.map (X d) (P d)) -
        (1 - ∑ j ∈ Finset.Ico 1 l,
          (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
            (zonalPolyOnePart j (S d) / (j.factorial : ℝ))) •
          (∑ k ∈ Finset.Ico 1 m,
            ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
              zonalPolyGradOnePart k (S d))‖) =O[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (-(if m = 2 then (2 - r) / 2 else (3 - 2 * r) / 2)) := by
  simpa only [bingham_cov_alpha_cases hm hr1] using
    bingham_cov_asymptotic_expansion hl hm hγ0 hr1 S hS hnorm P X hX

/-! ### Explicit $l = 2, m = 3$ Expansion and Trace-Zero Reduction -/

private lemma cov_approx_l2_m3_eq {d : ℕ} (hd : 2 ≤ d) (S : Matrix (Fin d) (Fin d) ℝ) :
    (1 - ∑ j ∈ Finset.Ico 1 2,
      (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
        (zonalPolyOnePart j S / (j.factorial : ℝ))) •
      (∑ k ∈ Finset.Ico 1 3,
        ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
          zonalPolyGradOnePart k S) =
    (1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      ((2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * S.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (2 / ((d : ℝ) * ((d : ℝ) + 2))) • S -
      ((1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * S.trace ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      ((2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * S.trace) • S := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hico12 : Finset.Ico 1 2 = ({1} : Finset ℕ) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  have hico13 : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hrf_half2 : risingFactorial (1 / 2) 2 = 3 / 4 := by
    rw [risingFactorial_succ, risingFactorial_one]
    norm_num
  have hrf_d2 : risingFactorial ((d : ℝ) / 2) 2 = ((d : ℝ) * ((d : ℝ) + 2)) / 4 := by
    rw [risingFactorial_succ, risingFactorial_one]
    ring
  rw [hico12, hico13, Finset.sum_singleton, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  rw [risingFactorial_one, risingFactorial_one, hrf_half2, hrf_d2, zonalPolyOnePart_one,
    zonalPolyGradOnePart_one, zonalPolyGradOnePart_two]
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hd_ne, hd2_ne]
  ring

/-- Explicit covariance expansion for $l = 2, m = 3$ (`main.tex`, lines 351–354, with the
corrected $-\frac{2}{d^2(d+2)}(\mathrm{tr}\,\Sigma) I_d$ coefficient). -/
theorem bingham_cov_expansion_l2_m3
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    (S : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ d, 2 ≤ d → (S d).IsSymm)
    (hnorm : ∀ d, 2 ≤ d → ‖S d‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : (d : ℕ) → Measure (Ω d))
    (X : (d : ℕ) → Ω d → EuclideanSpace ℝ (Fin d))
    (hX : ∀ d, 2 ≤ d →
      ProbabilityTheory.HasLaw (X d) ((binghamMeasure d (S d)).map Subtype.val) (P d)) :
    (fun d : ℕ ↦
      ‖TauCeti.covMatrix (Measure.map (X d) (P d)) -
        ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          ((2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * (S d).trace) •
            (1 : Matrix (Fin d) (Fin d) ℝ) +
          (2 / ((d : ℝ) * ((d : ℝ) + 2))) • S d -
          ((1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * (S d).trace ^ 2) •
            (1 : Matrix (Fin d) (Fin d) ℝ) -
          ((2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * (S d).trace) • S d)‖) =O[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (-(3 - 2 * r) / 2) := by
  have hbase := bingham_cov_asymptotic_expansion_cases (l := 2) (m := 3) le_rfl (by omega)
    hγ0 hr1 S hS hnorm P X hX
  simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hbase
  refine hbase.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with d hd
    rw [cov_approx_l2_m3_eq hd (S d)]
  · filter_upwards with d
    simp only [neg_div]

/-- Trace-zero specialization ($\mathrm{tr}(\Sigma) = 0$) of `bingham_cov_expansion_l2_m3`
(`main.tex`, line 358):
$\mathrm{Cov}(X) = \frac{1}{d} I_d + \frac{2}{d(d+2)} \Sigma + O(d^{-(3-2r)/2})$. -/
theorem bingham_cov_expansion_l2_m3_trace_zero
    {γ0 r : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    (S : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ d, 2 ≤ d → (S d).IsSymm)
    (hnorm : ∀ d, 2 ≤ d → ‖S d‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    (htrace : ∀ d, 2 ≤ d → (S d).trace = 0)
    {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : (d : ℕ) → Measure (Ω d))
    (X : (d : ℕ) → Ω d → EuclideanSpace ℝ (Fin d))
    (hX : ∀ d, 2 ≤ d →
      ProbabilityTheory.HasLaw (X d) ((binghamMeasure d (S d)).map Subtype.val) (P d)) :
    (fun d : ℕ ↦
      ‖TauCeti.covMatrix (Measure.map (X d) (P d)) -
        ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          (2 / ((d : ℝ) * ((d : ℝ) + 2))) • S d)‖) =O[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (-(3 - 2 * r) / 2) := by
  have hbase := bingham_cov_expansion_l2_m3 hγ0 hr1 S hS hnorm P X hX
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with d hd
  simp only [htrace d hd, mul_zero, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]

/-! ### Section 4 Cutoff Criterion, Non-Vacuity, and Asymptotic Counterexample -/

/-- Section 4 cutoff criterion (`main.tex`, line 508): if the maximum of the Proposition
`prop_Ck_series_tail_bound` and Proposition `prop_termwise_diff` remainder bounds is at most
$\varepsilon$, then both $|R_m(S)| \le \varepsilon$ and $\|\nabla R_m(S)\|_F \le \varepsilon$. -/
theorem bingham_cutoff_criterion {d m : ℕ} (hd2 : 2 ≤ d) (hm : 2 ≤ m)
    {γ0 r ε : ℝ} (hγ0 : 0 < γ0) (hr1 : r < 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (hnorm : ‖S‖ ≤ γ0 * (d : ℝ) ^ (r / 2))
    (hd : (2 * gamma2 γ0 ^ 2) ^ (1 / (1 - r)) ≤ (d : ℝ))
    (hmax :
      max
        ((gamma3 * gamma2 γ0 ^ m / Real.sqrt ((m + 1).factorial : ℝ)) *
          (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2))
        ((Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) / Real.sqrt ((m - 1).factorial : ℝ)) *
          (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2)) ≤ ε) :
    |binghamTailRemainder d m S| ≤ ε ∧ ‖binghamGradTailRemainder d m S‖ ≤ ε :=
  ⟨(binghamTailRemainder_abs_le hd2 (by omega : 1 ≤ m) hγ0 hr1 hS hnorm hd).trans
      ((le_max_left _ _).trans hmax),
   (binghamGradTailRemainder_frobNorm_le hd2 hm hγ0 hr1 hS hnorm hd).trans
      ((le_max_right _ _).trans hmax)⟩

/-- Non-vacuous joint instantiation of Theorem `th_cov_matrix` on the rank-1 symmetric matrix
family $E_{0,0}$ with Bingham-distributed coordinate maps on $\mathcal{S}^{d-1}$. -/
theorem bingham_cov_asymptotic_nonvacuous (l m : ℕ) (hl : 2 ≤ l) (hm : 2 ≤ m) :
    let S : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ := fun d ↦
      Matrix.of fun i j : Fin d ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
    (∀ d, 2 ≤ d → S d ≠ 0) ∧
    (∀ d, 2 ≤ d → (S d).IsSymm) ∧
    (∀ d, 2 ≤ d → ‖S d‖ ≤ 1 * (d : ℝ) ^ ((0 : ℝ) / 2)) ∧
    (∀ d, 2 ≤ d → IsProbabilityMeasure (binghamMeasure d (S d))) ∧
    (∀ d, 2 ≤ d →
      ProbabilityTheory.HasLaw (Subtype.val : UnitSphere d → EuclideanSpace ℝ (Fin d))
        ((binghamMeasure d (S d)).map Subtype.val) (binghamMeasure d (S d))) ∧
    (fun d : ℕ ↦
      ‖TauCeti.covMatrix ((binghamMeasure d (S d)).map Subtype.val) -
        (1 - ∑ j ∈ Finset.Ico 1 l,
          (risingFactorial (1 / 2) j / risingFactorial ((d : ℝ) / 2) j) *
            (zonalPolyOnePart j (S d) / (j.factorial : ℝ))) •
          (∑ k ∈ Finset.Ico 1 m,
            ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
              zonalPolyGradOnePart k (S d))‖) =O[Filter.atTop]
      fun d : ℕ ↦
        (d : ℝ) ^ (-((1 / 2 : ℝ) * min (3 - 2 * (0 : ℝ))
          (1 + ((m - 1 : ℕ) : ℝ) * (1 - (0 : ℝ))))) := by
  intro S
  have hne : ∀ d, 2 ≤ d → S d ≠ 0 := by
    intro d hd h0
    have h00 := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [S] at h00
  have hS : ∀ d, 2 ≤ d → (S d).IsSymm := by
    intro d _
    ext a b
    simp only [S, Matrix.transpose_apply, Matrix.of_apply]
    grind
  have hnorm : ∀ d, 2 ≤ d → ‖S d‖ ≤ 1 * (d : ℝ) ^ ((0 : ℝ) / 2) := by
    intro d hd
    have hd_pos : 0 < d := by omega
    rw [zero_div, Real.rpow_zero, mul_one, Matrix.frobenius_norm_def]
    have hsum1 :
        (∑ i : Fin d, ∑ j : Fin d, ‖S d i j‖ ^ (2 : ℝ)) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
      · rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
        · simp [S]
        · intro j _ hj
          have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [S, hjv]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hiv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [S, hiv]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum1, Real.one_rpow]
  have hprob : ∀ d, 2 ≤ d → IsProbabilityMeasure (binghamMeasure d (S d)) := by
    intro d hd
    have : NeZero d := ⟨by omega⟩
    infer_instance
  have hlaw : ∀ d, 2 ≤ d →
      ProbabilityTheory.HasLaw (Subtype.val : UnitSphere d → EuclideanSpace ℝ (Fin d))
        ((binghamMeasure d (S d)).map Subtype.val) (binghamMeasure d (S d)) :=
    fun _ _ ↦ ⟨measurable_subtype_coe.aemeasurable, rfl⟩
  have hexp := bingham_cov_asymptotic_expansion hl hm zero_lt_one zero_lt_one
    S hS hnorm (Ω := fun d ↦ UnitSphere d) (fun d ↦ binghamMeasure d (S d))
    (fun _ ↦ Subtype.val) hlaw
  refine ⟨hne, hS, hnorm, hprob, hlaw, ?_⟩
  simpa only [Measure.map_id] using hexp

/-- Asymptotic counterexample showing that the unnumbered display in Section 3
(`main.tex`, line 352) with $-\frac{2}{d+2}(\mathrm{tr}\,\Sigma) I_d$ fails even up to
$O(d^{-(3-2r)/2})$ under all standing hypotheses ($d \ge 2$, $\Sigma_d$ symmetric,
$\|\Sigma_d\|_F \le \gamma_0 d^{r/2}$, $X_d \sim \mathrm{Bingham}(\Sigma_d)$, for every $r < 1$
and in particular every $r \in [0, 1)$). Taking $\Sigma_d = d^{-(1-r)/2} I_d$ gives
$\|\Sigma_d\|_F = d^{r/2}$ while the discrepancy between the line 352 formula and the corrected
expansion `bingham_cov_expansion_l2_m3` has Frobenius norm $\ge d^{r/2}$ for $d \ge 3$. -/
theorem erratum_l2_m3_asymptotic_counterexample {r : ℝ} (hr1 : r < 1) :
    let S : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ :=
      fun d ↦ ((d : ℝ) ^ (-(1 - r) / 2)) • (1 : Matrix (Fin d) (Fin d) ℝ)
    let line352Approx : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ := fun d ↦
      (1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        ((2 / ((d : ℝ) + 2)) * (S d).trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 / ((d : ℝ) * ((d : ℝ) + 2))) • S d -
        ((1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * (S d).trace ^ 2) •
          (1 : Matrix (Fin d) (Fin d) ℝ) -
        ((2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * (S d).trace) • S d
    (∀ d, 2 ≤ d → (S d).IsSymm) ∧
    (∀ d, 2 ≤ d → ‖S d‖ ≤ 1 * (d : ℝ) ^ (r / 2)) ∧
    ¬ ((fun d : ℕ ↦
        ‖TauCeti.covMatrix ((binghamMeasure d (S d)).map Subtype.val) -
          line352Approx d‖) =O[Filter.atTop]
        fun d : ℕ ↦ (d : ℝ) ^ (-(3 - 2 * r) / 2)) := by
  intro S line352Approx
  have hS : ∀ d, 2 ≤ d → (S d).IsSymm := fun d _ ↦ by
    dsimp only [S]
    exact Matrix.IsSymm.smul Matrix.isSymm_one _
  have hnorm : ∀ d, 2 ≤ d → ‖S d‖ ≤ 1 * (d : ℝ) ^ (r / 2) := fun d hd ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hone_norm : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = (d : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖₊ = NNReal.sqrt d := by
        simpa using (Matrix.frobenius_nnNorm_one (n := Fin d) (α := ℝ))
      have h2 := congrArg NNReal.toReal h1
      simpa [Real.sqrt_eq_rpow] using h2
    rw [show S d = ((d : ℝ) ^ (-(1 - r) / 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) from rfl,
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _), hone_norm,
      ← Real.rpow_add hd_pos, one_mul]
    exact le_of_eq (congrArg ((d : ℝ) ^ ·) (by ring))
  refine ⟨hS, hnorm, ?_⟩
  intro hO
  let correctedApprox : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ := fun d ↦
    (1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      ((2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * (S d).trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (2 / ((d : ℝ) * ((d : ℝ) + 2))) • S d -
      ((1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * (S d).trace ^ 2) •
        (1 : Matrix (Fin d) (Fin d) ℝ) -
      ((2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * (S d).trace) • S d
  have hcorr := bingham_cov_expansion_l2_m3 zero_lt_one hr1 S hS hnorm
    (Ω := fun d ↦ UnitSphere d) (fun d ↦ binghamMeasure d (S d)) (fun _ ↦ Subtype.val)
    (fun _ _ ↦ ⟨measurable_subtype_coe.aemeasurable, rfl⟩)
  have hcorr' : (fun d : ℕ ↦
      ‖TauCeti.covMatrix ((binghamMeasure d (S d)).map Subtype.val) -
        correctedApprox d‖) =O[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (-(3 - 2 * r) / 2) := by
    simpa only [Measure.map_id] using hcorr
  have hdiffO : (fun d : ℕ ↦ ‖correctedApprox d - line352Approx d‖) =O[Filter.atTop]
      fun d : ℕ ↦ (d : ℝ) ^ (-(3 - 2 * r) / 2) := by
    let cov : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ :=
      fun d ↦ TauCeti.covMatrix ((binghamMeasure d (S d)).map Subtype.val)
    have hsum := hcorr'.add hO
    refine isBigO_iff.mpr ?_
    obtain ⟨C, hC⟩ := isBigO_iff.mp hsum
    refine ⟨C, ?_⟩
    filter_upwards [hC] with d hd
    have h0 : correctedApprox d - line352Approx d =
        (cov d - line352Approx d) - (cov d - correctedApprox d) :=
      (sub_sub_sub_cancel_left _ _ _).symm
    have htri : ‖correctedApprox d - line352Approx d‖ ≤
        ‖cov d - correctedApprox d‖ + ‖cov d - line352Approx d‖ := by
      rw [h0, add_comm]
      exact norm_sub_le (cov d - line352Approx d) (cov d - correctedApprox d)
    have hnn : 0 ≤ ‖cov d - correctedApprox d‖ + ‖cov d - line352Approx d‖ := by positivity
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    rw [Real.norm_of_nonneg hnn] at hd
    exact htri.trans hd
  obtain ⟨C, hC⟩ := isBigO_iff.mp hdiffO
  have hgrow : ∃ d : ℕ, 3 ≤ d ∧ C * (d : ℝ) ^ (-(3 - 2 * r) / 2) < (d : ℝ) ^ (r / 2) ∧
      ‖correctedApprox d - line352Approx d‖ ≤ C * ‖(d : ℝ) ^ (-(3 - 2 * r) / 2)‖ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    let d : ℕ := max 3 (max N (Nat.ceil (max C 1)))
    have hNd := hN d (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hNd
    refine ⟨d, le_max_left _ _, ?_, hNd⟩
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_max_left 3 _ : 3 ≤ d)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hdC : C ≤ (d : ℝ) :=
      (le_max_left C 1).trans ((Nat.le_ceil _).trans (by
        exact_mod_cast (le_trans (le_max_right _ _) (le_max_right 3 _) :
          Nat.ceil (max C 1) ≤ d)))
    have hexp_lt : (d : ℝ) ^ (1 - (3 - 2 * r) / 2) < (d : ℝ) ^ (r / 2) := by
      refine Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < (d : ℝ)) ?_
      linarith
    calc
      C * (d : ℝ) ^ (-(3 - 2 * r) / 2) ≤ (d : ℝ) * (d : ℝ) ^ (-(3 - 2 * r) / 2) := by
        gcongr
      _ = (d : ℝ) ^ (1 - (3 - 2 * r) / 2) := by
        conv_lhs => lhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]
        ring_nf
      _ < (d : ℝ) ^ (r / 2) := hexp_lt
  rcases hgrow with ⟨d, hd3, hClt, hCd⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by linarith
  have hone_norm : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = (d : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖₊ = NNReal.sqrt d := by
      simpa using (Matrix.frobenius_nnNorm_one (n := Fin d) (α := ℝ))
    have h2 := congrArg NNReal.toReal h1
    simpa [Real.sqrt_eq_rpow] using h2
  have htr : (S d).trace = (d : ℝ) ^ (-(1 - r) / 2) * (d : ℝ) := by
    simp [S, Matrix.trace_smul, smul_eq_mul]
  have hsub_eq : correctedApprox d - line352Approx d =
      (2 * ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 2)) * (S d).trace) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    dsimp only [correctedApprox, line352Approx]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hd_ne, hd2_ne]
    ring
  have hcoeff_pos : 0 ≤ 2 * ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 2)) * (S d).trace := by
    have hd3r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    rw [htr]
    have hnum : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hnorm_exact : ‖correctedApprox d - line352Approx d‖ =
      2 * ((d : ℝ) ^ 2 - 1) / ((d : ℝ) * ((d : ℝ) + 2)) * (d : ℝ) ^ (r / 2) := by
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg hcoeff_pos, hone_norm, htr]
    have hrpow : (d : ℝ) ^ (-(1 - r) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) = (d : ℝ) ^ (r / 2) := by
      rw [← Real.rpow_add hd_pos]
      congr 1
      ring
    calc
      2 * ((d : ℝ) ^ 2 - 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 2)) *
          ((d : ℝ) ^ (-(1 - r) / 2) * (d : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 2)
          = (2 * ((d : ℝ) ^ 2 - 1) / ((d : ℝ) * ((d : ℝ) + 2))) *
              ((d : ℝ) ^ (-(1 - r) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by
            field_simp [hd_ne, hd2_ne]
      _ = 2 * ((d : ℝ) ^ 2 - 1) / ((d : ℝ) * ((d : ℝ) + 2)) * (d : ℝ) ^ (r / 2) := by
            rw [hrpow]
  have hge1 : 1 ≤ 2 * ((d : ℝ) ^ 2 - 1) / ((d : ℝ) * ((d : ℝ) + 2)) := by
    have hd3r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hnorm_lb : (d : ℝ) ^ (r / 2) ≤ ‖correctedApprox d - line352Approx d‖ := by
    rw [hnorm_exact]
    calc
      (d : ℝ) ^ (r / 2) = 1 * (d : ℝ) ^ (r / 2) := (one_mul _).symm
      _ ≤ 2 * ((d : ℝ) ^ 2 - 1) / ((d : ℝ) * ((d : ℝ) + 2)) * (d : ℝ) ^ (r / 2) := by
        gcongr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _)] at hCd
  linarith

end Papers.arxiv_2303_10290
