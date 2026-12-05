module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Serdyuk, Tetiana Stepaniuk,
   "Uniform approximations by Fourier sums on the sets of convolutions of periodic functions of
   high smoothness", arXiv:2301.02017, https://arxiv.org/abs/2301.02017. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02017.AnalyticClasses
public import Papers.arxiv_2301_02017.SmoothClasses

/-!
# Lebesgue-Type Inequalities and Extremal Equalities Across Function Classes

This module formalizes Section 5 of `arXiv:2301.02017`, deriving
Lebesgue-type uniform deviation inequalities and matching extremal equalities from Theorem 2
(`theorem2_ineq` and `theorem2_eq`) together with the series asymptotics of Sections 3 and 4:

* `corollary_r_gt_one_ineq`, `corollary_r_gt_one_eq`, and `corollary_r_gt_one`
  (, `\eqref{corrolary_r>1_Ineq1}`, `\eqref{corrolary_r>1_Eq}`) for
  generalized Poisson classes $C^{\alpha, r}_\beta L_1$ with $r > 1$ and $\alpha > 0$.
* `corollary_r_eq_one_ineq`, `corollary_r_eq_one_eq`, and `corollary_r_eq_one`
  (, `\eqref{corrolary_r=1_Ineq1}`, `\eqref{corrolary_r=1_Eq}`) for
  classical Poisson classes $C^{\alpha, 1}_\beta L_1$ with $\alpha > 0$.
* `theorem_lebesgue_inequality_M_ineq`, `theorem_lebesgue_inequality_M_eq`, and
  `theorem_lebesgue_inequality_M` (,
  `\eqref{Theorem_Lebesgue_Inequality_M_Ineq1}`, `\eqref{Theorem_Lebesgue_Inequality_M_Eq}`) for
  smooth convex classes $C^\psi_\beta L_1$ with $\psi \in \mathfrak{M}$ and repaired parameter
  bounds $0 \le \xi_3 \le 1/\pi$, $0 \le \xi_4 \le 4/(3\pi)$.
* `corollary_r_lt_one_ineq`, `corollary_r_lt_one_eq`, and `corollary_r_lt_one`
  (, `\eqref{corrolary_r<1_Ineq1}`, `\eqref{corrolary_r<1_Eq}`) for
  generalized Poisson classes $C^{\alpha, r}_\beta L_1$ with $0 < r < 1$ and $\alpha > 0$.
* `corollary_Dq_ineq`, `corollary_Dq_eq`, and `corollary_Dq`
  (, `\eqref{corrolary_Dq_Ineq1}`, `\eqref{corrolary_Dq_Eq}`) for
  d'Alembert classes $C^\psi_\beta L_1$ with $\psi \in \mathcal{D}_q$, $0 < q < 1$.

## Source correspondence

* `main.tex` (`arXiv:2301.02017`, Section 5,
  –).

## Formalization Notes

* Line 1660 swaps the upper bounds for $\xi_3$ and
  $\xi_4$; see `README.md#formalization-notes` and
  `erratum_lebesgue_M_swapped_counterexample` in `Errata.lean`. `theorem_lebesgue_inequality_M`
  uses the repaired sharp bounds `0 ≤ ξ₃ ≤ 1 / π` and `0 ≤ ξ₄ ≤ 4 / (3 * π)`.
* Line 1556 prints `\alpha > 1` while line 1552 notes `\alpha > 0`; `corollary_r_gt_one` holds
  under the natural condition `0 < α`. Line 1629 prints `\eqref{Varepselon_n_Dq}` in place of
  `\eqref{Number_n_Dq}`.
-/

namespace Papers.arxiv_2301_02017

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Finset Real

public section

local instance instFactTwoPiPosLebesgue : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Generalized Poisson Classes $C^{\alpha, r}_\beta L_1$ with $r > 1$ -/

private lemma generalizedPoisson_r_gt_one_props {α r : ℝ} (hα : 0 < α) (hr : 1 < r) :
    (∀ k : ℕ, 1 ≤ k → 0 ≤ generalizedPoissonSeq α r k) ∧
      (Summable fun k : ℕ ↦ (k : ℝ) * generalizedPoissonSeq α r k) ∧
      Summable (generalizedPoissonSeq α r) := by
  have hmem := generalizedPoissonSeq_mem_dAlembertClass_zero hα hr
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ generalizedPoissonSeq α r k := fun k _ ↦ by
    rw [generalizedPoissonSeq_apply]; exact (Real.exp_pos _).le
  have hsum := dAlembertClass.summable_nat_mul le_rfl zero_lt_one hmem
  exact ⟨hnonneg, hsum, summable_of_nat_mul_summable hnonneg hsum⟩

private lemma generalizedPoisson_r_gt_one_tail_rem {α r : ℝ} (hα : 0 < α) (hr : 1 < r)
    {n : ℕ} (hn : 1 ≤ n) (hbound : (3 / (α * r)) ^ (1 / r) - 1 ≤ (n : ℝ)) :
    (∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1) ≤
      3 * Real.exp (-α * (n : ℝ) ^ r) * Real.exp (-α * (n : ℝ) ^ (r - 1)) *
        (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))) ∧
    ((1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n) ≤
      3 * Real.exp (-α * (n : ℝ) ^ r) * Real.exp (-α * (n : ℝ) ^ (r - 1)) *
        (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))) := by
  obtain ⟨hnonneg, hsum, hψ⟩ := generalizedPoisson_r_gt_one_props hα hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htail_bd := generalizedPoisson_tail_bound hα hr hn hbound
  have hexp_le : Real.exp (-α * r * (n : ℝ) ^ (r - 1)) ≤
      Real.exp (-α * (n : ℝ) ^ (r - 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hpow_nn : 0 ≤ (n : ℝ) ^ (r - 1) := Real.rpow_nonneg hn_pos.le _
    calc -α * r * (n : ℝ) ^ (r - 1) = -(α * r * (n : ℝ) ^ (r - 1)) := by ring
      _ ≤ -(α * (n : ℝ) ^ (r - 1)) :=
          neg_le_neg (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hα.le hr.le) hpow_nn)
      _ = -α * (n : ℝ) ^ (r - 1) := by ring
  have hfac_pos : 0 ≤ 3 * Real.exp (-α * (n : ℝ) ^ r) *
      (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2))) := by
    have hp : 0 < ((n : ℝ) + 1) ^ (r - 2) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hupper : (1 / (n : ℝ)) *
        ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1) ≤
      3 * Real.exp (-α * (n : ℝ) ^ r) * Real.exp (-α * (n : ℝ) ^ (r - 1)) *
        (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2))) := by
    calc (1 / (n : ℝ)) *
          ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1)
        ≤ 3 * Real.exp (-α * (n : ℝ) ^ r) * Real.exp (-α * r * (n : ℝ) ^ (r - 1)) *
            (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2))) := htail_bd
      _ = 3 * Real.exp (-α * (n : ℝ) ^ r) *
            (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2))) *
            Real.exp (-α * r * (n : ℝ) ^ (r - 1)) := by ring
      _ ≤ 3 * Real.exp (-α * (n : ℝ) ^ r) *
            (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2))) *
            Real.exp (-α * (n : ℝ) ^ (r - 1)) := mul_le_mul_of_nonneg_left hexp_le hfac_pos
      _ = 3 * Real.exp (-α * (n : ℝ) ^ r) * Real.exp (-α * (n : ℝ) ^ (r - 1)) *
            (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2))) := by ring
  have hs1 : Summable fun k : ℕ ↦ generalizedPoissonSeq α r (k + n + 1) :=
    ((summable_nat_add_iff (n + 1)).mpr hψ).congr fun k ↦ by rw [Nat.add_assoc]
  have hs_kn1 : Summable fun k : ℕ ↦
      ((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1) :=
    ((summable_nat_add_iff (n + 1)).mpr hsum).congr fun k ↦ by rw [Nat.add_assoc]
  have hs2 : Summable fun k : ℕ ↦ (k : ℝ) * generalizedPoissonSeq α r (k + n) :=
    summable_mul_shift_of_nat_mul_summable hnonneg hsum n
  have hfirst : ∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1) ≤
      (1 / (n : ℝ)) *
        ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1) := by
    have hpt : ∀ k : ℕ, generalizedPoissonSeq α r (k + n + 1) ≤
        (1 / (n : ℝ)) * (((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1)) := by
      intro k
      rw [← mul_assoc]
      have h1 : (1 : ℝ) ≤ (1 / (n : ℝ)) * ((k + n + 1 : ℕ) : ℝ) := by
        rw [one_div_mul_eq_div, one_le_div hn_pos]
        exact_mod_cast (by omega : n ≤ k + n + 1)
      exact le_mul_of_one_le_left (hnonneg _ (by omega)) h1
    rw [← tsum_mul_left]
    exact hs1.tsum_le_tsum hpt (hs_kn1.mul_left _)
  have hsecond : (1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n) ≤
      (1 / (n : ℝ)) *
        ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hs2.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add]
    have hs2_shift : Summable fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * generalizedPoissonSeq α r (k + n + 1) :=
      ((summable_nat_add_iff 1).mpr hs2).congr fun k ↦ by
        rw [show k + 1 + n = k + n + 1 by omega]
    refine (tsum_congr fun k ↦ ?_).trans_le (hs2_shift.tsum_le_tsum (fun k ↦ ?_) hs_kn1)
    · rw [show k + 1 + n = k + n + 1 by omega]
    · have hcoeff : ((k + 1 : ℕ) : ℝ) ≤ ((k + n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ k + n + 1)
      exact mul_le_mul_of_nonneg_right hcoeff (hnonneg _ (by omega))
  exact ⟨hfirst.trans hupper, hsecond.trans hupper⟩

/-- Inequality part `\eqref{corrolary_r>1_Ineq1}` of Corollary `\ref{corrolary_r>1}`:
for `1 < r`, `0 < α`, `β : ℝ`, `1 ≤ n` with `(3 / (α * r)) ^ (1 / r) - 1 ≤ n`, and
`f ∈ C^{α, r}_β L₁` with derivative `φ`,
`‖f - S_{n-1}(f)‖ ≤ exp(-α n^r) (1/π + C₁ exp(-α n^(r-1)) (1 + 1/(α r (n+1)^(r-2)))) E_n(φ)`
with `|C₁| ≤ 2`. -/
theorem corollary_r_gt_one_ineq {α r : ℝ} (hα : 0 < α) (hr : 1 < r) (β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hbound : (3 / (α * r)) ^ (1 / r) - 1 ≤ (n : ℝ))
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (generalizedPoissonSeq α r) β f φ) :
    ∃ C₁ : ℝ, |C₁| ≤ 2 ∧
      ‖f - fourierPartialSum (n - 1) f‖ ≤
        Real.exp (-α * (n : ℝ) ^ r) *
          (1 / Real.pi + C₁ * Real.exp (-α * (n : ℝ) ^ (r - 1)) *
            (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))) * bestL1TrigError n φ := by
  obtain ⟨hnonneg, hsum, hψ⟩ := generalizedPoisson_r_gt_one_props hα hr
  have hineq := theorem2_ineq hnonneg hsum β hn hfφ
  obtain ⟨hrem1, _⟩ := generalizedPoisson_r_gt_one_tail_rem hα hr hn hbound
  let E₁ : ℝ := Real.exp (-α * (n : ℝ) ^ r)
  let E₂ : ℝ := Real.exp (-α * (n : ℝ) ^ (r - 1)) * (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))
  have hE₁_pos : 0 < E₁ := Real.exp_pos _
  have hE₂_pos : 0 < E₂ := by
    have hp : 0 < ((n : ℝ) + 1) ^ (r - 2) := Real.rpow_pos_of_pos (by positivity) _
    exact mul_pos (Real.exp_pos _) (by positivity)
  let T : ℝ := (1 / Real.pi) * ∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1)
  have hT_nn : 0 ≤ T := mul_nonneg (by positivity) (tsum_nonneg fun k ↦ hnonneg _ (by omega))
  have hT_le : T ≤ 2 * (E₁ * E₂) := by
    have hpi2 : (3 : ℝ) / Real.pi ≤ 2 :=
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    have hrem1' : ∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1) ≤ 3 * E₁ * E₂ :=
      hrem1.trans_eq (by dsimp only [E₁, E₂]; ring)
    calc T ≤ (1 / Real.pi) * (3 * E₁ * E₂) := mul_le_mul_of_nonneg_left hrem1' (by positivity)
      _ = (3 / Real.pi) * (E₁ * E₂) := by ring
      _ ≤ 2 * (E₁ * E₂) := mul_le_mul_of_nonneg_right hpi2 (mul_pos hE₁_pos hE₂_pos).le
  refine ⟨T / (E₁ * E₂), ?_, ?_⟩
  · rw [abs_of_nonneg (div_nonneg hT_nn (mul_pos hE₁_pos hE₂_pos).le),
      div_le_iff₀ (mul_pos hE₁_pos hE₂_pos)]
    exact hT_le
  · refine hineq.trans_eq ?_
    have hsplit : ∑' k : ℕ, generalizedPoissonSeq α r (k + n) =
        generalizedPoissonSeq α r n + ∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1) := by
      have hs : Summable fun k : ℕ ↦ generalizedPoissonSeq α r (k + n) :=
        (summable_nat_add_iff n).mpr hψ
      rw [hs.tsum_eq_zero_add, zero_add]
      congr 1
      exact tsum_congr fun k ↦ by rw [show k + 1 + n = k + n + 1 by omega]
    rw [hsplit]
    have hψn : generalizedPoissonSeq α r n = E₁ := generalizedPoissonSeq_apply α r n
    have hpi_eq : (1 / Real.pi) * (generalizedPoissonSeq α r n +
          ∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1)) =
        E₁ * (1 / Real.pi + (T / (E₁ * E₂)) * E₂) := by
      rw [hψn]
      dsimp only [T]
      field_simp [hE₁_pos.ne', hE₂_pos.ne', Real.pi_ne_zero]
    rw [hpi_eq]
    dsimp only [E₁, E₂]
    ring_nf

/-- Extremal equality part `\eqref{corrolary_r>1_Eq}` of Corollary `\ref{corrolary_r>1}`:
for `1 < r`, `0 < α`, `β : ℝ`, `1 ≤ n` with `(3 / (α * r)) ^ (1 / r) - 1 ≤ n`, and
`f ∈ C^{α, r}_β L₁` with derivative `φ`, there exists `ℱ ∈ C^{α, r}_β L₁` with derivative `Φ`
satisfying `E_n(Φ)_{L₁} = E_n(φ)_{L₁}` and attaining
`‖ℱ - S_{n-1}(ℱ)‖ = exp(-α n^r) (1/π + C₂ exp(-α n^(r-1)) (1 + 1/(α r (n+1)^(r-2)))) E_n(φ)`
with `|C₂| ≤ 8`. -/
theorem corollary_r_gt_one_eq {α r : ℝ} (hα : 0 < α) (hr : 1 < r) (β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hbound : (3 / (α * r)) ^ (1 / r) - 1 ≤ (n : ℝ))
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (generalizedPoissonSeq α r) β f φ) :
    ∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (C₂ : ℝ),
      IsPsiBetaDeriv (generalizedPoissonSeq α r) β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      |C₂| ≤ 8 ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        Real.exp (-α * (n : ℝ) ^ r) *
          (1 / Real.pi + C₂ * Real.exp (-α * (n : ℝ) ^ (r - 1)) *
            (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))) * bestL1TrigError n φ := by
  obtain ⟨hnonneg, hsum, hψ⟩ := generalizedPoisson_r_gt_one_props hα hr
  have htail : 0 < generalizedPoissonSeq α r n →
      ∃ k : ℕ, n < k ∧ 0 < generalizedPoissonSeq α r k := fun _ ↦
    ⟨n + 1, by omega, by rw [generalizedPoissonSeq_apply]; exact Real.exp_pos _⟩
  obtain ⟨ℱ, Φ, ξ, hℱΦ, hbest, hξ, heq⟩ := theorem2_eq hnonneg hsum β hn htail hfφ
  obtain ⟨hrem1, hrem2⟩ := generalizedPoisson_r_gt_one_tail_rem hα hr hn hbound
  let E₁ : ℝ := Real.exp (-α * (n : ℝ) ^ r)
  let E₂ : ℝ := Real.exp (-α * (n : ℝ) ^ (r - 1)) * (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))
  have hE₁_pos : 0 < E₁ := Real.exp_pos _
  have hE₂_pos : 0 < E₂ := by
    have hp : 0 < ((n : ℝ) + 1) ^ (r - 2) := Real.rpow_pos_of_pos (by positivity) _
    exact mul_pos (Real.exp_pos _) (by positivity)
  let T : ℝ := (1 / Real.pi) * (∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1)) +
    (ξ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n))
  have hT_abs : |T| ≤ 8 * (E₁ * E₂) := by
    have h1_nn : 0 ≤ ∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1) :=
      tsum_nonneg fun k ↦ hnonneg _ (by omega)
    have h2_nn : 0 ≤ (1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n) :=
      mul_nonneg (by positivity) (tsum_nonneg fun k ↦ by
        by_cases hk : k = 0
        · simp [hk]
        · exact mul_nonneg (Nat.cast_nonneg k) (hnonneg _ (by omega)))
    have hξ_abs : |ξ| ≤ 2 := abs_le.mpr ⟨hξ.1, hξ.2.trans (by norm_num)⟩
    have hpi_le : (1 / Real.pi) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) Real.two_le_pi
    have hrem1' : ∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1) ≤ 3 * E₁ * E₂ :=
      hrem1.trans_eq (by dsimp only [E₁, E₂]; ring)
    have hrem2' : (1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n) ≤
        3 * E₁ * E₂ := hrem2.trans_eq (by dsimp only [E₁, E₂]; ring)
    have hTeq : T = (1 / Real.pi) * (∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1)) +
        ξ * ((1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n)) := by
      dsimp only [T]; ring
    rw [hTeq]
    calc |(1 / Real.pi) * (∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1)) +
          ξ * ((1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n))|
        ≤ |(1 / Real.pi) * (∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1))| +
            |ξ * ((1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n))| :=
          abs_add_le _ _
      _ = (1 / Real.pi) * (∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1)) +
            |ξ| * ((1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n)) := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) h1_nn), abs_mul, abs_of_nonneg h2_nn]
      _ ≤ (1 / 2) * (3 * E₁ * E₂) + 2 * (3 * E₁ * E₂) :=
          add_le_add (mul_le_mul hpi_le hrem1' h1_nn (by positivity))
            (mul_le_mul hξ_abs hrem2' h2_nn (by positivity))
      _ = (15 / 2 : ℝ) * (E₁ * E₂) := by ring
      _ ≤ 8 * (E₁ * E₂) := by gcongr; norm_num
  refine ⟨ℱ, Φ, T / (E₁ * E₂), hℱΦ, hbest, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (mul_pos hE₁_pos hE₂_pos), div_le_iff₀ (mul_pos hE₁_pos hE₂_pos)]
    exact hT_abs
  · rw [heq]
    have hsplit : ∑' k : ℕ, generalizedPoissonSeq α r (k + n) =
        generalizedPoissonSeq α r n + ∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1) := by
      have hs : Summable fun k : ℕ ↦ generalizedPoissonSeq α r (k + n) :=
        (summable_nat_add_iff n).mpr hψ
      rw [hs.tsum_eq_zero_add, zero_add]
      congr 1
      exact tsum_congr fun k ↦ by rw [show k + 1 + n = k + n + 1 by omega]
    have hψn : generalizedPoissonSeq α r n = E₁ := generalizedPoissonSeq_apply α r n
    have hcoeff : (1 / Real.pi) * (∑' k : ℕ, generalizedPoissonSeq α r (k + n)) +
          (ξ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n)) =
        E₁ * (1 / Real.pi + (T / (E₁ * E₂)) * E₂) := by
      rw [hsplit, hψn]
      have hT_eq : (1 / Real.pi) * (E₁ + ∑' k : ℕ, generalizedPoissonSeq α r (k + n + 1)) +
          (ξ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α r (k + n)) =
          (1 / Real.pi) * E₁ + T := by
        dsimp only [T]; ring
      rw [hT_eq]
      field_simp [hE₁_pos.ne', hE₂_pos.ne']
    rw [hcoeff]
    dsimp only [E₁, E₂]
    ring_nf

/-- **Corollary `\ref{corrolary_r>1}`** (`\eqref{corrolary_r>1_Ineq1}`,
`\eqref{corrolary_r>1_Eq}`): combined Lebesgue-type inequality and extremal equality for
generalized Poisson classes $C^{\alpha, r}_\beta L_1$ with $r > 1$ and $\alpha > 0$. -/
theorem corollary_r_gt_one {α r : ℝ} (hα : 0 < α) (hr : 1 < r) (β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hbound : (3 / (α * r)) ^ (1 / r) - 1 ≤ (n : ℝ))
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (generalizedPoissonSeq α r) β f φ) :
    (∃ C₁ : ℝ, |C₁| ≤ 2 ∧
      ‖f - fourierPartialSum (n - 1) f‖ ≤
        Real.exp (-α * (n : ℝ) ^ r) *
          (1 / Real.pi + C₁ * Real.exp (-α * (n : ℝ) ^ (r - 1)) *
            (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))) * bestL1TrigError n φ) ∧
    (∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (C₂ : ℝ),
      IsPsiBetaDeriv (generalizedPoissonSeq α r) β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      |C₂| ≤ 8 ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        Real.exp (-α * (n : ℝ) ^ r) *
          (1 / Real.pi + C₂ * Real.exp (-α * (n : ℝ) ^ (r - 1)) *
            (1 + 1 / (α * r * ((n : ℝ) + 1) ^ (r - 2)))) * bestL1TrigError n φ) :=
  ⟨corollary_r_gt_one_ineq hα hr β hn hbound hfφ,
    corollary_r_gt_one_eq hα hr β hn hbound hfφ⟩

/-! ### 2. Classical Poisson Classes $C^{\alpha, 1}_\beta L_1$ ($r = 1$) -/

private lemma generalizedPoisson_one_sums {α : ℝ} (hα : 0 < α) (n : ℕ) :
    let q : ℝ := Real.exp (-α)
    (∑' k : ℕ, generalizedPoissonSeq α 1 (k + n)) = Real.exp (-α * (n : ℝ)) / (1 - q) ∧
    (∑' k : ℕ, (k : ℝ) * generalizedPoissonSeq α 1 (k + n)) =
      Real.exp (-α * (n : ℝ)) * (q / (1 - q) ^ 2) := by
  let q : ℝ := Real.exp (-α)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq0]
  have hseq : ∀ k : ℕ, generalizedPoissonSeq α 1 k = q ^ k := fun k ↦ by
    rw [generalizedPoissonSeq_apply, Real.rpow_one]
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hqn : Real.exp (-α * (n : ℝ)) = q ^ n := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  constructor
  · rw [show (fun k : ℕ ↦ generalizedPoissonSeq α 1 (k + n)) = fun k : ℕ ↦ q ^ n * q ^ k from
      funext fun k ↦ by rw [hseq (k + n), pow_add, mul_comm]]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, ← hqn, div_eq_mul_inv]
  · rw [show (fun k : ℕ ↦ (k : ℝ) * generalizedPoissonSeq α 1 (k + n)) =
        fun k : ℕ ↦ q ^ n * ((k : ℝ) * q ^ k) from
      funext fun k ↦ by rw [hseq (k + n), pow_add]; ring]
    rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hq_norm, ← hqn]

/-- Inequality part `\eqref{corrolary_r=1_Ineq1}` of Corollary `\ref{corrolary_r=1}`:
for `0 < α`, `β : ℝ`, `1 ≤ n`, and `f ∈ C^{α, 1}_β L₁` with derivative `φ`,
`‖f - S_{n-1}(f)‖ ≤ (1 / π) * (exp(-α n) / (1 - exp(-α))) * E_n(φ)`. -/
theorem corollary_r_eq_one_ineq {α : ℝ} (hα : 0 < α) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (generalizedPoissonSeq α 1) β f φ) :
    ‖f - fourierPartialSum (n - 1) f‖ ≤
      (1 / Real.pi) * (Real.exp (-α * (n : ℝ)) / (1 - Real.exp (-α))) * bestL1TrigError n φ := by
  have hq0 : 0 < Real.exp (-α) := Real.exp_pos _
  have hq1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ generalizedPoissonSeq α 1 k := fun k _ ↦ by
    rw [generalizedPoissonSeq_apply]; exact (Real.exp_pos _).le
  have hsum := dAlembertClass.summable_nat_mul hq0.le hq1
    (generalizedPoissonSeq_one_mem_dAlembertClass α)
  have hineq := theorem2_ineq hnonneg hsum β hn hfφ
  rw [(generalizedPoisson_one_sums hα n).1] at hineq
  exact hineq

/-- Extremal equality part `\eqref{corrolary_r=1_Eq}` of Corollary `\ref{corrolary_r=1}`:
for `0 < α`, `β : ℝ`, `1 ≤ n`, and `f ∈ C^{α, 1}_β L₁` with derivative `φ`, there exists
`ℱ ∈ C^{α, 1}_β L₁` with derivative `Φ` satisfying `E_n(Φ)_{L₁} = E_n(φ)_{L₁}` and
`‖ℱ - S_{n-1}(ℱ)‖ = exp(-α n) * (1 / (π (1 - exp(-α))) + (ξ / n) / (1 - exp(-α))^2) * E_n(φ)`
with `-2 ≤ ξ ≤ 0`. -/
theorem corollary_r_eq_one_eq {α : ℝ} (hα : 0 < α) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (generalizedPoissonSeq α 1) β f φ) :
    ∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (ξ : ℝ),
      IsPsiBetaDeriv (generalizedPoissonSeq α 1) β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      (-2 ≤ ξ ∧ ξ ≤ 0) ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        Real.exp (-α * (n : ℝ)) *
          (1 / (Real.pi * (1 - Real.exp (-α))) +
            (ξ / (n : ℝ)) * (1 / (1 - Real.exp (-α)) ^ 2)) * bestL1TrigError n φ := by
  let q : ℝ := Real.exp (-α)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ generalizedPoissonSeq α 1 k := fun k _ ↦ by
    rw [generalizedPoissonSeq_apply]; exact (Real.exp_pos _).le
  have hsum := dAlembertClass.summable_nat_mul hq0.le hq1
    (generalizedPoissonSeq_one_mem_dAlembertClass α)
  have htail : 0 < generalizedPoissonSeq α 1 n →
      ∃ k : ℕ, n < k ∧ 0 < generalizedPoissonSeq α 1 k := fun _ ↦
    ⟨n + 1, by omega, by rw [generalizedPoissonSeq_apply]; exact Real.exp_pos _⟩
  obtain ⟨ℱ, Φ, ξ₀, hℱΦ, hbest, hξ₀, heq⟩ := theorem2_eq hnonneg hsum β hn htail hfφ
  obtain ⟨hS1, hS2⟩ := generalizedPoisson_one_sums hα n
  refine ⟨ℱ, Φ, ξ₀ * q, hℱΦ, hbest, ⟨?_, ?_⟩, ?_⟩
  · nlinarith [hξ₀.1, hξ₀.2, hq0, hq1]
  · exact mul_nonpos_of_nonpos_of_nonneg hξ₀.2 hq0.le
  · rw [heq, hS1, hS2]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    rw [show (1 / Real.pi) * (Real.exp (-α * (n : ℝ)) / (1 - q)) +
          (ξ₀ / (n : ℝ)) * (Real.exp (-α * (n : ℝ)) * (q / (1 - q) ^ 2)) =
        Real.exp (-α * (n : ℝ)) *
          (1 / (Real.pi * (1 - q)) + (ξ₀ * q / (n : ℝ)) * (1 / (1 - q) ^ 2)) by
      field_simp [Real.pi_ne_zero, h1q]]

/-- **Corollary `\ref{corrolary_r=1}`** (`\eqref{corrolary_r=1_Ineq1}`,
`\eqref{corrolary_r=1_Eq}`): combined Lebesgue-type inequality and extremal equality for
classical Poisson classes $C^{\alpha, 1}_\beta L_1$ with $\alpha > 0$. -/
theorem corollary_r_eq_one {α : ℝ} (hα : 0 < α) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (generalizedPoissonSeq α 1) β f φ) :
    (‖f - fourierPartialSum (n - 1) f‖ ≤
      (1 / Real.pi) * (Real.exp (-α * (n : ℝ)) / (1 - Real.exp (-α))) * bestL1TrigError n φ) ∧
    (∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (ξ : ℝ),
      IsPsiBetaDeriv (generalizedPoissonSeq α 1) β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      (-2 ≤ ξ ∧ ξ ≤ 0) ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        Real.exp (-α * (n : ℝ)) *
          (1 / (Real.pi * (1 - Real.exp (-α))) +
            (ξ / (n : ℝ)) * (1 / (1 - Real.exp (-α)) ^ 2)) * bestL1TrigError n φ) :=
  ⟨corollary_r_eq_one_ineq hα β hn hfφ, corollary_r_eq_one_eq hα β hn hfφ⟩

/-! ### 3. Lebesgue-Type Theorem on Smooth Convex Classes $\mathfrak{M}$ -/

/-- Inequality part `\eqref{Theorem_Lebesgue_Inequality_M_Ineq1}` of Theorem
`\ref{Theorem_Lebesgue_Inequality_M}` (with repaired bounds from Erratum 2):
for `ψ ∈ smoothClassM` with `α` antitone and `λ` monotone on `[1, ∞)`, `β : ℝ`, `1 ≤ n`
satisfying `α(n) ≤ 1 / 4`, and `f ∈ C^ψ_β L₁` with derivative `φ`,
`‖f - S_{n-1}(f)‖ ≤ ψ(n) λ(n) (1 / π + ξ₃ / λ(n) + ξ₄ α(n)) E_n(φ)` with
`0 ≤ ξ₃ ≤ 1 / π` and `0 ≤ ξ₄ ≤ 4 / (3 * π)`. -/
theorem theorem_lebesgue_inequality_M_ineq {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici 1))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici 1))
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (fun k : ℕ ↦ ψ (k : ℝ)) β f φ) :
    ∃ ξ₃ ξ₄ : ℝ,
      (0 ≤ ξ₃ ∧ ξ₃ ≤ 1 / Real.pi) ∧
      (0 ≤ ξ₄ ∧ ξ₄ ≤ 4 / (3 * Real.pi)) ∧
      ‖f - fourierPartialSum (n - 1) f‖ ≤
        ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
          (1 / Real.pi + ξ₃ / lambdaChar ψ (n : ℝ) + ξ₄ * alphaChar ψ (n : ℝ)) *
          bestL1TrigError n φ := by
  have hpos := ((mem_smoothClassM_iff ψ).mp hψ).2.1
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ (k : ℝ) :=
    fun k hk ↦ (hpos (k : ℝ) (Nat.one_le_cast.mpr hk)).le
  obtain ⟨hsum_mul, Θ₄, Θ₅, _, _, hΘ₄, hΘ₅, _, _, hS1, _, _⟩ :=
    smoothClassMTail_series_asymp le_rfl (smoothClassM.mem_smoothClassMTail hψ le_rfl) hnonneg
      hα_anti hlam_mono (Nat.one_le_cast.mpr hn) hα_n
  have hineq := theorem2_ineq hnonneg hsum_mul β hn hfφ
  refine ⟨Θ₄ / Real.pi, Θ₅ / Real.pi,
    ⟨div_nonneg hΘ₄.1 Real.pi_pos.le, div_le_div_of_nonneg_right hΘ₄.2 Real.pi_pos.le⟩,
    ⟨div_nonneg hΘ₅.1 Real.pi_pos.le, ?_⟩, ?_⟩
  · calc Θ₅ / Real.pi ≤ (4 / 3) / Real.pi := div_le_div_of_nonneg_right hΘ₅.2 Real.pi_pos.le
      _ = 4 / (3 * Real.pi) := by ring
  · refine hineq.trans_eq ?_
    rw [hS1]
    ring

/-- Extremal equality part `\eqref{Theorem_Lebesgue_Inequality_M_Eq}` of Theorem
`\ref{Theorem_Lebesgue_Inequality_M}`: for `ψ ∈ smoothClassM` with `α` antitone and `λ` monotone
on `[1, ∞)`, `β : ℝ`, `1 ≤ n` satisfying `α(n) ≤ 1 / 4`, and `f ∈ C^ψ_β L₁` with derivative `φ`,
there exists `ℱ ∈ C^ψ_β L₁` with derivative `Φ` satisfying `E_n(Φ)_{L₁} = E_n(φ)_{L₁}` and
`‖ℱ - S_{n-1}(ℱ)‖ = ψ(n) λ(n) (1 / π + ξ₅ / λ(n) + ξ₆ α(n)) E_n(φ)` with
`-2 ≤ ξ₅ ≤ 2 + 1 / π` and `-8 ≤ ξ₆ ≤ (4 / 3) * (2 + 1 / π)`. -/
theorem theorem_lebesgue_inequality_M_eq {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici 1))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici 1))
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (fun k : ℕ ↦ ψ (k : ℝ)) β f φ) :
    ∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (ξ₅ ξ₆ : ℝ),
      IsPsiBetaDeriv (fun k : ℕ ↦ ψ (k : ℝ)) β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      (-2 ≤ ξ₅ ∧ ξ₅ ≤ 2 + 1 / Real.pi) ∧
      (-8 ≤ ξ₆ ∧ ξ₆ ≤ (4 / 3) * (2 + 1 / Real.pi)) ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
          (1 / Real.pi + ξ₅ / lambdaChar ψ (n : ℝ) + ξ₆ * alphaChar ψ (n : ℝ)) *
          bestL1TrigError n φ := by
  have hpos := ((mem_smoothClassM_iff ψ).mp hψ).2.1
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ (k : ℝ) :=
    fun k hk ↦ (hpos (k : ℝ) (Nat.one_le_cast.mpr hk)).le
  obtain ⟨hsum_mul, Θ₄, Θ₅, Θ₆, Θ₇, hΘ₄, hΘ₅, hΘ₆, hΘ₇, hS1, _, hshift⟩ :=
    smoothClassMTail_series_asymp le_rfl (smoothClassM.mem_smoothClassMTail hψ le_rfl) hnonneg
      hα_anti hlam_mono (Nat.one_le_cast.mpr hn) hα_n
  have htail : 0 < ψ (n : ℝ) → ∃ k : ℕ, n < k ∧ 0 < ψ (k : ℝ) := fun _ ↦
    ⟨n + 1, by omega, hpos ((n + 1 : ℕ) : ℝ) (Nat.one_le_cast.mpr (by omega))⟩
  obtain ⟨ℱ, Φ, ξ, hℱΦ, hbest, hξ, heq⟩ := theorem2_eq hnonneg hsum_mul β hn htail hfφ
  let ξ₅ : ℝ := Θ₄ / Real.pi + ξ * (Θ₆ - Θ₄)
  let ξ₆ : ℝ := Θ₅ / Real.pi + ξ * (Θ₇ - Θ₅)
  have hpi_inv : 0 < 1 / Real.pi := by positivity
  have hpi_ξ : 0 ≤ 1 / Real.pi - ξ := by linarith [hpi_inv, hξ.2]
  have hpi_ξ_hi : 1 / Real.pi - ξ ≤ 2 + 1 / Real.pi := by linarith [hξ.1]
  refine ⟨ℱ, Φ, ξ₅, ξ₆, hℱΦ, hbest, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have heq5 : ξ₅ = (1 / Real.pi - ξ) * Θ₄ + ξ * Θ₆ := by dsimp only [ξ₅]; ring
    rw [heq5]
    have h1 : 0 ≤ (1 / Real.pi - ξ) * Θ₄ := mul_nonneg hpi_ξ hΘ₄.1
    have h2 : -2 ≤ ξ * Θ₆ := by nlinarith [hξ.1, hξ.2, hΘ₆.1, hΘ₆.2]
    linarith
  · have heq5 : ξ₅ = (1 / Real.pi - ξ) * Θ₄ + ξ * Θ₆ := by dsimp only [ξ₅]; ring
    rw [heq5]
    have h1 : (1 / Real.pi - ξ) * Θ₄ ≤ 2 + 1 / Real.pi := by
      calc (1 / Real.pi - ξ) * Θ₄ ≤ (1 / Real.pi - ξ) * 1 :=
            mul_le_mul_of_nonneg_left hΘ₄.2 hpi_ξ
        _ = 1 / Real.pi - ξ := mul_one _
        _ ≤ 2 + 1 / Real.pi := hpi_ξ_hi
    have h2 : ξ * Θ₆ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξ.2 hΘ₆.1
    linarith
  · have heq6 : ξ₆ = (1 / Real.pi - ξ) * Θ₅ + ξ * Θ₇ := by dsimp only [ξ₆]; ring
    rw [heq6]
    have h1 : 0 ≤ (1 / Real.pi - ξ) * Θ₅ := mul_nonneg hpi_ξ hΘ₅.1
    have h2 : -8 ≤ ξ * Θ₇ := by nlinarith [hξ.1, hξ.2, hΘ₇.1, hΘ₇.2]
    linarith
  · have heq6 : ξ₆ = (1 / Real.pi - ξ) * Θ₅ + ξ * Θ₇ := by dsimp only [ξ₆]; ring
    rw [heq6]
    have h1 : (1 / Real.pi - ξ) * Θ₅ ≤ (4 / 3) * (2 + 1 / Real.pi) :=
      mul_le_mul hpi_ξ_hi hΘ₅.2 hΘ₅.1 (by positivity) |>.trans_eq (by ring)
    have h2 : ξ * Θ₇ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξ.2 hΘ₇.1
    linarith
  · rw [heq, show (ξ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ ((k + n : ℕ) : ℝ)) =
        ξ * ((1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * ψ ((k + n : ℕ) : ℝ)) from by ring, hS1, hshift]
    dsimp only [ξ₅, ξ₆]; ring

/-- **Theorem `\ref{Theorem_Lebesgue_Inequality_M}`**
(`\eqref{Theorem_Lebesgue_Inequality_M_Ineq1}`, `\eqref{Theorem_Lebesgue_Inequality_M_Eq}`):
combined Lebesgue-type inequality (with repaired sharp bounds `0 ≤ ξ₃ ≤ 1 / π`,
`0 ≤ ξ₄ ≤ 4 / (3 * π)`) and extremal equality on `smoothClassM`. -/
theorem theorem_lebesgue_inequality_M {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici 1))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici 1))
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (fun k : ℕ ↦ ψ (k : ℝ)) β f φ) :
    (∃ ξ₃ ξ₄ : ℝ,
      (0 ≤ ξ₃ ∧ ξ₃ ≤ 1 / Real.pi) ∧
      (0 ≤ ξ₄ ∧ ξ₄ ≤ 4 / (3 * Real.pi)) ∧
      ‖f - fourierPartialSum (n - 1) f‖ ≤
        ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
          (1 / Real.pi + ξ₃ / lambdaChar ψ (n : ℝ) + ξ₄ * alphaChar ψ (n : ℝ)) *
          bestL1TrigError n φ) ∧
    (∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (ξ₅ ξ₆ : ℝ),
      IsPsiBetaDeriv (fun k : ℕ ↦ ψ (k : ℝ)) β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      (-2 ≤ ξ₅ ∧ ξ₅ ≤ 2 + 1 / Real.pi) ∧
      (-8 ≤ ξ₆ ∧ ξ₆ ≤ (4 / 3) * (2 + 1 / Real.pi)) ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
          (1 / Real.pi + ξ₅ / lambdaChar ψ (n : ℝ) + ξ₆ * alphaChar ψ (n : ℝ)) *
          bestL1TrigError n φ) :=
  ⟨theorem_lebesgue_inequality_M_ineq hψ hα_anti hlam_mono β hn hα_n hfφ,
    theorem_lebesgue_inequality_M_eq hψ hα_anti hlam_mono β hn hα_n hfφ⟩

/-! ### 4. Generalized Poisson Classes $C^{\alpha, r}_\beta L_1$ with $0 < r < 1$ -/

private lemma generalizedPoisson_r_lt_one_alphaChar_le {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r)
    (hr1 : r < 1) {n : ℕ} (hn : 1 ≤ n) (hbound : (4 / (α * r)) ^ (1 / r) ≤ (n : ℝ)) :
    let ψ : ℝ → ℝ := fun t ↦ Real.exp (-α * t ^ r)
    ψ ∈ smoothClassM ∧
      (∀ t : ℝ, 1 ≤ t → lambdaChar ψ t = t ^ (1 - r) / (α * r)) ∧
      (∀ t : ℝ, 1 ≤ t → alphaChar ψ t = 1 / (α * r * t ^ r)) ∧
      MonotoneOn (lambdaChar ψ) (Set.Ici 1) ∧
      AntitoneOn (alphaChar ψ) (Set.Ici 1) ∧
      alphaChar ψ (n : ℝ) ≤ 1 / 4 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-α * t ^ r)
  obtain ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti⟩ := generalizedPoisson_smoothClassM hα hr0 hr1
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_r
  have hcond : 4 ≤ α * r * (n : ℝ) ^ r := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbound hr0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one,
      div_le_iff₀ (mul_pos hα hr0)] at hpow
    linarith
  have hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4 := by
    rw [hα_eq (n : ℝ) hn_r, div_le_div_iff₀
      (mul_pos (mul_pos hα hr0) (Real.rpow_pos_of_pos hn_pos r)) (by positivity)]
    linarith
  exact ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti, hα_n⟩

/-- Inequality part `\eqref{corrolary_r<1_Ineq1}` of Corollary `\ref{corrolary_r<1}`:
for `0 < r < 1`, `0 < α`, `β : ℝ`, `1 ≤ n` with `(4 / (α * r)) ^ (1 / r) ≤ n`, and
`f ∈ C^{α, r}_β L₁` with derivative `φ`,
`‖f - S_{n-1}(f)‖ ≤ exp(-α n^r) n^(1-r) (1/(π α r) + C₁ (1/((α r)^2 n^r) + 1/n^(1-r))) E_n(φ)`
with `|C₁| ≤ 1`. -/
theorem corollary_r_lt_one_ineq {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r) (hr1 : r < 1) (β : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hbound : (4 / (α * r)) ^ (1 / r) ≤ (n : ℝ))
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (generalizedPoissonSeq α r) β f φ) :
    ∃ C₁ : ℝ, |C₁| ≤ 1 ∧
      ‖f - fourierPartialSum (n - 1) f‖ ≤
        Real.exp (-α * (n : ℝ) ^ r) * (n : ℝ) ^ (1 - r) *
          (1 / (Real.pi * α * r) +
            C₁ * (1 / ((α * r) ^ 2 * (n : ℝ) ^ r) + 1 / (n : ℝ) ^ (1 - r))) *
          bestL1TrigError n φ := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-α * t ^ r)
  obtain ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti, hα_n⟩ :=
    generalizedPoisson_r_lt_one_alphaChar_le hα hr0 hr1 hn hbound
  have hseq : (fun k : ℕ ↦ ψ (k : ℝ)) = generalizedPoissonSeq α r :=
    funext fun k ↦ (generalizedPoissonSeq_apply α r k).symm
  have hfφ' : IsPsiBetaDeriv (fun k : ℕ ↦ ψ (k : ℝ)) β f φ := by rwa [hseq]
  obtain ⟨ξ₃, ξ₄, hξ₃, hξ₄, hineq⟩ :=
    theorem_lebesgue_inequality_M_ineq hmem hα_anti hlam_mono β hn hα_n hfφ'
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_r
  have h1_pos : 0 < (n : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos hn_pos (1 - r)
  have h2_pos : 0 < (α * r) ^ 2 * (n : ℝ) ^ r :=
    mul_pos (sq_pos_of_pos (mul_pos hα hr0)) (Real.rpow_pos_of_pos hn_pos r)
  let err : ℝ := 1 / ((α * r) ^ 2 * (n : ℝ) ^ r) + 1 / (n : ℝ) ^ (1 - r)
  have herr_pos : 0 < err := add_pos (one_div_pos.mpr h2_pos) (one_div_pos.mpr h1_pos)
  let C₁ : ℝ := (ξ₃ / (n : ℝ) ^ (1 - r) + ξ₄ / ((α * r) ^ 2 * (n : ℝ) ^ r)) / err
  refine ⟨C₁, ?_, ?_⟩
  · have hξ₃_le1 : ξ₃ ≤ 1 :=
      hξ₃.2.trans ((div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi]))
    have hξ₄_le1 : ξ₄ ≤ 1 := hξ₄.2.trans ((div_le_one (by positivity)).mpr
      (by linarith [Real.two_le_pi]))
    have hnum_nn : 0 ≤ ξ₃ / (n : ℝ) ^ (1 - r) + ξ₄ / ((α * r) ^ 2 * (n : ℝ) ^ r) :=
      add_nonneg (div_nonneg hξ₃.1 h1_pos.le) (div_nonneg hξ₄.1 h2_pos.le)
    have hnum_le : ξ₃ / (n : ℝ) ^ (1 - r) + ξ₄ / ((α * r) ^ 2 * (n : ℝ) ^ r) ≤ err := by
      calc ξ₃ / (n : ℝ) ^ (1 - r) + ξ₄ / ((α * r) ^ 2 * (n : ℝ) ^ r)
          ≤ 1 / (n : ℝ) ^ (1 - r) + 1 / ((α * r) ^ 2 * (n : ℝ) ^ r) := by gcongr
        _ = err := by dsimp only [err]; ring
    rw [abs_of_nonneg (div_nonneg hnum_nn herr_pos.le), div_le_one herr_pos]
    exact hnum_le
  · refine hineq.trans_eq ?_
    rw [hlam_eq (n : ℝ) hn_r, hα_eq (n : ℝ) hn_r]
    change Real.exp (-α * (n : ℝ) ^ r) * ((n : ℝ) ^ (1 - r) / (α * r)) *
        (1 / Real.pi + ξ₃ / ((n : ℝ) ^ (1 - r) / (α * r)) +
          ξ₄ * (1 / (α * r * (n : ℝ) ^ r))) * bestL1TrigError n φ =
      Real.exp (-α * (n : ℝ) ^ r) * (n : ℝ) ^ (1 - r) *
        (1 / (Real.pi * α * r) + C₁ * err) * bestL1TrigError n φ
    rw [show C₁ * err = ξ₃ / (n : ℝ) ^ (1 - r) + ξ₄ / ((α * r) ^ 2 * (n : ℝ) ^ r) from
      div_mul_cancel₀ _ herr_pos.ne']
    field_simp [hα.ne', hr0.ne', Real.pi_ne_zero, h1_pos.ne',
      (Real.rpow_pos_of_pos hn_pos r).ne']
    ring

/-- Extremal equality part `\eqref{corrolary_r<1_Eq}` of Corollary `\ref{corrolary_r<1}`:
for `0 < r < 1`, `0 < α`, `β : ℝ`, `1 ≤ n` with `(4 / (α * r)) ^ (1 / r) ≤ n`, and
`f ∈ C^{α, r}_β L₁` with derivative `φ`, there exists `ℱ ∈ C^{α, r}_β L₁` with derivative `Φ`
satisfying `E_n(Φ)_{L₁} = E_n(φ)_{L₁}` and attaining
`‖ℱ - S_{n-1}(ℱ)‖ = exp(-α n^r) n^(1-r) (1/(π α r) + C₂ (1/((α r)^2 n^r) + 1/n^(1-r))) E_n(φ)`
with `|C₂| ≤ 8`. -/
theorem corollary_r_lt_one_eq {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r) (hr1 : r < 1) (β : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hbound : (4 / (α * r)) ^ (1 / r) ≤ (n : ℝ))
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (generalizedPoissonSeq α r) β f φ) :
    ∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (C₂ : ℝ),
      IsPsiBetaDeriv (generalizedPoissonSeq α r) β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      |C₂| ≤ 8 ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        Real.exp (-α * (n : ℝ) ^ r) * (n : ℝ) ^ (1 - r) *
          (1 / (Real.pi * α * r) +
            C₂ * (1 / ((α * r) ^ 2 * (n : ℝ) ^ r) + 1 / (n : ℝ) ^ (1 - r))) *
          bestL1TrigError n φ := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-α * t ^ r)
  obtain ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti, hα_n⟩ :=
    generalizedPoisson_r_lt_one_alphaChar_le hα hr0 hr1 hn hbound
  have hseq : (fun k : ℕ ↦ ψ (k : ℝ)) = generalizedPoissonSeq α r :=
    funext fun k ↦ (generalizedPoissonSeq_apply α r k).symm
  have hfφ' : IsPsiBetaDeriv (fun k : ℕ ↦ ψ (k : ℝ)) β f φ := by rwa [hseq]
  obtain ⟨ℱ, Φ, ξ₅, ξ₆, hℱΦ', hbest, hξ₅, hξ₆, heq⟩ :=
    theorem_lebesgue_inequality_M_eq hmem hα_anti hlam_mono β hn hα_n hfφ'
  have hℱΦ : IsPsiBetaDeriv (generalizedPoissonSeq α r) β ℱ Φ := by rwa [← hseq]
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_r
  have h1_pos : 0 < (n : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos hn_pos (1 - r)
  have h2_pos : 0 < (α * r) ^ 2 * (n : ℝ) ^ r :=
    mul_pos (sq_pos_of_pos (mul_pos hα hr0)) (Real.rpow_pos_of_pos hn_pos r)
  let err : ℝ := 1 / ((α * r) ^ 2 * (n : ℝ) ^ r) + 1 / (n : ℝ) ^ (1 - r)
  have herr_pos : 0 < err := add_pos (one_div_pos.mpr h2_pos) (one_div_pos.mpr h1_pos)
  let C₂ : ℝ := (ξ₅ / (n : ℝ) ^ (1 - r) + ξ₆ / ((α * r) ^ 2 * (n : ℝ) ^ r)) / err
  refine ⟨ℱ, Φ, C₂, hℱΦ, hbest, ?_, ?_⟩
  · have hpi2 : 1 / Real.pi ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) Real.two_le_pi
    have hξ₅_abs : |ξ₅| ≤ 8 := abs_le.mpr ⟨by linarith [hξ₅.1], by linarith [hξ₅.2, hpi2]⟩
    have hξ₆_abs : |ξ₆| ≤ 8 := abs_le.mpr ⟨by linarith [hξ₆.1], by linarith [hξ₆.2, hpi2]⟩
    dsimp only [C₂]; rw [abs_div, abs_of_pos herr_pos, div_le_iff₀ herr_pos]
    calc |ξ₅ / (n : ℝ) ^ (1 - r) + ξ₆ / ((α * r) ^ 2 * (n : ℝ) ^ r)|
        ≤ |ξ₅| / (n : ℝ) ^ (1 - r) + |ξ₆| / ((α * r) ^ 2 * (n : ℝ) ^ r) := by
          grw [abs_add_le, abs_div, abs_div, abs_of_pos h1_pos, abs_of_pos h2_pos]
      _ ≤ 8 / (n : ℝ) ^ (1 - r) + 8 / ((α * r) ^ 2 * (n : ℝ) ^ r) := by gcongr
      _ = 8 * err := by dsimp only [err]; ring
  · rw [heq, hlam_eq (n : ℝ) hn_r, hα_eq (n : ℝ) hn_r]
    change Real.exp (-α * (n : ℝ) ^ r) * ((n : ℝ) ^ (1 - r) / (α * r)) *
        (1 / Real.pi + ξ₅ / ((n : ℝ) ^ (1 - r) / (α * r)) +
          ξ₆ * (1 / (α * r * (n : ℝ) ^ r))) * bestL1TrigError n φ =
      Real.exp (-α * (n : ℝ) ^ r) * (n : ℝ) ^ (1 - r) *
        (1 / (Real.pi * α * r) + C₂ * err) * bestL1TrigError n φ
    rw [show C₂ * err = ξ₅ / (n : ℝ) ^ (1 - r) + ξ₆ / ((α * r) ^ 2 * (n : ℝ) ^ r) from
      div_mul_cancel₀ _ herr_pos.ne']
    field_simp [hα.ne', hr0.ne', Real.pi_ne_zero, h1_pos.ne',
      (Real.rpow_pos_of_pos hn_pos r).ne']
    ring

/-- **Corollary `\ref{corrolary_r<1}`** (`\eqref{corrolary_r<1_Ineq1}`,
`\eqref{corrolary_r<1_Eq}`): combined Lebesgue-type inequality and extremal equality for
generalized Poisson classes $C^{\alpha, r}_\beta L_1$ with $0 < r < 1$ and $\alpha > 0$. -/
theorem corollary_r_lt_one {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r) (hr1 : r < 1) (β : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hbound : (4 / (α * r)) ^ (1 / r) ≤ (n : ℝ))
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv (generalizedPoissonSeq α r) β f φ) :
    (∃ C₁ : ℝ, |C₁| ≤ 1 ∧
      ‖f - fourierPartialSum (n - 1) f‖ ≤
        Real.exp (-α * (n : ℝ) ^ r) * (n : ℝ) ^ (1 - r) *
          (1 / (Real.pi * α * r) +
            C₁ * (1 / ((α * r) ^ 2 * (n : ℝ) ^ r) + 1 / (n : ℝ) ^ (1 - r))) *
          bestL1TrigError n φ) ∧
    (∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (C₂ : ℝ),
      IsPsiBetaDeriv (generalizedPoissonSeq α r) β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      |C₂| ≤ 8 ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        Real.exp (-α * (n : ℝ) ^ r) * (n : ℝ) ^ (1 - r) *
          (1 / (Real.pi * α * r) +
            C₂ * (1 / ((α * r) ^ 2 * (n : ℝ) ^ r) + 1 / (n : ℝ) ^ (1 - r))) *
          bestL1TrigError n φ) :=
  ⟨corollary_r_lt_one_ineq hα hr0 hr1 β hn hbound hfφ,
    corollary_r_lt_one_eq hα hr0 hr1 β hn hbound hfφ⟩

/-! ### 5. d'Alembert Classes $\mathcal{D}_q$ ($0 < q < 1$) -/

/-- Inequality part `\eqref{corrolary_Dq_Ineq1}` of Corollary `\ref{corrolary_Dq}`:
for `ψ ∈ dAlembertClass q` (`0 < q < 1`), `β : ℝ`, `1 ≤ n` with
`1 / n + dAlembertEps ψ q n < (1 - q) / 2`, and `f ∈ C^ψ_β L₁` with derivative `φ`,
`‖f - S_{n-1}(f)‖ ≤ ψ(n) (1/(π(1-q)) + C₁ (q/(n(1-q)^2) + ε_n/(1-q)^2)) E_n(φ)` with
`|C₁| ≤ 1`. -/
theorem corollary_Dq_ineq {ψ : ℕ → ℝ} {q : ℝ} (hψ : ψ ∈ dAlembertClass q) (hq0 : 0 < q)
    (hq1 : q < 1) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hcond : 1 / (n : ℝ) + dAlembertEps ψ q n < (1 - q) / 2)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) :
    ∃ C₁ : ℝ, |C₁| ≤ 1 ∧
      ‖f - fourierPartialSum (n - 1) f‖ ≤
        ψ n * (1 / (Real.pi * (1 - q)) +
          C₁ * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) *
          bestL1TrigError n φ := by
  have hpos := ((mem_dAlembertClass_iff q ψ).mp hψ).1
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k := fun k hk ↦ (hpos k hk).le
  have hsum := dAlembertClass.summable_nat_mul hq0.le hq1 hψ
  have hineq := theorem2_ineq hnonneg hsum β hn hfφ
  obtain ⟨hmain, _⟩ := dAlembert_tail_approx hψ hq0 hq1 hn hcond
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1q_pos : 0 < 1 - q := by linarith
  let err : ℝ := q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2
  have herr_pos : 0 < err := by
    have h1 : 0 < q / ((n : ℝ) * (1 - q) ^ 2) := by positivity
    have h2 : 0 ≤ dAlembertEps ψ q n / (1 - q) ^ 2 :=
      div_nonneg (dAlembertEps_nonneg _ _ _) (sq_nonneg _)
    linarith
  let E : ℝ := ψ n * err
  have hE_pos : 0 < E := mul_pos (hpos n hn) herr_pos
  let C₁ : ℝ := ((1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q))) / E
  refine ⟨C₁, ?_, ?_⟩
  · dsimp only [C₁]; rw [abs_div, abs_of_pos hE_pos, div_le_iff₀ hE_pos]
    simpa only [one_mul] using hmain
  · refine hineq.trans_eq ?_
    have hC₁ : C₁ * E = (1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q)) :=
      div_mul_cancel₀ _ hE_pos.ne'
    have hcoeff : (1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) =
        ψ n * (1 / (Real.pi * (1 - q)) + C₁ * err) := by
      calc (1 / Real.pi) * (∑' k : ℕ, ψ (k + n))
          = ψ n / (Real.pi * (1 - q)) + C₁ * E := by linarith
        _ = ψ n * (1 / (Real.pi * (1 - q)) + C₁ * err) := by
            dsimp only [E, err]; ring
    rw [hcoeff]

/-- Extremal equality part `\eqref{corrolary_Dq_Eq}` of Corollary `\ref{corrolary_Dq}`:
for `ψ ∈ dAlembertClass q` (`0 < q < 1`), `β : ℝ`, `1 ≤ n` with
`1 / n + dAlembertEps ψ q n < (1 - q) / 2`, and `f ∈ C^ψ_β L₁` with derivative `φ`, there exists
`ℱ ∈ C^ψ_β L₁` with derivative `Φ` satisfying `E_n(Φ)_{L₁} = E_n(φ)_{L₁}` and
`‖ℱ - S_{n-1}(ℱ)‖ = ψ(n) (1/(π(1-q)) + C₂ (q/(n(1-q)^2) + ε_n/(1-q)^2)) E_n(φ)` with
`|C₂| ≤ 23`. -/
theorem corollary_Dq_eq {ψ : ℕ → ℝ} {q : ℝ} (hψ : ψ ∈ dAlembertClass q) (hq0 : 0 < q)
    (hq1 : q < 1) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hcond : 1 / (n : ℝ) + dAlembertEps ψ q n < (1 - q) / 2)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) :
    ∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (C₂ : ℝ),
      IsPsiBetaDeriv ψ β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      |C₂| ≤ 23 ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        ψ n * (1 / (Real.pi * (1 - q)) +
          C₂ * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) *
          bestL1TrigError n φ := by
  have hpos := ((mem_dAlembertClass_iff q ψ).mp hψ).1
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k := fun k hk ↦ (hpos k hk).le
  have hsum := dAlembertClass.summable_nat_mul hq0.le hq1 hψ
  have htail : 0 < ψ n → ∃ k : ℕ, n < k ∧ 0 < ψ k :=
    fun _ ↦ ⟨n + 1, by omega, hpos (n + 1) (by omega)⟩
  obtain ⟨ℱ, Φ, ξ, hℱΦ, hbest, hξ, heq⟩ := theorem2_eq hnonneg hsum β hn htail hfφ
  obtain ⟨hmain, hrem⟩ := dAlembert_tail_approx hψ hq0 hq1 hn hcond
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1q_pos : 0 < 1 - q := by linarith
  let err : ℝ := q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2
  have herr_pos : 0 < err := by
    have h1 : 0 < q / ((n : ℝ) * (1 - q) ^ 2) := by positivity
    have h2 : 0 ≤ dAlembertEps ψ q n / (1 - q) ^ 2 :=
      div_nonneg (dAlembertEps_nonneg _ _ _) (sq_nonneg _)
    linarith
  let E : ℝ := ψ n * err
  have hE_pos : 0 < E := mul_pos (hpos n hn) herr_pos
  let rem : ℝ := ((1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q))) +
    ξ * ((1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)))
  have hrem_abs : |rem| ≤ 23 * E := by
    have hrem_nn : 0 ≤ (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) :=
      mul_nonneg (by positivity) (tsum_nonneg fun k ↦ by
        by_cases hk : k = 0
        · simp [hk]
        · exact mul_nonneg (Nat.cast_nonneg k) (hnonneg _ (by omega)))
    have hξ_abs : |ξ| ≤ 2 := abs_le.mpr ⟨hξ.1, hξ.2.trans (by norm_num)⟩
    dsimp only [rem]
    calc |((1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q))) +
            ξ * ((1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)))|
        ≤ |(1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) - ψ n / (Real.pi * (1 - q))| +
            |ξ| * ((1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) := by
          grw [abs_add_le, abs_mul, abs_of_nonneg hrem_nn]
      _ ≤ 1 * E + 2 * (11 * E) := add_le_add hmain (mul_le_mul hξ_abs hrem hrem_nn (by norm_num))
      _ = 23 * E := by ring
  let C₂ : ℝ := rem / E
  refine ⟨ℱ, Φ, C₂, hℱΦ, hbest, ?_, ?_⟩
  · dsimp only [C₂]; rw [abs_div, abs_of_pos hE_pos, div_le_iff₀ hE_pos]; exact hrem_abs
  · rw [heq]
    have hC₂ : C₂ * E = rem := div_mul_cancel₀ _ hE_pos.ne'
    have hcoeff : (1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) +
          (ξ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) =
        ψ n * (1 / (Real.pi * (1 - q)) + C₂ * err) := by
      have hsplit : (1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) +
            (ξ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) =
          ψ n / (Real.pi * (1 - q)) + rem := by
        dsimp only [rem]; ring
      rw [hsplit, ← hC₂]
      dsimp only [E, err]; ring
    rw [hcoeff]

/-- **Corollary `\ref{corrolary_Dq}`** (`\eqref{corrolary_Dq_Ineq1}`, `\eqref{corrolary_Dq_Eq}`):
combined Lebesgue-type inequality and extremal equality for d'Alembert classes
$C^\psi_\beta L_1$ with $\psi \in \mathcal{D}_q$, $0 < q < 1$. -/
theorem corollary_Dq {ψ : ℕ → ℝ} {q : ℝ} (hψ : ψ ∈ dAlembertClass q) (hq0 : 0 < q)
    (hq1 : q < 1) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hcond : 1 / (n : ℝ) + dAlembertEps ψ q n < (1 - q) / 2)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) :
    (∃ C₁ : ℝ, |C₁| ≤ 1 ∧
      ‖f - fourierPartialSum (n - 1) f‖ ≤
        ψ n * (1 / (Real.pi * (1 - q)) +
          C₁ * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) *
          bestL1TrigError n φ) ∧
    (∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (C₂ : ℝ),
      IsPsiBetaDeriv ψ β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      |C₂| ≤ 23 ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        ψ n * (1 / (Real.pi * (1 - q)) +
          C₂ * (q / ((n : ℝ) * (1 - q) ^ 2) + dAlembertEps ψ q n / (1 - q) ^ 2)) *
          bestL1TrigError n φ) :=
  ⟨corollary_Dq_ineq hψ hq0 hq1 β hn hcond hfφ, corollary_Dq_eq hψ hq0 hq1 β hn hcond hfφ⟩

end

end

end Papers.arxiv_2301_02017
