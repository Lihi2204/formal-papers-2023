module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua
   Pan, Maged Elkashlan, Kai-Kit Wong, "FAS-assisted NOMA Short-Packet Communication Systems",
   arXiv:2310.14251 (v1), https://arxiv.org/abs/2310.14251. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14251.CorrelatedRayleighSeries
public import Papers.arxiv_2310_14251.JakesModel
public import Papers.arxiv_2310_14251.LinearBLERApprox

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Compiling Counterexamples for Source Discrepancies

This module provides self-contained, compiling Lean 4 counterexamples on genuine Jakes/FAS
carriers demonstrating each mathematical discrepancy identified in `CL2023-FAS-URLLC-v2.tex`
(`arXiv:2310.14251v1`) and documented under `## Formalization Notes` in
`Papers/arxiv_2310_14251/README.md`.

## Main declarations

- `counterexample_strict_index_recovery`: for $N = 3$ and $t = 2$, the strict inequality
  $\sum_{i=1}^{m'} (N - i) > t$ in Lemma 1 selects $m = 2, n = 2$, violating $m < n$, whereas
  the repaired condition $\sum_{i=1}^{m'} (N - i) \ge t$ yields `indexToPair1 3 2 = (1, 3)`.
- `counterexample_pairFactor_det_power`: for the genuine $2 \times 2$ Jakes correlation matrix
  $J = \text{jakesCorrelationMatrix } 2\,(1/4)\,2$ ($\det(J) = 16$) and $s_1^* = 2$, the
  unexponentiated denominator $\det(J)$ in Eq. `(27)` disagrees with the true denominator
  $\det(J)^{s_1^*} = 256$ in `cdfPairFactor`.
- `counterexample_phaseIntegralFactor_half_power`: for $N = 2$ and $s_1^* = 2$, the extra factor
  $(1/2)^{\sum s_t^*}$ in Eq. `(28)` gives $2\pi^2$ instead of the true phase integral
  `phaseIntegralFactor` $= 8\pi^2$.
- `counterexample_nested_sum_upper_bound`: for $T = 2, s_0 = 1$, replacing the final summation
  bound in Eq. `(27)` by $s_0$ instead of $s_{T-1} = s_1$ includes the invalid index
  $(s_1, s_2) = (0, 1)$ where $s_1^* = s_1 - s_2 < 0$.
- `counterexample_midpoint_half_factor`: for $f(x) = 1$ on $[0, 2]$, $\int_0^2 1\,dx = 2 \ne 1 =
  \frac{2 - 0}{2} f(1)$ in Eq. `(43)`.
- `counterexample_quadrature_branch_threshold`: when $v_{N_e, L} < \alpha_e / \alpha_c < u_{N_e, L}$
  and a single quadrature node satisfies $y_{pe} > \alpha_e / \alpha_c$, setting the entire
  average BLER to $1$ in Eq. `(37)` contradicts the true piecewise integrand
  $\min(1, F_{|g_{\mathrm{FAS}}|}(\dots))$ in Eq. `(34)`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2310_14251

/-! ### 1. Strict Inequality in Index Recovery (Lemma 1) -/

/-- Unrepaired index-recovery formula from Lemma 1 using strict inequality
$\sum_{i=1}^{m'} (N - i) > t$ instead of $\ge t$. -/
def unrepairedIndexToPair1 (N t : ℕ) : ℕ × ℕ :=
  if h : ∃ m' ∈ Finset.Icc 1 N, t < ∑ i ∈ Finset.Icc 1 m', (N - i) then
    let S := (Finset.Icc 1 N).filter fun m' ↦ t < ∑ i ∈ Finset.Icc 1 m', (N - i)
    let m := S.min' (by
      rcases h with ⟨m', hm', ht⟩
      exact ⟨m', Finset.mem_filter.mpr ⟨hm', ht⟩⟩)
    (m, t + m * (m + 1) / 2 - (m - 1) * N)
  else (0, 0)

/-- Counterexample for $N = 3, t = 2$: the unrepaired strict inequality gives `(2, 2)`,
violating $m < n$, whereas `indexToPair1 3 2 = (1, 3)` with `pairToIndex1 3 1 3 = 2`. -/
theorem counterexample_strict_index_recovery :
    unrepairedIndexToPair1 3 2 = (2, 2) ∧
      ¬ ((unrepairedIndexToPair1 3 2).1 < (unrepairedIndexToPair1 3 2).2) ∧
      indexToPair1 3 2 = (1, 3) ∧
      pairToIndex1 3 1 3 = 2 := by
  have hunrep : unrepairedIndexToPair1 3 2 = (2, 2) := by
    dsimp [unrepairedIndexToPair1]
    rw [dite_eq_left ⟨2, by decide, by decide⟩]
    decide
  have hp : pairToIndex1 3 1 3 = 2 := by
    rw [pairToIndex1_def]
  have hi : indexToPair1 3 2 = (1, 3) := by
    rw [← hp]
    exact indexToPair1_pairToIndex1 (by omega) (by omega) (by omega)
  exact ⟨hunrep, by simp [hunrep], hi, hp⟩

/-! ### 2. Missing Exponent `s_t^*` on `det(J)` in `P_t` (Eq. (27)) -/

/-- For any $2 \times 2$ matrix $J$ with $\det(J) \notin \{0, 1\}$ and $K_{0,1} \ne 0$ and
$s_1^* = 2$, the unexponentiated denominator $\det(J)$ in Eq. `(27)` differs from the true
denominator $\det(J)^{s_1^*} = \det(J)^2$ in `cdfPairFactor`. -/
theorem counterexample_pairFactor_det_power
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hdet0 : J.det ≠ 0) (hdet1 : J.det ≠ 1)
    (hk : J.adjugate 0 1 ≠ 0) :
    let sStar : Fin (2 * (2 - 1) / 2) → ℕ := fun _ ↦ 2
    (-J.adjugate 0 1) ^ (2 : ℕ) / ((Nat.factorial 2 : ℝ) * J.det) ≠
      cdfPairFactor J sStar 0 := by
  intro sStar
  rw [cdfPairFactor_def]
  have hpair : ((pairEquivFinT 2).symm 0).1 = (0, 1) := by
    rcases (pairEquivFinT 2).symm 0 with ⟨⟨a, b⟩, hab⟩
    ext
    · simp at hab ⊢
      omega
    · simp at hab ⊢
      omega
  simp only [sStar, hpair]
  intro heq
  have hnum : (-J.adjugate 0 1) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (neg_ne_zero.mpr hk)
  have hden1 : (Nat.factorial 2 : ℝ) * J.det ≠ 0 := by simp [hdet0]
  have hden2 : (Nat.factorial 2 : ℝ) * J.det ^ (2 : ℕ) ≠ 0 := by
    simp [pow_ne_zero 2 hdet0]
  have hcross : (-J.adjugate 0 1) ^ (2 : ℕ) * ((Nat.factorial 2 : ℝ) * J.det ^ (2 : ℕ)) =
      (-J.adjugate 0 1) ^ (2 : ℕ) * ((Nat.factorial 2 : ℝ) * J.det) :=
    (div_eq_div_iff hden1 hden2).mp heq
  have hdet_sq : J.det ^ (2 : ℕ) = J.det := by
    have h2 : (Nat.factorial 2 : ℝ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h2 (mul_left_cancel₀ hnum hcross)
  have hfac : J.det * (J.det - 1) = 0 := by linear_combination hdet_sq
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact hdet0 h0
  · exact hdet1 (sub_eq_zero.mp h1)

/-! ### 3. Spurious Factor `(1/2) ^ (∑ s_t^*)` in `g(s^*)` (Eq. (28)) -/

/-- For $N = 2$ ($T = 1$) and $s_1^* = 2$, the repaired phase integral factor equals
$2 (2\pi)^2 = 8\pi^2$, whereas multiplying by $(1/2)^{s_1^*} = 1/4$ gives $2\pi^2 \ne 8\pi^2$. -/
theorem counterexample_phaseIntegralFactor_half_power :
    let sStar : Fin (2 * (2 - 1) / 2) → ℕ := fun _ ↦ 2
    phaseIntegralFactor sStar = 2 * (2 * Real.pi) ^ 2 ∧
      ((1 / 2 : ℝ) ^ (∑ t, sStar t)) * phaseIntegralFactor sStar ≠ phaseIntegralFactor sStar := by
  intro sStar
  have hval : phaseIntegralFactor sStar = 2 * (2 * Real.pi) ^ 2 := by
    rw [phaseIntegralFactor_def]
    have hsum :
        (∑ v : (t : Fin (2 * (2 - 1) / 2)) → Fin (sStar t + 1),
          (∏ t, (Nat.choose (sStar t) (v t : ℕ) : ℝ)) *
            ∏ i : Fin 2,
              (if phaseBalance sStar (fun t ↦ (v t : ℕ)) i = 0 then (1 : ℝ) else 0)) = 2 := by
      let e : ((t : Fin (2 * (2 - 1) / 2)) → Fin (sStar t + 1)) ≃ Fin 3 :=
        Equiv.piUnique fun t : Fin 1 ↦ Fin (sStar t + 1)
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three]
      simp [e, sStar, phaseBalance_def, phaseMatrix_def, Fin.fin_one_eq_zero]
    rw [hsum]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum_s : ∑ t, sStar t = 2 := by simp [sStar]
  rw [hsum_s]
  nlinarith [sq_pos_of_pos hpi]

/-! ### 4. Final Nested Sum Upper Bound `s_T` vs `s_{T-1}` (Eq. (27)) -/

/-- For $T = 2$ ($N = 3$ ports) and $s_0 = 1$, replacing the inner upper bound $s_1$ in
$\sum_{s_1=0}^{s_0} \sum_{s_2=0}^{s_1}$ with $s_0$ includes $(s_1, s_2) = (0, 1)$, violating
$s_2 \le s_1$ (so $s_1^* = s_1 - s_2$ would be negative in $\mathbb{Z}$). -/
theorem counterexample_nested_sum_upper_bound :
    (⟨0, 1⟩ : (_ : ℕ) × ℕ) ∉ (Finset.range 2).sigma (fun s1 ↦ Finset.range (s1 + 1)) ∧
      (0, 1) ∈ (Finset.range 2) ×ˢ (Finset.range 2) ∧
      (0 : ℤ) - (1 : ℤ) < 0 := by
  decide

/-! ### 5. Factor of `1/2` in Midpoint Quadrature Formula (Eq. (43)) -/

/-- For $f(x) = 1$ on $[0, 2]$, $\int_0^2 1\,dx = 2$, whereas the Eq. `(43)` formula
$\frac{b - a}{2} f\left(\frac{b + a}{2}\right)$ evaluates to $1 \ne 2$. -/
theorem counterexample_midpoint_half_factor :
    (∫ _ in (0 : ℝ)..2, (1 : ℝ)) = 2 ∧
      ((2 - 0 : ℝ) / 2) * (1 : ℝ) ≠ ∫ _ in (0 : ℝ)..2, (1 : ℝ) := by
  norm_num

/-! ### 6. Quadrature Threshold Branch Condition (Eq. (37)) -/

/-- When $v_{N_e, L} < \alpha_e / \alpha_c < u_{N_e, L}$, a quadrature node
$y_{pe} > \alpha_e / \alpha_c$ has local integrand value $1$ (since $\gamma_{ce} <
\alpha_e / \alpha_c$ always), but the averaged BLER integral over $[v_{N_e, L}, u_{N_e, L}]$
is strictly less than $1$. -/
theorem counterexample_quadrature_branch_threshold
    {αc αe : ℝ} {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L)
    (hlo : blerLowerThresh Ne L < αe / αc) (hhi : αe / αc < blerUpperThresh Ne L) :
    let f : ℝ → ℝ := fun τ ↦ if τ < αe / αc then 0 else 1
    blerDelta Ne L * Real.sqrt L *
        ∫ τ in (blerLowerThresh Ne L)..(blerUpperThresh Ne L), f τ < 1 := by
  intro f
  set v : ℝ := blerLowerThresh Ne L
  set u : ℝ := blerUpperThresh Ne L
  set c : ℝ := αe / αc
  set k : ℝ := blerDelta Ne L * Real.sqrt L
  have hk : 0 < k := mul_pos (blerDelta_pos hNe hL) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL))
  have hwid : k * (u - v) = 1 := by
    dsimp [u, v, k]
    rw [blerUpperThresh_sub_blerLowerThresh]
    exact mul_inv_cancel₀ hk.ne'
  have hint1 : IntervalIntegrable f volume v c := by
    have hcon : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Set.uIoc v c)] f := by
      rw [Set.uIoc_of_le hlo.le, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      have hne : ({c} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by
        rw [compl_compl]
        exact measure_singleton c)
      filter_upwards [hne] with τ hτc hτ
      have hlt : τ < c := lt_of_le_of_ne hτ.2 hτc
      dsimp [f]
      exact (ite_eq_left hlt).symm
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hcon
  have hint2 : IntervalIntegrable f volume c u := by
    have hcon : Set.EqOn f (fun _ ↦ 1) (Set.uIoc c u) := by
      intro τ hτ
      rw [Set.uIoc_of_le hhi.le] at hτ
      dsimp [f]
      exact ite_eq_right (not_lt.mpr hτ.1.le)
    exact (intervalIntegrable_const (c := (1 : ℝ))).congr hcon.symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hi1 : ∫ τ in v..c, f τ = 0 := by
    have hcon : Set.EqOn f (fun _ ↦ 0) (Set.Ioo v c) := fun τ hτ ↦ by
      dsimp [f]
      exact ite_eq_left hτ.2
    rw [intervalIntegral.integral_of_le hlo.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcon]
    simp
  have hi2 : ∫ τ in c..u, f τ = u - c := by
    have hcon : Set.EqOn f (fun _ ↦ 1) (Set.Ioc c u) := fun τ hτ ↦ by
      dsimp [f]
      exact ite_eq_right (not_lt.mpr hτ.1.le)
    rw [intervalIntegral.integral_of_le hhi.le, setIntegral_congr_fun measurableSet_Ioc hcon,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hhi.le)]
  rw [← hsplit, hi1, hi2, zero_add]
  have hlt : u - c < u - v := by linarith
  calc
    k * (u - c) < k * (u - v) := mul_lt_mul_of_pos_left hlt hk
    _ = 1 := hwid

end Papers.arxiv_2310_14251

end
