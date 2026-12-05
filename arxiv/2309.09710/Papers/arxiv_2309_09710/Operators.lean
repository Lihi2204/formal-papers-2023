module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "About
   optimization of methods for mixed derivatives of bivariate functions", arXiv:2309.09710,
   https://arxiv.org/abs/2309.09710v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_09710/README.md.
-/

public import Papers.arxiv_2309_09710.Setup

import Mathlib.Analysis.PSeries

/-!
# Mixed Derivative Series, Truncation Operators, and Minimal Galerkin Radius

Formalizes the bivariate mixed derivative series `mixedDerivL2` and `mixedDerivC`, their
unconditional absolute convergence in $L_2(Q)$ and $C(Q)$, the general
and hyperbolic-cross truncation operators, and the worst-case algorithm error
$\varepsilon_\delta$ and minimal radius of Galerkin information $R^{(r_1, r_2)}_{N, \delta}$ from
Sections 1–2 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`).

## Main declarations

* **Basis mixed derivatives**: `basisDerivC`, `basisDerivL2`, `norm_basisDerivC_eq`,
  `norm_basisDerivC_le`, `norm_basisDerivL2_le`, `fourierLegendreCoeff_basisDerivL2`.
* **Mixed derivative series**: `mixedDerivL2`, `mixedDerivC`, `summable_mixedDerivL2`,
  `summable_mixedDerivC`, `fourierLegendreCoeff_mixedDerivL2_sub_truncOpL2`,
  `norm_mixedDerivC_sub_truncOpC_le`.
* **Truncation operators**: `truncOpL2`, `truncOpC`, `hcTruncL2`, `hcTruncC`,
  `norm_truncOpL2_sq`, `norm_truncOpC_le`.
* **Galerkin information and minimal radius**: `infoVec`, `IsAdmissibleDomain`, `truncAlgL2`,
  `truncAlgC`, `algorithmErrorL2`, `algorithmErrorC`, `minimalGalerkinRadiusL2`,
  `minimalGalerkinRadiusC`, `half_norm_sub_le_algorithmErrorL2`,
  `half_norm_sub_le_algorithmErrorC`.

## Source correspondence

* `main.tex`, Section 1 (lines 269–331):
  - Mixed derivative series `\label{r_deriv}`: `basisDerivL2`, `basisDerivC`, `mixedDerivL2`,
    `mixedDerivC`.
  - Information vector $G(\Omega, \overline{f}^\delta)$, algorithm error $\varepsilon_\delta$, and
    minimal Galerkin radius $R^{(r_1, r_2)}_{N, \delta}$: `infoVec`, `IsAdmissibleDomain`,
    `algorithmErrorL2`, `algorithmErrorC`, `minimalGalerkinRadiusL2`, `minimalGalerkinRadiusC`.
* `main.tex`, Section 2 (lines 365–381):
  - Truncation operators $\mathcal{D}_\Omega^{(r_1, r_2)}$ and
    $\mathcal{D}_{n, \gamma}^{(r_1, r_2)}$ `\label{ModVer}`: `truncOpL2`, `truncOpC`,
    `hcTruncL2`, `hcTruncC`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-! ### 5. Mixed Derivative Operators and Truncation Methods -/

/-- Pointwise bivariate polynomial product $\varphi_k^{(r_1)}(t) \varphi_j^{(r_2)}(\tau)$. -/
def basisDerivFun (r₁ r₂ k j : ℕ) (p : ℝ × ℝ) : ℝ :=
  (Polynomial.derivative^[r₁] (Polynomial.orthonormalLegendre k)).eval p.1 *
    (Polynomial.derivative^[r₂] (Polynomial.orthonormalLegendre j)).eval p.2

theorem continuous_basisDerivFun (r₁ r₂ k j : ℕ) :
    Continuous (basisDerivFun r₁ r₂ k j) :=
  ((Polynomial.derivative^[r₁] (Polynomial.orthonormalLegendre k)).continuous.comp
    continuous_fst).mul
    ((Polynomial.derivative^[r₂] (Polynomial.orthonormalLegendre j)).continuous.comp
      continuous_snd)

/-- Continuous bivariate basis mixed derivative $\varphi_k^{(r_1)}(t)\varphi_j^{(r_2)}(\tau)
\in C(Q)$. -/
def basisDerivC (r₁ r₂ k j : ℕ) : CSquare :=
  ⟨fun x ↦ basisDerivFun r₁ r₂ k j x.1,
    (continuous_basisDerivFun r₁ r₂ k j).comp continuous_subtype_val⟩

theorem basisDerivC_def (r₁ r₂ k j : ℕ) :
    basisDerivC r₁ r₂ k j =
      ⟨fun x ↦ basisDerivFun r₁ r₂ k j x.1,
        (continuous_basisDerivFun r₁ r₂ k j).comp continuous_subtype_val⟩ := by
  rfl

@[simp, grind =]
theorem basisDerivC_apply (r₁ r₂ k j : ℕ) (x : UnitSquare) :
    basisDerivC r₁ r₂ k j x =
      (Polynomial.derivative^[r₁] (Polynomial.orthonormalLegendre k)).eval x.1.1 *
        (Polynomial.derivative^[r₂] (Polynomial.orthonormalLegendre j)).eval x.1.2 := by
  rfl

theorem memLp_basisDerivFun (r₁ r₂ k j : ℕ) :
    MemLp (basisDerivFun r₁ r₂ k j) 2 unitSquareMeasure := by
  refine MemLp.of_bound (continuous_basisDerivFun r₁ r₂ k j).aestronglyMeasurable
    ‖basisDerivC r₁ r₂ k j‖ ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  exact ContinuousMap.norm_coe_le_norm (basisDerivC r₁ r₂ k j) ⟨p, hp⟩

/-- Bivariate basis mixed derivative $\varphi_k^{(r_1)}(t)\varphi_j^{(r_2)}(\tau)$ in $L_2(Q)$. -/
def basisDerivL2 (r₁ r₂ k j : ℕ) : L2Square :=
  (memLp_basisDerivFun r₁ r₂ k j).toLp (basisDerivFun r₁ r₂ k j)

theorem basisDerivL2_def (r₁ r₂ k j : ℕ) :
    basisDerivL2 r₁ r₂ k j = (memLp_basisDerivFun r₁ r₂ k j).toLp (basisDerivFun r₁ r₂ k j) := by
  rfl

/-- Almost-everywhere polynomial formula for `basisDerivL2 r₁ r₂ k j` on $Q$. -/
theorem coeFn_basisDerivL2 (r₁ r₂ k j : ℕ) :
    ⇑(basisDerivL2 r₁ r₂ k j) =ᵐ[unitSquareMeasure]
      fun p : ℝ × ℝ ↦
        (Polynomial.derivative^[r₁] (Polynomial.orthonormalLegendre k)).eval p.1 *
          (Polynomial.derivative^[r₂] (Polynomial.orthonormalLegendre j)).eval p.2 :=
  (memLp_basisDerivFun r₁ r₂ k j).coeFn_toLp

/-- Vanishing of `basisDerivC r₁ r₂ k j` when $k < r_1$ or $j < r_2$. -/
theorem basisDerivC_eq_zero_of_lt {r₁ r₂ k j : ℕ} (h : k < r₁ ∨ j < r₂) :
    basisDerivC r₁ r₂ k j = 0 := by
  ext x
  rw [basisDerivC_apply, ContinuousMap.zero_apply]
  rcases h with hk | hj
  · have hdeg : (Polynomial.orthonormalLegendre k).natDegree < r₁ := by
      simpa using hk
    rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, zero_mul]
  · have hdeg : (Polynomial.orthonormalLegendre j).natDegree < r₂ := by
      simpa using hj
    rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, mul_zero]

/-- Vanishing of `basisDerivL2 r₁ r₂ k j` when $k < r_1$ or $j < r_2$. -/
theorem basisDerivL2_eq_zero_of_lt {r₁ r₂ k j : ℕ} (h : k < r₁ ∨ j < r₂) :
    basisDerivL2 r₁ r₂ k j = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_basisDerivL2 r₁ r₂ k j, Lp.coeFn_zero ℝ 2 unitSquareMeasure] with p hp h0
  rw [hp, h0, Pi.zero_apply]
  rcases h with hk | hj
  · have hdeg : (Polynomial.orthonormalLegendre k).natDegree < r₁ := by simpa using hk
    rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, zero_mul]
  · have hdeg : (Polynomial.orthonormalLegendre j).natDegree < r₂ := by simpa using hj
    rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, mul_zero]

/-- Exact uniform supremum norm of `basisDerivC r₁ r₂ k j` on $C(Q)$ for $r_1, r_2 \ge 1$,
attained at $(1, 1) \in Q$ when $r_1 \le k$ and $r_2 \le j$. -/
theorem norm_basisDerivC_eq {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (k j : ℕ) :
    ‖basisDerivC r₁ r₂ k j‖ =
      if r₁ ≤ k ∧ r₂ ≤ j then
        (Polynomial.derivative^[r₁] (Polynomial.orthonormalLegendre k)).eval 1 *
          (Polynomial.derivative^[r₂] (Polynomial.orthonormalLegendre j)).eval 1
      else 0 := by
  split_ifs with hle
  · rcases hle with ⟨hk, hj⟩
    have hp1 := (Polynomial.iterate_derivative_orthonormalLegendre_eval_one_pos hk).le
    have hp2 := (Polynomial.iterate_derivative_orthonormalLegendre_eval_one_pos hj).le
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (mul_nonneg hp1 hp2)]
      intro x
      rw [Real.norm_eq_abs, basisDerivC_apply, abs_mul]
      exact mul_le_mul
        (Polynomial.abs_eval_iterate_derivative_orthonormalLegendre_le_eval_one hr₁ k x.2.1)
        (Polynomial.abs_eval_iterate_derivative_orthonormalLegendre_le_eval_one hr₂ j x.2.2)
        (abs_nonneg _) hp1
    · let onePt : UnitSquare := ⟨(1, 1), ⟨by norm_num, by norm_num⟩⟩
      have hval : (Polynomial.derivative^[r₁] (Polynomial.orthonormalLegendre k)).eval 1 *
          (Polynomial.derivative^[r₂] (Polynomial.orthonormalLegendre j)).eval 1 =
          ‖basisDerivC r₁ r₂ k j onePt‖ := by
        rw [Real.norm_eq_abs, basisDerivC_apply, abs_of_nonneg (mul_nonneg hp1 hp2)]
      rw [hval]
      exact ContinuousMap.norm_coe_le_norm (basisDerivC r₁ r₂ k j) onePt
  · have hlt : k < r₁ ∨ j < r₂ := by omega
    rw [basisDerivC_eq_zero_of_lt hlt, norm_zero]

private def basisDerivExpansionCoeff (r₁ r₂ k j : ℕ) (lm : ℕ × ℕ) : ℝ :=
  (2 : ℝ) ^ (r₁ + r₂) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
    Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
    Polynomial.legendreDerivCoeff r₁ k lm.1 * Polynomial.legendreDerivCoeff r₂ j lm.2

private lemma basisDerivFun_eq_sum {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (k j : ℕ) (p : ℝ × ℝ) :
    basisDerivFun r₁ r₂ k j p =
      ∑ lm ∈ Finset.range (k + 1 - r₁) ×ˢ Finset.range (j + 1 - r₂),
        basisDerivExpansionCoeff r₁ r₂ k j lm *
          ((Polynomial.orthonormalLegendre lm.1).eval p.1 *
            (Polynomial.orthonormalLegendre lm.2).eval p.2) := by
  dsimp only [basisDerivFun, basisDerivExpansionCoeff]
  rw [Polynomial.eval_iterate_derivative_orthonormalLegendre_eq_sum hr₁ k p.1,
    Polynomial.eval_iterate_derivative_orthonormalLegendre_eq_sum hr₂ j p.2,
    Finset.sum_product, pow_add]
  have h1 :
      ∑ l ∈ Finset.range (k + 1 - r₁), ∑ m ∈ Finset.range (j + 1 - r₂),
        (2 : ℝ) ^ r₁ * (2 : ℝ) ^ r₂ * Real.sqrt ((k : ℝ) + 1 / 2) *
          Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
          Real.sqrt ((m : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l *
          Polynomial.legendreDerivCoeff r₂ j m *
          ((Polynomial.orthonormalLegendre l).eval p.1 *
            (Polynomial.orthonormalLegendre m).eval p.2) =
      ((2 : ℝ) ^ r₁ * Real.sqrt ((k : ℝ) + 1 / 2) *
        ∑ l ∈ Finset.range (k + 1 - r₁),
          Real.sqrt ((l : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l *
            (Polynomial.orthonormalLegendre l).eval p.1) *
      ((2 : ℝ) ^ r₂ * Real.sqrt ((j : ℝ) + 1 / 2) *
        ∑ m ∈ Finset.range (j + 1 - r₂),
          Real.sqrt ((m : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₂ j m *
            (Polynomial.orthonormalLegendre m).eval p.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  exact h1.symm

private lemma coeFn_sum_l2 {ι : Type*} (S : Finset ι) (g : ι → L2Square) :
    ⇑(∑ i ∈ S, g i) =ᵐ[unitSquareMeasure] fun p ↦ ∑ i ∈ S, (⇑(g i) : ℝ × ℝ → ℝ) p := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 unitSquareMeasure] with p hp
    exact hp
  | cons a S ha ih =>
    simp only [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ S, g i), ih] with p hadd hsum
    rw [hadd, Pi.add_apply, hsum]

/-- Finite Fourier–Legendre expansion of `basisDerivL2 r₁ r₂ k j` for $r_1, r_2 \ge 1$. -/
theorem basisDerivL2_eq_ofFinsetCoeffs {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (k j : ℕ) :
    basisDerivL2 r₁ r₂ k j =
      ofFinsetCoeffs (Finset.range (k + 1 - r₁) ×ˢ Finset.range (j + 1 - r₂))
        (fun lm ↦ (2 : ℝ) ^ (r₁ + r₂) * Real.sqrt ((k : ℝ) + 1 / 2) *
          Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((lm.1 : ℝ) + 1 / 2) *
          Real.sqrt ((lm.2 : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k lm.1 *
          Polynomial.legendreDerivCoeff r₂ j lm.2) := by
  let S := Finset.range (k + 1 - r₁) ×ˢ Finset.range (j + 1 - r₂)
  rw [ofFinsetCoeffs_def, Lp.ext_iff]
  have hsum_ae :
      ⇑(∑ lm ∈ S, basisDerivExpansionCoeff r₁ r₂ k j lm •
          Polynomial.bivariateLegendreHilbertBasis lm) =ᵐ[unitSquareMeasure]
        fun p : ℝ × ℝ ↦
          ∑ lm ∈ S, basisDerivExpansionCoeff r₁ r₂ k j lm *
            ((Polynomial.orthonormalLegendre lm.1).eval p.1 *
              (Polynomial.orthonormalLegendre lm.2).eval p.2) := by
    have h1 := coeFn_sum_l2 S (fun lm ↦ basisDerivExpansionCoeff r₁ r₂ k j lm •
      Polynomial.bivariateLegendreHilbertBasis lm)
    have h2 : ∀ lm ∈ S,
        ⇑(basisDerivExpansionCoeff r₁ r₂ k j lm •
            Polynomial.bivariateLegendreHilbertBasis lm) =ᵐ[unitSquareMeasure]
          fun p : ℝ × ℝ ↦ basisDerivExpansionCoeff r₁ r₂ k j lm *
            ((Polynomial.orthonormalLegendre lm.1).eval p.1 *
              (Polynomial.orthonormalLegendre lm.2).eval p.2) := by
      intro lm _
      filter_upwards [Lp.coeFn_smul (basisDerivExpansionCoeff r₁ r₂ k j lm)
        (Polynomial.bivariateLegendreHilbertBasis lm),
        Polynomial.coeFn_bivariateLegendreHilbertBasis lm.1 lm.2] with p hsm hbas
      rw [hsm, Pi.smul_apply, smul_eq_mul, hbas]
    filter_upwards [h1, (Filter.eventually_all_finset S).mpr h2] with p hp hall
    rw [hp]
    exact Finset.sum_congr rfl fun lm hlm ↦ hall lm hlm
  filter_upwards [coeFn_basisDerivL2 r₁ r₂ k j, hsum_ae] with p hp hsum
  rw [hp]
  change _ = ⇑(∑ lm ∈ S, basisDerivExpansionCoeff r₁ r₂ k j lm •
    Polynomial.bivariateLegendreHilbertBasis lm) p
  rw [hsum]
  exact basisDerivFun_eq_sum hr₁ hr₂ k j p

/-- Exact $(l, m)$ Fourier–Legendre coefficient of `basisDerivL2 r₁ r₂ k j` for all
$k, j, l, m \in \mathbb{N}$ when $r_1, r_2 \ge 1$. -/
theorem fourierLegendreCoeff_basisDerivL2 {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (k j l m : ℕ) :
    fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m =
      (2 : ℝ) ^ (r₁ + r₂) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
        Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
        Polynomial.legendreDerivCoeff r₁ k l * Polynomial.legendreDerivCoeff r₂ j m := by
  rw [basisDerivL2_eq_ofFinsetCoeffs hr₁ hr₂ k j, fourierLegendreCoeff_ofFinsetCoeffs]
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hmem
    rcases hmem with hl | hm
    · have hlt : k < l + r₁ := by omega
      rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]
      ring
    · have hlt : j < m + r₂ := by omega
      rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]
      ring

private lemma eval_one_iterate_derivative_le {r k : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) :
    (Polynomial.derivative^[r] (Polynomial.orthonormalLegendre k)).eval 1 ≤
      (2 : ℝ) ^ r * Real.sqrt 2 * (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) := by
  have hk1 : 1 ≤ k := hr.trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  rw [Polynomial.eval_iterate_derivative_orthonormalLegendre_eq_sum hr k 1]
  have hsqrt : Real.sqrt ((k : ℝ) + 1 / 2) ≤ Real.sqrt 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
    have hle : (k : ℝ) + 1 / 2 ≤ 2 * (k : ℝ) := by
      linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
    calc Real.sqrt ((k : ℝ) + 1 / 2)
        ≤ Real.sqrt (2 * (k : ℝ)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 2 * Real.sqrt (k : ℝ) := Real.sqrt_mul zero_le_two _
      _ = Real.sqrt 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]
  have hsum :
      ∑ l ∈ Finset.range (k + 1 - r),
        Real.sqrt ((l : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r k l *
          (Polynomial.orthonormalLegendre l).eval 1 ≤
        (k : ℝ) ^ (2 * (r : ℝ)) := by
    have hterm : ∀ l ∈ Finset.range (k + 1 - r),
        Real.sqrt ((l : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r k l *
          (Polynomial.orthonormalLegendre l).eval 1 ≤
        (k : ℝ) * (k : ℝ) ^ (2 * (r - 1)) := by
      intro l hl
      rw [Polynomial.eval_one_orthonormalLegendre,
        show (2 * (l : ℝ) + 1) / 2 = (l : ℝ) + 1 / 2 by ring,
        mul_right_comm _ (Polynomial.legendreDerivCoeff r k l),
        Real.mul_self_sqrt (by positivity)]
      have hlk : l + 1 ≤ k := by rw [Finset.mem_range] at hl; omega
      have hl_le : (l : ℝ) + 1 / 2 ≤ k := by
        linarith [show (l : ℝ) + 1 ≤ k by exact_mod_cast hlk]
      exact mul_le_mul hl_le (Polynomial.legendreDerivCoeff_le_pow hr k l)
        (Polynomial.legendreDerivCoeff_nonneg r k l) hk_pos.le
    have hcard : ((Finset.range (k + 1 - r)).card : ℝ) ≤ k := by
      rw [Finset.card_range]
      exact_mod_cast (by omega : k + 1 - r ≤ k)
    calc ∑ l ∈ Finset.range (k + 1 - r),
          Real.sqrt ((l : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r k l *
            (Polynomial.orthonormalLegendre l).eval 1
        ≤ ∑ _l ∈ Finset.range (k + 1 - r), (k : ℝ) * (k : ℝ) ^ (2 * (r - 1)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.range (k + 1 - r)).card : ℝ) * ((k : ℝ) * (k : ℝ) ^ (2 * (r - 1))) := by simp
      _ ≤ (k : ℝ) * ((k : ℝ) * (k : ℝ) ^ (2 * (r - 1))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (k : ℝ) ^ (2 * r) := by
          rw [← mul_assoc, ← sq, ← pow_add, show 2 + 2 * (r - 1) = 2 * r by omega]
      _ = (k : ℝ) ^ (2 * (r : ℝ)) := by
          rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  calc (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
        ∑ l ∈ Finset.range (k + 1 - r),
          Real.sqrt ((l : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r k l *
            (Polynomial.orthonormalLegendre l).eval 1
      ≤ (2 : ℝ) ^ r * (Real.sqrt 2 * (k : ℝ) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (2 * (r : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hsum
          (Finset.sum_nonneg fun l _ ↦ ?_) (by positivity)
        rw [Polynomial.eval_one_orthonormalLegendre]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Polynomial.legendreDerivCoeff_nonneg r k l)) (Real.sqrt_nonneg _)
    _ = (2 : ℝ) ^ r * Real.sqrt 2 * ((k : ℝ) ^ (2 * (r : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = (2 : ℝ) ^ r * Real.sqrt 2 * (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) := by
        rw [← Real.rpow_add hk_pos]

/-- Power-scale upper bound on `‖basisDerivC r₁ r₂ k j‖` for $1 \le r_1 \le k$ and
$1 \le r_2 \le j$. -/
theorem norm_basisDerivC_le {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    ∃ C > 0, ∀ k j : ℕ, r₁ ≤ k → r₂ ≤ j →
      ‖basisDerivC r₁ r₂ k j‖ ≤
        C * (k : ℝ) ^ (2 * (r₁ : ℝ) + 1 / 2) * (j : ℝ) ^ (2 * (r₂ : ℝ) + 1 / 2) := by
  refine ⟨(2 : ℝ) ^ (r₁ + r₂) * 2, by positivity, fun k j hk hj ↦ ?_⟩
  rw [norm_basisDerivC_eq hr₁ hr₂ k j, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, hj⟩ h]
  have h1 := eval_one_iterate_derivative_le hr₁ hk
  have h2 := eval_one_iterate_derivative_le hr₂ hj
  calc (Polynomial.derivative^[r₁] (Polynomial.orthonormalLegendre k)).eval 1 *
        (Polynomial.derivative^[r₂] (Polynomial.orthonormalLegendre j)).eval 1
      ≤ ((2 : ℝ) ^ r₁ * Real.sqrt 2 * (k : ℝ) ^ (2 * (r₁ : ℝ) + 1 / 2)) *
          ((2 : ℝ) ^ r₂ * Real.sqrt 2 * (j : ℝ) ^ (2 * (r₂ : ℝ) + 1 / 2)) :=
        mul_le_mul h1 h2
          (Polynomial.iterate_derivative_orthonormalLegendre_eval_one_pos hj).le (by positivity)
    _ = (2 : ℝ) ^ r₁ * (2 : ℝ) ^ r₂ * (Real.sqrt 2 * Real.sqrt 2) *
          (k : ℝ) ^ (2 * (r₁ : ℝ) + 1 / 2) * (j : ℝ) ^ (2 * (r₂ : ℝ) + 1 / 2) := by ring
    _ = (2 : ℝ) ^ (r₁ + r₂) * 2 *
          (k : ℝ) ^ (2 * (r₁ : ℝ) + 1 / 2) * (j : ℝ) ^ (2 * (r₂ : ℝ) + 1 / 2) := by
        rw [Real.mul_self_sqrt zero_le_two, pow_add]

private lemma sum_sq_basisDeriv_univariate_le {r k : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) :
    ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2)) ^ 2 *
        ∑ l ∈ Finset.range (k + 1 - r),
          ((l : ℝ) + 1 / 2) * (Polynomial.legendreDerivCoeff r k l) ^ 2 ≤
      2 * (4 : ℝ) ^ r * (k : ℝ) ^ (4 * (r : ℝ) - 1) := by
  have hk1 : 1 ≤ k := hr.trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hpref : ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2)) ^ 2 ≤ 2 * (4 : ℝ) ^ r * k := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm r 2, pow_mul]
    norm_num
    have hle : (k : ℝ) + 1 / 2 ≤ 2 * (k : ℝ) := by
      linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
    nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ r by positivity]
  have hsum :
      ∑ l ∈ Finset.range (k + 1 - r),
        ((l : ℝ) + 1 / 2) * (Polynomial.legendreDerivCoeff r k l) ^ 2 ≤
        (k : ℝ) ^ (4 * r - 2) := by
    have hterm : ∀ l ∈ Finset.range (k + 1 - r),
        ((l : ℝ) + 1 / 2) * (Polynomial.legendreDerivCoeff r k l) ^ 2 ≤
        (k : ℝ) * (k : ℝ) ^ (4 * (r - 1)) := by
      intro l hl
      have hlk : l + 1 ≤ k := by rw [Finset.mem_range] at hl; omega
      have hl_le : (l : ℝ) + 1 / 2 ≤ k := by
        linarith [show (l : ℝ) + 1 ≤ k by exact_mod_cast hlk]
      have hpow : (Polynomial.legendreDerivCoeff r k l) ^ 2 ≤ (k : ℝ) ^ (4 * (r - 1)) := by
        calc (Polynomial.legendreDerivCoeff r k l) ^ 2
            ≤ ((k : ℝ) ^ (2 * (r - 1))) ^ 2 :=
              pow_le_pow_left₀ (Polynomial.legendreDerivCoeff_nonneg r k l)
                (Polynomial.legendreDerivCoeff_le_pow hr k l) 2
          _ = (k : ℝ) ^ (4 * (r - 1)) := by
              rw [← pow_mul, show 2 * (r - 1) * 2 = 4 * (r - 1) by ring]
      exact mul_le_mul hl_le hpow (by positivity) hk_pos.le
    have hcard : ((Finset.range (k + 1 - r)).card : ℝ) ≤ k := by
      rw [Finset.card_range]
      exact_mod_cast (by omega : k + 1 - r ≤ k)
    calc ∑ l ∈ Finset.range (k + 1 - r),
          ((l : ℝ) + 1 / 2) * (Polynomial.legendreDerivCoeff r k l) ^ 2
        ≤ ∑ _l ∈ Finset.range (k + 1 - r), (k : ℝ) * (k : ℝ) ^ (4 * (r - 1)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.range (k + 1 - r)).card : ℝ) * ((k : ℝ) * (k : ℝ) ^ (4 * (r - 1))) := by simp
      _ ≤ (k : ℝ) * ((k : ℝ) * (k : ℝ) ^ (4 * (r - 1))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (k : ℝ) ^ (4 * r - 2) := by
          rw [← mul_assoc, ← sq, ← pow_add, show 2 + 4 * (r - 1) = 4 * r - 2 by omega]
  calc ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2)) ^ 2 *
        ∑ l ∈ Finset.range (k + 1 - r),
          ((l : ℝ) + 1 / 2) * (Polynomial.legendreDerivCoeff r k l) ^ 2
      ≤ (2 * (4 : ℝ) ^ r * k) * (k : ℝ) ^ (4 * r - 2) :=
        mul_le_mul hpref hsum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = 2 * (4 : ℝ) ^ r * ((k : ℝ) ^ 1 * (k : ℝ) ^ (4 * r - 2)) := by rw [pow_one]; ring
    _ = 2 * (4 : ℝ) ^ r * (k : ℝ) ^ (4 * r - 1) := by
        rw [← pow_add, show 1 + (4 * r - 2) = 4 * r - 1 by omega]
    _ = 2 * (4 : ℝ) ^ r * (k : ℝ) ^ (4 * (r : ℝ) - 1) := by
        rw [← Real.rpow_natCast (k : ℝ) (4 * r - 1)]
        have hle : 1 ≤ 4 * r := by omega
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- Power-scale upper bound on `‖basisDerivL2 r₁ r₂ k j‖` in $L_2(Q)$ for $1 \le r_1 \le k$ and
$1 \le r_2 \le j$. -/
theorem norm_basisDerivL2_le {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    ∃ C > 0, ∀ k j : ℕ, r₁ ≤ k → r₂ ≤ j →
      ‖basisDerivL2 r₁ r₂ k j‖ ≤
        C * (k : ℝ) ^ (2 * (r₁ : ℝ) - 1 / 2) * (j : ℝ) ^ (2 * (r₂ : ℝ) - 1 / 2) := by
  refine ⟨2 * (2 : ℝ) ^ (r₁ + r₂), by positivity, fun k j hk hj ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hr₁.trans hk)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (hr₂.trans hj)
  have hsq : ‖basisDerivL2 r₁ r₂ k j‖ ^ 2 ≤
      (2 * (2 : ℝ) ^ (r₁ + r₂) * (k : ℝ) ^ (2 * (r₁ : ℝ) - 1 / 2) *
        (j : ℝ) ^ (2 * (r₂ : ℝ) - 1 / 2)) ^ 2 := by
    rw [basisDerivL2_eq_ofFinsetCoeffs hr₁ hr₂ k j, norm_ofFinsetCoeffs_sq, Finset.sum_product]
    have hfact :
        (∑ l ∈ Finset.range (k + 1 - r₁), ∑ m ∈ Finset.range (j + 1 - r₂),
          ((2 : ℝ) ^ (r₁ + r₂) * Real.sqrt ((k : ℝ) + 1 / 2) *
            Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
            Real.sqrt ((m : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l *
            Polynomial.legendreDerivCoeff r₂ j m) ^ 2) =
        (((2 : ℝ) ^ r₁ * Real.sqrt ((k : ℝ) + 1 / 2)) ^ 2 *
          ∑ l ∈ Finset.range (k + 1 - r₁),
            ((l : ℝ) + 1 / 2) * (Polynomial.legendreDerivCoeff r₁ k l) ^ 2) *
        (((2 : ℝ) ^ r₂ * Real.sqrt ((j : ℝ) + 1 / 2)) ^ 2 *
          ∑ m ∈ Finset.range (j + 1 - r₂),
            ((m : ℝ) + 1 / 2) * (Polynomial.legendreDerivCoeff r₂ j m) ^ 2) := by
      rw [pow_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1 / 2),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1 / 2)]
      ring
    rw [hfact]
    have h1 := sum_sq_basisDeriv_univariate_le hr₁ hk
    have h2 := sum_sq_basisDeriv_univariate_le hr₂ hj
    have hrhs :
        (2 * (4 : ℝ) ^ r₁ * (k : ℝ) ^ (4 * (r₁ : ℝ) - 1)) *
          (2 * (4 : ℝ) ^ r₂ * (j : ℝ) ^ (4 * (r₂ : ℝ) - 1)) =
        (2 * (2 : ℝ) ^ (r₁ + r₂) * (k : ℝ) ^ (2 * (r₁ : ℝ) - 1 / 2) *
          (j : ℝ) ^ (2 * (r₂ : ℝ) - 1 / 2)) ^ 2 := by
      have hkp : ((k : ℝ) ^ (2 * (r₁ : ℝ) - 1 / 2)) ^ 2 = (k : ℝ) ^ (4 * (r₁ : ℝ) - 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le]
        congr 1; ring
      have hjp : ((j : ℝ) ^ (2 * (r₂ : ℝ) - 1 / 2)) ^ 2 = (j : ℝ) ^ (4 * (r₂ : ℝ) - 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hj_pos.le]
        congr 1; ring
      have h24 : ((2 : ℝ) ^ (r₁ + r₂)) ^ 2 = (4 : ℝ) ^ r₁ * (4 : ℝ) ^ r₂ := by
        rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm r₁ 2, mul_comm r₂ 2,
          pow_mul, pow_mul]
        norm_num
      rw [mul_pow, mul_pow, mul_pow, hkp, hjp, h24]
      ring
    rw [← hrhs]
    exact mul_le_mul h1 h2
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma summable_abs_fourierLegendreCoeff_mul_rpow {s μ α₁ α₂ : ℝ} (hs : 1 ≤ s)
    (hα : α₂ ≤ α₁) (hμ : α₁ + 1 - 1 / s < μ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) :
    Summable (fun ij : ℕ × ℕ ↦
      if 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
        |fourierLegendreCoeff f ij.1 ij.2| * (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂
      else 0) := by
  rw [memMixedSmoothSpace_def] at hf
  rcases eq_or_lt_of_le hs with rfl | hs1
  · have hα1 : α₁ < μ := by linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
    have hα2 : α₂ < μ := hα.trans_lt hα1
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun ij ↦ ?_) hf
    split_ifs with hij
    · rcases hij with ⟨hk, hj⟩
      rw [one_mul, Real.rpow_one, mixedWeight_eq_mul hk hj,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hk_le : (ij.1 : ℝ) ^ α₁ ≤ (ij.1 : ℝ) ^ μ :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) hα1.le
      have hj_le : (ij.2 : ℝ) ^ α₂ ≤ (ij.2 : ℝ) ^ μ :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj) hα2.le
      calc |fourierLegendreCoeff f ij.1 ij.2| * (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂
          = ((ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂) * |fourierLegendreCoeff f ij.1 ij.2| := by ring
        _ ≤ ((ij.1 : ℝ) ^ μ * (ij.2 : ℝ) ^ μ) * |fourierLegendreCoeff f ij.1 ij.2| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hk_le hj_le (by positivity) (by positivity)) (abs_nonneg _)
    · exact mul_nonneg (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _)
        (Real.rpow_nonneg (abs_nonneg _) _)
  · let a : ℕ × ℕ → ℝ := fun ij ↦ (mixedWeight ij.1 ij.2) ^ μ * |fourierLegendreCoeff f ij.1 ij.2|
    let b : ℕ × ℕ → ℝ := fun ij ↦
      if 1 ≤ ij.1 ∧ 1 ≤ ij.2 then (ij.1 : ℝ) ^ (α₁ - μ) * (ij.2 : ℝ) ^ (α₂ - μ) else 0
    have ha : Summable (fun ij ↦ |a ij| ^ s) := by
      refine hf.congr fun ij ↦ ?_
      dsimp only [a]
      have hnn : 0 ≤ (mixedWeight ij.1 ij.2) ^ μ * |fourierLegendreCoeff f ij.1 ij.2| :=
        mul_nonneg (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _) (abs_nonneg _)
      rw [abs_of_nonneg hnn, Real.mul_rpow (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _)
        (abs_nonneg _), ← Real.rpow_mul (mixedWeight_pos ij.1 ij.2).le, mul_comm μ s]
    let q : ℝ := s / (s - 1)
    have hs_pos : 0 < s := by linarith
    have hsm1_pos : 0 < s - 1 := by linarith
    have hq_pos : 0 < q := div_pos hs_pos hsm1_pos
    have hq1 : (α₁ - μ) * q < -1 := by
      have hdiv : (s - 1) / s = 1 - 1 / s := by field_simp [hs_pos.ne']
      have h2 : -(s - 1) / s = -(1 - 1 / s) := by rw [← hdiv]; ring
      have h1 : α₁ - μ < -(s - 1) / s := by linarith
      calc (α₁ - μ) * q < (-(s - 1) / s) * (s / (s - 1)) :=
            mul_lt_mul_of_pos_right h1 hq_pos
        _ = -1 := by field_simp [hs_pos.ne', hsm1_pos.ne']
    have hq2 : (α₂ - μ) * q < -1 :=
      (mul_le_mul_of_nonneg_right (by linarith) hq_pos.le).trans_lt hq1
    have hb_maj : Summable (fun ij : ℕ × ℕ ↦
        (ij.1 : ℝ) ^ ((α₁ - μ) * q) * (ij.2 : ℝ) ^ ((α₂ - μ) * q)) := by
      have hs_k : Summable (fun k : ℕ ↦ (k : ℝ) ^ ((α₁ - μ) * q)) :=
        Real.summable_nat_rpow.mpr hq1
      have hs_j : Summable (fun j : ℕ ↦ (j : ℝ) ^ ((α₂ - μ) * q)) :=
        Real.summable_nat_rpow.mpr hq2
      exact hs_k.mul_of_nonneg hs_j (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have hb : Summable (fun ij ↦ |b ij| ^ q) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ij ↦ ?_) hb_maj
      dsimp only [b]
      split_ifs with hij
      · have hk_nn : (0 : ℝ) ≤ ij.1 := Nat.cast_nonneg _
        have hj_nn : (0 : ℝ) ≤ ij.2 := Nat.cast_nonneg _
        have hmul_nn : 0 ≤ (ij.1 : ℝ) ^ (α₁ - μ) * (ij.2 : ℝ) ^ (α₂ - μ) := by positivity
        rw [abs_of_nonneg hmul_nn, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hk_nn, ← Real.rpow_mul hj_nn]
      · rw [abs_zero, Real.zero_rpow hq_pos.ne']
        positivity
    have hprod := (Real.tsum_mul_le_rpow_mul_rpow a b hs1 ha hb).1
    refine hprod.congr fun ij ↦ ?_
    dsimp only [a, b]
    split_ifs with hij
    · rcases hij with ⟨hk, hj⟩
      have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hk
      have hj_pos : (0 : ℝ) < ij.2 := Nat.cast_pos.mpr hj
      rw [mixedWeight_eq_mul hk hj, Real.mul_rpow hk_pos.le hj_pos.le,
        abs_of_nonneg (by positivity)]
      calc (ij.1 : ℝ) ^ μ * (ij.2 : ℝ) ^ μ * |fourierLegendreCoeff f ij.1 ij.2| *
            ((ij.1 : ℝ) ^ (α₁ - μ) * (ij.2 : ℝ) ^ (α₂ - μ))
          = |fourierLegendreCoeff f ij.1 ij.2| *
              ((ij.1 : ℝ) ^ μ * (ij.1 : ℝ) ^ (α₁ - μ)) *
              ((ij.2 : ℝ) ^ μ * (ij.2 : ℝ) ^ (α₂ - μ)) := by ring
        _ = |fourierLegendreCoeff f ij.1 ij.2| * (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂ := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hj_pos, add_sub_cancel, add_sub_cancel]
    · simp

/-- Mixed derivative series $f^{(r_1, r_2)} = \sum_{k, j} \langle f, \varphi_{k, j} \rangle
\varphi_k^{(r_1)} \varphi_j^{(r_2)}$ in $L_2(Q)$. -/
def mixedDerivL2 (r₁ r₂ : ℕ) (f : L2Square) : L2Square :=
  ∑' ij : ℕ × ℕ, fourierLegendreCoeff f ij.1 ij.2 • basisDerivL2 r₁ r₂ ij.1 ij.2

theorem mixedDerivL2_def (r₁ r₂ : ℕ) (f : L2Square) :
    mixedDerivL2 r₁ r₂ f =
      ∑' ij : ℕ × ℕ, fourierLegendreCoeff f ij.1 ij.2 • basisDerivL2 r₁ r₂ ij.1 ij.2 := by
  rfl

/-- Mixed derivative series $f^{(r_1, r_2)} = \sum_{k, j} \langle f, \varphi_{k, j} \rangle
\varphi_k^{(r_1)} \varphi_j^{(r_2)}$ in $C(Q)$. -/
def mixedDerivC (r₁ r₂ : ℕ) (f : L2Square) : CSquare :=
  ∑' ij : ℕ × ℕ, fourierLegendreCoeff f ij.1 ij.2 • basisDerivC r₁ r₂ ij.1 ij.2

theorem mixedDerivC_def (r₁ r₂ : ℕ) (f : L2Square) :
    mixedDerivC r₁ r₂ f =
      ∑' ij : ℕ × ℕ, fourierLegendreCoeff f ij.1 ij.2 • basisDerivC r₁ r₂ ij.1 ij.2 := by
  rfl

@[simp]
theorem mixedDerivL2_zero (r₁ r₂ : ℕ) : mixedDerivL2 r₁ r₂ 0 = 0 := by
  simp [mixedDerivL2_def]

@[simp]
theorem mixedDerivC_zero (r₁ r₂ : ℕ) : mixedDerivC r₁ r₂ 0 = 0 := by
  simp [mixedDerivC_def]

/-- Unconditional absolute convergence in $L_2(Q)$ of the mixed derivative series
`\label{r_deriv}` whenever $1 \le s$, $1 \le r_2 \le r_1$, $\mu > 2r_1 - 1/s + 1/2$, and
$f \in L^\mu_{s, 2}(Q)$. -/
theorem summable_norm_mixedDerivL2 {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) :
    Summable (fun ij : ℕ × ℕ ↦
      ‖fourierLegendreCoeff f ij.1 ij.2 • basisDerivL2 r₁ r₂ ij.1 ij.2‖) := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  obtain ⟨C, hC, hbd⟩ := norm_basisDerivL2_le hr₁ hr₂
  have hmaj := (summable_abs_fourierLegendreCoeff_mul_rpow hs
    (α₁ := 2 * (r₁ : ℝ) - 1 / 2) (α₂ := 2 * (r₂ : ℝ) - 1 / 2)
    (by linarith [show (r₂ : ℝ) ≤ r₁ by exact_mod_cast hr]) (by linarith) hf).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ij ↦ ?_) hmaj
  by_cases hij : r₁ ≤ ij.1 ∧ r₂ ≤ ij.2
  · have h1 : 1 ≤ ij.1 ∧ 1 ≤ ij.2 := ⟨hr₁.trans hij.1, hr₂.trans hij.2⟩
    rw [norm_smul, Real.norm_eq_abs, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    calc |fourierLegendreCoeff f ij.1 ij.2| * ‖basisDerivL2 r₁ r₂ ij.1 ij.2‖
        ≤ |fourierLegendreCoeff f ij.1 ij.2| *
            (C * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 1 / 2) *
              (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 1 / 2)) :=
          mul_le_mul_of_nonneg_left (hbd ij.1 ij.2 hij.1 hij.2) (abs_nonneg _)
      _ = C * (|fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 1 / 2) *
              (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 1 / 2)) := by ring
  · have hlt : ij.1 < r₁ ∨ ij.2 < r₂ := by omega
    rw [basisDerivL2_eq_zero_of_lt hlt, smul_zero, norm_zero]
    exact mul_nonneg hC.le (by split_ifs <;> positivity)

/-- Summability in $L_2(Q)$ of the mixed derivative series `\label{r_deriv}` under
$1 \le s$, $1 \le r_2 \le r_1$, $\mu > 2r_1 - 1/s + 1/2$, and $f \in L^\mu_{s, 2}(Q)$. -/
theorem summable_mixedDerivL2 {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) :
    Summable (fun ij : ℕ × ℕ ↦
      fourierLegendreCoeff f ij.1 ij.2 • basisDerivL2 r₁ r₂ ij.1 ij.2) :=
  (summable_norm_mixedDerivL2 hs hr₂ hr hμ hf).of_norm

/-- Unconditional absolute convergence in $C(Q)$ of the mixed derivative series `\label{r_deriv}`
whenever $1 \le s$, $1 \le r_2 \le r_1$, $\mu > 2r_1 - 1/s + 3/2$, and $f \in L^\mu_{s, 2}(Q)$. -/
theorem summable_norm_mixedDerivC {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) :
    Summable (fun ij : ℕ × ℕ ↦
      ‖fourierLegendreCoeff f ij.1 ij.2 • basisDerivC r₁ r₂ ij.1 ij.2‖) := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  obtain ⟨C, hC, hbd⟩ := norm_basisDerivC_le hr₁ hr₂
  have hmaj := (summable_abs_fourierLegendreCoeff_mul_rpow hs
    (α₁ := 2 * (r₁ : ℝ) + 1 / 2) (α₂ := 2 * (r₂ : ℝ) + 1 / 2)
    (by linarith [show (r₂ : ℝ) ≤ r₁ by exact_mod_cast hr]) (by linarith) hf).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ij ↦ ?_) hmaj
  by_cases hij : r₁ ≤ ij.1 ∧ r₂ ≤ ij.2
  · have h1 : 1 ≤ ij.1 ∧ 1 ≤ ij.2 := ⟨hr₁.trans hij.1, hr₂.trans hij.2⟩
    rw [norm_smul, Real.norm_eq_abs, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    calc |fourierLegendreCoeff f ij.1 ij.2| * ‖basisDerivC r₁ r₂ ij.1 ij.2‖
        ≤ |fourierLegendreCoeff f ij.1 ij.2| *
            (C * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) + 1 / 2) *
              (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left (hbd ij.1 ij.2 hij.1 hij.2) (abs_nonneg _)
      _ = C * (|fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) + 1 / 2) *
              (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) + 1 / 2)) := by ring
  · have hlt : ij.1 < r₁ ∨ ij.2 < r₂ := by omega
    rw [basisDerivC_eq_zero_of_lt hlt, smul_zero, norm_zero]
    exact mul_nonneg hC.le (by split_ifs <;> positivity)

/-- Summability in $C(Q)$ of the mixed derivative series `\label{r_deriv}` under
$1 \le s$, $1 \le r_2 \le r_1$, $\mu > 2r_1 - 1/s + 3/2$, and $f \in L^\mu_{s, 2}(Q)$. -/
theorem summable_mixedDerivC {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) :
    Summable (fun ij : ℕ × ℕ ↦
      fourierLegendreCoeff f ij.1 ij.2 • basisDerivC r₁ r₂ ij.1 ij.2) :=
  (summable_norm_mixedDerivC hs hr₂ hr hμ hf).of_norm

/-- Pointwise evaluation of `mixedDerivC r₁ r₂ f` at $x \in Q$ when the $C(Q)$ series converges. -/
theorem mixedDerivC_apply {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) (x : UnitSquare) :
    mixedDerivC r₁ r₂ f x =
      ∑' ij : ℕ × ℕ, fourierLegendreCoeff f ij.1 ij.2 * basisDerivC r₁ r₂ ij.1 ij.2 x := by
  let ev : CSquare →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hmap := ((summable_mixedDerivC hs hr₂ hr hμ hf).hasSum.mapL ev).tsum_eq
  rw [← mixedDerivC_def] at hmap
  simpa [ev] using hmap.symm

/-- Exact finite-sum formula for `mixedDerivL2` on any finite polynomial `ofFinsetCoeffs S c`. -/
@[simp, grind =]
theorem mixedDerivL2_ofFinsetCoeffs (r₁ r₂ : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    mixedDerivL2 r₁ r₂ (ofFinsetCoeffs S c) =
      ∑ ij ∈ S, c ij • basisDerivL2 r₁ r₂ ij.1 ij.2 := by
  rw [mixedDerivL2_def, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun ⟨k, j⟩ hij ↦ ?_
    simp [hij]
  · rintro ⟨k, j⟩ hij
    simp [hij]

/-- Exact finite-sum formula for `mixedDerivC` on any finite polynomial `ofFinsetCoeffs S c`. -/
@[simp, grind =]
theorem mixedDerivC_ofFinsetCoeffs (r₁ r₂ : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    mixedDerivC r₁ r₂ (ofFinsetCoeffs S c) =
      ∑ ij ∈ S, c ij • basisDerivC r₁ r₂ ij.1 ij.2 := by
  rw [mixedDerivC_def, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun ⟨k, j⟩ hij ↦ ?_
    simp [hij]
  · rintro ⟨k, j⟩ hij
    simp [hij]

/-- General truncation operator $\mathcal{D}_\Omega^{(r_1, r_2)} g = \sum_{(k, j) \in \Omega}
g_{k, j} \varphi_k^{(r_1)} \varphi_j^{(r_2)}$ in $L_2(Q)$. -/
def truncOpL2 (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) : L2Square :=
  ∑ ij ∈ Ω, g ij • basisDerivL2 r₁ r₂ ij.1 ij.2

theorem truncOpL2_def (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) :
    truncOpL2 r₁ r₂ Ω g = ∑ ij ∈ Ω, g ij • basisDerivL2 r₁ r₂ ij.1 ij.2 := by
  rfl

/-- General truncation operator $\mathcal{D}_\Omega^{(r_1, r_2)} g = \sum_{(k, j) \in \Omega}
g_{k, j} \varphi_k^{(r_1)} \varphi_j^{(r_2)}$ in $C(Q)$. -/
def truncOpC (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) : CSquare :=
  ∑ ij ∈ Ω, g ij • basisDerivC r₁ r₂ ij.1 ij.2

theorem truncOpC_def (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) :
    truncOpC r₁ r₂ Ω g = ∑ ij ∈ Ω, g ij • basisDerivC r₁ r₂ ij.1 ij.2 := by
  rfl

@[simp, grind =]
theorem truncOpC_apply (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) (x : UnitSquare) :
    truncOpC r₁ r₂ Ω g x = ∑ ij ∈ Ω, g ij * basisDerivC r₁ r₂ ij.1 ij.2 x := by
  rw [truncOpC_def, ContinuousMap.coe_sum, Finset.sum_apply]
  rfl

theorem truncOpL2_sub (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g₁ g₂ : ℕ × ℕ → ℝ) :
    truncOpL2 r₁ r₂ Ω g₁ - truncOpL2 r₁ r₂ Ω g₂ =
      truncOpL2 r₁ r₂ Ω (fun ij ↦ g₁ ij - g₂ ij) := by
  simp_rw [truncOpL2_def, ← Finset.sum_sub_distrib, sub_smul]

theorem truncOpC_sub (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g₁ g₂ : ℕ × ℕ → ℝ) :
    truncOpC r₁ r₂ Ω g₁ - truncOpC r₁ r₂ Ω g₂ =
      truncOpC r₁ r₂ Ω (fun ij ↦ g₁ ij - g₂ ij) := by
  simp_rw [truncOpC_def, ← Finset.sum_sub_distrib, sub_smul]

/-- Hyperbolic-cross truncation operator $\mathcal{D}_{n, \gamma}^{(r_1, r_2)} g$ in $L_2(Q)$. -/
def hcTruncL2 (r₁ r₂ : ℕ) (n γ : ℝ) (g : ℕ × ℕ → ℝ) : L2Square :=
  truncOpL2 r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ) g

theorem hcTruncL2_def (r₁ r₂ : ℕ) (n γ : ℝ) (g : ℕ × ℕ → ℝ) :
    hcTruncL2 r₁ r₂ n γ g = truncOpL2 r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ) g := by
  rfl

/-- Hyperbolic-cross truncation operator $\mathcal{D}_{n, \gamma}^{(r_1, r_2)} g$ in $C(Q)$. -/
def hcTruncC (r₁ r₂ : ℕ) (n γ : ℝ) (g : ℕ × ℕ → ℝ) : CSquare :=
  truncOpC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ) g

theorem hcTruncC_def (r₁ r₂ : ℕ) (n γ : ℝ) (g : ℕ × ℕ → ℝ) :
    hcTruncC r₁ r₂ n γ g = truncOpC r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ) g := by
  rfl

/-- Galerkin information vector $G(\Omega, f^\delta) = \{f^\delta_{k, j}\}_{(k, j) \in \Omega}$. -/
def infoVec (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) : Ω → ℝ :=
  fun ij ↦ fδ ij.1

theorem infoVec_def (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    infoVec Ω fδ = fun ij ↦ fδ ij.1 := by
  rfl

@[simp, grind =]
theorem infoVec_apply (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) (ij : Ω) :
    infoVec Ω fδ ij = fδ ij.1 := by
  rfl

/-- Truncation algorithm $\psi_\Omega^{(r_1, r_2)} : \mathbb{R}^\Omega \to L_2(Q)$ acting solely
on the Galerkin information vector on $\Omega$. -/
def truncAlgL2 (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) : L2Square :=
  ∑ ij : Ω, v ij • basisDerivL2 r₁ r₂ ij.1.1 ij.1.2

theorem truncAlgL2_def (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) :
    truncAlgL2 r₁ r₂ Ω v = ∑ ij : Ω, v ij • basisDerivL2 r₁ r₂ ij.1.1 ij.1.2 := by
  rfl

/-- Truncation algorithm $\psi_\Omega^{(r_1, r_2)} : \mathbb{R}^\Omega \to C(Q)$ acting solely
on the Galerkin information vector on $\Omega$. -/
def truncAlgC (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) : CSquare :=
  ∑ ij : Ω, v ij • basisDerivC r₁ r₂ ij.1.1 ij.1.2

theorem truncAlgC_def (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (v : Ω → ℝ) :
    truncAlgC r₁ r₂ Ω v = ∑ ij : Ω, v ij • basisDerivC r₁ r₂ ij.1.1 ij.1.2 := by
  rfl

@[simp, grind =]
theorem truncAlgL2_infoVec (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) :
    truncAlgL2 r₁ r₂ Ω (infoVec Ω g) = truncOpL2 r₁ r₂ Ω g := by
  rw [truncAlgL2_def, truncOpL2_def, ← Finset.sum_coe_sort Ω]
  rfl

@[simp, grind =]
theorem truncAlgC_infoVec (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) :
    truncAlgC r₁ r₂ Ω (infoVec Ω g) = truncOpC r₁ r₂ Ω g := by
  rw [truncAlgC_def, truncOpC_def, ← Finset.sum_coe_sort Ω]
  rfl

private lemma tsum_sub_sum_eq_tsum_ite_not_mem {ι E : Type*} [NormedAddCommGroup E]
    [DecidableEq ι] {g : ι → E} (hg : Summable g) (Ω : Finset ι) :
    Summable (fun i ↦ if i ∉ Ω then g i else 0) ∧
      (∑' i, g i) - ∑ i ∈ Ω, g i = ∑' i, if i ∉ Ω then g i else 0 := by
  let g₁ : ι → E := fun i ↦ if i ∈ Ω then g i else 0
  have hg₁ : HasSum g₁ (∑ i ∈ Ω, g i) := by
    have hsum : (∑ i ∈ Ω, g₁ i) = ∑ i ∈ Ω, g i :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hsub := hg.hasSum.sub hg₁
  have heq : (fun i ↦ g i - g₁ i) = fun i ↦ if i ∉ Ω then g i else 0 := by
    ext i; dsimp only [g₁]; by_cases h : i ∈ Ω <;> simp [h]
  rw [heq] at hsub
  exact ⟨hsub.summable, hsub.tsum_eq.symm⟩

/-- Exact Fourier–Legendre coefficient of `truncOpL2 r₁ r₂ Ω g`. -/
theorem fourierLegendreCoeff_truncOpL2 (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ)
    (l m : ℕ) :
    fourierLegendreCoeff (truncOpL2 r₁ r₂ Ω g) l m =
      ∑ ij ∈ Ω, g ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m := by
  rw [truncOpL2_def, fourierLegendreCoeff_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [fourierLegendreCoeff_smul]

/-- Parseval identity for `truncOpL2 r₁ r₂ Ω g`. -/
theorem norm_truncOpL2_sq (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) :
    ‖truncOpL2 r₁ r₂ Ω g‖ ^ 2 =
      ∑' lm : ℕ × ℕ,
        (∑ ij ∈ Ω, g ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2) ^ 2 := by
  rw [← tsum_sq_fourierLegendreCoeff]
  refine tsum_congr fun ⟨l, m⟩ ↦ ?_
  rw [fourierLegendreCoeff_truncOpL2]

/-- Exact $(l, m)$ Fourier–Legendre coefficient of `mixedDerivL2 r₁ r₂ f` under the $L_2(Q)$
convergence condition $\mu > 2r_1 - 1/s + 1/2$. -/
theorem fourierLegendreCoeff_mixedDerivL2 {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) (l m : ℕ) :
    fourierLegendreCoeff (mixedDerivL2 r₁ r₂ f) l m =
      ∑' ij : ℕ × ℕ,
        fourierLegendreCoeff f ij.1 ij.2 *
          fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m := by
  have hsum := summable_mixedDerivL2 hs hr₂ hr hμ hf
  let φ : L2Square →L[ℝ] ℝ := innerSL ℝ (Polynomial.bivariateLegendreHilbertBasis (l, m))
  have hmap := (hsum.hasSum.mapL φ).tsum_eq
  rw [← mixedDerivL2_def] at hmap
  have hlhs : φ (mixedDerivL2 r₁ r₂ f) = fourierLegendreCoeff (mixedDerivL2 r₁ r₂ f) l m := by
    simp [φ, fourierLegendreCoeff_eq_inner]
  rw [← hlhs, ← hmap]
  refine tsum_congr fun ij ↦ ?_
  simp [φ, fourierLegendreCoeff_eq_inner]

/-- Exact $(l, m)$ Fourier–Legendre coefficient of the truncation remainder
$f^{(r_1, r_2)} - \mathcal{D}_\Omega^{(r_1, r_2)} f$ in $L_2(Q)$ when $\mu > 2r_1 - 1/s + 1/2$. -/
theorem fourierLegendreCoeff_mixedDerivL2_sub_truncOpL2 {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (Ω : Finset (ℕ × ℕ)) {f : L2Square} (hf : MemMixedSmoothSpace s μ f) (l m : ℕ) :
    fourierLegendreCoeff
        (mixedDerivL2 r₁ r₂ f -
          truncOpL2 r₁ r₂ Ω (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)) l m =
      ∑' ij : ℕ × ℕ,
        if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 *
            fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) l m
        else 0 := by
  obtain ⟨hsum_rem, hrem_eq⟩ :=
    tsum_sub_sum_eq_tsum_ite_not_mem (summable_mixedDerivL2 hs hr₂ hr hμ hf) Ω
  rw [mixedDerivL2_def, truncOpL2_def, hrem_eq]
  let φ : L2Square →L[ℝ] ℝ := innerSL ℝ (Polynomial.bivariateLegendreHilbertBasis (l, m))
  have hmap := (hsum_rem.hasSum.mapL φ).tsum_eq
  have hlhs : φ (∑' i : ℕ × ℕ, if i ∉ Ω then
        fourierLegendreCoeff f i.1 i.2 • basisDerivL2 r₁ r₂ i.1 i.2 else 0) =
      fourierLegendreCoeff (∑' i : ℕ × ℕ, if i ∉ Ω then
        fourierLegendreCoeff f i.1 i.2 • basisDerivL2 r₁ r₂ i.1 i.2 else 0) l m := by
    simp [φ, fourierLegendreCoeff_eq_inner]
  rw [← hlhs, ← hmap]
  refine tsum_congr fun ij ↦ ?_
  split_ifs <;> simp [φ, fourierLegendreCoeff_eq_inner]

/-- Parseval identity for the $L_2(Q)$ truncation remainder
$f^{(r_1, r_2)} - \mathcal{D}_\Omega^{(r_1, r_2)} f$. -/
theorem norm_mixedDerivL2_sub_truncOpL2_sq {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (Ω : Finset (ℕ × ℕ)) {f : L2Square} (hf : MemMixedSmoothSpace s μ f) :
    ‖mixedDerivL2 r₁ r₂ f -
        truncOpL2 r₁ r₂ Ω (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ^ 2 =
      ∑' lm : ℕ × ℕ,
        (∑' ij : ℕ × ℕ,
          if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
          else 0) ^ 2 := by
  rw [← tsum_sq_fourierLegendreCoeff]
  refine tsum_congr fun ⟨l, m⟩ ↦ ?_
  rw [fourierLegendreCoeff_mixedDerivL2_sub_truncOpL2 hs hr₂ hr hμ Ω hf l m]

private lemma fourierLegendreCoeff_basisDerivL2_nonneg {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (k j l m : ℕ) :
    0 ≤ fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m := by
  rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
  exact mul_nonneg (mul_nonneg (by positivity) (Polynomial.legendreDerivCoeff_nonneg r₁ k l))
    (Polynomial.legendreDerivCoeff_nonneg r₂ j m)

private lemma tsum_basisDerivL2_coeff_mul_eval {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (k j : ℕ) (x : UnitSquare) :
    (∑' lm : ℕ × ℕ,
        fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) lm.1 lm.2 *
          ((Polynomial.orthonormalLegendre lm.1).eval x.1.1 *
            (Polynomial.orthonormalLegendre lm.2).eval x.1.2)) =
      basisDerivC r₁ r₂ k j x := by
  let S := Finset.range (k + 1 - r₁) ×ˢ Finset.range (j + 1 - r₂)
  rw [tsum_eq_sum (s := S), basisDerivC_apply]
  · change _ = basisDerivFun r₁ r₂ k j x.1
    rw [basisDerivFun_eq_sum hr₁ hr₂ k j x.1]
    refine Finset.sum_congr rfl fun ⟨l, m⟩ _ ↦ ?_
    rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
    rfl
  · rintro ⟨l, m⟩ hmem
    rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hmem
    rcases hmem with hl | hm
    · have hlt : k < l + r₁ := by omega
      rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring
    · have hlt : j < m + r₂ := by omega
      rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring

private lemma tsum_basisDerivL2_coeff_mul_sqrt_eq_norm {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (k j : ℕ) :
    (∑' lm : ℕ × ℕ,
        Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
          fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) lm.1 lm.2) =
      ‖basisDerivC r₁ r₂ k j‖ := by
  let onePt : UnitSquare := ⟨(1, 1), ⟨by norm_num, by norm_num⟩⟩
  by_cases hle : r₁ ≤ k ∧ r₂ ≤ j
  · rw [norm_basisDerivC_eq hr₁ hr₂ k j, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      ← basisDerivC_apply r₁ r₂ k j onePt, ← tsum_basisDerivL2_coeff_mul_eval hr₁ hr₂ k j onePt]
    refine tsum_congr fun ⟨l, m⟩ ↦ ?_
    simp only [onePt, Polynomial.eval_one_orthonormalLegendre,
      show ∀ n : ℕ, (2 * (n : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 by intro n; ring]
    ring
  · have hlt : k < r₁ ∨ j < r₂ := by omega
    rw [basisDerivL2_eq_zero_of_lt hlt, basisDerivC_eq_zero_of_lt hlt, norm_zero]
    simp

/-- Summability of the Fourier–Legendre majorant series for the $C(Q)$ truncation remainder when
$1 \le s$, $1 \le r_2 \le r_1$, $\mu > 2r_1 - 1/s + 3/2$, and $f \in L^\mu_{s, 2}(Q)$. -/
theorem summable_c_truncation_series {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (Ω : Finset (ℕ × ℕ)) {f : L2Square} (hf : MemMixedSmoothSpace s μ f) :
    Summable (fun lm : ℕ × ℕ ↦
      Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
        |∑' ij : ℕ × ℕ,
          if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
          else 0|) := by
  classical
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  let G : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun ⟨ij, lm⟩ ↦
    Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
      |if ij ∉ Ω then
        fourierLegendreCoeff f ij.1 ij.2 *
          fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
      else 0|
  have hG_row : ∀ ij : ℕ × ℕ, Summable (fun lm ↦ G (ij, lm)) := by
    intro ⟨k, j⟩
    refine summable_of_ne_finset_zero
      (s := Finset.range (k + 1 - r₁) ×ˢ Finset.range (j + 1 - r₂)) fun ⟨l, m⟩ hmem ↦ ?_
    dsimp only [G]
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hmem
    have hcoeff0 : fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m = 0 := by
      rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
      rcases hmem with hl | hm
      · have hlt : k < l + r₁ := by omega
        rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring
      · have hlt : j < m + r₂ := by omega
        rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring
    simp [hcoeff0]
  have hG_sum_le : ∀ ij : ℕ × ℕ,
      (∑' lm, G (ij, lm)) ≤ ‖fourierLegendreCoeff f ij.1 ij.2 • basisDerivC r₁ r₂ ij.1 ij.2‖ := by
    intro ij
    by_cases hmem : ij ∉ Ω
    · have hrewrite : (∑' lm, G (ij, lm)) =
          |fourierLegendreCoeff f ij.1 ij.2| *
            ∑' lm : ℕ × ℕ,
              Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
                fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun lm ↦ ?_
        dsimp only [G]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, abs_mul,
          abs_of_nonneg (fourierLegendreCoeff_basisDerivL2_nonneg hr₁ hr₂ ij.1 ij.2 lm.1 lm.2)]
        ring
      rw [hrewrite, tsum_basisDerivL2_coeff_mul_sqrt_eq_norm hr₁ hr₂, norm_smul, Real.norm_eq_abs]
    · have h0 : (∑' lm, G (ij, lm)) = 0 := by
        convert tsum_zero with lm
        dsimp only [G]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, abs_zero, mul_zero]
      rw [h0]
      exact norm_nonneg _
  have hG : Summable G := by
    rw [summable_prod_of_nonneg (fun _ ↦ by dsimp only [G]; positivity)]
    exact ⟨hG_row, Summable.of_nonneg_of_le
      (fun ij ↦ tsum_nonneg fun _ ↦ by dsimp only [G]; positivity)
      hG_sum_le (summable_norm_mixedDerivC hs hr₂ hr hμ hf)⟩
  have hG_symm : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ G p.swap) :=
    (Equiv.prodComm (ℕ × ℕ) (ℕ × ℕ)).summable_iff.mpr hG
  have hG_outer := ((summable_prod_of_nonneg
    (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ G p.swap) (fun _ ↦ by dsimp only [G]; positivity)).mp
    hG_symm)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun lm ↦ ?_) hG_outer.2
  have hcol : Summable (fun ij : ℕ × ℕ ↦
      if ij ∉ Ω then
        fourierLegendreCoeff f ij.1 ij.2 *
          fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
      else 0) := by
    have hpos : 0 < Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) := by
      positivity
    have h1 := (hG_outer.1 lm).mul_left
      (Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2))⁻¹
    refine Summable.of_norm (h1.congr fun ij ↦ ?_)
    dsimp only [Prod.swap, G]
    rw [Real.norm_eq_abs, inv_mul_cancel_left₀ hpos.ne']
  have habs :
      |∑' ij : ℕ × ℕ,
        if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 *
            fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
        else 0| ≤
      ∑' ij : ℕ × ℕ,
        |if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 *
            fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
        else 0| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hcol.norm
  calc Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
        |∑' ij : ℕ × ℕ,
          if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
          else 0|
      ≤ Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
          ∑' ij : ℕ × ℕ,
            |if ij ∉ Ω then
              fourierLegendreCoeff f ij.1 ij.2 *
                fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
            else 0| :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = ∑' ij : ℕ × ℕ, G (ij, lm) := tsum_mul_left.symm

/-- Uniform $C(Q)$ upper bound for the truncation remainder
$f^{(r_1, r_2)} - \mathcal{D}_\Omega^{(r_1, r_2)} f$ via Fourier–Legendre series exchange when
$1 \le s$, $1 \le r_2 \le r_1$, $\mu > 2r_1 - 1/s + 3/2$, and $f \in L^\mu_{s, 2}(Q)$. -/
theorem norm_mixedDerivC_sub_truncOpC_le {s μ : ℝ} {r₁ r₂ : ℕ} (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (Ω : Finset (ℕ × ℕ)) {f : L2Square} (hf : MemMixedSmoothSpace s μ f) :
    ‖mixedDerivC r₁ r₂ f -
        truncOpC r₁ r₂ Ω (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
      ∑' lm : ℕ × ℕ,
        Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
          |∑' ij : ℕ × ℕ,
            if ij ∉ Ω then
              fourierLegendreCoeff f ij.1 ij.2 *
                fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
            else 0| := by
  classical
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  rw [ContinuousMap.norm_le _ (tsum_nonneg fun _ ↦ by positivity)]
  intro x
  obtain ⟨hsum_rem, hrem_eq⟩ :=
    tsum_sub_sum_eq_tsum_ite_not_mem (summable_mixedDerivC hs hr₂ hr hμ hf) Ω
  have heval :
      (mixedDerivC r₁ r₂ f -
        truncOpC r₁ r₂ Ω (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)) x =
      ∑' ij : ℕ × ℕ,
        if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 * basisDerivC r₁ r₂ ij.1 ij.2 x
        else 0 := by
    rw [mixedDerivC_def, truncOpC_def, hrem_eq]
    let ev : CSquare →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    have hmap := (hsum_rem.hasSum.mapL ev).tsum_eq
    change ev (∑' i : ℕ × ℕ, if i ∉ Ω then
      fourierLegendreCoeff f i.1 i.2 • basisDerivC r₁ r₂ i.1 i.2 else 0) = _
    rw [← hmap]
    refine tsum_congr fun ij ↦ ?_
    split_ifs <;> simp [ev]
  rw [Real.norm_eq_abs, heval]
  let F : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun ⟨ij, lm⟩ ↦
    (if ij ∉ Ω then
      fourierLegendreCoeff f ij.1 ij.2 *
        fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
    else 0) *
      ((Polynomial.orthonormalLegendre lm.1).eval x.1.1 *
        (Polynomial.orthonormalLegendre lm.2).eval x.1.2)
  let G : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun ⟨ij, lm⟩ ↦
    Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
      |if ij ∉ Ω then
        fourierLegendreCoeff f ij.1 ij.2 *
          fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2
      else 0|
  have hFG : ∀ p : (ℕ × ℕ) × (ℕ × ℕ), |F p| ≤ G p := by
    rintro ⟨ij, lm⟩
    dsimp only [F, G]
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_mul,
      show (lm.1 : ℝ) + 1 / 2 = (2 * (lm.1 : ℝ) + 1) / 2 by ring,
      show (lm.2 : ℝ) + 1 / 2 = (2 * (lm.2 : ℝ) + 1) / 2 by ring]
    exact mul_le_mul
      (Polynomial.abs_eval_orthonormalLegendre_le lm.1 x.2.1)
      (Polynomial.abs_eval_orthonormalLegendre_le lm.2 x.2.2) (abs_nonneg _) (by positivity)
  have hG_row : ∀ ij : ℕ × ℕ, Summable (fun lm ↦ G (ij, lm)) := by
    intro ⟨k, j⟩
    refine summable_of_ne_finset_zero
      (s := Finset.range (k + 1 - r₁) ×ˢ Finset.range (j + 1 - r₂)) fun ⟨l, m⟩ hmem ↦ ?_
    dsimp only [G]
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hmem
    have hcoeff0 : fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m = 0 := by
      rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
      rcases hmem with hl | hm
      · have hlt : k < l + r₁ := by omega
        rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring
      · have hlt : j < m + r₂ := by omega
        rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring
    simp [hcoeff0]
  have hG : Summable G := by
    rw [summable_prod_of_nonneg (fun _ ↦ by dsimp only [G]; positivity)]
    refine ⟨hG_row, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp only [G]; positivity) (fun ij ↦ ?_)
      (summable_norm_mixedDerivC hs hr₂ hr hμ hf)⟩
    by_cases hmem : ij ∉ Ω
    · have hrewrite : (∑' lm, G (ij, lm)) =
          |fourierLegendreCoeff f ij.1 ij.2| *
            ∑' lm : ℕ × ℕ,
              Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
                fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun lm ↦ ?_
        dsimp only [G]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, abs_mul,
          abs_of_nonneg (fourierLegendreCoeff_basisDerivL2_nonneg hr₁ hr₂ ij.1 ij.2 lm.1 lm.2)]
        ring
      rw [hrewrite, tsum_basisDerivL2_coeff_mul_sqrt_eq_norm hr₁ hr₂, norm_smul, Real.norm_eq_abs]
    · have h0 : (∑' lm, G (ij, lm)) = 0 := by
        convert tsum_zero with lm
        dsimp only [G]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, abs_zero, mul_zero]
      rw [h0]
      exact norm_nonneg _
  have hF_abs : Summable (fun p ↦ |F p|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hFG hG
  have hF : Summable F := hF_abs.of_abs
  have hF_row : ∀ ij, Summable (fun lm ↦ F (ij, lm)) := fun ij ↦
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun lm ↦ hFG (ij, lm)) (hG_row ij)).of_abs
  have hG_symm := ((summable_prod_of_nonneg
    (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ G p.swap) (fun _ ↦ by dsimp only [G]; positivity)).mp
    ((Equiv.prodComm (ℕ × ℕ) (ℕ × ℕ)).summable_iff.mpr hG))
  have hF_col : ∀ lm, Summable (fun ij ↦ F (ij, lm)) := fun lm ↦
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ij ↦ hFG (ij, lm))
      (hG_symm.1 lm)).of_abs
  have hexpand :
      (∑' ij : ℕ × ℕ,
        if ij ∉ Ω then
          fourierLegendreCoeff f ij.1 ij.2 * basisDerivC r₁ r₂ ij.1 ij.2 x
        else 0) =
      ∑' lm : ℕ × ℕ, ∑' ij : ℕ × ℕ, F (ij, lm) := by
    have hcomm : (∑' ij : ℕ × ℕ, ∑' lm : ℕ × ℕ, F (ij, lm)) =
        ∑' lm : ℕ × ℕ, ∑' ij : ℕ × ℕ, F (ij, lm) :=
      (Summable.tsum_comm' (f := fun ij lm ↦ F (ij, lm)) hF hF_row hF_col).symm
    have hlhs :
        (∑' ij : ℕ × ℕ,
          if ij ∉ Ω then
            fourierLegendreCoeff f ij.1 ij.2 * basisDerivC r₁ r₂ ij.1 ij.2 x
          else 0) =
        ∑' ij : ℕ × ℕ, ∑' lm : ℕ × ℕ, F (ij, lm) := by
      refine tsum_congr fun ij ↦ ?_
      by_cases hmem : ij ∉ Ω
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
          ← tsum_basisDerivL2_coeff_mul_eval hr₁ hr₂ ij.1 ij.2 x, ← tsum_mul_left]
        refine tsum_congr fun lm ↦ ?_
        dsimp only [F]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, mul_assoc]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
        symm
        convert tsum_zero with lm
        dsimp only [F]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, zero_mul]
    exact hlhs.trans hcomm
  rw [hexpand]
  have hout_sum : Summable (fun lm ↦ ∑' ij, F (ij, lm)) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun lm ↦ ?_) hG_symm.2)
    rw [Real.norm_eq_abs]
    have habs_col : |∑' ij, F (ij, lm)| ≤ ∑' ij, |F (ij, lm)| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hF_col lm).norm
    exact habs_col.trans ((hF_col lm).norm.tsum_le_tsum (fun ij ↦ hFG (ij, lm)) (hG_symm.1 lm))
  have habs_out : |∑' lm, ∑' ij, F (ij, lm)| ≤ ∑' lm, |∑' ij, F (ij, lm)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hout_sum.norm
  refine habs_out.trans (hout_sum.abs.tsum_le_tsum (fun lm ↦ ?_)
    (summable_c_truncation_series hs hr₂ hr hμ Ω hf))
  have hF_split : (∑' ij : ℕ × ℕ, F (ij, lm)) =
      (∑' ij : ℕ × ℕ, if ij ∉ Ω then fourierLegendreCoeff f ij.1 ij.2 *
        fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 else 0) *
      ((Polynomial.orthonormalLegendre lm.1).eval x.1.1 *
        (Polynomial.orthonormalLegendre lm.2).eval x.1.2) := by
    dsimp only [F]
    exact tsum_mul_right
  change |∑' ij : ℕ × ℕ, F (ij, lm)| ≤ _
  rw [hF_split, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_mul,
    show (lm.1 : ℝ) + 1 / 2 = (2 * (lm.1 : ℝ) + 1) / 2 by ring,
    show (lm.2 : ℝ) + 1 / 2 = (2 * (lm.2 : ℝ) + 1) / 2 by ring]
  exact mul_le_mul
    (Polynomial.abs_eval_orthonormalLegendre_le lm.1 x.2.1)
    (Polynomial.abs_eval_orthonormalLegendre_le lm.2 x.2.2) (abs_nonneg _) (by positivity)

/-- Uniform $C(Q)$ upper bound for a finite truncation sum `truncOpC r₁ r₂ Ω g` when
$r_1, r_2 \ge 1$. -/
theorem norm_truncOpC_le {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (Ω : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) :
    ‖truncOpC r₁ r₂ Ω g‖ ≤
      ∑' lm : ℕ × ℕ,
        Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
          |∑ ij ∈ Ω, g ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2| := by
  let S := Ω.biUnion fun ij ↦ Finset.range (ij.1 + 1 - r₁) ×ˢ Finset.range (ij.2 + 1 - r₂)
  have hfin : ∀ lm ∉ S,
      ∑ ij ∈ Ω, g ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 = 0 := by
    rintro ⟨l, m⟩ hnot
    refine Finset.sum_eq_zero fun ⟨k, j⟩ hk ↦ ?_
    have hmem : (l, m) ∉ Finset.range (k + 1 - r₁) ×ˢ Finset.range (j + 1 - r₂) := fun h ↦
      hnot (Finset.mem_biUnion.mpr ⟨(k, j), hk, h⟩)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hmem
    rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
    rcases hmem with hl | hm
    · have hlt : k < l + r₁ := by omega
      rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring
    · have hlt : j < m + r₂ := by omega
      rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring
  rw [ContinuousMap.norm_le _ (tsum_nonneg fun _ ↦ by positivity)]
  intro x
  rw [Real.norm_eq_abs, truncOpC_apply, tsum_eq_sum (s := S) (fun lm hlm ↦ by simp [hfin lm hlm])]
  have hexp :
      ∑ ij ∈ Ω, g ij * basisDerivC r₁ r₂ ij.1 ij.2 x =
        ∑ lm ∈ S, (∑ ij ∈ Ω, g ij *
          fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2) *
          ((Polynomial.orthonormalLegendre lm.1).eval x.1.1 *
            (Polynomial.orthonormalLegendre lm.2).eval x.1.2) := by
    have h1 : ∀ ij ∈ Ω,
        g ij * basisDerivC r₁ r₂ ij.1 ij.2 x =
          ∑ lm ∈ S, g ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 *
            ((Polynomial.orthonormalLegendre lm.1).eval x.1.1 *
              (Polynomial.orthonormalLegendre lm.2).eval x.1.2) := by
      intro ij hij
      rw [← tsum_basisDerivL2_coeff_mul_eval hr₁ hr₂ ij.1 ij.2 x, tsum_eq_sum (s := S)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lm _ ↦ by ring
      · rintro ⟨l, m⟩ hnot
        have hmem : (l, m) ∉ Finset.range (ij.1 + 1 - r₁) ×ˢ Finset.range (ij.2 + 1 - r₂) :=
          fun h ↦ hnot (Finset.mem_biUnion.mpr ⟨ij, hij, h⟩)
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hmem
        rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ ij.1 ij.2 l m]
        rcases hmem with hl | hm
        · have hlt : ij.1 < l + r₁ := by omega
          rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring
        · have hlt : ij.2 < m + r₂ := by omega
          rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hlt]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun lm _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun lm _ ↦ ?_)
  rw [abs_mul, abs_mul, mul_comm |∑ ij ∈ Ω, _|,
    show (lm.1 : ℝ) + 1 / 2 = (2 * (lm.1 : ℝ) + 1) / 2 by ring,
    show (lm.2 : ℝ) + 1 / 2 = (2 * (lm.2 : ℝ) + 1) / 2 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (Polynomial.abs_eval_orthonormalLegendre_le lm.1 x.2.1)
    (Polynomial.abs_eval_orthonormalLegendre_le lm.2 x.2.2) (abs_nonneg _) (by positivity))
    (abs_nonneg _)

/-! ### 6. Galerkin Information, Worst-Case Algorithm Error, and Minimal Radius -/

/-- Admissibility of a finite index domain $\Omega \subset [r_1, \infty) \times [r_2, \infty)$. -/
def IsAdmissibleDomain (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) : Prop :=
  ∀ ij ∈ Ω, r₁ ≤ ij.1 ∧ r₂ ≤ ij.2

theorem isAdmissibleDomain_def (r₁ r₂ : ℕ) (Ω : Finset (ℕ × ℕ)) :
    IsAdmissibleDomain r₁ r₂ Ω ↔ ∀ ij ∈ Ω, r₁ ≤ ij.1 ∧ r₂ ≤ ij.2 := by
  exact Iff.rfl

/-- Every hyperbolic cross `Real.hyperbolicCross r₁ r₂ n γ` lies in
$[r_1, \infty) \times [r_2, \infty)$. -/
theorem isAdmissibleDomain_hyperbolicCross (r₁ r₂ : ℕ) (n γ : ℝ) :
    IsAdmissibleDomain r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ) := by
  intro ij hij
  rw [Real.hyperbolicCross_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc] at hij
  exact ⟨hij.1.1.1, hij.1.2.1⟩

/-- Worst-case $L_2(Q)$ error $\varepsilon_\delta(L^\mu_{s, 2}, \psi(\Omega), L_2, \ell_p)$ of a
numerical differentiation algorithm $\psi : \mathbb{R}^\Omega \to L_2(Q)$. -/
def algorithmErrorL2 (r₁ r₂ : ℕ) (s μ : ℝ) (p : ENNReal) (δ : ℝ)
    (Ω : Finset (ℕ × ℕ)) (ψ : (Ω → ℝ) → L2Square) : ENNReal :=
  ⨆ (f : L2Square) (_ : InMixedSmoothBall s μ f),
    ⨆ (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedData p δ f fδ),
      ENNReal.ofReal ‖mixedDerivL2 r₁ r₂ f - ψ (infoVec Ω fδ)‖

theorem algorithmErrorL2_def (r₁ r₂ : ℕ) (s μ : ℝ) (p : ENNReal) (δ : ℝ)
    (Ω : Finset (ℕ × ℕ)) (ψ : (Ω → ℝ) → L2Square) :
    algorithmErrorL2 r₁ r₂ s μ p δ Ω ψ =
      ⨆ (f : L2Square) (_ : InMixedSmoothBall s μ f),
        ⨆ (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedData p δ f fδ),
          ENNReal.ofReal ‖mixedDerivL2 r₁ r₂ f - ψ (infoVec Ω fδ)‖ := by
  rfl

/-- Worst-case $C(Q)$ error $\varepsilon_\delta(L^\mu_{s, 2}, \psi(\Omega), C, \ell_p)$ of a
numerical differentiation algorithm $\psi : \mathbb{R}^\Omega \to C(Q)$. -/
def algorithmErrorC (r₁ r₂ : ℕ) (s μ : ℝ) (p : ENNReal) (δ : ℝ)
    (Ω : Finset (ℕ × ℕ)) (ψ : (Ω → ℝ) → CSquare) : ENNReal :=
  ⨆ (f : L2Square) (_ : InMixedSmoothBall s μ f),
    ⨆ (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedData p δ f fδ),
      ENNReal.ofReal ‖mixedDerivC r₁ r₂ f - ψ (infoVec Ω fδ)‖

theorem algorithmErrorC_def (r₁ r₂ : ℕ) (s μ : ℝ) (p : ENNReal) (δ : ℝ)
    (Ω : Finset (ℕ × ℕ)) (ψ : (Ω → ℝ) → CSquare) :
    algorithmErrorC r₁ r₂ s μ p δ Ω ψ =
      ⨆ (f : L2Square) (_ : InMixedSmoothBall s μ f),
        ⨆ (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedData p δ f fδ),
          ENNReal.ofReal ‖mixedDerivC r₁ r₂ f - ψ (infoVec Ω fδ)‖ := by
  rfl

/-- Minimal radius of Galerkin information $R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, L_2, \ell_p)$
over all admissible domains $\Omega \subset [r_1, \infty) \times [r_2, \infty)$ with
$\mathrm{card}(\Omega) \le N$ and all algorithms $\psi : \mathbb{R}^\Omega \to L_2(Q)$. -/
def minimalGalerkinRadiusL2 (r₁ r₂ N : ℕ) (s μ : ℝ) (p : ENNReal) (δ : ℝ) : ENNReal :=
  ⨅ (Ω : Finset (ℕ × ℕ)) (_ : IsAdmissibleDomain r₁ r₂ Ω) (_ : Ω.card ≤ N),
    ⨅ (ψ : (Ω → ℝ) → L2Square), algorithmErrorL2 r₁ r₂ s μ p δ Ω ψ

theorem minimalGalerkinRadiusL2_def (r₁ r₂ N : ℕ) (s μ : ℝ) (p : ENNReal) (δ : ℝ) :
    minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : IsAdmissibleDomain r₁ r₂ Ω) (_ : Ω.card ≤ N),
        ⨅ (ψ : (Ω → ℝ) → L2Square), algorithmErrorL2 r₁ r₂ s μ p δ Ω ψ := by
  rfl

/-- Minimal radius of Galerkin information $R^{(r_1, r_2)}_{N, \delta}(L^\mu_{s, 2}, C, \ell_p)$
over all admissible domains $\Omega \subset [r_1, \infty) \times [r_2, \infty)$ with
$\mathrm{card}(\Omega) \le N$ and all algorithms $\psi : \mathbb{R}^\Omega \to C(Q)$. -/
def minimalGalerkinRadiusC (r₁ r₂ N : ℕ) (s μ : ℝ) (p : ENNReal) (δ : ℝ) : ENNReal :=
  ⨅ (Ω : Finset (ℕ × ℕ)) (_ : IsAdmissibleDomain r₁ r₂ Ω) (_ : Ω.card ≤ N),
    ⨅ (ψ : (Ω → ℝ) → CSquare), algorithmErrorC r₁ r₂ s μ p δ Ω ψ

theorem minimalGalerkinRadiusC_def (r₁ r₂ N : ℕ) (s μ : ℝ) (p : ENNReal) (δ : ℝ) :
    minimalGalerkinRadiusC r₁ r₂ N s μ p δ =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : IsAdmissibleDomain r₁ r₂ Ω) (_ : Ω.card ≤ N),
        ⨅ (ψ : (Ω → ℝ) → CSquare), algorithmErrorC r₁ r₂ s μ p δ Ω ψ := by
  rfl

theorem algorithmErrorL2_le_of_forall {r₁ r₂ : ℕ} {s μ : ℝ} {p : ENNReal} {δ E : ℝ}
    {Ω : Finset (ℕ × ℕ)} {ψ : (Ω → ℝ) → L2Square}
    (h : ∀ f, InMixedSmoothBall s μ f → ∀ fδ, IsPerturbedData p δ f fδ →
      ‖mixedDerivL2 r₁ r₂ f - ψ (infoVec Ω fδ)‖ ≤ E) :
    algorithmErrorL2 r₁ r₂ s μ p δ Ω ψ ≤ ENNReal.ofReal E := by
  rw [algorithmErrorL2_def]
  exact iSup₂_le fun f hf ↦ iSup₂_le fun fδ hfδ ↦ ENNReal.ofReal_le_ofReal (h f hf fδ hfδ)

theorem algorithmErrorC_le_of_forall {r₁ r₂ : ℕ} {s μ : ℝ} {p : ENNReal} {δ E : ℝ}
    {Ω : Finset (ℕ × ℕ)} {ψ : (Ω → ℝ) → CSquare}
    (h : ∀ f, InMixedSmoothBall s μ f → ∀ fδ, IsPerturbedData p δ f fδ →
      ‖mixedDerivC r₁ r₂ f - ψ (infoVec Ω fδ)‖ ≤ E) :
    algorithmErrorC r₁ r₂ s μ p δ Ω ψ ≤ ENNReal.ofReal E := by
  rw [algorithmErrorC_def]
  exact iSup₂_le fun f hf ↦ iSup₂_le fun fδ hfδ ↦ ENNReal.ofReal_le_ofReal (h f hf fδ hfδ)

/-- Upper-bound witness principle for `minimalGalerkinRadiusL2`. -/
theorem minimalGalerkinRadiusL2_le_algorithmErrorL2 {r₁ r₂ N : ℕ} {s μ : ℝ} {p : ENNReal} {δ : ℝ}
    {Ω : Finset (ℕ × ℕ)} (hΩ : IsAdmissibleDomain r₁ r₂ Ω) (hcard : Ω.card ≤ N)
    (ψ : (Ω → ℝ) → L2Square) :
    minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ ≤ algorithmErrorL2 r₁ r₂ s μ p δ Ω ψ := by
  rw [minimalGalerkinRadiusL2_def]
  exact iInf_le_of_le Ω (iInf_le_of_le hΩ (iInf_le_of_le hcard (iInf_le _ ψ)))

/-- Upper-bound witness principle for `minimalGalerkinRadiusC`. -/
theorem minimalGalerkinRadiusC_le_algorithmErrorC {r₁ r₂ N : ℕ} {s μ : ℝ} {p : ENNReal} {δ : ℝ}
    {Ω : Finset (ℕ × ℕ)} (hΩ : IsAdmissibleDomain r₁ r₂ Ω) (hcard : Ω.card ≤ N)
    (ψ : (Ω → ℝ) → CSquare) :
    minimalGalerkinRadiusC r₁ r₂ N s μ p δ ≤ algorithmErrorC r₁ r₂ s μ p δ Ω ψ := by
  rw [minimalGalerkinRadiusC_def]
  exact iInf_le_of_le Ω (iInf_le_of_le hΩ (iInf_le_of_le hcard (iInf_le _ ψ)))

/-- Antitonicity of `minimalGalerkinRadiusL2` in the information budget $N$. -/
theorem minimalGalerkinRadiusL2_antitone_N {r₁ r₂ N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (s μ : ℝ)
    (p : ENNReal) (δ : ℝ) :
    minimalGalerkinRadiusL2 r₁ r₂ N₂ s μ p δ ≤ minimalGalerkinRadiusL2 r₁ r₂ N₁ s μ p δ := by
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hcard ↦ le_iInf fun ψ ↦ ?_
  exact minimalGalerkinRadiusL2_le_algorithmErrorL2 hΩ (hcard.trans hN) ψ

/-- Antitonicity of `minimalGalerkinRadiusC` in the information budget $N$. -/
theorem minimalGalerkinRadiusC_antitone_N {r₁ r₂ N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (s μ : ℝ)
    (p : ENNReal) (δ : ℝ) :
    minimalGalerkinRadiusC r₁ r₂ N₂ s μ p δ ≤ minimalGalerkinRadiusC r₁ r₂ N₁ s μ p δ := by
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hcard ↦ le_iInf fun ψ ↦ ?_
  exact minimalGalerkinRadiusC_le_algorithmErrorC hΩ (hcard.trans hN) ψ

/-- Information-based complexity diameter lower bound for `algorithmErrorL2`: any two functions
$f_1, f_2$ in the class sharing a common $\delta$-perturbed information vector on $\Omega$ force
$\frac{1}{2}\|f_1^{(r_1, r_2)} - f_2^{(r_1, r_2)}\|_{L_2} \le \varepsilon_\delta(\psi)$. -/
theorem half_norm_sub_le_algorithmErrorL2 {r₁ r₂ : ℕ} {s μ : ℝ} {p : ENNReal} {δ : ℝ}
    {Ω : Finset (ℕ × ℕ)} (ψ : (Ω → ℝ) → L2Square) {f₁ f₂ : L2Square}
    {fδ₁ fδ₂ : ℕ × ℕ → ℝ} (hf₁ : InMixedSmoothBall s μ f₁) (hf₂ : InMixedSmoothBall s μ f₂)
    (hp₁ : IsPerturbedData p δ f₁ fδ₁) (hp₂ : IsPerturbedData p δ f₂ fδ₂)
    (hinfo : infoVec Ω fδ₁ = infoVec Ω fδ₂) :
    ENNReal.ofReal (‖mixedDerivL2 r₁ r₂ f₁ - mixedDerivL2 r₁ r₂ f₂‖ / 2) ≤
      algorithmErrorL2 r₁ r₂ s μ p δ Ω ψ := by
  have htri : ‖mixedDerivL2 r₁ r₂ f₁ - mixedDerivL2 r₁ r₂ f₂‖ ≤
      ‖mixedDerivL2 r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖ +
        ‖mixedDerivL2 r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖ := by
    rw [← hinfo, show mixedDerivL2 r₁ r₂ f₁ - mixedDerivL2 r₁ r₂ f₂ =
      (mixedDerivL2 r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)) -
        (mixedDerivL2 r₁ r₂ f₂ - ψ (infoVec Ω fδ₁)) by abel]
    exact norm_sub_le _ _
  have hmax : ‖mixedDerivL2 r₁ r₂ f₁ - mixedDerivL2 r₁ r₂ f₂‖ / 2 ≤
      max ‖mixedDerivL2 r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖
        ‖mixedDerivL2 r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖ := by
    linarith [le_max_left ‖mixedDerivL2 r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖
      ‖mixedDerivL2 r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖,
      le_max_right ‖mixedDerivL2 r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖
      ‖mixedDerivL2 r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖]
  have hle₁ : ENNReal.ofReal ‖mixedDerivL2 r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖ ≤
      algorithmErrorL2 r₁ r₂ s μ p δ Ω ψ := by
    rw [algorithmErrorL2_def]
    exact le_iSup₂_of_le f₁ hf₁ (le_iSup₂_of_le fδ₁ hp₁ le_rfl)
  have hle₂ : ENNReal.ofReal ‖mixedDerivL2 r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖ ≤
      algorithmErrorL2 r₁ r₂ s μ p δ Ω ψ := by
    rw [algorithmErrorL2_def]
    exact le_iSup₂_of_le f₂ hf₂ (le_iSup₂_of_le fδ₂ hp₂ le_rfl)
  calc ENNReal.ofReal (‖mixedDerivL2 r₁ r₂ f₁ - mixedDerivL2 r₁ r₂ f₂‖ / 2)
      ≤ ENNReal.ofReal (max ‖mixedDerivL2 r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖
          ‖mixedDerivL2 r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖) := ENNReal.ofReal_le_ofReal hmax
    _ = max (ENNReal.ofReal ‖mixedDerivL2 r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖)
          (ENNReal.ofReal ‖mixedDerivL2 r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖) :=
        ENNReal.ofReal_max _ _
    _ ≤ algorithmErrorL2 r₁ r₂ s μ p δ Ω ψ := max_le hle₁ hle₂

/-- Information-based complexity diameter lower bound for `algorithmErrorC`: any two functions
$f_1, f_2$ in the class sharing a common $\delta$-perturbed information vector on $\Omega$ force
$\frac{1}{2}\|f_1^{(r_1, r_2)} - f_2^{(r_1, r_2)}\|_C \le \varepsilon_\delta(\psi)$. -/
theorem half_norm_sub_le_algorithmErrorC {r₁ r₂ : ℕ} {s μ : ℝ} {p : ENNReal} {δ : ℝ}
    {Ω : Finset (ℕ × ℕ)} (ψ : (Ω → ℝ) → CSquare) {f₁ f₂ : L2Square}
    {fδ₁ fδ₂ : ℕ × ℕ → ℝ} (hf₁ : InMixedSmoothBall s μ f₁) (hf₂ : InMixedSmoothBall s μ f₂)
    (hp₁ : IsPerturbedData p δ f₁ fδ₁) (hp₂ : IsPerturbedData p δ f₂ fδ₂)
    (hinfo : infoVec Ω fδ₁ = infoVec Ω fδ₂) :
    ENNReal.ofReal (‖mixedDerivC r₁ r₂ f₁ - mixedDerivC r₁ r₂ f₂‖ / 2) ≤
      algorithmErrorC r₁ r₂ s μ p δ Ω ψ := by
  have htri : ‖mixedDerivC r₁ r₂ f₁ - mixedDerivC r₁ r₂ f₂‖ ≤
      ‖mixedDerivC r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖ +
        ‖mixedDerivC r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖ := by
    rw [← hinfo, show mixedDerivC r₁ r₂ f₁ - mixedDerivC r₁ r₂ f₂ =
      (mixedDerivC r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)) -
        (mixedDerivC r₁ r₂ f₂ - ψ (infoVec Ω fδ₁)) by abel]
    exact norm_sub_le _ _
  have hmax : ‖mixedDerivC r₁ r₂ f₁ - mixedDerivC r₁ r₂ f₂‖ / 2 ≤
      max ‖mixedDerivC r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖
        ‖mixedDerivC r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖ := by
    linarith [le_max_left ‖mixedDerivC r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖
      ‖mixedDerivC r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖,
      le_max_right ‖mixedDerivC r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖
      ‖mixedDerivC r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖]
  have hle₁ : ENNReal.ofReal ‖mixedDerivC r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖ ≤
      algorithmErrorC r₁ r₂ s μ p δ Ω ψ := by
    rw [algorithmErrorC_def]
    exact le_iSup₂_of_le f₁ hf₁ (le_iSup₂_of_le fδ₁ hp₁ le_rfl)
  have hle₂ : ENNReal.ofReal ‖mixedDerivC r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖ ≤
      algorithmErrorC r₁ r₂ s μ p δ Ω ψ := by
    rw [algorithmErrorC_def]
    exact le_iSup₂_of_le f₂ hf₂ (le_iSup₂_of_le fδ₂ hp₂ le_rfl)
  calc ENNReal.ofReal (‖mixedDerivC r₁ r₂ f₁ - mixedDerivC r₁ r₂ f₂‖ / 2)
      ≤ ENNReal.ofReal (max ‖mixedDerivC r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖
          ‖mixedDerivC r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖) := ENNReal.ofReal_le_ofReal hmax
    _ = max (ENNReal.ofReal ‖mixedDerivC r₁ r₂ f₁ - ψ (infoVec Ω fδ₁)‖)
          (ENNReal.ofReal ‖mixedDerivC r₁ r₂ f₂ - ψ (infoVec Ω fδ₂)‖) :=
        ENNReal.ofReal_max _ _
    _ ≤ algorithmErrorC r₁ r₂ s μ p δ Ω ψ := max_le hle₁ hle₂

end Papers.arxiv_2309_09710
