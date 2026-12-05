module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Sublinear Convergence
   Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments",
   arXiv:2303.17192, https://arxiv.org/abs/2303.17192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Papers.arxiv_2303_17192.Defs
public import Papers.arxiv_2303_17192.MonotoneInclusions

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Past-Extragradient Method for Monotone Inclusions (Section 4, Option 2)

Formalization of Section 4 (Option 2: Past-Extragradient / Popov's method for monotone inclusions)
of Quoc Tran-Dinh's survey *Sublinear Convergence Rates of Extragradient-Type Methods: A Survey on
Classical and Recent Developments* (`arXiv:2303.17192v1`):

- Theorem 4.1(b):
  - `pegNI_best_iterate`: best-iterate $\mathcal{O}(1/\sqrt{k})$ rate
    `\label{eq:PEG4NI_convergence_03}` and vanishing limits `\label{eq:EG4NI_convergence_01}`.
  - `pegNI_last_iterate`: last-iterate $\mathcal{O}(1/\sqrt{k})$ rate
    `\label{eq:EG4NI_monotone_est2}` (repaired with $t = 1/2$, $m_0$ multiplying $\hat{C}_0$, and
    $L^2$ included in $m_0$).
  - `pegNI_fbResidual_rate_and_tendsto`: forward–backward residual bounds
    `\label{eq:EG4NI_convergence_02_03}` for both $x^l$ and $y^l$ when $T$ is maximally monotone.
  - `pegNI_tendsto_toWeakSpace`: infinite-dimensional Hilbert-space weak convergence extension
    (scoped to maximally monotone $T$ and monotone $F$) via Lyapunov distance convergence and
    Šmulian weak sequential compactness.
  - `pegNI_tendsto_finiteDimensional` & `pegNI_tendsto_finiteDimensional_of_maximal`: strong
    convergence in finite-dimensional real inner product spaces (under closed graph of $T$, or
    maximal $3$-cyclic monotonicity) when $\mathrm{zer}(F + T) \ne \emptyset$ and $F$ is
    star-monotone at every solution in $\mathrm{zer}(F + T)$ (yielding a unique limit
    $\bar{x} \in \mathrm{zer}(F + T)$).

## Main declarations

- `Papers.arxiv_2303_17192.pegNI_best_iterate`, `Papers.arxiv_2303_17192.pegNI_last_iterate`
  (Theorem 4.1(b))
- `Papers.arxiv_2303_17192.pegNI_fbResidual_rate_and_tendsto`
- `Papers.arxiv_2303_17192.pegNI_tendsto_toWeakSpace`,
  `Papers.arxiv_2303_17192.pegNI_tendsto_finiteDimensional`,
  `Papers.arxiv_2303_17192.pegNI_tendsto_finiteDimensional_of_maximal`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 4:
  - `\label{th:EG4NI_convergence}` (Part (b)): `pegNI_best_iterate`, `pegNI_last_iterate`,
    `pegNI_fbResidual_rate_and_tendsto`, `pegNI_tendsto_toWeakSpace`,
    `pegNI_tendsto_finiteDimensional`, `pegNI_tendsto_finiteDimensional_of_maximal`

## Formalization notes

See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) for Theorem 4.1(b):
- $\beta \in (0, 1]$ is needed for the best-iterate descent and $\beta = 1$ for last-iterate
  monotonicity.
- Star-monotonicity at a single $x^\star$ does not yield convergence unless it holds on all of
  $\mathrm{zer}(F + T)$.
- The scaling factor $\eta^2$ was dropped from $2 L^2 \eta^2$ in `\label{eq:EG4NI_th41_proof2}`.
- In Part (b) last-iterate bound `\label{eq:EG4NI_monotone_est2}`, the factor $m_0$ multiplies
  rather than divides $\hat{C}_0$, includes $L^2$ in $m_0 = \max\{\kappa L^2 / \psi, 1\}$, and
  uses $t = 1/2$ in Lemma 4.1(2) instead of $t = 1/8$.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section PastExtragradientInclusions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Theorem 4.1(b): Past-EG Method for Monotone Inclusions -/

private lemma pegNI_lyapunov_step {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    {x y yPrev ζ ξ : ℕ → H} (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1)))
    (k : ℕ) :
    let V : ℕ → ℝ := fun j ↦ ‖x j - xStar‖ ^ 2 + 3 * L * η / 2 * ‖x j - yPrev j‖ ^ 2
    V (k + 1) ≤ V k -
      ((β - 3 * L * η) * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) +
        L * η / 2 * ‖x (k + 1) - y k‖ ^ 2) := by
  intro V
  have hkey := egNI_key_estimate_dist hT hη hβ0.ne' (mul_pos hL hη) (hseq k) hxStar
  have hFy_diff : ‖F (y k) - F (yPrev k)‖ ^ 2 ≤
      3 * L ^ 2 * ‖x k - y k‖ ^ 2 + 3 * L ^ 2 / 2 * ‖x k - yPrev k‖ ^ 2 := by
    have htri : ‖F (y k) - F (yPrev k)‖ ^ 2 ≤
        (1 + (2 : ℝ)) * ‖F (y k) - F (x k)‖ ^ 2 +
          (1 + 1 / (2 : ℝ)) * ‖F (x k) - F (yPrev k)‖ ^ 2 := by
      have hrew : F (y k) - F (yPrev k) = (F (y k) - F (x k)) + (F (x k) - F (yPrev k)) := by abel
      rw [hrew]
      exact norm_add_sq_le_young (by norm_num) (F (y k) - F (x k)) (F (x k) - F (yPrev k))
    have hl1 := hF_lip.norm_sub_sq_le (y k) (x k)
    have hl2 := hF_lip.norm_sub_sq_le (x k) (yPrev k)
    rw [norm_sub_rev (y k) (x k)] at hl1
    linarith
  have hlip_s : η ^ 2 / (L * η) * ‖F (y k) - F (yPrev k)‖ ^ 2 ≤
      3 * L * η * ‖x k - y k‖ ^ 2 + 3 * L * η / 2 * ‖x k - yPrev k‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hFy_diff (show 0 ≤ η ^ 2 / (L * η) by positivity)
    have heq : η ^ 2 / (L * η) * (3 * L ^ 2 * ‖x k - y k‖ ^ 2 +
          3 * L ^ 2 / 2 * ‖x k - yPrev k‖ ^ 2) =
        3 * L * η * ‖x k - y k‖ ^ 2 + 3 * L * η / 2 * ‖x k - yPrev k‖ ^ 2 := by
      field_simp [hL.ne', hη.ne']
    linarith
  have hstar := hF_star (y k)
  have h1mβ : 0 ≤ (1 - β) * ‖x (k + 1) - x k‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hVsucc : V (k + 1) = ‖x (k + 1) - xStar‖ ^ 2 +
      3 * L * η / 2 * ‖x (k + 1) - y k‖ ^ 2 := by simp [V, hyPrev_succ]
  simp only [V] at hVsucc ⊢
  nlinarith

private lemma pegNI_sum_d_le {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1)))
    (n : ℕ) :
    ∑ l ∈ Finset.range n,
      ((β - 3 * L * η) * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) +
        L * η / 2 * ‖x (l + 1) - y l‖ ^ 2) ≤ ‖x 0 - xStar‖ ^ 2 := by
  let V : ℕ → ℝ := fun k ↦ ‖x k - xStar‖ ^ 2 + 3 * L * η / 2 * ‖x k - yPrev k‖ ^ 2
  have hV0 : V 0 = ‖x 0 - xStar‖ ^ 2 := by simp [V, hyPrev0]
  have hVnn : 0 ≤ V n := by positivity
  have htel := sum_le_sub_of_step_le (V := V)
    (d := fun l ↦ (β - 3 * L * η) * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) +
      L * η / 2 * ‖x (l + 1) - y l‖ ^ 2)
    (fun k ↦ pegNI_lyapunov_step hT hF_lip hF_star hxStar hL hβ0 hβ1 hη hyPrev_succ hseq k) n
  rw [hV0] at htel
  linarith

private lemma pegNI_sum_xy_le {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (h3Lη : 3 * L * η < β)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1)))
    (n : ℕ) :
    ∑ l ∈ Finset.range n, (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) ≤
      ‖x 0 - xStar‖ ^ 2 / (β - 3 * L * η) := by
  have hden : 0 < β - 3 * L * η := by linarith
  have hsum_d := pegNI_sum_d_le hT hF_lip hF_star hxStar hL hβ0 hβ1 hη hyPrev0 hyPrev_succ hseq n
  have hle_sum :
      (β - 3 * L * η) * ∑ l ∈ Finset.range n, (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) ≤
        ∑ l ∈ Finset.range n,
          ((β - 3 * L * η) * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) +
            L * η / 2 * ‖x (l + 1) - y l‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ by
      linarith [show 0 ≤ L * η / 2 * ‖x (l + 1) - y l‖ ^ 2 by positivity]
  exact (le_div_iff₀' hden).mpr (hle_sum.trans hsum_d)

/-- **Theorem 4.1(b)** (`\label{th:EG4NI_convergence}`, best-iterate rate and limits):
for any sequence $(x^k, y^k, \zeta^k, \xi^k)$ generated by `\label{eq:EG4NI}` with Option 2
($u^k = F(y^{k-1})$ with $y^{-1} = x^0$), $T$ $3$-cyclically monotone, $F$ $L$-Lipschitz and
star-monotone at $x^\star \in \mathrm{zer}(F + T)$, $\beta \in (0, 1]$, and
$0 < \eta < \beta / (3L)$:
- Best-iterate and average bound `\label{eq:PEG4NI_convergence_03}` with repaired constants
  $\hat{C}_0 = (3 + 2 L^2 \eta^2) / (\eta^2 (\beta - 3L\eta))$ and
  $\psi = L (3 + 2 L^2 \eta^2) / (2 \eta (\beta - 3L\eta))$;
- Vanishing limits $\|x^k - y^k\| \to 0$, $\|F(y^k) + \zeta^k\| \to 0$,
  $\|F(x^{k+1}) + \xi^{k+1}\| \to 0$. -/
theorem pegNI_best_iterate {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (h3Lη : 3 * L * η < β)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1))) :
    let C₀ := (3 + 2 * L ^ 2 * η ^ 2) / (η ^ 2 * (β - 3 * L * η))
    let ψ := L * (3 + 2 * L ^ 2 * η ^ 2) / (2 * η * (β - 3 * L * η))
    0 < C₀ ∧ 0 < ψ ∧
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖F (x l) + ξ l‖ ^ 2 ≤
        (∑ j ∈ Finset.Icc 1 (k + 1),
          (‖F (x j) + ξ j‖ ^ 2 + ψ * ‖x j - yPrev j‖ ^ 2)) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.Icc 1 (k + 1),
          (‖F (x j) + ξ j‖ ^ 2 + ψ * ‖x j - yPrev j‖ ^ 2)) / ((k : ℝ) + 1) ≤
        C₀ * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (y k) + ζ k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (x (k + 1)) + ξ (k + 1)‖) atTop (𝓝 0) := by
  intro C₀ ψ
  have hden : 0 < β - 3 * L * η := by linarith
  have hC₀_pos : 0 < C₀ := by positivity
  have hψ_pos : 0 < ψ := by positivity
  have hsum_d := pegNI_sum_d_le hT hF_lip hF_star hxStar hL hβ0 hβ1 hη hyPrev0 hyPrev_succ hseq
  have hsum_xy :=
    pegNI_sum_xy_le hT hF_lip hF_star hxStar hL hβ0 hβ1 hη h3Lη hyPrev0 hyPrev_succ hseq
  have hres_div : ∀ l, ‖F (x (l + 1)) + ξ (l + 1)‖ ^ 2 ≤
      (3 + 2 * L ^ 2 * η ^ 2) / η ^ 2 * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) := fun l ↦ by
    have hr := egNI_residual_sq_le hF_lip hL hη (hseq l).2.2.2
    have hdiv := div_le_div_of_nonneg_right hr (sq_nonneg η)
    have ha : η ^ 2 * ‖F (x (l + 1)) + ξ (l + 1)‖ ^ 2 / η ^ 2 =
        ‖F (x (l + 1)) + ξ (l + 1)‖ ^ 2 := by field_simp [hη.ne']
    linarith [show (3 + 2 * L ^ 2 * η ^ 2) * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) / η ^ 2 =
      (3 + 2 * L ^ 2 * η ^ 2) / η ^ 2 * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) from by ring]
  have hsum_res : ∀ k : ℕ,
      ∑ j ∈ Finset.Icc 1 (k + 1), (‖F (x j) + ξ j‖ ^ 2 + ψ * ‖x j - yPrev j‖ ^ 2) ≤
        C₀ * ‖x 0 - xStar‖ ^ 2 := by
    intro k
    rw [sum_Icc_one_eq_sum_range (fun j ↦ ‖F (x j) + ξ j‖ ^ 2 + ψ * ‖x j - yPrev j‖ ^ 2) (k + 1)]
    have hshift :
        ∑ l ∈ Finset.range (k + 1), (‖F (x (l + 1)) + ξ (l + 1)‖ ^ 2 +
            ψ * ‖x (l + 1) - yPrev (l + 1)‖ ^ 2) =
          ∑ l ∈ Finset.range (k + 1),
            (‖F (x (l + 1)) + ξ (l + 1)‖ ^ 2 + ψ * ‖x (l + 1) - y l‖ ^ 2) :=
      Finset.sum_congr rfl fun l _ ↦ by simp [hyPrev_succ]
    have h1 : C₀ * (β - 3 * L * η) = (3 + 2 * L ^ 2 * η ^ 2) / η ^ 2 := by
      simp only [C₀]; field_simp [hη.ne', hden.ne']
    have h2 : C₀ * (L * η / 2) = ψ := by simp only [C₀, ψ]; field_simp [hη.ne', hden.ne']
    have hpoint : ∀ l, ‖F (x (l + 1)) + ξ (l + 1)‖ ^ 2 + ψ * ‖x (l + 1) - y l‖ ^ 2 ≤
        C₀ * ((β - 3 * L * η) * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) +
          L * η / 2 * ‖x (l + 1) - y l‖ ^ 2) := fun l ↦ by
      have hr := hres_div l
      rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]
      linarith
    rw [hshift]
    refine (Finset.sum_le_sum fun l _ ↦ hpoint l).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum_d (k + 1)) hC₀_pos.le
  have havg : ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖F (x l) + ξ l‖ ^ 2 ≤
        (∑ j ∈ Finset.Icc 1 (k + 1),
          (‖F (x j) + ξ j‖ ^ 2 + ψ * ‖x j - yPrev j‖ ^ 2)) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.Icc 1 (k + 1),
          (‖F (x j) + ξ j‖ ^ 2 + ψ * ‖x j - yPrev j‖ ^ 2)) / ((k : ℝ) + 1) ≤
        C₀ * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨l, hl, hmin, hle⟩ := exists_le_avg_of_sum_Icc_le k (hsum_res k)
    exact ⟨l, hl, by linarith [mul_nonneg hψ_pos.le (sq_nonneg ‖x l - yPrev l‖)], hle⟩
  have htend_pair : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_sum_range_le (fun _ ↦ by positivity) hsum_xy
  have htend_xy : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x (k + 1) - y k‖])
        htend_pair
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  have htend_x1y : Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x k - y k‖])
        htend_pair
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  have htend_xyp : Tendsto (fun k ↦ ‖x k - yPrev k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [hyPrev_succ] using htend_x1y
  have htend_res : Tendsto (fun k ↦ ‖F (x (k + 1)) + ξ (k + 1)‖) atTop (𝓝 0) := by
    have hsq := squeeze_zero (fun _ ↦ sq_nonneg _) hres_div
      (by simpa using htend_pair.const_mul ((3 + 2 * L ^ 2 * η ^ 2) / η ^ 2))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have htend_Fy : Tendsto (fun k ↦ ‖F (y k) + ζ k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (htend_xy.const_mul (L + β / η)).add (htend_xyp.const_mul L))
    have hsub : F (y k) + ζ k =
        (F (y k) - F (x k)) + (F (x k) - F (yPrev k)) + (β / η) • (x k - y k) := by
      have h1 : (β / η) • (x k - y k) = F (yPrev k) + ζ k := by
        rw [(hseq k).2.2.1, sub_sub_cancel, smul_smul, div_mul_div_cancel₀ hη.ne',
          div_self hβ0.ne', one_smul]
      rw [h1]; abel
    rw [hsub]
    have h1 := norm_add_le ((F (y k) - F (x k)) + (F (x k) - F (yPrev k)))
      ((β / η) • (x k - y k))
    have h2 := norm_add_le (F (y k) - F (x k)) (F (x k) - F (yPrev k))
    have hl1 := hF_lip (y k) (x k)
    rw [norm_sub_rev (y k) (x k)] at hl1
    have hl2 := hF_lip (x k) (yPrev k)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hβ0 hη)] at h1
    linarith
  exact ⟨hC₀_pos, hψ_pos, havg, htend_xy, htend_Fy, htend_res⟩

/-- **Theorem 4.1(b)** (`\label{th:EG4NI_convergence}`, last-iterate rate
`\label{eq:EG4NI_monotone_est2}`, repaired): under monotonicity of $F$ and $\beta = 1$ with
$0 < \eta < 1 / (3L)$, setting $\kappa = (1 + 3L^2\eta^2)/(1 - 3L^2\eta^2)$ and
$m_0 = \max\{\kappa L^2 / \psi, 1\}$:
- $\|F(x^{k+1}) + \xi^{k+1}\|^2 + \kappa \|F(x^{k+1}) - F(y^k)\|^2 \le
  \|F(x^k) + \xi^k\|^2 + \kappa \|F(x^k) - F(y^{k-1})\|^2$;
- $\|F(x^k) + \xi^k\|^2 \le \|F(x^k) + \xi^k\|^2 + \kappa \|F(x^k) - F(y^{k-1})\|^2 \le
  m_0 \hat{C}_0 \|x^0 - x^\star\|^2 / k$ for all $k \ge 1$.
(See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) for why $t = 1/2$
replaces the paper's $t = 1/8$, whose sign error $4 - 27 L^2\eta^2$ vs. $4 - 45 L^2\eta^2$ fails
near $3 L \eta = 1$, and why $m_0$ multiplies $\hat{C}_0$ with $L^2$ included.) -/
theorem pegNI_last_iterate {F : H → H} {T : H → Set H} {L η : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_mono : IsMonotoneOperator F) (hF_lip : IsLipschitzOp L F)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hη : 0 < η) (h3Lη : 3 * L * η < 1)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hξ0 : ξ 0 ∈ T (x 0))
    (hseq : ∀ k, IsEG2Step F T η 1 (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1))) :
    let C₀ := (3 + 2 * L ^ 2 * η ^ 2) / (η ^ 2 * (1 - 3 * L * η))
    let ψ := L * (3 + 2 * L ^ 2 * η ^ 2) / (2 * η * (1 - 3 * L * η))
    let κ := (1 + 3 * L ^ 2 * η ^ 2) / (1 - 3 * L ^ 2 * η ^ 2)
    let m₀ := max (κ * L ^ 2 / ψ) 1
    0 < κ ∧
    (∀ k,
      ‖F (x (k + 1)) + ξ (k + 1)‖ ^ 2 + κ * ‖F (x (k + 1)) - F (y k)‖ ^ 2 ≤
      ‖F (x k) + ξ k‖ ^ 2 + κ * ‖F (x k) - F (yPrev k)‖ ^ 2) ∧
    (∀ k, 1 ≤ k →
      ‖F (x k) + ξ k‖ ^ 2 + κ * ‖F (x k) - F (yPrev k)‖ ^ 2 ≤
        m₀ * C₀ * ‖x 0 - xStar‖ ^ 2 / (k : ℝ)) := by
  intro C₀ ψ κ m₀
  have hLη_nn : 0 ≤ L * η := mul_nonneg hL.le hη.le
  have h1m3 : 0 < 1 - 3 * L ^ 2 * η ^ 2 := by nlinarith
  have h1m6 : 0 < 1 - 6 * L ^ 2 * η ^ 2 := by nlinarith
  have hκ_pos : 0 < κ := by positivity
  have hξ_mem : ∀ k, ξ k ∈ T (x k) := fun k ↦ by cases k with
    | zero => exact hξ0 | succ m => exact (hseq m).2.1
  have hmono : ∀ k,
      ‖F (x (k + 1)) + ξ (k + 1)‖ ^ 2 + κ * ‖F (x (k + 1)) - F (y k)‖ ^ 2 ≤
      ‖F (x k) + ξ k‖ ^ 2 + κ * ‖F (x k) - F (yPrev k)‖ ^ 2 := by
    intro k
    set ω := 2 / (1 - 3 * L ^ 2 * η ^ 2)
    have hω_ge1 : 1 ≤ ω := by simp only [ω]; rw [le_div_iff₀ h1m3]; nlinarith [sq_nonneg (L * η)]
    have hres := egNI_key_estimate_residual hT hF_mono hF_lip hη hω_ge1 zero_lt_one
      (show (0 : ℝ) < 1 / 2 by norm_num) (hξ_mem k) (hseq k)
    dsimp only at hres
    rw [show F (x (k + 1)) + ξ (k + 1) - (F (y k) + ξ (k + 1)) = F (x (k + 1)) - F (y k) by
      abel] at hres
    have hωm1 : ω - 1 = κ := by simp only [ω, κ]; rw [div_sub_one h1m3.ne']; congr 1; ring
    have hmul : 2 / (1 - 3 * L ^ 2 * η ^ 2) * (1 - 3 * L ^ 2 * η ^ 2) = 2 :=
      div_mul_cancel₀ _ h1m3.ne'
    have hcoeff_prev : 1 / 1 + ω * (1 + (1 / 2 : ℝ)) * L ^ 2 * η ^ 2 / (1 / 2 : ℝ) = κ := by
      simp only [ω, κ]; rw [div_one, eq_div_iff h1m3.ne']; nlinarith [hmul]
    have hcoeff_mid : 0 ≤ 1 - ω * (1 + (1 / 2 : ℝ)) * L ^ 2 * η ^ 2 := by
      have hrew : 1 - ω * (1 + (1 / 2 : ℝ)) * L ^ 2 * η ^ 2 =
          (1 - 6 * L ^ 2 * η ^ 2) / (1 - 3 * L ^ 2 * η ^ 2) := by
        simp only [ω]; rw [eq_div_iff h1m3.ne']; nlinarith [hmul]
      rw [hrew]; exact div_nonneg h1m6.le h1m3.le
    rw [hωm1, hcoeff_prev] at hres
    have hnn : 0 ≤ (1 - ω * (1 + (1 / 2 : ℝ)) * L ^ 2 * η ^ 2) *
        ‖F (y k) + ξ (k + 1) - (F (x k) + ζ k)‖ ^ 2 := mul_nonneg hcoeff_mid (sq_nonneg _)
    simp only [sub_self, zero_mul, sub_zero] at hres
    linarith
  let Φ : ℕ → ℝ := fun k ↦ ‖F (x k) + ξ k‖ ^ 2 + κ * ‖F (x k) - F (yPrev k)‖ ^ 2
  have hantitone : Antitone Φ := antitone_nat_of_succ_le fun k ↦ by
    simpa [Φ, hyPrev_succ] using hmono k
  have hbest := pegNI_best_iterate hT hF_lip (isFunStarMonotoneAt_of_isMonotoneOperator hF_mono _)
    hxStar hL zero_lt_one le_rfl hη h3Lη hyPrev0 hyPrev_succ hseq
  refine ⟨hκ_pos, hmono, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hC₀_pos, hψ_pos, havg_all, _, _, _⟩ := hbest
  obtain ⟨_, _, _, havg_le⟩ := havg_all m
  have hm₀_ge1 : 1 ≤ m₀ := le_max_right _ _
  have hm₀_pos : 0 < m₀ := by linarith
  have hΦ_le : ∀ j, Φ j ≤ m₀ * (‖F (x j) + ξ j‖ ^ 2 + ψ * ‖x j - yPrev j‖ ^ 2) := fun j ↦ by
    have hlip := hF_lip.norm_sub_sq_le (x j) (yPrev j)
    have hle_c : κ * L ^ 2 ≤ m₀ * ψ := (div_le_iff₀ hψ_pos).mp (le_max_left _ _)
    have h1 : κ * ‖F (x j) - F (yPrev j)‖ ^ 2 ≤ m₀ * (ψ * ‖x j - yPrev j‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hlip hκ_pos.le).trans (by
        rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hle_c (sq_nonneg _)).trans_eq (by ring))
    have h2 : ‖F (x j) + ξ j‖ ^ 2 ≤ m₀ * ‖F (x j) + ξ j‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hm₀_ge1
    simp only [Φ]; linarith
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcard : ((Finset.Icc 1 (m + 1)).card : ℝ) = (m : ℝ) + 1 := by simp [Nat.card_Icc]
  have h1 : ((m : ℝ) + 1) * Φ (m + 1) ≤ ∑ j ∈ Finset.Icc 1 (m + 1), Φ j := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ hantitone (Finset.mem_Icc.mp hj).2
  have h2 : ∑ j ∈ Finset.Icc 1 (m + 1), Φ j ≤
      m₀ * ∑ j ∈ Finset.Icc 1 (m + 1), (‖F (x j) + ξ j‖ ^ 2 + ψ * ‖x j - yPrev j‖ ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hΦ_le j
  have h3 : Φ (m + 1) ≤ (∑ j ∈ Finset.Icc 1 (m + 1), Φ j) / ((m : ℝ) + 1) :=
    (le_div_iff₀ hmpos).mpr (by linarith)
  have h4 : (∑ j ∈ Finset.Icc 1 (m + 1), Φ j) / ((m : ℝ) + 1) ≤
      m₀ * (C₀ * ‖x 0 - xStar‖ ^ 2 / ((m : ℝ) + 1)) :=
    (div_le_div_of_nonneg_right h2 hmpos.le).trans <| by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left havg_le hm₀_pos.le
  exact h3.trans (h4.trans_eq (by simp only [Nat.cast_add, Nat.cast_one]; ring))

private lemma pegNI_Fyk_sq_le {F : H → H} {T : H → Set H} {L η β : ℝ}
    (hF_lip : IsLipschitzOp L F) (hβ0 : 0 < β) (hη : 0 < η)
    {x y yPrev xNext ζ ξNext : H}
    (hstep : IsEG2Step F T η β x y xNext (F yPrev) ζ ξNext) :
    ‖F y + ζ‖ ^ 2 ≤
      (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / η ^ 2 * ‖x - y‖ ^ 2 + 4 * L ^ 2 * ‖x - yPrev‖ ^ 2 := by
  have h1 : η • (F y + ζ) = β • (x - y) + η • (F y - F yPrev) := by
    have ha : β • (x - y) = η • (F yPrev + ζ) := by
      rw [hstep.2.2.1, sub_sub_cancel, smul_smul, mul_div_cancel₀ _ hβ0.ne']
    rw [ha, ← smul_add]; congr 1; abel
  have hsq1 : η ^ 2 * ‖F y + ζ‖ ^ 2 ≤
      2 * β ^ 2 * ‖x - y‖ ^ 2 + 2 * η ^ 2 * ‖F y - F yPrev‖ ^ 2 := by
    have hn : η ^ 2 * ‖F y + ζ‖ ^ 2 = ‖β • (x - y) + η • (F y - F yPrev)‖ ^ 2 := by
      rw [← h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hn]
    have hy := norm_add_sq_le_young zero_lt_one (β • (x - y)) (η • (F y - F yPrev))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at hy
    norm_num at hy; linarith
  have hsq2 : ‖F y - F yPrev‖ ^ 2 ≤ 2 * L ^ 2 * ‖x - y‖ ^ 2 + 2 * L ^ 2 * ‖x - yPrev‖ ^ 2 := by
    have htri := norm_add_sq_le_young zero_lt_one (F y - F x) (F x - F yPrev)
    rw [show (F y - F x) + (F x - F yPrev) = F y - F yPrev by abel] at htri
    norm_num at htri
    have hl1 := hF_lip.norm_sub_sq_le y x
    rw [norm_sub_rev y x] at hl1
    linarith [hF_lip.norm_sub_sq_le x yPrev]
  have hcomb : η ^ 2 * ‖F y + ζ‖ ^ 2 ≤
      (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) * ‖x - y‖ ^ 2 +
        4 * L ^ 2 * η ^ 2 * ‖x - yPrev‖ ^ 2 := by nlinarith [sq_nonneg η]
  have hdiv := div_le_div_of_nonneg_right hcomb (sq_nonneg η)
  have ha : η ^ 2 * ‖F y + ζ‖ ^ 2 / η ^ 2 = ‖F y + ζ‖ ^ 2 := by field_simp [hη.ne']
  have hb : ((2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) * ‖x - y‖ ^ 2 +
        4 * L ^ 2 * η ^ 2 * ‖x - yPrev‖ ^ 2) / η ^ 2 =
      (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / η ^ 2 * ‖x - y‖ ^ 2 +
        4 * L ^ 2 * ‖x - yPrev‖ ^ 2 := by field_simp [hη.ne']
  linarith

/-- Forward–backward residual rate and convergence for Past-EG
(`\label{eq:EG4NI_convergence_02_03}`, Theorem 4.1(b)):
when $T$ is maximally monotone on a real Hilbert space $H$ (and $3$-cyclically monotone), under the
hypotheses of `pegNI_best_iterate`, both $G_{\eta\Phi}(x^l)$ and $G_{\eta\Phi}(y^l)$ achieve the
$\mathcal{O}(1/\sqrt{k})$ best-iterate rate on $\{1, \dots, k + 1\}$ and converge to $0$. -/
theorem pegNI_fbResidual_rate_and_tendsto [CompleteSpace H]
    {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT_cyc : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hT_max : MonotoneOperator.IsMaximalMonotone T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (h3Lη : 3 * L * η < β)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1))) :
    let C₀ := (3 + 2 * L ^ 2 * η ^ 2) / (η ^ 2 * (β - 3 * L * η))
    let CyHat := (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / (η ^ 2 * (β - 3 * L * η))
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (x l)‖ ^ 2 ≤ C₀ * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (y l)‖ ^ 2 ≤ CyHat * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (x k)‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (y k)‖) atTop (𝓝 0) := by
  intro C₀ CyHat
  have hden : 0 < β - 3 * L * η := by linarith
  obtain ⟨_, hψ_pos, havg_x, _, htend_Fy, htend_Fx⟩ :=
    pegNI_best_iterate hT_cyc hF_lip hF_star hxStar hL hβ0 hβ1 hη h3Lη hyPrev0 hyPrev_succ hseq
  have hsum_xy :=
    pegNI_sum_xy_le hT_cyc hF_lip hF_star hxStar hL hβ0 hβ1 hη h3Lη hyPrev0 hyPrev_succ hseq
  have hrate_x : ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (x l)‖ ^ 2 ≤ C₀ * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, _, _, hle_avg⟩ := havg_x k
    have hsum_res :
        ∑ j ∈ Finset.Icc 1 (k + 1),
          (‖F (x j) + ξ j‖ ^ 2 +
            (L * (3 + 2 * L ^ 2 * η ^ 2) / (2 * η * (β - 3 * L * η))) *
              ‖x j - yPrev j‖ ^ 2) ≤ C₀ * ‖x 0 - xStar‖ ^ 2 := by
      rwa [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hle_avg
    have hsum_fb : ∑ j ∈ Finset.Icc 1 (k + 1), ‖fbResidual F T η (x j)‖ ^ 2 ≤
        C₀ * ‖x 0 - xStar‖ ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) hsum_res
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
      have hb := norm_fbResidual_le (F := F) hT_max hη (hseq m).2.1
      have hnn := mul_nonneg hψ_pos.le (sq_nonneg ‖x (m + 1) - yPrev (m + 1)‖)
      nlinarith [norm_nonneg (fbResidual F T η (x (m + 1)))]
    obtain ⟨l, hl, hmin, hle⟩ := exists_le_avg_of_sum_Icc_le k hsum_fb
    exact ⟨l, hl, hmin.trans hle⟩
  have hrate_y : ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (y l)‖ ^ 2 ≤ CyHat * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦ by
    have hsub : Finset.Icc 1 (k + 1) ⊆ Finset.range (k + 2) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    have hsum_prev : ∑ j ∈ Finset.range (k + 2), ‖x j - yPrev j‖ ^ 2 ≤
        ∑ j ∈ Finset.range (k + 2), ‖x (j + 1) - y j‖ ^ 2 := by
      rw [Finset.sum_range_succ', hyPrev0, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
      calc
        ∑ j ∈ Finset.range (k + 1), ‖x (j + 1) - yPrev (j + 1)‖ ^ 2
          = ∑ j ∈ Finset.range (k + 1), ‖x (j + 1) - y j‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hyPrev_succ]
        _ ≤ ∑ j ∈ Finset.range (k + 2), ‖x (j + 1) - y j‖ ^ 2 := by
            rw [Finset.sum_range_succ (n := k + 1)]
            linarith [sq_nonneg ‖x (k + 2) - y (k + 1)‖]
    have h1 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖fbResidual F T η (y j)‖ ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (y j) + ζ j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      have hb := norm_fbResidual_le (F := F) hT_max hη (hseq j).1
      nlinarith [norm_nonneg (fbResidual F T η (y j))]
    have h2 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (y j) + ζ j‖ ^ 2 ≤
        ∑ j ∈ Finset.range (k + 2), ‖F (y j) + ζ j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have h3 : ∑ j ∈ Finset.range (k + 2), ‖F (y j) + ζ j‖ ^ 2 ≤
        (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / η ^ 2 *
          ∑ j ∈ Finset.range (k + 2), (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2) := by
      have hpt : ∀ j, ‖F (y j) + ζ j‖ ^ 2 ≤
          (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / η ^ 2 *
            (‖x j - y j‖ ^ 2 + ‖x j - yPrev j‖ ^ 2) := fun j ↦ by
        have hb := pegNI_Fyk_sq_le hF_lip hβ0 hη (hseq j)
        have hcoef : 4 * L ^ 2 ≤ (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / η ^ 2 := by
          rw [show (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / η ^ 2 = 4 * L ^ 2 + 2 * β ^ 2 / η ^ 2 by
            field_simp [hη.ne']; ring]
          linarith [show 0 ≤ 2 * β ^ 2 / η ^ 2 by positivity]
        nlinarith [sq_nonneg ‖x j - yPrev j‖]
      have ha : ∑ j ∈ Finset.range (k + 2), ‖F (y j) + ζ j‖ ^ 2 ≤
          (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / η ^ 2 *
            (∑ j ∈ Finset.range (k + 2), ‖x j - y j‖ ^ 2 +
              ∑ j ∈ Finset.range (k + 2), ‖x j - yPrev j‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ hpt j
      have hb : ∑ j ∈ Finset.range (k + 2), ‖x j - y j‖ ^ 2 +
            ∑ j ∈ Finset.range (k + 2), ‖x j - yPrev j‖ ^ 2 ≤
          ∑ j ∈ Finset.range (k + 2), (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2) := by
        rw [Finset.sum_add_distrib]; linarith
      exact ha.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    have h4 : (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / η ^ 2 *
          ∑ j ∈ Finset.range (k + 2), (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2) ≤
        CyHat * ‖x 0 - xStar‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hsum_xy (k + 2))
        (show 0 ≤ (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / η ^ 2 by positivity)).trans_eq
        (by simp only [CyHat]; field_simp [hη.ne', hden.ne'])
    obtain ⟨l, hl, hmin, hle⟩ := exists_le_avg_of_sum_Icc_le k (h1.trans (h2.trans (h3.trans h4)))
    exact ⟨l, hl, hmin.trans hle⟩
  have ht_x_succ : Tendsto (fun k ↦ ‖fbResidual F T η (x (k + 1))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_fbResidual_le hT_max hη (hseq k).2.1)
      htend_Fx
  exact ⟨hrate_x, hrate_y, (tendsto_add_atTop_iff_nat 1).mp ht_x_succ,
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_fbResidual_le hT_max hη (hseq k).1)
      htend_Fy⟩

private lemma pegNI_tendsto_xyp_zero {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (h3Lη : 3 * L * η < β)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1))) :
    Tendsto (fun k ↦ ‖x k - yPrev k‖) atTop (𝓝 0) := by
  have htend_pair : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_sum_range_le (fun _ ↦ by positivity)
      (pegNI_sum_xy_le hT hF_lip hF_star hxStar hL hβ0 hβ1 hη h3Lη hyPrev0 hyPrev_succ hseq)
  have ht1 : Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x k - y k‖]) htend_pair
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa [hyPrev_succ] using ht1

private lemma pegNI_norm_sq_conv {F : H → H} {T : H → Set H} {L η β : ℝ} {z : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F z)
    (hz : z ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (h3Lη : 3 * L * η < β)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1)))
    (htend_xyp : Tendsto (fun k ↦ ‖x k - yPrev k‖) atTop (𝓝 0)) :
    (∀ k, ‖x k - z‖ ^ 2 ≤ ‖x 0 - z‖ ^ 2) ∧
    ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖ ^ 2) atTop (𝓝 l) := by
  have hden : 0 < β - 3 * L * η := by linarith
  let V : ℕ → ℝ := fun k ↦ ‖x k - z‖ ^ 2 + 3 * L * η / 2 * ‖x k - yPrev k‖ ^ 2
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have hs := pegNI_lyapunov_step hT hF_lip hF_star hz hL hβ0 hβ1 hη hyPrev_succ hseq k
    have hnn : 0 ≤ (β - 3 * L * η) * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) +
        L * η / 2 * ‖x (k + 1) - y k‖ ^ 2 := by positivity
    dsimp only [V]; linarith
  have hbd : ∀ k, ‖x k - z‖ ^ 2 ≤ ‖x 0 - z‖ ^ 2 := fun k ↦ by
    have h1 : ‖x k - z‖ ^ 2 ≤ V k := by
      simp only [V]; linarith [show 0 ≤ 3 * L * η / 2 * ‖x k - yPrev k‖ ^ 2 by positivity]
    have h2 : V k ≤ V 0 := hV_anti (Nat.zero_le k)
    simp only [V, hyPrev0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h2
    exact h1.trans h2
  have hV_lim : Tendsto V atTop (𝓝 (⨅ k, V k)) :=
    tendsto_atTop_ciInf hV_anti ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have hxyp_sq : Tendsto (fun k ↦ 3 * L * η / 2 * ‖x k - yPrev k‖ ^ 2) atTop (𝓝 0) := by
    simpa using (htend_xyp.pow 2).const_mul (3 * L * η / 2)
  have hsub := hV_lim.sub hxyp_sq
  rw [sub_zero] at hsub
  exact ⟨hbd, ⨅ k, V k, hsub.congr fun k ↦ by simp only [V, add_sub_cancel_right]⟩

/-- Infinite-dimensional Hilbert-space weak convergence extension for Past-EG (`\label{eq:EG4NI}`,
Option 2) beyond the finite-dimensional survey setting: when $T$ is maximally monotone and
$3$-cyclically monotone, $F$ is monotone and $L$-Lipschitz continuous (yielding Minty weak-strong
demiclosedness of $F + T$), $\mathrm{zer}(F + T) \ne \emptyset$, $\beta \in (0, 1]$, and
$0 < 3 L \eta < \beta$, then $(x^k)$ converges weakly to a unique $x^\star \in \mathrm{zer}(F + T)$.
-/
theorem pegNI_tendsto_toWeakSpace [CompleteSpace H] {F : H → H} {T : H → Set H} {L η β : ℝ}
    (hT_cyc : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hT_max : MonotoneOperator.IsMaximalMonotone T)
    (hF_mono : IsMonotoneOperator F) (hF_lip : IsLipschitzOp L F)
    (hne : (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty)
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (h3Lη : 3 * L * η < β)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1))) :
    ∃! xBar : H, xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hF_star : ∀ z, IsFunStarMonotoneAt F z := isFunStarMonotoneAt_of_isMonotoneOperator hF_mono
  have hsum_xy := pegNI_sum_xy_le hT_cyc hF_lip (hF_star z₀) hz₀ hL hβ0 hβ1 hη h3Lη hyPrev0
    hyPrev_succ hseq
  have htend_pair : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_sum_range_le (fun _ ↦ by positivity) hsum_xy
  have ht_xy : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x (k + 1) - y k‖])
        htend_pair
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  have ht_x1y : Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x k - y k‖])
        htend_pair
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  have htend_xyp : Tendsto (fun k ↦ ‖x k - yPrev k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simpa [hyPrev_succ] using ht_x1y
  have htend_step : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun k ↦ ‖x (k + 1) - y k‖ + ‖x k - y k‖) (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        calc
          ‖x (k + 1) - x k‖ = ‖(x (k + 1) - y k) - (x k - y k)‖ := by
            rw [sub_sub_sub_cancel_right]
          _ ≤ ‖x (k + 1) - y k‖ + ‖x k - y k‖ := norm_sub_le _ _)
      (by simpa using ht_x1y.add ht_xy)
  have htend_res : Tendsto (fun k ↦ F (x (k + 1)) + ξ (k + 1)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (pegNI_best_iterate hT_cyc hF_lip (hF_star z₀) hz₀ hL
      hβ0 hβ1 hη h3Lη hyPrev0 hyPrev_succ hseq).2.2.2.2.2
  have hnorm_sq_conv : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖ ^ 2) atTop (𝓝 l) := fun z hz ↦
    (pegNI_norm_sq_conv hT_cyc hF_lip (hF_star z) hz hL hβ0 hβ1 hη h3Lη hyPrev0 hyPrev_succ hseq
      htend_xyp).2
  have hbdd : Bornology.IsBounded (range x) := by
    rw [Metric.isBounded_iff_subset_closedBall z₀]
    refine ⟨‖x 0 - z₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle := (pegNI_norm_sq_conv hT_cyc hF_lip (hF_star z₀) hz₀ hL hβ0 hβ1 hη h3Lη hyPrev0
      hyPrev_succ hseq htend_xyp).1 k
    nlinarith [norm_nonneg (x k - z₀), norm_nonneg (x 0 - z₀)]
  have hΦ_max : MonotoneOperator.IsMaximalMonotone (compositeOp F T) := by
    have h := hT_max.add_ofFun_of_lipschitzWith hF_mono
      ((isLipschitzOp_iff_lipschitzWith hL.le).mp hF_lip)
    rwa [MonotoneOperator.opAdd_comm] at h
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ MonotoneOperator.zeroSet (compositeOp F T) := fun φ hφ z hz_weak ↦ by
    have hz_succ_weak :
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k + 1))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have hfx := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak) f
      have hfdiff : Tendsto (fun k ↦ f (x (φ k + 1) - x (φ k))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ f.le_opNorm _) (by simpa using (htend_step.comp hφ.tendsto_atTop).const_mul ‖f‖))
      simpa using (hfx.add hfdiff).congr fun k ↦ by rw [← map_add, add_sub_cancel]
    exact MonotoneOperator.mem_zeroSet_iff.mpr <| hΦ_max.mem_of_tendsto_toWeakSpace_of_tendsto
      hz_succ_weak (htend_res.comp hφ.tendsto_atTop)
      fun k ↦ mem_compositeOp_iff.mpr ⟨ξ (φ k + 1), (hseq (φ k)).2.1, rfl⟩
  have huniq_cl : ∀ {φ ψ : ℕ → ℕ}, StrictMono φ → StrictMono ψ → ∀ {z₁ z₂ : H},
      z₁ ∈ MonotoneOperator.zeroSet (compositeOp F T) →
      z₂ ∈ MonotoneOperator.zeroSet (compositeOp F T) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂)) →
      z₁ = z₂ := by
    intro φ ψ hφ hψ z₁ z₂ hz₁ hz₂ hlim₁ hlim₂
    obtain ⟨l₁, hl₁⟩ := hnorm_sq_conv z₁ hz₁
    obtain ⟨l₂, hl₂⟩ := hnorm_sq_conv z₂ hz₂
    have hdiff := hl₁.sub hl₂
    have hid (w : H) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
        ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
      rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂, inner_sub_left,
        real_inner_comm w z₁, real_inner_comm w z₂]
      ring
    have hφ_in :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
    have hψ_in :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
    have heq₁ := tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
    have heq₂ := tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
    change l₁ - l₂ = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ at heq₁
    change l₁ - l₂ = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ at heq₂
    have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbdd
  obtain ⟨xBar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxBar_mem := hcluster φ₀ hφ₀ xBar hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_eq := huniq_cl hψ hφ₀ (hcluster _ hψ z hlim_z) hxBar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  exact ⟨xBar, ⟨hxBar_mem, hfull⟩,
    fun y' ⟨_, hy⟩ ↦ (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy hfull)⟩

/-- Strong convergence of the past-extragradient iterates `\label{eq:EG4NI}` (Option 2) in a
finite-dimensional real inner product space (`\label{th:EG4NI_convergence}`, Part (b)) when $T$ is
$3$-cyclically monotone with closed graph, $\mathrm{zer}(F + T) \ne \emptyset$, and $F$ is
star-monotone at every solution in $\mathrm{zer}(F + T)$. -/
theorem pegNI_tendsto_finiteDimensional [FiniteDimensional ℝ H]
    {F : H → H} {T : H → Set H} {L η β : ℝ}
    (hT_cyc : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hT_closed : IsClosed (MonotoneOperator.graph T))
    (hF_lip : IsLipschitzOp L F)
    (hF_star : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z)
    (hne : (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty)
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (h3Lη : 3 * L * η < β)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1))) :
    ∃! xBar : H, xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
      Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have htend_res := (pegNI_best_iterate hT_cyc hF_lip (hF_star z₀ hz₀) hz₀ hL hβ0 hβ1 hη h3Lη
    hyPrev0 hyPrev_succ hseq).2.2.2.2.2
  have htend_xyp := pegNI_tendsto_xyp_zero hT_cyc hF_lip (hF_star z₀ hz₀) hz₀ hL hβ0 hβ1 hη h3Lη
    hyPrev0 hyPrev_succ hseq
  have hnorm_conv : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      ∃ l : ℝ, Tendsto (fun k ↦ ‖x (k + 1) - z‖ ^ 2) atTop (𝓝 l) := fun z hz ↦ by
    obtain ⟨l, hl⟩ := (pegNI_norm_sq_conv hT_cyc hF_lip (hF_star z hz) hz hL hβ0 hβ1 hη h3Lη
      hyPrev0 hyPrev_succ hseq htend_xyp).2
    exact ⟨l, hl.comp (tendsto_add_atTop_nat 1)⟩
  obtain ⟨xBar, ⟨hxBar_mem, hxBar_shift⟩, huniq⟩ :=
    tendsto_of_norm_sub_converges_tendsto_residual hT_closed hF_lip ⟨z₀, hz₀⟩
      (u := fun k ↦ x (k + 1)) (p := fun k ↦ x (k + 1)) (w := fun k ↦ ξ (k + 1))
      hnorm_conv (by simp) (fun k ↦ (hseq k).2.1) htend_res
  exact ⟨xBar, ⟨hxBar_mem, (tendsto_add_atTop_iff_nat 1).mp hxBar_shift⟩,
    fun y' ⟨hy'_mem, hy'_lim⟩ ↦ huniq y' ⟨hy'_mem, (tendsto_add_atTop_iff_nat 1).mpr hy'_lim⟩⟩

/-- Strong convergence of the past-extragradient iterates `\label{eq:EG4NI}` (Option 2) in a
finite-dimensional real inner product space under maximal $3$-cyclic monotonicity of $T$
(`\label{th:EG4NI_convergence}`, Part (b)). -/
theorem pegNI_tendsto_finiteDimensional_of_maximal [FiniteDimensional ℝ H]
    {F : H → H} {T : H → Set H} {L η β : ℝ}
    (hT_max : IsMaximalKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F)
    (hF_star : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z)
    (hne : (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty)
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (h3Lη : 3 * L * η < β)
    {x y yPrev ζ ξ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1))) :
    ∃! xBar : H, xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
      Tendsto x atTop (𝓝 xBar) :=
  pegNI_tendsto_finiteDimensional hT_max.1 hT_max.isClosed_graph hF_lip hF_star hne hL hβ0 hβ1 hη
    h3Lη hyPrev0 hyPrev_succ hseq

end PastExtragradientInclusions

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness on `ℝ` for
`PastExtragradientInclusions.lean` with `F = id`, `T = MonotoneOperator.ofFun id`, `L = 1`,
`β = 1`, `η = 1 / 6`, `xStar = 0`, `x 0 = 1`, and `yPrev 0 = 1`. -/
theorem pegNI_nonempty_witness :
    let F : ℝ → ℝ := id
    let T : ℝ → Set ℝ := MonotoneOperator.ofFun id
    let L : ℝ := 1
    let β : ℝ := 1
    let η : ℝ := 1 / 6
    let xStar : ℝ := 0
    let state : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (1, 1)
      (fun _ s ↦
        let yCur := (s.1 - η * s.2) / (1 + η)
        let xNext := (s.1 - η * yCur) / (1 + η)
        (xNext, yCur)) k
    let x : ℕ → ℝ := fun k ↦ (state k).1
    let yPrev : ℕ → ℝ := fun k ↦ (state k).2
    let y : ℕ → ℝ := fun k ↦ (x k - η * yPrev k) / (1 + η)
    let ζ : ℕ → ℝ := y
    let ξ : ℕ → ℝ := x
    x 0 ≠ 0 ∧ F (x 0) ≠ 0 ∧ yPrev 0 = x 0 ∧ (∀ k, yPrev (k + 1) = y k) ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsMaximalKCyclicallyMonotone 3 T ∧
    MonotoneOperator.IsMaximalMonotone T ∧
    IsClosed (MonotoneOperator.graph T) ∧
    IsMonotoneOperator F ∧
    IsLipschitzOp L F ∧
    (∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z) ∧
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty ∧
    (0 : ℝ) < L ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧ 3 * L * η < β ∧ 3 * L * η < 1 ∧
    ξ 0 ∈ T (x 0) ∧
    ∀ k : ℕ, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1)) := by
  intro F T L β η xStar state x yPrev y ζ ξ
  have hT_max_cyc : IsMaximalKCyclicallyMonotone 3 T :=
    isMaximalKCyclicallyMonotone_ofFun_id 3 (by norm_num)
  have hT_max : MonotoneOperator.IsMaximalMonotone T := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hF_mono : IsMonotoneOperator F := fun u v ↦ by
    simp only [F, id_eq, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (u - v)]
  have hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) :=
    mem_zeroSet_compositeOp_iff.mpr (by simp [F, T, xStar])
  refine ⟨by norm_num [x, state], by norm_num [F, x, state], rfl, fun _ ↦ rfl,
    hT_max_cyc.1, hT_max_cyc, hT_max, hT_max_cyc.isClosed_graph, hF_mono,
    fun u v ↦ by simp [F, L], fun z _ ↦ isFunStarMonotoneAt_of_isMonotoneOperator hF_mono z,
    hxStar, ⟨xStar, hxStar⟩, by norm_num [L], by norm_num [β], by norm_num [β],
    by norm_num [η], by norm_num [L, η, β], by norm_num [L, η], rfl, fun k ↦ ⟨rfl, rfl, ?_, ?_⟩⟩
  · dsimp only [y, ζ, F, id_eq, η, β]; norm_num; ring
  · change (x k - η * y k) / (1 + η) = x k - η * (y k + (x k - η * y k) / (1 + η))
    dsimp only [η]; ring

end Witnesses

end Papers.arxiv_2303_17192
