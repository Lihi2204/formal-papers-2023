module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import PaperLib.NumericalAnalysis.Approximation.SumOfExponentials
public import Papers.arxiv_2312_10577.FastBCFD

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.SpecialFunctions.RieszFlux

/-!
# Fast SOE Complexity, Memory Storage, and Quadrature Error Analysis

Formalizes the sum-of-exponentials (SOE) kernel approximation theorem (`Lemma 1`), the exact
arithmetic operation counts and $\mathcal{O}(M N_{\exp})$
complexity bounds for $\bm{B}^{L,n}\bm{v}$, $\bm{B}^{R,n}\bm{v}$, and $\bm{B}^n\bm{v}$ (`Lemma 2`
`\label{lem:BL}`, `Lemma 3` `\label{lem:BR}`, `Theorem 1` `\label{thm:fast}`), the scalar storage
count $\mathcal{O}(M N_{\exp})$ (`Theorem 1`), the Remark 5 $\mathcal{O}(M \log^2 M)$ complexity
and storage specialization on quasi-uniform and polynomial-graded meshes, and the fast-vs-direct
fractional integral quadrature error and overall $\mathcal{O}(h^2 + \varepsilon)$ spatial integral
error bounds from Section 3 of Meijie Kong and Hongfei Fu, "A fast fractional block-centered finite
difference method for two-sided space-fractional diffusion equations on general nonuniform grids"
(`arXiv:2312.10577`).

## Main declarations

* `Papers.arxiv_2312_10577.exists_soe_rpow_one_sub_grid`: specialization of Lemma 1
  (`\label{equ:lemmasoe}`, via `Approximation.exists_sumOfExponentials_rpow_one_sub` and
  `Approximation.exists_sumOfExponentials_rpow_one_sub_of_le` in
  `PaperLib.NumericalAnalysis.Approximation.SumOfExponentials`) to a `NonuniformGrid M` with
  cut-off $\Delta x \le \min_i h_{i+1/2}$ and horizon $X \ge b - a$.
* `Papers.arxiv_2312_10577.fastMatVecLeftOpCount`,
  `Papers.arxiv_2312_10577.fastMatVecRightOpCount`,
  `Papers.arxiv_2312_10577.fastMatVecTotalOpCount`,
  `Papers.arxiv_2312_10577.fastMatVecStorageCount`: explicit arithmetic operation and
  floating-point scalar storage counts for Algorithm 1, `Lemma 2`–`Lemma 3`,
  and `Theorem 1`.
* `Papers.arxiv_2312_10577.fastMatVecLeftOpCount_isBigO`,
  `Papers.arxiv_2312_10577.fastMatVecRightOpCount_isBigO`,
  `Papers.arxiv_2312_10577.fastMatVecTotalOpCount_isBigO`,
  `Papers.arxiv_2312_10577.fastMatVecStorageCount_isBigO`,
  `Papers.arxiv_2312_10577.exists_soe_fast_log_sq_complexity`: formal `Asymptotics.IsBigO` bounds
  of order $\mathcal{O}(M N_{\exp})$ for `Lemma 2`, `Lemma 3`, `Theorem 1`, and the Remark 5
  $\mathcal{O}(M \log^2 M)$ bound.
* `Papers.arxiv_2312_10577.abs_fastLeftFracApprox_sub_directLeftFracApprox_le`,
  `Papers.arxiv_2312_10577.abs_fastRightFracApprox_sub_directRightFracApprox_le`,
  `Papers.arxiv_2312_10577.abs_riemannLiouvilleIntegral_sub_fastLeftFracApprox_le`,
  `Papers.arxiv_2312_10577.abs_riemannLiouvilleIntegralRight_sub_fastRightFracApprox_le`: exact
  SOE quadrature error bounds between direct and fast fractional integrals and combined
  $\mathcal{O}(h^2 + \varepsilon)$ spatial fractional integral error estimates.

## Source correspondence

* `Fast_BCFD.Revision.tex`:
  - Section 3, Lemma 1 `\label{equ:lemmasoe}`–`\eqref{equ:kernal-soe-x}`:
    `exists_soe_rpow_one_sub_grid`, `exists_soe_rpow_one_sub_grid_of_le`.
  - Section 3, Lemma 2 `\label{lem:BL}`: `fastMatVecLeftOpCount`, `fastMatVecLeftOpCount_le`,
    `fastMatVecLeftOpCount_isBigO`.
  - Section 3, Lemma 3 `\label{lem:BR}`: `fastMatVecRightOpCount`, `fastMatVecRightOpCount_le`,
    `fastMatVecRightOpCount_isBigO`.
  - Section 3, Theorem 1 `\label{thm:fast}`: `fastMatVecTotalOpCount`,
    `fastMatVecStorageCount`, `fastMatVecTotalOpCount_le`, `fastMatVecStorageCount_le`,
    `fastMatVecTotalOpCount_isBigO`, `fastMatVecStorageCount_isBigO`.
  - Section 3, Remark 5: `exists_soe_fast_log_sq_complexity`.
  - Section 3 (SOE accuracy preservation):
    `abs_fastLeftFracApprox_sub_directLeftFracApprox_le`,
    `abs_fastRightFracApprox_sub_directRightFracApprox_le`,
    `abs_riemannLiouvilleIntegral_sub_fastLeftFracApprox_le`,
    `abs_riemannLiouvilleIntegralRight_sub_fastRightFracApprox_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2312_10577

/-! ### 1. SOE Kernel Approximation on Nonuniform Grids (Lemma 1 `\label{equ:lemmasoe}`) -/

/-- Minimum staggered step $\Delta_{\min} = \min_{0 \le k < M - 1} h_{k + 3/2}$ on a
`NonuniformGrid M`. -/
def minStaggeredStepInterior {M : ℕ} (G : NonuniformGrid M) : ℝ :=
  have hM := G.hM
  have : Nonempty (Fin (M - 1)) := ⟨⟨0, by omega⟩⟩
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (M - 1) ↦ G.staggeredStepInterior k)

lemma minStaggeredStepInterior_pos {M : ℕ} (G : NonuniformGrid M) :
    0 < minStaggeredStepInterior G := by
  have hM := G.hM
  have : Nonempty (Fin (M - 1)) := ⟨⟨0, by omega⟩⟩
  unfold minStaggeredStepInterior
  rw [Finset.lt_inf'_iff]
  intro k _
  exact G.staggeredStepInterior_pos k

lemma minStaggeredStepInterior_le {M : ℕ} (G : NonuniformGrid M) (k : Fin (M - 1)) :
    minStaggeredStepInterior G ≤ G.staggeredStepInterior k := by
  have : Nonempty (Fin (M - 1)) := ⟨k⟩
  exact Finset.inf'_le (fun j : Fin (M - 1) ↦ G.staggeredStepInterior j) (Finset.mem_univ k)

/-- **Lemma 1 (`\label{equ:lemmasoe}`, general nonuniform grid form)**: for `1 < α < 2`,
tolerance `0 < ε ≤ exp (-exp 1)`, cut-off `0 < Δx ≤ min (minStaggeredStepInterior G) 1`, and
domain upper bound `max (G.b - G.a) 1 ≤ X`, there exist `Nexp ≥ 1`, positive exponents `λ_s > 0`,
and positive weights `θ_s > 0` uniformly approximating $x^{1-\alpha}$ within $\varepsilon$ on
$[\Delta x, X]$ with term count bounded as in `\eqref{equ:lemmasoe}`. -/
theorem exists_soe_rpow_one_sub_grid {M : ℕ} (G : NonuniformGrid M) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C > (0 : ℝ), ∀ {ε Δx X : ℝ},
      0 < ε → ε ≤ Real.exp (-Real.exp 1) →
      0 < Δx → Δx ≤ min (minStaggeredStepInterior G) 1 → max (G.b - G.a) 1 ≤ X →
      ∃ (Nexp : ℕ) (lam theta : Fin Nexp → ℝ),
        1 ≤ Nexp ∧
        (∀ s, 0 < lam s) ∧
        (∀ s, 0 < theta s) ∧
        (∀ x ∈ Icc Δx X, |x ^ (1 - α) - Approximation.evalSOE lam theta x| ≤ ε) ∧
        (Nexp : ℝ) ≤ C * (Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (X / Δx)) +
          Real.log (1 / Δx) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δx))) := by
  obtain ⟨C, hC, hthm⟩ := Approximation.exists_sumOfExponentials_rpow_one_sub hα1 hα2
  exact ⟨C, hC, fun {ε Δx X} hε0 hε1 hΔx0 hΔx1 hX ↦
    hthm hε0 hε1 hΔx0 (hΔx1.trans (min_le_right _ _)) ((le_max_right _ _).trans hX)⟩

/-- **Lemma 1 (`\label{equ:lemmasoe}`, $\varepsilon \le \Delta x$ regime)**: when `ε ≤ Δx`,
the second outer logarithmic factor is bounded by `log (1 / ε)`. -/
theorem exists_soe_rpow_one_sub_grid_of_le {M : ℕ} (G : NonuniformGrid M) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C > (0 : ℝ), ∀ {ε Δx X : ℝ},
      0 < ε → ε ≤ Real.exp (-Real.exp 1) →
      0 < Δx → Δx ≤ min (minStaggeredStepInterior G) 1 → ε ≤ Δx → max (G.b - G.a) 1 ≤ X →
      ∃ (Nexp : ℕ) (lam theta : Fin Nexp → ℝ),
        1 ≤ Nexp ∧
        (∀ s, 0 < lam s) ∧
        (∀ s, 0 < theta s) ∧
        (∀ x ∈ Icc Δx X, |x ^ (1 - α) - Approximation.evalSOE lam theta x| ≤ ε) ∧
        (Nexp : ℝ) ≤ C * (Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (X / Δx)) +
          Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δx))) := by
  obtain ⟨C, hC, hthm⟩ := Approximation.exists_sumOfExponentials_rpow_one_sub_of_le hα1 hα2
  exact ⟨C, hC, fun {ε Δx X} hε0 hε1 hΔx0 hΔx1 hεΔx hX ↦
    hthm hε0 hε1 hΔx0 (hΔx1.trans (min_le_right _ _)) hεΔx ((le_max_right _ _).trans hX)⟩

/-! ### 2. Exact Operation Counts, Storage Counts, and `Asymptotics.IsBigO` Bounds -/

/-- Exact scalar arithmetic operation count for the left-sided fast matrix-vector multiplication
`fastStiffnessMulL` (`Lemma 2`):
- `historyMomentL`: `3` operations at `i = 1`, `5` operations at each `2 ≤ i < M`, repeated over
  `Nexp` exponentials;
- `fastLeftFracApprox`: `3` operations at `i = 0`, `2 * Nexp + 4` operations at `1 ≤ i < M`;
- Hadamard product and finite difference in `\eqref{equ:mv-BL}`: `(M - 1) + 2 * M`. -/
def fastMatVecLeftOpCount (M Nexp : ℕ) : ℕ :=
  Nexp * (3 + 5 * (M - 2)) + (3 + (M - 1) * (2 * Nexp + 4)) + ((M - 1) + 2 * M)

/-- Exact scalar arithmetic operation count for the right-sided fast matrix-vector multiplication
`fastStiffnessMulR` (`Lemma 3`). -/
def fastMatVecRightOpCount (M Nexp : ℕ) : ℕ :=
  fastMatVecLeftOpCount M Nexp

/-- Exact scalar arithmetic operation count for the total fast matrix-vector multiplication
`fastMatVecAlg` (`Theorem 1`), combining `fastStiffnessMulL`,
`fastStiffnessMulR`, and `3 * M` operations for the linear combination `γ • bL + (1 - γ) • bR`. -/
def fastMatVecTotalOpCount (M Nexp : ℕ) : ℕ :=
  fastMatVecLeftOpCount M Nexp + fastMatVecRightOpCount M Nexp + 3 * M

/-- Exact floating-point scalar storage count for the matrix-free stiffness representation in
`Theorem 1`:
- scaling and local vectors $\bm{D}_\pm^{L,n}, \bm{D}_\pm^{R,n}, \mu^{L,R}, \nu^{L,R}$: `8 * M`;
- SOE nodes and weights $\lambda_s, \theta_s$: `2 * Nexp`;
- recurrence tables $\rho_{i,s}^L, \sigma_{i,s}^L, \rho_{i,s}^R, \sigma_{i,s}^R$:
  `4 * (M - 1) * Nexp`. -/
def fastMatVecStorageCount (M Nexp : ℕ) : ℕ :=
  8 * M + 2 * Nexp + 4 * (M - 1) * Nexp

/-- Explicit upper bound `fastMatVecLeftOpCount M Nexp ≤ 14 * M * Nexp` for `1 ≤ Nexp` and `2 ≤ M`
(`Lemma 2`). -/
theorem fastMatVecLeftOpCount_le {M Nexp : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ Nexp) :
    fastMatVecLeftOpCount M Nexp ≤ 14 * (M * Nexp) := by
  unfold fastMatVecLeftOpCount
  have h1 : Nexp * (3 + 5 * (M - 2)) ≤ 5 * (M * Nexp) := by
    have hM2 : 3 + 5 * (M - 2) ≤ 5 * M := by omega
    calc Nexp * (3 + 5 * (M - 2)) ≤ Nexp * (5 * M) := Nat.mul_le_mul_left Nexp hM2
      _ = 5 * (M * Nexp) := by ring
  have h2 : 3 + (M - 1) * (2 * Nexp + 4) ≤ 6 * (M * Nexp) := by
    have hN4 : 2 * Nexp + 4 ≤ 6 * Nexp := by omega
    have hm1 : (M - 1) * (2 * Nexp + 4) ≤ (M - 1) * (6 * Nexp) := Nat.mul_le_mul_left _ hN4
    have hM1 : M - 1 + 1 = M := by omega
    have hm_sub : 3 + (M - 1) * (6 * Nexp) ≤ 6 * (M * Nexp) := by
      calc 3 + (M - 1) * (6 * Nexp)
          ≤ 6 * Nexp + (M - 1) * (6 * Nexp) := by omega
        _ = ((M - 1) + 1) * (6 * Nexp) := by ring
        _ = M * (6 * Nexp) := by rw [hM1]
        _ = 6 * (M * Nexp) := by ring
    omega
  have h3 : (M - 1) + 2 * M ≤ 3 * (M * Nexp) := by
    have hM3 : (M - 1) + 2 * M ≤ 3 * M := by omega
    have hMN : 3 * M ≤ 3 * (M * Nexp) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right M hN)
    omega
  omega

/-- Explicit upper bound `fastMatVecRightOpCount M Nexp ≤ 14 * M * Nexp` for `1 ≤ Nexp` and
`2 ≤ M` (`Lemma 3`). -/
theorem fastMatVecRightOpCount_le {M Nexp : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ Nexp) :
    fastMatVecRightOpCount M Nexp ≤ 14 * (M * Nexp) :=
  fastMatVecLeftOpCount_le hM hN

/-- Explicit upper bound `fastMatVecTotalOpCount M Nexp ≤ 31 * M * Nexp` for `1 ≤ Nexp` and
`2 ≤ M` (`Theorem 1`). -/
theorem fastMatVecTotalOpCount_le {M Nexp : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ Nexp) :
    fastMatVecTotalOpCount M Nexp ≤ 31 * (M * Nexp) := by
  unfold fastMatVecTotalOpCount
  have hL := fastMatVecLeftOpCount_le hM hN
  have hR := fastMatVecRightOpCount_le hM hN
  have h3M : 3 * M ≤ 3 * (M * Nexp) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right M hN)
  omega

/-- Explicit upper bound `fastMatVecStorageCount M Nexp ≤ 14 * M * Nexp` for `1 ≤ Nexp` and
`2 ≤ M` (`Theorem 1`). -/
theorem fastMatVecStorageCount_le {M Nexp : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ Nexp) :
    fastMatVecStorageCount M Nexp ≤ 14 * (M * Nexp) := by
  unfold fastMatVecStorageCount
  have h8M : 8 * M ≤ 8 * (M * Nexp) := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_right M hN)
  have h2N : 2 * Nexp ≤ 2 * (M * Nexp) :=
    Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left Nexp (by omega))
  have h4 : 4 * (M - 1) * Nexp ≤ 4 * (M * Nexp) := by
    have : 4 * (M - 1) ≤ 4 * M := by omega
    calc 4 * (M - 1) * Nexp ≤ (4 * M) * Nexp := Nat.mul_le_mul_right Nexp this
      _ = 4 * (M * Nexp) := by ring
  omega

private lemma isBigO_opCount_of_bound (f : ℕ → ℕ → ℕ) (K : ℝ)
    (hf : ∀ {M Nexp : ℕ}, 2 ≤ M → 1 ≤ Nexp → (f M Nexp : ℝ) ≤ K * ((M : ℝ) * (Nexp : ℝ))) :
    (fun p : ℕ × ℕ ↦ (f p.1 p.2 : ℝ)) =O[Filter.atTop ×ˢ Filter.atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) := by
  refine IsBigO.of_bound K ?_
  rw [Filter.Eventually, Filter.mem_prod_iff]
  refine ⟨Set.Ici 2, Filter.mem_atTop 2, Set.Ici 1, Filter.mem_atTop 1, fun p hp ↦ ?_⟩
  rcases hp with ⟨hp1, hp2⟩
  have hM : 2 ≤ p.1 := hp1
  have hN : 1 ≤ p.2 := hp2
  have hnonneg_lhs : (0 : ℝ) ≤ (f p.1 p.2 : ℝ) := Nat.cast_nonneg _
  have hnonneg_rhs : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
  change ‖(f p.1 p.2 : ℝ)‖ ≤ K * ‖(p.1 : ℝ) * (p.2 : ℝ)‖
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs]
  exact hf hM hN

/-- **Lemma 2** asymptotic complexity:
`fastMatVecLeftOpCount M Nexp = O(M Nexp)` as `(M, Nexp) → (∞, ∞)`. -/
theorem fastMatVecLeftOpCount_isBigO :
    (fun p : ℕ × ℕ ↦ (fastMatVecLeftOpCount p.1 p.2 : ℝ)) =O[Filter.atTop ×ˢ Filter.atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) :=
  isBigO_opCount_of_bound fastMatVecLeftOpCount 14 fun hM hN ↦ by
    exact_mod_cast fastMatVecLeftOpCount_le hM hN

/-- **Lemma 3** asymptotic complexity:
`fastMatVecRightOpCount M Nexp = O(M Nexp)` as `(M, Nexp) → (∞, ∞)`. -/
theorem fastMatVecRightOpCount_isBigO :
    (fun p : ℕ × ℕ ↦ (fastMatVecRightOpCount p.1 p.2 : ℝ)) =O[Filter.atTop ×ˢ Filter.atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) :=
  fastMatVecLeftOpCount_isBigO

/-- **Theorem 1 (`\label{thm:fast}`, time complexity)**:
`fastMatVecTotalOpCount M Nexp = O(M Nexp)` as `(M, Nexp) → (∞, ∞)`. -/
theorem fastMatVecTotalOpCount_isBigO :
    (fun p : ℕ × ℕ ↦ (fastMatVecTotalOpCount p.1 p.2 : ℝ)) =O[Filter.atTop ×ˢ Filter.atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) :=
  isBigO_opCount_of_bound fastMatVecTotalOpCount 31 fun hM hN ↦ by
    exact_mod_cast fastMatVecTotalOpCount_le hM hN

/-- **Theorem 1 (`\label{thm:fast}`, memory complexity)**:
`fastMatVecStorageCount M Nexp = O(M Nexp)` as `(M, Nexp) → (∞, ∞)`. -/
theorem fastMatVecStorageCount_isBigO :
    (fun p : ℕ × ℕ ↦ (fastMatVecStorageCount p.1 p.2 : ℝ)) =O[Filter.atTop ×ˢ Filter.atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) :=
  isBigO_opCount_of_bound fastMatVecStorageCount 14 fun hM hN ↦ by
    exact_mod_cast fastMatVecStorageCount_le hM hN

/-- **Remark 5 (`\mathcal{O}(M \log^2 M)` complexity and storage)**:
When the minimum staggered step satisfies $\Delta x \ge c_1 M^{-p}$ ($c_1 > 0, p \ge 1$) and the SOE
tolerance satisfies $\varepsilon \ge M^{-q}$ ($q \ge 1$, e.g. $\varepsilon \sim h^2$), Lemma 1
yields an SOE approximation on $[\Delta x, X]$ with $N_{\exp} = \mathcal{O}(\log^2 M)$, so both
the arithmetic operation count and scalar storage of `Algorithm 1` are
$\mathcal{O}(M \log^2 M)$. -/
theorem exists_soe_fast_log_sq_complexity {α a b c₁ p q : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₁ : 0 < c₁) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ (K M₀ : ℝ) (_ : 0 < K) (_ : 2 ≤ M₀), ∀ {M : ℕ}, M₀ ≤ M →
      let Δx : ℝ := c₁ * (M : ℝ) ^ (-p)
      let ε : ℝ := (M : ℝ) ^ (-q)
      let X : ℝ := max (b - a) 1
      ∃ (Nexp : ℕ) (lam theta : Fin Nexp → ℝ),
        1 ≤ Nexp ∧
        (∀ s, 0 < lam s) ∧
        (∀ s, 0 < theta s) ∧
        (∀ x ∈ Icc Δx X, |x ^ (1 - α) - Approximation.evalSOE lam theta x| ≤ ε) ∧
        (Nexp : ℝ) ≤ K * (Real.log M) ^ 2 ∧
        (fastMatVecTotalOpCount M Nexp : ℝ) ≤ 31 * K * (M : ℝ) * (Real.log M) ^ 2 ∧
        (fastMatVecStorageCount M Nexp : ℝ) ≤ 14 * K * (M : ℝ) * (Real.log M) ^ 2 := by
  obtain ⟨C, hCpos, hsoe⟩ := Approximation.exists_sumOfExponentials_rpow_one_sub hα1 hα2
  set X : ℝ := max (b - a) 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
  set M_eps : ℝ := Real.exp (Real.exp 1)
  set M_dx : ℝ := max 1 (c₁ ^ (1 / p))
  set M_log : ℝ := Real.exp 1 + 1 + Real.exp (Real.log (1 / c₁) / p) + X / c₁
  set M₀ : ℝ := max (max 4 M_eps) (max M_dx M_log)
  set A1 : ℝ := q + 2
  set A2 : ℝ := q + 1 + p + |Real.log (1 / c₁)| + 2 + Real.log X
  set K : ℝ := C * (A1 * A2 + A2 * A2) + 1
  have hA1 : 0 ≤ A1 := by linarith
  have hA2 : 0 ≤ A2 := by linarith [abs_nonneg (Real.log (1 / c₁))]
  have hKpos : 0 < K := by positivity
  have hM0_ge2 : 2 ≤ M₀ := le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨K, M₀, hKpos, hM0_ge2, fun {M} hM_le ↦ ?_⟩
  have hM4 : (4 : ℝ) ≤ M :=
    (le_max_left 4 M_eps).trans ((le_max_left _ _).trans hM_le)
  have hM_nat : 2 ≤ M := by
    have : (2 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this.le
  have hM_pos : (0 : ℝ) < M := by linarith
  have hM_ge1 : (1 : ℝ) ≤ M := by linarith
  have hlogM_ge1 : 1 ≤ Real.log M := by
    have hexp : Real.exp 1 ≤ (M : ℝ) := by
      have hMe : M_eps ≤ M := (le_max_right 4 M_eps).trans ((le_max_left _ _).trans hM_le)
      have h1 : Real.exp 1 ≤ Real.exp (Real.exp 1) :=
        Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
      linarith
    exact (Real.le_log_iff_exp_le hM_pos).mpr hexp
  have hlogM_pos : 0 < Real.log M := by linarith
  set Δx : ℝ := c₁ * (M : ℝ) ^ (-p)
  set ε : ℝ := (M : ℝ) ^ (-q)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hM_pos _
  have hε_le : ε ≤ Real.exp (-Real.exp 1) := by
    have hMe : M_eps ≤ M := (le_max_right 4 M_eps).trans ((le_max_left _ _).trans hM_le)
    have hM_pow : Real.exp (Real.exp 1) ≤ (M : ℝ) ^ q := by
      calc Real.exp (Real.exp 1) ≤ (M : ℝ) := hMe
        _ = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (M : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le hM_ge1 hq
    rw [show ε = ((M : ℝ) ^ q)⁻¹ from Real.rpow_neg hM_pos.le q, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hM_pow
  have hΔx_pos : 0 < Δx := mul_pos hc₁ (Real.rpow_pos_of_pos hM_pos _)
  have hΔx_le1 : Δx ≤ 1 := by
    have hM_dx : M_dx ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM_le)
    have hcp : c₁ ^ (1 / p) ≤ (M : ℝ) := (le_max_right 1 (c₁ ^ (1 / p))).trans hM_dx
    have hp_pos : 0 < p := by linarith
    have hcp_pow : c₁ ≤ (M : ℝ) ^ p := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hc₁.le _) hcp hp_pos.le
      rwa [← Real.rpow_mul hc₁.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    rw [show Δx = c₁ / (M : ℝ) ^ p by
      simp only [Δx, Real.rpow_neg hM_pos.le, div_eq_mul_inv]]
    exact (div_le_one (Real.rpow_pos_of_pos hM_pos p)).mpr hcp_pow
  obtain ⟨Nexp, lam, theta, hN1, hlam, htheta, happrox, hbound⟩ :=
    hsoe hε_pos hε_le hΔx_pos hΔx_le1 hX1
  have hlog_inv_ε : Real.log (1 / ε) = q * Real.log M := by
    rw [one_div, show ε⁻¹ = (M : ℝ) ^ q by
      rw [show ε = (M : ℝ) ^ (-q) from rfl, Real.rpow_neg hM_pos.le, inv_inv],
      Real.log_rpow hM_pos]
  have hlog_inv_Δx : Real.log (1 / Δx) = Real.log (1 / c₁) + p * Real.log M := by
    rw [one_div, mul_inv, Real.rpow_neg hM_pos.le, inv_inv,
      Real.log_mul (inv_ne_zero hc₁.ne') (Real.rpow_pos_of_pos hM_pos p).ne',
      Real.log_rpow hM_pos, one_div]
  have hlog_log_ε_le : Real.log (Real.log (1 / ε)) ≤ (q + 1) * Real.log M := by
    rw [hlog_inv_ε, Real.log_mul (by linarith) hlogM_pos.ne']
    have hq1 : Real.log q ≤ q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hq_mul : Real.log q ≤ q * Real.log M :=
      hq1.trans (le_mul_of_one_le_right (by linarith) hlogM_ge1)
    have hlog_log_M : Real.log (Real.log M) ≤ Real.log M :=
      (Real.log_le_sub_one_of_pos hlogM_pos).trans (by linarith)
    linarith
  have hlog_inv_ε_le : Real.log (1 / ε) ≤ A1 * Real.log M := by
    rw [hlog_inv_ε]
    have h2 : 0 ≤ 2 * Real.log M := by positivity
    dsimp only [A1]
    linarith [show (q + 2) * Real.log M = q * Real.log M + 2 * Real.log M by ring]
  have hlog_inv_Δx_le : Real.log (1 / Δx) ≤ A2 * Real.log M := by
    rw [hlog_inv_Δx]
    have h1 : Real.log (1 / c₁) ≤ |Real.log (1 / c₁)| := le_abs_self _
    have h2 : |Real.log (1 / c₁)| ≤ |Real.log (1 / c₁)| * Real.log M :=
      le_mul_of_one_le_right (abs_nonneg _) hlogM_ge1
    have h3 : 0 ≤ (q + 1 + 2 + Real.log X) * Real.log M := by positivity
    dsimp only [A2]
    linarith [show (q + 1 + p + |Real.log (1 / c₁)| + 2 + Real.log X) * Real.log M =
      |Real.log (1 / c₁)| * Real.log M + p * Real.log M +
        (q + 1 + 2 + Real.log X) * Real.log M by ring]
  have hlog_X_Δx_le : Real.log (X / Δx) ≤
      (p + |Real.log (1 / c₁)| + Real.log X) * Real.log M := by
    rw [Real.log_div (by linarith) hΔx_pos.ne', sub_eq_add_neg, ← Real.log_inv, ← one_div,
      hlog_inv_Δx]
    have h1 : Real.log X ≤ Real.log X * Real.log M := le_mul_of_one_le_right hlogX_nn hlogM_ge1
    have h2 : Real.log (1 / c₁) ≤ |Real.log (1 / c₁)| * Real.log M :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogM_ge1)
    linarith [show (p + |Real.log (1 / c₁)| + Real.log X) * Real.log M =
      p * Real.log M + |Real.log (1 / c₁)| * Real.log M + Real.log X * Real.log M by ring]
  have hinner1 : Real.log (Real.log (1 / ε)) + Real.log (X / Δx) ≤ A2 * Real.log M := by
    have h3 : 0 ≤ (2 + |Real.log (1 / c₁)|) * Real.log M := by positivity
    dsimp only [A2]
    linarith [hlog_log_ε_le, hlog_X_Δx_le,
      show (q + 1 + p + |Real.log (1 / c₁)| + 2 + Real.log X) * Real.log M =
        (q + 1) * Real.log M + (p + |Real.log (1 / c₁)| + Real.log X) * Real.log M +
          2 * Real.log M by ring]
  have hinner2 : Real.log (Real.log (1 / ε)) + Real.log (1 / Δx) ≤ A2 * Real.log M := by
    rw [hlog_inv_Δx]
    have h2 : Real.log (1 / c₁) ≤ |Real.log (1 / c₁)| * Real.log M :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogM_ge1)
    have h3 : 0 ≤ (2 + Real.log X) * Real.log M := by positivity
    dsimp only [A2]
    linarith [hlog_log_ε_le,
      show (q + 1 + p + |Real.log (1 / c₁)| + 2 + Real.log X) * Real.log M =
        (q + 1) * Real.log M + |Real.log (1 / c₁)| * Real.log M + p * Real.log M +
          (2 + Real.log X) * Real.log M by ring]
  have houter1_nn : 0 ≤ Real.log (1 / ε) := by
    rw [hlog_inv_ε]; exact mul_nonneg (by linarith) hlogM_pos.le
  have houter2_nn : 0 ≤ Real.log (1 / Δx) :=
    Real.log_nonneg ((one_le_div hΔx_pos).mpr hΔx_le1)
  have hinner1_nn : 0 ≤ Real.log (Real.log (1 / ε)) + Real.log (X / Δx) := by
    have h1 : 1 ≤ Real.log (1 / ε) := by
      rw [hlog_inv_ε]
      nlinarith [hq, hlogM_ge1]
    have h2 : 1 ≤ X / Δx := (one_le_div hΔx_pos).mpr (hΔx_le1.trans hX1)
    exact add_nonneg (Real.log_nonneg h1) (Real.log_nonneg h2)
  have hinner2_nn : 0 ≤ Real.log (Real.log (1 / ε)) + Real.log (1 / Δx) := by
    have h1 : 1 ≤ Real.log (1 / ε) := by
      rw [hlog_inv_ε]
      nlinarith [hq, hlogM_ge1]
    have h2 : 1 ≤ 1 / Δx := (one_le_div hΔx_pos).mpr hΔx_le1
    exact add_nonneg (Real.log_nonneg h1) (Real.log_nonneg h2)
  have hN_le : (Nexp : ℝ) ≤ K * (Real.log M) ^ 2 := by
    have hp1 : Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (X / Δx)) ≤
        (A1 * Real.log M) * (A2 * Real.log M) :=
      mul_le_mul hlog_inv_ε_le hinner1 hinner1_nn (mul_nonneg hA1 hlogM_pos.le)
    have hp2 : Real.log (1 / Δx) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δx)) ≤
        (A2 * Real.log M) * (A2 * Real.log M) :=
      mul_le_mul hlog_inv_Δx_le hinner2 hinner2_nn (mul_nonneg hA2 hlogM_pos.le)
    calc (Nexp : ℝ)
        ≤ C * (Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (X / Δx)) +
            Real.log (1 / Δx) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δx))) := hbound
      _ ≤ C * ((A1 * Real.log M) * (A2 * Real.log M) +
            (A2 * Real.log M) * (A2 * Real.log M)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) hCpos.le
      _ = C * (A1 * A2 + A2 * A2) * (Real.log M) ^ 2 := by ring
      _ ≤ K * (Real.log M) ^ 2 := by
          gcongr
          linarith
  have hop_le : (fastMatVecTotalOpCount M Nexp : ℝ) ≤ 31 * K * (M : ℝ) * (Real.log M) ^ 2 := by
    have h1 : (fastMatVecTotalOpCount M Nexp : ℝ) ≤ 31 * ((M : ℝ) * (Nexp : ℝ)) := by
      exact_mod_cast fastMatVecTotalOpCount_le hM_nat hN1
    calc (fastMatVecTotalOpCount M Nexp : ℝ)
        ≤ 31 * ((M : ℝ) * (Nexp : ℝ)) := h1
      _ ≤ 31 * ((M : ℝ) * (K * (Real.log M) ^ 2)) := by
          gcongr
      _ = 31 * K * (M : ℝ) * (Real.log M) ^ 2 := by ring
  have hst_le : (fastMatVecStorageCount M Nexp : ℝ) ≤ 14 * K * (M : ℝ) * (Real.log M) ^ 2 := by
    have h1 : (fastMatVecStorageCount M Nexp : ℝ) ≤ 14 * ((M : ℝ) * (Nexp : ℝ)) := by
      exact_mod_cast fastMatVecStorageCount_le hM_nat hN1
    calc (fastMatVecStorageCount M Nexp : ℝ)
        ≤ 14 * ((M : ℝ) * (Nexp : ℝ)) := h1
      _ ≤ 14 * ((M : ℝ) * (K * (Real.log M) ^ 2)) := by
          gcongr
      _ = 14 * K * (M : ℝ) * (Real.log M) ^ 2 := by ring
  exact ⟨Nexp, lam, theta, hN1, hlam, htheta, happrox, hN_le, hop_le, hst_le⟩

/-! ### 4. SOE Quadrature Error and $\mathcal{O}(h^2 + \varepsilon)$ Fractional Integral Error -/

/-- Quadrature discrepancy between the fast SOE left-sided fractional integral approximation
$g_{i+1}^{f,L,n}$ and the direct approximation $g_{i+1}^{L,n}$: when
$|x^{1-\alpha} - \sum_{s} \theta_s e^{-\lambda_s x}| \le \varepsilon$ on $[\Delta x, X]$ with
$\Delta x \le \Delta_{\min}$ and $b - a \le X$,
$$|g_{i+1}^{f,L,n} - g_{i+1}^{L,n}| \le
  \frac{\varepsilon \, M_\infty (b - a)}{\Gamma(2-\alpha)}.$$ -/
theorem abs_fastLeftFracApprox_sub_directLeftFracApprox_le {M Nexp : ℕ} (G : NonuniformGrid M)
    {α ε Δx X M_inf : ℝ} (hα2 : α < 2) (hε : 0 ≤ ε)
    (hΔx_le : Δx ≤ minStaggeredStepInterior G) (hX : G.b - G.a ≤ X)
    {lam theta : Fin Nexp → ℝ} (hlam : ∀ s, 0 < lam s)
    (hsoe : ∀ x ∈ Icc Δx X, |x ^ (1 - α) - Approximation.evalSOE lam theta x| ≤ ε)
    (v : Fin M → ℝ) (hM_inf : ∀ x ∈ Icc G.a G.b, |G.piecewiseLinearInterp v x| ≤ M_inf)
    (i : Fin M) :
    |fastLeftFracApprox G α lam theta v i - directLeftFracApprox G α v i| ≤
      ε * M_inf * (G.b - G.a) / Real.Gamma (2 - α) := by
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  have hGamma : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos hβ
  have hM_nn : 0 ≤ M_inf := (abs_nonneg _).trans (hM_inf G.a ⟨le_rfl, G.hab.le⟩)
  have hba_pos : 0 < G.b - G.a := sub_pos.mpr G.hab
  have hrhs_nn : 0 ≤ ε * M_inf * (G.b - G.a) / Real.Gamma (2 - α) :=
    div_nonneg (mul_nonneg (mul_nonneg hε hM_nn) hba_pos.le) hGamma.le
  rw [fastLeftFracApprox_eq_integral G hα2 hlam v i]
  by_cases hi0 : 0 < i.1
  · simp only [hi0, ↓reduceDIte]
    rw [← riemannLiouvilleIntegral_piecewiseLinearInterp_eq G hα2 v i,
      riemannLiouvilleIntegral_eq_history_add_local G hα2
        (G.continuous_piecewiseLinearInterp v).continuousOn i,
      historyFracIntegralL_def]
    simp only [hi0, ↓reduceDIte]
    set xp := G.staggeredNode ⟨i.1 - 1, by omega⟩
    set xi := G.staggeredNode i
    have haxp : G.a ≤ xp := (G.staggeredNode_mem_Ioo ⟨i.1 - 1, by omega⟩).1.le
    have hxib : xi ≤ G.b := (G.staggeredNode_mem_Ioo i).2.le
    have hxpxi : xp < xi := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (by omega))
    have hsub_loc :
        ((∫ ξ in G.a..xp,
            (Approximation.evalSOE lam theta (xi - ξ) / Real.Gamma (2 - α)) *
              G.piecewiseLinearInterp v ξ) +
          localFracIntegralL G α (G.piecewiseLinearInterp v) i) -
        ((∫ ξ in G.a..xp,
            ((xi - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
              G.piecewiseLinearInterp v ξ) +
          localFracIntegralL G α (G.piecewiseLinearInterp v) i) =
        ∫ ξ in G.a..xp,
          ((Approximation.evalSOE lam theta (xi - ξ) - (xi - ξ) ^ (1 - α)) /
            Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ := by
      have hint1 : IntervalIntegrable
          (fun ξ ↦ (Approximation.evalSOE lam theta (xi - ξ) / Real.Gamma (2 - α)) *
            G.piecewiseLinearInterp v ξ) MeasureTheory.volume G.a xp := by
        have hcont : Continuous fun ξ : ℝ ↦
            (Approximation.evalSOE lam theta (xi - ξ) / Real.Gamma (2 - α)) *
              G.piecewiseLinearInterp v ξ := by
          simp only [Approximation.evalSOE_apply]
          exact ((by fun_prop : Continuous fun ξ : ℝ ↦
            (∑ s : Fin Nexp, theta s * Real.exp (-lam s * (xi - ξ))) / Real.Gamma (2 - α)).mul
            (G.continuous_piecewiseLinearInterp v))
        exact hcont.continuousOn.intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun ξ ↦ ((xi - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
            G.piecewiseLinearInterp v ξ) MeasureTheory.volume G.a xp := by
        have hcontOn : ContinuousOn
            (fun ξ : ℝ ↦ ((xi - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
              G.piecewiseLinearInterp v ξ) (Icc G.a xp) := by
          refine ContinuousOn.mul ?_ (G.continuous_piecewiseLinearInterp v).continuousOn
          refine ContinuousOn.div_const ?_ _
          exact (continuousOn_const.sub continuousOn_id).rpow_const fun ξ hξ ↦
            Or.inl (sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hξ.2 hxpxi)))
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le haxp]
        exact hcontOn.integrableOn_Icc
      rw [add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [show (2 - α - 1 : ℝ) = 1 - α by ring]
      ring
    rw [show (2 - α - 1 : ℝ) = 1 - α by ring] at hsub_loc
    rw [hsub_loc]
    have hpt : ∀ ξ ∈ Icc G.a xp,
        ‖((Approximation.evalSOE lam theta (xi - ξ) - (xi - ξ) ^ (1 - α)) /
            Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ‖ ≤
          (ε / Real.Gamma (2 - α)) * M_inf := by
      intro ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hGamma]
      have hdiff_lo : Δx ≤ xi - ξ := by
        have hstep : G.staggeredStepInterior ⟨i.1 - 1, by omega⟩ = xi - xp := by
          rw [G.staggeredStepInterior_apply]
          congr 1
          exact congrArg G.staggeredNode (Fin.ext (by dsimp; omega))
        have hmin := minStaggeredStepInterior_le G ⟨i.1 - 1, by omega⟩
        linarith [hξ.2]
      have hdiff_hi : xi - ξ ≤ X := by linarith [hξ.1]
      have hker : |Approximation.evalSOE lam theta (xi - ξ) - (xi - ξ) ^ (1 - α)| ≤ ε := by
        rw [abs_sub_comm]
        exact hsoe (xi - ξ) ⟨hdiff_lo, hdiff_hi⟩
      have hv : |G.piecewiseLinearInterp v ξ| ≤ M_inf :=
        hM_inf ξ ⟨hξ.1, hξ.2.trans (hxpxi.le.trans hxib)⟩
      exact mul_le_mul (div_le_div_of_nonneg_right hker hGamma.le) hv (abs_nonneg _)
        (div_nonneg hε hGamma.le)
    calc |∫ ξ in G.a..xp,
            ((Approximation.evalSOE lam theta (xi - ξ) - (xi - ξ) ^ (1 - α)) /
              Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ|
        = ‖∫ ξ in G.a..xp,
            ((Approximation.evalSOE lam theta (xi - ξ) - (xi - ξ) ^ (1 - α)) /
              Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ((ε / Real.Gamma (2 - α)) * M_inf) * |xp - G.a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ by
            rw [Set.uIoc_of_le haxp] at hξ
            exact hpt ξ ⟨hξ.1.le, hξ.2⟩
      _ = ((ε / Real.Gamma (2 - α)) * M_inf) * (xp - G.a) := by
          rw [abs_of_nonneg (sub_nonneg.mpr haxp)]
      _ ≤ ((ε / Real.Gamma (2 - α)) * M_inf) * (G.b - G.a) := by
          gcongr
          linarith
      _ = ε * M_inf * (G.b - G.a) / Real.Gamma (2 - α) := by ring
  · simp only [hi0, ↓reduceDIte, sub_self, abs_zero]
    exact hrhs_nn

/-- Quadrature discrepancy between the fast SOE right-sided fractional integral approximation
$g_{i+1}^{f,R,n}$ and the direct approximation $g_{i+1}^{R,n}$: when
$|x^{1-\alpha} - \sum_{s} \theta_s e^{-\lambda_s x}| \le \varepsilon$ on $[\Delta x, X]$ with
$\Delta x \le \Delta_{\min}$ and $b - a \le X$,
$$|g_{i+1}^{f,R,n} - g_{i+1}^{R,n}| \le
  \frac{\varepsilon \, M_\infty (b - a)}{\Gamma(2-\alpha)}.$$ -/
theorem abs_fastRightFracApprox_sub_directRightFracApprox_le {M Nexp : ℕ} (G : NonuniformGrid M)
    {α ε Δx X M_inf : ℝ} (hα2 : α < 2) (hε : 0 ≤ ε)
    (hΔx_le : Δx ≤ minStaggeredStepInterior G) (hX : G.b - G.a ≤ X)
    {lam theta : Fin Nexp → ℝ} (hlam : ∀ s, 0 < lam s)
    (hsoe : ∀ x ∈ Icc Δx X, |x ^ (1 - α) - Approximation.evalSOE lam theta x| ≤ ε)
    (v : Fin M → ℝ) (hM_inf : ∀ x ∈ Icc G.a G.b, |G.piecewiseLinearInterp v x| ≤ M_inf)
    (i : Fin M) :
    |fastRightFracApprox G α lam theta v i - directRightFracApprox G α v i| ≤
      ε * M_inf * (G.b - G.a) / Real.Gamma (2 - α) := by
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  have hGamma : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos hβ
  have hM_nn : 0 ≤ M_inf := (abs_nonneg _).trans (hM_inf G.a ⟨le_rfl, G.hab.le⟩)
  have hba_pos : 0 < G.b - G.a := sub_pos.mpr G.hab
  have hrhs_nn : 0 ≤ ε * M_inf * (G.b - G.a) / Real.Gamma (2 - α) :=
    div_nonneg (mul_nonneg (mul_nonneg hε hM_nn) hba_pos.le) hGamma.le
  rw [fastRightFracApprox_eq_integral G hα2 hlam v i]
  by_cases hiM : i.1 + 1 < M
  · simp only [hiM, ↓reduceDIte]
    rw [← riemannLiouvilleIntegralRight_piecewiseLinearInterp_eq G hα2 v i,
      riemannLiouvilleIntegralRight_eq_local_add_history G hα2
        (G.continuous_piecewiseLinearInterp v).continuousOn i,
      historyFracIntegralR_def]
    simp only [hiM, ↓reduceDIte]
    set x1 := G.staggeredNode ⟨i.1 + 1, hiM⟩
    set xi := G.staggeredNode i
    have haxi : G.a ≤ xi := (G.staggeredNode_mem_Ioo i).1.le
    have hx1b : x1 ≤ G.b := (G.staggeredNode_mem_Ioo ⟨i.1 + 1, hiM⟩).2.le
    have hxix1 : xi < x1 := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (by omega))
    have hsub_loc :
        (localFracIntegralR G α (G.piecewiseLinearInterp v) i +
          ∫ ξ in x1..G.b,
            (Approximation.evalSOE lam theta (ξ - xi) / Real.Gamma (2 - α)) *
              G.piecewiseLinearInterp v ξ) -
        (localFracIntegralR G α (G.piecewiseLinearInterp v) i +
          ∫ ξ in x1..G.b,
            ((ξ - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
              G.piecewiseLinearInterp v ξ) =
        ∫ ξ in x1..G.b,
          ((Approximation.evalSOE lam theta (ξ - xi) - (ξ - xi) ^ (1 - α)) /
            Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ := by
      have hint1 : IntervalIntegrable
          (fun ξ ↦ (Approximation.evalSOE lam theta (ξ - xi) / Real.Gamma (2 - α)) *
            G.piecewiseLinearInterp v ξ) MeasureTheory.volume x1 G.b := by
        have hcont : Continuous fun ξ : ℝ ↦
            (Approximation.evalSOE lam theta (ξ - xi) / Real.Gamma (2 - α)) *
              G.piecewiseLinearInterp v ξ := by
          simp only [Approximation.evalSOE_apply]
          exact ((by fun_prop : Continuous fun ξ : ℝ ↦
            (∑ s : Fin Nexp, theta s * Real.exp (-lam s * (ξ - xi))) / Real.Gamma (2 - α)).mul
            (G.continuous_piecewiseLinearInterp v))
        exact hcont.continuousOn.intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun ξ ↦ ((ξ - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
            G.piecewiseLinearInterp v ξ) MeasureTheory.volume x1 G.b := by
        have hcontOn : ContinuousOn
            (fun ξ : ℝ ↦ ((ξ - xi) ^ (2 - α - 1) / Real.Gamma (2 - α)) *
              G.piecewiseLinearInterp v ξ) (Icc x1 G.b) := by
          refine ContinuousOn.mul ?_ (G.continuous_piecewiseLinearInterp v).continuousOn
          refine ContinuousOn.div_const ?_ _
          exact (continuousOn_id.sub continuousOn_const).rpow_const fun ξ hξ ↦
            Or.inl (sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hxix1 hξ.1)))
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx1b]
        exact hcontOn.integrableOn_Icc
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [show (2 - α - 1 : ℝ) = 1 - α by ring]
      ring
    rw [show (2 - α - 1 : ℝ) = 1 - α by ring] at hsub_loc
    rw [hsub_loc]
    have hpt : ∀ ξ ∈ Icc x1 G.b,
        ‖((Approximation.evalSOE lam theta (ξ - xi) - (ξ - xi) ^ (1 - α)) /
            Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ‖ ≤
          (ε / Real.Gamma (2 - α)) * M_inf := by
      intro ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hGamma]
      have hdiff_lo : Δx ≤ ξ - xi := by
        have hstep : G.staggeredStepInterior ⟨i.1, by omega⟩ = x1 - xi :=
          G.staggeredStepInterior_apply ⟨i.1, by omega⟩
        have hmin := minStaggeredStepInterior_le G ⟨i.1, by omega⟩
        linarith [hξ.1]
      have hdiff_hi : ξ - xi ≤ X := by linarith [hξ.2]
      have hker : |Approximation.evalSOE lam theta (ξ - xi) - (ξ - xi) ^ (1 - α)| ≤ ε := by
        rw [abs_sub_comm]
        exact hsoe (ξ - xi) ⟨hdiff_lo, hdiff_hi⟩
      have hv : |G.piecewiseLinearInterp v ξ| ≤ M_inf :=
        hM_inf ξ ⟨haxi.trans (hxix1.le.trans hξ.1), hξ.2⟩
      exact mul_le_mul (div_le_div_of_nonneg_right hker hGamma.le) hv (abs_nonneg _)
        (div_nonneg hε hGamma.le)
    calc |∫ ξ in x1..G.b,
            ((Approximation.evalSOE lam theta (ξ - xi) - (ξ - xi) ^ (1 - α)) /
              Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ|
        = ‖∫ ξ in x1..G.b,
            ((Approximation.evalSOE lam theta (ξ - xi) - (ξ - xi) ^ (1 - α)) /
              Real.Gamma (2 - α)) * G.piecewiseLinearInterp v ξ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ((ε / Real.Gamma (2 - α)) * M_inf) * |G.b - x1| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ by
            rw [Set.uIoc_of_le hx1b] at hξ
            exact hpt ξ ⟨hξ.1.le, hξ.2⟩
      _ = ((ε / Real.Gamma (2 - α)) * M_inf) * (G.b - x1) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx1b)]
      _ ≤ ((ε / Real.Gamma (2 - α)) * M_inf) * (G.b - G.a) := by
          gcongr
          linarith
      _ = ε * M_inf * (G.b - G.a) / Real.Gamma (2 - α) := by ring
  · simp only [hiM, ↓reduceDIte, sub_self, abs_zero]
    exact hrhs_nn

/-- Combined $\mathcal{O}(h^2 + \varepsilon)$ spatial error bound for the fast left-sided
Riemann–Liouville fractional integral approximation at staggered nodes $x_{i+1}$ for any
$C^2([a, b])$ profile $u$ with $\|u''\|_{L^\infty([a, b])} \le K_2$:
$$\bigl|{}_a I_{x_{i+1}}^{2-\alpha} u - g_{i+1}^{f,L}[u]\bigr| \le
\frac{3 K_2 (b - a)^{2-\alpha}}{8 \Gamma(3-\alpha)} h^2 +
\frac{M_\infty (b - a)}{\Gamma(2-\alpha)} \varepsilon.$$ -/
theorem abs_riemannLiouvilleIntegral_sub_fastLeftFracApprox_le {M Nexp : ℕ} (G : NonuniformGrid M)
    {α ε Δx X K2 M_inf : ℝ} (hα2 : α < 2) (hε : 0 ≤ ε)
    (hΔx_le : Δx ≤ minStaggeredStepInterior G) (hX : G.b - G.a ≤ X)
    {lam theta : Fin Nexp → ℝ} (hlam : ∀ s, 0 < lam s)
    (hsoe : ∀ x ∈ Icc Δx X, |x ^ (1 - α) - Approximation.evalSOE lam theta x| ≤ ε)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc G.a G.b))
    (hK2 : ∀ x ∈ Icc G.a G.b, |iteratedDeriv 2 u x| ≤ K2)
    (hM_inf : ∀ x ∈ Icc G.a G.b,
      |G.piecewiseLinearInterp (fun j ↦ u (G.staggeredNode j)) x| ≤ M_inf)
    (i : Fin M) :
    |MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a u (G.staggeredNode i) -
        fastLeftFracApprox G α lam theta (fun j ↦ u (G.staggeredNode j)) i| ≤
      ((3 / 8) * K2 * ((G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α))) * G.maxCellSize ^ 2 +
        (M_inf * (G.b - G.a) / Real.Gamma (2 - α)) * ε := by
  let v : Fin M → ℝ := fun j ↦ u (G.staggeredNode j)
  let xi := G.staggeredNode i
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  have hGamma3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hK2_nn : 0 ≤ K2 := (abs_nonneg _).trans (hK2 G.a ⟨le_rfl, G.hab.le⟩)
  have hba_pos : 0 < G.b - G.a := sub_pos.mpr G.hab
  have haxi : G.a < xi := (G.staggeredNode_mem_Ioo i).1
  have hxib : xi < G.b := (G.staggeredNode_mem_Ioo i).2
  have hdir_eq := riemannLiouvilleIntegral_piecewiseLinearInterp_eq G hα2 v i
  have hfast_err := abs_fastLeftFracApprox_sub_directLeftFracApprox_le G hα2 hε
    hΔx_le hX hlam hsoe v hM_inf i
  have hinterp_err :
      |MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a u xi -
          MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a
            (G.piecewiseLinearInterp v) xi| ≤
        ((3 / 8) * K2 * ((G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α))) * G.maxCellSize ^ 2 := by
    have hu_int : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) G.a u xi :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ
        (hu.continuousOn.mono (Icc_subset_Icc_right hxib.le))
    have hL_int : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) G.a
        (G.piecewiseLinearInterp v) xi :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ
        (G.continuous_piecewiseLinearInterp v).continuousOn
    rw [← MeasureTheory.riemannLiouvilleIntegral_sub hu_int hL_int, ← Real.norm_eq_abs]
    set E := (3 / 8) * K2 * G.maxCellSize ^ 2
    have hE_nn : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num) hK2_nn) (sq_nonneg _)
    have hnorm := MeasureTheory.norm_riemannLiouvilleIntegral_le (E := ℝ)
      (f := fun x ↦ u x - G.piecewiseLinearInterp v x) hβ haxi.le fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact G.abs_piecewiseLinearInterp_sub_le hu hK2 ⟨ht.1.le, ht.2.le.trans hxib.le⟩
    rw [show (2 - α : ℝ) + 1 = 3 - α by ring] at hnorm
    calc ‖MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a
            (fun x ↦ u x - G.piecewiseLinearInterp v x) xi‖
        ≤ E * (xi - G.a) ^ (2 - α) / Real.Gamma (3 - α) := hnorm
      _ ≤ E * (G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α) := by
          gcongr
      _ = ((3 / 8) * K2 * ((G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α))) * G.maxCellSize ^ 2 := by
          dsimp only [E]; ring
  calc |MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a u xi -
          fastLeftFracApprox G α lam theta v i|
      = |(MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a u xi -
            MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a
              (G.piecewiseLinearInterp v) xi) -
          (fastLeftFracApprox G α lam theta v i - directLeftFracApprox G α v i)| := by
        rw [hdir_eq]; ring_nf
    _ ≤ |MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a u xi -
            MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a
              (G.piecewiseLinearInterp v) xi| +
          |fastLeftFracApprox G α lam theta v i - directLeftFracApprox G α v i| :=
        abs_sub _ _
    _ ≤ ((3 / 8) * K2 * ((G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α))) * G.maxCellSize ^ 2 +
          (M_inf * (G.b - G.a) / Real.Gamma (2 - α)) * ε := by
        have h1 : ε * M_inf * (G.b - G.a) / Real.Gamma (2 - α) =
            (M_inf * (G.b - G.a) / Real.Gamma (2 - α)) * ε := by ring
        linarith

/-- Combined $\mathcal{O}(h^2 + \varepsilon)$ spatial error bound for the fast right-sided
Riemann–Liouville fractional integral approximation at staggered nodes $x_{i+1}$ for any
$C^2([a, b])$ profile $u$ with $\|u''\|_{L^\infty([a, b])} \le K_2$:
$$\bigl|{}_{x_{i+1}} I_b^{2-\alpha} u - g_{i+1}^{f,R}[u]\bigr| \le
\frac{3 K_2 (b - a)^{2-\alpha}}{8 \Gamma(3-\alpha)} h^2 +
\frac{M_\infty (b - a)}{\Gamma(2-\alpha)} \varepsilon.$$ -/
theorem abs_riemannLiouvilleIntegralRight_sub_fastRightFracApprox_le {M Nexp : ℕ}
    (G : NonuniformGrid M) {α ε Δx X K2 M_inf : ℝ} (hα2 : α < 2) (hε : 0 ≤ ε)
    (hΔx_le : Δx ≤ minStaggeredStepInterior G) (hX : G.b - G.a ≤ X)
    {lam theta : Fin Nexp → ℝ} (hlam : ∀ s, 0 < lam s)
    (hsoe : ∀ x ∈ Icc Δx X, |x ^ (1 - α) - Approximation.evalSOE lam theta x| ≤ ε)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc G.a G.b))
    (hK2 : ∀ x ∈ Icc G.a G.b, |iteratedDeriv 2 u x| ≤ K2)
    (hM_inf : ∀ x ∈ Icc G.a G.b,
      |G.piecewiseLinearInterp (fun j ↦ u (G.staggeredNode j)) x| ≤ M_inf)
    (i : Fin M) :
    |MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b u (G.staggeredNode i) -
        fastRightFracApprox G α lam theta (fun j ↦ u (G.staggeredNode j)) i| ≤
      ((3 / 8) * K2 * ((G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α))) * G.maxCellSize ^ 2 +
        (M_inf * (G.b - G.a) / Real.Gamma (2 - α)) * ε := by
  let v : Fin M → ℝ := fun j ↦ u (G.staggeredNode j)
  let xi := G.staggeredNode i
  have hβ : (0 : ℝ) < 2 - α := sub_pos.mpr hα2
  have hGamma3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hK2_nn : 0 ≤ K2 := (abs_nonneg _).trans (hK2 G.a ⟨le_rfl, G.hab.le⟩)
  have hba_pos : 0 < G.b - G.a := sub_pos.mpr G.hab
  have haxi : G.a < xi := (G.staggeredNode_mem_Ioo i).1
  have hxib : xi < G.b := (G.staggeredNode_mem_Ioo i).2
  have hdir_eq := riemannLiouvilleIntegralRight_piecewiseLinearInterp_eq G hα2 v i
  have hfast_err := abs_fastRightFracApprox_sub_directRightFracApprox_le G hα2 hε
    hΔx_le hX hlam hsoe v hM_inf i
  have hinterp_err :
      |MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b u xi -
          MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b
            (G.piecewiseLinearInterp v) xi| ≤
        ((3 / 8) * K2 * ((G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α))) * G.maxCellSize ^ 2 := by
    rw [MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) G.a G.b u xi,
      MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) G.a G.b
        (G.piecewiseLinearInterp v) xi]
    set y := G.a + G.b - xi
    have hay : G.a < y := by dsimp only [y]; linarith
    have hyb : y < G.b := by dsimp only [y]; linarith
    have hu_int : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) G.a
        (fun s ↦ u (G.a + G.b - s)) y := by
      refine MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ ?_
      refine hu.continuousOn.comp (continuousOn_const.sub continuousOn_id) ?_
      intro s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hL_int : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) G.a
        (fun s ↦ G.piecewiseLinearInterp v (G.a + G.b - s)) y := by
      refine MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ ?_
      exact (G.continuous_piecewiseLinearInterp v).comp
        (by fun_prop : Continuous fun s : ℝ ↦ G.a + G.b - s) |>.continuousOn
    rw [← MeasureTheory.riemannLiouvilleIntegral_sub hu_int hL_int, ← Real.norm_eq_abs]
    set E := (3 / 8) * K2 * G.maxCellSize ^ 2
    have hE_nn : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num) hK2_nn) (sq_nonneg _)
    have hnorm := MeasureTheory.norm_riemannLiouvilleIntegral_le (E := ℝ)
      (f := fun s ↦ u (G.a + G.b - s) - G.piecewiseLinearInterp v (G.a + G.b - s))
      hβ hay.le fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact G.abs_piecewiseLinearInterp_sub_le hu hK2
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [show (2 - α : ℝ) + 1 = 3 - α by ring, show y - G.a = G.b - xi by dsimp only [y]; ring]
      at hnorm
    calc ‖MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a
            (fun s ↦ u (G.a + G.b - s) - G.piecewiseLinearInterp v (G.a + G.b - s)) y‖
        ≤ E * (G.b - xi) ^ (2 - α) / Real.Gamma (3 - α) := hnorm
      _ ≤ E * (G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α) := by
          gcongr
      _ = ((3 / 8) * K2 * ((G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α))) * G.maxCellSize ^ 2 := by
          dsimp only [E]; ring
  calc |MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b u xi -
          fastRightFracApprox G α lam theta v i|
      = |(MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b u xi -
            MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b
              (G.piecewiseLinearInterp v) xi) -
          (fastRightFracApprox G α lam theta v i - directRightFracApprox G α v i)| := by
        rw [hdir_eq]; ring_nf
    _ ≤ |MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b u xi -
            MeasureTheory.riemannLiouvilleIntegralRight (2 - α) G.b
              (G.piecewiseLinearInterp v) xi| +
          |fastRightFracApprox G α lam theta v i - directRightFracApprox G α v i| :=
        abs_sub _ _
    _ ≤ ((3 / 8) * K2 * ((G.b - G.a) ^ (2 - α) / Real.Gamma (3 - α))) * G.maxCellSize ^ 2 +
          (M_inf * (G.b - G.a) / Real.Gamma (2 - α)) * ε := by
        have h1 : ε * M_inf * (G.b - G.a) / Real.Gamma (2 - α) =
            (M_inf * (G.b - G.a) / Real.Gamma (2 - α)) * ε := by ring
        linarith

end Papers.arxiv_2312_10577
