module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srivathsan Amruth, Xin Yee Lam, "A Foray
   into Parallel Optimisation Algorithms for High Dimension Low Sample Space Generalized
   Distance Weighted Discrimination problems", arXiv:2305.12019v1,
   https://arxiv.org/abs/2305.12019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12019.GeneralizedDwdModel

import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized DWD: Minimax Dual Derivation, KKT Necessity, Strong Duality, and Proposition 2

This module completes the duality and optimality theory of Section 2
of Amruth and Lam (`arXiv:2305.12019v1`), building on `GeneralizedDwdModel.lean`:

1. **Proposition 1 full Lagrangian minimax derivation**: exact extended-real coordinatewise
   infima over `(r, w, β, ξ)` of `dwdLagrangianEReal`, yielding `dualObj q Z α` on `F_D` and `⊥`
   off `F_D`.
2. **Existence, Slater KKT necessity, and strong duality**: existence of primal and dual
   global minimizers (`exists_primal_optimal`, `exists_dual_optimal`), KKT necessity at any
   primal minimizer via `Optimization.exists_isStdKKT_of_isOpen_of_isMinOn_of_hasStdSlater`
   (`exists_isDwdKKT_of_primal_optimal`), strong duality (`strong_duality_of_optimal`), and KKT
   characterization of any primal–dual optimal pair (`isDwdKKT_of_primal_dual_optimal`).
3. **Proposition 2 (dual multiplier lower bound)**: explicit positive lower bound `δ > 0` for
   optimal dual variables `α*` (`IsDwdKKT.alpha_lower_bound`, `proposition2_alpha_lower_bound`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `dwdLagrangianEReal`, `iInf_dwdBarrierPlusLin_*`, `iInf_wLagrangianTerm_*`,
  `iInf_xiLagrangianTerm_eq`, `iInf_betaLagrangianTerm_eq`, `iInf_dwdLagrangianEReal_pos`,
  `iInf_dwdLagrangianEReal_zero_zero`, `iInf_dwdLagrangianEReal_bot`,
  `iSup_iInf_dwdLagrangianEReal_eq_dualObj`,
  `iSup_iInf_dwdLagrangianEReal_eq_bot_of_not_dualFeasible`.
* `exists_dual_optimal`, `exists_primal_optimal`, `exists_isDwdKKT_of_primal_optimal`,
  `exists_dwdKKT_optimal`, `strong_duality_of_optimal`, `isDwdKKT_of_primal_dual_optimal`.
* `minWeight`, `dualBoundRho`, `dualBoundK`, `dualLowerBoundDelta`,
  `IsDwdKKT.xi_le_dualBoundRho`, `IsDwdKKT.abs_beta_le_dualBound`,
  `IsDwdKKT.r_le_two_mul_dualBound`, `IsDwdKKT.alpha_lower_bound`,
  `proposition2_alpha_lower_bound`.

## Source correspondence

Read against `HDLSS_DWD.tex` (`arXiv:2305.12019v1`, Section 2):
* Eq. (5) (Proposition 1 derivation, lines 420–483): `dwdLagrangianEReal`,
  `iSup_iInf_dwdLagrangianEReal_eq_dualObj`.
* Eq. (6) (lines 489–500): `exists_dual_optimal`, `exists_primal_optimal`,
  `exists_isDwdKKT_of_primal_optimal`, `strong_duality_of_optimal`,
  `isDwdKKT_of_primal_dual_optimal`.
* Proposition 2 (lines 523–574): `dualBoundRho`, `dualBoundK`, `dualLowerBoundDelta`,
  `IsDwdKKT.alpha_lower_bound`, `proposition2_alpha_lower_bound`.

## Formalization Notes

In Section 2, the standing non-degeneracy hypotheses `0 < n`, `0 < q`, `0 < C`, `∀ i, 0 < e i`,
and nonempty binary classes `∃ i, y i = 1` and `∃ j, y j = -1` are made explicit in
`exists_primal_optimal`, `exists_dwdKKT_optimal`, and Proposition 2 (`HDLSS_DWD.tex`,
lines 549–560).
-/

public section

namespace Papers.arxiv_2305_12019

open Finset Matrix Real Set Filter Topology
open scoped BigOperators RealInnerProductSpace InnerProductSpace Gradient

noncomputable section

/-! ### 1. Proposition 1 Minimax Derivation -/

private lemma ereal_le_coe_of_forall_gt {x : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((c + ε : ℝ) : EReal)) : x ≤ (c : EReal) := by
  cases x with
  | bot => exact bot_le
  | top => exact False.elim (EReal.coe_ne_top (c + 1) (top_le_iff.mp (h 1 zero_lt_one)))
  | coe r =>
      by_contra! hlt
      have hr : c < r := EReal.coe_lt_coe_iff.mp hlt
      have hle := EReal.coe_le_coe_iff.mp (h ((r - c) / 2) (by linarith))
      linarith

private lemma ereal_eq_bot_of_forall_le_coe {x : EReal}
    (h : ∀ M : ℝ, x ≤ (M : EReal)) : x = ⊥ := by
  cases x with
  | bot => rfl
  | top => exact False.elim (EReal.coe_ne_top 0 (top_le_iff.mp (h 0)))
  | coe r =>
      have hle := EReal.coe_le_coe_iff.mp (h (r - 1))
      linarith

private lemma sum_ereal_coe {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, (f i : EReal)) = ((∑ i : ι, f i : ℝ) : EReal) := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun a s has ih ↦ ?_
  rw [Finset.sum_insert has, Finset.sum_insert has, ih, EReal.coe_add]

private lemma sum_ereal_eq_top_of_mem_eq_top {ι : Type*} [Fintype ι] {f : ι → EReal}
    (hne : ∀ i, f i ≠ ⊥) {i₀ : ι} (htop : f i₀ = ⊤) :
    ∑ i : ι, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀), htop]
  refine EReal.top_add_of_ne_bot (Finset.sum_induction f (fun s ↦ s ≠ ⊥) ?_ (by simp)
    fun i _ ↦ hne i)
  intro a b ha hb hab
  rcases EReal.add_eq_bot_iff.mp hab with h | h
  · exact ha h
  · exact hb h

/-- Coordinatewise infimum over `r : ℝ` of `θ_q(r) + α r` for `α ≥ 0` equals
`κ α^(q / (q + 1))`. -/
theorem iInf_dwdBarrierPlusLin_of_nonneg {q α : ℝ} (hq : 0 < q) (hα : 0 ≤ α) :
    ⨅ r : ℝ, dwdBarrier q r + ((α * r : ℝ) : EReal) =
      ((dualKappa q * α ^ (q / (q + 1)) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun r ↦ ?_)
  · rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hq1 : 0 < q + 1 := by linarith
      rw [Real.zero_rpow (div_pos hq hq1).ne', mul_zero, EReal.coe_zero]
      refine ereal_le_coe_of_forall_gt fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨N, hN⟩ := ((tendsto_rpow_neg_atTop hq).eventually
        (gt_mem_nhds hε)).exists_forall_of_atTop
      let r₀ : ℝ := max N 1
      have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
      refine le_trans (iInf_le _ r₀) ?_
      rw [dwdBarrier_of_pos hr₀_pos, zero_mul, EReal.coe_zero, add_zero]
      exact EReal.coe_le_coe_iff.mpr (hN r₀ (le_max_left N 1)).le
    · have hq1 : 0 < q + 1 := by linarith
      let r₀ : ℝ := (q / α) ^ (1 / (q + 1))
      have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hq hα_pos) _
      have hr₀_pow : r₀ ^ (q + 1) = q / α := by
        dsimp only [r₀]
        rw [← Real.rpow_mul (div_pos hq hα_pos).le,
          show (1 / (q + 1)) * (q + 1) = 1 by field_simp [hq1.ne'], Real.rpow_one]
      have heq := scalar_barrier_young_eq hq hr₀_pos
      rw [← show α = q / r₀ ^ (q + 1) by rw [hr₀_pow, div_div_cancel₀ hq.ne']] at heq
      refine le_trans (iInf_le _ r₀) ?_
      rw [dwdBarrier_of_pos hr₀_pos, ← EReal.coe_add, heq]
  · by_cases hr : 0 < r
    · rw [dwdBarrier_of_pos hr, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (scalar_barrier_young_le hq hr hα)
    · rw [dwdBarrier_of_nonpos (not_lt.mp hr), EReal.top_add_coe]
      exact le_top

/-- Coordinatewise infimum over `r : ℝ` of `θ_q(r) + α r` for `α < 0` equals `⊥`. -/
theorem iInf_dwdBarrierPlusLin_of_neg {q α : ℝ} (hq : 0 < q) (hα : α < 0) :
    ⨅ r : ℝ, dwdBarrier q r + ((α * r : ℝ) : EReal) = ⊥ := by
  refine ereal_eq_bot_of_forall_le_coe fun M ↦ ?_
  let r₀ : ℝ := max 1 ((M - 1) / α)
  have hr₀_ge_one : 1 ≤ r₀ := le_max_left 1 _
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀_ge_one
  have hrpow_le : r₀ ^ (-q) ≤ 1 := by
    calc r₀ ^ (-q) ≤ (1 : ℝ) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one hr₀_ge_one (by linarith)
      _ = 1 := Real.one_rpow (-q)
  have hmul_le : α * r₀ ≤ M - 1 := by
    calc α * r₀ ≤ α * ((M - 1) / α) := mul_le_mul_of_nonpos_left (le_max_right 1 _) hα.le
      _ = M - 1 := mul_div_cancel₀ (M - 1) hα.ne
  refine le_trans (iInf_le _ r₀) ?_
  rw [dwdBarrier_of_pos hr₀_pos, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Infimum over `w ∈ ℝ^d` of `-⟪v, w⟫ + (λ / 2) ‖w‖²` for `λ > 0` equals `-‖v‖² / (2 λ)`. -/
theorem iInf_wLagrangianTerm_of_pos {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⨅ w : EuclideanSpace ℝ (Fin d),
        ((-⟪v, w⟫ + (lam / 2) * ‖w‖ ^ 2 : ℝ) : EReal) =
      ((-‖v‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun w ↦ EReal.coe_le_coe_iff.mpr ?_)
  · let w₀ : EuclideanSpace ℝ (Fin d) := lam⁻¹ • v
    refine le_trans (iInf_le _ w₀) (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
    have hw₀_norm : ‖w₀‖ ^ 2 = lam⁻¹ ^ 2 * ‖v‖ ^ 2 := by
      dsimp only [w₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow]
    have hw₀_inner : ⟪v, w₀⟫ = lam⁻¹ * ‖v‖ ^ 2 := by
      dsimp only [w₀]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hw₀_norm, hw₀_inner]
    field_simp [hlam.ne']
    ring
  · have hcs : ⟪v, w⟫ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
    have hsq : 0 ≤ (lam / 2) * (‖w‖ - ‖v‖ / lam) ^ 2 := by positivity
    have hid : (lam / 2) * (‖w‖ - ‖v‖ / lam) ^ 2 =
        -(‖v‖ * ‖w‖) + (lam / 2) * ‖w‖ ^ 2 + ‖v‖ ^ 2 / (2 * lam) := by
      field_simp [hlam.ne']; ring
    rw [neg_div]
    linarith

/-- Infimum over `w ∈ ℝ^d` of `-⟪0, w⟫ + (0 / 2) ‖w‖²` equals `0`. -/
theorem iInf_wLagrangianTerm_zero_zero {d : ℕ} :
    ⨅ w : EuclideanSpace ℝ (Fin d),
        ((-⟪(0 : EuclideanSpace ℝ (Fin d)), w⟫ + ((0 : ℝ) / 2) * ‖w‖ ^ 2 : ℝ) : EReal) = 0 := by
  have hconst : ∀ w : EuclideanSpace ℝ (Fin d),
      ((-⟪(0 : EuclideanSpace ℝ (Fin d)), w⟫ + ((0 : ℝ) / 2) * ‖w‖ ^ 2 : ℝ) : EReal) = 0 :=
    fun w ↦ by simp only [inner_zero_left, neg_zero, zero_div, zero_mul, add_zero, EReal.coe_zero]
  simp_rw [hconst]
  exact iInf_const

/-- Infimum over `w ∈ ℝ^d` of `-⟪v, w⟫ + (0 / 2) ‖w‖²` when `v ≠ 0` equals `⊥`. -/
theorem iInf_wLagrangianTerm_zero_ne {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ⨅ w : EuclideanSpace ℝ (Fin d),
        ((-⟪v, w⟫ + ((0 : ℝ) / 2) * ‖w‖ ^ 2 : ℝ) : EReal) = ⊥ := by
  refine ereal_eq_bot_of_forall_le_coe fun M ↦ ?_
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  let w₀ : EuclideanSpace ℝ (Fin d) := ((-M) / ‖v‖ ^ 2) • v
  refine le_trans (iInf_le _ w₀) (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
  have hinner : ⟪v, w₀⟫ = (-M / ‖v‖ ^ 2) * ‖v‖ ^ 2 := by
    dsimp only [w₀]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hinner, zero_div, zero_mul, add_zero, div_mul_cancel₀ _ hv_sq.ne', neg_neg]

/-- Infimum over `ξ ∈ ℝ^n` of `⟪ξ, b⟫` equals `0` if `b = 0` and `⊥` otherwise. -/
theorem iInf_xiLagrangianTerm_eq {n : ℕ} (b : Fin n → ℝ) :
    ⨅ ξ : Fin n → ℝ, ((∑ i : Fin n, ξ i * b i : ℝ) : EReal) =
      if b = 0 then 0 else ⊥ := by
  classical
  by_cases hb : b = 0
  · subst hb
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, EReal.coe_zero, iInf_const]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hb h))]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, b i₀ ≠ 0 := by
      by_contra! h0; exact hb (funext h0)
    refine ereal_eq_bot_of_forall_le_coe fun M ↦ ?_
    let ξ₀ : Fin n → ℝ := fun i ↦ if i = i₀ then M / b i₀ else 0
    refine le_trans (iInf_le _ ξ₀) (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ξ₀ i * b i) (Finset.mem_univ i₀),
      Finset.sum_eq_zero fun i hi ↦ by simp [ξ₀, Finset.ne_of_mem_erase hi], add_zero]
    simp [ξ₀, div_mul_cancel₀ _ hi₀]

/-- Infimum over `β ∈ ℝ` of `-β s` equals `0` if `s = 0` and `⊥` otherwise. -/
theorem iInf_betaLagrangianTerm_eq (s : ℝ) :
    ⨅ β : ℝ, ((-(β * s) : ℝ) : EReal) = if s = 0 then 0 else ⊥ := by
  by_cases hs : s = 0
  · subst hs
    have hconst : ∀ β : ℝ, ((-(β * 0) : ℝ) : EReal) = 0 := fun β ↦ by
      simp only [mul_zero, neg_zero, EReal.coe_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    simp_rw [hconst]
    exact iInf_const
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs h))]
    refine ereal_eq_bot_of_forall_le_coe fun M ↦ ?_
    refine le_trans (iInf_le _ (-M / s)) (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
    rw [div_mul_cancel₀ _ hs, neg_neg]

/-- Extended-real Lagrangian `L(r, w, β, ξ; α, η, λ)` using `dwdBarrier q (r i)` so `r i ≤ 0`
evaluates to `+∞`. -/
@[expose] def dwdLagrangianEReal {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y r : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (β : ℝ) (ξ α η : Fin n → ℝ) (lam : ℝ) : EReal :=
  (∑ i : Fin n, dwdBarrier q (r i)) +
    ((C * (∑ i : Fin n, e i * ξ i) -
      (∑ i : Fin n, α i * ((Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i)) +
      (lam / 2) * (‖w‖ ^ 2 - 1) - (∑ i : Fin n, η i * ξ i) : ℝ) : EReal)

/-- Definitional unfolding of `dwdLagrangianEReal`. -/
theorem dwdLagrangianEReal_def {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y r : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (β : ℝ) (ξ α η : Fin n → ℝ) (lam : ℝ) :
    dwdLagrangianEReal q C e Z y r w β ξ α η lam =
      (∑ i : Fin n, dwdBarrier q (r i)) +
        ((C * (∑ i : Fin n, e i * ξ i) -
          (∑ i : Fin n, α i * ((Zᵀ *ᵥ w.ofLp) i + β * y i + ξ i - r i)) +
          (lam / 2) * (‖w‖ ^ 2 - 1) - (∑ i : Fin n, η i * ξ i) : ℝ) : EReal) :=
  rfl

/-- On `r > 0`, `dwdLagrangianEReal` coincides with `((dwdLagrangian ... : ℝ) : EReal)`. -/
theorem dwdLagrangianEReal_eq_coe {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y r : Fin n → ℝ) (hr : ∀ i : Fin n, 0 < r i)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ξ α η : Fin n → ℝ) (lam : ℝ) :
    dwdLagrangianEReal q C e Z y r w β ξ α η lam =
      ((dwdLagrangian q C e Z y r w β ξ α η lam : ℝ) : EReal) := by
  rw [dwdLagrangianEReal_def, dwdLagrangian_def]
  have hbar : ∑ i : Fin n, dwdBarrier q (r i) =
      ((∑ i : Fin n, (r i) ^ (-q) : ℝ) : EReal) := by
    simp_rw [fun i ↦ dwdBarrier_of_pos (q := q) (hr i)]
    exact sum_ereal_coe (fun i ↦ (r i) ^ (-q))
  rw [hbar, ← EReal.coe_add]
  congr 1
  ring

/-- When `∃ i, r i ≤ 0`, `dwdLagrangianEReal` equals `⊤`. -/
theorem dwdLagrangianEReal_eq_top {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y r : Fin n → ℝ) (hr : ∃ i : Fin n, r i ≤ 0)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (ξ α η : Fin n → ℝ) (lam : ℝ) :
    dwdLagrangianEReal q C e Z y r w β ξ α η lam = ⊤ := by
  obtain ⟨_, hi₀⟩ := hr
  rw [dwdLagrangianEReal_def, sum_ereal_eq_top_of_mem_eq_top (fun i ↦ dwdBarrier_ne_bot q (r i))
    (dwdBarrier_of_nonpos hi₀), EReal.top_add_coe]

private lemma dwdLagrangian_dual_split {d n : ℕ} (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y r : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (β : ℝ) (ξ α η : Fin n → ℝ) (lam : ℝ) :
    dwdLagrangian q C e Z y r w β ξ α η lam =
      (∑ i : Fin n, ((r i) ^ (-q) + α i * r i)) +
        (∑ i : Fin n, ξ i * (C * e i - α i - η i)) -
        β * (∑ i : Fin n, y i * α i) +
        (-⟪WithLp.toLp 2 (Z *ᵥ α), w⟫ + (lam / 2) * ‖w‖ ^ 2) - lam / 2 := by
  rw [dwdLagrangian_eq_dual_form, real_inner_self_eq_norm_sq,
    real_inner_comm w (WithLp.toLp 2 (Z *ᵥ α))]
  ring

private lemma exists_r_pos_barrier_sum_lt {n : ℕ} {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, 0 ≤ α i) :
    ∃ r : Fin n → ℝ, (∀ i : Fin n, 0 < r i) ∧
      ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) ≤
        dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) + ε := by
  have hεn : 0 < ε / ((n : ℝ) + 1) := div_pos hε (by positivity)
  have hr_ex : ∀ i : Fin n, ∃ ri : ℝ,
      dwdBarrier q ri + ((α i * ri : ℝ) : EReal) <
        ((dualKappa q * (α i) ^ (q / (q + 1)) + ε / ((n : ℝ) + 1) : ℝ) : EReal) := by
    intro i
    refine iInf_lt_iff.mp ?_
    rw [iInf_dwdBarrierPlusLin_of_nonneg hq (hα i)]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  choose r hr_lt using hr_ex
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i ↦ by
    by_contra! hle
    have htop := hr_lt i
    rw [dwdBarrier_of_nonpos hle, EReal.top_add_coe] at htop
    exact not_lt_of_ge le_top htop
  refine ⟨r, hr_pos, ?_⟩
  have hr_real : ∀ i : Fin n,
      (r i) ^ (-q) + α i * r i ≤
        dualKappa q * (α i) ^ (q / (q + 1)) + ε / ((n : ℝ) + 1) := fun i ↦ by
    have h := hr_lt i
    rw [dwdBarrier_of_pos (hr_pos i), ← EReal.coe_add] at h
    exact (EReal.coe_lt_coe_iff.mp h).le
  calc ∑ i : Fin n, ((r i) ^ (-q) + α i * r i)
      ≤ ∑ i : Fin n, (dualKappa q * (α i) ^ (q / (q + 1)) + ε / ((n : ℝ) + 1)) :=
        Finset.sum_le_sum fun i _ ↦ hr_real i
    _ = dualKappa q * (∑ i : Fin n, (α i) ^ (q / (q + 1))) + (n : ℝ) * (ε / ((n : ℝ) + 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
    _ ≤ dualKappa q * (∑ i : Fin n, (α i) ^ (q / (q + 1))) + ε := by
        have hn_le : (n : ℝ) * (ε / ((n : ℝ) + 1)) ≤ ε := by
          rw [mul_div_assoc', mul_comm (n : ℝ) ε, mul_div_assoc]
          exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))
        linarith

/-- Primal infimum of `dwdLagrangianEReal` when `α ∈ F_D`, `η = C e - α`, and `λ > 0`. -/
theorem iInf_dwdLagrangianEReal_pos {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y α : Fin n → ℝ} (hd : IsDualFeasible C e y α)
    {lam : ℝ} (hlam : 0 < lam) :
    ⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
        dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α
          (fun i ↦ C * e i - α i) lam =
      ((dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) -
        ‖WithLp.toLp 2 (Z *ᵥ α)‖ ^ 2 / (2 * lam) - lam / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun ⟨r, w, β, ξ⟩ ↦ ?_)
  · refine ereal_le_coe_of_forall_gt fun ε hε ↦ ?_
    obtain ⟨r, hr_pos, hr_sum⟩ := exists_r_pos_barrier_sum_lt hq hε hd.1
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Z *ᵥ α)
    let w₀ : EuclideanSpace ℝ (Fin d) := lam⁻¹ • v
    refine le_trans (iInf_le _ (r, w₀, 0, 0)) ?_
    rw [dwdLagrangianEReal_eq_coe q C e Z y r hr_pos w₀ 0 0 α (fun i ↦ C * e i - α i) lam]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [dwdLagrangian_dual_split]
    have hw_term : -⟪v, w₀⟫ + (lam / 2) * ‖w₀‖ ^ 2 = -‖v‖ ^ 2 / (2 * lam) := by
      have hw₀_norm : ‖w₀‖ ^ 2 = lam⁻¹ ^ 2 * ‖v‖ ^ 2 := by
        dsimp only [w₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow]
      have hw₀_inner : ⟪v, w₀⟫ = lam⁻¹ * ‖v‖ ^ 2 := by
        dsimp only [w₀]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hw₀_norm, hw₀_inner]
      field_simp [hlam.ne']
      ring
    simp only [Pi.zero_apply, sub_self, mul_zero, Finset.sum_const_zero, add_zero, zero_mul,
      sub_zero]
    change (∑ i : Fin n, ((r i) ^ (-q) + α i * r i)) +
        (-⟪v, w₀⟫ + (lam / 2) * ‖w₀‖ ^ 2) - lam / 2 ≤
      dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) - ‖v‖ ^ 2 / (2 * lam) - lam / 2 + ε
    rw [hw_term, neg_div]
    linarith
  · by_cases hr : ∀ i : Fin n, 0 < r i
    · rw [dwdLagrangianEReal_eq_coe q C e Z y r hr]
      exact EReal.coe_le_coe_iff.mpr (dual_quad_bound_le_dwdLagrangian hq hr w β ξ hd hlam)
    · push Not at hr
      rw [dwdLagrangianEReal_eq_top q C e Z y r hr]
      exact le_top

/-- Primal infimum of `dwdLagrangianEReal` when `α ∈ F_D`, `η = C e - α`, `λ = 0`, and
`Z α = 0`. -/
theorem iInf_dwdLagrangianEReal_zero_zero {d n : ℕ} {q C : ℝ} (hq : 0 < q)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {y α : Fin n → ℝ}
    (hd : IsDualFeasible C e y α) (hZa : Z *ᵥ α = 0) :
    ⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
        dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α
          (fun i ↦ C * e i - α i) 0 =
      ((dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun ⟨r, w, β, ξ⟩ ↦ ?_)
  · refine ereal_le_coe_of_forall_gt fun ε hε ↦ ?_
    obtain ⟨r, hr_pos, hr_sum⟩ := exists_r_pos_barrier_sum_lt hq hε hd.1
    refine le_trans (iInf_le _ (r, 0, 0, 0)) ?_
    rw [dwdLagrangianEReal_eq_coe q C e Z y r hr_pos 0 0 0 α (fun i ↦ C * e i - α i) 0]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [dwdLagrangian_dual_split]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero,
      inner_zero_right, neg_zero, norm_zero, zero_div]
    linarith
  · by_cases hr : ∀ i : Fin n, 0 < r i
    · rw [dwdLagrangianEReal_eq_coe q C e Z y r hr]
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [dwdLagrangian_dual_split]
      have hZa_vec : (WithLp.toLp 2 (Z *ᵥ α) : EuclideanSpace ℝ (Fin d)) = 0 := by
        ext j; simp [hZa]
      have hyoung : dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) ≤
          ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ scalar_barrier_young_le hq (hr i) (hd.1 i)
      rw [hZa_vec, hd.2.2]
      simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, zero_mul, sub_zero,
        inner_zero_left, neg_zero, zero_div]
      exact hyoung
    · push Not at hr
      rw [dwdLagrangianEReal_eq_top q C e Z y r hr]
      exact le_top

/-- Primal infimum of `dwdLagrangianEReal` equals `⊥` whenever `(λ = 0 ∧ Z α ≠ 0)`, `α ∉ F_D`,
or `η ≠ C e - α` (under `q > 0` and `0 ≤ η`). -/
theorem iInf_dwdLagrangianEReal_bot {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y α η : Fin n → ℝ} {lam : ℝ}
    (hη : ∀ i : Fin n, 0 ≤ η i)
    (hfail : (lam = 0 ∧ Z *ᵥ α ≠ 0) ∨ ¬ IsDualFeasible C e y α ∨
      η ≠ fun i ↦ C * e i - α i) :
    ⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
        dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α η lam = ⊥ := by
  classical
  refine ereal_eq_bot_of_forall_le_coe fun M ↦ ?_
  have hr1_sum : ∑ i : Fin n, ((1 : ℝ) ^ (-q) + α i * 1) = ∑ i : Fin n, ((1 : ℝ) + α i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  have hbot_of_neg_alpha : ∀ i₀ : Fin n, α i₀ < 0 →
      (⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
        dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α η lam) ≤ (M : EReal) := by
    intro i₀ hi₀
    let K₀ : ℝ := (∑ j ∈ Finset.univ.erase i₀, ((1 : ℝ) + α j)) + 1 - lam / 2
    let t : ℝ := max 1 ((M - K₀) / α i₀)
    have ht_ge_one : 1 ≤ t := le_max_left 1 _
    let r : Fin n → ℝ := fun j ↦ if j = i₀ then t else 1
    refine le_trans (iInf_le _ (r, 0, 0, 0)) ?_
    rw [dwdLagrangianEReal_eq_coe q C e Z y r
      (fun j ↦ by dsimp only [r]; split_ifs; exacts [lt_of_lt_of_le zero_lt_one ht_ge_one,
        zero_lt_one]) 0 0 0 α η lam]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [dwdLagrangian_dual_split]
    have hsplit : ∑ i : Fin n, ((r i) ^ (-q) + α i * r i) =
        (t ^ (-q) + α i₀ * t) + ∑ j ∈ Finset.univ.erase i₀, ((1 : ℝ) + α j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      exact congrArg₂ (· + ·) (by simp [r])
        (Finset.sum_congr rfl fun j hj ↦ by simp [r, Finset.ne_of_mem_erase hj])
    have ht_rpow : t ^ (-q) ≤ 1 := by
      calc t ^ (-q) ≤ (1 : ℝ) ^ (-q) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one ht_ge_one (by linarith)
        _ = 1 := Real.one_rpow _
    have hmul : α i₀ * t ≤ M - K₀ := by
      calc α i₀ * t ≤ α i₀ * ((M - K₀) / α i₀) :=
            mul_le_mul_of_nonpos_left (le_max_right 1 _) hi₀.le
        _ = M - K₀ := mul_div_cancel₀ (M - K₀) hi₀.ne
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero,
      inner_zero_right, neg_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    rw [hsplit]; dsimp only [K₀] at hmul; linarith
  have hbot_of_xi_ne : ∀ i₀ : Fin n, C * e i₀ - α i₀ - η i₀ ≠ 0 →
      (⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
        dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α η lam) ≤ (M : EReal) := by
    intro i₀ hb₀
    let K₀ : ℝ := (∑ i : Fin n, ((1 : ℝ) + α i)) - lam / 2
    let ξ : Fin n → ℝ := fun j ↦ if j = i₀ then (M - K₀) / (C * e i₀ - α i₀ - η i₀) else 0
    refine le_trans (iInf_le _ (fun _ ↦ 1, 0, 0, ξ)) ?_
    rw [dwdLagrangianEReal_eq_coe q C e Z y (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0 0 ξ α η lam]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [dwdLagrangian_dual_split]
    have hξ_sum : ∑ i : Fin n, ξ i * (C * e i - α i - η i) = M - K₀ := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ξ i * (C * e i - α i - η i))
        (Finset.mem_univ i₀),
        Finset.sum_eq_zero fun j hj ↦ by simp [ξ, Finset.ne_of_mem_erase hj], add_zero]
      simp [ξ, div_mul_cancel₀ _ hb₀]
    simp only [zero_mul, sub_zero, inner_zero_right, neg_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [hr1_sum, hξ_sum]; dsimp only [K₀]; linarith
  have hbot_of_y_alpha_ne : ∑ i : Fin n, y i * α i ≠ 0 →
      (⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
        dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α η lam) ≤ (M : EReal) := by
    intro hs
    let K₀ : ℝ := (∑ i : Fin n, ((1 : ℝ) + α i)) - lam / 2
    let β : ℝ := -(M - K₀) / ∑ i : Fin n, y i * α i
    refine le_trans (iInf_le _ (fun _ ↦ 1, 0, β, 0)) ?_
    rw [dwdLagrangianEReal_eq_coe q C e Z y (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0 β 0 α η lam]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [dwdLagrangian_dual_split]
    have hβ_eq : -(β * ∑ i : Fin n, y i * α i) = M - K₀ := by
      dsimp only [β]; rw [div_mul_cancel₀ _ hs, neg_neg]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, inner_zero_right,
      neg_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hr1_sum]; dsimp only [K₀] at hβ_eq; linarith
  have hbot_of_lam_zero_Za_ne : lam = 0 → Z *ᵥ α ≠ 0 →
      (⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
        dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α η lam) ≤ (M : EReal) := by
    intro hlam0 hZa
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Z *ᵥ α)
    have hv_sq : 0 < ‖v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hZa (congr_arg WithLp.ofLp h0))
    let K₀ : ℝ := ∑ i : Fin n, ((1 : ℝ) + α i)
    let w : EuclideanSpace ℝ (Fin d) := (-(M - K₀) / ‖v‖ ^ 2) • v
    refine le_trans (iInf_le _ (fun _ ↦ 1, w, 0, 0)) ?_
    rw [dwdLagrangianEReal_eq_coe q C e Z y (fun _ ↦ 1) (fun _ ↦ zero_lt_one) w 0 0 α η lam]
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [dwdLagrangian_dual_split, hlam0]
    have hw_eq : -⟪v, w⟫ = M - K₀ := by
      dsimp only [w]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv_sq.ne', neg_neg]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero, zero_div]
    rw [hr1_sum]; dsimp only [v, K₀] at hw_eq; linarith
  rcases hfail with ⟨hlam0, hZa⟩ | hnot_fd | hη_ne
  · exact hbot_of_lam_zero_Za_ne hlam0 hZa
  · rw [isDualFeasible_def] at hnot_fd
    by_cases h1 : ∀ i : Fin n, 0 ≤ α i
    · by_cases h2 : ∀ i : Fin n, α i ≤ C * e i
      · exact hbot_of_y_alpha_ne fun hsum ↦ hnot_fd ⟨h1, h2, hsum⟩
      · push Not at h2; obtain ⟨i₀, hi₀⟩ := h2
        exact hbot_of_xi_ne i₀ (by linarith [hη i₀])
    · push Not at h1; obtain ⟨i₀, hi₀⟩ := h1
      exact hbot_of_neg_alpha i₀ hi₀
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, η i₀ ≠ C * e i₀ - α i₀ := by
      by_contra! h; exact hη_ne (funext h)
    exact hbot_of_xi_ne i₀ fun h0 ↦ hi₀ (by linarith)

/-- **Proposition 1 minimax derivation on `F_D`**: for `q > 0` and
`α ∈ F_D`, `sup_{λ ≥ 0, η ≥ 0} inf_{r, w, β, ξ} L(r, w, β, ξ; α, η, λ) = -Ψ(α)`. -/
theorem iSup_iInf_dwdLagrangianEReal_eq_dualObj {d n : ℕ} {q C : ℝ} (hq : 0 < q)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {y α : Fin n → ℝ}
    (hd : IsDualFeasible C e y α) :
    ⨆ (lam : {lam : ℝ // 0 ≤ lam}) (η : {η : Fin n → ℝ // ∀ i, 0 ≤ η i}),
        ⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
          dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α η.1 lam.1 =
      ((dualObj q Z α : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun lam ↦ iSup_le fun η ↦ ?_
    by_cases hη : η.1 = fun i ↦ C * e i - α i
    · have hη_nn : ∀ i : Fin n, 0 ≤ C * e i - α i := fun i ↦ sub_nonneg.mpr (hd.2.1 i)
      rw [hη]
      rcases eq_or_lt_of_le lam.2 with hlam0 | hlam_pos
      · by_cases hZa : Z *ᵥ α = 0
        · rw [← hlam0, iInf_dwdLagrangianEReal_zero_zero hq hd hZa]
          refine EReal.coe_le_coe_iff.mpr ?_
          rw [dualObj_def, dualPsi_def]
          have hZa_norm : ‖WithLp.toLp 2 (Z *ᵥ α)‖ = 0 := by
            have h0 : (WithLp.toLp 2 (Z *ᵥ α) : EuclideanSpace ℝ (Fin d)) = 0 := by
              ext j; simp [hZa]
            rw [h0, norm_zero]
          rw [hZa_norm, zero_sub, neg_neg]
        · rw [← hlam0, iInf_dwdLagrangianEReal_bot hq hη_nn (Or.inl ⟨rfl, hZa⟩)]
          exact bot_le
      · rw [iInf_dwdLagrangianEReal_pos hq hd hlam_pos]
        refine EReal.coe_le_coe_iff.mpr ?_
        rw [dualObj_def, dualPsi_def]
        set v := WithLp.toLp 2 (Z *ᵥ α)
        have hsq : 0 ≤ (‖v‖ - lam.1) ^ 2 / (2 * lam.1) := by positivity
        have hid : (‖v‖ - lam.1) ^ 2 / (2 * lam.1) =
            ‖v‖ ^ 2 / (2 * lam.1) + lam.1 / 2 - ‖v‖ := by
          field_simp [hlam_pos.ne']; ring
        linarith
    · rw [iInf_dwdLagrangianEReal_bot hq η.2 (Or.inr (Or.inr hη))]
      exact bot_le
  · let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Z *ᵥ α)
    let lam₀ : {lam : ℝ // 0 ≤ lam} := ⟨‖v‖, norm_nonneg v⟩
    let η₀ : {η : Fin n → ℝ // ∀ i, 0 ≤ η i} :=
      ⟨fun i ↦ C * e i - α i, fun i ↦ sub_nonneg.mpr (hd.2.1 i)⟩
    refine le_iSup_of_le lam₀ (le_iSup_of_le η₀ ?_)
    by_cases hZa : Z *ᵥ α = 0
    · have hv0 : ‖v‖ = 0 := by
        have h0 : v = 0 := by ext j; simp [v, hZa]
        rw [h0, norm_zero]
      change ((dualObj q Z α : ℝ) : EReal) ≤
        ⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
          dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α η₀.1 lam₀.1
      rw [show lam₀.1 = 0 from hv0]; dsimp only [η₀]
      rw [iInf_dwdLagrangianEReal_zero_zero hq hd hZa]
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [dualObj_def, dualPsi_def]
      change -(‖v‖ - dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1))) ≤ _
      rw [hv0]; linarith
    · have hv_pos : 0 < lam₀.1 := norm_pos_iff.mpr fun h0 ↦ hZa (congr_arg WithLp.ofLp h0)
      change ((dualObj q Z α : ℝ) : EReal) ≤
        ⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
          dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α η₀.1 lam₀.1
      dsimp only [η₀]
      rw [iInf_dwdLagrangianEReal_pos hq hd hv_pos]
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [dualObj_def, dualPsi_def]
      have hterm : ‖v‖ ^ 2 / (2 * ‖v‖) + ‖v‖ / 2 = ‖v‖ := by
        field_simp [hv_pos.ne']; ring
      change -(‖v‖ - dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1))) ≤
        dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)) - ‖v‖ ^ 2 / (2 * ‖v‖) - ‖v‖ / 2
      linarith

/-- Off `F_D`, the minimax dual objective evaluates to `⊥`. -/
theorem iSup_iInf_dwdLagrangianEReal_eq_bot_of_not_dualFeasible {d n : ℕ} {q C : ℝ}
    (hq : 0 < q) {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {y α : Fin n → ℝ}
    (hnot : ¬ IsDualFeasible C e y α) :
    ⨆ (lam : {lam : ℝ // 0 ≤ lam}) (η : {η : Fin n → ℝ // ∀ i, 0 ≤ η i}),
        ⨅ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ × (Fin n → ℝ),
          dwdLagrangianEReal q C e Z y p.1 p.2.1 p.2.2.1 p.2.2.2 α η.1 lam.1 = ⊥ := by
  refine eq_bot_iff.mpr (iSup_le fun lam ↦ iSup_le fun η ↦ ?_)
  rw [iInf_dwdLagrangianEReal_bot hq η.2 (Or.inr (Or.inl hnot))]

/-! ### 2. Primal/Dual Attainment, Slater KKT Necessity, and Strong Duality -/

/-- Minimum positive sample weight `e_min = min_{1 ≤ i ≤ n} e_i` for `n > 0`. -/
@[expose] def minWeight {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) : ℝ :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  Finset.univ.inf' Finset.univ_nonempty e

/-- Definitional unfolding of `minWeight`. -/
theorem minWeight_def {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    minWeight hn e =
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      Finset.univ.inf' Finset.univ_nonempty e :=
  rfl

private lemma minWeight_le {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (i : Fin n) :
    minWeight hn e ≤ e i := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.inf'_le e (Finset.mem_univ i)

private lemma minWeight_pos {n : ℕ} (hn : 0 < n) {e : Fin n → ℝ} (he : ∀ i : Fin n, 0 < e i) :
    0 < minWeight hn e := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ he i

/-- Upper bound constant `ϱ = (n + C ∑ᵢ eᵢ) / (C e_min)` for optimal slack variables `ξ*`. -/
@[expose] def dualBoundRho {n : ℕ} (hn : 0 < n) (C : ℝ) (e : Fin n → ℝ) : ℝ :=
  ((n : ℝ) + C * ∑ i : Fin n, e i) / (C * minWeight hn e)

/-- Definitional unfolding of `dualBoundRho`. -/
theorem dualBoundRho_def {n : ℕ} (hn : 0 < n) (C : ℝ) (e : Fin n → ℝ) :
    dualBoundRho hn C e = ((n : ℝ) + C * ∑ i : Fin n, e i) / (C * minWeight hn e) :=
  rfl

/-- Positivity of `dualBoundRho` when `n > 0`, `C > 0`, and `e > 0`. -/
theorem dualBoundRho_pos {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 < C) {e : Fin n → ℝ}
    (he : ∀ i : Fin n, 0 < e i) : 0 < dualBoundRho hn C e := by
  rw [dualBoundRho_def]
  have hsum_nn : 0 ≤ ∑ i : Fin n, e i := Finset.sum_nonneg fun i _ ↦ (he i).le
  exact div_pos (by positivity) (mul_pos hC (minWeight_pos hn he))

/-- Maximum column norm `K = max_{1 ≤ j ≤ n} ‖Z_j‖` for `Z ∈ ℝ^{d × n}` when `n > 0`. -/
@[expose] def dualBoundK {d n : ℕ} (hn : 0 < n) (Z : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin n ↦ ‖WithLp.toLp 2 (fun k : Fin d ↦ Z k j)‖)

/-- Definitional unfolding of `dualBoundK`. -/
theorem dualBoundK_def {d n : ℕ} (hn : 0 < n) (Z : Matrix (Fin d) (Fin n) ℝ) :
    dualBoundK hn Z =
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ ‖WithLp.toLp 2 (fun k : Fin d ↦ Z k j)‖) :=
  rfl

/-- Nonnegativity of `dualBoundK`. -/
theorem dualBoundK_nonneg {d n : ℕ} (hn : 0 < n) (Z : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ dualBoundK hn Z := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨j₀⟩ := ‹Nonempty (Fin n)›
  exact le_trans (norm_nonneg _)
    (Finset.le_sup' (fun j : Fin n ↦ ‖WithLp.toLp 2 (fun k : Fin d ↦ Z k j)‖)
      (Finset.mem_univ j₀))

private lemma abs_Z_mulVec_le_dualBoundK_mul_norm {d n : ℕ} (hn : 0 < n)
    (Z : Matrix (Fin d) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    |(Zᵀ *ᵥ w.ofLp) i| ≤ dualBoundK hn Z * ‖w‖ := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let col : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ Z k i)
  have hinner : (Zᵀ *ᵥ w.ofLp) i = ⟪col, w⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial,
      col]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hcs : |⟪col, w⟫_ℝ| ≤ ‖col‖ * ‖w‖ := abs_real_inner_le_norm col w
  have hcol : ‖col‖ ≤ dualBoundK hn Z :=
    Finset.le_sup' (fun j : Fin n ↦ ‖WithLp.toLp 2 (fun k : Fin d ↦ Z k j)‖)
      (Finset.mem_univ i)
  rw [hinner]
  exact le_trans hcs (mul_le_mul_of_nonneg_right hcol (norm_nonneg w))

/-- Explicit positive dual lower bound `δ = q / (2 K + 2 ϱ)^(q + 1)` from Proposition 2. -/
@[expose] def dualLowerBoundDelta {d n : ℕ} (hn : 0 < n) (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  q / (2 * dualBoundK hn Z + 2 * dualBoundRho hn C e) ^ (q + 1)

/-- Definitional unfolding of `dualLowerBoundDelta`. -/
theorem dualLowerBoundDelta_def {d n : ℕ} (hn : 0 < n) (q C : ℝ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) :
    dualLowerBoundDelta hn q C e Z =
      q / (2 * dualBoundK hn Z + 2 * dualBoundRho hn C e) ^ (q + 1) :=
  rfl

/-- Positivity of `dualLowerBoundDelta` when `n > 0`, `q > 0`, `C > 0`, and `e > 0`. -/
theorem dualLowerBoundDelta_pos {d n : ℕ} (hn : 0 < n) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {e : Fin n → ℝ} (he : ∀ i : Fin n, 0 < e i) (Z : Matrix (Fin d) (Fin n) ℝ) :
    0 < dualLowerBoundDelta hn q C e Z := by
  rw [dualLowerBoundDelta_def]
  have hbase : 0 < 2 * dualBoundK hn Z + 2 * dualBoundRho hn C e := by
    linarith [dualBoundK_nonneg hn Z, dualBoundRho_pos hn hC he]
  exact div_pos hq (Real.rpow_pos_of_pos hbase _)

private lemma continuous_sum_fin {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) continuous_const fun a s has ih ↦ ?_
  simp only [Finset.sum_insert has]
  exact (hf a).add ih

private lemma continuousAt_sum_fin {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} {x : X} (hf : ∀ i : ι, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i : ι, f i y) x := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) continuousAt_const fun a s has ih ↦ ?_
  simp only [Finset.sum_insert has]
  exact (hf a).add ih

/-- **Existence of dual optimal solution**: `Ψ` attains its minimum over the compact nonempty
dual feasible region `F_D`. -/
theorem exists_dual_optimal {d n : ℕ} {q C : ℝ} (hq : 0 < q) (hC : 0 < C) {e : Fin n → ℝ}
    (he : ∀ i : Fin n, 0 < e i) (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    ∃ α : Fin n → ℝ, IsDualFeasible C e y α ∧
      ∀ α' : Fin n → ℝ, IsDualFeasible C e y α' → dualPsi q Z α ≤ dualPsi q Z α' := by
  let FD : Set (Fin n → ℝ) := {α | IsDualFeasible C e y α}
  have hFD_closed : IsClosed FD := by
    have hFD_eq : FD = (⋂ i : Fin n, {α : Fin n → ℝ | 0 ≤ α i}) ∩
        (⋂ i : Fin n, {α : Fin n → ℝ | α i ≤ C * e i}) ∩
        {α : Fin n → ℝ | ∑ i : Fin n, y i * α i = 0} := by
      ext α; simp [FD, isDualFeasible_def, and_assoc]
    rw [hFD_eq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_singleton.preimage
      (continuous_sum_fin fun i ↦ continuous_const.mul (continuous_apply i)))
    · exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
    · exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_apply i)
  have hFD_compact : IsCompact FD :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hFD_closed
      fun α hα i _ ↦ ⟨hα.1 i, hα.2.1 i⟩
  have hFD_ne : FD.Nonempty := ⟨0, fun _ ↦ le_rfl, fun i ↦ mul_nonneg hC.le (he i).le, by simp⟩
  have hPsi_cont : Continuous (dualPsi q Z) := by
    have hZ_lin : (fun α : Fin n → ℝ ↦ WithLp.toLp 2 (Z *ᵥ α)) =
        (LinearMap.mk ⟨fun α ↦ WithLp.toLp 2 (Z *ᵥ α), fun α β ↦ by
          ext k; simp [Matrix.mulVec_add]⟩
          (fun c α ↦ by ext k; simp [Matrix.mulVec_smul]) :
            (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl
    have hZ_cont : Continuous (fun α : Fin n → ℝ ↦ WithLp.toLp 2 (Z *ᵥ α)) := by
      rw [hZ_lin]; exact LinearMap.continuous_of_finiteDimensional _
    have hqp : 0 < q / (q + 1) := div_pos hq (by linarith)
    have hrpow_cont : Continuous (fun t : ℝ ↦ t ^ (q / (q + 1))) :=
      continuous_iff_continuousAt.mpr fun t ↦ Real.continuousAt_rpow_const t _ (Or.inr hqp.le)
    have hsum_cont := continuous_sum_fin fun i : Fin n ↦ hrpow_cont.comp (continuous_apply i)
    change Continuous (fun α : Fin n → ℝ ↦
      ‖WithLp.toLp 2 (Z *ᵥ α)‖ - dualKappa q * ∑ i : Fin n, (α i) ^ (q / (q + 1)))
    exact (continuous_norm.comp hZ_cont).sub (continuous_const.mul hsum_cont)
  obtain ⟨α, hα_mem, hα_min⟩ := hFD_compact.exists_isMinOn hFD_ne hPsi_cont.continuousOn
  exact ⟨α, hα_mem, fun α' hα' ↦ hα_min hα'⟩

/-- **Existence of primal optimal solution**: `Φ` attains its minimum over `F_P` inside a
compact coercive sublevel set when `q > 0`, `C > 0`, `e > 0`, and both classes are nonempty. -/
theorem exists_primal_optimal {d n : ℕ} (hn : 0 < n) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {e y : Fin n → ℝ} (he : ∀ i : Fin n, 0 < e i) (hy : IsBinaryLabels y)
    (hpos : ∃ i : Fin n, y i = 1) (hneg : ∃ j : Fin n, y j = -1)
    (Z : Matrix (Fin d) (Fin n) ℝ) :
    ∃ (r ξ : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ),
      IsPrimalFeasible Z y r ξ w β ∧
      ∀ r' ξ' w' β', IsPrimalFeasible Z y r' ξ' w' β' →
        primalObj q C e r ξ ≤ primalObj q C e r' ξ' := by
  let Mobj : ℝ := primalObj q C e (fun _ ↦ 1) (fun _ ↦ 1)
  have hMobj_eq : Mobj = (n : ℝ) + C * ∑ i : Fin n, e i := by simp [Mobj, primalObj_def]
  have hMobj_ge_one : 1 ≤ Mobj := by
    rw [hMobj_eq]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsum_nn : 0 ≤ C * ∑ i : Fin n, e i :=
      mul_nonneg hC.le (Finset.sum_nonneg fun i _ ↦ (he i).le)
    linarith
  let rMin : ℝ := Mobj ^ (-1 / q)
  have hrMin_pos : 0 < rMin := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hMobj_ge_one) _
  have hrMin_le_one : rMin ≤ 1 := by
    calc rMin ≤ (1 : ℝ) ^ (-1 / q) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one hMobj_ge_one
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hq.le)
      _ = 1 := Real.one_rpow _
  let ϱ : ℝ := dualBoundRho hn C e
  let K : ℝ := dualBoundK hn Z
  have hϱ_ge_one : 1 ≤ ϱ := by
    dsimp only [ϱ]; rw [dualBoundRho_def]
    refine (one_le_div (mul_pos hC (minWeight_pos hn he))).mpr ?_
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
    have hle_sum : minWeight hn e ≤ ∑ i : Fin n, e i :=
      le_trans (minWeight_le hn e i₀)
        (Finset.single_le_sum (fun i _ ↦ (he i).le) (Finset.mem_univ i₀))
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [mul_le_mul_of_nonneg_left hle_sum hC.le]
  have hK_nn : 0 ≤ K := dualBoundK_nonneg hn Z
  let box : Set ((Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc rMin (2 * (K + ϱ))) ×ˢ
      (Set.pi Set.univ fun _ ↦ Set.Icc 0 ϱ) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
      Set.Icc (-(K + ϱ)) (K + ϱ)
  have hbox_compact : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).prod isCompact_Icc))
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p ∈ box | ∀ i : Fin n, (Zᵀ *ᵥ p.2.2.1.ofLp) i + p.2.2.2 * y i + p.2.1 i - p.1 i = 0}
  have hS_closed_eq : IsClosed
      {p : (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ |
        ∀ i : Fin n, (Zᵀ *ᵥ p.2.2.1.ofLp) i + p.2.2.2 * y i + p.2.1 i - p.1 i = 0} := by
    rw [show {p : (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ |
        ∀ i : Fin n, (Zᵀ *ᵥ p.2.2.1.ofLp) i + p.2.2.2 * y i + p.2.1 i - p.1 i = 0} =
        ⋂ i : Fin n, {p | (Zᵀ *ᵥ p.2.2.1.ofLp) i + p.2.2.2 * y i + p.2.1 i - p.1 i = 0} by
      ext p; simp]
    refine isClosed_iInter fun i ↦ isClosed_singleton.preimage ?_
    have hZ_w : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ (Zᵀ *ᵥ w.ofLp) i) := by
      have hlin : (fun w : EuclideanSpace ℝ (Fin d) ↦ (Zᵀ *ᵥ w.ofLp) i) =
          (LinearMap.mk ⟨fun w ↦ (Zᵀ *ᵥ w.ofLp) i, fun u v ↦ by simp [Matrix.mulVec_add]⟩
            (fun c u ↦ by simp [Matrix.mulVec_smul]) :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) := rfl
      rw [hlin]
      exact LinearMap.continuous_of_finiteDimensional _
    let pw : (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ →
        EuclideanSpace ℝ (Fin d) := fun p ↦ p.2.2.1
    let pβ : (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ p.2.2.2
    let pξ : (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ := fun p ↦ p.2.1
    let pr : (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ := fun p ↦ p.1
    have hpw : Continuous pw := continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hpβ : Continuous pβ := continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hpξ : Continuous pξ := continuous_fst.comp continuous_snd
    have hpr : Continuous pr := continuous_fst
    exact (((hZ_w.comp hpw).add (hpβ.mul continuous_const)).add
      ((continuous_apply i).comp hpξ)).sub ((continuous_apply i).comp hpr)
  have hS_compact : IsCompact S := hbox_compact.inter_right hS_closed_eq
  have h1_mem : ((fun _ ↦ 1, fun _ ↦ 1, 0, 0) :
      (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ) ∈ S :=
    ⟨⟨fun _ _ ↦ ⟨hrMin_le_one, by linarith⟩, fun _ _ ↦ ⟨zero_le_one, hϱ_ge_one⟩,
      by simp, ⟨by linarith, by linarith⟩⟩, fun i ↦ by simp⟩
  have hobj_cont : ContinuousOn
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ ↦
        primalObj q C e p.1 p.2.1) S := fun p hp ↦ by
    have hr_pos : ∀ i : Fin n, 0 < p.1 i := fun i ↦
      lt_of_lt_of_le hrMin_pos (hp.1.1 i (Set.mem_univ i)).1
    have hr_coord : ∀ i : Fin n,
        ContinuousAt (fun p' : (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ ↦
          (p'.1 i) ^ (-q)) p := fun i ↦
      (Real.continuousAt_rpow_const (p.1 i) (-q) (Or.inl (hr_pos i).ne')).comp_of_eq
        ((continuous_apply i).comp continuous_fst).continuousAt rfl
    have hξ_coord : ∀ i : Fin n,
        ContinuousAt (fun p' : (Fin n → ℝ) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) × ℝ ↦
          e i * p'.2.1 i) p := fun i ↦
      continuousAt_const.mul
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt
    exact ((continuousAt_sum_fin hr_coord).add
      (continuousAt_const.mul (continuousAt_sum_fin hξ_coord))).continuousWithinAt
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ := hS_compact.exists_isMinOn ⟨_, h1_mem⟩ hobj_cont
  have hpStar_feas : IsPrimalFeasible Z y pStar.1 pStar.2.1 pStar.2.2.1 pStar.2.2.2 :=
    ⟨hpStar_mem.2, by simpa [Metric.mem_closedBall, dist_zero_right] using hpStar_mem.1.2.2.1,
      fun i ↦ (hpStar_mem.1.2.1 i (Set.mem_univ i)).1,
      fun i ↦ lt_of_lt_of_le hrMin_pos (hpStar_mem.1.1 i (Set.mem_univ i)).1⟩
  refine ⟨pStar.1, pStar.2.1, pStar.2.2.1, pStar.2.2.2, hpStar_feas, fun r' ξ' w' β' hp' ↦ ?_⟩
  by_cases hle : primalObj q C e r' ξ' ≤ Mobj
  · obtain ⟨hfeas', hw', hξ', hr'⟩ := hp'
    have hsub_r : ∀ i : Fin n, rMin ≤ r' i := fun i ↦ by
      have hr_pow_pos : 0 < (r' i) ^ (-q) := Real.rpow_pos_of_pos (hr' i) _
      have hr_pow_le : (r' i) ^ (-q) ≤ Mobj := by
        have h1 : (r' i) ^ (-q) ≤ ∑ j : Fin n, (r' j) ^ (-q) :=
          Finset.single_le_sum (fun j _ ↦ (Real.rpow_pos_of_pos (hr' j) _).le)
            (Finset.mem_univ i)
        have h2 : 0 ≤ C * ∑ j : Fin n, e j * ξ' j :=
          mul_nonneg hC.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (he j).le (hξ' j))
        rw [primalObj_def] at hle; linarith
      calc rMin = Mobj ^ (-1 / q) := rfl
        _ ≤ ((r' i) ^ (-q)) ^ (-1 / q) := Real.rpow_le_rpow_of_nonpos hr_pow_pos hr_pow_le
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hq.le)
        _ = r' i := by
            rw [← Real.rpow_mul (hr' i).le, show (-q) * (-1 / q) = 1 by field_simp [hq.ne'],
              Real.rpow_one]
    have hsub_ξ : ∀ i : Fin n, ξ' i ≤ ϱ := fun i ↦ by
      have hCe_le : C * minWeight hn e * ξ' i ≤ Mobj := by
        have hcm : C * minWeight hn e ≤ C * e i :=
          mul_le_mul_of_nonneg_left (minWeight_le hn e i) hC.le
        have hmul : C * minWeight hn e * ξ' i ≤ C * (e i * ξ' i) := by nlinarith [hξ' i]
        have h2 : e i * ξ' i ≤ ∑ j : Fin n, e j * ξ' j :=
          Finset.single_le_sum (fun j _ ↦ mul_nonneg (he j).le (hξ' j)) (Finset.mem_univ i)
        have h3 : 0 ≤ ∑ j : Fin n, (r' j) ^ (-q) :=
          Finset.sum_nonneg fun j _ ↦ (Real.rpow_pos_of_pos (hr' j) _).le
        rw [primalObj_def] at hle; nlinarith [hC.le]
      have hden : 0 < C * minWeight hn e := mul_pos hC (minWeight_pos hn he)
      calc ξ' i = (C * minWeight hn e * ξ' i) / (C * minWeight hn e) :=
            (mul_div_cancel_left₀ _ hden.ne').symm
        _ ≤ Mobj / (C * minWeight hn e) := div_le_div_of_nonneg_right hCe_le hden.le
        _ = ϱ := by rw [hMobj_eq]; rfl
    have hZw : ∀ i : Fin n, |(Zᵀ *ᵥ w'.ofLp) i| ≤ K := fun i ↦
      le_trans (abs_Z_mulVec_le_dualBoundK_mul_norm hn Z w' i) (mul_le_of_le_one_right hK_nn hw')
    have hsub_β : |β'| ≤ K + ϱ := by
      rcases lt_trichotomy β' 0 with hβ_neg | rfl | hβ_pos
      · obtain ⟨i, hi⟩ := hpos
        have hri := hfeas' i; rw [hi, mul_one] at hri
        have h1 : (Zᵀ *ᵥ w'.ofLp) i ≤ K := le_trans (le_abs_self _) (hZw i)
        rw [abs_of_neg hβ_neg]; linarith [hr' i, hsub_ξ i]
      · rw [abs_zero]; linarith
      · obtain ⟨j, hj⟩ := hneg
        have hrj := hfeas' j; rw [hj, mul_neg_one] at hrj
        have h1 : (Zᵀ *ᵥ w'.ofLp) j ≤ K := le_trans (le_abs_self _) (hZw j)
        rw [abs_of_pos hβ_pos]; linarith [hr' j, hsub_ξ j]
    have hsub_r_upper : ∀ i : Fin n, r' i ≤ 2 * (K + ϱ) := fun i ↦ by
      have hri := hfeas' i
      have h1 : (Zᵀ *ᵥ w'.ofLp) i ≤ K := le_trans (le_abs_self _) (hZw i)
      have h2 : β' * y i ≤ K + ϱ := by
        calc β' * y i ≤ |β' * y i| := le_abs_self _
          _ = |β'| * |y i| := abs_mul β' (y i)
          _ = |β'| := by rw [hy.abs_eq_one i, mul_one]
          _ ≤ K + ϱ := hsub_β
      linarith [hsub_ξ i]
    have hw'_mem : w' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw'
    have hp'_mem : (r', ξ', w', β') ∈ S :=
      ⟨⟨fun i _ ↦ ⟨hsub_r i, hsub_r_upper i⟩, fun i _ ↦ ⟨hξ' i, hsub_ξ i⟩, hw'_mem,
        abs_le.mp hsub_β⟩, hfeas'⟩
    exact hpStar_min hp'_mem
  · exact le_trans (hpStar_min h1_mem) (not_le.mp hle).le

private abbrev DwdSpace (d n : ℕ) :=
  EuclideanSpace ℝ (Fin n ⊕ Fin n ⊕ Fin d ⊕ Unit)

private def dwdBasis {d n : ℕ} (k : Fin n ⊕ Fin n ⊕ Fin d ⊕ Unit) : DwdSpace d n :=
  WithLp.toLp 2 (Pi.single k (1 : ℝ))

private def rOf {d n : ℕ} (x : DwdSpace d n) : Fin n → ℝ := fun i ↦ x.ofLp (Sum.inl i)

private def xiOf {d n : ℕ} (x : DwdSpace d n) : Fin n → ℝ :=
  fun i ↦ x.ofLp (Sum.inr (Sum.inl i))

private def wOf {d n : ℕ} (x : DwdSpace d n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ x.ofLp (Sum.inr (Sum.inr (Sum.inl j))))

private def betaOf {d n : ℕ} (x : DwdSpace d n) : ℝ :=
  x.ofLp (Sum.inr (Sum.inr (Sum.inr ())))

private def packPoint {d n : ℕ} (r ξ : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    DwdSpace d n :=
  WithLp.toLp 2 (Sum.elim r (Sum.elim ξ (Sum.elim w.ofLp (fun _ ↦ β))))

private lemma inner_dwdBasis {d n : ℕ} (k : Fin n ⊕ Fin n ⊕ Fin d ⊕ Unit) (v : DwdSpace d n) :
    ⟪dwdBasis k, v⟫_ℝ = v.ofLp k := by
  classical
  rw [PiLp.inner_apply]
  simp [dwdBasis]

private lemma dwdBasis_ofLp {d n : ℕ} (k j : Fin n ⊕ Fin n ⊕ Fin d ⊕ Unit) :
    (dwdBasis (d := d) (n := n) k).ofLp j = if j = k then 1 else 0 := by
  classical
  simp [dwdBasis]

private lemma hasFDerivAt_coordE {d n : ℕ} (k : Fin n ⊕ Fin n ⊕ Fin d ⊕ Unit)
    (x : DwdSpace d n) :
    HasFDerivAt (fun y : DwdSpace d n ↦ y.ofLp k)
      (InnerProductSpace.toDual ℝ (DwdSpace d n) (dwdBasis k)) x := by
  have hfun : (fun y : DwdSpace d n ↦ y.ofLp k) =
      InnerProductSpace.toDual ℝ (DwdSpace d n) (dwdBasis k) := by
    ext y; rw [InnerProductSpace.toDual_apply_apply, inner_dwdBasis]
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (DwdSpace d n) (dwdBasis k)).hasFDerivAt

private lemma norm_sq_wOf_eq {d n : ℕ} (x : DwdSpace d n) :
    ‖wOf x‖ ^ 2 = ∑ j : Fin d, (x.ofLp (Sum.inr (Sum.inr (Sum.inl j)))) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, wOf, sq]

private lemma convexOn_rpow_neg {q : ℝ} (hq : 0 < q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (-q)) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
  · exact fun t ht ↦ (Real.continuousAt_rpow_const t (-q) (Or.inl (ne_of_gt ht))).continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    have hev : deriv (fun s : ℝ ↦ s ^ (-q)) =ᶠ[𝓝 t] fun s : ℝ ↦ (-q) * s ^ (-q - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs))).deriv
    have hd : HasDerivAt (fun s : ℝ ↦ (-q) * s ^ (-q - 1))
        ((-q) * ((-q - 1) * t ^ (-q - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).const_mul (-q)
    exact (hd.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    have hev : deriv (fun s : ℝ ↦ s ^ (-q)) =ᶠ[𝓝 t] fun s : ℝ ↦ (-q) * s ^ (-q - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs))).deriv
    have hd : HasDerivAt (fun s : ℝ ↦ (-q) * s ^ (-q - 1))
        ((-q) * ((-q - 1) * t ^ (-q - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).const_mul (-q)
    change 0 ≤ deriv (deriv (fun s : ℝ ↦ s ^ (-q))) t
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hpow : 0 < t ^ (-q - 1 - 1) := Real.rpow_pos_of_pos ht _
    have hcoeff : 0 < (-q) * (-q - 1) := by nlinarith
    nlinarith

/-- **Slater KKT necessity**: any global primal minimizer of Eq. (4) with `q > 0`
admits dual variables `α` satisfying `IsDwdKKT q C e Z y r w β ξ α` (via
`Optimization.exists_isStdKKT_of_isOpen_of_isMinOn_of_hasStdSlater`). -/
theorem exists_isDwdKKT_of_primal_optimal {d n : ℕ} {q C : ℝ} (hq : 0 < q)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {y r ξ : Fin n → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hp : IsPrimalFeasible Z y r ξ w β)
    (hp_opt : ∀ r' ξ' w' β', IsPrimalFeasible Z y r' ξ' w' β' →
      primalObj q C e r ξ ≤ primalObj q C e r' ξ') :
    ∃ α : Fin n → ℝ, IsDwdKKT q C e Z y r w β ξ α := by
  classical
  let D : Set (DwdSpace d n) := {x | ∀ i : Fin n, 0 < rOf x i}
  let f : DwdSpace d n → ℝ := fun x ↦ primalObj q C e (rOf x) (xiOf x)
  let g : Fin n ⊕ Unit → DwdSpace d n → ℝ := fun ι x ↦
    match ι with
    | Sum.inl i => -xiOf x i
    | Sum.inr () => (1 / 2 : ℝ) * (‖wOf x‖ ^ 2 - 1)
  let A_lin : DwdSpace d n →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦
        (Zᵀ *ᵥ (wOf x).ofLp) i + betaOf x * y i + xiOf x i - rOf x i)
      map_add' := fun x₁ x₂ ↦ by
        ext i
        simp only [PiLp.add_apply, rOf, xiOf, wOf, betaOf, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, rOf, xiOf, wOf, betaOf,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_left_comm, ← Finset.mul_sum]
        ring }
  let A : DwdSpace d n →L[ℝ] EuclideanSpace ℝ (Fin n) := A_lin.toContinuousLinearMap
  have hD_open : IsOpen D := by
    have hD_eq : D = ⋂ i : Fin n, (InnerProductSpace.toDual ℝ (DwdSpace d n)
        (dwdBasis (Sum.inl i))) ⁻¹' Set.Ioi 0 := by
      ext x
      simp [D, rOf, InnerProductSpace.toDual_apply_apply, inner_dwdBasis]
    rw [hD_eq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (ContinuousLinearMap.continuous _)
  have hD_conv : Convex ℝ D := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab i
    simp only [rOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_mul, zero_add, one_mul]; exact hx₂ i
    · have h1 : 0 < a * x₁.ofLp (Sum.inl i) := mul_pos ha_pos (hx₁ i)
      have h2 : 0 ≤ b * x₂.ofLp (Sum.inl i) := mul_nonneg hb (hx₂ i).le
      linarith
  have hrpow_conv := convexOn_rpow_neg hq
  have hf_conv : ConvexOn ℝ D f := by
    refine ⟨hD_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    simp only [f, primalObj_def, smul_eq_mul]
    have hbar_le : ∑ i : Fin n, (rOf (a • x₁ + b • x₂) i) ^ (-q) ≤
        a * ∑ i : Fin n, (rOf x₁ i) ^ (-q) + b * ∑ i : Fin n, (rOf x₂ i) ^ (-q) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [rOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        hrpow_conv.2 (hx₁ i) (hx₂ i) ha hb hab
    have hlin_eq : C * ∑ i : Fin n, e i * xiOf (a • x₁ + b • x₂) i =
        a * (C * ∑ i : Fin n, e i * xiOf x₁ i) + b * (C * ∑ i : Fin n, e i * xiOf x₂ i) := by
      simp only [xiOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, mul_left_comm,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hg_conv : ∀ ι : Fin n ⊕ Unit, ConvexOn ℝ D (g ι) := fun ι ↦ by
    cases ι with
    | inl i =>
        refine ⟨hD_conv, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
        simp only [g, xiOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    | inr u =>
        cases u
        refine ⟨hD_conv, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
        simp only [g, smul_eq_mul]
        have hw_comb : wOf (a • x₁ + b • x₂) = a • wOf x₁ + b • wOf x₂ := by
          ext j; simp [wOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hw_comb]
        have hid : a * ‖wOf x₁‖ ^ 2 + b * ‖wOf x₂‖ ^ 2 - ‖a • wOf x₁ + b • wOf x₂‖ ^ 2 =
            a * b * ‖wOf x₁ - wOf x₂‖ ^ 2 := by
          rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left,
            real_inner_smul_right]
          have hb_eq : b = 1 - a := by linarith
          subst hb_eq; ring
        have hnn : 0 ≤ a * b * ‖wOf x₁ - wOf x₂‖ ^ 2 :=
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        nlinarith [hab]
  let xStar : DwdSpace d n := packPoint r ξ w β
  have hr_xStar : rOf xStar = r := by ext i; simp [rOf, xStar, packPoint]
  have hξ_xStar : xiOf xStar = ξ := by ext i; simp [xiOf, xStar, packPoint]
  have hw_xStar : wOf xStar = w := by ext j; simp [wOf, xStar, packPoint]
  have hβ_xStar : betaOf xStar = β := by simp [betaOf, xStar, packPoint]
  have hx_mem : xStar ∈ D := fun i ↦ by rw [hr_xStar]; exact hp.2.2.2 i
  let Gf : DwdSpace d n :=
    (∑ i : Fin n, ((-q) * (r i) ^ (-q - 1)) • dwdBasis (Sum.inl i)) +
      ∑ i : Fin n, (C * e i) • dwdBasis (Sum.inr (Sum.inl i))
  have hf_grad : HasGradientAt f Gf xStar := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf_eq : f = fun x ↦ (∑ i : Fin n, (x.ofLp (Sum.inl i)) ^ (-q)) +
        ∑ i : Fin n, (C * e i) * x.ofLp (Sum.inr (Sum.inl i)) := by
      ext x; simp only [f, primalObj_def, rOf, xiOf, Finset.mul_sum, mul_assoc]
    rw [hf_eq]
    have h1 : ∀ i : Fin n,
        HasFDerivAt (fun x : DwdSpace d n ↦ (x.ofLp (Sum.inl i)) ^ (-q))
          (InnerProductSpace.toDual ℝ (DwdSpace d n)
            (((-q) * (r i) ^ (-q - 1)) • dwdBasis (Sum.inl i))) xStar := fun i ↦ by
      have hrp : HasDerivAt (fun t : ℝ ↦ t ^ (-q)) ((-q) * (r i) ^ (-q - 1))
          (xStar.ofLp (Sum.inl i)) := by
        rw [show xStar.ofLp (Sum.inl i) = r i from congr_fun hr_xStar i]
        exact Real.hasDerivAt_rpow_const (Or.inl (hp.2.2.2 i).ne')
      rw [map_smul]
      exact hrp.comp_hasFDerivAt xStar (hasFDerivAt_coordE (d := d) (n := n) (Sum.inl i) xStar)
    have h2 : ∀ i : Fin n,
        HasFDerivAt (fun x : DwdSpace d n ↦ (C * e i) * x.ofLp (Sum.inr (Sum.inl i)))
          (InnerProductSpace.toDual ℝ (DwdSpace d n)
            ((C * e i) • dwdBasis (Sum.inr (Sum.inl i)))) xStar := fun i ↦ by
      rw [map_smul]
      exact (hasFDerivAt_coordE (d := d) (n := n) (Sum.inr (Sum.inl i)) xStar).const_mul _
    rw [show InnerProductSpace.toDual ℝ (DwdSpace d n) Gf =
        (∑ i : Fin n, InnerProductSpace.toDual ℝ (DwdSpace d n)
          (((-q) * (r i) ^ (-q - 1)) • dwdBasis (Sum.inl i))) +
        ∑ i : Fin n, InnerProductSpace.toDual ℝ (DwdSpace d n)
          ((C * e i) • dwdBasis (Sum.inr (Sum.inl i))) by simp [Gf, map_add, map_sum]]
    exact (HasFDerivAt.fun_sum fun i _ ↦ h1 i).fun_add (HasFDerivAt.fun_sum fun i _ ↦ h2 i)
  let Gg : Fin n ⊕ Unit → DwdSpace d n := fun ι ↦
    match ι with
    | Sum.inl i => -dwdBasis (Sum.inr (Sum.inl i))
    | Sum.inr () => ∑ j : Fin d, w.ofLp j • dwdBasis (Sum.inr (Sum.inr (Sum.inl j)))
  have hg_grad : ∀ ι : Fin n ⊕ Unit, HasGradientAt (g ι) (Gg ι) xStar := fun ι ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    cases ι with
    | inl i =>
        simp only [g, xiOf, Gg, map_neg]
        exact (hasFDerivAt_coordE (d := d) (n := n) (Sum.inr (Sum.inl i)) xStar).fun_neg
    | inr u =>
        cases u
        have hg_eq : g (Sum.inr ()) = fun x : DwdSpace d n ↦
            (1 / 2 : ℝ) * ((∑ j : Fin d, (x.ofLp (Sum.inr (Sum.inr (Sum.inl j)))) ^ 2) - 1) := by
          ext x; simp only [g, norm_sq_wOf_eq]
        rw [hg_eq]
        have hterm : ∀ j : Fin d,
            HasFDerivAt (fun x : DwdSpace d n ↦ (x.ofLp (Sum.inr (Sum.inr (Sum.inl j)))) ^ 2)
              (InnerProductSpace.toDual ℝ (DwdSpace d n)
                ((2 * w.ofLp j) • dwdBasis (Sum.inr (Sum.inr (Sum.inl j))))) xStar := fun j ↦ by
          have hpow := (hasFDerivAt_coordE (d := d) (n := n)
            (Sum.inr (Sum.inr (Sum.inl j))) xStar).pow 2
          rw [show xStar.ofLp (Sum.inr (Sum.inr (Sum.inl j))) = w.ofLp j by
            simp [xStar, packPoint]] at hpow
          convert hpow using 1
          ext v; simp [map_smul, pow_one, mul_assoc]
        convert ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).sub_const 1).const_mul
          (1 / 2 : ℝ) using 1
        simp only [Gg, map_sum, map_smul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; ring
  have hf_diff : DifferentiableAt ℝ f xStar := hf_grad.hasFDerivAt.differentiableAt
  have hg_diff : ∀ ι : Fin n ⊕ Unit, DifferentiableAt ℝ (g ι) xStar := fun ι ↦
    (hg_grad ι).hasFDerivAt.differentiableAt
  have hSlater : Optimization.HasStdSlater D g A 0 := by
    let xSl : DwdSpace d n := packPoint (fun _ ↦ 1) (fun _ ↦ 1) 0 0
    have hr1 : rOf xSl = fun _ ↦ 1 := by ext i; simp [rOf, xSl, packPoint]
    have hξ1 : xiOf xSl = fun _ ↦ 1 := by ext i; simp [xiOf, xSl, packPoint]
    have hw0 : wOf xSl = 0 := by ext j; simp [wOf, xSl, packPoint]
    have hβ0 : betaOf xSl = 0 := by simp [betaOf, xSl, packPoint]
    refine ⟨xSl, fun i ↦ by rw [hr1]; exact zero_lt_one, fun ι ↦ ?_, ?_⟩
    · cases ι with
      | inl i => simp [g, hξ1]
      | inr u => cases u; simp [g, hw0]
    · ext i; simp [A, A_lin, hr1, hξ1, hw0, hβ0]
  have hx_feas : Optimization.IsStdConvexFeasible D g A 0 xStar := by
    refine ⟨hx_mem, fun ι ↦ ?_, ?_⟩
    · cases ι with
      | inl i => simp only [g, hξ_xStar, Left.neg_nonpos_iff]; exact hp.2.2.1 i
      | inr u =>
          cases u; simp only [g, hw_xStar]
          have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [hp.2.1, norm_nonneg w]
          linarith
    · ext i
      simp only [PiLp.zero_apply, sub_zero]
      change (Zᵀ *ᵥ (wOf xStar).ofLp) i + betaOf xStar * y i + xiOf xStar i - rOf xStar i = 0
      rw [hw_xStar, hβ_xStar, hξ_xStar, hr_xStar]; exact hp.1 i
  have hmin : IsMinOn f (Optimization.stdConvexFeasibleSet D g A 0) xStar := by
    intro x' hx'
    rw [Optimization.mem_stdConvexFeasibleSet_iff, Optimization.isStdConvexFeasible_iff] at hx'
    obtain ⟨hx'D, hx'g, hx'A⟩ := hx'
    have hw' : ‖wOf x'‖ ≤ 1 := by
      have hsq : ‖wOf x'‖ ^ 2 ≤ 1 := by
        have hg_w := hx'g (Sum.inr ()); simp only [g] at hg_w; linarith
      nlinarith [norm_nonneg (wOf x')]
    have hfeas' : IsPrimalFeasible Z y (rOf x') (xiOf x') (wOf x') (betaOf x') := by
      refine ⟨fun i ↦ ?_, hw', fun i ↦ ?_, hx'D⟩
      · simpa [A, A_lin] using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hx'A
      · have hg_i := hx'g (Sum.inl i); simp only [g, Left.neg_nonpos_iff] at hg_i; exact hg_i
    change f xStar ≤ f x'
    simp only [f, hr_xStar, hξ_xStar]
    exact hp_opt (rOf x') (xiOf x') (wOf x') (betaOf x') hfeas'
  obtain ⟨lam, ν, hkkt_std⟩ := Optimization.exists_isStdKKT_of_isOpen_of_isMinOn_of_hasStdSlater
    hD_open hf_conv hg_conv hf_diff hg_diff hSlater hx_feas hmin
  let α : Fin n → ℝ := fun i ↦ -ν.ofLp i
  have hstat := hkkt_std.stationarity
  rw [hf_grad.gradient] at hstat
  simp_rw [fun ι ↦ (hg_grad ι).gradient] at hstat
  have hstat_eval : ∀ k : Fin n ⊕ Fin n ⊕ Fin d ⊕ Unit,
      ⟪dwdBasis k, Gf⟫_ℝ + (∑ ι : Fin n ⊕ Unit, lam ι * ⟪dwdBasis k, Gg ι⟫_ℝ) +
        ⟪A (dwdBasis k), ν⟫_ℝ = 0 := fun k ↦ by
    have h0 := congr_arg (fun v : DwdSpace d n ↦ ⟪dwdBasis k, v⟫_ℝ) hstat
    rw [inner_zero_right, inner_add_right, inner_add_right, inner_sum,
      ContinuousLinearMap.adjoint_inner_right] at h0
    simp_rw [real_inner_smul_right] at h0
    exact h0
  have hGf_eval : ∀ k : Fin n ⊕ Fin n ⊕ Fin d ⊕ Unit,
      ⟪dwdBasis k, Gf⟫_ℝ =
        (∑ i : Fin n, ((-q) * (r i) ^ (-q - 1)) * (if k = Sum.inl i then 1 else 0)) +
          ∑ i : Fin n, (C * e i) * (if k = Sum.inr (Sum.inl i) then 1 else 0) := fun k ↦ by
    dsimp only [Gf]
    rw [inner_add_right, inner_sum, inner_sum]
    simp_rw [real_inner_smul_right, inner_dwdBasis, dwdBasis_ofLp]
  have hA_coord_inl : ∀ i₀ i : Fin n,
      (A (dwdBasis (d := d) (n := n) (Sum.inl i₀))).ofLp i = if i = i₀ then -1 else 0 :=
    fun i₀ i ↦ by
      by_cases hi : i = i₀ <;>
        simp [A, A_lin, rOf, xiOf, wOf, betaOf, dwdBasis_ofLp, Matrix.mulVec, dotProduct, hi]
  have hA_coord_inr_inl : ∀ i₀ i : Fin n,
      (A (dwdBasis (d := d) (n := n) (Sum.inr (Sum.inl i₀)))).ofLp i =
        if i = i₀ then 1 else 0 := fun i₀ i ↦ by
      by_cases hi : i = i₀ <;>
        simp [A, A_lin, rOf, xiOf, wOf, betaOf, dwdBasis_ofLp, Matrix.mulVec, dotProduct, hi]
  have hgrad_r : ∀ i₀ : Fin n, α i₀ = q / (r i₀) ^ (q + 1) := fun i₀ ↦ by
    have h := hstat_eval (Sum.inl i₀)
    have hGf : ⟪dwdBasis (Sum.inl i₀), Gf⟫_ℝ = (-q) * (r i₀) ^ (-q - 1) := by
      rw [hGf_eval]; simp
    have hGg : ∑ ι : Fin n ⊕ Unit, lam ι * ⟪dwdBasis (Sum.inl i₀), Gg ι⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun ι _ ↦ ?_
      cases ι with
      | inl i => simp [Gg, inner_neg_right, inner_dwdBasis, dwdBasis_ofLp]
      | inr u => cases u; simp [Gg, inner_sum, real_inner_smul_right, inner_dwdBasis, dwdBasis_ofLp]
    have hA : ⟪A (dwdBasis (Sum.inl i₀)), ν⟫_ℝ = α i₀ := by
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, hA_coord_inl, mul_ite, mul_neg_one, mul_zero]
      simp [α]
    rw [hGf, hGg, hA, add_zero] at h
    rw [show -q - 1 = -(q + 1) by ring, Real.rpow_neg (hp.2.2.2 i₀).le] at h
    linarith [show (-q) * ((r i₀) ^ (q + 1))⁻¹ = -(q / (r i₀) ^ (q + 1)) by ring]
  have hxi_stat : ∀ i₀ : Fin n, C * e i₀ - lam (Sum.inl i₀) - α i₀ = 0 := fun i₀ ↦ by
    have h := hstat_eval (Sum.inr (Sum.inl i₀))
    have hGf : ⟪dwdBasis (Sum.inr (Sum.inl i₀)), Gf⟫_ℝ = C * e i₀ := by rw [hGf_eval]; simp
    have hGg : ∑ ι : Fin n ⊕ Unit, lam ι * ⟪dwdBasis (Sum.inr (Sum.inl i₀)), Gg ι⟫_ℝ =
        -lam (Sum.inl i₀) := by
      rw [Fintype.sum_sum_type]
      simp [Gg, inner_neg_right, inner_sum, real_inner_smul_right, inner_dwdBasis, dwdBasis_ofLp]
    have hA : ⟪A (dwdBasis (Sum.inr (Sum.inl i₀))), ν⟫_ℝ = -α i₀ := by
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, hA_coord_inr_inl, mul_ite, mul_one, mul_zero]
      simp [α]
    rw [hGf, hGg, hA] at h
    linarith
  have hcompl_xi : ∑ i : Fin n, (C * e i - α i) * ξ i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcs := hkkt_std.compl_slackness (Sum.inl i)
    simp only [g, hξ_xStar] at hcs
    rw [show C * e i - α i = lam (Sum.inl i) by linarith [hxi_stat i]]
    linarith
  have hy_alpha : ∑ i : Fin n, y i * α i = 0 := by
    have h := hstat_eval (Sum.inr (Sum.inr (Sum.inr ())))
    have hGf : ⟪dwdBasis (Sum.inr (Sum.inr (Sum.inr ()))), Gf⟫_ℝ = 0 := by
      rw [hGf_eval]; simp
    have hGg : ∑ ι : Fin n ⊕ Unit,
        lam ι * ⟪dwdBasis (Sum.inr (Sum.inr (Sum.inr ()))), Gg ι⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun ι _ ↦ ?_
      cases ι with
      | inl i => simp [Gg, inner_neg_right, inner_dwdBasis, dwdBasis_ofLp]
      | inr u => cases u; simp [Gg, inner_sum, real_inner_smul_right, inner_dwdBasis, dwdBasis_ofLp]
    have hA : ⟪A (dwdBasis (Sum.inr (Sum.inr (Sum.inr ())))), ν⟫_ℝ = -∑ i : Fin n, y i * α i := by
      rw [PiLp.inner_apply]
      have hcoord : ∀ i : Fin n,
          (A (dwdBasis (d := d) (n := n) (Sum.inr (Sum.inr (Sum.inr ()))))).ofLp i = y i :=
        fun i ↦ by simp [A, A_lin, rOf, xiOf, wOf, betaOf, dwdBasis_ofLp, Matrix.mulVec, dotProduct]
      simp_rw [RCLike.inner_apply, conj_trivial, hcoord, mul_comm (ν.ofLp _)]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [α]
    rw [hGf, hGg, hA] at h
    linarith
  have hw_stat : lam (Sum.inr ()) • w = WithLp.toLp 2 (Z *ᵥ α) := by
    ext j₀
    have h := hstat_eval (Sum.inr (Sum.inr (Sum.inl j₀)))
    have hGf : ⟪dwdBasis (Sum.inr (Sum.inr (Sum.inl j₀))), Gf⟫_ℝ = 0 := by
      rw [hGf_eval]; simp
    have hGg : ∑ ι : Fin n ⊕ Unit,
        lam ι * ⟪dwdBasis (Sum.inr (Sum.inr (Sum.inl j₀))), Gg ι⟫_ℝ =
        lam (Sum.inr ()) * w.ofLp j₀ := by
      rw [Fintype.sum_sum_type]
      simp [Gg, inner_neg_right, inner_sum, real_inner_smul_right, inner_dwdBasis, dwdBasis_ofLp]
    have hA : ⟪A (dwdBasis (Sum.inr (Sum.inr (Sum.inl j₀)))), ν⟫_ℝ = -(Z *ᵥ α) j₀ := by
      rw [PiLp.inner_apply]
      have hcoord : ∀ i : Fin n,
          (A (dwdBasis (d := d) (n := n) (Sum.inr (Sum.inr (Sum.inl j₀))))).ofLp i =
            Z j₀ i := fun i ↦ by
        simp [A, A_lin, rOf, xiOf, wOf, betaOf, dwdBasis_ofLp, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, hcoord, mul_comm (ν.ofLp _), Matrix.mulVec,
        dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [α]
    rw [hGf, hGg, hA, zero_add] at h
    simp only [PiLp.smul_apply, smul_eq_mul]
    linarith
  refine ⟨α, hp.1, hy_alpha, hp.2.2.2, fun i ↦ by
      rw [hgrad_r i]; exact div_pos hq (Real.rpow_pos_of_pos (hp.2.2.2 i) _),
    fun i ↦ by linarith [hkkt_std.lam_nonneg (Sum.inl i), hxi_stat i],
    hp.2.2.1, hcompl_xi, hgrad_r, ?_⟩
  by_cases hZa : Z *ᵥ α = 0
  · exact Or.inr ⟨hZa, by nlinarith [hp.2.1, norm_nonneg w]⟩
  · refine Or.inl ⟨hZa, ?_⟩
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Z *ᵥ α)
    have hv_ne : v ≠ 0 := fun h0 ↦ hZa (congr_arg WithLp.ofLp h0)
    have hμ_nn : 0 ≤ lam (Sum.inr ()) := hkkt_std.lam_nonneg (Sum.inr ())
    have hμ_ne : lam (Sum.inr ()) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hw_stat; exact hv_ne hw_stat.symm
    have hcs_w := hkkt_std.compl_slackness (Sum.inr ())
    simp only [g, hw_xStar] at hcs_w
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rcases mul_eq_zero.mp hcs_w with h0 | h1
      · exact False.elim (hμ_ne h0)
      · linarith
    have hw_norm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    have hv_norm : ‖v‖ = lam (Sum.inr ()) := by
      rw [← hw_stat, norm_smul, Real.norm_of_nonneg hμ_nn, hw_norm, mul_one]
    dsimp only [v] at hv_norm
    rw [hv_norm]
    exact (eq_inv_smul_iff₀ hμ_ne).mpr hw_stat

/-- **Existence of KKT solution**: under the standing assumptions (`n > 0`, `q > 0`, `C > 0`,
`e > 0`, binary labels with both classes nonempty), there exists a KKT tuple `(r, ξ, α, w, β)`. -/
theorem exists_dwdKKT_optimal {d n : ℕ} (hn : 0 < n) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {e y : Fin n → ℝ} (he : ∀ i : Fin n, 0 < e i) (hy : IsBinaryLabels y)
    (hpos : ∃ i : Fin n, y i = 1) (hneg : ∃ j : Fin n, y j = -1)
    (Z : Matrix (Fin d) (Fin n) ℝ) :
    ∃ (r ξ α : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ),
      IsDwdKKT q C e Z y r w β ξ α := by
  obtain ⟨r, ξ, w, β, hp, hp_opt⟩ := exists_primal_optimal hn hq hC he hy hpos hneg Z
  obtain ⟨α, hkkt⟩ := exists_isDwdKKT_of_primal_optimal hq hp hp_opt
  exact ⟨r, ξ, α, w, β, hkkt⟩

/-- **Strong duality (`Φ(r*, ξ*) = -Ψ(α*)`)** for any primal optimal `(r, ξ, w, β)` and dual
optimal `α` with `q > 0`. -/
theorem strong_duality_of_optimal {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r ξ : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    {β : ℝ} {α : Fin n → ℝ} (hp : IsPrimalFeasible Z y r ξ w β)
    (hp_opt : ∀ r' ξ' w' β', IsPrimalFeasible Z y r' ξ' w' β' →
      primalObj q C e r ξ ≤ primalObj q C e r' ξ')
    (hd : IsDualFeasible C e y α)
    (hd_opt : ∀ α' : Fin n → ℝ, IsDualFeasible C e y α' → dualPsi q Z α ≤ dualPsi q Z α') :
    primalObj q C e r ξ = -dualPsi q Z α := by
  obtain ⟨α₀, hkkt₀⟩ := exists_isDwdKKT_of_primal_optimal hq hp hp_opt
  have hpsi_eq : dualPsi q Z α = dualPsi q Z α₀ :=
    le_antisymm (hd_opt α₀ hkkt₀.dualFeasible) (hkkt₀.dual_optimal hq hd)
  rw [hpsi_eq, ← hkkt₀.duality_gap_zero hq]

/-- **KKT optimality characterization**: any primal optimal `(r, ξ, w, β)` and dual optimal `α`
jointly satisfy `IsDwdKKT q C e Z y r w β ξ α`. -/
theorem isDwdKKT_of_primal_dual_optimal {d n : ℕ} {q C : ℝ} (hq : 0 < q) {e : Fin n → ℝ}
    {Z : Matrix (Fin d) (Fin n) ℝ} {y r ξ : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    {β : ℝ} {α : Fin n → ℝ} (hp : IsPrimalFeasible Z y r ξ w β)
    (hp_opt : ∀ r' ξ' w' β', IsPrimalFeasible Z y r' ξ' w' β' →
      primalObj q C e r ξ ≤ primalObj q C e r' ξ')
    (hd : IsDualFeasible C e y α)
    (hd_opt : ∀ α' : Fin n → ℝ, IsDualFeasible C e y α' → dualPsi q Z α ≤ dualPsi q Z α') :
    IsDwdKKT q C e Z y r w β ξ α :=
  hp.isDwdKKT_of_duality_gap_zero hq hd (strong_duality_of_optimal hq hp hp_opt hd hd_opt)

/-! ### 3. Proposition 2: Uniform Positive Lower Bound on Optimal Dual Variables -/

/-- Upper bound `ξ_i ≤ ϱ` for any KKT solution when `n > 0`, `q > 0`, `C > 0`, and `e > 0`. -/
theorem IsDwdKKT.xi_le_dualBoundRho {d n : ℕ} (hn : 0 < n) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {e : Fin n → ℝ} (he : ∀ i : Fin n, 0 < e i) {Z : Matrix (Fin d) (Fin n) ℝ}
    {y r : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)} {β : ℝ} {ξ α : Fin n → ℝ}
    (hkkt : IsDwdKKT q C e Z y r w β ξ α) (i : Fin n) :
    ξ i ≤ dualBoundRho hn C e := by
  have hopt := hkkt.primal_optimal hq (exists_strict_primal_feasible Z y)
  have h1 : primalObj q C e (fun _ ↦ 1) (fun _ ↦ 1) = (n : ℝ) + C * ∑ j : Fin n, e j := by
    simp [primalObj_def]
  rw [h1, primalObj_def] at hopt
  have hsum_r_nn : 0 ≤ ∑ j : Fin n, (r j) ^ (-q) :=
    Finset.sum_nonneg fun j _ ↦ (Real.rpow_pos_of_pos (hkkt.2.2.1 j) _).le
  have hsum_e_le : e i * ξ i ≤ ∑ j : Fin n, e j * ξ j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (he j).le (hkkt.2.2.2.2.2.1 j)) (Finset.mem_univ i)
  have hCemin_le : C * minWeight hn e * ξ i ≤ (n : ℝ) + C * ∑ j : Fin n, e j := by
    have hcm : C * minWeight hn e ≤ C * e i := mul_le_mul_of_nonneg_left (minWeight_le hn e i) hC.le
    have hmul : C * minWeight hn e * ξ i ≤ C * (e i * ξ i) := by
      nlinarith [hkkt.2.2.2.2.2.1 i]
    nlinarith
  rw [dualBoundRho_def]
  exact (le_div_iff₀ (mul_pos hC (minWeight_pos hn he))).mpr (by linarith)

/-- Intercept bound `|β| ≤ K + ϱ` for any KKT solution when both binary classes are nonempty. -/
theorem IsDwdKKT.abs_beta_le_dualBound {d n : ℕ} (hn : 0 < n) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {e : Fin n → ℝ} (he : ∀ i : Fin n, 0 < e i) {Z : Matrix (Fin d) (Fin n) ℝ}
    {y r : Fin n → ℝ} (hpos : ∃ i : Fin n, y i = 1) (hneg : ∃ j : Fin n, y j = -1)
    {w : EuclideanSpace ℝ (Fin d)} {β : ℝ} {ξ α : Fin n → ℝ}
    (hkkt : IsDwdKKT q C e Z y r w β ξ α) :
    |β| ≤ dualBoundK hn Z + dualBoundRho hn C e := by
  have hZw : ∀ i : Fin n, |(Zᵀ *ᵥ w.ofLp) i| ≤ dualBoundK hn Z := fun i ↦
    le_trans (abs_Z_mulVec_le_dualBoundK_mul_norm hn Z w i)
      (mul_le_of_le_one_right (dualBoundK_nonneg hn Z) hkkt.primalFeasible.2.1)
  rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
  · obtain ⟨i, hi⟩ := hpos
    have hri := hkkt.1 i; rw [hi, mul_one] at hri
    have h1 : (Zᵀ *ᵥ w.ofLp) i ≤ dualBoundK hn Z := le_trans (le_abs_self _) (hZw i)
    rw [abs_of_neg hβ_neg]
    linarith [hkkt.2.2.1 i, hkkt.xi_le_dualBoundRho hn hq hC he i]
  · rw [abs_zero]
    exact add_nonneg (dualBoundK_nonneg hn Z) (dualBoundRho_pos hn hC he).le
  · obtain ⟨j, hj⟩ := hneg
    have hrj := hkkt.1 j; rw [hj, mul_neg_one] at hrj
    have h1 : (Zᵀ *ᵥ w.ofLp) j ≤ dualBoundK hn Z := le_trans (le_abs_self _) (hZw j)
    rw [abs_of_pos hβ_pos]
    linarith [hkkt.2.2.1 j, hkkt.xi_le_dualBoundRho hn hq hC he j]

/-- Margin upper bound `r_i ≤ 2 (K + ϱ)` for any KKT solution. -/
theorem IsDwdKKT.r_le_two_mul_dualBound {d n : ℕ} (hn : 0 < n) {q C : ℝ} (hq : 0 < q)
    (hC : 0 < C) {e : Fin n → ℝ} (he : ∀ i : Fin n, 0 < e i) {Z : Matrix (Fin d) (Fin n) ℝ}
    {y r : Fin n → ℝ} (hy : IsBinaryLabels y) (hpos : ∃ i : Fin n, y i = 1)
    (hneg : ∃ j : Fin n, y j = -1) {w : EuclideanSpace ℝ (Fin d)} {β : ℝ} {ξ α : Fin n → ℝ}
    (hkkt : IsDwdKKT q C e Z y r w β ξ α) (i : Fin n) :
    r i ≤ 2 * (dualBoundK hn Z + dualBoundRho hn C e) := by
  have hri := hkkt.1 i
  have hZw : (Zᵀ *ᵥ w.ofLp) i ≤ dualBoundK hn Z :=
    le_trans (le_abs_self _)
      (le_trans (abs_Z_mulVec_le_dualBoundK_mul_norm hn Z w i)
        (mul_le_of_le_one_right (dualBoundK_nonneg hn Z) hkkt.primalFeasible.2.1))
  have hβy : β * y i ≤ dualBoundK hn Z + dualBoundRho hn C e := by
    calc β * y i ≤ |β * y i| := le_abs_self _
      _ = |β| * |y i| := abs_mul β (y i)
      _ = |β| := by rw [hy.abs_eq_one i, mul_one]
      _ ≤ dualBoundK hn Z + dualBoundRho hn C e := hkkt.abs_beta_le_dualBound hn hq hC he hpos hneg
  linarith [hkkt.xi_le_dualBoundRho hn hq hC he i]

/-- Dual lower bound `dualLowerBoundDelta hn q C e Z ≤ α_i` for any KKT solution. -/
theorem IsDwdKKT.alpha_lower_bound {d n : ℕ} (hn : 0 < n) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {e : Fin n → ℝ} (he : ∀ i : Fin n, 0 < e i) {Z : Matrix (Fin d) (Fin n) ℝ}
    {y r : Fin n → ℝ} (hy : IsBinaryLabels y) (hpos : ∃ i : Fin n, y i = 1)
    (hneg : ∃ j : Fin n, y j = -1) {w : EuclideanSpace ℝ (Fin d)} {β : ℝ} {ξ α : Fin n → ℝ}
    (hkkt : IsDwdKKT q C e Z y r w β ξ α) (i : Fin n) :
    dualLowerBoundDelta hn q C e Z ≤ α i := by
  have hri_pos : 0 < r i := hkkt.2.2.1 i
  have hri_le := hkkt.r_le_two_mul_dualBound hn hq hC he hy hpos hneg i
  have hpow_le : (r i) ^ (q + 1) ≤ (2 * dualBoundK hn Z + 2 * dualBoundRho hn C e) ^ (q + 1) :=
    Real.rpow_le_rpow hri_pos.le (by linarith) (by linarith)
  rw [dualLowerBoundDelta_def, hkkt.2.2.2.2.2.2.2.1 i]
  exact div_le_div_of_nonneg_left hq.le (Real.rpow_pos_of_pos hri_pos _) hpow_le

/-- **Proposition 2**: for any primal optimal `(r, ξ, w, β)` of Eq. (4) and dual
optimal `α` of Eq. (5), there exists `δ > 0` such that `δ ≤ α_i` for all `i`. -/
theorem proposition2_alpha_lower_bound {d n : ℕ} (hn : 0 < n) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {e y : Fin n → ℝ} (he : ∀ i : Fin n, 0 < e i) (hy : IsBinaryLabels y)
    (hpos : ∃ i : Fin n, y i = 1) (hneg : ∃ j : Fin n, y j = -1)
    {Z : Matrix (Fin d) (Fin n) ℝ} {r ξ : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    {β : ℝ} {α : Fin n → ℝ} (hp : IsPrimalFeasible Z y r ξ w β)
    (hp_opt : ∀ r' ξ' w' β', IsPrimalFeasible Z y r' ξ' w' β' →
      primalObj q C e r ξ ≤ primalObj q C e r' ξ')
    (hd : IsDualFeasible C e y α)
    (hd_opt : ∀ α' : Fin n → ℝ, IsDualFeasible C e y α' → dualPsi q Z α ≤ dualPsi q Z α') :
    ∃ δ > 0, ∀ i : Fin n, δ ≤ α i := by
  have hkkt := isDwdKKT_of_primal_dual_optimal hq hp hp_opt hd hd_opt
  exact ⟨dualLowerBoundDelta hn q C e Z, dualLowerBoundDelta_pos hn hq hC he Z,
    fun i ↦ hkkt.alpha_lower_bound hn hq hC he hy hpos hneg i⟩

end

end Papers.arxiv_2305_12019
