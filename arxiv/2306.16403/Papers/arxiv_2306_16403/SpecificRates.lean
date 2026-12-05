module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Blanchard, Alexandra Carpentier,
   Oleksandr Zadorozhnyi, "Moment inequalities for sums of weakly dependent random fields",
   arXiv:2306.16403, https://arxiv.org/abs/2306.16403, DOI: https://doi.org/10.3150/23-bej1682.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16403.DyadicOrder
public import Papers.arxiv_2306_16403.WeakDependence
public import Papers.arxiv_2306_16403.MainResults
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2306_16403.FramedEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Specific Convergence Rates on Hypercubes

Specializes `MainResults` under standard Lean axioms to $d$-dimensional hypercubes
`rectOne (fun _ : Fin d ↦ n)` (`n ≥ 2`, $N = n^d$):

1. **Explicit constants**: `polyConst` ($C_{d,\alpha}$), `critPolyConst` ($\widetilde{C}_d$), and
   `stretchedExpConst` ($C_{\gamma,\eta,d}$).
2. **Polynomial weak dependence**: `cor_specific_rates_poly_lp_ne` /
   `cor_specific_rates_poly_subg_ne` ($\alpha \ne d / 2$), and
   `cor_specific_rates_poly_lp_eq` / `cor_specific_rates_poly_subg_eq` ($\alpha = d / 2$).
3. **Stretched-exponential weak dependence**: explicit-constant bounds
   `cor_specific_rates_stretched_exp_lp`, `cor_specific_rates_stretched_exp_subg`, and existential
   versions `cor_specific_rates_stretched_exp_{lp_exists,subg_exists,exists}`.

## Main declarations

* `Papers.arxiv_2306_16403.polyConst`, `Papers.arxiv_2306_16403.critPolyConst`,
  `Papers.arxiv_2306_16403.stretchedExpConst`
* `Papers.arxiv_2306_16403.cor_specific_rates_poly_lp_ne`,
  `Papers.arxiv_2306_16403.cor_specific_rates_poly_subg_ne`,
  `Papers.arxiv_2306_16403.cor_specific_rates_poly_lp_eq`,
  `Papers.arxiv_2306_16403.cor_specific_rates_poly_subg_eq`
* `Papers.arxiv_2306_16403.cor_specific_rates_stretched_exp_lp`,
  `Papers.arxiv_2306_16403.cor_specific_rates_stretched_exp_subg`,
  `Papers.arxiv_2306_16403.cor_specific_rates_stretched_exp_lp_exists`,
  `Papers.arxiv_2306_16403.cor_specific_rates_stretched_exp_subg_exists`,
  `Papers.arxiv_2306_16403.cor_specific_rates_stretched_exp_exists`

## Source correspondence

Source: `rev_bernoulli_dependentspatialsprocesses.tex`
(`arXiv:2306.16403`):

* `\label{cor:specific_rates}` / `\label{eq:prate_cube}` / `\label{eq:irate_cube}`: `polyConst`,
  `critPolyConst`, `stretchedExpConst`, `cor_specific_rates_poly_lp_ne`,
  `cor_specific_rates_poly_subg_ne`, `cor_specific_rates_poly_lp_eq`,
  `cor_specific_rates_poly_subg_eq`, `cor_specific_rates_stretched_exp_lp`,
  `cor_specific_rates_stretched_exp_subg`, `cor_specific_rates_stretched_exp_exists`,
  `cor_specific_rates_stretched_exp_lp_exists`, `cor_specific_rates_stretched_exp_subg_exists`.

## Formalization Notes

* In `\label{cor:specific_rates}` (`arXiv:2306.16403`, L453), the stretched-exponential $L^p$
  rate omits the $\sqrt{p}$ factor inherited from `\label{thm:mres_rect2_new}` (`2 ≤ p < ∞`).
  The stretched-exponential $L^p$ statements here include the repaired `Real.sqrt p` factor; see
  `README.md#formalization-notes` and `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2306_16403

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Explicit rate constants -/

section Constants

/-- Explicit dimension- and exponent-dependent constant $C_{d,\alpha}$ for non-critical
polynomial weak-dependence decay ($\alpha \ne d / 2$). -/
noncomputable def polyConst (d : ℕ) (α : ℝ) : ℝ :=
  24 * (2 : ℝ) ^ ((d : ℝ) + α) * (d : ℝ) ^ (2 * α) *
    |1 - (2 : ℝ) ^ (((d : ℝ) / 2 - α) / (1 + α))| ^ (-(1 + α))

theorem polyConst_def (d : ℕ) (α : ℝ) : polyConst d α =
    24 * (2 : ℝ) ^ ((d : ℝ) + α) * (d : ℝ) ^ (2 * α) *
      |1 - (2 : ℝ) ^ (((d : ℝ) / 2 - α) / (1 + α))| ^ (-(1 + α)) := (rfl)

/-- `polyConst d α` is nonnegative for all `d` and `α`. -/
theorem polyConst_nonneg (d : ℕ) (α : ℝ) : 0 ≤ polyConst d α := by rw [polyConst_def]; positivity

/-- `polyConst d α` is strictly positive when `d ≥ 1`, `α > 0`, and `α ≠ d / 2`. -/
theorem polyConst_pos {d : ℕ} [NeZero d] {α : ℝ} (hα : 0 < α) (hne : α ≠ (d : ℝ) / 2) :
    0 < polyConst d α := by
  rw [polyConst_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hpow_ne : (2 : ℝ) ^ (((d : ℝ) / 2 - α) / (1 + α)) ≠ 1 := fun h ↦ by
    have hlog := congrArg (Real.logb 2) h
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_one] at hlog
    exact div_ne_zero (sub_ne_zero.mpr hne.symm) (by linarith) hlog
  have habs : 0 < |1 - (2 : ℝ) ^ (((d : ℝ) / 2 - α) / (1 + α))| :=
    abs_pos.mpr (sub_ne_zero.mpr hpow_ne.symm)
  positivity

/-- Explicit dimension-dependent constant $\widetilde{C}_d = 15 (8 d)^{d/2}$ for critical
polynomial weak-dependence decay ($\alpha = d / 2$). -/
noncomputable def critPolyConst (d : ℕ) : ℝ := 15 * (8 * (d : ℝ)) ^ ((d : ℝ) / 2)

theorem critPolyConst_def (d : ℕ) : critPolyConst d = 15 * (8 * (d : ℝ)) ^ ((d : ℝ) / 2) := (rfl)

/-- `critPolyConst d` is nonnegative for all `d`. -/
theorem critPolyConst_nonneg (d : ℕ) : 0 ≤ critPolyConst d := by rw [critPolyConst_def]; positivity

/-- `critPolyConst d` is strictly positive for `d ≥ 1`. -/
theorem critPolyConst_pos {d : ℕ} [NeZero d] : 0 < critPolyConst d := by
  rw [critPolyConst_def]; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  positivity

/-- Explicit constant $C_{\gamma,\eta,d}$ for stretched-exponential weak-dependence decay
$\varphi(r) \le c \exp(-\gamma r^\eta)$. -/
noncomputable def stretchedExpConst (d : ℕ) (γ η : ℝ) : ℝ :=
  let a₀ : ℝ := (Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2 * Real.sqrt 2)
  let K : ℕ := Nat.ceil ((d : ℝ) / η) + 1
  let r : ℝ := (2 : ℝ) ^ (((d : ℝ) - (K : ℝ) * η) / 2)
  20 * (2 + ((K.factorial : ℝ) / (γ * a₀ ^ η) ^ K) * (r / (1 - r)))

theorem stretchedExpConst_def (d : ℕ) (γ η : ℝ) : stretchedExpConst d γ η =
    let a₀ : ℝ := (Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2 * Real.sqrt 2)
    let K : ℕ := Nat.ceil ((d : ℝ) / η) + 1
    let r : ℝ := (2 : ℝ) ^ (((d : ℝ) - (K : ℝ) * η) / 2)
    20 * (2 + ((K.factorial : ℝ) / (γ * a₀ ^ η) ^ K) * (r / (1 - r))) := (rfl)

/-- `stretchedExpConst d γ η` is strictly positive when `d ≥ 1`, `γ > 0`, and `η > 0`. -/
theorem stretchedExpConst_pos {d : ℕ} [NeZero d] {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    0 < stretchedExpConst d γ η := by
  rw [stretchedExpConst_def]; dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have ha₀ : 0 < (Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2 * Real.sqrt 2) := by
    have : 0 < Real.sqrt 2 - 1 :=
      sub_pos.mpr (Real.sqrt_one.symm ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num))
    positivity
  let K : ℕ := Nat.ceil ((d : ℝ) / η) + 1
  have hKη : (d : ℝ) < (K : ℝ) * η := (div_lt_iff₀ hη).mp <| by
    have := Nat.le_ceil ((d : ℝ) / η)
    have hcast : (K : ℝ) = (Nat.ceil ((d : ℝ) / η) : ℝ) + 1 := by push_cast [K]; rfl
    linarith
  have h1r : 0 < 1 - (2 : ℝ) ^ (((d : ℝ) - (K : ℝ) * η) / 2) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hbase : 0 < γ * ((Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2 * Real.sqrt 2)) ^ η :=
    mul_pos hγ (Real.rpow_pos_of_pos ha₀ η)
  positivity

/-- `stretchedExpConst d γ η` is nonnegative when `d ≥ 1`, `γ > 0`, and `η > 0`. -/
theorem stretchedExpConst_nonneg {d : ℕ} [NeZero d] {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    0 ≤ stretchedExpConst d γ η := (stretchedExpConst_pos hγ hη).le

end Constants

/-! ### Cube geometry, geometric series, and scaling helpers -/

section Helpers

private lemma card_rectOne_cube (d n : ℕ) : (rectOne (fun _ : Fin d ↦ n)).card = n ^ d := by
  rw [card_rectOne, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_rectZero_cube (d n : ℕ) : (rectZero (fun _ : Fin d ↦ n)).card = n ^ d := by
  rw [card_rectZero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma rectMaxLog_cube {d : ℕ} [NeZero d] (n : ℕ) :
    rectMaxLog (fun _ : Fin d ↦ n) = Nat.log 2 n := by
  rw [rectMaxLog_def]; exact Finset.sup_const Finset.univ_nonempty (Nat.log 2 n)

private lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (r : ℝ) : (x ^ k) ^ r = (x ^ r) ^ k := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, mul_comm (k : ℝ) r,
    Real.rpow_mul hx, Real.rpow_natCast]

private lemma sqrt_card_inter_cube_le (d n k : ℕ) :
    Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) / 2) := by
  have hcard : (dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card ≤ (2 ^ k) ^ d := by
    rw [card_dyadicCellZero_inter_rectZero]
    exact (Finset.prod_le_prod fun _ _ ↦ min_le_left _ _).trans_eq (by simp)
  have hle : ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * (d : ℝ)) :=
    (Nat.cast_le.mpr hcard : _ ≤ (((2 ^ k) ^ d : ℕ) : ℝ)).trans_eq <| by
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine (Real.sqrt_le_sqrt hle).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring

private lemma rpow_succ_half_eq (d j : ℕ) :
    (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) j, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring

private lemma natLog_le_logb_cube {d : ℕ} [NeZero d] {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ (d : ℝ)⁻¹ * Real.logb 2 ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hpow : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := (Real.le_logb_iff_rpow_le (by norm_num) (by positivity : (0 : ℝ) < n)).mpr hpow
  rwa [card_rectOne_cube, Nat.cast_pow, Real.logb_pow,
    ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]

private lemma sum_Icc_succ_eq (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = f 1 + ∑ j ∈ Finset.Icc 1 m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]; ring

private lemma sum_Icc_eq_mul_geom {q : ℝ} (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, q ^ k = q * ∑ j ∈ Finset.range m, q ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, mul_add, ← ih, pow_succ']

private lemma geom_sum_Icc_le_of_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, q ^ k ≤ q / (1 - q) := by
  rw [sum_Icc_eq_mul_geom, geom_sum_eq hq1.ne]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by
    have : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne; have := h1q.ne'; field_simp; ring]
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 m)) h1q.le) hq0).trans_eq (by ring)

private lemma geom_sum_Icc_le_of_one_lt {q : ℝ} (hq1 : 1 < q) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, q ^ k ≤ q ^ (m + 1) / (q - 1) := by
  rw [sum_Icc_eq_mul_geom, geom_sum_eq hq1.ne']
  have hle := div_le_div_of_nonneg_right (sub_le_self (q ^ m) zero_le_one) (sub_pos.mpr hq1).le
  exact (mul_le_mul_of_nonneg_left hle (by linarith)).trans_eq (by rw [pow_succ]; ring)

private lemma inv_mul_sqrt_eq_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    x⁻¹ * Real.sqrt x = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hx]; congr 1; ring

private lemma cube_lp_le_of_psi {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {δ : ℕ → ℕ} (hδ0 : δ 0 = 0)
    (hδ_mono : Monotone δ)
    (hδ_sum : ∑ k ∈ Finset.Icc 1 (rectMaxLog (fun _ : Fin d ↦ n)),
      (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / (4 * (d : ℝ) ^ 2))
    {p M B : ℝ} (hp : (2 : ℝ) ≤ p) {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P (ENNReal.ofReal p) M φ)
    (hpsi : 4 * (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
      psiFunc M φ δ (fun _ : Fin d ↦ n)) ≤ B) :
    lpNorm (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
      centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) (ENNReal.ofReal p) P ≤
      Real.sqrt p * B := by
  have hmain := thm_mres_rect2_new_lp hδ0 hδ_mono hδ_sum hp hX
  have hsmul : lpNorm (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ •
      centeredSum (rectOne (fun _ : Fin d ↦ n)) X P) (ENNReal.ofReal p) P ≤
      ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
        (4 * Real.sqrt p * psiFunc M φ δ (fun _ : Fin d ↦ n)) := by
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc lpNorm (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
          centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) (ENNReal.ofReal p) P
      = lpNorm (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ •
          centeredSum (rectOne (fun _ : Fin d ↦ n)) X P) (ENNReal.ofReal p) P := rfl
    _ ≤ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
          (4 * Real.sqrt p * psiFunc M φ δ (fun _ : Fin d ↦ n)) := hsmul
    _ = Real.sqrt p * (4 * (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
          psiFunc M φ δ (fun _ : Fin d ↦ n))) := by ring
    _ ≤ Real.sqrt p * B := mul_le_mul_of_nonneg_left hpsi (Real.sqrt_nonneg p)

private lemma cube_subg_le_of_psi {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {δ : ℕ → ℕ} (hδ0 : δ 0 = 0)
    (hδ_mono : Monotone δ)
    (hδ_sum : ∑ k ∈ Finset.Icc 1 (rectMaxLog (fun _ : Fin d ↦ n)),
      (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / (4 * (d : ℝ) ^ 2))
    {M B : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ} (hX : IsWeakDep X P ⊤ M φ)
    (hpsi : 10 * (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
      psiFunc M φ δ (fun _ : Fin d ↦ n)) ≤ B) :
    IsSubgaussian (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
      centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ∧
      subgaussianNorm (fun ω ↦ ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ *
        centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ≤ B := by
  obtain ⟨hsg, hnorm⟩ := thm_mres_rect2_new_subg hδ0 hδ_mono hδ_sum hX
  refine ⟨isSubgaussian_const_mul hsg _, (subgaussianNorm_const_mul_le hsg _).trans ?_⟩
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact ((mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
    (by ring)).trans hpsi

private lemma mul_inv_card_psiFunc_cube {d : ℕ} [NeZero d] (c0 M : ℝ) (φ : ℝ → ℝ)
    (δ : ℕ → ℕ) (n : ℕ) :
    c0 * (((n ^ d : ℕ) : ℝ)⁻¹ * psiFunc M φ δ (fun _ : Fin d ↦ n)) =
      (2 * c0) * (((n ^ d : ℕ) : ℝ)⁻¹ * Real.sqrt ((n ^ d : ℕ) : ℝ)) *
        (2 * M + ∑ k ∈ Finset.Icc 1 (Nat.log 2 n + 1), M * φ ((δ (k - 1) : ℝ) + 1) *
          Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ)) := by
  have hsum : M * ∑ k ∈ Finset.Icc 1 (Nat.log 2 n + 1),
      φ ((δ (k - 1) : ℝ) + 1) *
        Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) =
      ∑ k ∈ Finset.Icc 1 (Nat.log 2 n + 1),
        M * φ ((δ (k - 1) : ℝ) + 1) *
          Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [psiFunc_def, card_rectZero_cube, rectMaxLog_cube, ← hsum]
  ring

private lemma inner_poly_le {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} (n : ℕ) {p' : ℝ≥0∞} {M c α : ℝ} (hc : 1 ≤ c)
    {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ} (hX : IsWeakDep X P p' M φ)
    (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * r ^ (-α)) {δ : ℕ → ℕ} (hδ0 : δ 0 = 0) :
    let m := Nat.log 2 n
    2 * M + ∑ k ∈ Finset.Icc 1 (m + 1), M * φ ((δ (k - 1) : ℝ) + 1) *
        Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
      c * M * (2 + (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + ∑ j ∈ Finset.Icc 1 m,
        ((δ j : ℝ) + 1) ^ (-α) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j)) := by
  intro m
  have hM := hX.M_nonneg; have hc_nn : 0 ≤ c := by linarith
  have hsplit := sum_Icc_succ_eq (fun k ↦ M * φ ((δ (k - 1) : ℝ) + 1) *
    Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ)) m
  simp only [Nat.sub_self, Nat.add_sub_cancel] at hsplit
  have h1 : M * φ ((δ 0 : ℝ) + 1) ≤ c * M := by
    have hφ1 := hφ 1 le_rfl; rw [Real.one_rpow, mul_one] at hφ1
    rw [hδ0, Nat.cast_zero, zero_add]; exact (mul_le_mul_of_nonneg_left hφ1 hM).trans_eq (by ring)
  have hterm1 := mul_le_mul h1 (by simpa using sqrt_card_inter_cube_le d n 1)
    (Real.sqrt_nonneg _) (mul_nonneg hc_nn hM)
  have hterm_j : ∀ j ∈ Finset.Icc 1 m, M * φ ((δ j : ℝ) + 1) *
      Real.sqrt ((dyadicCellZero (j + 1) ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
      c * M * (2 : ℝ) ^ ((d : ℝ) / 2) *
        (((δ j : ℝ) + 1) ^ (-α) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j) := fun j _ ↦ by
    have hr1 : (1 : ℝ) ≤ (δ j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (δ j)]
    have h1j : M * φ ((δ j : ℝ) + 1) ≤ c * M * ((δ j : ℝ) + 1) ^ (-α) :=
      (mul_le_mul_of_nonneg_left (hφ _ hr1) hM).trans_eq (by ring)
    have h2j := (sqrt_card_inter_cube_le d n (j + 1)).trans_eq (rpow_succ_half_eq d j)
    exact (mul_le_mul h1j h2j (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hsplit]
  have h2M : 2 * M ≤ 2 * (c * M) := by nlinarith
  have hsum_j := (Finset.sum_le_sum hterm_j).trans_eq (by rw [← Finset.mul_sum]); linarith

private lemma two_add_rpow_half_le (d : ℕ) [NeZero d] :
    2 + (2 : ℝ) ^ ((d : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ (d : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) :=
    (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1)
  have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ (d : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-! ### Unified dyadic window sequence `polyDelta` for polynomial decay -/

private noncomputable def polyRho (d : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (((d : ℝ) / 2 - α) / (1 + α))

private noncomputable def polyZ (d m : ℕ) (α : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 m, (polyRho d α) ^ j

private noncomputable def polyDelta (d m : ℕ) (α : ℝ) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else Nat.floor ((1 / (4 * (d : ℝ) ^ 2)) * (polyZ d m α)⁻¹ * (2 * polyRho d α) ^ k)

private lemma polyDelta_zero (d m : ℕ) (α : ℝ) : polyDelta d m α 0 = 0 := by simp [polyDelta]
private lemma polyRho_pos (d : ℕ) (α : ℝ) : 0 < polyRho d α := by dsimp only [polyRho]; positivity

private lemma polyRho_rpow {d : ℕ} {α : ℝ} (hα : 0 < α) :
    (polyRho d α) ^ (1 + α) = (2 : ℝ) ^ ((d : ℝ) / 2 - α) := by
  dsimp only [polyRho]; rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by linarith)]

private lemma polyZ_pos {d m : ℕ} (hm : 1 ≤ m) (α : ℝ) : 0 < polyZ d m α :=
  Finset.sum_pos (fun _ _ ↦ pow_pos (polyRho_pos d α) _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩

private lemma polyDelta_mono {d : ℕ} [NeZero d] {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) :
    Monotone (polyDelta d m α) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h2ρ : 1 ≤ 2 * polyRho d α := by
    have heq : 2 * polyRho d α = (2 : ℝ) ^ (((d : ℝ) / 2 + 1) / (1 + α)) := by
      dsimp only [polyRho]; conv_lhs => left; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num)]; congr 1; field_simp; ring
    exact heq ▸ (Real.rpow_zero 2).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity))
  have hZ := polyZ_pos (d := d) hm α
  intro a b hab
  by_cases ha : a = 0
  · simp [polyDelta, ha]
  · have hb : b ≠ 0 := by omega
    simp only [polyDelta, ha, hb, ↓reduceIte]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2ρ hab) (by positivity))

private lemma polyDelta_sum_le {d n : ℕ} [NeZero d] (hn : 2 ≤ n) {α : ℝ} :
    ∑ k ∈ Finset.Icc 1 (rectMaxLog (fun _ : Fin d ↦ n)),
      (polyDelta d (Nat.log 2 n) α k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / (4 * (d : ℝ) ^ 2) := by
  have hm : 1 ≤ Nat.log 2 n := (show 1 = Nat.log 2 2 by decide) ▸ Nat.log_mono_right hn
  have hρ := polyRho_pos d α; have hZ := polyZ_pos (d := d) hm α; rw [rectMaxLog_cube]
  calc ∑ k ∈ Finset.Icc 1 (Nat.log 2 n),
        (polyDelta d (Nat.log 2 n) α k : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
      ≤ ∑ k ∈ Finset.Icc 1 (Nat.log 2 n),
          ((1 / (4 * (d : ℝ) ^ 2)) * (polyZ d (Nat.log 2 n) α)⁻¹ * (2 * polyRho d α) ^ k) *
            (2 : ℝ) ^ (-(k : ℤ)) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (by
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp only [polyDelta, hk0, ↓reduceIte]; exact Nat.floor_le (by positivity))
          (by positivity)
    _ = (1 / (4 * (d : ℝ) ^ 2)) * (polyZ d (Nat.log 2 n) α)⁻¹ * polyZ d (Nat.log 2 n) α := by
        dsimp only [polyZ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, zpow_neg, zpow_natCast]; field_simp
    _ = 1 / (4 * (d : ℝ) ^ 2) := by rw [mul_assoc, inv_mul_cancel₀ hZ.ne', mul_one]

private lemma polyDelta_sum_rpow_le {d m : ℕ} [NeZero d] (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∑ j ∈ Finset.Icc 1 m, ((polyDelta d m α j : ℝ) + 1) ^ (-α) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j ≤
      (4 * (d : ℝ) ^ 2) ^ α * (polyZ d m α) ^ (1 + α) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hρ := polyRho_pos d α; have hZ := polyZ_pos (d := d) hm α
  have hcoeff : 0 ≤ (1 / (4 * (d : ℝ) ^ 2)) * (polyZ d m α)⁻¹ := by positivity
  have hterm_eq : ∀ j ∈ Finset.Icc 1 m,
      ((1 / (4 * (d : ℝ) ^ 2)) * (polyZ d m α)⁻¹ * (2 * polyRho d α) ^ j) ^ (-α) *
        ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j =
      (4 * (d : ℝ) ^ 2) ^ α * (polyZ d m α) ^ α * (polyRho d α) ^ j := fun j _ ↦ by
    rw [Real.mul_rpow hcoeff (pow_nonneg (by positivity) j), one_div,
      Real.mul_rpow (inv_nonneg.mpr (by positivity)) (inv_nonneg.mpr hZ.le),
      Real.rpow_neg (inv_nonneg.mpr (by positivity)), Real.inv_rpow (by positivity), inv_inv,
      Real.rpow_neg (inv_nonneg.mpr hZ.le), Real.inv_rpow hZ.le, inv_inv,
      pow_rpow_comm (by positivity) j (-α),
      mul_assoc ((4 * (d : ℝ) ^ 2) ^ α * (polyZ d m α) ^ α), ← mul_pow]
    congr 2; rw [Real.mul_rpow (by norm_num) hρ.le, mul_right_comm, ← Real.rpow_add (by norm_num),
      show -α + (d : ℝ) / 2 = (d : ℝ) / 2 - α by ring, ← polyRho_rpow hα,
      ← Real.rpow_add hρ, show 1 + α + -α = 1 by ring, Real.rpow_one]
  calc ∑ j ∈ Finset.Icc 1 m, ((polyDelta d m α j : ℝ) + 1) ^ (-α) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j
      ≤ ∑ j ∈ Finset.Icc 1 m, ((1 / (4 * (d : ℝ) ^ 2)) * (polyZ d m α)⁻¹ *
          (2 * polyRho d α) ^ j) ^ (-α) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (by
          have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
          have hlt : (1 / (4 * (d : ℝ) ^ 2)) * (polyZ d m α)⁻¹ * (2 * polyRho d α) ^ j <
              (polyDelta d m α j : ℝ) + 1 := by
            simp only [polyDelta, hj0, ↓reduceIte]; exact Nat.lt_floor_add_one _
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hlt.le (by linarith)) (by positivity)
    _ = (4 * (d : ℝ) ^ 2) ^ α * (polyZ d m α) ^ α * polyZ d m α := by
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]; rfl
    _ = (4 * (d : ℝ) ^ 2) ^ α * (polyZ d m α) ^ (1 + α) := by
        rw [mul_assoc]; congr 1
        conv_lhs => rhs; rw [← Real.rpow_one (polyZ d m α)]
        rw [← Real.rpow_add hZ, add_comm α 1]

end Helpers

/-! ### Polynomial weak dependence: non-critical regime (`α ≠ d / 2`) -/

section PolynomialNonCritical

private lemma poly_ne_psiFunc_bound {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {α c : ℝ} (hα : 0 < α) (hne : α ≠ (d : ℝ) / 2)
    (hc : 1 ≤ c) {p' : ℝ≥0∞} {M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P p' M φ) (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * r ^ (-α)) :
    let N := (rectOne (fun _ : Fin d ↦ n)).card
    4 * ((N : ℝ)⁻¹ * psiFunc M φ (polyDelta d (Nat.log 2 n) α) (fun _ : Fin d ↦ n)) ≤
      c * polyConst d α * M * (N : ℝ) ^ (-min (1 / 2 : ℝ) (α / (d : ℝ))) := by
  intro N
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hm_ge1 : 1 ≤ Nat.log 2 n := (show 1 = Nat.log 2 2 by decide) ▸ Nat.log_mono_right hn
  have hρ_pos := polyRho_pos d α; have hZ_pos := polyZ_pos (d := d) hm_ge1 α
  have h1α_pos : 0 < 1 + α := by linarith
  have hN_eq : (N : ℝ) = ((n ^ d : ℕ) : ℝ) := by dsimp only [N]; rw [card_rectOne_cube]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_eq]; positivity
  have h4d2 : (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * (d : ℝ) ^ 2) ^ α =
      (2 : ℝ) ^ ((d : ℝ) / 2 + 2 * α) * (d : ℝ) ^ (2 * α) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg (d : ℝ)),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num)]; congr 2
  have hpow2_eq : (2 : ℝ) ^ ((d : ℝ) / 2 + 2 * α) * (2 : ℝ) ^ ((d : ℝ) / 2 - α) =
      (2 : ℝ) ^ ((d : ℝ) + α) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hsplit :
      (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * (d : ℝ) ^ 2) ^ α * (polyZ d (Nat.log 2 n) α) ^ (1 + α) ≤
        (2 : ℝ) ^ ((d : ℝ) + α) * (d : ℝ) ^ (2 * α) * |1 - polyRho d α| ^ (-(1 + α)) *
          (N : ℝ) ^ (1 / 2 - min (1 / 2 : ℝ) (α / (d : ℝ))) ∧
      (1 : ℝ) ≤ |1 - polyRho d α| ^ (-(1 + α)) *
        (N : ℝ) ^ (1 / 2 - min (1 / 2 : ℝ) (α / (d : ℝ))) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hhalf_nn : 0 ≤ 1 / 2 - α / (d : ℝ) := by
        rw [sub_nonneg, div_le_div_iff₀ hd_pos (by norm_num)]; linarith
      have hρ_gt1 : 1 < polyRho d α :=
        Real.one_lt_rpow (by norm_num) (div_pos (by linarith) h1α_pos)
      have habs_ρ : |1 - polyRho d α| = polyRho d α - 1 := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hρ_gt1)]
      have hmin_eq : min (1 / 2 : ℝ) (α / (d : ℝ)) = α / (d : ℝ) :=
        min_eq_right ((div_le_div_iff₀ hd_pos (by norm_num)).mpr (by linarith))
      have hpow_m : (polyRho d α) ^ Nat.log 2 n ≤
          (N : ℝ) ^ ((1 / 2 - α / (d : ℝ)) / (1 + α)) := by
        have h2m : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hN_ge : (2 : ℝ) ^ ((Nat.log 2 n : ℝ) * (d : ℝ)) ≤ (N : ℝ) := by
          rw [hN_eq, Nat.cast_pow, Real.rpow_mul (by norm_num), Real.rpow_natCast,
            Real.rpow_natCast]
          exact pow_le_pow_left₀ (by positivity) h2m d
        have hpow_eq : (polyRho d α) ^ Nat.log 2 n =
            ((2 : ℝ) ^ ((Nat.log 2 n : ℝ) * (d : ℝ))) ^ ((1 / 2 - α / (d : ℝ)) / (1 + α)) := by
          dsimp only [polyRho]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          congr 1; field_simp
        exact hpow_eq ▸ Real.rpow_le_rpow (by positivity) hN_ge (div_nonneg hhalf_nn h1α_pos.le)
      have hZ_rpow : (polyZ d (Nat.log 2 n) α) ^ (1 + α) ≤ (N : ℝ) ^ (1 / 2 - α / (d : ℝ)) *
          (polyRho d α) ^ (1 + α) * (polyRho d α - 1) ^ (-(1 + α)) := by
        have hZ_bound : polyZ d (Nat.log 2 n) α ≤ (N : ℝ) ^ ((1 / 2 - α / (d : ℝ)) / (1 + α)) *
            polyRho d α / (polyRho d α - 1) :=
          (geom_sum_Icc_le_of_one_lt hρ_gt1 _).trans <| by
            rw [pow_succ]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_m hρ_pos.le) (sub_pos.mpr hρ_gt1).le
        refine (Real.rpow_le_rpow hZ_pos.le hZ_bound h1α_pos.le).trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr (sub_pos.mpr hρ_gt1).le),
          Real.mul_rpow (by positivity) hρ_pos.le, ← Real.rpow_mul hN_pos.le,
          div_mul_cancel₀ _ h1α_pos.ne', Real.inv_rpow (sub_pos.mpr hρ_gt1).le,
          Real.rpow_neg (sub_pos.mpr hρ_gt1).le]
      refine ⟨?_, ?_⟩
      · rw [h4d2, habs_ρ, hmin_eq]
        refine (mul_le_mul_of_nonneg_left hZ_rpow (by positivity)).trans_eq ?_
        rw [polyRho_rpow hα, ← hpow2_eq]
        ring
      · rw [habs_ρ, hmin_eq]
        have hρ_inv : (2 : ℝ) ^ (-((d : ℝ) / 2 - α)) ≤ (polyRho d α - 1) ^ (-(1 + α)) := by
          rw [Real.rpow_neg (by norm_num), ← polyRho_rpow hα, ← Real.rpow_neg hρ_pos.le]
          exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hρ_gt1) (by linarith) (by linarith)
        have hN_pow : (2 : ℝ) ^ ((d : ℝ) / 2 - α) ≤ (N : ℝ) ^ (1 / 2 - α / (d : ℝ)) := by
          have heq : (2 : ℝ) ^ ((d : ℝ) / 2 - α) =
              (((2 ^ d : ℕ) : ℝ)) ^ (1 / 2 - α / (d : ℝ)) := by
            push_cast; rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num)]
            congr 1; field_simp
          exact heq ▸ Real.rpow_le_rpow (by positivity)
            (by rw [hN_eq]; exact_mod_cast Nat.pow_le_pow_left hn d) hhalf_nn
        exact (by rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero] :
          (1 : ℝ) = (2 : ℝ) ^ (-((d : ℝ) / 2 - α)) * (2 : ℝ) ^ ((d : ℝ) / 2 - α)).trans_le
            (mul_le_mul hρ_inv hN_pow (by positivity) (by positivity))
    · have hρ_lt1 : polyRho d α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by linarith) h1α_pos)
      have habs_ρ : |1 - polyRho d α| = 1 - polyRho d α := abs_of_pos (sub_pos.mpr hρ_lt1)
      have hmin_eq : min (1 / 2 : ℝ) (α / (d : ℝ)) = 1 / 2 :=
        min_eq_left ((div_le_div_iff₀ (by norm_num) hd_pos).mpr (by linarith))
      have hZ_rpow : (polyZ d (Nat.log 2 n) α) ^ (1 + α) ≤
          (polyRho d α) ^ (1 + α) * (1 - polyRho d α) ^ (-(1 + α)) := by
        refine (Real.rpow_le_rpow hZ_pos.le (geom_sum_Icc_le_of_lt_one hρ_pos.le hρ_lt1 _)
          h1α_pos.le).trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow hρ_pos.le (inv_nonneg.mpr (sub_pos.mpr hρ_lt1).le),
          Real.inv_rpow (sub_pos.mpr hρ_lt1).le, Real.rpow_neg (sub_pos.mpr hρ_lt1).le]
      refine ⟨?_, ?_⟩
      · rw [hmin_eq, sub_self, Real.rpow_zero, mul_one, habs_ρ, h4d2]
        refine (mul_le_mul_of_nonneg_left hZ_rpow (by positivity)).trans_eq ?_
        rw [polyRho_rpow hα, ← hpow2_eq]
        ring
      · rw [hmin_eq, sub_self, Real.rpow_zero, mul_one, habs_ρ,
          Real.rpow_neg (sub_pos.mpr hρ_lt1).le, one_le_inv₀ (by positivity)]
        exact Real.rpow_le_one (sub_pos.mpr hρ_lt1).le (by linarith) h1α_pos.le
  have h2pow : (2 : ℝ) ^ (d : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) + α) * (d : ℝ) ^ (2 * α) :=
    (mul_one _).symm.trans_le <| mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (Real.one_le_rpow hd1 (by positivity)) zero_le_one (by positivity)
  have htail : 2 + (2 : ℝ) ^ ((d : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ ((d : ℝ) + α) * (d : ℝ) ^ (2 * α) *
      |1 - polyRho d α| ^ (-(1 + α)) * (N : ℝ) ^ (1 / 2 - min (1 / 2 : ℝ) (α / (d : ℝ))) :=
    ((two_add_rpow_half_le d).trans (mul_le_mul_of_nonneg_left h2pow zero_le_two)).trans <| by
      simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hsplit.2
        (by positivity : 0 ≤ 2 * (2 : ℝ) ^ ((d : ℝ) + α) * (d : ℝ) ^ (2 * α))
  have hmain_factor : 2 + (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + (4 * (d : ℝ) ^ 2) ^ α *
      (polyZ d (Nat.log 2 n) α) ^ (1 + α)) ≤ 3 * (2 : ℝ) ^ ((d : ℝ) + α) * (d : ℝ) ^ (2 * α) *
        |1 - polyRho d α| ^ (-(1 + α)) * (N : ℝ) ^ (1 / 2 - min (1 / 2 : ℝ) (α / (d : ℝ))) := by
    linarith [hsplit.1]
  have hM := hX.M_nonneg; have hhc : 0 ≤ c := by linarith
  have hinner := inner_poly_le n hc hX hφ (polyDelta_zero d (Nat.log 2 n) α)
  dsimp only at hinner
  have hsum_δ := polyDelta_sum_rpow_le (d := d) hm_ge1 hα
  have hN_rpow : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 - min (1 / 2 : ℝ) (α / (d : ℝ))) =
      (N : ℝ) ^ (-min (1 / 2 : ℝ) (α / (d : ℝ))) := by
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  calc 4 * ((N : ℝ)⁻¹ * psiFunc M φ (polyDelta d (Nat.log 2 n) α) (fun _ : Fin d ↦ n))
      = (2 * 4) * (((n ^ d : ℕ) : ℝ)⁻¹ * Real.sqrt ((n ^ d : ℕ) : ℝ)) *
          (2 * M + ∑ k ∈ Finset.Icc 1 (Nat.log 2 n + 1),
            M * φ ((polyDelta d (Nat.log 2 n) α (k - 1) : ℝ) + 1) *
              Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ)) := by
        rw [hN_eq, mul_inv_card_psiFunc_cube]
    _ ≤ 8 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) * (c * M * (2 + (2 : ℝ) ^ ((d : ℝ) / 2) *
          (1 + (4 * (d : ℝ) ^ 2) ^ α * (polyZ d (Nat.log 2 n) α) ^ (1 + α)))) := by
        rw [← hN_eq, inv_mul_sqrt_eq_rpow_neg_half hN_pos, show (2 * 4 : ℝ) = 8 by norm_num]
        have h1δ := add_le_add (le_rfl : (1 : ℝ) ≤ 1) hsum_δ
        exact mul_le_mul_of_nonneg_left (hinner.trans (mul_le_mul_of_nonneg_left
          (add_le_add (le_rfl : (2 : ℝ) ≤ 2)
            (mul_le_mul_of_nonneg_left h1δ (by positivity))) (mul_nonneg hhc hM))) (by positivity)
    _ ≤ 8 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) * (c * M * (3 * (2 : ℝ) ^ ((d : ℝ) + α) *
          (d : ℝ) ^ (2 * α) * |1 - polyRho d α| ^ (-(1 + α)) *
            (N : ℝ) ^ (1 / 2 - min (1 / 2 : ℝ) (α / (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmain_factor (mul_nonneg hhc hM)) (by positivity)
    _ = c * polyConst d α * M * ((N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (N : ℝ) ^ (1 / 2 - min (1 / 2 : ℝ) (α / (d : ℝ)))) := by
        rw [polyConst_def]; dsimp only [polyRho]; ring
    _ = c * polyConst d α * M * (N : ℝ) ^ (-min (1 / 2 : ℝ) (α / (d : ℝ))) := by rw [hN_rpow]

/-- Non-critical polynomial $L^p$ moment rate ($2 \le p < \infty$, $\alpha \ne d / 2$) for
normalized centered sums over the $d$-dimensional hypercube `rectOne (fun _ ↦ n)`. -/
theorem cor_specific_rates_poly_lp_ne {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {α c : ℝ} (hα : 0 < α) (hne : α ≠ (d : ℝ) / 2) (hc : 1 ≤ c)
    {p M : ℝ} (hp : (2 : ℝ) ≤ p) {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P (ENNReal.ofReal p) M φ)
    (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * r ^ (-α)) :
    let N := (rectOne (fun _ : Fin d ↦ n)).card
    lpNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω)
      (ENNReal.ofReal p) P ≤
      c * polyConst d α * Real.sqrt p * M * (N : ℝ) ^ (-min (1 / 2 : ℝ) (α / (d : ℝ))) := by
  have hm : 1 ≤ Nat.log 2 n := (show 1 = Nat.log 2 2 by decide) ▸ Nat.log_mono_right hn
  exact (cube_lp_le_of_psi (polyDelta_zero d (Nat.log 2 n) α) (polyDelta_mono hm hα)
    (polyDelta_sum_le hn) hp hX (poly_ne_psiFunc_bound hn hα hne hc hX hφ)).trans_eq (by ring)

/-- Non-critical polynomial sub-Gaussian rate ($\alpha \ne d / 2$) for normalized centered sums
over the $d$-dimensional hypercube `rectOne (fun _ ↦ n)`. -/
theorem cor_specific_rates_poly_subg_ne {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {α c : ℝ} (hα : 0 < α) (hne : α ≠ (d : ℝ) / 2) (hc : 1 ≤ c)
    {M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P ⊤ M φ)
    (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * r ^ (-α)) :
    let N := (rectOne (fun _ : Fin d ↦ n)).card
    IsSubgaussian (fun ω ↦ (N : ℝ)⁻¹ * centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ∧
      subgaussianNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ≤
        2.5 * c * polyConst d α * M * (N : ℝ) ^ (-min (1 / 2 : ℝ) (α / (d : ℝ))) := by
  have hm : 1 ≤ Nat.log 2 n := (show 1 = Nat.log 2 2 by decide) ▸ Nat.log_mono_right hn
  refine cube_subg_le_of_psi (polyDelta_zero d (Nat.log 2 n) α) (polyDelta_mono hm hα)
    (polyDelta_sum_le hn) hX ?_
  calc 10 * (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ * psiFunc M φ _ _)
      = 2.5 * (4 * (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ * psiFunc M φ _ _)) := by ring
    _ ≤ 2.5 * (c * polyConst d α * M *
          ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) ^ (-min (1 / 2 : ℝ) (α / (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left (poly_ne_psiFunc_bound hn hα hne hc hX hφ) (by norm_num)
    _ = _ := by ring

end PolynomialNonCritical

/-! ### Polynomial weak dependence: critical regime (`α = d / 2`) -/

section PolynomialCritical

private lemma polyRho_crit (d : ℕ) : polyRho d ((d : ℝ) / 2) = 1 := by dsimp only [polyRho]; simp

private lemma polyZ_crit (d m : ℕ) : polyZ d m ((d : ℝ) / 2) = (m : ℝ) := by
  dsimp only [polyZ]; simp [polyRho_crit]

private lemma poly_eq_m1_numeric {d n : ℕ} [NeZero d] (hn2 : 2 ≤ n) (hn4 : n < 4) :
    let L := Real.logb 2 ((n ^ d : ℕ) : ℝ)
    2 + (2 : ℝ) ^ ((d : ℝ) / 2) + (n : ℝ) ^ ((d : ℝ) / 2) ≤
      (15 / 8 : ℝ) * (8 * (d : ℝ)) ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2 + 1) := by
  intro L
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have h8split : (8 : ℝ) ^ ((d : ℝ) / 2) = (4 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hL_eq : L = (d : ℝ) * Real.logb 2 (n : ℝ) := by
    dsimp only [L]; rw [Nat.cast_pow, Real.logb_pow]
  rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
  · have hL2 : L = (d : ℝ) := by
      rw [hL_eq, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one]
    have hL_pow : (1 : ℝ) ≤ L ^ ((d : ℝ) / 2 + 1) := Real.one_le_rpow (by linarith) (by positivity)
    rcases Nat.eq_or_lt_of_le (NeZero.pos d) with hd1 | hd2
    · have hdeq : (d : ℝ) = 1 := by exact_mod_cast hd1.symm
      have hsqrt_ineq : (2 : ℝ) ≤ (7 / 4 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : ((2 : ℝ)) ^ 2 ≤ ((7 / 4 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2)]
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h8_1 : (8 : ℝ) ^ (1 / 2 : ℝ) = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
        have hs := h8split; rw [hdeq] at hs; rw [hs, h4]
      rw [hdeq, hL2, hdeq, Real.one_rpow, mul_one, mul_one]; linarith [h8_1, hsqrt_ineq]
    · have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have h4_pow : (4 : ℝ) ≤ (4 : ℝ) ^ ((d : ℝ) / 2) := (Real.rpow_one 4).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have h2_pow : (2 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := (Real.rpow_one 2).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have h8d : (8 : ℝ) ^ ((d : ℝ) / 2) ≤ (8 * (d : ℝ)) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      have h2nn : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
      calc 2 + (2 : ℝ) ^ ((d : ℝ) / 2) + (2 : ℝ) ^ ((d : ℝ) / 2)
          ≤ (15 / 8 : ℝ) * (4 * (2 : ℝ) ^ ((d : ℝ) / 2)) := by linarith
        _ ≤ (15 / 8 : ℝ) * ((4 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)) := by gcongr
        _ = (15 / 8 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2) * 1 := by rw [← h8split]; ring
        _ ≤ (15 / 8 : ℝ) * (8 * (d : ℝ)) ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2 + 1) := by gcongr
  · have hlog3 : (3 / 2 : ℝ) ≤ Real.logb 2 3 := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2)]
    have hL3 : (3 / 2 : ℝ) * (d : ℝ) ≤ L := by
      rw [hL_eq]; exact (mul_le_mul_of_nonneg_left hlog3 hd_pos.le).trans_eq' (mul_comm _ _)
    have h4_eq : (2 : ℝ) ^ (d : ℝ) = (4 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2d_1 : (2 : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) :=
      (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_ge1)
    have h2d_2 : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ (d : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3d_2 : (3 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ (d : ℝ) :=
      (Real.rpow_le_rpow (by norm_num) (by norm_num : (3 : ℝ) ≤ 4) (by positivity)).trans_eq
        h4_eq.symm
    have hsqrt3 : (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (1 / 2)]
    have h3_ge : (3 / 2 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) / 2) :=
      hsqrt3.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have h8d : (8 : ℝ) ^ ((d : ℝ) / 2) ≤ (8 * (d : ℝ)) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    have h3L : (3 / 2 : ℝ) ^ ((d : ℝ) / 2 + 1) ≤ L ^ ((d : ℝ) / 2 + 1) :=
      Real.rpow_le_rpow (by norm_num) (by nlinarith) (by positivity)
    have h12 : (8 : ℝ) ^ ((d : ℝ) / 2) * (3 / 2 : ℝ) ^ ((d : ℝ) / 2) =
        (3 : ℝ) ^ ((d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num),
        ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h2nn : 0 ≤ (2 : ℝ) ^ (d : ℝ) := by positivity
    calc 2 + (2 : ℝ) ^ ((d : ℝ) / 2) + (3 : ℝ) ^ ((d : ℝ) / 2) ≤ 3 * (2 : ℝ) ^ (d : ℝ) := by
          linarith
      _ ≤ (15 / 8 : ℝ) * ((3 / 2 : ℝ) * (3 / 2 : ℝ) * (2 : ℝ) ^ (d : ℝ)) := by linarith
      _ ≤ (15 / 8 : ℝ) * ((3 / 2 : ℝ) * (3 : ℝ) ^ ((d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2)) := by
          rw [← h4_eq]; gcongr
      _ = (15 / 8 : ℝ) * ((8 : ℝ) ^ ((d : ℝ) / 2) * (3 / 2 : ℝ) ^ ((d : ℝ) / 2 + 1)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), Real.rpow_one,
            ← mul_assoc ((8 : ℝ) ^ _), h12]; ring
      _ ≤ (15 / 8 : ℝ) * ((8 * (d : ℝ)) ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2 + 1)) := by gcongr
      _ = _ := by ring

private lemma poly_eq_psiFunc_bound {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 1 ≤ c)
    {p' : ℝ≥0∞} {M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P p' M φ) (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * r ^ (-((d : ℝ) / 2))) :
    let N := (rectOne (fun _ : Fin d ↦ n)).card
    4 * ((N : ℝ)⁻¹ * psiFunc M φ (polyDelta d (Nat.log 2 n) ((d : ℝ) / 2)) (fun _ : Fin d ↦ n)) ≤
      c * critPolyConst d * M * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.logb 2 (N : ℝ)) ^ ((d : ℝ) / 2 + 1) := by
  intro N
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  let m : ℕ := Nat.log 2 n
  have hm_ge1 : 1 ≤ m := (show 1 = Nat.log 2 2 by decide) ▸ Nat.log_mono_right hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_eq : (N : ℝ) = ((n ^ d : ℕ) : ℝ) := by dsimp only [N]; rw [card_rectOne_cube]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_eq]; positivity
  have hM := hX.M_nonneg; have hc_nn : 0 ≤ c := by linarith
  let L : ℝ := Real.logb 2 (N : ℝ)
  have hm_le_L : (m : ℝ) ≤ (d : ℝ)⁻¹ * L := natLog_le_logb_cube hn
  have hL_ge_d : (d : ℝ) ≤ L := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    exact (by linarith [mul_le_mul_of_nonneg_left h1 hd_pos.le] : (d : ℝ) ≤ (d : ℝ) * (m : ℝ)).trans
      ((mul_le_mul_of_nonneg_left hm_le_L hd_pos.le).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]))
  have hL_pos : 0 < L := lt_of_lt_of_le hd_pos hL_ge_d
  have hinner_bound :
      2 * M + ∑ k ∈ Finset.Icc 1 (m + 1), M * φ ((polyDelta d m ((d : ℝ) / 2) (k - 1) : ℝ) + 1) *
          Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
        c * M * ((15 / 8 : ℝ) * (8 * (d : ℝ)) ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2 + 1)) := by
    by_cases hm1 : m = 1
    · have hn_lt4 : n < 4 := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        change n < 2 ^ (m + 1) at hlt; rw [hm1] at hlt; exact hlt
      have hδ1 : polyDelta d m ((d : ℝ) / 2) 1 = 0 := by
        dsimp only [polyDelta]; simp only [Nat.one_ne_zero, ↓reduceIte, polyRho_crit, polyZ_crit]
        refine Nat.floor_eq_zero.mpr ?_
        have hm1_r : (m : ℝ) = 1 := by exact_mod_cast hm1
        have hsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        rw [hm1_r, inv_one, mul_one, mul_one, pow_one, one_div, mul_comm, ← div_eq_mul_inv,
          div_lt_one (by positivity)]; linarith
      have hφ1 : M * φ 1 ≤ c * M := by
        have h := hφ 1 le_rfl; rw [Real.one_rpow, mul_one] at h
        exact (mul_le_mul_of_nonneg_left h hM).trans_eq (mul_comm M c)
      have hcard2 : Real.sqrt ((dyadicCellZero 2 ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) =
          (n : ℝ) ^ ((d : ℝ) / 2) := by
        rw [card_dyadicCellZero_inter_rectZero]
        have hprod : ∏ _i : Fin d, min (2 ^ 2) n = n ^ d := by
          rw [Finset.prod_congr rfl (fun _ _ ↦ min_eq_right (by omega)),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) d,
          ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hsum_m1 : 2 * M + ∑ k ∈ Finset.Icc 1 (m + 1),
            M * φ ((polyDelta d m ((d : ℝ) / 2) (k - 1) : ℝ) + 1) *
              Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
          c * M * (2 + (2 : ℝ) ^ ((d : ℝ) / 2) + (n : ℝ) ^ ((d : ℝ) / 2)) := by
        rw [show Finset.Icc 1 (m + 1) = {1, 2} by rw [hm1]; decide, Finset.sum_pair (by decide),
          show polyDelta d m ((d : ℝ) / 2) (1 - 1) = 0 from polyDelta_zero d m _,
          show polyDelta d m ((d : ℝ) / 2) (2 - 1) = 0 from hδ1, Nat.cast_zero, zero_add]
        have ht1 := mul_le_mul hφ1 (by simpa using sqrt_card_inter_cube_le d n 1)
          (Real.sqrt_nonneg _) (mul_nonneg hc_nn hM)
        have ht2 : M * φ 1 *
            Real.sqrt ((dyadicCellZero 2 ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
            c * M * (n : ℝ) ^ ((d : ℝ) / 2) :=
          hcard2 ▸ mul_le_mul_of_nonneg_right hφ1 (by positivity)
        have h2M : 2 * M ≤ 2 * (c * M) := by nlinarith
        linarith
      exact hsum_m1.trans (mul_le_mul_of_nonneg_left
        (by simpa only [L, hN_eq] using poly_eq_m1_numeric (d := d) hn hn_lt4)
        (mul_nonneg hc_nn hM))
    · have hm_ge2 : 2 ≤ m := by omega
      have hL_ge2 : (2 : ℝ) ≤ L := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        exact (by nlinarith : (2 : ℝ) ≤ (d : ℝ) * (m : ℝ)).trans
          ((mul_le_mul_of_nonneg_left hm_le_L hd_pos.le).trans_eq
            (by rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]))
      have hsum_δ : ∑ j ∈ Finset.Icc 1 m,
          ((polyDelta d m ((d : ℝ) / 2) j : ℝ) + 1) ^ (-((d : ℝ) / 2)) *
            ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j ≤
          (4 * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2) * (m : ℝ) ^ ((d : ℝ) / 2 + 1) := by
        have h := polyDelta_sum_rpow_le (d := d) hm_ge1 (div_pos hd_pos two_pos)
        rwa [polyZ_crit, add_comm 1 ((d : ℝ) / 2)] at h
      have hmain_term : (2 : ℝ) ^ ((d : ℝ) / 2) * ((4 * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2) *
          (m : ℝ) ^ ((d : ℝ) / 2 + 1)) ≤ (8 * (d : ℝ)) ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2 + 1) := by
        have hm_pow : (m : ℝ) ^ ((d : ℝ) / 2 + 1) ≤ ((d : ℝ)⁻¹ * L) ^ ((d : ℝ) / 2 + 1) :=
          Real.rpow_le_rpow hm_pos.le hm_le_L (by positivity)
        have h8d2 : (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2) *
            ((d : ℝ)⁻¹) ^ ((d : ℝ) / 2 + 1) = (8 * (d : ℝ)) ^ ((d : ℝ) / 2) * (d : ℝ)⁻¹ := by
          rw [← Real.mul_rpow (by norm_num) (by positivity),
            show 2 * (4 * (d : ℝ) ^ 2) = 8 * (d : ℝ) * (d : ℝ) by ring,
            Real.mul_rpow (by positivity) hd_pos.le, Real.inv_rpow hd_pos.le,
            Real.rpow_add hd_pos, Real.rpow_one]
          have hne_pow : (d : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
          field_simp
        calc (2 : ℝ) ^ ((d : ℝ) / 2) * ((4 * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2) *
              (m : ℝ) ^ ((d : ℝ) / 2 + 1))
            ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2) *
                ((d : ℝ)⁻¹ * L) ^ ((d : ℝ) / 2 + 1) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hm_pow (by positivity)
          _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * (4 * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2) *
                ((d : ℝ)⁻¹) ^ ((d : ℝ) / 2 + 1)) * L ^ ((d : ℝ) / 2 + 1) := by
              rw [Real.mul_rpow (by positivity) hL_pos.le]; ring
          _ ≤ (8 * (d : ℝ)) ^ ((d : ℝ) / 2) * 1 * L ^ ((d : ℝ) / 2 + 1) := by
              rw [h8d2]; have := inv_le_one_of_one_le₀ hd_ge1; gcongr
          _ = _ := by ring
      have hhead_term : 2 + (2 : ℝ) ^ ((d : ℝ) / 2) ≤
          (7 / 8 : ℝ) * (8 * (d : ℝ)) ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2 + 1) := by
        have h2d_1 : (2 : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) :=
          (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_ge1)
        have h4d_ge : 2 * (2 : ℝ) ^ (d : ℝ) ≤ (4 : ℝ) ^ (d : ℝ) := by
          have heq : (4 : ℝ) ^ (d : ℝ) = (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (d : ℝ) := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          rw [heq]; exact mul_le_mul_of_nonneg_right h2d_1 (by positivity)
        have h16_eq : (8 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 + 1) =
            2 * (4 : ℝ) ^ (d : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, ← mul_assoc,
            ← Real.mul_rpow (by norm_num) (by norm_num),
            show (8 : ℝ) * 2 = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            mul_comm _ 2, show 2 * ((d : ℝ) / 2) = (d : ℝ) by ring]
        have h8d_ge : (8 : ℝ) ^ ((d : ℝ) / 2) ≤ (8 * (d : ℝ)) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
        have hL_pow := Real.rpow_le_rpow (by norm_num) hL_ge2
          (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2 + 1)
        have hnn : 0 ≤ (2 : ℝ) ^ (d : ℝ) := by positivity
        calc 2 + (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (7 / 4 : ℝ) * (2 * (2 : ℝ) ^ (d : ℝ)) := by
              linarith [two_add_rpow_half_le d]
          _ ≤ (7 / 4 : ℝ) * (4 : ℝ) ^ (d : ℝ) := by gcongr
          _ = (7 / 8 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 + 1) := by
              rw [mul_assoc (7 / 8 : ℝ), h16_eq]; ring
          _ ≤ (7 / 8 : ℝ) * (8 * (d : ℝ)) ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2 + 1) := by gcongr
      refine (inner_poly_le n hc hX hφ (polyDelta_zero d m _)).trans
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc_nn hM))
      calc 2 + (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + ∑ j ∈ Finset.Icc 1 m,
              ((polyDelta d m ((d : ℝ) / 2) j : ℝ) + 1) ^ (-((d : ℝ) / 2)) *
                ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j)
          = (2 + (2 : ℝ) ^ ((d : ℝ) / 2)) + (2 : ℝ) ^ ((d : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 m,
              ((polyDelta d m ((d : ℝ) / 2) j : ℝ) + 1) ^ (-((d : ℝ) / 2)) *
                ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ j := by ring
        _ ≤ (2 + (2 : ℝ) ^ ((d : ℝ) / 2)) + (2 : ℝ) ^ ((d : ℝ) / 2) *
              ((4 * (d : ℝ) ^ 2) ^ ((d : ℝ) / 2) * (m : ℝ) ^ ((d : ℝ) / 2 + 1)) := by gcongr
        _ ≤ _ := (add_le_add hhead_term hmain_term).trans_eq (by ring)
  calc 4 * ((N : ℝ)⁻¹ * psiFunc M φ (polyDelta d m ((d : ℝ) / 2)) (fun _ : Fin d ↦ n))
      = (2 * 4) * (((n ^ d : ℕ) : ℝ)⁻¹ * Real.sqrt ((n ^ d : ℕ) : ℝ)) *
          (2 * M + ∑ k ∈ Finset.Icc 1 (m + 1),
            M * φ ((polyDelta d m ((d : ℝ) / 2) (k - 1) : ℝ) + 1) *
              Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ)) := by
        rw [hN_eq, mul_inv_card_psiFunc_cube]
    _ ≤ 8 * ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
          (c * M * ((15 / 8 : ℝ) * (8 * (d : ℝ)) ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2 + 1))) := by
        rw [← hN_eq, inv_mul_sqrt_eq_rpow_neg_half hN_pos, show (2 * 4 : ℝ) = 8 by norm_num]
        exact mul_le_mul_of_nonneg_left hinner_bound (by positivity)
    _ = c * critPolyConst d * M * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ ((d : ℝ) / 2 + 1) := by
        rw [critPolyConst_def]; ring

/-- Critical polynomial $L^p$ moment rate ($2 \le p < \infty$, $\alpha = d / 2$) for normalized
centered sums over the $d$-dimensional hypercube `rectOne (fun _ ↦ n)`. -/
theorem cor_specific_rates_poly_lp_eq {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : 1 ≤ c) {p M : ℝ} (hp : (2 : ℝ) ≤ p) {φ : ℝ → ℝ}
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P (ENNReal.ofReal p) M φ)
    (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * r ^ (-((d : ℝ) / 2))) :
    let N := (rectOne (fun _ : Fin d ↦ n)).card
    lpNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω)
      (ENNReal.ofReal p) P ≤
      c * critPolyConst d * Real.sqrt p * M * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.logb 2 (N : ℝ)) ^ ((d : ℝ) / 2 + 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hm : 1 ≤ Nat.log 2 n := (show 1 = Nat.log 2 2 by decide) ▸ Nat.log_mono_right hn
  exact (cube_lp_le_of_psi (polyDelta_zero d (Nat.log 2 n) ((d : ℝ) / 2))
    (polyDelta_mono hm (div_pos hd_pos two_pos)) (polyDelta_sum_le hn) hp hX
    (poly_eq_psiFunc_bound hn hc hX hφ)).trans_eq (by ring)

/-- Critical polynomial sub-Gaussian rate ($\alpha = d / 2$) for normalized centered sums over
the $d$-dimensional hypercube `rectOne (fun _ ↦ n)`. -/
theorem cor_specific_rates_poly_subg_eq {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : 1 ≤ c) {M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P ⊤ M φ)
    (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * r ^ (-((d : ℝ) / 2))) :
    let N := (rectOne (fun _ : Fin d ↦ n)).card
    IsSubgaussian (fun ω ↦ (N : ℝ)⁻¹ * centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ∧
      subgaussianNorm (fun ω ↦ (N : ℝ)⁻¹ * centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ≤
        2.5 * c * critPolyConst d * M * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.logb 2 (N : ℝ)) ^ ((d : ℝ) / 2 + 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hm : 1 ≤ Nat.log 2 n := (show 1 = Nat.log 2 2 by decide) ▸ Nat.log_mono_right hn
  refine cube_subg_le_of_psi (polyDelta_zero d (Nat.log 2 n) ((d : ℝ) / 2))
    (polyDelta_mono hm (div_pos hd_pos two_pos)) (polyDelta_sum_le hn) hX ?_
  calc 10 * (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ * psiFunc M φ _ _)
      = 2.5 * (4 * (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)⁻¹ * psiFunc M φ _ _)) := by ring
    _ ≤ 2.5 * (c * critPolyConst d * M * ((rectOne (fun _ : Fin d ↦ n)).card : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.logb 2 ((rectOne (fun _ : Fin d ↦ n)).card : ℝ)) ^ ((d : ℝ) / 2 + 1)) :=
        mul_le_mul_of_nonneg_left (poly_eq_psiFunc_bound hn hc hX hφ) (by norm_num)
    _ = _ := by ring

end PolynomialCritical

/-! ### Stretched-exponential weak dependence -/

section StretchedExponential

private noncomputable def stretchedExpDelta (d k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.floor ((2 : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2))

private lemma stretchedExpDelta_zero (d : ℕ) : stretchedExpDelta d 0 = 0 := by
  simp [stretchedExpDelta]

private lemma stretchedExpDelta_mono (d : ℕ) : Monotone (stretchedExpDelta d) := fun a b hab ↦ by
  by_cases ha : a = 0
  · simp [stretchedExpDelta, ha]
  · have hb : b ≠ 0 := by omega
    simp only [stretchedExpDelta, ha, hb, ↓reduceIte]
    have hsqrt2 : 0 ≤ Real.sqrt 2 - 1 :=
      sub_nonneg.mpr (Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2))
    have hpow : (2 : ℝ) ^ ((a : ℝ) / 2) ≤ (2 : ℝ) ^ ((b : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
    exact Nat.floor_mono
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hsqrt2) (by positivity))

private lemma stretched_exp_psiFunc_bound {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {γ η c : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hc : 1 ≤ c)
    {p' : ℝ≥0∞} {M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P p' M φ) (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * Real.exp (-γ * r ^ η)) :
    (∑ k ∈ Finset.Icc 1 (rectMaxLog (fun _ : Fin d ↦ n)),
      (stretchedExpDelta d k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / (4 * (d : ℝ) ^ 2)) ∧
    10 * (((n ^ d : ℕ) : ℝ)⁻¹ * psiFunc M φ (stretchedExpDelta d) (fun _ : Fin d ↦ n)) ≤
      c * M * stretchedExpConst d γ η * ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_one.symm ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have hsqrt2_sub : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hsqrt2_gt1
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hq_geom : q / (1 - q) = 1 / (Real.sqrt 2 - 1) := by
    dsimp only [q]; have h1 := hsqrt2_pos.ne'; have h2 := hsqrt2_sub.ne'; field_simp
  have hδ_sum : ∑ k ∈ Finset.Icc 1 (rectMaxLog (fun _ : Fin d ↦ n)),
      (stretchedExpDelta d k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / (4 * (d : ℝ) ^ 2) := by
    rw [rectMaxLog_cube]
    calc ∑ k ∈ Finset.Icc 1 (Nat.log 2 n), (stretchedExpDelta d k : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
        ≤ ∑ k ∈ Finset.Icc 1 (Nat.log 2 n),
            ((2 : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2)) *
              (2 : ℝ) ^ (-(k : ℤ)) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (by
            have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
            simp only [stretchedExpDelta, hk0, ↓reduceIte]; exact Nat.floor_le (by positivity))
            (by positivity)
      _ = ((Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 (Nat.log 2 n), q ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hpow_q : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℤ)) = q ^ k := by
            rw [← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)), Int.cast_neg, Int.cast_natCast,
              ← Real.rpow_add (by norm_num),
              show (k : ℝ) / 2 + -(k : ℝ) = -(1 / 2 : ℝ) * (k : ℝ) by ring,
              Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_neg (by norm_num),
              ← Real.sqrt_eq_rpow]
          rw [← hpow_q]; ring
      _ ≤ ((Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2)) * (q / (1 - q)) := mul_le_mul_of_nonneg_left
          (geom_sum_Icc_le_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hsqrt2_gt1) _)
          (by positivity)
      _ = 1 / (4 * (d : ℝ) ^ 2) := by
          rw [hq_geom]; have hne : Real.sqrt 2 - 1 ≠ 0 := hsqrt2_sub.ne'; field_simp
  refine ⟨hδ_sum, ?_⟩
  let a₀ : ℝ := (Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2 * Real.sqrt 2)
  let K : ℕ := Nat.ceil ((d : ℝ) / η) + 1
  let r : ℝ := (2 : ℝ) ^ (((d : ℝ) - (K : ℝ) * η) / 2)
  have ha₀_pos : 0 < a₀ := by positivity
  have hKη : (d : ℝ) < (K : ℝ) * η := (div_lt_iff₀ hη).mp <| by
    have := Nat.le_ceil ((d : ℝ) / η)
    have hcast : (K : ℝ) = (Nat.ceil ((d : ℝ) / η) : ℝ) + 1 := by push_cast [K]; rfl
    linarith
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hδ_low : ∀ k : ℕ, 1 ≤ k →
      a₀ * (Real.sqrt 2) ^ k ≤ (stretchedExpDelta d (k - 1) : ℝ) + 1 := fun k hk ↦ by
    rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
    · rw [← hk1, Nat.sub_self, stretchedExpDelta_zero, Nat.cast_zero, zero_add, pow_one]
      rw [show a₀ * Real.sqrt 2 = (Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2) by
        dsimp only [a₀]; field_simp, div_le_one (by positivity)]
      have hsqrt2_lt2 : Real.sqrt 2 < 2 :=
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hd_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 d (NeZero.pos d)
      linarith
    · have hk1_ne : k - 1 ≠ 0 := by omega
      have hlt : (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) * (Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2) <
          (stretchedExpDelta d (k - 1) : ℝ) + 1 := by
        simp only [stretchedExpDelta, hk1_ne, ↓reduceIte]; exact Nat.lt_floor_add_one _
      have heq : a₀ * (Real.sqrt 2) ^ k =
          (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) * (Real.sqrt 2 - 1) / (4 * (d : ℝ) ^ 2) := by
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
        have hsqrt_pow : (Real.sqrt 2) ^ k = (2 : ℝ) ^ ((k : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) k,
            ← Real.rpow_mul (by norm_num)]; congr 1; ring
        rw [hsqrt_pow, hk_cast, sub_div, Real.rpow_sub (by norm_num), ← Real.sqrt_eq_rpow]
        dsimp only [a₀]; field_simp
      linarith
  have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log 2 n + 1),
      M * φ ((stretchedExpDelta d (k - 1) : ℝ) + 1) *
          Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
        c * M * ((K.factorial : ℝ) / (γ * a₀ ^ η) ^ K) * r ^ k := fun k hk ↦ by
    have hr1 : (1 : ℝ) ≤ (stretchedExpDelta d (k - 1) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (stretchedExpDelta d (k - 1))]
    have hexp_le : Real.exp (-γ * ((stretchedExpDelta d (k - 1) : ℝ) + 1) ^ η) ≤
        Real.exp (-γ * (a₀ * (Real.sqrt 2) ^ k) ^ η) := Real.exp_le_exp.mpr <| by
      have hrpow := Real.rpow_le_rpow (by positivity) (hδ_low k (Finset.mem_Icc.mp hk).1) hη.le
      nlinarith
    have hx_eq : γ * (a₀ * (Real.sqrt 2) ^ k) ^ η = γ * a₀ ^ η * ((2 : ℝ) ^ (η / 2)) ^ k := by
      rw [Real.mul_rpow ha₀_pos.le (pow_nonneg hsqrt2_pos.le k),
        pow_rpow_comm hsqrt2_pos.le k η, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
        show (1 / 2 : ℝ) * η = η / 2 by ring, mul_assoc]
    let x : ℝ := γ * a₀ ^ η * ((2 : ℝ) ^ (η / 2)) ^ k
    have hx_pos : 0 < x := by positivity
    have hexp_fac : Real.exp (-x) ≤ (K.factorial : ℝ) / x ^ K := by
      have hfac := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos K) :
        (0 : ℝ) < K.factorial)).mp (Real.pow_div_factorial_le_exp x hx_pos.le K)
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx_pos K), one_mul]
      linarith
    have hcard_le : Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
        ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k :=
      (sqrt_card_inter_cube_le d n k).trans_eq <| by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
    have hprod_eq : ((K.factorial : ℝ) / x ^ K) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k =
        ((K.factorial : ℝ) / (γ * a₀ ^ η) ^ K) * r ^ k := by
      have h1 : (((2 : ℝ) ^ (η / 2)) ^ k) ^ K = (2 : ℝ) ^ (η / 2 * (k : ℝ) * (K : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (η / 2)) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast _ K, ← Real.rpow_mul (by norm_num)]
      have h2 : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k = (2 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) := by
        rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
      have h3 : r ^ k = (2 : ℝ) ^ (((d : ℝ) - (K : ℝ) * η) / 2 * (k : ℝ)) := by
        dsimp only [r]; rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
      dsimp only [x]; rw [mul_pow, h1, h2, h3]
      calc ((K.factorial : ℝ) / ((γ * a₀ ^ η) ^ K * (2 : ℝ) ^ (η / 2 * (k : ℝ) * (K : ℝ)))) *
            (2 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
          = ((K.factorial : ℝ) / (γ * a₀ ^ η) ^ K) * ((2 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) /
              (2 : ℝ) ^ (η / 2 * (k : ℝ) * (K : ℝ))) := by ring
        _ = ((K.factorial : ℝ) / (γ * a₀ ^ η) ^ K) *
              (2 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ) - η / 2 * (k : ℝ) * (K : ℝ)) := by
            rw [← Real.rpow_sub (by norm_num)]
        _ = _ := by congr 2; ring
    have hM := hX.M_nonneg
    have hφ_le : M * φ ((stretchedExpDelta d (k - 1) : ℝ) + 1) ≤ c * M * Real.exp (-x) :=
      (mul_le_mul_of_nonneg_left (hφ _ hr1) hM).trans <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by linarith)) hM).trans_eq
          (by dsimp only [x]; rw [← hx_eq, neg_mul, ← mul_assoc, mul_comm M c])
    exact (mul_le_mul hφ_le hcard_le (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) hM) (Real.exp_pos _).le)).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_fac (mul_nonneg (by linarith) hM))
        (by positivity)).trans_eq (by rw [mul_assoc (c * M), hprod_eq]; ring)
  have hsum : ∑ k ∈ Finset.Icc 1 (Nat.log 2 n + 1),
      M * φ ((stretchedExpDelta d (k - 1) : ℝ) + 1) *
        Real.sqrt ((dyadicCellZero k ∩ rectZero (fun _ : Fin d ↦ n)).card : ℝ) ≤
      c * M * (((K.factorial : ℝ) / (γ * a₀ ^ η) ^ K) * (r / (1 - r))) :=
    ((Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum])).trans
      ((mul_le_mul_of_nonneg_left (geom_sum_Icc_le_of_lt_one (by positivity) hr_lt1 _)
        (mul_nonneg (mul_nonneg (by linarith) hX.M_nonneg) (by positivity))).trans_eq (by ring))
  have hN_pos : (0 : ℝ) < ((n ^ d : ℕ) : ℝ) := by positivity
  have h2M : 2 * M ≤ 2 * (c * M) := by nlinarith [hX.M_nonneg]
  rw [mul_inv_card_psiFunc_cube]
  calc (2 * 10) * (((n ^ d : ℕ) : ℝ)⁻¹ * Real.sqrt ((n ^ d : ℕ) : ℝ)) * _
      ≤ 20 * (((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
          (c * M * (2 + ((K.factorial : ℝ) / (γ * a₀ ^ η) ^ K) * (r / (1 - r)))) := by
        rw [inv_mul_sqrt_eq_rpow_neg_half hN_pos, show (2 * 10 : ℝ) = 20 by norm_num]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = c * M * stretchedExpConst d γ η * ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [stretchedExpConst_def]; dsimp only; ring

/-- Stretched-exponential $L^p$ moment rate ($2 \le p < \infty$) for normalized centered sums over
the $d$-dimensional hypercube `rectOne (fun _ ↦ n)` with explicit constant
`stretchedExpConst d γ η` and factor `Real.sqrt p`. -/
theorem cor_specific_rates_stretched_exp_lp {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {γ η c p M : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hc : 1 ≤ c) (hp : (2 : ℝ) ≤ p)
    {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P (ENNReal.ofReal p) M φ)
    (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * Real.exp (-γ * r ^ η)) :
    lpNorm (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ * centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω)
      (ENNReal.ofReal p) P ≤
      c * M * stretchedExpConst d γ η * Real.sqrt p * ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hδ_sum, hpsi⟩ := stretched_exp_psiFunc_bound hn hγ hη hc hX hφ
  have hnn : 0 ≤ psiFunc M φ (stretchedExpDelta d) (fun _ : Fin d ↦ n) :=
    psiFunc_nonneg_of_mul_phi_nonneg hX.M_nonneg fun _ _ ↦ hX.mul_phi_nonneg (by positivity)
  have hpsi_nn : 0 ≤ ((n ^ d : ℕ) : ℝ)⁻¹ *
      psiFunc M φ (stretchedExpDelta d) (fun _ : Fin d ↦ n) := by positivity
  have h4 := cube_lp_le_of_psi (B := c * M * stretchedExpConst d γ η *
      ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (stretchedExpDelta_zero d) (stretchedExpDelta_mono d) hδ_sum hp hX
    (by rw [card_rectOne_cube]; linarith)
  rw [card_rectOne_cube] at h4
  exact h4.trans_eq (by ring)

/-- Stretched-exponential sub-Gaussian rate for normalized centered sums over the $d$-dimensional
hypercube `rectOne (fun _ ↦ n)` with explicit constant `stretchedExpConst d γ η`. -/
theorem cor_specific_rates_stretched_exp_subg {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {γ η c M : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hc : 1 ≤ c)
    {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P ⊤ M φ)
    (hφ : ∀ r : ℝ, 1 ≤ r → φ r ≤ c * Real.exp (-γ * r ^ η)) :
    IsSubgaussian (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ *
      centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ∧
      subgaussianNorm (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ *
        centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ≤
        c * M * stretchedExpConst d γ η * ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hδ_sum, hpsi⟩ := stretched_exp_psiFunc_bound hn hγ hη hc hX hφ
  have hres := cube_subg_le_of_psi (B := c * M * stretchedExpConst d γ η *
      ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (stretchedExpDelta_zero d) (stretchedExpDelta_mono d) hδ_sum hX
    (by rw [card_rectOne_cube]; exact hpsi)
  rw [card_rectOne_cube] at hres
  exact hres

universe u

/-- Combined existential stretched-exponential rate bound providing a single constant `C > 0` for
both the $L^p$ ($2 \le p < \infty$, with factor `Real.sqrt p`) and sub-Gaussian regimes at
universe `u`. -/
theorem cor_specific_rates_stretched_exp_exists {d : ℕ} [NeZero d] {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 2 ≤ n → ∀ {c p M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ},
        1 ≤ c → (2 : ℝ) ≤ p → IsWeakDep X P (ENNReal.ofReal p) M φ →
          (∀ r : ℝ, 1 ≤ r → φ r ≤ c * Real.exp (-γ * r ^ η)) →
          lpNorm (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ * centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω)
            (ENNReal.ofReal p) P ≤
            c * M * C * Real.sqrt p * ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 2 ≤ n → ∀ {c M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ},
        1 ≤ c → IsWeakDep X P ⊤ M φ →
          (∀ r : ℝ, 1 ≤ r → φ r ≤ c * Real.exp (-γ * r ^ η)) →
          IsSubgaussian (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ *
            centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ∧
            subgaussianNorm (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ *
              centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ≤
              c * M * C * ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine ⟨stretchedExpConst d γ η, stretchedExpConst_pos hγ hη, ?_, ?_⟩
  · intro Ω instΩ P instP n hn c p M φ X hc hp hX hφ
    exact cor_specific_rates_stretched_exp_lp hn hγ hη hc hp hX hφ
  · intro Ω instΩ P instP n hn c M φ X hc hX hφ
    exact cor_specific_rates_stretched_exp_subg hn hγ hη hc hX hφ

/-- Existential form of `cor_specific_rates_stretched_exp_lp` (fixed universe `u` for `Ω`). -/
theorem cor_specific_rates_stretched_exp_lp_exists {d : ℕ} [NeZero d] {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 2 ≤ n → ∀ {c p M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ},
        1 ≤ c → (2 : ℝ) ≤ p → IsWeakDep X P (ENNReal.ofReal p) M φ →
          (∀ r : ℝ, 1 ≤ r → φ r ≤ c * Real.exp (-γ * r ^ η)) →
          lpNorm (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ * centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω)
            (ENNReal.ofReal p) P ≤
            c * M * C * Real.sqrt p * ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
  let ⟨C, hC, hlp, _⟩ := cor_specific_rates_stretched_exp_exists (d := d) hγ hη
  ⟨C, hC, hlp⟩

/-- Existential form of `cor_specific_rates_stretched_exp_subg` (fixed universe `u` for `Ω`). -/
theorem cor_specific_rates_stretched_exp_subg_exists {d : ℕ} [NeZero d] {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 2 ≤ n → ∀ {c M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ},
        1 ≤ c → IsWeakDep X P ⊤ M φ →
          (∀ r : ℝ, 1 ≤ r → φ r ≤ c * Real.exp (-γ * r ^ η)) →
          IsSubgaussian (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ *
            centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ∧
            subgaussianNorm (fun ω ↦ ((n ^ d : ℕ) : ℝ)⁻¹ *
              centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) P ≤
              c * M * C * ((n ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
  let ⟨C, hC, _, hsg⟩ := cor_specific_rates_stretched_exp_exists (d := d) hγ hη
  ⟨C, hC, hsg⟩

end StretchedExponential

end Papers.arxiv_2306_16403
