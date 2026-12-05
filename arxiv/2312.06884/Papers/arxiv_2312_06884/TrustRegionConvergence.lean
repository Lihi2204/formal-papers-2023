module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trust-Region Global First-Order Convergence and Shifted-Solve Monotonicity

Formalization of the trust-region global first-order convergence framework and shifted positive
definite solve bounds for Section 3.2 of Johannes J. Brust and Philip E. Gill,
*"An $LDL^T$ Trust-Region Quasi-Newton Method"*, `arXiv:2312.06884v1`, under standard Lean axioms.

## Main declarations

- **Taylor and quadratic-model approximation bounds**:
  `abs_taylor_firstOrder_le`, `abs_trPredDec_add_inner_le`, `abs_actual_sub_trPredDec_le`.
- **General trust-region global first-order convergence** (Burdakov–Gong–Yuan–Zikrin 2016
  generalized step-bound framework): `tendsto_liminf_grad_zero_of_trustRegion`, establishing
  `liminf_{k → ∞} ‖grad (x_k)‖ = 0` under `‖s_k‖ ≤ β Δ_k` (`1 ≤ β`), Cauchy decrease, `c₁ < c₅`,
  and `c₂ < 1`.
- **Spectral step-norm and predicted-decrease bounds for shifted SPD solves**:
  `norm_shifted_le_of_posDef`, `trPredDec_shifted_ge_of_posDef`.

## Source correspondence

- `article.tex` (`arXiv:2312.06884v1`), Section 2.5 (Algorithm 3,
  lines 342–354) and Section 3.2 (`\label{sec:conv}`, lines 571–575):
  `tendsto_liminf_grad_zero_of_trustRegion`, `norm_shifted_le_of_posDef`,
  `trPredDec_shifted_ge_of_posDef`.
-/

public section

namespace Papers.arxiv_2312_06884

open Optimization Filter Matrix Set
open scoped Topology RealInnerProductSpace

/-! ### 1. First-Order Taylor and Quadratic-Model Approximation Bounds -/

section ApproximationBounds

/-- First-order Taylor remainder bound for a `C¹` objective with `L`-Lipschitz gradient on
`EuclideanSpace ℝ (Fin n)`. -/
theorem abs_taylor_firstOrder_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, HasGradientAt f (grad x) x) {L : ℝ}
    (hLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖) (x s : EuclideanSpace ℝ (Fin n)) :
    |f (x + s) - f x - ⟪grad x, s⟫| ≤ (L / 2) * ‖s‖ ^ 2 := by
  let r : ℝ → ℝ := fun t ↦ f (x + t • s) - f x - t * ⟪grad x, s⟫
  let dr : ℝ → ℝ := fun t ↦ ⟪grad (x + t • s) - grad x, s⟫
  have hr : ∀ t : ℝ, HasDerivAt r (dr t) t := by
    intro t
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const s).const_add x
    have hf_line : HasDerivAt (fun τ : ℝ ↦ f (x + τ • s)) ⟪grad (x + t • s), s⟫ t := by
      have hfd := (hf (x + t • s)).hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * ⟪grad x, s⟫) ⟪grad x, s⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪grad x, s⟫
    refine ((hf_line.sub_const (f x)).sub hlin).congr_deriv ?_
    change ⟪grad (x + t • s), s⟫ - ⟪grad x, s⟫ = dr t
    rw [← inner_sub_left]
  let bnd : ℝ → ℝ := fun t ↦ (L / 2) * ‖s‖ ^ 2 * t ^ 2
  let bnd' : ℝ → ℝ := fun t ↦ L * ‖s‖ ^ 2 * t
  have hbnd : ∀ t : ℝ, HasDerivAt bnd (bnd' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hsq.const_mul ((L / 2) * ‖s‖ ^ 2) using 1
    simp only [bnd']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖dr t‖ ≤ bnd' t := by
    intro t ht
    have hcs : ‖dr t‖ ≤ ‖grad (x + t • s) - grad x‖ * ‖s‖ := by
      simpa only [dr, Real.norm_eq_abs] using abs_real_inner_le_norm (grad (x + t • s) - grad x) s
    have hgrad : ‖grad (x + t • s) - grad x‖ ≤ L * ‖t • s‖ := by
      simpa only [add_sub_cancel_left] using hLip (x + t • s) x
    calc
      ‖dr t‖ ≤ (L * ‖t • s‖) * ‖s‖ :=
        le_trans hcs (mul_le_mul_of_nonneg_right hgrad (norm_nonneg s))
      _ = L * (|t| * ‖s‖) * ‖s‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = L * ‖s‖ ^ 2 * t := by rw [abs_of_nonneg ht.1]; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hr t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hr t).hasDerivWithinAt)
    (by simp [r, bnd]) hbnd hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [r, bnd, one_smul, one_mul, one_pow, mul_one, Real.norm_eq_abs] using hres

/-- Quadratic term bound `|trPredDec B g s + ⟪g, s⟫| ≤ (M / 2) * ‖s‖²` under spectral norm
bound `‖B‖₂ ≤ M`. -/
theorem abs_trPredDec_add_inner_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {M : ℝ} (hB_norm : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ M)
    (g s : EuclideanSpace ℝ (Fin n)) :
    |trPredDec B g.ofLp s.ofLp + ⟪g, s⟫| ≤ (M / 2) * ‖s‖ ^ 2 := by
  have htr : trPredDec B g.ofLp s.ofLp + ⟪g, s⟫ =
      -(1 / 2 : ℝ) * ⟪s, B.toEuclideanLin.toContinuousLinearMap s⟫ := by
    rw [trPredDec_eq_neg_dotProduct_sub]
    have hgs : ⟪g, s⟫ = dotProduct g.ofLp s.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hsBs : ⟪s, B.toEuclideanLin.toContinuousLinearMap s⟫ =
        dotProduct s.ofLp (B *ᵥ s.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [hgs, hsBs]; ring
  rw [htr, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcs : |⟪s, B.toEuclideanLin.toContinuousLinearMap s⟫| ≤ M * ‖s‖ ^ 2 := by
    calc |⟪s, B.toEuclideanLin.toContinuousLinearMap s⟫|
        ≤ ‖s‖ * ‖B.toEuclideanLin.toContinuousLinearMap s‖ := abs_real_inner_le_norm s _
      _ ≤ ‖s‖ * (‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖s‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ s) (norm_nonneg s)
      _ ≤ ‖s‖ * (M * ‖s‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg s))
            (norm_nonneg s)
      _ = M * ‖s‖ ^ 2 := by ring
  linarith

/-- Combined discrepancy bound between actual objective reduction `f x - f (x + s)` and quadratic
predicted decrease `trPredDec B (grad x) s`. -/
theorem abs_actual_sub_trPredDec_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, HasGradientAt f (grad x) x) {L : ℝ}
    (hLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    (B : Matrix (Fin n) (Fin n) ℝ) {M : ℝ}
    (hB_norm : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ M)
    (x s : EuclideanSpace ℝ (Fin n)) :
    |f (x + s) - f x + trPredDec B (grad x).ofLp s.ofLp| ≤ ((L + M) / 2) * ‖s‖ ^ 2 := by
  have hsum : f (x + s) - f x + trPredDec B (grad x).ofLp s.ofLp =
      (f (x + s) - f x - ⟪grad x, s⟫) +
        (trPredDec B (grad x).ofLp s.ofLp + ⟪grad x, s⟫) := by ring
  rw [hsum]
  have htaylor := abs_taylor_firstOrder_le hf hLip x s
  have hmodel := abs_trPredDec_add_inner_le B hB_norm (grad x) s
  have htri := (abs_add_le _ _).trans (add_le_add htaylor hmodel)
  linarith

end ApproximationBounds

/-! ### 2. General Trust-Region Global First-Order Convergence -/

section TrustRegionGlobalConvergence

/-- Global first-order trust-region convergence theorem: for any `C¹` objective `f` bounded below
with `L`-Lipschitz gradient, uniform Hessian spectral norm bound `‖B_k‖₂ ≤ M` (`0 < M`),
generalized trust-region step bound `‖s_k‖ ≤ β Δ_k` (`1 ≤ β`), Cauchy predicted decrease, and
step/radius thresholds satisfying `0 < c₁ < c₅ ≤ c₆ ≤ c₂ < 1`, `1 < c₄`, and `0 < c₇ < 1`,
the gradient norm satisfies `liminf_{k → ∞} ‖grad (x_k)‖ = 0`. -/
theorem tendsto_liminf_grad_zero_of_trustRegion {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, HasGradientAt f (grad x) x) (hbdd : BddBelow (Set.range f))
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {x s : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ} {Δ : ℕ → ℝ}
    {c1 c2 c3 c4 c5 c6 c7 M β κ : ℝ}
    (hΔ0 : 0 < Δ 0) (hc1 : 0 < c1) (hc15 : c1 < c5) (hc56 : c5 ≤ c6) (hc62 : c6 ≤ c2)
    (hc2 : c2 < 1) (hc4 : 1 < c4)
    (hc7 : 0 < c7) (hc7_lt : c7 < 1) (hM : 0 < M) (hβ : 1 ≤ β) (hκ : 0 < κ)
    (hB_norm : ∀ k, ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ M)
    (hs_feas : ∀ k, ‖s k‖ ≤ β * Δ k)
    (hCauchy : ∀ k, κ * ‖grad (x k)‖ * min (Δ k) (‖grad (x k)‖ / M) ≤
      trPredDec (B k) (grad (x k)).ofLp (s k).ofLp)
    (hx_step : ∀ k,
      let pred := trPredDec (B k) (grad (x k)).ofLp (s k).ofLp
      let ρ := (f (x k) - f (x k + s k)) / pred
      x (k + 1) = if 0 < pred ∧ c1 < ρ then x k + s k else x k)
    (hΔ_step : ∀ k,
      let pred := trPredDec (B k) (grad (x k)).ofLp (s k).ofLp
      let ρ := (f (x k) - f (x k + s k)) / pred
      Δ (k + 1) =
        if c2 < ρ then (if ‖s k‖ ≤ c3 * Δ k then Δ k else c4 * Δ k)
        else if c5 ≤ ρ ∧ ρ ≤ c6 then Δ k else c7 * Δ k) :
    (∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, ‖grad (x k)‖ < ε) ∧
      Filter.liminf (fun k ↦ ‖grad (x k)‖) Filter.atTop = 0 := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hK_nn : 0 ≤ (L + M) * β ^ 2 := mul_nonneg (by linarith) (sq_nonneg β)
  have hΔ_pos : ∀ k, 0 < Δ k := fun k ↦ by
    induction k with
    | zero => exact hΔ0
    | succ k ih =>
      rw [hΔ_step k]; dsimp only
      split_ifs
      · exact ih
      · exact mul_pos (lt_trans zero_lt_one hc4) ih
      · exact ih
      · exact mul_pos hc7 ih
  have hf_antitone : ∀ k, f (x (k + 1)) ≤ f (x k) := fun k ↦ by
    rw [hx_step k]; dsimp only
    split_ifs with hacc
    · rcases hacc with ⟨hpred, hρ⟩
      have hpos : 0 < (f (x k) - f (x k + s k)) /
          trPredDec (B k) (grad (x k)).ofLp (s k).ofLp := lt_trans hc1 hρ
      rw [lt_div_iff₀ hpred, zero_mul, sub_pos] at hpos; exact hpos.le
    · exact le_rfl
  have hf_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → f (x j) ≤ f (x i) := fun i j hij ↦ by
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact (hf_antitone _).trans ih
  have hmain : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, ‖grad (x k)‖ < ε := by
    intro ε hε N
    by_contra hno; push Not at hno
    set K := (L + M) * β ^ 2
    set δ : ℝ := min (ε / M) ((1 - c2) * κ * ε / (K + 1))
    have hδ_pos : 0 < δ :=
      lt_min (div_pos hε hM) (div_pos (mul_pos (mul_pos (sub_pos.mpr hc2) hκ) hε) (by linarith))
    have hpred_pos_of_ge : ∀ k ≥ N, 0 < trPredDec (B k) (grad (x k)).ofLp (s k).ofLp := by
      intro k hkN
      have hg_ge : ε ≤ ‖grad (x k)‖ := hno k hkN
      have hmin_pos : 0 < min (Δ k) (‖grad (x k)‖ / M) :=
        lt_min (hΔ_pos k) (div_pos (lt_of_lt_of_le hε hg_ge) hM)
      exact lt_of_lt_of_le (mul_pos (mul_pos hκ (lt_of_lt_of_le hε hg_ge)) hmin_pos) (hCauchy k)
    have hgood_of_le : ∀ k ≥ N, Δ k ≤ δ →
        c2 < (f (x k) - f (x k + s k)) / trPredDec (B k) (grad (x k)).ofLp (s k).ofLp := by
      intro k hkN hkΔ
      have hg_ge : ε ≤ ‖grad (x k)‖ := hno k hkN
      have hmin_eq : min (Δ k) (‖grad (x k)‖ / M) = Δ k :=
        min_eq_left (hkΔ.trans ((min_le_left _ _).trans (div_le_div_of_nonneg_right hg_ge hM.le)))
      have hpred_lb : κ * ε * Δ k ≤ trPredDec (B k) (grad (x k)).ofLp (s k).ofLp := by
        have hc := hCauchy k; rw [hmin_eq] at hc
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg_ge hκ.le) (hΔ_pos k).le).trans hc
      have hpred_pos : 0 < trPredDec (B k) (grad (x k)).ofLp (s k).ofLp := hpred_pos_of_ge k hkN
      have hdiff_abs : |f (x k + s k) - f (x k) +
          trPredDec (B k) (grad (x k)).ofLp (s k).ofLp| ≤ (K / 2) * (Δ k) ^ 2 := by
        have habs := abs_actual_sub_trPredDec_le hf hLip (B k) (hB_norm k) (x k) (s k)
        have hsq : ‖s k‖ ^ 2 ≤ β ^ 2 * (Δ k) ^ 2 := by
          have hmul_pos : 0 ≤ β * Δ k := mul_nonneg hβ_pos.le (hΔ_pos k).le
          nlinarith [hs_feas k, norm_nonneg (s k)]
        calc |f (x k + s k) - f (x k) + trPredDec (B k) (grad (x k)).ofLp (s k).ofLp|
            ≤ ((L + M) / 2) * ‖s k‖ ^ 2 := habs
          _ ≤ ((L + M) / 2) * (β ^ 2 * (Δ k) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by linarith)
          _ = (K / 2) * (Δ k) ^ 2 := by dsimp only [K]; ring
      have herr : 1 - (f (x k) - f (x k + s k)) /
          trPredDec (B k) (grad (x k)).ofLp (s k).ofLp < 1 - c2 := by
        have h1_eq : 1 - (f (x k) - f (x k + s k)) /
            trPredDec (B k) (grad (x k)).ofLp (s k).ofLp =
            (f (x k + s k) - f (x k) + trPredDec (B k) (grad (x k)).ofLp (s k).ofLp) /
              trPredDec (B k) (grad (x k)).ofLp (s k).ofLp := by
          field_simp [hpred_pos.ne']; ring
        rw [h1_eq]
        calc (f (x k + s k) - f (x k) + trPredDec (B k) (grad (x k)).ofLp (s k).ofLp) /
              trPredDec (B k) (grad (x k)).ofLp (s k).ofLp
            ≤ |f (x k + s k) - f (x k) + trPredDec (B k) (grad (x k)).ofLp (s k).ofLp| /
              trPredDec (B k) (grad (x k)).ofLp (s k).ofLp :=
              div_le_div_of_nonneg_right (le_abs_self _) hpred_pos.le
          _ ≤ ((K / 2) * (Δ k) ^ 2) / (κ * ε * Δ k) :=
              div_le_div₀ (by positivity) hdiff_abs (mul_pos (mul_pos hκ hε) (hΔ_pos k)) hpred_lb
          _ = (K / 2) * Δ k / (κ * ε) := by
              have hΔk : Δ k ≠ 0 := (hΔ_pos k).ne'
              field_simp [hΔk, hκ.ne', hε.ne']
          _ ≤ (K / 2) * δ / (κ * ε) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hkΔ (by linarith)) (mul_pos hκ hε).le
          _ ≤ (K / 2) * ((1 - c2) * κ * ε / (K + 1)) / (κ * ε) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)) (mul_pos hκ hε).le
          _ < 1 - c2 := by
              have hval : (K / 2) * ((1 - c2) * κ * ε / (K + 1)) / (κ * ε) =
                  (1 - c2) * (K / (2 * (K + 1))) := by
                have hden : K + 1 ≠ 0 := by linarith
                field_simp [hden, hκ.ne', hε.ne']
              rw [hval]
              have hfrac : K / (2 * (K + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
              nlinarith [sub_pos.mpr hc2]
      linarith
    set ΔMin : ℝ := min (Δ N) (c7 * δ)
    have hΔMin_pos : 0 < ΔMin := lt_min (hΔ_pos N) (mul_pos hc7 hδ_pos)
    have hΔ_lb : ∀ k ≥ N, ΔMin ≤ Δ k := by
      intro k hkN
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
      induction m with
      | zero => exact min_le_left _ _
      | succ m ih =>
        rw [← Nat.add_assoc]
        have ih' := ih (Nat.le_add_right N m)
        by_cases hmδ : Δ (N + m) ≤ δ
        · have hρ := hgood_of_le (N + m) (Nat.le_add_right N m) hmδ
          rw [hΔ_step (N + m)]; dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ (h hρ).elim]
          split_ifs
          · exact ih'
          · exact ih'.trans (le_mul_of_one_le_left (hΔ_pos _).le hc4.le)
        · push Not at hmδ
          rw [hΔ_step (N + m)]; dsimp only
          split_ifs
          · exact ih'
          · exact ih'.trans (le_mul_of_one_le_left (hΔ_pos _).le hc4.le)
          · exact ih'
          · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hmδ.le hc7.le)
    obtain ⟨fLow, hfLow⟩ := hbdd
    have hinf_acc : ∀ M0 ≥ N, ∃ k ≥ M0,
        0 < trPredDec (B k) (grad (x k)).ofLp (s k).ofLp ∧
        c1 < (f (x k) - f (x k + s k)) / trPredDec (B k) (grad (x k)).ofLp (s k).ofLp := by
      intro M0 hM0N
      by_contra hnone; push Not at hnone
      have hΔ_shrink : ∀ j : ℕ, Δ (M0 + j) ≤ c7 ^ j * Δ M0 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← Nat.add_assoc]
          have hgeN : N ≤ M0 + j := le_trans hM0N (Nat.le_add_right M0 j)
          have hpred_pos := hpred_pos_of_ge (M0 + j) hgeN
          have hρ_le_c1 : (f (x (M0 + j)) - f (x (M0 + j) + s (M0 + j))) /
              trPredDec (B (M0 + j)) (grad (x (M0 + j))).ofLp (s (M0 + j)).ofLp ≤ c1 :=
            hnone (M0 + j) (Nat.le_add_right M0 j) hpred_pos
          have hρ_not_c2 : ¬ (c2 < (f (x (M0 + j)) - f (x (M0 + j) + s (M0 + j))) /
              trPredDec (B (M0 + j)) (grad (x (M0 + j))).ofLp (s (M0 + j)).ofLp) := by
            linarith
          have hρ_not_mid : ¬ (c5 ≤ (f (x (M0 + j)) - f (x (M0 + j) + s (M0 + j))) /
              trPredDec (B (M0 + j)) (grad (x (M0 + j))).ofLp (s (M0 + j)).ofLp ∧
              (f (x (M0 + j)) - f (x (M0 + j) + s (M0 + j))) /
                trPredDec (B (M0 + j)) (grad (x (M0 + j))).ofLp (s (M0 + j)).ofLp ≤ c6) := by
            rintro ⟨hρ5, -⟩; linarith
          have hstep_eq : Δ (M0 + j + 1) = c7 * Δ (M0 + j) := by
            rw [hΔ_step (M0 + j)]; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ (hρ_not_c2 h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hρ_not_mid h).elim]
          rw [hstep_eq, pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left ih hc7.le
      have htend : Tendsto (fun j : ℕ ↦ c7 ^ j * Δ M0) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc7.le hc7_lt).mul_const (Δ M0)
      obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hΔMin_pos)).exists
      have hle_j : ΔMin ≤ Δ (M0 + j) := hΔ_lb (M0 + j) (le_trans hM0N (Nat.le_add_right M0 j))
      linarith [hΔ_shrink j]
    set η : ℝ := c1 * κ * ε * min ΔMin (ε / M)
    have hη_pos : 0 < η :=
      mul_pos (mul_pos (mul_pos hc1 hκ) hε) (lt_min hΔMin_pos (div_pos hε hM))
    have hacc_drop : ∀ k ≥ N,
        0 < trPredDec (B k) (grad (x k)).ofLp (s k).ofLp →
        c1 < (f (x k) - f (x k + s k)) / trPredDec (B k) (grad (x k)).ofLp (s k).ofLp →
        f (x (k + 1)) ≤ f (x k) - η := by
      intro k hkN hpred hρ
      have hg_ge : ε ≤ ‖grad (x k)‖ := hno k hkN
      have hΔ_ge : ΔMin ≤ Δ k := hΔ_lb k hkN
      have hmin_ge : min ΔMin (ε / M) ≤ min (Δ k) (‖grad (x k)‖ / M) :=
        min_le_min hΔ_ge (div_le_div_of_nonneg_right hg_ge hM.le)
      have hpred_ge : κ * ε * min ΔMin (ε / M) ≤
          trPredDec (B k) (grad (x k)).ofLp (s k).ofLp := by
        have hc := hCauchy k
        have hle1 : κ * ε * min ΔMin (ε / M) ≤ κ * ‖grad (x k)‖ * min (Δ k) (‖grad (x k)‖ / M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg_ge hκ.le) hmin_ge
            (le_min hΔMin_pos.le (div_nonneg hε.le hM.le)) (mul_nonneg hκ.le (norm_nonneg _))
        exact hle1.trans hc
      have hdrop : η < f (x k) - f (x k + s k) := by
        have hlt := (lt_div_iff₀ hpred).mp hρ
        have hmul : η ≤ c1 * trPredDec (B k) (grad (x k)).ofLp (s k).ofLp := by
          dsimp only [η]; nlinarith [hpred_ge, hc1]
        exact lt_of_le_of_lt hmul hlt
      have hx_eq : x (k + 1) = x k + s k := by
        rw [hx_step k]; dsimp only
        exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hpred, hρ⟩).elim
      rw [hx_eq]; linarith
    have hdrop_iter : ∀ m : ℕ, ∃ K ≥ N, f (x K) ≤ f (x N) - (m : ℝ) * η := by
      intro m
      induction m with
      | zero => exact ⟨N, le_rfl, by simp⟩
      | succ m ih =>
        obtain ⟨K, hKN, hK_le⟩ := ih
        obtain ⟨k, hkK, hpred, hρ⟩ := hinf_acc K hKN
        refine ⟨k + 1, le_trans hKN (le_trans hkK (Nat.le_succ k)), ?_⟩
        have hmono : f (x k) ≤ f (x K) := hf_mono hkK
        have hstep := hacc_drop k (le_trans hKN hkK) hpred hρ
        push_cast; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((f (x N) - fLow) / η)
    obtain ⟨K, -, hK_le⟩ := hdrop_iter m
    have hlow : fLow ≤ f (x K) := hfLow ⟨x K, rfl⟩
    have hm_mul : f (x N) - fLow < (m : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm
    linarith
  refine ⟨hmain, ?_⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖grad (x k)‖) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
  have hcobdd_below : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖grad (x k)‖) := by
    refine ⟨1, fun b hb ↦ ?_⟩
    have hfreq : ∃ᶠ k in atTop, ‖grad (x k)‖ < 1 :=
      Filter.frequently_atTop.mpr fun N ↦ hmain 1 zero_lt_one N
    obtain ⟨k, hk1, hk2⟩ := ((Filter.eventually_map.mp hb).and_frequently hfreq).exists
    linarith
  apply le_antisymm
  · refine Filter.liminf_le_of_le hbdd_below ?_
    intro b hb
    by_contra hnot; push Not at hnot
    have hfreq : ∃ᶠ k in atTop, ‖grad (x k)‖ < b :=
      Filter.frequently_atTop.mpr fun N ↦ hmain b hnot N
    obtain ⟨k, hk1, hk2⟩ := (hb.and_frequently hfreq).exists
    linarith
  · exact Filter.le_liminf_of_le hcobdd_below (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)

end TrustRegionGlobalConvergence

/-! ### 3. Spectral Step-Norm and Predicted-Decrease Bounds for Shifted SPD Solves -/

section ShiftedPosDefBounds
variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma repr_shifted_solve {B : Matrix m m ℝ} (hB : B.PosDef) {σ : ℝ} (hσ : 0 ≤ σ)
    {g s : m → ℝ} (hsol : (B + σ • (1 : Matrix m m ℝ)) *ᵥ s = -g) (i : m) :
    hB.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 s) i =
      -(hB.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 g) i) /
        (hB.isHermitian.eigenvalues i + σ) := by
  let b := hB.isHermitian.eigenvectorBasis
  have heig_pos : 0 < hB.isHermitian.eigenvalues i := hB.eigenvalues_pos i
  have hden : 0 < hB.isHermitian.eigenvalues i + σ := by linarith
  have hBsym : B.IsSymm := hB.isHermitian.isSymm
  have hmul_b : (B + σ • (1 : Matrix m m ℝ)) *ᵥ (b i).ofLp =
      (hB.isHermitian.eigenvalues i + σ) • (b i).ofLp := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hB.isHermitian.mulVec_eigenvectorBasis i, add_smul]
  have hlhs : dotProduct ((b i).ofLp) ((B + σ • (1 : Matrix m m ℝ)) *ᵥ s) =
      (hB.isHermitian.eigenvalues i + σ) * b.repr (WithLp.toLp 2 s) i := by
    have hsym_sh : (B + σ • (1 : Matrix m m ℝ)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, hBsym.eq, Matrix.transpose_smul,
        Matrix.transpose_one]
    rw [← hsym_sh.dotProduct_mulVec_comm, hmul_b, dotProduct_smul, smul_eq_mul,
      b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hrhs : dotProduct ((b i).ofLp) (-g) = -b.repr (WithLp.toLp 2 g) i := by
    rw [dotProduct_neg, b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
  rw [hsol] at hlhs
  have heq := hlhs.symm.trans hrhs
  exact (eq_div_iff hden.ne').mpr (by linarith)

/-- Spectral step-norm bound across shifted positive definite solves: if `B` is symmetric positive
definite, `0 ≤ σ₁`, `0 ≤ σ₂`, `θ * σ₂ ≤ σ₁` with `0 < θ ≤ 1`, `(B + σ₁ • 1) *ᵥ s₁ = -g`, and
`(B + σ₂ • 1) *ᵥ s₂ = -g`, then `‖s₁‖₂ ≤ θ⁻¹ * ‖s₂‖₂`. -/
theorem norm_shifted_le_of_posDef {B : Matrix m m ℝ} (hB : B.PosDef)
    {σ₁ σ₂ θ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθσ : θ * σ₂ ≤ σ₁) {g s₁ s₂ : m → ℝ}
    (hs₁ : (B + σ₁ • (1 : Matrix m m ℝ)) *ᵥ s₁ = -g)
    (hs₂ : (B + σ₂ • (1 : Matrix m m ℝ)) *ᵥ s₂ = -g) :
    ‖WithLp.toLp 2 s₁‖ ≤ θ⁻¹ * ‖WithLp.toLp 2 s₂‖ := by
  let b := hB.isHermitian.eigenvectorBasis
  have hnorm_sq : ∀ s : m → ℝ, ‖WithLp.toLp 2 s‖ ^ 2 =
      ∑ i : m, (b.repr (WithLp.toLp 2 s) i) ^ 2 := fun s ↦ by
    rw [← b.repr.norm_map (WithLp.toLp 2 s), EuclideanSpace.real_norm_sq_eq]
  have hsq_le : ‖WithLp.toLp 2 s₁‖ ^ 2 ≤ (θ⁻¹ * ‖WithLp.toLp 2 s₂‖) ^ 2 := by
    rw [mul_pow, hnorm_sq s₁, hnorm_sq s₂, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [repr_shifted_solve hB hσ₁ hs₁ i, repr_shifted_solve hB hσ₂ hs₂ i]
    set γi := b.repr (WithLp.toLp 2 g) i
    set ev := hB.isHermitian.eigenvalues i
    have hev : 0 < ev := hB.eigenvalues_pos i
    have hd1 : 0 < ev + σ₁ := by linarith
    have hd2 : 0 < ev + σ₂ := by linarith
    have hden_le : θ * (ev + σ₂) ≤ ev + σ₁ := by nlinarith
    have hden_sq : (ev + σ₂) ^ 2 * θ ^ 2 ≤ (ev + σ₁) ^ 2 := by nlinarith [mul_pos hθ0 hd2]
    rw [div_pow, div_pow, neg_sq, inv_pow, inv_mul_eq_div, div_div,
      div_le_div_iff₀ (sq_pos_of_pos hd1) (mul_pos (sq_pos_of_pos hd2) (sq_pos_of_pos hθ0))]
    exact mul_le_mul_of_nonneg_left hden_sq (sq_nonneg γi)
  have hrhs_nn : 0 ≤ θ⁻¹ * ‖WithLp.toLp 2 s₂‖ :=
    mul_nonneg (inv_nonneg.mpr hθ0.le) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 s₁)]

/-- Predicted-decrease monotonicity across shifted positive definite solves: if `B` is symmetric
positive definite, `0 ≤ σ₁ ≤ σ₂`, `(B + σ₁ • 1) *ᵥ s₁ = -g`, and `(B + σ₂ • 1) *ᵥ s₂ = -g`, then
`trPredDec B g s₂ ≤ trPredDec B g s₁`. -/
theorem trPredDec_shifted_ge_of_posDef {B : Matrix m m ℝ} (hB : B.PosDef)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₁₂ : σ₁ ≤ σ₂) {g s₁ s₂ : m → ℝ}
    (hs₁ : (B + σ₁ • (1 : Matrix m m ℝ)) *ᵥ s₁ = -g)
    (hs₂ : (B + σ₂ • (1 : Matrix m m ℝ)) *ᵥ s₂ = -g) :
    trPredDec B g s₂ ≤ trPredDec B g s₁ := by
  let b := hB.isHermitian.eigenvectorBasis
  have hσ₂ : 0 ≤ σ₂ := hσ₁.trans hσ₁₂
  have htr_formula : ∀ {σ : ℝ} (hσ : 0 ≤ σ) {s : m → ℝ},
      (B + σ • (1 : Matrix m m ℝ)) *ᵥ s = -g →
      trPredDec B g s = ∑ i : m,
        (b.repr (WithLp.toLp 2 g) i) ^ 2 * ((1 / 2) * hB.isHermitian.eigenvalues i + σ) /
          (hB.isHermitian.eigenvalues i + σ) ^ 2 := by
    intro σ hσ s hsol
    have hrepr_Bs : ∀ i : m, b.repr (WithLp.toLp 2 (B *ᵥ s)) i =
        hB.isHermitian.eigenvalues i * b.repr (WithLp.toLp 2 s) i := fun i ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm, ← hB.isHermitian.isSymm.dotProduct_mulVec_comm,
        hB.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hgs : dotProduct g s = ∑ i : m,
        b.repr (WithLp.toLp 2 g) i * b.repr (WithLp.toLp 2 s) i := by
      calc dotProduct g s = ⟪WithLp.toLp 2 g, WithLp.toLp 2 s⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        _ = ⟪b.repr (WithLp.toLp 2 g), b.repr (WithLp.toLp 2 s)⟫ := (b.repr.inner_map_map _ _).symm
        _ = ∑ i : m, b.repr (WithLp.toLp 2 g) i * b.repr (WithLp.toLp 2 s) i := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsBs : dotProduct s (B *ᵥ s) = ∑ i : m,
        hB.isHermitian.eigenvalues i * (b.repr (WithLp.toLp 2 s) i) ^ 2 := by
      calc dotProduct s (B *ᵥ s) = ⟪WithLp.toLp 2 s, WithLp.toLp 2 (B *ᵥ s)⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        _ = ⟪b.repr (WithLp.toLp 2 s), b.repr (WithLp.toLp 2 (B *ᵥ s))⟫ :=
            (b.repr.inner_map_map _ _).symm
        _ = ∑ i : m, hB.isHermitian.eigenvalues i * (b.repr (WithLp.toLp 2 s) i) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hrepr_Bs i]; ring
    rw [trPredDec_eq_neg_dotProduct_sub, hgs, hsBs, ← Finset.sum_neg_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [repr_shifted_solve hB hσ hsol i]
    have hd : hB.isHermitian.eigenvalues i + σ ≠ 0 := by linarith [hB.eigenvalues_pos i]
    field_simp [hd]; ring
  rw [htr_formula hσ₂ hs₂, htr_formula hσ₁ hs₁]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set γi := b.repr (WithLp.toLp 2 g) i
  set ev := hB.isHermitian.eigenvalues i
  have hev : 0 < ev := hB.eigenvalues_pos i
  have hd1 : 0 < (ev + σ₁) ^ 2 := sq_pos_of_pos (by linarith)
  have hd2 : 0 < (ev + σ₂) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ hd2 hd1]
  have hident : γi ^ 2 * ((1 / 2) * ev + σ₁) * (ev + σ₂) ^ 2 -
      γi ^ 2 * ((1 / 2) * ev + σ₂) * (ev + σ₁) ^ 2 =
      γi ^ 2 * (σ₂ - σ₁) * ((ev / 2) * (σ₁ + σ₂) + σ₁ * σ₂) := by ring
  have hnn : 0 ≤ γi ^ 2 * (σ₂ - σ₁) * ((ev / 2) * (σ₁ + σ₂) + σ₁ * σ₂) :=
    mul_nonneg (mul_nonneg (sq_nonneg γi) (sub_nonneg.mpr hσ₁₂)) (by positivity)
  linarith

end ShiftedPosDefBounds

end Papers.arxiv_2312_06884

end
