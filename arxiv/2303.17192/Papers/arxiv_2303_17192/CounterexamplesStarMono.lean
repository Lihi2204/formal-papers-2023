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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Topology.Algebra.Module.WeakSpace
public import Papers.arxiv_2303_17192.Defs
public import Papers.arxiv_2303_17192.MonotoneInclusions
public import Papers.arxiv_2303_17192.NonlinearEquations

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries

/-!
# Counterexamples for Single-Point Star-Monotonicity and Shared Euclidean Helpers

Shared finite-dimensional operators (`rotMat2`) and machine-checked counterexamples on `ℝ`,
`EuclideanSpace ℝ (Fin 2)`, and `ℓ²(ℕ, ℝ)` demonstrating why Theorem 4.1 fails when
star-monotonicity of $F$ holds only at a single zero $x^\star \in \mathrm{zer}(F + T)$, and why
an infinite-dimensional star-monotone operator need not be weakly-strongly demiclosed (failing
weak convergence to a zero even under weak convergence of a vanishing-residual sequence).

## Main declarations

- `Papers.arxiv_2303_17192.rotMat2`: abbreviation for `MonotoneOperator.planarSpiralOp`, the
  $2 \times 2$ scaled-rotation linear operator $(x_0, x_1) \mapsto (a x_0 - b x_1, b x_0 + a x_1)$
  on `EuclideanSpace ℝ (Fin 2)` (with `rotMat2 0 1 = MonotoneOperator.rot90Fun`), plus its norm,
  inner product, Lipschitz, co-hypomonotonicity, and monotonicity lemmas.
- `Papers.arxiv_2303_17192.spiralF`: Lipschitz continuous spiral vector field
  $F(x) = \frac{\max(0, \|x\| - 1/2)}{\|x\| + 1} R_{\pi/2} x$ that is star-monotone at $0$.
- `Papers.arxiv_2303_17192.counterexample_star_mono_not_to_xStar`: constant iterates
  $x^k = 1 \not\to x^\star = 0$ for $F = 0$, $T = 0$ (see `README.md`, `## Formalization Notes`).
- `Papers.arxiv_2303_17192.counterexample_star_mono_divergent`: Fejér-monotone extragradient
  sequence spiraling inward toward the circle $\|z\| = 1/2$ with non-summable tangential motion
  and no limit in `EuclideanSpace ℝ (Fin 2)` (see `README.md`, `## Formalization Notes`).
- `Papers.arxiv_2303_17192.counterexample_star_mono_not_weaklyClosed_hilbert`: on the
  infinite-dimensional real Hilbert space `ℓ²(ℕ, ℝ)`, a $7$-Lipschitz operator $F$ star-monotone
  at the unique zero $\mathrm{zer}(F + 0) = \{0\}$ admits a sequence $x^k \rightharpoonup e_0$
  with $\|F(x^k)\| \to 0$ yet $e_0 \notin \mathrm{zer}(F + 0)$.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section CounterexampleHelpers

/-- Inner product expansion on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_e2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Squared-norm expansion on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_e2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e2]
  ring

/-- Scaled rotation linear operator $(x_0, x_1) \mapsto (a x_0 - b x_1, b x_0 + a x_1)$ on
`EuclideanSpace ℝ (Fin 2)`, abbreviating `MonotoneOperator.planarSpiralOp` and agreeing with
`MonotoneOperator.rot90Fun` when $(a, b) = (0, 1)$. -/
abbrev rotMat2 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  MonotoneOperator.planarSpiralOp a b x

/-- First coordinate of `rotMat2`. -/
theorem rotMat2_apply_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rotMat2 a b x).ofLp 0 = a * x.ofLp 0 - b * x.ofLp 1 :=
  MonotoneOperator.planarSpiralOp_apply_zero a b x

/-- Second coordinate of `rotMat2`. -/
theorem rotMat2_apply_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rotMat2 a b x).ofLp 1 = b * x.ofLp 0 + a * x.ofLp 1 :=
  MonotoneOperator.planarSpiralOp_apply_one a b x

/-- `rotMat2 0 1` coincides with `MonotoneOperator.rot90Fun`. -/
theorem rotMat2_zero_one_eq : rotMat2 0 1 = MonotoneOperator.rot90Fun := by
  funext x; ext i; fin_cases i <;> simp

/-- `rotMat2` vanishes at `0`. -/
theorem rotMat2_apply_zeroVec (a b : ℝ) : rotMat2 a b 0 = 0 :=
  MonotoneOperator.planarSpiralOp_zero a b

/-- Linearity of `rotMat2` on differences. -/
theorem rotMat2_sub (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    rotMat2 a b x - rotMat2 a b y = rotMat2 a b (x - y) :=
  (MonotoneOperator.planarSpiralOp_sub a b x y).symm

/-- Squared norm of `rotMat2 a b x`. -/
theorem rotMat2_norm_sq (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rotMat2 a b x‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖x‖ ^ 2 :=
  MonotoneOperator.norm_sq_planarSpiralOp a b x

/-- Inner product `⟪rotMat2 a b x, x⟫_ℝ = a * ‖x‖ ^ 2`. -/
theorem rotMat2_inner (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotMat2 a b x, x⟫_ℝ = a * ‖x‖ ^ 2 :=
  MonotoneOperator.inner_planarSpiralOp_self a b x

/-- `rotMat2 a b` is $1$-Lipschitz when $a^2 + b^2 = 1$. -/
theorem rotMat2_lipschitz_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    IsLipschitzOp 1 (rotMat2 a b) := by
  intro x y
  have h := (MonotoneOperator.lipschitzWith_planarSpiralOp a b).dist_le_mul x y
  simp only [dist_eq_norm, hab, Real.sqrt_one] at h
  exact h

/-- `rotMat2 a b` is $\rho$-co-hypomonotone when $a = -\rho$ and $a^2 + b^2 = 1$. -/
theorem rotMat2_cohypomonotone {ρ a b : ℝ} (ha : a = -ρ) (hab : a ^ 2 + b ^ 2 = 1) :
    IsCoHypomonotone ρ (rotMat2 a b) := by
  subst ha
  have h := MonotoneOperator.isSetCohypomonotone_planarSpiralOp (a := -ρ) (b := b) (by linarith)
  rw [MonotoneOperator.isSetCohypomonotone_iff] at h
  intro x y
  have hxy := h (x := x) (y := y) (u := rotMat2 (-ρ) b x) (v := rotMat2 (-ρ) b y) rfl rfl
  rw [hab, div_one, neg_neg] at hxy
  linarith

/-- `rotMat2 a b` is monotone when $0 \le a$. -/
theorem rotMat2_monotone_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    IsMonotoneOperator (rotMat2 a b) := by
  intro x y
  rw [rotMat2_sub, rotMat2_inner]
  exact mul_nonneg ha (sq_nonneg _)

/-- `rotMat2 0 b` is $L$-Lipschitz when $0 \le L$ and $b^2 = L^2$. -/
theorem rotMat2_lipschitz_nonneg {L b : ℝ} (hL : 0 ≤ L) (hb : b ^ 2 = L ^ 2) :
    IsLipschitzOp L (rotMat2 0 b) := by
  intro x y
  have h := (MonotoneOperator.lipschitzWith_planarSpiralOp 0 b).dist_le_mul x y
  simp only [dist_eq_norm, zero_pow two_ne_zero, zero_add, hb, Real.sqrt_sq hL] at h
  exact h

/-- The zero operator is $3$-cyclically monotone. -/
theorem zeroOp_isKCyclicallyMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    MonotoneOperator.IsKCyclicallyMonotone 3 (MonotoneOperator.ofFun (0 : H → H)) := by
  intro x u hu
  have h0 : ∀ i, u i = 0 := fun i ↦ MonotoneOperator.mem_ofFun_iff.mp (hu i)
  simp [h0]

/-- Multiplication by a nonnegative scalar `c • ·` is $3$-cyclically monotone. -/
theorem smulIdOp_isKCyclicallyMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOperator.IsKCyclicallyMonotone 3 (MonotoneOperator.ofFun (fun x : H ↦ c • x)) := by
  intro x u hu
  have hu_eq : ∀ i, u i = c • x i := fun i ↦ MonotoneOperator.mem_ofFun_iff.mp (hu i)
  rw [Fin.sum_univ_three]
  have h0 : MonotoneOperator.cyclicNext (0 : Fin 3) = 1 := rfl
  have h1 : MonotoneOperator.cyclicNext (1 : Fin 3) = 2 := rfl
  have h2 : MonotoneOperator.cyclicNext (2 : Fin 3) = 0 := rfl
  rw [h0, h1, h2, hu_eq 0, hu_eq 1, hu_eq 2, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  have hp : ∀ a b : H, 2 * ⟪a - b, a⟫_ℝ = ‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖a - b‖ ^ 2 := fun a b ↦ by
    have hs := norm_sub_sq_real a b
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm b a] at *
    linarith
  have hid :
      2 * (⟪x 0 - x 1, x 0⟫_ℝ + ⟪x 1 - x 2, x 1⟫_ℝ + ⟪x 2 - x 0, x 2⟫_ℝ) =
        ‖x 0 - x 1‖ ^ 2 + ‖x 1 - x 2‖ ^ 2 + ‖x 2 - x 0‖ ^ 2 := by
    linarith [hp (x 0) (x 1), hp (x 1) (x 2), hp (x 2) (x 0)]
  have hnn : 0 ≤ ⟪x 0 - x 1, x 0⟫_ℝ + ⟪x 1 - x 2, x 1⟫_ℝ + ⟪x 2 - x 0, x 2⟫_ℝ := by
    nlinarith [sq_nonneg ‖x 0 - x 1‖, sq_nonneg ‖x 1 - x 2‖, sq_nonneg ‖x 2 - x 0‖]
  nlinarith

/-- Multiplication by a nonnegative scalar `c • ·` is maximally monotone. -/
theorem smulIdOp_isMaximalMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (fun x : H ↦ c • x)) := by
  exact MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap
    (S := c • ContinuousLinearMap.id ℝ H) fun x ↦ by
      change 0 ≤ ⟪x, c • x⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_nonneg hc (sq_nonneg _)

end CounterexampleHelpers

section StarMonotonicityCounterexamples

/-- Counterexample for Section 4, Theorem 4.1
(see `README.md`, `## Formalization Notes`): assuming star-monotonicity at a single zero
$x^\star \in \mathrm{zer}(F + T)$ does not ensure convergence of $(x^k)$ to $x^\star$: with
$F = 0$, $T = 0$, $x^\star = 0$, and $x^0 = 1$ on $\mathbb{R}$, $x^k = 1 \not\to x^\star$. -/
theorem counterexample_star_mono_not_to_xStar :
    let F : ℝ → ℝ := 0
    let T := MonotoneOperator.ofFun (0 : ℝ → ℝ)
    let η : ℝ := 1 / 2
    let β : ℝ := 1
    let xStar : ℝ := 0
    let x : ℕ → ℝ := fun _ ↦ 1
    let y : ℕ → ℝ := fun _ ↦ 1
    MonotoneOperator.IsMaximalMonotone T ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsLipschitzOp 1 F ∧
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    IsFunStarMonotoneAt F xStar ∧
    (∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) 0 0) ∧
    ¬ Tendsto x atTop (𝓝 xStar) := by
  intro F T η β xStar x y
  refine ⟨MonotoneOperator.isMaximalMonotone_zero, zeroOp_isKCyclicallyMonotone,
    fun u v ↦ by simp only [F, Pi.zero_apply, sub_zero, norm_zero]; positivity,
    by simp [F, T, xStar], fun u ↦ by simp [F, xStar], ?_, ?_⟩
  · intro k; refine ⟨rfl, rfl, by simp [y, x, F], by simp [x, y, F]⟩
  · intro h
    exact absurd (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h) one_ne_zero

/-- Radial scaling $\max(0, \|x\| - 1/2) / (\|x\| + 1)$ used in `spiralF`. -/
noncomputable def spiralScale (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (‖x‖ - 1 / 2) / (‖x‖ + 1)

/-- Spiral operator $F(x) = \frac{\max(0, \|x\| - 1/2)}{\|x\| + 1} R_{\pi/2} x$ on
`EuclideanSpace ℝ (Fin 2)`, used to show that single-point star-monotonicity does not force
convergence of extragradient iterates. -/
noncomputable def spiralF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  spiralScale x • rotMat2 0 1 x

private lemma spiralScale_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ spiralScale x :=
  div_nonneg (le_max_left _ _) (by linarith [norm_nonneg x])

private lemma spiralScale_lt_one (x : EuclideanSpace ℝ (Fin 2)) : spiralScale x < 1 := by
  have hden : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
  rw [spiralScale, div_lt_one hden]
  exact max_lt (by linarith [norm_nonneg x]) (by linarith)

private lemma spiralF_lipschitz : IsLipschitzOp 2 spiralF := by
  intro x y
  have hsplit : spiralF x - spiralF y =
      spiralScale x • (rotMat2 0 1 x - rotMat2 0 1 y) +
        (spiralScale x - spiralScale y) • rotMat2 0 1 y := by
    simp only [spiralF, smul_sub, sub_smul]; abel
  have h1 : ‖spiralScale x • (rotMat2 0 1 x - rotMat2 0 1 y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (spiralScale_nonneg x)]
    have hlip := rotMat2_lipschitz_one (a := 0) (b := 1) (by norm_num) x y
    have hle1 : spiralScale x ≤ 1 := (spiralScale_lt_one x).le
    nlinarith [norm_nonneg (rotMat2 0 1 x - rotMat2 0 1 y)]
  have h2 : ‖(spiralScale x - spiralScale y) • rotMat2 0 1 y‖ ≤ ‖x - y‖ := by
    have hmat_y : ‖rotMat2 0 1 y‖ = ‖y‖ := by
      have hsq : ‖rotMat2 0 1 y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [rotMat2_norm_sq]; norm_num
      nlinarith [norm_nonneg (rotMat2 0 1 y), norm_nonneg y]
    rw [norm_smul, Real.norm_eq_abs, hmat_y]
    have hdx : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
    have hdy : 0 < ‖y‖ + 1 := by linarith [norm_nonneg y]
    have hny : 0 ≤ ‖y‖ := norm_nonneg y
    have hdiff : |spiralScale x - spiralScale y| * ‖y‖ ≤ |‖x‖ - ‖y‖| := by
      conv_lhs => rw [← abs_of_nonneg hny, ← abs_mul]
      rw [abs_le]
      by_cases hx : ‖x‖ ≤ 1 / 2 <;> by_cases hy : ‖y‖ ≤ 1 / 2
      · have hsx : spiralScale x = 0 := by rw [spiralScale, max_eq_left (by linarith), zero_div]
        have hsy : spiralScale y = 0 := by rw [spiralScale, max_eq_left (by linarith), zero_div]
        simp [hsx, hsy]
      · push Not at hy
        have hsx : spiralScale x = 0 := by rw [spiralScale, max_eq_left (by linarith), zero_div]
        have hsy : spiralScale y = (‖y‖ - 1 / 2) / (‖y‖ + 1) := by
          rw [spiralScale, max_eq_right (by linarith)]
        rw [hsx, hsy, zero_sub, neg_mul]
        have h1' : (‖y‖ - 1 / 2) / (‖y‖ + 1) * ‖y‖ ≤ ‖y‖ - ‖x‖ := by
          have hnum : (‖y‖ - 1 / 2) * ‖y‖ ≤ (‖y‖ - ‖x‖) * (‖y‖ + 1) := by nlinarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hdy]; exact hnum
        have h2' : 0 ≤ (‖y‖ - 1 / 2) / (‖y‖ + 1) * ‖y‖ :=
          mul_nonneg (div_nonneg (by linarith) hdy.le) hny
        have h3' : |‖x‖ - ‖y‖| = ‖y‖ - ‖x‖ := by rw [abs_of_nonpos (by linarith)]; ring
        constructor <;> linarith
      · push Not at hx
        have hsx : spiralScale x = (‖x‖ - 1 / 2) / (‖x‖ + 1) := by
          rw [spiralScale, max_eq_right (by linarith)]
        have hsy : spiralScale y = 0 := by rw [spiralScale, max_eq_left (by linarith), zero_div]
        rw [hsx, hsy, sub_zero]
        have h1' : (‖x‖ - 1 / 2) / (‖x‖ + 1) * ‖y‖ ≤ ‖x‖ - ‖y‖ := by
          have hnum : (‖x‖ - 1 / 2) * ‖y‖ ≤ (‖x‖ - ‖y‖) * (‖x‖ + 1) := by nlinarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hdx]; exact hnum
        have h2' : 0 ≤ (‖x‖ - 1 / 2) / (‖x‖ + 1) * ‖y‖ :=
          mul_nonneg (div_nonneg (by linarith) hdx.le) hny
        have h3' : |‖x‖ - ‖y‖| = ‖x‖ - ‖y‖ := abs_of_nonneg (by linarith)
        constructor <;> linarith
      · push Not at hx hy
        have hsx : spiralScale x = (‖x‖ - 1 / 2) / (‖x‖ + 1) := by
          rw [spiralScale, max_eq_right (by linarith)]
        have hsy : spiralScale y = (‖y‖ - 1 / 2) / (‖y‖ + 1) := by
          rw [spiralScale, max_eq_right (by linarith)]
        rw [hsx, hsy]
        have heq : ((‖x‖ - 1 / 2) / (‖x‖ + 1) - (‖y‖ - 1 / 2) / (‖y‖ + 1)) * ‖y‖ =
            (3 / 2 * ‖y‖ / ((‖x‖ + 1) * (‖y‖ + 1))) * (‖x‖ - ‖y‖) := by
          field_simp [hdx.ne', hdy.ne']; ring
        rw [heq]
        have hcoef_nn : 0 ≤ 3 / 2 * ‖y‖ / ((‖x‖ + 1) * (‖y‖ + 1)) := by positivity
        have hcoef_le : 3 / 2 * ‖y‖ / ((‖x‖ + 1) * (‖y‖ + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have hprod : |3 / 2 * ‖y‖ / ((‖x‖ + 1) * (‖y‖ + 1)) * (‖x‖ - ‖y‖)| ≤ |‖x‖ - ‖y‖| := by
          rw [abs_mul, abs_of_nonneg hcoef_nn]
          exact mul_le_of_le_one_left (abs_nonneg _) hcoef_le
        exact abs_le.mp hprod
    exact hdiff.trans (abs_norm_sub_norm_le x y)
  calc
    ‖spiralF x - spiralF y‖
      ≤ ‖spiralScale x • (rotMat2 0 1 x - rotMat2 0 1 y)‖ +
          ‖(spiralScale x - spiralScale y) • rotMat2 0 1 y‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h1 h2
    _ = 2 * ‖x - y‖ := by ring

/-- Counterexample for Section 4, Theorem 4.1
(see `README.md`, `## Formalization Notes`): even when $F$ is $2$-Lipschitz, $T = 0$ is maximally
$3$-cyclically monotone, $0 < \eta < \beta/L$, and $F$ is star-monotone at
$x^\star = 0 \in \mathrm{zer}(F + T)$, the extragradient sequence on `EuclideanSpace ℝ (Fin 2)`
for `spiralF` from $x^0 = (1, 0)$ satisfies every hypothesis of Theorem 4.1(a) at $x^\star = 0$
yet fails to converge to *any* point in `EuclideanSpace ℝ (Fin 2)` (it spirals inward toward the
circle $\|z\| = 1/2$ with non-summable tangent steps). -/
theorem counterexample_star_mono_divergent :
    let F := spiralF
    let T := MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    let L : ℝ := 2
    let η : ℝ := 1 / 4
    let β : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x := egNESeq F η β x₀
    let y := egNEYSeq F η β x₀
    MonotoneOperator.IsMaximalMonotone T ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsLipschitzOp L F ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    IsFunStarMonotoneAt F 0 ∧
    0 < η ∧ η < β / L ∧
    (∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) 0 0) ∧
    ¬ ∃ z : EuclideanSpace ℝ (Fin 2), Tendsto x atTop (𝓝 z) := by
  intro F T L η β x₀ x y
  have hF0 : F 0 = 0 := by simp [F, spiralF]
  have hFstar : IsFunStarMonotoneAt F 0 := by
    intro v
    rw [hF0, sub_zero, sub_zero]
    simp only [F, spiralF, real_inner_smul_left, rotMat2_inner 0 1, zero_mul, mul_zero, le_refl]
  have hT_cyc : MonotoneOperator.IsKCyclicallyMonotone 3 T := zeroOp_isKCyclicallyMonotone
  have hzer0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) := by
    simp [hF0, T]
  have hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) 0 0 := fun k ↦
    ⟨rfl, rfl, by simp [y, x, egNEYSeq_def, add_zero],
      by simp [x, y, egNESeq_succ, egNEYSeq_def, add_zero]⟩
  refine ⟨MonotoneOperator.isMaximalMonotone_zero, hT_cyc, spiralF_lipschitz, hzer0, hFstar,
    by norm_num [η], by norm_num [η, β, L], hseq, ?_⟩
  · intro ⟨z, hz⟩
    have hx0_norm : ‖x 0‖ = 1 := by
      have hsq : ‖x 0‖ ^ 2 = 1 := by rw [norm_sq_e2]; norm_num [x, x₀]
      nlinarith [norm_nonneg (x 0)]
    have hfejer_dist : ∀ k, ‖x (k + 1) - 0‖ ≤ ‖x k - 0‖ :=
      (egNI_best_iterate (L := L) (η := η) (β := β) (x := x) (y := y)
        (ζ := fun _ ↦ 0) (ξ := fun _ ↦ 0) hT_cyc spiralF_lipschitz hFstar hzer0
        (by norm_num [L]) zero_lt_one le_rfl (by norm_num [η]) (by norm_num [L, η, β]) hseq).2.1
    have hfejer : ∀ k, ‖x (k + 1)‖ ≤ ‖x k‖ := fun k ↦ by
      simpa only [sub_zero] using hfejer_dist k
    have hx_le1 : ∀ k, ‖x k‖ ≤ 1 := by
      intro k
      induction k with
      | zero => exact hx0_norm.le
      | succ m ih => exact (hfejer m).trans ih
    have hmat_J : ∀ u : EuclideanSpace ℝ (Fin 2), rotMat2 0 1 (rotMat2 0 1 u) = -u := fun u ↦ by
      ext i; fin_cases i <;> simp [rotMat2]
    have hy_norm : ∀ k, ‖x k‖ ^ 2 ≤ ‖y k‖ ^ 2 := by
      intro k
      have hy_eq : y k = x k - (1 / 4 : ℝ) • F (x k) := by simp [y, x, egNEYSeq_def, η, β]
      rw [hy_eq, norm_sub_sq_real, real_inner_smul_right,
        show F (x k) = spiralScale (x k) • rotMat2 0 1 (x k) from rfl, real_inner_smul_right,
        real_inner_comm, rotMat2_inner 0 1]
      nlinarith [sq_nonneg ‖(1 / 4 : ℝ) • F (x k)‖]
    have hc_le_d : ∀ k, spiralScale (x k) ≤ spiralScale (y k) := by
      intro k
      have hnorm_le : ‖x k‖ ≤ ‖y k‖ := by
        nlinarith [hy_norm k, norm_nonneg (x k), norm_nonneg (y k)]
      simp only [spiralScale]
      have hdx : 0 < ‖x k‖ + 1 := by linarith [norm_nonneg (x k)]
      have hdy : 0 < ‖y k‖ + 1 := by linarith [norm_nonneg (y k)]
      rw [div_le_div_iff₀ hdx hdy]
      by_cases hx_half : ‖x k‖ ≤ 1 / 2
      · rw [max_eq_left (by linarith), zero_mul]
        exact mul_nonneg (le_max_left _ _) hdx.le
      · push Not at hx_half
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        nlinarith
    have hx_step_eq : ∀ k,
        x (k + 1) = (1 - spiralScale (x k) * spiralScale (y k) / 16) • x k -
          (spiralScale (y k) / 4) • rotMat2 0 1 (x k) := by
      intro k
      have hy_eq : y k = x k - (spiralScale (x k) / 4) • rotMat2 0 1 (x k) := by
        simp [y, x, egNEYSeq_def, η, β, F, spiralF, smul_smul]; ring_nf
      have hx1 : x (k + 1) = x k - (1 / 4 : ℝ) • F (y k) := by
        simp [x, y, egNESeq_succ, egNEYSeq_def, η, β]
      rw [hx1]
      have hFy : F (y k) = spiralScale (y k) • (rotMat2 0 1 (x k) +
          (spiralScale (x k) / 4) • x k) := by
        simp only [F, spiralF, hy_eq]
        have hlin : rotMat2 0 1 (x k - (spiralScale (x k) / 4) • rotMat2 0 1 (x k)) =
            rotMat2 0 1 (x k) - (spiralScale (x k) / 4) • rotMat2 0 1 (rotMat2 0 1 (x k)) := by
          ext i; fin_cases i <;> simp [rotMat2]
          ring
        rw [hlin, hmat_J, smul_neg, sub_neg_eq_add]
      rw [hFy]
      ext i; fin_cases i <;> simp <;> ring
    have hlower : ∀ k : ℕ, 1 / 2 + 1 / ((k : ℝ) + 2) ≤ ‖x k‖ := by
      intro k
      induction k with
      | zero => rw [hx0_norm]; norm_num
      | succ m ih =>
        set c := spiralScale (x m)
        set d := spiralScale (y m)
        have hc_nn : 0 ≤ c := spiralScale_nonneg (x m)
        have hd_nn : 0 ≤ d := spiralScale_nonneg (y m)
        have hcd : c ≤ d := hc_le_d m
        have hxm_le1 : ‖x m‖ ≤ 1 := hx_le1 m
        have hxm_half : 1 / 2 < ‖x m‖ := by
          linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
        have hc_eq : c = (‖x m‖ - 1 / 2) / (‖x m‖ + 1) := by
          change spiralScale (x m) = _
          rw [spiralScale, max_eq_right (by linarith)]
        have hstep_sq : ‖x (m + 1)‖ ^ 2 =
            ((1 - c * d / 16) ^ 2 + d ^ 2 / 16) * ‖x m‖ ^ 2 := by
          rw [hx_step_eq m, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
            real_inner_comm, rotMat2_inner 0 1, mul_pow, mul_pow, sq_abs, sq_abs,
            rotMat2_norm_sq 0 1]
          dsimp only [c, d]
          ring
        have hcoef_lb : 1 - c ^ 2 / 16 ≤ (1 - c * d / 16) ^ 2 + d ^ 2 / 16 := by
          nlinarith [sq_nonneg (d - c), mul_nonneg (sq_nonneg c) (sq_nonneg d)]
        have hcr_le : c * ‖x m‖ ≤ ‖x m‖ - 1 / 2 := by
          have hden : 0 < ‖x m‖ + 1 := by linarith [norm_nonneg (x m)]
          rw [hc_eq, div_mul_eq_mul_div, div_le_iff₀ hden]
          nlinarith
        have hlb_sq : ‖x m‖ ^ 2 - (‖x m‖ - 1 / 2) ^ 2 / 16 ≤ ‖x (m + 1)‖ ^ 2 := by
          have h1 : (1 - c ^ 2 / 16) * ‖x m‖ ^ 2 ≤ ‖x (m + 1)‖ ^ 2 := by
            rw [hstep_sq]; exact mul_le_mul_of_nonneg_right hcoef_lb (sq_nonneg _)
          have h2 : c ^ 2 * ‖x m‖ ^ 2 ≤ (‖x m‖ - 1 / 2) ^ 2 := by
            nlinarith [mul_nonneg hc_nn (norm_nonneg (x m))]
          linarith
        set t : ℝ := ‖x m‖ - 1 / 2
        set δ₁ : ℝ := 1 / ((m : ℝ) + 2)
        set δ₂ : ℝ := 1 / (((m + 1 : ℕ) : ℝ) + 2)
        have hδ₁_pos : 0 < δ₁ := by positivity
        have hδ₂_pos : 0 < δ₂ := by positivity
        have hδ_lt : δ₂ < δ₁ :=
          one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
        have ht_ge : δ₁ ≤ t := by dsimp only [t, δ₁]; linarith
        have ht_le : t ≤ 1 / 2 := by dsimp only [t]; linarith
        have hδ_diff : δ₁ - δ₁ ^ 2 / 16 - δ₂ > 0 := by
          have hm1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          have hm2 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
          have heq : δ₁ - δ₁ ^ 2 / 16 - δ₂ =
              (15 * (m : ℝ) + 29) / (16 * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 3)) := by
            simp only [δ₁, δ₂]
            push_cast; field_simp [hm1.ne', hm2.ne']; ring
          rw [heq]; positivity
        have hquad_cmp : (1 / 2 + δ₂) ^ 2 ≤ (1 / 2 + t) ^ 2 - t ^ 2 / 16 := by
          have hδ₁_le : δ₁ ≤ 1 / 2 := by
            simp only [δ₁]; rw [one_div_le (by positivity) (by norm_num)]; linarith only
          have h1 : 0 ≤ (t - δ₁) * (1 - (t + δ₁) / 16) :=
            mul_nonneg (sub_nonneg.mpr ht_ge) (by linarith only [ht_le, hδ₁_le])
          have h3 : (1 / 2 + t) ^ 2 - t ^ 2 / 16 - (1 / 2 + δ₂) ^ 2 =
              (t - δ₁) * (1 - (t + δ₁) / 16) + (δ₁ - δ₁ ^ 2 / 16 - δ₂) +
                (t ^ 2 - δ₂ ^ 2) := by ring
          have h4 : 0 ≤ t ^ 2 - δ₂ ^ 2 := by nlinarith only [ht_ge, hδ_lt, hδ₂_pos]
          linarith only [h1, hδ_diff, h3, h4]
        have hx_sq_ge : (1 / 2 + δ₂) ^ 2 ≤ ‖x (m + 1)‖ ^ 2 := by
          have hrew : (1 / 2 + t) = ‖x m‖ := by dsimp only [t]; ring
          rw [← hrew] at hlb_sq
          exact hquad_cmp.trans hlb_sq
        nlinarith only [hx_sq_ge, norm_nonneg (x (m + 1)), hδ₂_pos]
    have hz_half : 1 / 2 ≤ ‖z‖ := by
      have hnorm_lim : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ‖z‖) :=
        continuous_norm.continuousAt.tendsto.comp hz
      have h12 : Tendsto (fun k : ℕ ↦ 1 / 2 + 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 / 2 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h12
      exact le_of_tendsto_of_tendsto h12 hnorm_lim (Eventually.of_forall hlower)
    have hz_le1 : ‖z‖ ≤ 1 := by
      have hnorm_lim : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ‖z‖) :=
        continuous_norm.continuousAt.tendsto.comp hz
      exact le_of_tendsto hnorm_lim (Eventually.of_forall hx_le1)
    have hcont1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, z⟫_ℝ) :=
      continuous_id.inner continuous_const
    have hcont2 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, rotMat2 0 1 z⟫_ℝ) :=
      continuous_id.inner continuous_const
    have hlim_z : Tendsto (fun k ↦ ⟪x k, z⟫_ℝ) atTop (𝓝 (‖z‖ ^ 2)) := by
      have h1 : Tendsto (fun k ↦ ⟪x k, z⟫_ℝ) atTop (𝓝 ⟪z, z⟫_ℝ) := (hcont1.tendsto z).comp hz
      rwa [real_inner_self_eq_norm_sq] at h1
    have hlim_Jz : Tendsto (fun k ↦ ⟪x k, rotMat2 0 1 z⟫_ℝ) atTop (𝓝 0) := by
      have h0 : ⟪z, rotMat2 0 1 z⟫_ℝ = 0 := by rw [real_inner_comm, rotMat2_inner 0 1, zero_mul]
      have h1 : Tendsto (fun k ↦ ⟪x k, rotMat2 0 1 z⟫_ℝ) atTop (𝓝 ⟪z, rotMat2 0 1 z⟫_ℝ) :=
        (hcont2.tendsto z).comp hz
      rwa [h0] at h1
    have hev1 : ∀ᶠ k in atTop, 1 / 8 ≤ ⟪x k, z⟫_ℝ :=
      hlim_z.eventually (Ici_mem_nhds (by nlinarith only [hz_half]))
    have hev2 : ∀ᶠ k in atTop, -(1 / 4 : ℝ) ≤ ⟪x k, rotMat2 0 1 z⟫_ℝ :=
      hlim_Jz.eventually (Ici_mem_nhds (by norm_num))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hev1.and hev2)
    have hJ_inner : ∀ u v : EuclideanSpace ℝ (Fin 2),
        ⟪rotMat2 0 1 u, rotMat2 0 1 v⟫_ℝ = ⟪u, v⟫_ℝ := fun u v ↦ by
      rw [inner_e2, inner_e2, rotMat2_apply_zero, rotMat2_apply_one,
        rotMat2_apply_zero, rotMat2_apply_one]; ring
    have htan_bd : ∀ k, K ≤ k →
        ⟪x (k + 1) - x k, rotMat2 0 1 z⟫_ℝ ≤ -(5 / 384 : ℝ) * (1 / ((k : ℝ) + 2)) := by
      intro k hk
      obtain ⟨hxz, hxJz⟩ := hK k hk
      set c := spiralScale (x k)
      set d := spiralScale (y k)
      have hc_nn : 0 ≤ c := spiralScale_nonneg (x k)
      have hd_nn : 0 ≤ d := spiralScale_nonneg (y k)
      have hcd : c ≤ d := hc_le_d k
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hinv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hxm_le1 : ‖x k‖ ≤ 1 := hx_le1 k
      have hxm_low := hlower k
      have hxm_half : 1 / 2 ≤ ‖x k‖ := by linarith only [hxm_low, hinv_pos]
      have hc_le_third : c ≤ 1 / 3 := by
        change spiralScale (x k) ≤ 1 / 3
        rw [spiralScale, max_eq_right (by linarith only [hxm_half]),
          div_le_iff₀ (by linarith only [norm_nonneg (x k)])]
        linarith only [hxm_le1]
      have hdiff_eq : x (k + 1) - x k = -(c * d / 16) • x k - (d / 4) • rotMat2 0 1 (x k) := by
        rw [hx_step_eq k, sub_smul, one_smul]
        dsimp only [c, d]
        module
      have hinner_eq : ⟪x (k + 1) - x k, rotMat2 0 1 z⟫_ℝ =
          -(c * d / 16) * ⟪x k, rotMat2 0 1 z⟫_ℝ - (d / 4) * ⟪x k, z⟫_ℝ := by
        rw [hdiff_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hJ_inner]
      have hc_lb : 1 / (2 * ((k : ℝ) + 2)) ≤ c := by
        change 1 / (2 * ((k : ℝ) + 2)) ≤ spiralScale (x k)
        rw [spiralScale, max_eq_right (by linarith only [hxm_half]),
          div_le_div_iff₀ (by positivity) (by linarith only [norm_nonneg (x k)])]
        have hgap : 1 / ((k : ℝ) + 2) ≤ ‖x k‖ - 1 / 2 := by linarith only [hxm_low]
        have h2eq : (1 / ((k : ℝ) + 2)) * (2 * ((k : ℝ) + 2)) = 2 := by field_simp [hk2.ne']
        have hmul1 : 2 ≤ (‖x k‖ - 1 / 2) * (2 * ((k : ℝ) + 2)) := by
          nlinarith only [hgap, hk2, h2eq]
        linarith only [hmul1, hxm_le1]
      have hneg_part : -(c * d / 16) * ⟪x k, rotMat2 0 1 z⟫_ℝ ≤ d / 192 := by
        by_cases hs : 0 ≤ ⟪x k, rotMat2 0 1 z⟫_ℝ
        · have h0 : -(c * d / 16) * ⟪x k, rotMat2 0 1 z⟫_ℝ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs
          linarith only [h0, hd_nn]
        · push Not at hs
          have hbound : 0 ≤ -⟪x k, rotMat2 0 1 z⟫_ℝ ∧ -⟪x k, rotMat2 0 1 z⟫_ℝ ≤ 1 / 4 :=
            ⟨by linarith only [hs], by linarith only [hxJz]⟩
          have hcd1 : c * d / 16 ≤ (1 / 3) * d / 16 := by
            nlinarith only [hc_le_third, hd_nn]
          have hneg_nn : 0 ≤ c * d / 16 := by positivity
          have h1 : c * d / 16 * (-⟪x k, rotMat2 0 1 z⟫_ℝ) ≤ (1 / 3) * d / 16 * (1 / 4) := by
            nlinarith only [hcd1, hneg_nn, hbound.1, hbound.2]
          linarith only [h1]
      have hmain_part : -(d / 4) * ⟪x k, z⟫_ℝ ≤ -(d / 32) := by nlinarith only [hd_nn, hxz]
      have hcomb : ⟪x (k + 1) - x k, rotMat2 0 1 z⟫_ℝ ≤ -(5 / 192 : ℝ) * d := by
        linarith only [hinner_eq, hneg_part, hmain_part]
      have hd_lb : 1 / (2 * ((k : ℝ) + 2)) ≤ d := hc_lb.trans hcd
      have h1 : -(5 / 192 : ℝ) * d ≤ -(5 / 192 : ℝ) * (1 / (2 * ((k : ℝ) + 2))) :=
        mul_le_mul_of_nonpos_left hd_lb (by norm_num)
      have h2 : -(5 / 192 : ℝ) * (1 / (2 * ((k : ℝ) + 2))) =
          -(5 / 384 : ℝ) * (1 / ((k : ℝ) + 2)) := by
        field_simp; ring
      linarith only [hcomb, h1, h2]
    have htend_harm : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (1 / ((K + j : ℕ) + 2 : ℝ)))
        atTop atTop := by
      have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
      have hcomp := hdiv.comp (tendsto_add_atTop_nat (K + 1))
      have hshift_sum : ∀ n,
          ∑ i ∈ Finset.range (n + (K + 1)), (1 / ((i : ℝ) + 1)) =
            ∑ i ∈ Finset.range (K + 1), (1 / ((i : ℝ) + 1)) +
              ∑ j ∈ Finset.range n, (1 / (((K + j : ℕ) : ℝ) + 2)) := by
        intro n
        rw [add_comm n (K + 1), Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; ring
      have hsub : Tendsto (fun n ↦ (∑ i ∈ Finset.range (n + (K + 1)), (1 / ((i : ℝ) + 1))) +
          -(∑ i ∈ Finset.range (K + 1), (1 / ((i : ℝ) + 1)))) atTop atTop :=
        hcomp.atTop_add tendsto_const_nhds
      exact hsub.congr fun n ↦ by rw [hshift_sum n]; ring
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend_harm ((2 * 384) / 5 + 1)).exists
    have htele : ∑ j ∈ Finset.range n, ⟪x (K + j + 1) - x (K + j), rotMat2 0 1 z⟫_ℝ =
        ⟪x (K + n) - x K, rotMat2 0 1 z⟫_ℝ := by
      rw [← sum_inner]
      have hsum_vec : ∑ j ∈ Finset.range n, (x (K + j + 1) - x (K + j)) = x (K + n) - x K := by
        clear hn
        induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih, add_assoc]; abel
      rw [hsum_vec]
    have hsum_ub : ⟪x (K + n) - x K, rotMat2 0 1 z⟫_ℝ ≤
        -(5 / 384 : ℝ) * ∑ j ∈ Finset.range n, (1 / ((K + j : ℕ) + 2 : ℝ)) := by
      rw [← htele, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := htan_bd (K + j) (Nat.le_add_right K j)
      push_cast at h1 ⊢
      linarith only [h1]
    have hsum_lb : -(2 : ℝ) ≤ ⟪x (K + n) - x K, rotMat2 0 1 z⟫_ℝ := by
      have hcs := abs_real_inner_le_norm (x (K + n) - x K) (rotMat2 0 1 z)
      have h1 : ‖x (K + n) - x K‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith only [hx_le1 (K + n), hx_le1 K])
      have hm : ‖rotMat2 0 1 z‖ = ‖z‖ := by
        have hsq : ‖rotMat2 0 1 z‖ ^ 2 = ‖z‖ ^ 2 := by rw [rotMat2_norm_sq]; ring
        nlinarith only [hsq, norm_nonneg (rotMat2 0 1 z), norm_nonneg z]
      have h2 : ‖rotMat2 0 1 z‖ ≤ 1 := hm ▸ hz_le1
      have h3 : ‖x (K + n) - x K‖ * ‖rotMat2 0 1 z‖ ≤ 2 := by
        nlinarith only [h1, h2, norm_nonneg (x (K + n) - x K), norm_nonneg (rotMat2 0 1 z)]
      linarith only [hcs, h3, (neg_le_abs _).trans (hcs.trans h3)]
    linarith only [hn, hsum_ub, hsum_lb]

/-- Infinite-dimensional counterexample complementing the `WeakSpace` and finite-dimensional
convergence theorems in Section 4: on the Hilbert space
`E := lp (fun _ : ℕ ↦ ℝ) 2`, the $7$-Lipschitz operator
$F(x) = \min\{1, \max(\|x\| - 2, \|T_w(x - e_0)\| + \max(0, 1 - \|x - e_0\|))\} x$ (where
$(T_w y)_n = y_n / (n + 1)$) with $T = 0$ satisfies $F + T$ has unique zero $\{0\}$, is
star-monotone on all of $\mathrm{zer}(F + T) = \{0\}$, yet along $x^k = e_0 + e_{k+1}$ we have
$\|F(x^k)\| \to 0$ and $x^k \rightharpoonup e_0$ weakly while $e_0 \notin \mathrm{zer}(F + T)$
(showing star-monotonicity on $\mathrm{zer}(F + T)$ does not give weak-strong demiclosedness in
infinite-dimensional Hilbert spaces). -/
theorem counterexample_star_mono_not_weaklyClosed_hilbert :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : E := lp.single 2 0 (1 : ℝ)
    let Tw : E → E := fun y ↦ ⟨fun n ↦ (1 / ((n : ℝ) + 1)) * y n,
      (lp.memℓp y).mono' fun n ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (div_le_one_of_le₀ (by linarith) (by positivity))⟩
    let c : E → ℝ := fun x ↦ min 1 (max (‖x‖ - 2) (‖Tw (x - e₀)‖ + max 0 (1 - ‖x - e₀‖)))
    let F : E → E := fun x ↦ c x • x
    let T := MonotoneOperator.ofFun (0 : E → E)
    let x : ℕ → E := fun k ↦ e₀ + lp.single 2 (k + 1) (1 : ℝ)
    IsLipschitzOp 7 F ∧
    MonotoneOperator.IsMaximalMonotone T ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    MonotoneOperator.zeroSet (compositeOp F T) = {0} ∧
    (∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z) ∧
    Tendsto (fun k ↦ ‖F (x k)‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E e₀)) ∧
    e₀ ∉ MonotoneOperator.zeroSet (compositeOp F T) := by
  intro E e₀ Tw c F T x
  have hTw_sub (u v : E) : Tw u - Tw v = Tw (u - v) := by
    ext n
    change (1 / ((n : ℝ) + 1)) * u n - (1 / ((n : ℝ) + 1)) * v n =
      (1 / ((n : ℝ) + 1)) * (u n - v n)
    ring
  have hTw_norm (u : E) : ‖Tw u‖ ≤ ‖u‖ := by
    refine lp.norm_mono (by norm_num) fun n ↦ ?_
    change ‖(1 / ((n : ℝ) + 1)) * u n‖ ≤ ‖u n‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))]
    exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hc_pos (u : E) : 0 < c u := by
    refine lt_min zero_lt_one (lt_of_lt_of_le ?_ (le_max_right _ _))
    by_cases h : ‖u - e₀‖ < 1
    · linarith [norm_nonneg (Tw (u - e₀)), le_max_right (0 : ℝ) (1 - ‖u - e₀‖)]
    · have hTw0 : Tw (u - e₀) ≠ 0 := fun h0 ↦ h <| by
        have hu : u = e₀ := by
          ext n
          have hn := congr_arg (fun z : E ↦ z n) h0
          change (1 / ((n : ℝ) + 1)) * (u n - e₀ n) = 0 at hn
          exact sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (by positivity))
        simp [hu]
      linarith [norm_pos_iff.mpr hTw0, le_max_left (0 : ℝ) (1 - ‖u - e₀‖)]
  have hF_lip : IsLipschitzOp 7 F := by
    have hmax_lip (a b a' b' : ℝ) : |max a b - max a' b'| ≤ max |a - a'| |b - b'| := by
      have h1 (x y z w : ℝ) : max x y - max z w ≤ max |x - z| |y - w| := by
        rcases le_total x y with h | h <;> simp only [max_eq_left, max_eq_right, h] <;>
          linarith [le_max_left z w, le_max_right z w,
            abs_le.mp (le_max_left |x - z| |y - w|), abs_le.mp (le_max_right |x - z| |y - w|)]
      have h2 : max a' b' - max a b ≤ max |a - a'| |b - b'| := by
        rw [← abs_sub_comm a' a, ← abs_sub_comm b' b]
        exact h1 a' b' a b
      exact abs_le.mpr ⟨by linarith, h1 a b a' b'⟩
    have hmin1 (p q : ℝ) : |min 1 p - min 1 q| ≤ |p - q| := by
      rcases le_total 1 p with hp | hp <;> rcases le_total 1 q with hq | hq <;>
        simp only [min_eq_left, min_eq_right, abs_le, hp, hq] <;> constructor <;>
        linarith [neg_le_abs (p - q), le_abs_self (p - q)]
    have hc_lip (u v : E) : |c u - c v| ≤ 2 * ‖u - v‖ := by
      have ha : |(‖u‖ - 2) - (‖v‖ - 2)| ≤ ‖u - v‖ := by
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le u v
      have hTw_lip : |‖Tw (u - e₀)‖ - ‖Tw (v - e₀)‖| ≤ ‖u - v‖ :=
        (abs_norm_sub_norm_le _ _).trans
          (by rw [hTw_sub, sub_sub_sub_cancel_right]; exact hTw_norm _)
      have hm_lip : |max 0 (1 - ‖u - e₀‖) - max 0 (1 - ‖v - e₀‖)| ≤ ‖u - v‖ :=
        (hmax_lip _ _ _ _).trans (max_le (by simp) (by
          rw [show (1 - ‖u - e₀‖) - (1 - ‖v - e₀‖) = ‖v - e₀‖ - ‖u - e₀‖ by ring]
          exact (abs_norm_sub_norm_le _ _).trans (by rw [sub_sub_sub_cancel_right, norm_sub_rev])))
      have hb : |(‖Tw (u - e₀)‖ + max 0 (1 - ‖u - e₀‖)) -
          (‖Tw (v - e₀)‖ + max 0 (1 - ‖v - e₀‖))| ≤ 2 * ‖u - v‖ := by
        have h1 := abs_add_le (‖Tw (u - e₀)‖ - ‖Tw (v - e₀)‖)
          (max 0 (1 - ‖u - e₀‖) - max 0 (1 - ‖v - e₀‖))
        rw [show ‖Tw (u - e₀)‖ + max 0 (1 - ‖u - e₀‖) -
            (‖Tw (v - e₀)‖ + max 0 (1 - ‖v - e₀‖)) =
            (‖Tw (u - e₀)‖ - ‖Tw (v - e₀)‖) +
              (max 0 (1 - ‖u - e₀‖) - max 0 (1 - ‖v - e₀‖)) by ring]
        linarith
      exact (hmin1 _ _).trans ((hmax_lip _ _ _ _).trans
        (max_le (ha.trans (by linarith [norm_nonneg (u - v)])) hb))
    have hcase (p q : E) (hq : ‖q‖ ≤ 3) : ‖F p - F q‖ ≤ 7 * ‖p - q‖ := by
      have hsplit : F p - F q = c p • (p - q) + (c p - c q) • q := by
        simp only [F, smul_sub, sub_smul]; abel
      have h1 : ‖c p • (p - q)‖ ≤ ‖p - q‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hc_pos p).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
      have h2 : ‖(c p - c q) • q‖ ≤ 6 * ‖p - q‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        linarith [mul_le_mul (hc_lip p q) hq (norm_nonneg q) (by positivity)]
      calc ‖F p - F q‖ ≤ ‖c p • (p - q)‖ + ‖(c p - c q) • q‖ := hsplit ▸ norm_add_le _ _
        _ ≤ ‖p - q‖ + 6 * ‖p - q‖ := add_le_add h1 h2
        _ = 7 * ‖p - q‖ := by ring
    intro u v
    by_cases hv : ‖v‖ ≤ 3
    · exact hcase u v hv
    · by_cases hu : ‖u‖ ≤ 3
      · rw [norm_sub_rev (F u) (F v), norm_sub_rev u v]; exact hcase v u hu
      · push Not at hu hv
        have hcu : c u = 1 := min_eq_left (le_trans (by linarith) (le_max_left _ _))
        have hcv : c v = 1 := min_eq_left (le_trans (by linarith) (le_max_left _ _))
        simp only [F, hcu, hcv, one_smul]; linarith [norm_nonneg (u - v)]
  have hzer : MonotoneOperator.zeroSet (compositeOp F T) = {0} := by
    ext u
    rw [mem_zeroSet_compositeOp_iff]
    simp only [T, MonotoneOperator.mem_ofFun_iff, Pi.zero_apply, mem_singleton_iff,
      neg_eq_iff_eq_neg, neg_zero, F, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (hc_pos u).ne', fun h ↦ Or.inr h⟩
  have hstar : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z := by
    intro z hz v
    rw [hzer, mem_singleton_iff] at hz; subst hz
    rw [show F 0 = 0 from smul_zero _, sub_zero, sub_zero]
    simp only [F, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg (hc_pos v).le (sq_nonneg _)
  have htend_F : Tendsto (fun k ↦ ‖F (x k)‖) atTop (𝓝 0) := by
    have hx_bd (k : ℕ) : ‖x k‖ ≤ 2 := by
      have he0 : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
      have hek : ‖(lp.single (2 : ENNReal) (k + 1) (1 : ℝ) : E)‖ = 1 := by
        simp [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
      linarith [norm_add_le e₀ (lp.single (2 : ENNReal) (k + 1) (1 : ℝ))]
    have hc_le (k : ℕ) : c (x k) ≤ 1 / ((k : ℝ) + 2) := by
      have hsub : x k - e₀ = lp.single 2 (k + 1) (1 : ℝ) := by dsimp only [x]; abel
      have hdiff_n : ‖x k - e₀‖ = 1 := by
        rw [hsub]; simp [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
      have hTw_eq : Tw (x k - e₀) = lp.single 2 (k + 1) (1 / ((k : ℝ) + 2)) := by
        ext n; simp only [Tw, hsub, lp.coeFn_single]
        by_cases hn : n = k + 1
        · subst hn; simp [Pi.single_eq_same]; ring
        · simp [Pi.single_eq_of_ne hn]
      have hTw_n : ‖Tw (x k - e₀)‖ = 1 / ((k : ℝ) + 2) := by
        rw [hTw_eq, lp.norm_single (by norm_num : (0 : ENNReal) < 2),
          Real.norm_of_nonneg (by positivity)]
      refine (min_le_right _ _).trans (max_le (by
        linarith [hx_bd k, show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]) ?_)
      rw [hTw_n, hdiff_n]; norm_num
    have hbd (k : ℕ) : ‖F (x k)‖ ≤ 2 / ((k : ℝ) + 2) := by
      rw [show F (x k) = c (x k) • x k from rfl, norm_smul, Real.norm_of_nonneg (hc_pos _).le]
      have hm := mul_le_mul (hc_le k) (hx_bd k) (norm_nonneg _) (by positivity)
      linarith [hm, show (1 / ((k : ℝ) + 2)) * 2 = 2 / ((k : ℝ) + 2) by ring]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htend_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E e₀)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    set g := (InnerProductSpace.toDual ℝ E).symm f
    have hfeq (k : ℕ) : f (x k) = f e₀ + g (k + 1) := by
      have h1 : f (x k) = ⟪g, x k⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply (x := x k) (y := f)).symm
      have h2 : f e₀ = ⟪g, e₀⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply (x := e₀) (y := f)).symm
      rw [h1, h2]
      dsimp only [x]
      rw [inner_add_right, lp.inner_single_right (k + 1)]; simp [RCLike.inner_apply]
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ ‖g n‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((lp.memℓp g).summable
          (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).tendsto_atTop_zero
      have hnorm : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 0) := by
        simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hlim : Tendsto (fun k ↦ f e₀ + g (k + 1)) atTop (𝓝 (f e₀)) := by
      simpa using tendsto_const_nhds.add (hg_lim.comp (tendsto_add_atTop_nat 1))
    exact hlim.congr fun k ↦ (hfeq k).symm
  refine ⟨hF_lip, MonotoneOperator.isMaximalMonotone_zero, zeroOp_isKCyclicallyMonotone,
    hzer, hstar, htend_F, htend_weak, ?_⟩
  rw [hzer, mem_singleton_iff]
  intro h0
  have h1 := congr_arg (fun z : E ↦ z 0) h0
  simp [e₀] at h1

end StarMonotonicityCounterexamples

end Papers.arxiv_2303_17192
