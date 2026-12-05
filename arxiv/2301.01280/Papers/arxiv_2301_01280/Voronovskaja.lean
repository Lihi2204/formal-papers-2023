module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Acu, Ioan Rasa, "An asymptotic
   formula for Aldaz-Kounchev-Render operators on the hypercube", arXiv:2301.01280 (v1),
   https://arxiv.org/abs/2301.01280v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01280.Operators
public import Papers.arxiv_2301_01280.SquareTaylor

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Univariate and Bivariate Voronovskaja Formulas for Aldaz–Kounchev–Render Operators

Asymptotic Voronovskaja-type formulas under standard Lean axioms for the univariate and
bivariate classical Bernstein operators $B_n^{[1]}, B_n^{[2]}$ and the Aldaz–Kounchev–Render (AKR)
positive linear operators $B_{n, 2}^{[1]}, B_{n, 2}^{[2]}$ on the closed unit interval
`unitInterval` and closed unit square `unitInterval ×ˢ unitInterval`.

## Main declarations

- Univariate Voronovskaja asymptotics:
  - `Papers.arxiv_2301_01280.tendsto_bernsteinUnivariate_voronovskaja`: classical Bernstein
    Voronovskaja formula for $f \in C^2([0, 1])$.
  - `Papers.arxiv_2301_01280.tendsto_akrUnivariate_sub_bernstein`: first-order node-drift limit
    $n (B_{n, 2}^{[1]} f(x) - B_n^{[1]} f(x)) \to -\frac{1 - x}{2} f'(x)$ for $0 < x \le 1$.
  - `Papers.arxiv_2301_01280.tendsto_akrUnivariate_voronovskaja`,
    `Papers.arxiv_2301_01280.tendsto_akrUnivariate_voronovskaja_of_contDiff`,
    `Papers.arxiv_2301_01280.not_tendsto_akrUnivariate_voronovskaja_at_zero`: univariate AKR
    Voronovskaja formula on $(0, 1]$ and boundary sharpness at $x = 0$.
- Classical bivariate Bernstein Voronovskaja formula:
  - `Papers.arxiv_2301_01280.tendsto_bernsteinBivariate_voronovskaja`,
    `Papers.arxiv_2301_01280.tendsto_bernsteinBivariate_voronovskaja_of_contDiff`: second-order
    asymptotic expansion of $n (B_n^{[2]} f(x, y) - f(x, y))$ on $[0, 1]^2$.
- Bivariate AKR Taylor decomposition $E_n, F_n, G_n$:
  - `Papers.arxiv_2301_01280.akrDriftX`, `Papers.arxiv_2301_01280.akrDriftY`,
    `Papers.arxiv_2301_01280.akrTaylorRem`: horizontal drift $E_n f(x, y)$, vertical drift
    $F_n f(x, y)$, and quadratic Taylor remainder $G_n f(x, y)$.
  - `Papers.arxiv_2301_01280.mul_akrBivariate_sub_bernsteinBivariate_eq`,
    `Papers.arxiv_2301_01280.exists_lagrange_summand_akrTaylorRem`,
    `Papers.arxiv_2301_01280.exists_lagrange_akrTaylorRem`: exact algebraic decomposition and
    Lagrange second-partial representation of $G_n f(x, y)$.
  - `Papers.arxiv_2301_01280.tendsto_akrTaylorRem`,
    `Papers.arxiv_2301_01280.tendsto_akrDriftX`,
    `Papers.arxiv_2301_01280.tendsto_akrDriftY`,
    `Papers.arxiv_2301_01280.tendsto_akrBivariate_sub_bernsteinBivariate`: asymptotic limits of
    $G_n$, $E_n$, $F_n$, and $n (B_{n, 2}^{[2]} f - B_n^{[2]} f)$.
- Main bivariate AKR Voronovskaja theorem, boundary regimes, and witnesses:
  - `Papers.arxiv_2301_01280.tendsto_akrBivariate_voronovskaja`,
    `Papers.arxiv_2301_01280.tendsto_akrBivariate_voronovskaja_fderivWithin`,
    `Papers.arxiv_2301_01280.tendsto_akrBivariate_voronovskaja_of_contDiff`: bivariate AKR
    Voronovskaja formula for $f \in C^2([0, 1]^2)$ and $0 < x, y \le 1$.
  - `Papers.arxiv_2301_01280.tendsto_akrBivariate_voronovskaja_zero_left`,
    `Papers.arxiv_2301_01280.tendsto_akrBivariate_voronovskaja_zero_right`,
    `Papers.arxiv_2301_01280.tendsto_akrBivariate_voronovskaja_zero_zero`: exact boundary
    asymptotics along $\{0\} \times (0, 1]$, $(0, 1] \times \{0\}$, and $(0, 0)$.
  - `Papers.arxiv_2301_01280.exists_nontrivial_akrBivariate_voronovskaja_witness`,
    `Papers.arxiv_2301_01280.not_tendsto_akrBivariate_voronovskaja_at_zero_left`,
    `Papers.arxiv_2301_01280.not_tendsto_akrBivariate_voronovskaja_at_zero_right`: coupled cubic
    non-vacuity witness and sharpness counterexamples for the positivity hypotheses $0 < x$ and
    $0 < y$.

## Source correspondence

- `main.tex`, lines 116–122: univariate AKR and Bernstein
  Voronovskaja formulas and difference limit $n (B_{n, 2}^{[1]} f(x) - B_n^{[1]} f(x))$.
- `main.tex`, Theorem 2.1: bivariate AKR
  Voronovskaja formula on $(0, 1]^2$.
- `main.tex`, lines 141–198: decomposition into $E_n f + F_n f +
  G_n f$, remainder vanishing , horizontal drift , vertical drift
  , operator difference , and bivariate Bernstein Voronovskaja
  formula .

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology unitInterval ContDiff

namespace Papers.arxiv_2301_01280

/-! ### Private summation and limit helpers -/

private lemma coe_bernstein_z {n : ℕ} (k : Fin (n + 1)) :
    (bernstein.z k : ℝ) = (k : ℝ) / n := rfl

private lemma sum_univ_eq_zero_add_filter_one_le (n : ℕ) (g : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1), g k) =
      g 0 + ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))), g k := by
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i.succ) (fun i _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.succ_injective n h) ?_ (fun _ _ ↦ rfl)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    simp at hk
  obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hk0
  exact ⟨i, Finset.mem_univ i, rfl⟩

private lemma tendsto_bernsteinPosLinearMap_apply (g : C(unitInterval, ℝ)) (x : unitInterval) :
    Tendsto (fun n : ℕ ↦ bernsteinPosLinearMap n g x) atTop (𝓝 (g x)) :=
  ((ContinuousMap.evalCLM ℝ x).continuous.tendsto g).comp (tendsto_bernsteinPosLinearMap g)

private lemma tendsto_one_sub_pow_mul_const {x : unitInterval} (hx : 0 < (x : ℝ)) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - (x : ℝ)) ^ n * c) atTop (𝓝 0) := by
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr x.2.2) (by linarith)).mul_const c

private lemma bernstein_zero_left_eq_ite {n : ℕ} (k : Fin (n + 1)) :
    bernstein n k 0 = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [bernstein_apply]
  · have hk_ne : (k : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hk
    simp [hk, bernstein_apply, zero_pow hk_ne]

/-! ### Univariate Bernstein and AKR Voronovskaja formulas -/

/-- Classical univariate Voronovskaja formula on `unitInterval`: for $f \in C^2([0, 1])$ and
`x : unitInterval`, $n (B_n^{[1]} f(x) - f(x)) \to \frac{x (1 - x)}{2} f''(x)$. -/
theorem tendsto_bernsteinUnivariate_voronovskaja {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f unitInterval) (x : unitInterval) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (bernsteinPosLinearMap n (restrictUnitInterval f hf.continuousOn) x - f x))
      atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 * iteratedDerivWithin 2 f unitInterval x)) := by
  simpa using tendsto_bernsteinPosLinearMap_voronovskaya
    (d₁ := derivWithin f unitInterval x)
    (d₂ := iteratedDerivWithin 2 f unitInterval x)
    (restrictUnitInterval f hf.continuousOn)
    (tendsto_peano_remainder_unitInterval hf x)

/-- Asymptotic first-order node-drift limit between the univariate AKR operator $B_{n, 2}^{[1]}$
and the classical Bernstein operator $B_n^{[1]}$: for $f \in C^2([0, 1])$ and $0 < x \le 1$,
$n (B_{n, 2}^{[1]} f(x) - B_n^{[1]} f(x)) \to -\frac{1 - x}{2} f'(x)$. -/
theorem tendsto_akrUnivariate_sub_bernstein {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f unitInterval) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          (akrUnivariate n 2 (restrictUnitInterval f hf.continuousOn) x -
            bernsteinPosLinearMap n (restrictUnitInterval f hf.continuousOn) x))
      atTop
      (𝓝 (-(1 - (x : ℝ)) / 2 * derivWithin f unitInterval x)) := by
  have hf1 : ContDiffOn ℝ 1 f unitInterval := hf.of_le (by norm_num)
  let gFun : ℝ → ℝ := fun s ↦ (1 - s) * derivWithin f unitInterval s
  have hg_cont : ContinuousOn gFun unitInterval :=
    (continuousOn_const.sub continuousOn_id).mul (continuousOn_derivWithin_unitInterval hf1)
  let g : C(unitInterval, ℝ) := restrictUnitInterval gFun hg_cont
  let D : ℕ → ℝ := fun n ↦
    (n : ℝ) * ∑ k : Fin (n + 1),
      bernstein n k x * ((akrNode 2 n k : ℝ) - (k : ℝ) / n) *
        derivWithin f unitInterval (bernstein.z k)
  let Q : ℕ → ℝ := fun n ↦
    (n : ℝ) * ∑ k : Fin (n + 1),
      bernstein n k x *
        (f (akrNode 2 n k) - f (bernstein.z k) -
          ((akrNode 2 n k : ℝ) - (k : ℝ) / n) * derivWithin f unitInterval (bernstein.z k))
  have hD_lim : Tendsto D atTop (𝓝 (-(1 - (x : ℝ)) / 2 * derivWithin f unitInterval x)) := by
    obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_abs_derivWithin_unitInterval_le hf1
    let R₁ : ℕ → ℝ := fun n ↦
      (n : ℝ) * ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
        bernstein n k x * akrRemainder n k * derivWithin f unitInterval (bernstein.z k)
    let R₀ : ℕ → ℝ := fun n ↦
      (1 - (x : ℝ)) ^ n * (derivWithin f unitInterval 0 / 2)
    have hmain : Tendsto (fun n : ℕ ↦ -(1 / 2 : ℝ) * bernsteinPosLinearMap n g x) atTop
        (𝓝 (-(1 - (x : ℝ)) / 2 * derivWithin f unitInterval x)) := by
      have hb := (tendsto_bernsteinPosLinearMap_apply g x).const_mul (-(1 / 2 : ℝ))
      rwa [show -(1 / 2 : ℝ) * g x = -(1 - (x : ℝ)) / 2 * derivWithin f unitInterval x by
        simp only [g, gFun, restrictUnitInterval_apply]; ring] at hb
    have hR₁ : Tendsto R₁ atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using (tendsto_mul_sum_fin_bernstein_akrRemainder hx).const_mul M₁)
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have hsum_le :
          |∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
              bernstein n k x * akrRemainder n k * derivWithin f unitInterval (bernstein.z k)| ≤
            M₁ * ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
              bernstein n k x * akrRemainder n k := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hrem_nn := akrRemainder_nonneg hn hk (Nat.le_of_lt_succ k.2)
        rw [abs_mul, abs_mul, abs_of_nonneg bernstein_nonneg, abs_of_nonneg hrem_nn, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hM₁ (bernstein.z k))
          (mul_nonneg bernstein_nonneg hrem_nn)
      exact (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)).trans_eq (by ring)
    have hR₀ : Tendsto R₀ atTop (𝓝 0) :=
      tendsto_one_sub_pow_mul_const hx (derivWithin f unitInterval 0 / 2)
    have hcomb := (hmain.sub hR₁).add hR₀
    rw [sub_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hD_rew : D n =
        -(1 / 2 : ℝ) * bernsteinPosLinearMap n g x -
          (n : ℝ) * ∑ k : Fin (n + 1),
            bernstein n k x * akrRemainder n k * derivWithin f unitInterval (bernstein.z k) := by
      dsimp only [D]
      rw [bernsteinPosLinearMap_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g, gFun, restrictUnitInterval_apply, coe_bernstein_z]
      rw [coe_akrNode_two_sub_div hn k]
      field_simp
      ring
    rw [hD_rew, sum_univ_eq_zero_add_filter_one_le n
      (fun k ↦ bernstein n k x * akrRemainder n k * derivWithin f unitInterval (bernstein.z k))]
    dsimp only [R₁, R₀]
    simp only [Fin.val_zero, akrRemainder_zero, bernstein.z_zero, Icc.coe_zero, bernstein_apply,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero]
    field_simp
    ring
  have hQ_lim : Tendsto Q atTop (𝓝 0) := by
    obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := exists_abs_iteratedDerivWithin_two_unitInterval_le hf
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (M₂ / 2))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [Real.norm_eq_abs]
    dsimp only [Q]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hterm : ∀ k : Fin (n + 1),
        |f (akrNode 2 n k) - f (bernstein.z k) -
            ((akrNode 2 n k : ℝ) - (k : ℝ) / n) * derivWithin f unitInterval (bernstein.z k)| ≤
          M₂ / (2 * (n : ℝ) ^ 2) := fun k ↦ by
      obtain ⟨ξ, hξ⟩ := exists_lagrange_remainder_unitInterval hf (bernstein.z k) (akrNode 2 n k)
      simp only [coe_bernstein_z] at hξ ⊢
      rw [hξ, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
      have hsq := sq_coe_akrNode_two_sub_le hn k
      calc
        ((akrNode 2 n k : ℝ) - (k : ℝ) / n) ^ 2 / 2 *
            |iteratedDerivWithin 2 f unitInterval ξ| ≤
            (1 / (n : ℝ) ^ 2) / 2 * M₂ :=
          mul_le_mul (div_le_div_of_nonneg_right hsq zero_le_two) (hM₂ ξ)
            (abs_nonneg _) (by positivity)
        _ = M₂ / (2 * (n : ℝ) ^ 2) := by ring
    calc
      (n : ℝ) * |∑ k : Fin (n + 1), bernstein n k x *
          (f (akrNode 2 n k) - f (bernstein.z k) -
            ((akrNode 2 n k : ℝ) - (k : ℝ) / n) * derivWithin f unitInterval (bernstein.z k))| ≤
          (n : ℝ) * ∑ k : Fin (n + 1), bernstein n k x * (M₂ / (2 * (n : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          (Nat.cast_nonneg n)
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg bernstein_nonneg]
        exact mul_le_mul_of_nonneg_left (hterm k) bernstein_nonneg
      _ = (n : ℝ) * (M₂ / (2 * (n : ℝ) ^ 2)) := by
        rw [← Finset.sum_mul, bernstein.probability, one_mul]
      _ = M₂ / 2 / (n : ℝ) := by field_simp
  have hsum := hD_lim.add hQ_lim
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  dsimp only [D, Q]
  rw [akrUnivariate_apply, bernsteinPosLinearMap_apply, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [restrictUnitInterval_apply]
    ring

/-- Univariate AKR Voronovskaja formula for $j = 2$: for $f \in C^2([0, 1])$ and $0 < x \le 1$,
$n (B_{n, 2}^{[1]} f(x) - f(x)) \to \frac{x (1 - x)}{2} f''(x) - \frac{1 - x}{2} f'(x)$. -/
theorem tendsto_akrUnivariate_voronovskaja {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f unitInterval) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (akrUnivariate n 2 (restrictUnitInterval f hf.continuousOn) x - f x))
      atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 * iteratedDerivWithin 2 f unitInterval x -
        (1 - (x : ℝ)) / 2 * derivWithin f unitInterval x)) := by
  have h := (tendsto_bernsteinUnivariate_voronovskaja hf x).add
    (tendsto_akrUnivariate_sub_bernstein hf hx)
  rw [show (x : ℝ) * (1 - x) / 2 * iteratedDerivWithin 2 f unitInterval x +
      -(1 - (x : ℝ)) / 2 * derivWithin f unitInterval x =
      (x : ℝ) * (1 - x) / 2 * iteratedDerivWithin 2 f unitInterval x -
        (1 - (x : ℝ)) / 2 * derivWithin f unitInterval x by ring] at h
  exact h.congr fun n ↦ by ring

/-- Univariate AKR Voronovskaja formula for globally $C^2$ functions `f : ℝ → ℝ` at `x ∈ (0, 1]`,
expressed in terms of global `iteratedDeriv 2 f` and `deriv f`. -/
theorem tendsto_akrUnivariate_voronovskaja_of_contDiff {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (akrUnivariate n 2 (restrictUnitInterval f hf.contDiffOn.continuousOn) x - f x))
      atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 * iteratedDeriv 2 f x -
        (1 - (x : ℝ)) / 2 * deriv f x)) := by
  rw [← iteratedDerivWithin_two_unitInterval_eq_iteratedDeriv_of_contDiff hf x,
    ← derivWithin_unitInterval_eq_deriv_of_contDiff (hf.of_le (by norm_num)) x]
  exact tendsto_akrUnivariate_voronovskaja hf.contDiffOn hx

/-- Boundary sharpness of the positivity hypothesis $0 < x$ in the univariate AKR Voronovskaja
formula: at $x = 0$, the interior formula fails in general for $f \in C^2([0, 1])$. -/
theorem not_tendsto_akrUnivariate_voronovskaja_at_zero :
    ¬ ∀ {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f unitInterval),
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ) * (akrUnivariate n 2 (restrictUnitInterval f hf.continuousOn) 0 - f 0))
        atTop
        (𝓝 (((0 : unitInterval) : ℝ) * (1 - (0 : unitInterval)) / 2 *
              iteratedDerivWithin 2 f unitInterval 0 -
            (1 - ((0 : unitInterval) : ℝ)) / 2 * derivWithin f unitInterval 0)) := by
  intro hall
  have hid : ContDiff ℝ 2 (fun s : ℝ ↦ s) := contDiff_id
  have hlim := hall hid.contDiffOn
  have hzero : Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          (akrUnivariate n 2 (restrictUnitInterval (fun s : ℝ ↦ s) hid.contDiffOn.continuousOn) 0 -
            0))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [akrUnivariate_apply_zero (by decide : 1 ≤ 2), restrictUnitInterval_apply, Icc.coe_zero,
      sub_self, mul_zero]
  have hd1 : derivWithin (fun s : ℝ ↦ s) unitInterval 0 = 1 := by
    simpa only [Icc.coe_zero, deriv_id''] using
      derivWithin_unitInterval_eq_deriv_of_contDiff (hid.of_le (by norm_num)) 0
  rw [hd1] at hlim
  have heq := tendsto_nhds_unique hzero hlim
  simp only [Icc.coe_zero] at heq
  norm_num at heq

/-! ### Classical bivariate Bernstein Voronovskaja formula -/

/-- Classical bivariate Bernstein Voronovskaja formula on the closed unit square: for any
$f \in C^2([0, 1]^2)$ and `x y : unitInterval`,
$n (B_n^{[2]} f(x, y) - f(x, y)) \to \frac{x (1 - x)}{2} f''_{x^2}(x, y) +
\frac{y (1 - y)}{2} f''_{y^2}(x, y)$. -/
theorem tendsto_bernsteinBivariate_voronovskaja {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (bernsteinBivariate n (restrictUnitSquare f hf.continuousOn) (x, y) - f (x, y)))
      atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 *
            iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval x +
          (y : ℝ) * (1 - y) / 2 *
            iteratedDerivWithin 2 (fun t ↦ f (x, t)) unitInterval y)) := by
  let τ : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
  let dx : C(unitInterval, ℝ) := τ - .const unitInterval (x : ℝ)
  let dy : C(unitInterval, ℝ) := τ - .const unitInterval (y : ℝ)
  let c₀ : ℝ := f (x, y)
  let c₁ : ℝ := derivWithin (fun s ↦ f (s, y)) unitInterval x
  let c₂ : ℝ := derivWithin (fun t ↦ f (x, t)) unitInterval y
  let c₁₁ : ℝ := iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval x
  let c₁₂ : ℝ := derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval x) unitInterval y
  let c₂₂ : ℝ := iteratedDerivWithin 2 (fun t ↦ f (x, t)) unitInterval y
  let P : C(unitInterval × unitInterval, ℝ) :=
    c₀ • tensorPure 1 1 + c₁ • tensorPure dx 1 + c₂ • tensorPure 1 dy +
      (c₁₁ / 2) • tensorPure (dx ^ 2) 1 + c₁₂ • tensorPure dx dy +
      (c₂₂ / 2) • tensorPure 1 (dy ^ 2)
  let F : C(unitInterval × unitInterval, ℝ) := restrictUnitSquare f hf.continuousOn
  let H : C(unitInterval × unitInterval, ℝ) := F - P
  have hP_eval : ∀ n : ℕ, n ≠ 0 →
      (n : ℝ) * (bernsteinBivariate n P (x, y) - f (x, y)) =
        (x : ℝ) * (1 - x) / 2 * c₁₁ + (y : ℝ) * (1 - y) / 2 * c₂₂ := fun n hn ↦ by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hdx1 : bernsteinPosLinearMap n dx x = 0 := by
      rw [← pow_one dx, ← PositiveLinearMap.centralMoment_def,
        bernsteinPosLinearMap_centralMoment_one hn]
    have hdy1 : bernsteinPosLinearMap n dy y = 0 := by
      rw [← pow_one dy, ← PositiveLinearMap.centralMoment_def,
        bernsteinPosLinearMap_centralMoment_one hn]
    have hdx2 : bernsteinPosLinearMap n (dx ^ 2) x = (x : ℝ) * (1 - x) / n := by
      rw [← PositiveLinearMap.centralMoment_def, bernsteinPosLinearMap_centralMoment_two hn]
    have hdy2 : bernsteinPosLinearMap n (dy ^ 2) y = (y : ℝ) * (1 - y) / n := by
      rw [← PositiveLinearMap.centralMoment_def, bernsteinPosLinearMap_centralMoment_two hn]
    dsimp only [P]
    simp only [map_add, map_smul, bernsteinBivariate_tensorPure, bernsteinPosLinearMap_one,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, tensorPure_apply, ContinuousMap.one_apply,
      smul_eq_mul, hdx1, hdy1, hdx2, hdy2]
    dsimp only [c₀]
    field_simp
    ring
  have hH_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * bernsteinBivariate n H (x, y)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := ε / 4
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    obtain ⟨C, hC_nonneg, hC⟩ := forall_eps_exists_taylor2_bound_unitSquare hf (x, y) hε'
    have hpt : |H| ≤
        ε' • (tensorPure (dx ^ 2) 1 + tensorPure 1 (dy ^ 2)) +
          C • (tensorPure (dx ^ 4) 1 + tensorPure 1 (dy ^ 4)) :=
      ContinuousMap.le_def.mpr fun p ↦ by
        have hp := hC p
        simp only [H, F, P, c₀, c₁, c₂, c₁₁, c₁₂, c₂₂, dx, dy, τ, ContinuousMap.abs_apply,
          ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          ContinuousMap.pow_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
          ContinuousMap.const_apply, ContinuousMap.one_apply, restrictUnitSquare_apply,
          tensorPure_apply, smul_eq_mul, mul_one, one_mul] at hp ⊢
        refine (le_of_eq ?_).trans hp
        congr 1
        ring
    have hm4 : Tendsto
        (fun n : ℕ ↦ C * ((n : ℝ) * (bernsteinPosLinearMap n).centralMoment 4 x +
          (n : ℝ) * (bernsteinPosLinearMap n).centralMoment 4 y))
        atTop (𝓝 0) := by
      simpa using ((tendsto_mul_bernsteinPosLinearMap_centralMoment_four x).add
        (tendsto_mul_bernsteinPosLinearMap_centralMoment_four y)).const_mul C
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hm4) (ε / 2) (half_pos hε)
    refine ⟨max 1 N, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
    have hn_ne : n ≠ 0 := by omega
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
    have hN_n := hN n ((le_max_right 1 N).trans hn)
    rw [Real.dist_eq, sub_zero] at hN_n ⊢
    have hmon : |bernsteinBivariate n H (x, y)| ≤
        bernsteinBivariate n
          (ε' • (tensorPure (dx ^ 2) 1 + tensorPure 1 (dy ^ 2)) +
            C • (tensorPure (dx ^ 4) 1 + tensorPure 1 (dy ^ 4)))
          (x, y) :=
      ((bernsteinBivariate n).abs_apply_le_apply_abs H (x, y)).trans
        ((bernsteinBivariate n).monotone hpt (x, y))
    have hdx2 : bernsteinPosLinearMap n (dx ^ 2) x = (x : ℝ) * (1 - x) / n := by
      rw [← PositiveLinearMap.centralMoment_def, bernsteinPosLinearMap_centralMoment_two hn_ne]
    have hdy2 : bernsteinPosLinearMap n (dy ^ 2) y = (y : ℝ) * (1 - y) / n := by
      rw [← PositiveLinearMap.centralMoment_def, bernsteinPosLinearMap_centralMoment_two hn_ne]
    have hdx4 : bernsteinPosLinearMap n (dx ^ 4) x =
        (bernsteinPosLinearMap n).centralMoment 4 x := rfl
    have hdy4 : bernsteinPosLinearMap n (dy ^ 4) y =
        (bernsteinPosLinearMap n).centralMoment 4 y := rfl
    have hrhs_eval :
        bernsteinBivariate n
            (ε' • (tensorPure (dx ^ 2) 1 + tensorPure 1 (dy ^ 2)) +
              C • (tensorPure (dx ^ 4) 1 + tensorPure 1 (dy ^ 4)))
            (x, y) =
          ε' * ((x : ℝ) * (1 - x) / n + (y : ℝ) * (1 - y) / n) +
            C * ((bernsteinPosLinearMap n).centralMoment 4 x +
              (bernsteinPosLinearMap n).centralMoment 4 y) := by
      simp only [map_add, map_smul, bernsteinBivariate_tensorPure, bernsteinPosLinearMap_one,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, tensorPure_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one, one_mul, hdx2, hdy2, hdx4, hdy4]
    rw [hrhs_eval] at hmon
    have hmul := mul_le_mul_of_nonneg_left hmon (Nat.cast_nonneg n)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hquad_rew : (n : ℝ) * (ε' * ((x : ℝ) * (1 - x) / n + (y : ℝ) * (1 - y) / n) +
          C * ((bernsteinPosLinearMap n).centralMoment 4 x +
            (bernsteinPosLinearMap n).centralMoment 4 y)) =
        ε' * ((x : ℝ) * (1 - x) + (y : ℝ) * (1 - y)) +
          C * ((n : ℝ) * (bernsteinPosLinearMap n).centralMoment 4 x +
            (n : ℝ) * (bernsteinPosLinearMap n).centralMoment 4 y) := by
      field_simp
    rw [hquad_rew] at hmul
    have hx1 : (x : ℝ) * (1 - x) ≤ 1 := by nlinarith [x.2.1, x.2.2]
    have hy1 : (y : ℝ) * (1 - y) ≤ 1 := by nlinarith [y.2.1, y.2.2]
    have hε'_le : ε' * ((x : ℝ) * (1 - x) + (y : ℝ) * (1 - y)) ≤ ε / 2 := by
      dsimp only [ε']
      nlinarith
    have h4_lt : C * ((n : ℝ) * (bernsteinPosLinearMap n).centralMoment 4 x +
        (n : ℝ) * (bernsteinPosLinearMap n).centralMoment 4 y) < ε / 2 :=
      (le_abs_self _).trans_lt hN_n
    linarith
  have hmain := (tendsto_const_nhds
    (x := (x : ℝ) * (1 - x) / 2 * c₁₁ + (y : ℝ) * (1 - y) / 2 * c₂₂)).add hH_lim
  rw [add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hFP : bernsteinBivariate n F (x, y) =
      bernsteinBivariate n P (x, y) + bernsteinBivariate n H (x, y) := by
    have hadd : F = P + H := by ext p; simp [H]
    rw [hadd, map_add, ContinuousMap.add_apply]
  change (x : ℝ) * (1 - x) / 2 * c₁₁ + (y : ℝ) * (1 - y) / 2 * c₂₂ +
      (n : ℝ) * bernsteinBivariate n H (x, y) =
    (n : ℝ) * (bernsteinBivariate n F (x, y) - f (x, y))
  rw [← hP_eval n hn, hFP]
  ring

/-- Classical bivariate Bernstein Voronovskaja formula for globally $C^2$ functions
`f : ℝ × ℝ → ℝ` on `unitInterval × unitInterval`, written with global `iteratedDeriv 2`. -/
theorem tendsto_bernsteinBivariate_voronovskaja_of_contDiff {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x y : unitInterval) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          (bernsteinBivariate n (restrictUnitSquare f hf.contDiffOn.continuousOn) (x, y) -
            f (x, y)))
      atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 * iteratedDeriv 2 (fun s ↦ f (s, y)) x +
          (y : ℝ) * (1 - y) / 2 * iteratedDeriv 2 (fun t ↦ f (x, t)) y)) := by
  rw [← iteratedDerivWithin_two_slice_fst_of_contDiff hf x y,
    ← iteratedDerivWithin_two_slice_snd_of_contDiff hf x y]
  exact tendsto_bernsteinBivariate_voronovskaja hf.contDiffOn x y

/-! ### Bivariate AKR Taylor decomposition $E_n, F_n, G_n$ and drift/remainder limits -/

/-- First-order horizontal node-drift sum $E_n f(x, y)$ in the Taylor decomposition of
$n (B_{n, 2}^{[2]} f(x, y) - B_n^{[2]} f(x, y))$. -/
noncomputable def akrDriftX (n : ℕ) (f : ℝ × ℝ → ℝ) (x y : unitInterval) : ℝ :=
  (n : ℝ) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
    bernstein n k x * bernstein n l y *
      (Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) - (k : ℝ) / n) *
      derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k)

/-- Definitional equation for `akrDriftX`. -/
lemma akrDriftX_def (n : ℕ) (f : ℝ × ℝ → ℝ) (x y : unitInterval) :
    akrDriftX n f x y =
      (n : ℝ) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        bernstein n k x * bernstein n l y *
          (Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) - (k : ℝ) / n) *
          derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k) := rfl

/-- Representation of `akrDriftX` via `akrNode 2 n k` for `2 ≤ n`. -/
theorem akrDriftX_eq_akrNode {n : ℕ} (hn : 2 ≤ n) (f : ℝ × ℝ → ℝ) (x y : unitInterval) :
    akrDriftX n f x y =
      (n : ℝ) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        bernstein n k x * bernstein n l y *
          ((akrNode 2 n k : ℝ) - (k : ℝ) / n) *
          derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k) := by
  rw [akrDriftX_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [coe_akrNode_two hn k]

/-- First-order vertical node-drift sum $F_n f(x, y)$ in the Taylor decomposition of
$n (B_{n, 2}^{[2]} f(x, y) - B_n^{[2]} f(x, y))$. -/
noncomputable def akrDriftY (n : ℕ) (f : ℝ × ℝ → ℝ) (x y : unitInterval) : ℝ :=
  (n : ℝ) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
    bernstein n k x * bernstein n l y *
      (Real.sqrt (((l : ℝ) * ((l : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) - (l : ℝ) / n) *
      derivWithin (fun t ↦ f (bernstein.z k, t)) unitInterval (bernstein.z l)

/-- Definitional equation for `akrDriftY`. -/
lemma akrDriftY_def (n : ℕ) (f : ℝ × ℝ → ℝ) (x y : unitInterval) :
    akrDriftY n f x y =
      (n : ℝ) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        bernstein n k x * bernstein n l y *
          (Real.sqrt (((l : ℝ) * ((l : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) - (l : ℝ) / n) *
          derivWithin (fun t ↦ f (bernstein.z k, t)) unitInterval (bernstein.z l) := rfl

/-- Representation of `akrDriftY` via `akrNode 2 n l` for `2 ≤ n`. -/
theorem akrDriftY_eq_akrNode {n : ℕ} (hn : 2 ≤ n) (f : ℝ × ℝ → ℝ) (x y : unitInterval) :
    akrDriftY n f x y =
      (n : ℝ) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        bernstein n k x * bernstein n l y *
          ((akrNode 2 n l : ℝ) - (l : ℝ) / n) *
          derivWithin (fun t ↦ f (bernstein.z k, t)) unitInterval (bernstein.z l) := by
  rw [akrDriftY_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [coe_akrNode_two hn l]

/-- Coordinate-swap identity expressing `akrDriftY` as `akrDriftX` of the swapped function
`(t, s) ↦ f (s, t)` evaluated at `(y, x)`. -/
theorem akrDriftY_eq_akrDriftX_swap (n : ℕ) (f : ℝ × ℝ → ℝ) (x y : unitInterval) :
    akrDriftY n f x y = akrDriftX n (fun p ↦ f (p.2, p.1)) y x := by
  rw [akrDriftY_def, akrDriftX_def, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Second-order Taylor remainder sum $G_n f(x, y)$ in the decomposition of
$n (B_{n, 2}^{[2]} f(x, y) - B_n^{[2]} f(x, y))$. -/
noncomputable def akrTaylorRem (n : ℕ) (f : ℝ × ℝ → ℝ) (x y : unitInterval) : ℝ :=
  (n : ℝ) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
    bernstein n k x * bernstein n l y *
      (f (akrNode 2 n k, akrNode 2 n l) - f (bernstein.z k, bernstein.z l) -
        ((akrNode 2 n k : ℝ) - (k : ℝ) / n) *
          derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k) -
        ((akrNode 2 n l : ℝ) - (l : ℝ) / n) *
          derivWithin (fun t ↦ f (bernstein.z k, t)) unitInterval (bernstein.z l))

/-- Definitional equation for `akrTaylorRem`. -/
lemma akrTaylorRem_def (n : ℕ) (f : ℝ × ℝ → ℝ) (x y : unitInterval) :
    akrTaylorRem n f x y =
      (n : ℝ) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        bernstein n k x * bernstein n l y *
          (f (akrNode 2 n k, akrNode 2 n l) - f (bernstein.z k, bernstein.z l) -
            ((akrNode 2 n k : ℝ) - (k : ℝ) / n) *
              derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k) -
            ((akrNode 2 n l : ℝ) - (l : ℝ) / n) *
              derivWithin (fun t ↦ f (bernstein.z k, t)) unitInterval (bernstein.z l)) := rfl

/-- Exact algebraic decomposition
$n (B_{n, 2}^{[2]} f(x, y) - B_n^{[2]} f(x, y)) = E_n f(x, y) + F_n f(x, y) + G_n f(x, y)$
for `2 ≤ n` and continuous `f` on `unitInterval ×ˢ unitInterval`. -/
theorem mul_akrBivariate_sub_bernsteinBivariate_eq {n : ℕ} (hn : 2 ≤ n)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (unitInterval ×ˢ unitInterval))
    (x y : unitInterval) :
    (n : ℝ) *
        (akrBivariate n 2 (restrictUnitSquare f hf) (x, y) -
          bernsteinBivariate n (restrictUnitSquare f hf) (x, y)) =
      akrDriftX n f x y + akrDriftY n f x y + akrTaylorRem n f x y := by
  rw [akrBivariate_apply, bernsteinBivariate_apply, akrDriftX_eq_akrNode hn,
    akrDriftY_eq_akrNode hn, akrTaylorRem_def, ← mul_add, ← mul_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp only [restrictUnitSquare_apply]
    ring

/-- Lagrange second-partial representation of each `(k, l)` bracket in `akrTaylorRem` for
$f \in C^2([0, 1]^2)$ and `2 ≤ n`, evaluated at an intermediate point on the segment joining
`((k / n, l / n))` and `(t_{n, k}^2, t_{n, l}^2)`. -/
theorem exists_lagrange_summand_akrTaylorRem {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) {n : ℕ} (hn : 2 ≤ n)
    (k l : Fin (n + 1)) :
    ∃ w : unitInterval × unitInterval,
      ((w.1 : ℝ), (w.2 : ℝ)) ∈
        segment ℝ ((bernstein.z k : ℝ), (bernstein.z l : ℝ))
          ((akrNode 2 n k : ℝ), (akrNode 2 n l : ℝ)) ∧
      f (akrNode 2 n k, akrNode 2 n l) - f (bernstein.z k, bernstein.z l) -
          ((akrNode 2 n k : ℝ) - (k : ℝ) / n) *
            derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k) -
          ((akrNode 2 n l : ℝ) - (l : ℝ) / n) *
            derivWithin (fun t ↦ f (bernstein.z k, t)) unitInterval (bernstein.z l) =
        1 / 2 *
          ((Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
                (k : ℝ) / n) ^ 2 *
              iteratedDerivWithin 2 (fun s ↦ f (s, w.2)) unitInterval w.1 +
            2 *
              (Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
                (k : ℝ) / n) *
              (Real.sqrt (((l : ℝ) * ((l : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
                (l : ℝ) / n) *
              derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval w.1)
                unitInterval w.2 +
            (Real.sqrt (((l : ℝ) * ((l : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
                (l : ℝ) / n) ^ 2 *
              iteratedDerivWithin 2 (fun t ↦ f (w.1, t)) unitInterval w.2) := by
  obtain ⟨w, hw_seg, hw_eq⟩ := exists_lagrange_remainder_unitSquare hf
    (bernstein.z k, bernstein.z l) (akrNode 2 n k, akrNode 2 n l)
  refine ⟨w, hw_seg, ?_⟩
  simp only [coe_bernstein_z] at hw_eq ⊢
  rw [hw_eq, coe_akrNode_two hn k, coe_akrNode_two hn l]

/-- Sum-level Lagrange second-partial representation of $G_n f(x, y)$ (`akrTaylorRem`) for
$f \in C^2([0, 1]^2)$ and `2 ≤ n`. -/
theorem exists_lagrange_akrTaylorRem {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) {n : ℕ} (hn : 2 ≤ n)
    (x y : unitInterval) :
    ∃ w : Fin (n + 1) → Fin (n + 1) → unitInterval × unitInterval,
      (∀ k l, (((w k l).1 : ℝ), ((w k l).2 : ℝ)) ∈
        segment ℝ ((bernstein.z k : ℝ), (bernstein.z l : ℝ))
          ((akrNode 2 n k : ℝ), (akrNode 2 n l : ℝ))) ∧
      akrTaylorRem n f x y =
        (n : ℝ) / 2 * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          bernstein n k x * bernstein n l y *
            ((Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
                  (k : ℝ) / n) ^ 2 *
                iteratedDerivWithin 2 (fun s ↦ f (s, (w k l).2)) unitInterval (w k l).1 +
              2 *
                (Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
                  (k : ℝ) / n) *
                (Real.sqrt (((l : ℝ) * ((l : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
                  (l : ℝ) / n) *
                derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval (w k l).1)
                  unitInterval (w k l).2 +
              (Real.sqrt (((l : ℝ) * ((l : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
                  (l : ℝ) / n) ^ 2 *
                iteratedDerivWithin 2 (fun t ↦ f ((w k l).1, t)) unitInterval (w k l).2) := by
  let h := fun k l ↦ exists_lagrange_summand_akrTaylorRem hf hn k l
  refine ⟨fun k l ↦ (h k l).choose, fun k l ↦ (h k l).choose_spec.1, ?_⟩
  rw [akrTaylorRem_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(h k l).choose_spec.2]
  ring

/-- Asymptotic vanishing $\lim_{n \to \infty} G_n f(x, y) = 0$ (`akrTaylorRem`) for any
$f \in C^2([0, 1]^2)$ and any `x y : unitInterval`. -/
theorem tendsto_akrTaylorRem {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    Tendsto (fun n : ℕ ↦ akrTaylorRem n f x y) atTop (𝓝 0) := by
  obtain ⟨M, hM_nonneg, hM⟩ := exists_second_partials_bound_unitSquare hf
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 * M))
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [Real.norm_eq_abs, akrTaylorRem_def, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have hterm : ∀ k l : Fin (n + 1),
      |f (akrNode 2 n k, akrNode 2 n l) - f (bernstein.z k, bernstein.z l) -
          ((akrNode 2 n k : ℝ) - (k : ℝ) / n) *
            derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k) -
          ((akrNode 2 n l : ℝ) - (l : ℝ) / n) *
            derivWithin (fun t ↦ f (bernstein.z k, t)) unitInterval (bernstein.z l)| ≤
        2 * M / (n : ℝ) ^ 2 := fun k l ↦ by
    have hb := abs_taylor1_remainder_unitSquare_le hf hM
      (bernstein.z k, bernstein.z l) (akrNode 2 n k, akrNode 2 n l)
    simp only [coe_bernstein_z] at hb ⊢
    have hsum_le : |(akrNode 2 n k : ℝ) - (k : ℝ) / n| +
        |(akrNode 2 n l : ℝ) - (l : ℝ) / n| ≤ 2 / (n : ℝ) :=
      (add_le_add (abs_coe_akrNode_two_sub_le hn k)
        (abs_coe_akrNode_two_sub_le hn l)).trans_eq (by ring)
    have hsq_le : (|(akrNode 2 n k : ℝ) - (k : ℝ) / n| +
        |(akrNode 2 n l : ℝ) - (l : ℝ) / n|) ^ 2 ≤ (2 / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_le 2
    exact hb.trans ((mul_le_mul_of_nonneg_left hsq_le (div_nonneg hM_nonneg zero_le_two)).trans_eq
      (by ring))
  have hsum :
      |∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          bernstein n k x * bernstein n l y *
            (f (akrNode 2 n k, akrNode 2 n l) - f (bernstein.z k, bernstein.z l) -
              ((akrNode 2 n k : ℝ) - (k : ℝ) / n) *
                derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k) -
              ((akrNode 2 n l : ℝ) - (l : ℝ) / n) *
                derivWithin (fun t ↦ f (bernstein.z k, t)) unitInterval (bernstein.z l))| ≤
        2 * M / (n : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            bernstein n k x * bernstein n l y * (2 * M / (n : ℝ) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg bernstein_nonneg bernstein_nonneg)]
        exact mul_le_mul_of_nonneg_left (hterm k l) (mul_nonneg bernstein_nonneg bernstein_nonneg)
      _ = 2 * M / (n : ℝ) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, bernstein.probability, one_mul]
  calc
    (n : ℝ) * |∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        bernstein n k x * bernstein n l y *
          (f (akrNode 2 n k, akrNode 2 n l) - f (bernstein.z k, bernstein.z l) -
            ((akrNode 2 n k : ℝ) - (k : ℝ) / n) *
              derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k) -
            ((akrNode 2 n l : ℝ) - (l : ℝ) / n) *
              derivWithin (fun t ↦ f (bernstein.z k, t)) unitInterval (bernstein.z l))| ≤
        (n : ℝ) * (2 * M / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
    _ = 2 * M / (n : ℝ) := by field_simp

/-- Horizontal node-drift limit $\lim_{n \to \infty} E_n f(x, y) = -\frac{1 - x}{2} f'_x(x, y)$
for $f \in C^2([0, 1]^2)$, $0 < x \le 1$, and any `y : unitInterval`. -/
theorem tendsto_akrDriftX {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
    {x : unitInterval} (hx : 0 < (x : ℝ)) (y : unitInterval) :
    Tendsto (fun n : ℕ ↦ akrDriftX n f x y) atTop
      (𝓝 (-(1 - (x : ℝ)) / 2 * derivWithin (fun s ↦ f (s, y)) unitInterval x)) := by
  have hf1 : ContDiffOn ℝ 1 f (unitInterval ×ˢ unitInterval) := hf.of_le (by norm_num)
  let G : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun p ↦ (1 - (p.1 : ℝ)) * derivWithin (fun s ↦ f (s, p.2)) unitInterval p.1,
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_partialX hf1)⟩
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_first_partials_bound_unitSquare hf1
  let R₁ : ℕ → ℝ := fun n ↦
    (n : ℝ) * ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
      ∑ l : Fin (n + 1),
        bernstein n k x * bernstein n l y * akrRemainder n k *
          derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k)
  let R₀ : ℕ → ℝ := fun n ↦
    (1 - (x : ℝ)) ^ n / 2 * ∑ l : Fin (n + 1),
      bernstein n l y * derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval 0
  have hmain : Tendsto (fun n : ℕ ↦ -(1 / 2 : ℝ) * bernsteinBivariate n G (x, y)) atTop
      (𝓝 (-(1 - (x : ℝ)) / 2 * derivWithin (fun s ↦ f (s, y)) unitInterval x)) := by
    have hb := (tendsto_bernsteinBivariate_apply G (x, y)).const_mul (-(1 / 2 : ℝ))
    rwa [show -(1 / 2 : ℝ) * G (x, y) =
      -(1 - (x : ℝ)) / 2 * derivWithin (fun s ↦ f (s, y)) unitInterval x by
        simp only [G, ContinuousMap.coe_mk]; ring] at hb
  have hR₁ : Tendsto R₁ atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_mul_sum_fin_bernstein_akrRemainder hx).const_mul M₁)
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hsum_le :
        |∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
            ∑ l : Fin (n + 1),
              bernstein n k x * bernstein n l y * akrRemainder n k *
                derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k)| ≤
          M₁ * ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
            bernstein n k x * akrRemainder n k := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hrem_nn := akrRemainder_nonneg hn hk (Nat.le_of_lt_succ k.2)
      calc
        |∑ l : Fin (n + 1),
            bernstein n k x * bernstein n l y * akrRemainder n k *
              derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k)| ≤
            ∑ l : Fin (n + 1),
              (bernstein n k x * akrRemainder n k * M₁) * bernstein n l y := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg bernstein_nonneg bernstein_nonneg)
            hrem_nn)]
          have hfx := (hM₁ (bernstein.z k, bernstein.z l)).1
          exact (mul_le_mul_of_nonneg_left hfx
            (mul_nonneg (mul_nonneg bernstein_nonneg bernstein_nonneg) hrem_nn)).trans_eq (by ring)
        _ = M₁ * (bernstein n k x * akrRemainder n k) := by
          rw [← Finset.mul_sum, bernstein.probability, mul_one]
          ring
    exact (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)).trans_eq (by ring)
  have hR₀ : Tendsto R₀ atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_one_sub_pow_mul_const hx (M₁ / 2))
    rw [Real.norm_eq_abs]
    dsimp only [R₀]
    have hpow_nn : 0 ≤ (1 - (x : ℝ)) ^ n / 2 :=
      div_nonneg (pow_nonneg (sub_nonneg.mpr x.2.2) n) zero_le_two
    rw [abs_mul, abs_of_nonneg hpow_nn]
    have hl_le : |∑ l : Fin (n + 1),
        bernstein n l y * derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval 0| ≤ M₁ := by
      calc
        _ ≤ ∑ l : Fin (n + 1), bernstein n l y * M₁ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg bernstein_nonneg]
          exact mul_le_mul_of_nonneg_left (hM₁ (0, bernstein.z l)).1 bernstein_nonneg
        _ = M₁ := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
    exact (mul_le_mul_of_nonneg_left hl_le hpow_nn).trans_eq (by ring)
  have hcomb := (hmain.sub hR₁).add hR₀
  rw [sub_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hE_rew : akrDriftX n f x y =
      -(1 / 2 : ℝ) * bernsteinBivariate n G (x, y) -
        (n : ℝ) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          bernstein n k x * bernstein n l y * akrRemainder n k *
            derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k) := by
    rw [akrDriftX_eq_akrNode hn, bernsteinBivariate_apply, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [G, ContinuousMap.coe_mk, coe_bernstein_z]
    rw [coe_akrNode_two_sub_div hn k]
    field_simp
    ring
  rw [hE_rew, sum_univ_eq_zero_add_filter_one_le n
    (fun k ↦ ∑ l : Fin (n + 1),
      bernstein n k x * bernstein n l y * akrRemainder n k *
        derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval (bernstein.z k))]
  dsimp only [R₁, R₀]
  have hk0 : (n : ℝ) * (∑ l : Fin (n + 1),
      bernstein n ((0 : Fin (n + 1)) : ℕ) x * bernstein n l y *
        akrRemainder n ((0 : Fin (n + 1)) : ℕ) *
        derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval
          (bernstein.z (0 : Fin (n + 1)))) =
      -((1 - (x : ℝ)) ^ n / 2 * ∑ l : Fin (n + 1),
        bernstein n l y * derivWithin (fun s ↦ f (s, bernstein.z l)) unitInterval 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Fin.val_zero, akrRemainder_zero, bernstein.z_zero, Icc.coe_zero, bernstein_apply,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero]
    field_simp
  rw [mul_add, hk0]
  ring

/-- Vertical node-drift limit $\lim_{n \to \infty} F_n f(x, y) = -\frac{1 - y}{2} f'_y(x, y)$
for $f \in C^2([0, 1]^2)$, any `x : unitInterval`, and $0 < y \le 1$. -/
theorem tendsto_akrDriftY {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
    (x : unitInterval) {y : unitInterval} (hy : 0 < (y : ℝ)) :
    Tendsto (fun n : ℕ ↦ akrDriftY n f x y) atTop
      (𝓝 (-(1 - (y : ℝ)) / 2 * derivWithin (fun t ↦ f (x, t)) unitInterval y)) := by
  let fSwap : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1)
  have hfSwap : ContDiffOn ℝ 2 fSwap (unitInterval ×ˢ unitInterval) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ ⟨hp.2, hp.1⟩
  simpa [fSwap, akrDriftY_eq_akrDriftX_swap] using tendsto_akrDriftX hfSwap hy x

/-- Asymptotic difference between the bivariate AKR operator $B_{n, 2}^{[2]}$ and the bivariate
Bernstein operator $B_n^{[2]}$: for $f \in C^2([0, 1]^2)$ and $0 < x, y \le 1$,
$n (B_{n, 2}^{[2]} f(x, y) - B_n^{[2]} f(x, y)) \to
-\frac{1 - x}{2} f'_x(x, y) - \frac{1 - y}{2} f'_y(x, y)$. -/
theorem tendsto_akrBivariate_sub_bernsteinBivariate {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
    {x y : unitInterval} (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          (akrBivariate n 2 (restrictUnitSquare f hf.continuousOn) (x, y) -
            bernsteinBivariate n (restrictUnitSquare f hf.continuousOn) (x, y)))
      atTop
      (𝓝 (-(1 - (x : ℝ)) / 2 * derivWithin (fun s ↦ f (s, y)) unitInterval x -
        (1 - (y : ℝ)) / 2 * derivWithin (fun t ↦ f (x, t)) unitInterval y)) := by
  have hsum := ((tendsto_akrDriftX hf hx y).add (tendsto_akrDriftY hf x hy)).add
    (tendsto_akrTaylorRem hf x y)
  rw [add_zero, show -(1 - (x : ℝ)) / 2 * derivWithin (fun s ↦ f (s, y)) unitInterval x +
      -(1 - (y : ℝ)) / 2 * derivWithin (fun t ↦ f (x, t)) unitInterval y =
      -(1 - (x : ℝ)) / 2 * derivWithin (fun s ↦ f (s, y)) unitInterval x -
        (1 - (y : ℝ)) / 2 * derivWithin (fun t ↦ f (x, t)) unitInterval y by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (mul_akrBivariate_sub_bernsteinBivariate_eq hn hf.continuousOn x y).symm

/-! ### Main bivariate AKR Voronovskaja theorem, boundary regimes, and witnesses -/

/-- Bivariate Voronovskaja formula for the Aldaz–Kounchev–Render operator $B_{n, 2}^{[2]}$ on the
unit square: for $f \in C^2([0, 1]^2)$ and $0 < x \le 1$, $0 < y \le 1$,
$n (B_{n, 2}^{[2]} f(x, y) - f(x, y)) \to
\frac{x (1 - x)}{2} f''_{x^2}(x, y) + \frac{y (1 - y)}{2} f''_{y^2}(x, y) -
\frac{1 - x}{2} f'_x(x, y) - \frac{1 - y}{2} f'_y(x, y)$. -/
theorem tendsto_akrBivariate_voronovskaja {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
    {x y : unitInterval} (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          (akrBivariate n 2 (restrictUnitSquare f hf.continuousOn) (x, y) - f (x, y)))
      atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 *
            iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval x +
          (y : ℝ) * (1 - y) / 2 *
            iteratedDerivWithin 2 (fun t ↦ f (x, t)) unitInterval y -
          (1 - x) / 2 * derivWithin (fun s ↦ f (s, y)) unitInterval x -
          (1 - y) / 2 * derivWithin (fun t ↦ f (x, t)) unitInterval y)) := by
  have h := (tendsto_bernsteinBivariate_voronovskaja hf x y).add
    (tendsto_akrBivariate_sub_bernsteinBivariate hf hx hy)
  rw [show ((x : ℝ) * (1 - x) / 2 *
          iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval x +
        (y : ℝ) * (1 - y) / 2 *
          iteratedDerivWithin 2 (fun t ↦ f (x, t)) unitInterval y) +
      (-(1 - (x : ℝ)) / 2 * derivWithin (fun s ↦ f (s, y)) unitInterval x -
        (1 - (y : ℝ)) / 2 * derivWithin (fun t ↦ f (x, t)) unitInterval y) =
      (x : ℝ) * (1 - x) / 2 *
        iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval x +
      (y : ℝ) * (1 - y) / 2 *
        iteratedDerivWithin 2 (fun t ↦ f (x, t)) unitInterval y -
      (1 - x) / 2 * derivWithin (fun s ↦ f (s, y)) unitInterval x -
      (1 - y) / 2 * derivWithin (fun t ↦ f (x, t)) unitInterval y by ring] at h
  exact h.congr fun n ↦ by ring

/-- Fréchet-derivative formulation of the bivariate AKR Voronovskaja formula for
$f \in C^2([0, 1]^2)$ and $0 < x, y \le 1$, expressed via `iteratedFDerivWithin` and
`fderivWithin` on `unitInterval ×ˢ unitInterval`. -/
theorem tendsto_akrBivariate_voronovskaja_fderivWithin {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
    {x y : unitInterval} (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          (akrBivariate n 2 (restrictUnitSquare f hf.continuousOn) (x, y) - f (x, y)))
      atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 *
            iteratedFDerivWithin ℝ 2 f (unitInterval ×ˢ unitInterval) (x, y) ![(1, 0), (1, 0)] +
          (y : ℝ) * (1 - y) / 2 *
            iteratedFDerivWithin ℝ 2 f (unitInterval ×ˢ unitInterval) (x, y) ![(0, 1), (0, 1)] -
          (1 - x) / 2 *
            fderivWithin ℝ f (unitInterval ×ˢ unitInterval) (x, y) (1, 0) -
          (1 - y) / 2 *
            fderivWithin ℝ f (unitInterval ×ˢ unitInterval) (x, y) (0, 1))) := by
  have hf1 : ContDiffOn ℝ 1 f (unitInterval ×ˢ unitInterval) := hf.of_le (by norm_num)
  rw [← iteratedDerivWithin_two_slice_fst_eq_iteratedFDerivWithin hf x y,
    ← iteratedDerivWithin_two_slice_snd_eq_iteratedFDerivWithin hf x y,
    ← derivWithin_slice_fst_eq_fderivWithin hf1 x y,
    ← derivWithin_slice_snd_eq_fderivWithin hf1 x y]
  exact tendsto_akrBivariate_voronovskaja hf hx hy

/-- Global `ContDiff ℝ 2` formulation of the bivariate AKR Voronovskaja formula at
$0 < x, y \le 1$, written in terms of global `iteratedDeriv 2` and `deriv`. -/
theorem tendsto_akrBivariate_voronovskaja_of_contDiff {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    {x y : unitInterval} (hx : 0 < (x : ℝ)) (hy : 0 < (y : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          (akrBivariate n 2 (restrictUnitSquare f hf.contDiffOn.continuousOn) (x, y) - f (x, y)))
      atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 * iteratedDeriv 2 (fun s ↦ f (s, y)) x +
          (y : ℝ) * (1 - y) / 2 * iteratedDeriv 2 (fun t ↦ f (x, t)) y -
          (1 - x) / 2 * deriv (fun s ↦ f (s, y)) x -
          (1 - y) / 2 * deriv (fun t ↦ f (x, t)) y)) := by
  rw [← iteratedDerivWithin_two_slice_fst_of_contDiff hf x y,
    ← iteratedDerivWithin_two_slice_snd_of_contDiff hf x y,
    ← derivWithin_slice_fst_of_contDiff hf x y,
    ← derivWithin_slice_snd_of_contDiff hf x y]
  exact tendsto_akrBivariate_voronovskaja hf.contDiffOn hx hy

/-- Along the left edge `(0, y)` for `1 ≤ j`, `akrBivariate n j F (0, y)` reduces to the univariate
AKR operator applied to the vertical boundary slice `t ↦ F (0, t)`. -/
theorem akrBivariate_apply_zero_left {n j : ℕ} (hj : 1 ≤ j)
    (F : C(unitInterval × unitInterval, ℝ)) (y : unitInterval) :
    akrBivariate n j F (0, y) = akrUnivariate n j ⟨fun t ↦ F (0, t), by fun_prop⟩ y := by
  rw [akrBivariate_apply, akrUnivariate_apply, Fin.sum_univ_succ]
  have htail : (∑ i : Fin n, ∑ l : Fin (n + 1),
      F (akrNode j n i.succ, akrNode j n l) * bernstein n i.succ 0 * bernstein n l y) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [bernstein_zero_left_eq_ite i.succ]
      simp [Fin.succ_ne_zero i]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [akrNode_zero hj, bernstein_zero_left_eq_ite 0]
  simp

/-- Along the bottom edge `(x, 0)` for `1 ≤ j`, `akrBivariate n j F (x, 0)` reduces to the
univariate AKR operator applied to the horizontal boundary slice `s ↦ F (s, 0)`. -/
theorem akrBivariate_apply_zero_right {n j : ℕ} (hj : 1 ≤ j)
    (F : C(unitInterval × unitInterval, ℝ)) (x : unitInterval) :
    akrBivariate n j F (x, 0) = akrUnivariate n j ⟨fun s ↦ F (s, 0), by fun_prop⟩ x := by
  let sw : C(unitInterval × unitInterval, unitInterval × unitInterval) :=
    Homeomorph.prodComm unitInterval unitInterval
  have hswap := DFunLike.congr_fun (akrBivariate_comp_prodComm n j F) (0, x)
  simp only [ContinuousMap.comp_apply] at hswap
  change akrBivariate n j (F.comp sw) (0, x) = akrBivariate n j F (x, 0) at hswap
  rw [← hswap, akrBivariate_apply_zero_left hj (F.comp sw) x]
  rfl

/-- Corner interpolation at the origin `(0, 0)` for `akrBivariate n j` when `1 ≤ j`. -/
theorem akrBivariate_apply_zero_zero {n j : ℕ} (hj : 1 ≤ j)
    (F : C(unitInterval × unitInterval, ℝ)) :
    akrBivariate n j F (0, 0) = F (0, 0) := by
  rw [akrBivariate_apply_zero_left hj F 0, akrUnivariate_apply_zero hj]
  rfl

/-- Exact boundary Voronovskaja formula along `{0} × (0, 1]`: for $f \in C^2([0, 1]^2)$ and
$0 < y \le 1$, the horizontal drift term disappears and
$n (B_{n, 2}^{[2]} f(0, y) - f(0, y)) \to \frac{y (1 - y)}{2} f''_{y^2}(0, y) -
\frac{1 - y}{2} f'_y(0, y)$. -/
theorem tendsto_akrBivariate_voronovskaja_zero_left {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
    {y : unitInterval} (hy : 0 < (y : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (akrBivariate n 2 (restrictUnitSquare f hf.continuousOn) (0, y) - f (0, y)))
      atTop
      (𝓝 ((y : ℝ) * (1 - y) / 2 *
            iteratedDerivWithin 2 (fun t ↦ f ((0 : unitInterval), t)) unitInterval y -
          (1 - y) / 2 * derivWithin (fun t ↦ f ((0 : unitInterval), t)) unitInterval y)) := by
  let g : ℝ → ℝ := fun t ↦ f ((0 : unitInterval), t)
  have hg : ContDiffOn ℝ 2 g unitInterval :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ ht ↦
      ⟨left_mem_Icc.mpr zero_le_one, ht⟩
  refine (tendsto_akrUnivariate_voronovskaja hg hy).congr fun n ↦ ?_
  rw [akrBivariate_apply_zero_left (by decide : 1 ≤ 2)]
  simp only [g, Icc.coe_zero]
  rfl

/-- Exact boundary Voronovskaja formula along `(0, 1] × {0}`: for $f \in C^2([0, 1]^2)$ and
$0 < x \le 1$, the vertical drift term disappears and
$n (B_{n, 2}^{[2]} f(x, 0) - f(x, 0)) \to \frac{x (1 - x)}{2} f''_{x^2}(x, 0) -
\frac{1 - x}{2} f'_x(x, 0)$. -/
theorem tendsto_akrBivariate_voronovskaja_zero_right {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
    {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (akrBivariate n 2 (restrictUnitSquare f hf.continuousOn) (x, 0) - f (x, 0)))
      atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 *
            iteratedDerivWithin 2 (fun s ↦ f (s, (0 : unitInterval))) unitInterval x -
          (1 - x) / 2 * derivWithin (fun s ↦ f (s, (0 : unitInterval))) unitInterval x)) := by
  let g : ℝ → ℝ := fun s ↦ f (s, (0 : unitInterval))
  have hg : ContDiffOn ℝ 2 g unitInterval :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hs ↦
      ⟨hs, left_mem_Icc.mpr zero_le_one⟩
  refine (tendsto_akrUnivariate_voronovskaja hg hx).congr fun n ↦ ?_
  rw [akrBivariate_apply_zero_right (by decide : 1 ≤ 2)]
  simp only [g, Icc.coe_zero]
  rfl

/-- Exact corner asymptotic at `(0, 0)`: for any continuous `f` on `unitInterval ×ˢ unitInterval`,
$n (B_{n, 2}^{[2]} f(0, 0) - f(0, 0)) = 0 \to 0$. -/
theorem tendsto_akrBivariate_voronovskaja_zero_zero {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (unitInterval ×ˢ unitInterval)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (akrBivariate n 2 (restrictUnitSquare f hf) (0, 0) - f (0, 0)))
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n ↦ ?_
  rw [akrBivariate_apply_zero_zero (by decide : 1 ≤ 2), restrictUnitSquare_apply, Icc.coe_zero,
    sub_self, mul_zero]

/-- Non-degenerate intended-domain witness for the bivariate AKR Voronovskaja formula: the coupled
non-separable cubic $f(s, t) = s^3 + s t + t^3 \in C^2([0, 1]^2)$ at $(x, y) = (1/2, 1/2)$ has
nonvanishing mixed partial derivative $f''_{xy}(1/2, 1/2) = 1 \ne 0$ and nonzero asymptotic limit
$\lim_{n \to \infty} n (B_{n, 2}^{[2]} f(1/2, 1/2) - f(1/2, 1/2)) = 1 / 8$. -/
theorem exists_nontrivial_akrBivariate_voronovskaja_witness :
    ∃ (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
      (x y : unitInterval),
      0 < (x : ℝ) ∧ 0 < (y : ℝ) ∧
      derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval x) unitInterval y ≠ 0 ∧
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ) * (akrBivariate n 2 (restrictUnitSquare f hf.continuousOn) (x, y) - f (x, y)))
        atTop
        (𝓝 (1 / 8)) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 3 + p.1 * p.2 + p.2 ^ 3
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  have hhalf_pos : 0 < (half : ℝ) := by dsimp [half]; norm_num
  have hderiv_slice : ∀ b : ℝ, deriv (fun s : ℝ ↦ f (s, b)) = fun u ↦ 3 * u ^ 2 + b := fun b ↦ by
    ext u
    dsimp [f]
    have h : HasDerivAt (fun s : ℝ ↦ s ^ 3 + s * b + b ^ 3)
        ((3 : ℕ) * u ^ (3 - 1) * 1 + 1 * b) u :=
      (((hasDerivAt_id' u).pow 3).add ((hasDerivAt_id' u).mul_const b)).add_const (b ^ 3)
    rw [h.deriv]
    ring
  have hd_fst : deriv (fun s : ℝ ↦ f (s, half)) half = 5 / 4 := by
    rw [hderiv_slice (half : ℝ)]
    dsimp [half]
    norm_num
  have hd2_fst : iteratedDeriv 2 (fun s : ℝ ↦ f (s, half)) half = 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_slice (half : ℝ)]
    have h2 : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2 + (half : ℝ))
        (3 * ((2 : ℕ) * (half : ℝ) ^ (2 - 1) * 1)) half :=
      (((hasDerivAt_id' (half : ℝ)).pow 2).const_mul 3).add_const (half : ℝ)
    rw [h2.deriv]
    dsimp [half]
    norm_num
  have hsymm_slice : (fun t : ℝ ↦ f (half, t)) = fun s : ℝ ↦ f (s, half) := by
    ext t
    dsimp [f]
    ring
  refine ⟨f, hf.contDiffOn, half, half, hhalf_pos, hhalf_pos, ?_, ?_⟩
  · rw [derivWithin_mixed_slice_of_contDiff hf half half]
    have hmix_fun : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (s, t)) half) =
        fun t ↦ 3 * (half : ℝ) ^ 2 + t := by
      ext t
      rw [hderiv_slice t]
    have hmix : HasDerivAt (fun t : ℝ ↦ 3 * (half : ℝ) ^ 2 + t) 1 half :=
      (hasDerivAt_id' (half : ℝ)).const_add (3 * (half : ℝ) ^ 2)
    rw [hmix_fun, hmix.deriv]
    exact one_ne_zero
  · have hvor := tendsto_akrBivariate_voronovskaja_of_contDiff hf hhalf_pos hhalf_pos
    rw [hsymm_slice, hd_fst, hd2_fst] at hvor
    rwa [show (half : ℝ) * (1 - half) / 2 * 3 + (half : ℝ) * (1 - half) / 2 * 3 -
      (1 - half) / 2 * (5 / 4) - (1 - half) / 2 * (5 / 4) = (1 / 8 : ℝ) by
        dsimp [half]; norm_num] at hvor

/-- Boundary sharpness of $0 < x$ in the bivariate AKR Voronovskaja theorem: dropping $0 < x$
at $x = 0$ (even while retaining $f \in C^2([0, 1]^2)$ and $0 < y \le 1$) makes the interior
Voronovskaja formula false, as witnessed by $f(s, t) = s + t$ at $(0, 1/2)$ where the true limit
is $-1/4$ while the interior formula evaluates to $-3/4$. -/
theorem not_tendsto_akrBivariate_voronovskaja_at_zero_left :
    ¬ ∀ {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
      {y : unitInterval}, 0 < (y : ℝ) →
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ) *
            (akrBivariate n 2 (restrictUnitSquare f hf.continuousOn) (0, y) - f (0, y)))
        atTop
        (𝓝 (((0 : unitInterval) : ℝ) * (1 - (0 : unitInterval)) / 2 *
              iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval 0 +
            (y : ℝ) * (1 - y) / 2 *
              iteratedDerivWithin 2 (fun t ↦ f (0, t)) unitInterval y -
            (1 - (0 : unitInterval)) / 2 *
              derivWithin (fun s ↦ f (s, y)) unitInterval 0 -
            (1 - y) / 2 *
              derivWithin (fun t ↦ f (0, t)) unitInterval y)) := by
  intro hall
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hf : ContDiff ℝ 2 f := contDiff_fst.add contDiff_snd
  have hhalf_pos : 0 < (half : ℝ) := by dsimp [half]; norm_num
  have hfalse := hall hf.contDiffOn hhalf_pos
  have htrue := tendsto_akrBivariate_voronovskaja_zero_left hf.contDiffOn hhalf_pos
  have hd_x : derivWithin (fun s ↦ f (s, half)) unitInterval 0 = 1 := by
    have h := derivWithin_slice_fst_of_contDiff hf 0 half
    simp only [Icc.coe_zero] at h
    rw [h]
    exact ((hasDerivAt_id' (0 : ℝ)).add_const (half : ℝ)).deriv
  have hd_y : derivWithin (fun t ↦ f (0, t)) unitInterval half = 1 := by
    have h := derivWithin_slice_snd_of_contDiff hf 0 half
    simp only [Icc.coe_zero] at h
    rw [h]
    exact ((hasDerivAt_id' (half : ℝ)).const_add 0).deriv
  have hd2_y : iteratedDerivWithin 2 (fun t ↦ f (0, t)) unitInterval half = 0 := by
    have h := iteratedDerivWithin_two_slice_snd_of_contDiff hf 0 half
    simp only [Icc.coe_zero] at h
    rw [h, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ ↦ f (0, t)) = fun _ ↦ 1 := by
      ext u
      exact ((hasDerivAt_id' u).const_add 0).deriv
    rw [hd1, deriv_const]
  simp only [Icc.coe_zero] at hfalse htrue
  rw [hd_x, hd_y, hd2_y] at hfalse
  rw [hd_y, hd2_y] at htrue
  have heq := tendsto_nhds_unique htrue hfalse
  dsimp [half] at heq
  norm_num at heq

/-- Boundary sharpness of $0 < y$ in the bivariate AKR Voronovskaja theorem: dropping $0 < y$
at $y = 0$ (even while retaining $f \in C^2([0, 1]^2)$ and $0 < x \le 1$) makes the interior
Voronovskaja formula false, as witnessed by $f(s, t) = s + t$ at $(1/2, 0)$ where the true limit
is $-1/4$ while the interior formula evaluates to $-3/4$. -/
theorem not_tendsto_akrBivariate_voronovskaja_at_zero_right :
    ¬ ∀ {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
      {x : unitInterval}, 0 < (x : ℝ) →
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ) *
            (akrBivariate n 2 (restrictUnitSquare f hf.continuousOn) (x, 0) - f (x, 0)))
        atTop
        (𝓝 ((x : ℝ) * (1 - x) / 2 *
              iteratedDerivWithin 2 (fun s ↦ f (s, 0)) unitInterval x +
            ((0 : unitInterval) : ℝ) * (1 - (0 : unitInterval)) / 2 *
              iteratedDerivWithin 2 (fun t ↦ f (x, t)) unitInterval 0 -
            (1 - x) / 2 *
              derivWithin (fun s ↦ f (s, 0)) unitInterval x -
            (1 - (0 : unitInterval)) / 2 *
              derivWithin (fun t ↦ f (x, t)) unitInterval 0)) := by
  intro hall
  refine not_tendsto_akrBivariate_voronovskaja_at_zero_left ?_
  intro f hf y hy
  let fSwap : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1)
  have hfSwap : ContDiffOn ℝ 2 fSwap (unitInterval ×ˢ unitInterval) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hlim := hall hfSwap hy
  have hseq_eq : ∀ n : ℕ,
      akrBivariate n 2 (restrictUnitSquare fSwap hfSwap.continuousOn) (y, 0) =
        akrBivariate n 2 (restrictUnitSquare f hf.continuousOn) (0, y) := fun n ↦ by
    let sw : C(unitInterval × unitInterval, unitInterval × unitInterval) :=
      Homeomorph.prodComm unitInterval unitInterval
    have hcomp : restrictUnitSquare fSwap hfSwap.continuousOn =
        (restrictUnitSquare f hf.continuousOn).comp sw := by
      ext p
      cases p
      rfl
    rw [hcomp]
    exact DFunLike.congr_fun (akrBivariate_comp_prodComm n 2
      (restrictUnitSquare f hf.continuousOn)) (y, 0)
  dsimp only [fSwap] at hlim
  rw [show (y : ℝ) * (1 - y) / 2 *
          iteratedDerivWithin 2 (fun s ↦ f (0, s)) unitInterval y +
        ((0 : unitInterval) : ℝ) * (1 - (0 : unitInterval)) / 2 *
          iteratedDerivWithin 2 (fun t ↦ f (t, y)) unitInterval 0 -
        (1 - y) / 2 * derivWithin (fun s ↦ f (0, s)) unitInterval y -
        (1 - (0 : unitInterval)) / 2 * derivWithin (fun t ↦ f (t, y)) unitInterval 0 =
      ((0 : unitInterval) : ℝ) * (1 - (0 : unitInterval)) / 2 *
        iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval 0 +
      (y : ℝ) * (1 - y) / 2 *
        iteratedDerivWithin 2 (fun t ↦ f (0, t)) unitInterval y -
      (1 - (0 : unitInterval)) / 2 *
        derivWithin (fun s ↦ f (s, y)) unitInterval 0 -
      (1 - y) / 2 *
        derivWithin (fun t ↦ f (0, t)) unitInterval y by ring] at hlim
  exact hlim.congr fun n ↦ by rw [hseq_eq n]

end Papers.arxiv_2301_01280
end
