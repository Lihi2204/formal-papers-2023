module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v3), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16431.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Staircase $(2N + 1, 1)$-Periodic Reduction and Reduced $q$-Difference Equations

Formalizes the $(2N + 1, 1)$-periodic staircase reduction of the 2D lattice system to 1D ordinary
difference equations, parameter power identities, the $2N$-th order $q$-ordinary difference
equations for the ratio variables $f(l)$ and $g(l)$, and the induced parameter/ratio actions of
$\{\sigma, w, \mu\}$ for Nobutaka Nakazono, *"A higher-order generalization of an
$A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`.

## Main declarations

- `isStaircasePeriodic2D_iff_exists_1d`, `lattice2DPDE_iff_lattice1DODE`,
  `lattice2DPDE_staircase_iff_lattice1DODE`: equivalence between $(2N + 1, 1)$-periodic 2D lattice
  solutions and 1D staircase ordinary difference solutions.
- `complex_exists_staircaseParams`, `StaircaseParams.aExt`, `StaircaseParams.q_ne_zero`,
  `StaircaseParams.alpha_natCast_eq`, `StaircaseParams.a0_pow`, `StaircaseParams.aExt_succ_pow`,
  `StaircaseParams.b_pow`, `StaircaseParams.alpha_mul_beta0_div_eps`,
  `StaircaseParams.alpha_twoN_mul_beta0`: parameter identities for the reduced root/shift tuple.
- `redFOdeEq`, `redGOdeEq`, `ode1DA_iff_redFOdeEq`, `ode1DA'_iff_redGOdeEq`, `red_f_ode`,
  `red_g_ode`, `lemma_f_l_g_l`: $2N$-th order $q$-ordinary difference equations for $f(l)$ and
  $g(l)$.
- `isStaircasePeriodic2D_invariant`, `paramPeriodic1D_invariant`, `sigmaParams`, `wParams`,
  `muParams`, `lemma_birational_si_w_mu`: invariance of the reduction and induced parameter/ratio
  transformations under $\{\sigma, w, \mu\}$.

## Source correspondence

- Section 2.2 (`\eqref{eqn:(2N+1,1)_periodic_cond_1}`–`\eqref{eqns:def_abcqfg}`):
  `isStaircasePeriodic2D_iff_exists_1d`, `lattice2DPDE_iff_lattice1DODE`, `StaircaseParams.a0_pow`,
  `StaircaseParams.b_pow`, `StaircaseParams.alpha_mul_beta0_div_eps`.
- Section 2.2 (`\label{lemma:f(l)_g(l)}`, `\eqref{eqn:red_f_ODE}`, `\eqref{eqn:red_g_ODE}`):
  `redFOdeEq`, `redGOdeEq`, `red_f_ode`, `red_g_ode`, `lemma_f_l_g_l`.
- Section 2.2 (`\label{lemma:birational_si_w_mu}`, `\eqref{eqns:sigma_w_mu_abcq}`,
  `\eqref{eqns:sigma_w_mu_f}`): `sigmaParams`, `wParams`, `muParams`, `lemma_birational_si_w_mu`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section PeriodicReduction

private theorem staircase_eval_1d {K : Type*} {N : ℕ} {W : ℤ → ℤ → K}
    (hW : ∀ l m : ℤ, W (l + (2 * (N : ℤ) + 1)) (m + 1) = W l m) (m : ℤ) :
    ∀ l : ℤ, W l m = W (l - (2 * (N : ℤ) + 1) * m) 0 := by
  induction m using Int.induction_on with
  | zero => intro l; simp
  | succ k ih =>
    intro l; rw [← show W (l - (2 * (N : ℤ) + 1) + (2 * (N : ℤ) + 1)) (k + 1) = W l (k + 1) by
      congr 1; ring, hW, ih]; ring_nf
  | pred k ih =>
    intro l; rw [← hW l (-(k : ℤ) - 1), show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih]; ring_nf

/-- Equivalence between `(2 * N + 1, 1)`-periodicity on `ℤ × ℤ` and 1D sequence reduction. -/
theorem isStaircasePeriodic2D_iff_exists_1d {K : Type*} (N : ℕ) (U V : ℤ → ℤ → K) :
    IsStaircasePeriodic2D N U V ↔ ∃ U1 V1 : ℤ → K, ∀ l m : ℤ,
      U l m = U1 (l - (2 * (N : ℤ) + 1) * m) ∧ V l m = V1 (l - (2 * (N : ℤ) + 1) * m) := by
  rw [isStaircasePeriodic2D_def]; refine ⟨fun h ↦ ⟨(U · 0), (V · 0), fun l m ↦
    ⟨staircase_eval_1d (fun a b ↦ (h a b).1) m l, staircase_eval_1d (fun a b ↦ (h a b).2) m l⟩⟩, ?_⟩
  rintro ⟨U1, V1, h⟩ l m
  rw [(h _ _).1, (h _ _).2, (h l m).1, (h l m).2,
    show l + (2 * (N : ℤ) + 1) - (2 * (N : ℤ) + 1) * (m + 1) = l - (2 * (N : ℤ) + 1) * m by ring]
  exact ⟨rfl, rfl⟩

section PDEvsODE

variable {K : Type*} [Field K]

private theorem quasi_periodic_shift {step : ℤ} {c : K} {f : ℤ → K} (hc : c ≠ 0)
    (hf : ∀ x : ℤ, f (x + step) = c * f x) (m : ℤ) : ∀ x : ℤ, f (x + step * m) = c ^ m * f x := by
  induction m using Int.induction_on with
  | zero => intro x; simp
  | succ k ih =>
    intro x; rw [show x + step * ((k : ℤ) + 1) = (x + step * (k : ℤ)) + step by ring,
      hf, ih x, ← mul_assoc, ← zpow_one_add₀ hc]; ring_nf
  | pred k ih =>
    intro x; have h1 := hf (x + step * (-(k : ℤ) - 1))
    rw [show x + step * (-(k : ℤ) - 1) + step = x + step * -(k : ℤ) by ring, ih x] at h1
    rw [eq_inv_mul_iff_mul_eq₀ hc |>.mpr h1.symm, ← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hc,
      show -1 + -(k : ℤ) = -(k : ℤ) - 1 by ring]

private theorem paramPeriodic1D_alpha_shift {N : ℕ} {ε : K} {α β : ℤ → K}
    (hε : ε ≠ 0) (hp : ParamPeriodic1D N ε α β) (m l : ℤ) :
    α (l + (2 * (N : ℤ) + 1) * m) = ε ^ ((-2 * (N : ℤ) + 1) * m) * α l := by
  rw [quasi_periodic_shift (zpow_ne_zero _ hε) ((paramPeriodic1D_def N ε α β).mp hp).1 m l,
    ← zpow_mul]

private theorem paramPeriodic1D_beta_shift {N : ℕ} {ε : K} {α β : ℤ → K}
    (hε : ε ≠ 0) (hp : ParamPeriodic1D N ε α β) (m : ℤ) :
    β m = ε ^ ((2 * (N : ℤ) - 1) * m) * β 0 := by
  simpa [← zpow_mul] using quasi_periodic_shift (zpow_ne_zero _ hε)
    (fun x ↦ ((paramPeriodic1D_def N ε α β).mp hp).2 x) m 0

private theorem gammaSeq_succ_shift {c : K} (j k : ℤ) (hk : ¬ Even (k - j)) :
    gammaSeq c k = (gammaSeq c j)⁻¹ := by
  have hiff : Even k ↔ ¬ Even j := by rw [show k = j + (k - j) by ring, Int.even_add]; tauto
  by_cases hj : Even j
  · rw [gammaSeq_even hj, gammaSeq_odd (fun h ↦ (hiff.mp h) hj)]
  · rw [gammaSeq_odd hj, gammaSeq_even (hiff.mpr hj), inv_inv]

private theorem ode1DA_swap {N : ℕ} {α : ℤ → K} {β₀ γ δ : K} {V : ℤ → K} {j : ℤ} :
    ode1DA N α β₀ δ γ V j ↔ ode1DA' N α β₀ γ δ V j := by
  change (_ + _ + α j * β₀ * gammaSeq δ j ^ 3 / (δ * γ) ^ (2 * (N : ℤ) - 1) = 0) ↔
    (_ + _ + α j * β₀ * gammaSeq δ j ^ 3 / (γ * δ) ^ (2 * (N : ℤ) - 1) = 0)
  rw [mul_comm δ γ]

private theorem pde2DA_1d_iff {N : ℕ} {α β : ℤ → K} {γ δ : K}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hp : ParamPeriodic1D N (γ * δ) α β) (U1 : ℤ → K) (l m : ℤ) :
    pde2DA α β γ (fun a b ↦ U1 (a - (2 * (N : ℤ) + 1) * b)) l m ↔
      ode1DA N α (β 0) γ δ U1 (l - (2 * (N : ℤ) + 1) * (m + 1)) := by
  set j : ℤ := l - (2 * (N : ℤ) + 1) * (m + 1); have hε := mul_ne_zero hγ hδ
  have hgam : gammaSeq γ (l + m) = (gammaSeq γ j)⁻¹ := gammaSeq_succ_shift j (l + m) (by
    rw [show (l + m) - j = 2 * ((N : ℤ) * m + m + (N : ℤ)) + 1 by ring]
    exact Int.not_even_two_mul_add_one _)
  have hgam_ne : gammaSeq γ j ≠ 0 := gammaSeq_ne_zero hγ j
  have hab : α l * β m = α j * β 0 / (γ * δ) ^ (2 * (N : ℤ) - 1) := by
    conv_lhs => rw [show l = j + (2 * (N : ℤ) + 1) * (m + 1) by ring]
    rw [paramPeriodic1D_alpha_shift hε hp (m + 1) j, paramPeriodic1D_beta_shift hε hp m,
      mul_mul_mul_comm, ← zpow_add₀ hε,
      show (-2 * (N : ℤ) + 1) * (m + 1) + (2 * (N : ℤ) - 1) * m = -(2 * (N : ℤ) - 1) by ring,
      zpow_neg]; ring
  change (_ / _ + _ ^ 4 * (_ / _) + _ * _ * _ = 0) ↔ (_ / _ + _ ^ 4 * (_ / _) + _ = 0)
  dsimp only
  rw [show (l + 1) - (2 * (N : ℤ) + 1) * (m + 1) = j + 1 by ring,
    show l - (2 * (N : ℤ) + 1) * m = j + 2 * (N : ℤ) + 1 by ring,
    show (l + 1) - (2 * (N : ℤ) + 1) * m = j + 2 * (N : ℤ) + 2 by ring,
    show l - (2 * (N : ℤ) + 1) * (m + 1) = j from rfl, hgam, hab]
  constructor <;> intro h
  · have hm := congrArg (gammaSeq γ j ^ 4 * ·) h; rw [mul_zero] at hm; rw [← hm]; field_simp; ring
  · have hm := congrArg ((gammaSeq γ j)⁻¹ ^ 4 * ·) h; rw [mul_zero] at hm; rw [← hm]
    field_simp; ring

private theorem pde2DB_1d_iff {N : ℕ} {β : ℤ → K} {γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hp : ∀ m : ℤ, β (m + 1) = (γ * δ) ^ (2 * (N : ℤ) - 1) * β m) (U1 V1 : ℤ → K) (l m : ℤ) :
    pde2DB β γ δ (fun a b ↦ U1 (a - (2 * (N : ℤ) + 1) * b))
      (fun a b ↦ V1 (a - (2 * (N : ℤ) + 1) * b)) l m ↔
      if Even (l - (2 * (N : ℤ) + 1) * m) then
        ode1DBe N U1 V1 ((l - (2 * (N : ℤ) + 1) * m) / 2 - (N : ℤ) - 1)
      else ode1DBo N (β 0) γ δ U1 V1 (((l - (2 * (N : ℤ) + 1) * m) - 1) / 2 - (N : ℤ)) := by
  classical
  set k : ℤ := l - (2 * (N : ℤ) + 1) * m with hk_def
  have hk' : l - (2 * (N : ℤ) + 1) * m = k := rfl; have hε := mul_ne_zero hγ hδ
  have hpar : Even (l + m) ↔ Even k := by
    rw [show l + m = k + 2 * ((N : ℤ) * m + m) by rw [hk_def]; ring, Int.even_add]; simp
  have hbm : β m = (γ * δ) ^ ((2 * (N : ℤ) - 1) * m) * β 0 := paramPeriodic1D_beta_shift hε
    ((paramPeriodic1D_def N (γ * δ) (fun _ ↦ 0) β).mpr ⟨fun _ ↦ by simp, hp⟩) m
  change (if Even (l + m) then _ = _ else _ = _) ↔ if Even k then _ else _; dsimp only; rw [hk']
  by_cases hk : Even k
  · simp only [hpar.mpr hk, hk, ↓reduceIte]; obtain ⟨t, ht⟩ := hk
    set j : ℤ := k / 2 - (N : ℤ) - 1; have hj : k = 2 * j + 2 * (N : ℤ) + 2 := by omega
    have hi1 : l - (2 * (N : ℤ) + 1) * (m + 1) = 2 * j + 1 := by
      calc _ = k - (2 * (N : ℤ) + 1) := by rw [hk_def]; ring
        _ = 2 * j + 1 := by linarith
    change _ ↔ U1 (2 * j + 1) / V1 _ - V1 (2 * j + 1) / U1 _ = 0; rw [hi1, hj, sub_eq_zero]
  · simp only [show ¬ Even (l + m) from fun h ↦ hk (hpar.mp h), hk, ↓reduceIte]
    obtain ⟨t, ht⟩ := Int.not_even_iff_odd.mp hk
    set j : ℤ := (k - 1) / 2 - (N : ℤ); have hj : k = 2 * j + 2 * (N : ℤ) + 1 := by omega
    have hi1 : l - (2 * (N : ℤ) + 1) * (m + 1) = 2 * j := by
      calc _ = k - (2 * (N : ℤ) + 1) := by rw [hk_def]; ring
        _ = 2 * j := by linarith
    have hexp : l - 2 * m - 1 = 2 * (j + (N : ℤ)) + (2 * (N : ℤ) - 1) * m := by
      calc _ = k - 1 + (2 * (N : ℤ) - 1) * m := by rw [hk_def]; ring
        _ = _ := by linarith
    change _ ↔ U1 (2 * j) / V1 _ - _ - _ = 0; rw [hi1, hj, hexp, zpow_add₀ hε, hbm]
    have hp1 : (γ * δ) ^ ((2 * (N : ℤ) - 1) * m) ≠ 0 := zpow_ne_zero _ hε
    rw [show (γ ^ 4 / δ ^ 4) * (V1 (2 * j) / U1 (2 * j + 2 * (N : ℤ) + 1) +
        (γ * δ) ^ ((2 * (N : ℤ) - 1) * m) * β 0 * δ ^ 4 * (γ - δ) /
          ((γ * δ) ^ (2 * (j + (N : ℤ))) * (γ * δ) ^ ((2 * (N : ℤ) - 1) * m))) =
        γ ^ 4 * V1 (2 * j) / (δ ^ 4 * U1 (2 * j + 2 * (N : ℤ) + 1)) +
          β 0 * γ ^ 4 * (γ - δ) / (γ * δ) ^ (2 * (j + (N : ℤ))) by field_simp, sub_sub, sub_eq_zero]

private theorem div_eq_mul_inv_iff {a b c y : K} (hc : c ≠ 0) :
    a / b = c * y⁻¹ ↔ y = c * (b / a) := by
  (by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hy : y = 0) <;>
    try simp [ha, hb, hc, hy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [div_eq_iff hb] at h; rw [← mul_div_assoc, eq_div_iff ha, h, ← mul_assoc, ← mul_assoc,
      mul_right_comm y c y⁻¹, mul_inv_cancel₀ hy, one_mul]
  · rw [div_eq_iff hb]; rw [← mul_div_assoc, eq_div_iff ha] at h
    calc a = y⁻¹ * (y * a) := by rw [← mul_assoc, inv_mul_cancel₀ hy, one_mul]
      _ = c * y⁻¹ * b := by rw [h]; ring

private theorem pde2DC_1d_iff {N : ℕ} {α : ℤ → K} {γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hp : ∀ l : ℤ, α (l + (2 * (N : ℤ) + 1)) = (γ * δ) ^ (-2 * (N : ℤ) + 1) * α l)
    (U1 V1 : ℤ → K) (l m : ℤ) :
    pde2DC α γ δ (fun a b ↦ U1 (a - (2 * (N : ℤ) + 1) * b))
      (fun a b ↦ V1 (a - (2 * (N : ℤ) + 1) * b)) l m ↔
      if Even (l - (2 * (N : ℤ) + 1) * m) then ode1DCe α γ δ U1 V1 ((l - (2 * (N : ℤ) + 1) * m) / 2)
      else ode1DCo α γ δ U1 V1 (((l - (2 * (N : ℤ) + 1) * m) - 1) / 2) := by
  classical
  set k : ℤ := l - (2 * (N : ℤ) + 1) * m with hk_def
  have hk' : l - (2 * (N : ℤ) + 1) * m = k := rfl; have hε := mul_ne_zero hγ hδ
  have hpar : Even (l + m) ↔ Even k := by
    rw [show l + m = k + 2 * ((N : ℤ) * m + m) by rw [hk_def]; ring, Int.even_add]; simp
  have hal : α l = (γ * δ) ^ ((-2 * (N : ℤ) + 1) * m) * α k := by
    conv_lhs => rw [show l = k + (2 * (N : ℤ) + 1) * m by rw [hk_def]; ring]
    exact paramPeriodic1D_alpha_shift hε
      ((paramPeriodic1D_def N (γ * δ) α (fun _ ↦ 0)).mpr ⟨hp, fun _ ↦ by simp⟩) m k
  have hcancel : (γ * δ) ^ ((-2 * (N : ℤ) + 1) * m) * (γ * δ) ^ ((2 * (N : ℤ) - 1) * m) = 1 := by
    rw [← zpow_add₀ hε, show (-2 * (N : ℤ) + 1) * m + (2 * (N : ℤ) - 1) * m = 0 by ring, zpow_zero]
  change (if Even (l + m) then _ = _ else _ = _) ↔ if Even k then _ else _; dsimp only; rw [hk']
  by_cases hk : Even k
  · simp only [hpar.mpr hk, hk, ↓reduceIte]; obtain ⟨t, ht⟩ := hk
    set j : ℤ := k / 2; have hj : k = 2 * j := by omega
    have hexp : l - 2 * m = 2 * j + (2 * (N : ℤ) - 1) * m := by
      calc _ = k + (2 * (N : ℤ) - 1) * m := by rw [hk_def]; ring
        _ = _ := by linarith
    change _ ↔ U1 (2 * j) / V1 (2 * j + 1) - _ + _ = 0
    rw [show (l + 1) - (2 * (N : ℤ) + 1) * m = 2 * j + 1 by linarith, hal, hj, hexp, zpow_add₀ hε,
      show (γ * δ) ^ ((-2 * (N : ℤ) + 1) * m) * α (2 * j) *
          ((γ * δ) ^ (2 * j) * (γ * δ) ^ ((2 * (N : ℤ) - 1) * m)) = (γ * δ) ^ (2 * j) * α (2 * j) by
        linear_combination ((γ * δ) ^ (2 * j) * α (2 * j)) * hcancel,
      show (γ ^ 3 / δ ^ 3) * (V1 (2 * j) / U1 (2 * j + 1) -
          δ ^ 3 * (γ - δ) / ((γ * δ) ^ (2 * j) * α (2 * j))) =
        γ ^ 3 * V1 (2 * j) / (δ ^ 3 * U1 (2 * j + 1)) -
          γ ^ 3 * (γ - δ) / ((γ * δ) ^ (2 * j) * α (2 * j)) by field_simp]
    constructor <;> (intro h; linear_combination h)
  · simp only [show ¬ Even (l + m) from fun h ↦ hk (hpar.mp h), hk, ↓reduceIte]
    obtain ⟨t, ht⟩ := Int.not_even_iff_odd.mp hk
    set j : ℤ := (k - 1) / 2; have hj : k = 2 * j + 1 := by omega
    have hexp : l - 2 * m - 1 = 2 * j + (2 * (N : ℤ) - 1) * m := by
      calc _ = k - 1 + (2 * (N : ℤ) - 1) * m := by rw [hk_def]; ring
        _ = _ := by linarith
    change _ ↔ U1 (2 * j + 2) / V1 (2 * j + 1) - _ + _ = 0
    rw [show (l + 1) - (2 * (N : ℤ) + 1) * m = 2 * j + 2 by linarith, hal, hj, hexp, zpow_add₀ hε,
      show (γ * δ) ^ ((-2 * (N : ℤ) + 1) * m) * α (2 * j + 1) *
          ((γ * δ) ^ (2 * j) * (γ * δ) ^ ((2 * (N : ℤ) - 1) * m)) =
          (γ * δ) ^ (2 * j) * α (2 * j + 1) by
        linear_combination ((γ * δ) ^ (2 * j) * α (2 * j + 1)) * hcancel,
      div_eq_mul_inv_iff (div_ne_zero hγ hδ),
      show (γ / δ) * (V1 (2 * j + 2) / U1 (2 * j + 1)) =
        γ * V1 (2 * j + 2) / (δ * U1 (2 * j + 1)) by ring]
    constructor <;> (intro h; linear_combination h)

/-- Full equivalence between the 2D partial difference system on `(2 * N + 1, 1)`-periodic fields
and the 1D ordinary difference system under parameter quasi-periodicity. -/
theorem lattice2DPDE_iff_lattice1DODE (N : ℕ) (α β : ℤ → K) (γ δ : K)
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hp : ParamPeriodic1D N (γ * δ) α β) (U1 V1 : ℤ → K) :
    Lattice2DPDE α β γ δ (fun l m ↦ U1 (l - (2 * (N : ℤ) + 1) * m))
      (fun l m ↦ V1 (l - (2 * (N : ℤ) + 1) * m)) ↔ Lattice1DODE N α (β 0) γ δ U1 V1 := by
  classical
  rw [lattice2DPDE_def, lattice1DODE_def]
  have hp' : ParamPeriodic1D N (δ * γ) α β := by rw [mul_comm δ γ]; exact hp
  have hB0 := pde2DB_1d_iff hγ hδ ((paramPeriodic1D_def N _ α β).mp hp).2 U1 V1
  have hC0 := pde2DC_1d_iff hγ hδ ((paramPeriodic1D_def N _ α β).mp hp).1 U1 V1
  constructor
  · intro h j; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [sub_eq_add_neg, add_assoc] using
        (pde2DA_1d_iff hγ hδ hp U1 (j + (2 * (N : ℤ) + 1)) 0).mp (h (j + (2 * (N : ℤ) + 1)) 0).1
    · have hAA := (pde2DA_1d_iff hδ hγ hp' V1 (j + (2 * (N : ℤ) + 1)) 0).mp
        (h (j + (2 * (N : ℤ) + 1)) 0).2.1
      rwa [show j + (2 * (N : ℤ) + 1) - (2 * (N : ℤ) + 1) * (0 + 1) = j by ring, ode1DA_swap] at hAA
    · have hB := (hB0 (2 * j + 2 * (N : ℤ) + 2) 0).mp (h (2 * j + 2 * (N : ℤ) + 2) 0).2.2.1
      simp only [mul_zero, sub_zero, show Even (2 * j + 2 * (N : ℤ) + 2) from
        ⟨j + (N : ℤ) + 1, by ring⟩, ↓reduceIte] at hB
      rwa [show (2 * j + 2 * (N : ℤ) + 2) / 2 - (N : ℤ) - 1 = j by omega] at hB
    · have hB := (hB0 (2 * j + 2 * (N : ℤ) + 1) 0).mp (h (2 * j + 2 * (N : ℤ) + 1) 0).2.2.1
      simp only [mul_zero, sub_zero, show ¬ Even (2 * j + 2 * (N : ℤ) + 1) by
        rw [show 2 * j + 2 * (N : ℤ) + 1 = 2 * (j + (N : ℤ)) + 1 by ring]
        exact Int.not_even_two_mul_add_one _, ↓reduceIte] at hB
      rwa [show (2 * j + 2 * (N : ℤ) + 1 - 1) / 2 - (N : ℤ) = j by omega] at hB
    · have hC := (hC0 (2 * j) 0).mp (h (2 * j) 0).2.2.2
      simp only [mul_zero, sub_zero, even_two_mul, ↓reduceIte] at hC
      rwa [show 2 * j / 2 = j by omega] at hC
    · have hC := (hC0 (2 * j + 1) 0).mp (h (2 * j + 1) 0).2.2.2
      simp only [mul_zero, sub_zero, Int.not_even_two_mul_add_one, ↓reduceIte] at hC
      rwa [show (2 * j + 1 - 1) / 2 = j by omega] at hC
  · intro h l m
    refine ⟨(pde2DA_1d_iff hγ hδ hp U1 l m).mpr (h _).1,
      (pde2DA_1d_iff hδ hγ hp' V1 l m).mpr (ode1DA_swap.mpr (h _).2.1), ?_, ?_⟩
    · rw [hB0]; split_ifs; exacts [(h _).2.2.1, (h _).2.2.2.1]
    · rw [hC0]; split_ifs; exacts [(h _).2.2.2.2.1, (h _).2.2.2.2.2]

/-- Combined equivalence between `(2 * N + 1, 1)`-periodic 2D lattice solutions and 1D ODE
solutions. -/
theorem lattice2DPDE_staircase_iff_lattice1DODE (N : ℕ) (α β : ℤ → K) (γ δ : K)
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hp : ParamPeriodic1D N (γ * δ) α β) (U V : ℤ → ℤ → K) :
    (IsStaircasePeriodic2D N U V ∧ Lattice2DPDE α β γ δ U V) ↔
      ∃ U1 V1 : ℤ → K, (∀ l m : ℤ, U l m = U1 (l - (2 * (N : ℤ) + 1) * m) ∧
        V l m = V1 (l - (2 * (N : ℤ) + 1) * m)) ∧ Lattice1DODE N α (β 0) γ δ U1 V1 := by
  rw [isStaircasePeriodic2D_iff_exists_1d]
  refine ⟨fun ⟨⟨U1, V1, hUV⟩, hP⟩ ↦ ⟨U1, V1, hUV, ?_⟩, fun ⟨U1, V1, hUV, hO⟩ ↦ ⟨⟨U1, V1, hUV⟩, ?_⟩⟩
  · rwa [← lattice2DPDE_iff_lattice1DODE N α β γ δ hγ hδ hp U1 V1,
      ← show U = _ from funext fun l ↦ funext fun m ↦ (hUV l m).1,
      ← show V = _ from funext fun l ↦ funext fun m ↦ (hUV l m).2]
  · rwa [show U = _ from funext fun l ↦ funext fun m ↦ (hUV l m).1,
      show V = _ from funext fun l ↦ funext fun m ↦ (hUV l m).2,
      lattice2DPDE_iff_lattice1DODE N α β γ δ hγ hδ hp U1 V1]

end PDEvsODE

end PeriodicReduction

section StaircaseParameters

/-- Over $\mathbb{C}$, any nonvanishing $(2N + 1)$-quasi-periodic parameter tuple
$(\alpha, \beta_0, \gamma, \delta)$ lifts to a nonvanishing `StaircaseParams ℂ N`. -/
theorem complex_exists_staircaseParams (N : ℕ) (_hN : 1 ≤ N) (α : ℤ → ℂ) (β₀ γ δ : ℂ)
    (hα : ∀ l : ℤ, α l ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hper : ∀ l : ℤ, α (l + (2 * (N : ℤ) + 1)) = (γ * δ) ^ (-2 * (N : ℤ) + 1) * α l) :
    ∃ P : StaircaseParams ℂ N, P.α = α ∧ P.β₀ = β₀ ∧ P.γ = γ ∧ P.δ = δ ∧ P.Nonzero := by
  have hpos : 0 < 2 * N + 1 := by omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (γ * δ)⁻¹ hpos
  have ht_ne : t ≠ 0 := fun ht0 ↦
    inv_ne_zero (mul_ne_zero hγ hδ) (by rw [ht0, zero_pow (by omega)] at ht; exact ht.symm)
  have heps : γ * δ = t ^ (-(2 * (N : ℤ) + 1)) := by
    rw [show -(2 * (N : ℤ) + 1) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ht, inv_inv]
  choose a_succ ha_succ using fun i : Fin (2 * N) ↦
    IsAlgClosed.exists_pow_nat_eq (α (i.1 + 1) / α i.1) hpos
  have ha_ne : ∀ i : Fin (2 * N), a_succ i ≠ 0 := fun i hi ↦ by
    have h0 := ha_succ i; rw [hi, zero_pow (by omega)] at h0
    exact div_ne_zero (hα _) (hα _) h0.symm
  let q : ℂ := t ^ (2 * (N : ℤ) - 1)
  have hp_ne : (∏ i : Fin (2 * N), a_succ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_ne i
  refine ⟨{ α := α, β₀ := β₀, γ := γ, δ := δ, a := Fin.cases (q / ∏ i, a_succ i) a_succ
            b := α 0 * β₀ * ∏ k : Fin (2 * N), a_succ k ^ (2 * N - k.1), c := γ, q := q, t := t
            alpha_periodic := hper, c_eq := rfl, q_eq := rfl, eps_eq := heps, a_succ_pow := ha_succ
            prod_a := by rw [Fin.prod_univ_succ]; exact div_mul_cancel₀ q hp_ne
            b_eq := rfl }, rfl, rfl, rfl, rfl, ?_⟩
  exact (StaircaseParams.nonzero_def _).mpr
    ⟨hα, hγ, hδ, ht_ne, Fin.cases (div_ne_zero (zpow_ne_zero _ ht_ne) hp_ne) ha_ne⟩

variable {K : Type*} [Field K] {N : ℕ}

/-- Periodic extension of `(P.a 0, ..., P.a (2 * N))` to `ℤ` with period `2 * N + 1`. -/
def StaircaseParams.aExt (P : StaircaseParams K N) (k : ℤ) : K :=
  P.a ⟨(k % (2 * (N : ℤ) + 1)).toNat, by
    have hm : 0 < 2 * (N : ℤ) + 1 := by omega
    have h0 := Int.emod_nonneg k (ne_of_gt hm); have h1 := Int.emod_lt_of_pos k hm; omega⟩

/-- Adding the period `2 * N + 1` leaves `StaircaseParams.aExt` unchanged. -/
@[simp, grind =]
theorem StaircaseParams.aExt_add_period (P : StaircaseParams K N) (k : ℤ) :
    P.aExt (k + (2 * (N : ℤ) + 1)) = P.aExt k := by simp [StaircaseParams.aExt]

/-- Subtracting the period `2 * N + 1` leaves `StaircaseParams.aExt` unchanged. -/
@[simp, grind =]
theorem StaircaseParams.aExt_sub_period (P : StaircaseParams K N) (k : ℤ) :
    P.aExt (k - (2 * (N : ℤ) + 1)) = P.aExt k := by simp [StaircaseParams.aExt]

/-- Evaluation of `StaircaseParams.aExt` on `{0, ..., 2 * N}`. -/
theorem StaircaseParams.aExt_natCast (P : StaircaseParams K N) {m : ℕ} (hm : m < 2 * N + 1) :
    P.aExt (m : ℤ) = P.a ⟨m, hm⟩ := by
  have hm' : (m : ℤ) % (2 * (N : ℤ) + 1) = m := Int.emod_eq_of_lt (Int.natCast_nonneg m) (by omega)
  simp [StaircaseParams.aExt, hm']

private theorem aExt_zero (P : StaircaseParams K N) : P.aExt 0 = P.a 0 :=
  P.aExt_natCast (m := 0) (Nat.succ_pos _)

private theorem aExt_ne_zero {P : StaircaseParams K N} (hP : P.Nonzero) (k : ℤ) :
    P.aExt k ≠ 0 := ((StaircaseParams.nonzero_def P).mp hP).2.2.2.2 _

/-- Nonvanishing of `P.q` for nonzero `StaircaseParams`. -/
theorem StaircaseParams.q_ne_zero {P : StaircaseParams K N} (hP : P.Nonzero) : P.q ≠ 0 :=
  P.q_eq ▸ zpow_ne_zero _ ((StaircaseParams.nonzero_def P).mp hP).2.2.2.1

private theorem eps_ne_zero {P : StaircaseParams K N} (hP : P.Nonzero) : P.γ * P.δ ≠ 0 :=
  mul_ne_zero ((StaircaseParams.nonzero_def P).mp hP).2.1
    ((StaircaseParams.nonzero_def P).mp hP).2.2.1

/-- Power relation $q^{2N+1} = (\gamma \delta)^{1 - 2N}$ relating $q$ and $\gamma\delta$. -/
theorem StaircaseParams.q_pow_eq_eps_zpow (P : StaircaseParams K N) :
    P.q ^ (2 * N + 1) = (P.γ * P.δ) ^ (1 - 2 * (N : ℤ)) := by
  rw [P.q_eq, P.eps_eq, ← zpow_natCast, ← zpow_mul, ← zpow_mul]; congr 1; push_cast; ring

/-- Formula expressing $\alpha_m$ ($0 \le m \le 2N$) in terms of $\alpha_0$ and
$a_1, \dots, a_m$. -/
theorem StaircaseParams.alpha_natCast_eq {P : StaircaseParams K N} (hP : P.Nonzero) :
    ∀ m : ℕ, (hm : m ≤ 2 * N) →
      P.α m = P.α 0 * ∏ i : Fin m, P.a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [← mul_assoc, ← P.alpha_natCast_eq hP m (by omega)]
    change P.α ((m : ℤ) + 1) = P.α m * P.a (⟨m, by omega⟩ : Fin (2 * N)).succ ^ (2 * N + 1)
    rw [P.a_succ_pow ⟨m, by omega⟩, mul_div_cancel₀ _ (((StaircaseParams.nonzero_def P).mp hP).1 m)]

/-- Power identity $a_0^{2N+1} = (\gamma\delta)^{1-2N} (\alpha_0 / \alpha_{2N})$. -/
theorem StaircaseParams.a0_pow {P : StaircaseParams K N} (hP : P.Nonzero) :
    P.a 0 ^ (2 * N + 1) = (P.γ * P.δ) ^ (1 - 2 * (N : ℤ)) * (P.α 0 / P.α (2 * (N : ℤ))) := by
  have h2N : P.α (2 * (N : ℤ)) = P.α 0 * (∏ i : Fin (2 * N), P.a i.succ) ^ (2 * N + 1) := by
    have h1 := P.alpha_natCast_eq hP (2 * N) le_rfl
    have heq : (∏ i : Fin (2 * N), P.a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) =
        (∏ i : Fin (2 * N), P.a i.succ) ^ (2 * N + 1) := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ ↦ rfl
    rwa [show ((2 * N : ℕ) : ℤ) = 2 * (N : ℤ) by push_cast; rfl, heq] at h1
  have hpa : P.a 0 ^ (2 * N + 1) * (∏ i : Fin (2 * N), P.a i.succ) ^ (2 * N + 1) =
      (P.γ * P.δ) ^ (1 - 2 * (N : ℤ)) := by
    rw [← mul_pow, ← Fin.prod_univ_succ, P.prod_a, P.q_pow_eq_eps_zpow]
  rw [h2N, ← hpa]
  have hp_ne : (∏ i : Fin (2 * N), P.a i.succ) ^ (2 * N + 1) ≠ 0 := pow_ne_zero _
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((StaircaseParams.nonzero_def P).mp hP).2.2.2.2 i.succ)
  have hα0 : P.α 0 ≠ 0 := ((StaircaseParams.nonzero_def P).mp hP).1 0; field_simp

/-- Periodic step-ratio identity $a_{l+1}^{2N+1} = \alpha_{l+1} / \alpha_l$ for $l \in \mathbb{Z}$.
-/
theorem StaircaseParams.aExt_succ_pow {P : StaircaseParams K N} (hP : P.Nonzero) (l : ℤ) :
    P.aExt (l + 1) ^ (2 * N + 1) = P.α (l + 1) / P.α l := by
  have hε := eps_ne_zero hP; set M : ℤ := 2 * (N : ℤ) + 1; have hM : 0 < M := by omega
  set r : ℕ := (l % M).toNat; set d : ℤ := l / M
  have hr_lt : r < 2 * N + 1 := by
    have := Int.emod_nonneg l (ne_of_gt hM); have := Int.emod_lt_of_pos l hM; omega
  have hl : l = (r : ℤ) + M * d := by
    have := Int.toNat_of_nonneg (Int.emod_nonneg l (ne_of_gt hM))
    linarith [Int.emod_add_mul_ediv l M]
  have ha_sh : P.aExt (l + 1) = P.aExt ((r : ℤ) + 1) := by
    rw [hl, show (r : ℤ) + M * d + 1 = ((r : ℤ) + 1) + M * d by ring]
    simpa using quasi_periodic_shift (step := M) (c := (1 : K)) (f := P.aExt) one_ne_zero
      (fun x ↦ by rw [one_mul]; exact P.aExt_add_period x) d ((r : ℤ) + 1)
  have hα_sh : P.α (l + 1) / P.α l = P.α ((r : ℤ) + 1) / P.α r := by
    have hp : ParamPeriodic1D N (P.γ * P.δ) P.α (fun _ ↦ 0) :=
      (paramPeriodic1D_def N (P.γ * P.δ) P.α (fun _ ↦ 0)).mpr ⟨P.alpha_periodic, fun _ ↦ by simp⟩
    rw [hl, show (r : ℤ) + M * d + 1 = ((r : ℤ) + 1) + M * d by ring,
      paramPeriodic1D_alpha_shift hε hp d ((r : ℤ) + 1),
      paramPeriodic1D_alpha_shift hε hp d r, mul_div_mul_left _ _ (zpow_ne_zero _ hε)]
  rw [ha_sh, hα_sh]
  by_cases hm : r < 2 * N
  · rw [show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; ring, P.aExt_natCast (by omega)]
    exact P.a_succ_pow ⟨r, hm⟩
  · have hm_eq : r = 2 * N := by omega
    rw [hm_eq, show ((2 * N : ℕ) : ℤ) + 1 = 0 + M by dsimp [M]; ring, P.aExt_add_period, aExt_zero,
      P.a0_pow hP, zero_add, show ((2 * N : ℕ) : ℤ) = 2 * (N : ℤ) by push_cast; rfl]
    have hp0 := P.alpha_periodic 0
    rw [zero_add, show -2 * (N : ℤ) + 1 = 1 - 2 * (N : ℤ) by ring] at hp0
    rw [hp0, mul_div_assoc]

/-- Power identity $b^{2N+1} = \left(\prod_{k=0}^{2N} \alpha_k\right) \beta_0^{2N+1}$. -/
theorem StaircaseParams.b_pow {P : StaircaseParams K N} (hP : P.Nonzero) :
    P.b ^ (2 * N + 1) = (∏ k : Fin (2 * N + 1), P.α k.1) * P.β₀ ^ (2 * N + 1) := by
  have hprod : ∀ m : ℕ, (hm : m ≤ 2 * N) → (∏ k : Fin (m + 1), P.α k.1) =
      P.α 0 ^ (m + 1) * ∏ j : Fin m, P.a ⟨j.1 + 1, by omega⟩ ^ ((2 * N + 1) * (m - j.1)) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), P.alpha_natCast_eq hP (m + 1) hm,
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hcomb : (∏ j : Fin m, P.a ⟨j.1 + 1, by omega⟩ ^ ((2 * N + 1) * (m - j.1))) *
          (∏ j : Fin m, P.a ⟨j.1 + 1, by omega⟩ ^ (2 * N + 1)) =
          ∏ j : Fin m, P.a ⟨j.1 + 1, by omega⟩ ^ ((2 * N + 1) * (m + 1 - j.1)) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← pow_add]; congr 1; rw [show m + 1 - j.1 = (m - j.1) + 1 by omega]; ring
      calc _ = P.α 0 ^ (m + 2) *
              (((∏ j : Fin m, P.a ⟨j.1 + 1, by omega⟩ ^ ((2 * N + 1) * (m - j.1))) *
                ∏ j : Fin m, P.a ⟨j.1 + 1, by omega⟩ ^ (2 * N + 1)) *
                P.a ⟨m + 1, by omega⟩ ^ ((2 * N + 1) * (m + 1 - m))) := by
            rw [show m + 1 - m = 1 by omega, mul_one]; ring
        _ = _ := by rw [hcomb]
  rw [P.b_eq, mul_pow, mul_pow, ← Finset.prod_pow, hprod (2 * N) le_rfl]
  have heq : (∏ x : Fin (2 * N), (P.a x.succ ^ (2 * N - x.1)) ^ (2 * N + 1)) =
      ∏ j : Fin (2 * N), P.a ⟨j.1 + 1, by omega⟩ ^ ((2 * N + 1) * (2 * N - j.1)) :=
    Finset.prod_congr rfl fun j _ ↦ by
      change (P.a ⟨j.1 + 1, _⟩ ^ (2 * N - j.1)) ^ (2 * N + 1) = _
      rw [← pow_mul]; congr 1; exact Nat.mul_comm _ _
  rw [heq]; ring

/-- Product of any `2 * N + 1` consecutive entries of `P.aExt` equals `P.q`. -/
theorem StaircaseParams.prod_aExt_shift (P : StaircaseParams K N) (l : ℤ) :
    (∏ k : Fin (2 * N + 1), P.aExt (l + k.1)) = P.q := by
  have hstep : ∀ x : ℤ, (∏ k : Fin (2 * N + 1), P.aExt (x + 1 + k.1)) =
      ∏ k : Fin (2 * N + 1), P.aExt (x + k.1) := fun x ↦ by
    rw [Fin.prod_univ_castSucc, Fin.val_last,
      show x + 1 + (2 * N : ℕ) = x + (2 * (N : ℤ) + 1) by push_cast; ring,
      P.aExt_add_period, mul_comm, eq_comm, Fin.prod_univ_succ, Fin.val_zero, Nat.cast_zero,
      add_zero]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Fin.val_succ, Fin.val_castSucc]; congr 1; push_cast; ring
  induction l using Int.induction_on with
  | zero =>
    rw [show (∏ k : Fin (2 * N + 1), P.aExt (0 + k.1)) = ∏ k : Fin (2 * N + 1), P.a k from
      Finset.prod_congr rfl fun k _ ↦ by rw [zero_add, P.aExt_natCast k.2], P.prod_a]
  | succ m ih => exact (hstep (m : ℤ)).trans ih
  | pred m ih =>
    have h1 := (hstep (-(m : ℤ) - 1)).symm
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at h1; exact h1.trans ih

private theorem prod_Icc_eq_range {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∏ k ∈ Finset.Icc 1 m, f k) = ∏ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

private def aExtTriProd (P : StaircaseParams K N) (x : ℤ) : K :=
  ∏ k : Fin (2 * N), P.aExt (x + k.1) ^ (2 * N - k.1)

private theorem aExtTriProd_eq (P : StaircaseParams K N) (hN : 1 ≤ N) (x : ℤ) :
    aExtTriProd P x = P.aExt x ^ (2 * N) *
      ∏ k ∈ Finset.Icc 1 (2 * N - 1), P.aExt (x + (k : ℤ)) ^ (2 * N - k) := by
  rw [aExtTriProd, Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ P.aExt (x + (k : ℤ)) ^ (2 * N - k))]
  conv_lhs => rw [show Finset.range (2 * N) = Finset.range (1 + (2 * N - 1)) by congr 1; omega]
  rw [Finset.prod_range_add, Finset.prod_range_one, prod_Icc_eq_range]
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.add_comm 1 i]

private theorem aExt_mul_aExtTriProd_succ (P : StaircaseParams K N) (hN : 1 ≤ N) (x : ℤ) :
    P.aExt x * aExtTriProd P (x + 1) = P.q *
      ∏ k ∈ Finset.Icc 1 (2 * N - 1), P.aExt (x + (k : ℤ)) ^ (2 * N - k) := by
  have hsplit : aExtTriProd P (x + 1) = (∏ k : Fin (2 * N), P.aExt (x + 1 + k.1)) *
      ∏ k : Fin (2 * N), P.aExt (x + 1 + k.1) ^ (2 * N - 1 - k.1) := by
    rw [aExtTriProd, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [← pow_succ', show 2 * N - 1 - k.1 + 1 = 2 * N - k.1 by omega]
  have h1 : P.aExt x * (∏ k : Fin (2 * N), P.aExt (x + 1 + k.1)) = P.q := by
    rw [← P.prod_aExt_shift x, Fin.prod_univ_succ, Fin.val_zero, Nat.cast_zero, add_zero]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by congr 1; rw [Fin.val_succ]; push_cast; ring
  have h2 : (∏ k : Fin (2 * N), P.aExt (x + 1 + k.1) ^ (2 * N - 1 - k.1)) =
      ∏ k ∈ Finset.Icc 1 (2 * N - 1), P.aExt (x + (k : ℤ)) ^ (2 * N - k) := by
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ P.aExt (x + 1 + (k : ℤ)) ^ (2 * N - 1 - k))]
    conv_lhs => rw [show Finset.range (2 * N) = Finset.range ((2 * N - 1) + 1) by congr 1; omega]
    rw [Finset.prod_range_succ, Nat.sub_self, pow_zero, mul_one, prod_Icc_eq_range]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [show 2 * N - 1 - i = 2 * N - (i + 1) by omega]; congr 2; push_cast; ring
  rw [hsplit, ← mul_assoc, h1, h2]

/-- Parameter-shift identity expressing $\alpha_l \beta_0 / (\gamma\delta)^{2N-1}$ in terms of
$(a_0, \dots, a_{2N}, b, q)$ for all $l \in \mathbb{Z}$. -/
theorem StaircaseParams.alpha_mul_beta0_div_eps {P : StaircaseParams K N}
    (hN : 1 ≤ N) (hP : P.Nonzero) (l : ℤ) :
    P.α l * P.β₀ / (P.γ * P.δ) ^ (2 * (N : ℤ) - 1) =
      P.q ^ (l + 2 * (N : ℤ)) * P.aExt l * P.b /
        ∏ k ∈ Finset.Icc 1 (2 * N - 1), P.aExt (l + (k : ℤ)) ^ (2 * N - k) := by
  have hα := ((StaircaseParams.nonzero_def P).mp hP).1; have hq := P.q_ne_zero hP
  set D : ℤ → K := fun x ↦ ∏ k ∈ Finset.Icc 1 (2 * N - 1), P.aExt (x + (k : ℤ)) ^ (2 * N - k)
  have hD_ne : ∀ x : ℤ, D x ≠ 0 := fun x ↦
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (aExt_ne_zero hP _)
  have hD_step : ∀ x : ℤ, D (x + 1) * P.aExt x * P.aExt (x + 1) ^ (2 * N) = P.q * D x := fun x ↦ by
    rw [show D (x + 1) * P.aExt x * P.aExt (x + 1) ^ (2 * N) = P.aExt x * aExtTriProd P (x + 1) by
      rw [aExtTriProd_eq P hN (x + 1)]; ring, aExt_mul_aExtTriProd_succ P hN x]
  have hstep_eq : ∀ x : ℤ,
      (P.α x * P.β₀ / (P.γ * P.δ) ^ (2 * (N : ℤ) - 1) =
          P.q ^ (x + 2 * (N : ℤ)) * P.aExt x * P.b / D x) ↔
        (P.α (x + 1) * P.β₀ / (P.γ * P.δ) ^ (2 * (N : ℤ) - 1) =
          P.q ^ (x + 1 + 2 * (N : ℤ)) * P.aExt (x + 1) * P.b / D (x + 1)) := fun x ↦ by
    have hαx : P.α (x + 1) = P.α x * P.aExt (x + 1) ^ (2 * N + 1) := by
      rw [P.aExt_succ_pow hP x, mul_div_cancel₀ _ (hα x)]
    have hqx : P.q ^ (x + 1 + 2 * (N : ℤ)) = P.q ^ (x + 2 * (N : ℤ)) * P.q := by
      rw [show x + 1 + 2 * (N : ℤ) = (x + 2 * (N : ℤ)) + 1 by ring, zpow_add_one₀ hq]
    have hrhs : P.q ^ (x + 1 + 2 * (N : ℤ)) * P.aExt (x + 1) * P.b / D (x + 1) =
        (P.q ^ (x + 2 * (N : ℤ)) * P.aExt x * P.b / D x) * P.aExt (x + 1) ^ (2 * N + 1) := by
      rw [hqx, div_mul_eq_mul_div, div_eq_div_iff (hD_ne (x + 1)) (hD_ne x)]
      calc P.q ^ (x + 2 * (N : ℤ)) * P.q * P.aExt (x + 1) * P.b * D x
          = P.q ^ (x + 2 * (N : ℤ)) * P.aExt (x + 1) * P.b * (P.q * D x) := by ring
        _ = P.q ^ (x + 2 * (N : ℤ)) * P.aExt x * P.b * P.aExt (x + 1) ^ (2 * N + 1) *
              D (x + 1) := by rw [← hD_step x, pow_succ]; ring
    rw [hαx, hrhs, show P.α x * P.aExt (x + 1) ^ (2 * N + 1) * P.β₀ /
        (P.γ * P.δ) ^ (2 * (N : ℤ) - 1) =
      (P.α x * P.β₀ / (P.γ * P.δ) ^ (2 * (N : ℤ) - 1)) * P.aExt (x + 1) ^ (2 * N + 1) by ring]
    exact (mul_left_inj' (pow_ne_zero _ (aExt_ne_zero hP (x + 1)))).symm
  induction l using Int.induction_on with
  | zero =>
    rw [zero_add, aExt_zero]
    have hb1 : P.b = P.α 0 * P.β₀ * aExtTriProd P 1 := by
      rw [P.b_eq, aExtTriProd]; congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [show (1 : ℤ) + k.1 = ((k.1 + 1 : ℕ) : ℤ) by push_cast; ring, P.aExt_natCast (by omega)]
        rfl
    have hab : P.a 0 * P.b = P.α 0 * P.β₀ * P.q * D 0 := by
      calc P.a 0 * P.b = P.α 0 * P.β₀ * (P.aExt 0 * aExtTriProd P (0 + 1)) := by
            rw [hb1, aExt_zero, zero_add]; ring
        _ = P.α 0 * P.β₀ * P.q * D 0 := by rw [aExt_mul_aExtTriProd_succ P hN 0]; ring
    have hq_eps : ((P.γ * P.δ) ^ (2 * (N : ℤ) - 1))⁻¹ = P.q ^ (2 * (N : ℤ)) * P.q := by
      rw [← zpow_add_one₀ hq, show 2 * (N : ℤ) + 1 = ((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, P.q_pow_eq_eps_zpow, show 1 - 2 * (N : ℤ) = -(2 * (N : ℤ) - 1) by ring,
        zpow_neg]
    calc P.α 0 * P.β₀ / (P.γ * P.δ) ^ (2 * (N : ℤ) - 1)
        = P.q ^ (2 * (N : ℤ)) * (P.α 0 * P.β₀ * P.q * D 0) / D 0 := by
          rw [div_eq_mul_inv, hq_eps, ← mul_div_cancel_right₀ (P.q ^ (2 * (N : ℤ)) * _) (hD_ne 0)]
          ring
      _ = P.q ^ (2 * (N : ℤ)) * P.a 0 * P.b / D 0 := by rw [← hab]; ring
  | succ k ih => exact (hstep_eq k).mp ih
  | pred k ih =>
    have hp := hstep_eq (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hp; exact hp.mpr ih

/-- Identity $\alpha_{2N} \beta_0 = q^{2N} b / \prod_{i=0}^{2N-1} a_i^{2N - i}$. -/
theorem StaircaseParams.alpha_twoN_mul_beta0 {P : StaircaseParams K N} (hP : P.Nonzero) :
    P.α (2 * (N : ℤ)) * P.β₀ =
      P.q ^ (2 * N) * P.b / ∏ i : Fin (2 * N), P.a i.castSucc ^ (2 * N - i.1) := by
  by_cases hN0 : N = 0
  · subst hN0; simp [P.b_eq]
  · have hN : 1 ≤ N := by omega
    have hper := P.alpha_periodic (-1)
    rw [show -1 + (2 * (N : ℤ) + 1) = 2 * (N : ℤ) by ring,
      show -2 * (N : ℤ) + 1 = -(2 * (N : ℤ) - 1) by ring, zpow_neg] at hper
    rw [show P.α (2 * (N : ℤ)) * P.β₀ = P.α (-1) * P.β₀ / (P.γ * P.δ) ^ (2 * (N : ℤ) - 1) by
        rw [hper]; ring, P.alpha_mul_beta0_div_eps hN hP (-1)]
    have hrel := aExt_mul_aExtTriProd_succ P hN (-1)
    rw [show (-1 : ℤ) + 1 = 0 by ring, show aExtTriProd P 0 =
      ∏ i : Fin (2 * N), P.a i.castSucc ^ (2 * N - i.1) from
        Finset.prod_congr rfl fun i _ ↦ by rw [zero_add, P.aExt_natCast (by omega)]; rfl] at hrel
    have hD_ne : (∏ k ∈ Finset.Icc 1 (2 * N - 1), P.aExt (-1 + (k : ℤ)) ^ (2 * N - k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (aExt_ne_zero hP _)
    have hE_ne : (∏ i : Fin (2 * N), P.a i.castSucc ^ (2 * N - i.1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero _ (((StaircaseParams.nonzero_def P).mp hP).2.2.2.2 _)
    have hq_pow : P.q ^ (-1 + 2 * (N : ℤ)) * P.q = P.q ^ (2 * N) := by
      rw [← zpow_add_one₀ (P.q_ne_zero hP),
        show -1 + 2 * (N : ℤ) + 1 = ((2 * N : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [div_eq_div_iff hD_ne hE_ne]
    linear_combination P.q ^ (-1 + 2 * (N : ℤ)) * P.b * hrel +
      (∏ k ∈ Finset.Icc 1 (2 * N - 1), P.aExt (-1 + (k : ℤ)) ^ (2 * N - k)) * P.b * hq_pow

/-- Action of $\mu$ on `StaircaseParams` swapping $\gamma$ and $\delta$. -/
def muParams (P : StaircaseParams K N) : StaircaseParams K N :=
  { P with
    γ := P.δ, δ := P.γ, c := P.δ
    alpha_periodic := fun l ↦ by rw [mul_comm P.δ P.γ]; exact P.alpha_periodic l
    c_eq := rfl, eps_eq := by rw [mul_comm P.δ P.γ]; exact P.eps_eq }

/-- `muParams` preserves nonvanishing of `StaircaseParams`. -/
theorem muParams_nonzero {P : StaircaseParams K N} (hP : P.Nonzero) : (muParams P).Nonzero := by
  rcases (StaircaseParams.nonzero_def P).mp hP with ⟨hα, hγ, hδ, ht, ha⟩
  exact (StaircaseParams.nonzero_def _).mpr ⟨hα, hδ, hγ, ht, ha⟩

/-- `muParams` preserves the periodic parameter sequence `aExt`. -/
@[simp]
theorem muParams_aExt (P : StaircaseParams K N) (k : ℤ) : (muParams P).aExt k = P.aExt k := by rfl

end StaircaseParameters

section RedODE

variable {K : Type*} [Field K]

/-- Reduced $2N$-th order $q$-ordinary difference equation for $f(l)$ at lattice site $l$. -/
def redFOdeEq (N : ℕ) (aExt : ℤ → K) (b c q : K) (f : ℤ → K) (l : ℤ) : Prop :=
  f (l + 2 * (N : ℤ) + 1) * f (l + 1) *
      (∏ k ∈ Finset.Icc 1 (N - 1), f (l + 2 * (k : ℤ) + 1)) +
    gammaSeq c l ^ 4 * (∏ k ∈ Finset.Icc 1 N, f (l + 2 * (k : ℤ))) =
  -(q ^ (l + 2 * (N : ℤ)) * aExt l * b * gammaSeq c l ^ 3 /
    ∏ k ∈ Finset.Icc 1 (2 * N - 1), aExt (l + (k : ℤ)) ^ (2 * N - k))

/-- Definitional unfolding of `redFOdeEq`. -/
theorem redFOdeEq_def (N : ℕ) (aExt : ℤ → K) (b c q : K) (f : ℤ → K) (l : ℤ) :
    redFOdeEq N aExt b c q f l ↔
      f (l + 2 * (N : ℤ) + 1) * f (l + 1) *
          (∏ k ∈ Finset.Icc 1 (N - 1), f (l + 2 * (k : ℤ) + 1)) +
        gammaSeq c l ^ 4 * (∏ k ∈ Finset.Icc 1 N, f (l + 2 * (k : ℤ))) =
      -(q ^ (l + 2 * (N : ℤ)) * aExt l * b * gammaSeq c l ^ 3 /
        ∏ k ∈ Finset.Icc 1 (2 * N - 1), aExt (l + (k : ℤ)) ^ (2 * N - k)) := by rfl

/-- Reduced $2N$-th order $q$-ordinary difference equation for $g(l)$ at lattice site $l$. -/
def redGOdeEq (N : ℕ) (aExt : ℤ → K) (b c q ε : K) (g : ℤ → K) (l : ℤ) : Prop :=
  g (l + 2 * (N : ℤ) + 1) * g (l + 1) *
      (∏ k ∈ Finset.Icc 1 (N - 1), g (l + 2 * (k : ℤ) + 1)) +
    deltaSeq c ε l ^ 4 * (∏ k ∈ Finset.Icc 1 N, g (l + 2 * (k : ℤ))) =
  -(q ^ (l + 2 * (N : ℤ)) * aExt l * b * deltaSeq c ε l ^ 3 /
    ∏ k ∈ Finset.Icc 1 (2 * N - 1), aExt (l + (k : ℤ)) ^ (2 * N - k))

/-- Definitional unfolding of `redGOdeEq`. -/
theorem redGOdeEq_def (N : ℕ) (aExt : ℤ → K) (b c q ε : K) (g : ℤ → K) (l : ℤ) :
    redGOdeEq N aExt b c q ε g l ↔
      g (l + 2 * (N : ℤ) + 1) * g (l + 1) *
          (∏ k ∈ Finset.Icc 1 (N - 1), g (l + 2 * (k : ℤ) + 1)) +
        deltaSeq c ε l ^ 4 * (∏ k ∈ Finset.Icc 1 N, g (l + 2 * (k : ℤ))) =
      -(q ^ (l + 2 * (N : ℤ)) * aExt l * b * deltaSeq c ε l ^ 3 /
        ∏ k ∈ Finset.Icc 1 (2 * N - 1), aExt (l + (k : ℤ)) ^ (2 * N - k)) := by rfl

private theorem seqRatio_even_prod {U : ℤ → K} (hU : ∀ k : ℤ, U k ≠ 0) (m : ℕ) (l : ℤ) :
    (∏ k ∈ Finset.Icc 1 m, seqRatio U (l + 2 * (k : ℤ))) = U (l + 1) / U (l + 2 * (m : ℤ) + 1) := by
  induction m with
  | zero => simp [div_self (hU _)]
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, seqRatio_apply,
      show l + 2 * ((m + 1 : ℕ) : ℤ) - 1 = l + 2 * (m : ℤ) + 1 by push_cast; ring,
      div_mul_div_cancel₀ (hU _)]

private theorem seqRatio_odd_prod {N : ℕ} (hN : 1 ≤ N) {U : ℤ → K} (hU : ∀ k : ℤ, U k ≠ 0)
    (l : ℤ) : seqRatio U (l + 2 * (N : ℤ) + 1) * seqRatio U (l + 1) *
        (∏ k ∈ Finset.Icc 1 (N - 1), seqRatio U (l + 2 * (k : ℤ) + 1)) =
      U l / U (l + 2 * (N : ℤ) + 2) := by
  rw [show (∏ k ∈ Finset.Icc 1 (N - 1), seqRatio U (l + 2 * (k : ℤ) + 1)) =
      ∏ k ∈ Finset.Icc 1 (N - 1), seqRatio U ((l + 1) + 2 * (k : ℤ)) from
    Finset.prod_congr rfl fun k _ ↦ by congr 1; ring,
    seqRatio_even_prod hU (N - 1) (l + 1), seqRatio_apply, seqRatio_apply,
    show l + 2 * (N : ℤ) + 1 - 1 = l + 2 * (N : ℤ) by ring,
    show l + 2 * (N : ℤ) + 1 + 1 = l + 2 * (N : ℤ) + 2 by ring,
    show l + 1 - 1 = l by ring, show l + 1 + 1 = l + 2 by ring,
    show l + 1 + 2 * ((N - 1 : ℕ) : ℤ) + 1 = l + 2 * (N : ℤ) by omega]
  have := hU (l + 2); have := hU (l + 2 * (N : ℤ)); have := hU (l + 2 * (N : ℤ) + 2); field_simp

/-- Equivalence between `ode1DA` on a nonvanishing sequence `U` and `redFOdeEq` on `seqRatio U`. -/
theorem ode1DA_iff_redFOdeEq {N : ℕ} (hN : 1 ≤ N) {P : StaircaseParams K N} (hP : P.Nonzero)
    {U : ℤ → K} (hU : ∀ k : ℤ, U k ≠ 0) (l : ℤ) :
    ode1DA N P.α P.β₀ P.γ P.δ U l ↔ redFOdeEq N P.aExt P.b P.c P.q (seqRatio U) l := by
  rw [redFOdeEq_def, seqRatio_odd_prod hN hU l, seqRatio_even_prod hU N l, P.c_eq]
  change U l / U (l + 2 * (N : ℤ) + 2) +
      gammaSeq P.γ l ^ 4 * (U (l + 1) / U (l + 2 * (N : ℤ) + 1)) +
      P.α l * P.β₀ * gammaSeq P.γ l ^ 3 / (P.γ * P.δ) ^ (2 * (N : ℤ) - 1) = 0 ↔ _
  rw [show P.α l * P.β₀ * gammaSeq P.γ l ^ 3 / (P.γ * P.δ) ^ (2 * (N : ℤ) - 1) =
      (P.α l * P.β₀ / (P.γ * P.δ) ^ (2 * (N : ℤ) - 1)) * gammaSeq P.γ l ^ 3 by ring,
    P.alpha_mul_beta0_div_eps hN hP l, mul_div_right_comm]
  constructor <;> (intro h; linear_combination h)

/-- Equivalence between `ode1DA'` on a nonvanishing sequence `V` and `redGOdeEq` on `seqRatio V`.
-/
theorem ode1DA'_iff_redGOdeEq {N : ℕ} (hN : 1 ≤ N) {P : StaircaseParams K N} (hP : P.Nonzero)
    {V : ℤ → K} (hV : ∀ k : ℤ, V k ≠ 0) (l : ℤ) :
    ode1DA' N P.α P.β₀ P.γ P.δ V l ↔
      redGOdeEq N P.aExt P.b P.c P.q (P.γ * P.δ) (seqRatio V) l := by
  refine ode1DA_swap.symm.trans ((ode1DA_iff_redFOdeEq hN (muParams_nonzero hP) hV l).trans ?_)
  rw [redFOdeEq_def, redGOdeEq_def, muParams_aExt]
  have hδ : (muParams P).c = (P.γ * P.δ) / P.c := by
    change P.δ = (P.γ * P.δ) / P.c
    rw [P.c_eq, mul_div_cancel_left₀ _ ((StaircaseParams.nonzero_def P).mp hP).2.1]
  rw [hδ, gammaSeq_div_eq_deltaSeq]; rfl

/-- Any nonvanishing solution `U` of `ode1DA` has ratio sequence `seqRatio U` satisfying
`redFOdeEq`. -/
theorem red_f_ode {N : ℕ} (hN : 1 ≤ N) {P : StaircaseParams K N} (hP : P.Nonzero)
    {U : ℤ → K} (hU : ∀ k : ℤ, U k ≠ 0) (hA : ∀ l : ℤ, ode1DA N P.α P.β₀ P.γ P.δ U l) (l : ℤ) :
    redFOdeEq N P.aExt P.b P.c P.q (seqRatio U) l :=
  (ode1DA_iff_redFOdeEq hN hP hU l).mp (hA l)

/-- Any nonvanishing solution `V` of `ode1DA'` has ratio sequence `seqRatio V` satisfying
`redGOdeEq`. -/
theorem red_g_ode {N : ℕ} (hN : 1 ≤ N) {P : StaircaseParams K N} (hP : P.Nonzero)
    {V : ℤ → K} (hV : ∀ k : ℤ, V k ≠ 0) (hAA : ∀ l : ℤ, ode1DA' N P.α P.β₀ P.γ P.δ V l)
    (l : ℤ) : redGOdeEq N P.aExt P.b P.c P.q (P.γ * P.δ) (seqRatio V) l :=
  (ode1DA'_iff_redGOdeEq hN hP hV l).mp (hAA l)

/-- Both ratio sequences $f(l) = U(l-1)/U(l+1)$ and $g(l) = V(l-1)/V(l+1)$ of a nonvanishing
1D staircase solution satisfy their respective $2N$-th order $q$-ordinary difference equations. -/
theorem lemma_f_l_g_l {N : ℕ} (hN : 1 ≤ N) {P : StaircaseParams K N} (hP : P.Nonzero)
    {U V : ℤ → K} (hU : ∀ k : ℤ, U k ≠ 0) (hV : ∀ k : ℤ, V k ≠ 0)
    (hODE : Lattice1DODE N P.α P.β₀ P.γ P.δ U V) (l : ℤ) :
    redFOdeEq N P.aExt P.b P.c P.q (seqRatio U) l ∧
      redGOdeEq N P.aExt P.b P.c P.q (P.γ * P.δ) (seqRatio V) l := by
  rw [lattice1DODE_def] at hODE
  exact ⟨red_f_ode hN hP hU (fun k ↦ (hODE k).1) l, red_g_ode hN hP hV (fun k ↦ (hODE k).2.1) l⟩

end RedODE

section BirationalActions

variable {K : Type*} [Field K] {N : ℕ}

/-- Invariance of `IsStaircasePeriodic2D` under $\sigma$, $w$, and $\mu$. -/
theorem isStaircasePeriodic2D_invariant (U V : ℤ → ℤ → K) (h : IsStaircasePeriodic2D N U V) :
    IsStaircasePeriodic2D N (sigma2DU U) (sigma2DU V) ∧
      IsStaircasePeriodic2D N (w2DU N U) (w2DU N V) ∧ IsStaircasePeriodic2D N V U := by
  rw [isStaircasePeriodic2D_def] at h ⊢
  refine ⟨fun l m ↦ ?_, fun l m ↦ ?_, fun l m ↦ ⟨(h l m).2, (h l m).1⟩⟩
  · simp only [sigma2DU_apply, show l + (2 * (N : ℤ) + 1) + 2 = (l + 2) + (2 * (N : ℤ) + 1) by ring]
    exact h (l + 2) m
  · simp only [w2DU_apply]; have hw' := h (-l) (-m - 1)
    rw [show -l + (2 * (N : ℤ) + 1) = -l + 2 * (N : ℤ) + 1 by ring,
      show -m - 1 + 1 = -m by ring] at hw'
    rw [show -(l + (2 * (N : ℤ) + 1)) + 2 * (N : ℤ) + 1 = -l by ring,
      show -(m + 1) = -m - 1 by ring, hw'.1, hw'.2]; exact ⟨rfl, rfl⟩

/-- Invariance of `ParamPeriodic1D` under $\sigma$, $w$, and $\mu$. -/
theorem paramPeriodic1D_invariant {γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) {α β : ℤ → K}
    (h : ParamPeriodic1D N (γ * δ) α β) :
    ParamPeriodic1D N (γ * δ) (sigma2DAlpha γ δ α) (sigma2DBeta γ δ β) ∧
      ParamPeriodic1D N (γ⁻¹ * δ⁻¹) (w2DAlpha N γ δ α) (w2DBeta N γ δ β) ∧
      ParamPeriodic1D N (δ * γ) α β := by
  have hε := mul_ne_zero hγ hδ; rcases (paramPeriodic1D_def N (γ * δ) α β).mp h with ⟨hα, hβ⟩
  refine ⟨(paramPeriodic1D_def _ _ _ _).mpr ⟨fun l ↦ ?_, fun m ↦ ?_⟩,
    (paramPeriodic1D_def _ _ _ _).mpr ⟨fun l ↦ ?_, fun m ↦ ?_⟩,
    (paramPeriodic1D_def _ _ _ _).mpr ⟨fun l ↦ by rw [mul_comm δ γ]; exact hα l,
      fun m ↦ by rw [mul_comm δ γ]; exact hβ m⟩⟩
  · simp only [sigma2DAlpha_apply, show l + (2 * (N : ℤ) + 1) + 2 = (l + 2) + (2 * (N : ℤ) + 1) by
      ring, hα (l + 2)]; ring
  · simp only [sigma2DBeta_apply, hβ m]; ring
  · simp only [w2DAlpha_apply, ← mul_inv, inv_zpow, ← zpow_neg]; have h1 := hα (-l - 1)
    rw [show -l - 1 + (2 * (N : ℤ) + 1) = -l + 2 * (N : ℤ) by ring] at h1
    rw [show -(l + (2 * (N : ℤ) + 1)) + 2 * (N : ℤ) = -l - 1 by ring,
      eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ hε) |>.mpr h1.symm, ← zpow_neg]; ring
  · simp only [w2DBeta_apply, ← mul_inv, inv_zpow, ← zpow_neg]; have h1 := hβ (-m - 2)
    rw [show -m - 2 + 1 = -m - 1 by ring] at h1
    rw [show -(m + 1) - 1 = -m - 2 by ring,
      eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ hε) |>.mpr h1.symm, ← zpow_neg]; ring

/-- Induced action of $\sigma$ on `StaircaseParams`. -/
def sigmaParams (hN : 1 ≤ N) {P : StaircaseParams K N} (hP : P.Nonzero) : StaircaseParams K N where
  α := sigma2DAlpha P.γ P.δ P.α
  β₀ := (P.γ * P.δ) ^ (-2 : ℤ) * P.β₀
  γ := P.γ
  δ := P.δ
  a i := P.aExt (i.1 + 2)
  b := P.q ^ 2 * P.b
  c := P.c
  q := P.q
  t := P.t
  alpha_periodic l := by
    simp only [sigma2DAlpha_apply, show l + (2 * (N : ℤ) + 1) + 2 = (l + 2) + (2 * (N : ℤ) + 1) by
      ring, P.alpha_periodic (l + 2)]; ring
  c_eq := P.c_eq
  q_eq := P.q_eq
  eps_eq := P.eps_eq
  a_succ_pow i := by
    have hε := zpow_ne_zero (2 : ℤ) (eps_ne_zero hP)
    simp only [Fin.val_succ, sigma2DAlpha_apply, mul_div_mul_left _ _ hε]
    rw [show ((i.1 + 1 : ℕ) : ℤ) + 2 = ((i.1 : ℤ) + 2) + 1 by push_cast; ring, P.aExt_succ_pow hP]
    exact congrArg (· / P.α (i.1 + 2)) (congrArg P.α (by ring))
  prod_a := by simpa [add_comm _ (2 : ℤ)] using P.prod_aExt_shift 2
  b_eq := by
    have hε := eps_ne_zero hP; have hα := ((StaircaseParams.nonzero_def P).mp hP).1
    have hstep : ∀ x : ℤ, P.α (x + 1) * P.β₀ * aExtTriProd P (x + 2) =
        P.q * (P.α x * P.β₀ * aExtTriProd P (x + 1)) := fun x ↦ by
      have ha1 : P.α (x + 1) = P.α x * P.aExt (x + 1) ^ (2 * N + 1) := by
        rw [P.aExt_succ_pow hP x, mul_div_cancel₀ _ (hα x)]
      calc P.α (x + 1) * P.β₀ * aExtTriProd P (x + 2)
          = P.α x * P.β₀ * (P.aExt (x + 1) ^ (2 * N) *
              (P.aExt (x + 1) * aExtTriProd P ((x + 1) + 1))) := by
            rw [ha1, pow_succ, show x + 2 = (x + 1) + 1 by ring]; ring
        _ = P.q * (P.α x * P.β₀ * aExtTriProd P (x + 1)) := by
            rw [aExt_mul_aExtTriProd_succ P hN (x + 1), ← mul_left_comm P.q,
              aExtTriProd_eq P hN (x + 1)]; ring
    have hb0 : P.b = P.α 0 * P.β₀ * aExtTriProd P 1 := by
      rw [P.b_eq, aExtTriProd]; congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [show (1 : ℤ) + k.1 = ((k.1 + 1 : ℕ) : ℤ) by push_cast; ring, P.aExt_natCast (by omega)]
        rfl
    have he3 : (∏ k : Fin (2 * N), P.aExt ((k.succ.1 : ℤ) + 2) ^ (2 * N - k.1)) =
        aExtTriProd P 3 := Finset.prod_congr rfl fun k _ ↦ by
      congr 2; rw [Fin.val_succ]; push_cast; ring
    simp only [sigma2DAlpha_apply, zero_add, he3]
    have hz : (P.γ * P.δ) ^ (2 : ℤ) * (P.γ * P.δ) ^ (-2 : ℤ) = 1 := by
      rw [← zpow_add₀ hε]; norm_num
    have hc : (P.γ * P.δ) ^ (2 : ℤ) * P.α 2 * ((P.γ * P.δ) ^ (-2 : ℤ) * P.β₀) * aExtTriProd P 3 =
        P.α 2 * P.β₀ * aExtTriProd P 3 := by
      linear_combination (P.α 2 * P.β₀ * aExtTriProd P 3) * hz
    have hs1 := hstep 1; norm_num at hs1; have hs0 := hstep 0; norm_num at hs0
    rw [hc, hs1, hs0, ← hb0]; ring

/-- Induced action of $w$ on `StaircaseParams`. -/
def wParams {P : StaircaseParams K N} (hP : P.Nonzero) : StaircaseParams K N where
  α := w2DAlpha N P.γ P.δ P.α
  β₀ := (P.γ * P.δ) ^ (5 - 4 * (N : ℤ)) * P.β₀
  γ := P.γ⁻¹
  δ := P.δ⁻¹
  a i := (P.aExt (2 * (N : ℤ) + 1 - i.1))⁻¹
  b := P.q ^ (2 * N + 1) * P.b
  c := P.c⁻¹
  q := P.q⁻¹
  t := P.t⁻¹
  alpha_periodic l := by
    rcases (StaircaseParams.nonzero_def P).mp hP with ⟨_, hγ, hδ, _, _⟩
    exact ((paramPeriodic1D_def _ _ _ _).mp (paramPeriodic1D_invariant hγ hδ
      ((paramPeriodic1D_def N (P.γ * P.δ) P.α (fun _ ↦ 0)).mpr
        ⟨P.alpha_periodic, fun _ ↦ by simp⟩)).2.1).1 l
  c_eq := by rw [P.c_eq]
  q_eq := by rw [P.q_eq, inv_zpow]
  eps_eq := by rw [← mul_inv, P.eps_eq, inv_zpow]
  a_succ_pow i := by
    have hε := zpow_ne_zero (2 * (N : ℤ) - 4) (eps_ne_zero hP)
    simp only [Fin.val_succ, w2DAlpha_apply, inv_pow, mul_div_mul_left _ _ hε]
    rw [show 2 * (N : ℤ) + 1 - ((i.1 + 1 : ℕ) : ℤ) = (-(i.1 : ℤ) - 1 + 2 * (N : ℤ)) + 1 by
        push_cast; ring, P.aExt_succ_pow hP, inv_div]
    congr 2 <;> ring
  prod_a := by
    rw [Finset.prod_inv_distrib, inv_inj, ← P.prod_aExt_shift 1,
      ← Equiv.prod_comp Fin.revPerm (fun k : Fin (2 * N + 1) ↦ P.aExt (1 + k.1))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  b_eq := by
    have hε := eps_ne_zero hP
    have h2N := P.alpha_natCast_eq hP (2 * N) le_rfl
    rw [show ((2 * N : ℕ) : ℤ) = 2 * (N : ℤ) by push_cast; rfl] at h2N
    have hrev : (∏ k : Fin (2 * N),
          (P.aExt (2 * (N : ℤ) + 1 - k.succ.1))⁻¹ ^ (2 * N - k.1)) =
        ∏ j : Fin (2 * N), (P.a j.succ ^ (j.1 + 1))⁻¹ := by
      rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin (2 * N) ↦ (P.a j.succ ^ (j.1 + 1))⁻¹)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [inv_pow]; congr 1; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_succ]
      rw [show 2 * N - (k.1 + 1) + 1 = 2 * N - k.1 by omega,
        show 2 * (N : ℤ) + 1 - ((k.1 + 1 : ℕ) : ℤ) = ((2 * N - k.1 : ℕ) : ℤ) by omega,
        P.aExt_natCast (by omega)]
      exact congrArg (· ^ (2 * N - k.1)) (congrArg P.a (Fin.ext (by simp [Fin.val_rev]; omega)))
    simp only [w2DAlpha_apply, neg_zero, zero_add, hrev]
    have hprod_rel : (∏ i : Fin (2 * N), P.a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) *
        (∏ j : Fin (2 * N), (P.a j.succ ^ (j.1 + 1))⁻¹) =
        ∏ j : Fin (2 * N), P.a j.succ ^ (2 * N - j.1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      have haj : P.a j.succ ≠ 0 := ((StaircaseParams.nonzero_def P).mp hP).2.2.2.2 j.succ
      change P.a j.succ ^ (2 * N + 1) * (P.a j.succ ^ (j.1 + 1))⁻¹ = _
      rw [eq_comm, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ haj), ← pow_add,
        show 2 * N - j.1 + (j.1 + 1) = 2 * N + 1 by omega]
    have heps_c : (P.γ * P.δ) ^ (2 * (N : ℤ) - 4) * (P.γ * P.δ) ^ (5 - 4 * (N : ℤ)) =
        P.q ^ (2 * N + 1) := by
      rw [← zpow_add₀ hε, show (2 * (N : ℤ) - 4) + (5 - 4 * (N : ℤ)) = 1 - 2 * (N : ℤ) by ring,
        P.q_pow_eq_eps_zpow]
    calc P.q ^ (2 * N + 1) * P.b
        = ((P.γ * P.δ) ^ (2 * (N : ℤ) - 4) * (P.γ * P.δ) ^ (5 - 4 * (N : ℤ))) *
            ((P.α 0 * ∏ i : Fin (2 * N), P.a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) *
              (∏ j : Fin (2 * N), (P.a j.succ ^ (j.1 + 1))⁻¹) * P.β₀) := by
          rw [heps_c, P.b_eq, ← hprod_rel]; ring
      _ = _ := by rw [← h2N]; ring

/-- Complete induced birational actions of $\sigma$, $w$, and $\mu$ on the reduced parameters
$(a_0, \dots, a_{2N}, b, c, q)$ and ratio variables $(f_1, \dots, f_{2N})$. -/
theorem lemma_birational_si_w_mu (hN : 1 ≤ N) {P : StaircaseParams K N} (hP : P.Nonzero)
    {U1 V1 : ℤ → K} (hU1 : ∀ k, U1 k ≠ 0) :
    ((∀ i : Fin (2 * N + 1), (sigmaParams hN hP).a i = P.aExt (i.1 + 2)) ∧
      (sigmaParams hN hP).b = P.q ^ 2 * P.b ∧ (sigmaParams hN hP).c = P.c ∧
      (sigmaParams hN hP).q = P.q ∧
      ∀ j : Fin (2 * N), seqRatio (fun l ↦ U1 (l + 2)) (j.1 + 1) = seqRatio U1 (j.1 + 3)) ∧
    ((∀ i : Fin (2 * N + 1), (wParams hP).a i = (P.aExt (2 * (N : ℤ) + 1 - i.1))⁻¹) ∧
      (wParams hP).b = P.q ^ (2 * N + 1) * P.b ∧ (wParams hP).c = P.c⁻¹ ∧
      (wParams hP).q = P.q⁻¹ ∧
      ∀ j : Fin (2 * N), seqRatio (fun l ↦ (U1 (2 * (N : ℤ) + 1 - l))⁻¹) (j.1 + 1) =
        seqRatio U1 (2 * (N : ℤ) - j.1)) ∧
    ((∀ i : Fin (2 * N + 1), (muParams P).a i = P.a i) ∧
      (muParams P).b = P.b ∧ (muParams P).c = (P.γ * P.δ) / P.c ∧
      (muParams P).q = P.q ∧
      ∀ j : Fin (2 * N), seqRatio V1 (j.1 + 1) = seqRatio V1 (j.1 + 1)) := by
  refine ⟨⟨fun _ ↦ rfl, rfl, rfl, rfl, fun j ↦ ?_⟩,
    ⟨fun _ ↦ rfl, rfl, rfl, rfl, fun j ↦ ?_⟩,
    ⟨fun _ ↦ rfl, rfl, ?_, rfl, fun _ ↦ rfl⟩⟩
  · simp only [seqRatio_apply]
    exact congrArg₂ (· / ·) (congrArg U1 (by ring)) (congrArg U1 (by ring))
  · simp only [seqRatio_apply, show 2 * (N : ℤ) + 1 - ((j.1 : ℤ) + 1 - 1) =
      2 * (N : ℤ) - j.1 + 1 by ring, show 2 * (N : ℤ) + 1 - ((j.1 : ℤ) + 1 + 1) =
      2 * (N : ℤ) - j.1 - 1 by ring]
    have := hU1 (2 * (N : ℤ) - j.1 + 1); have := hU1 (2 * (N : ℤ) - j.1 - 1); field_simp
  · change P.δ = (P.γ * P.δ) / P.c
    rw [P.c_eq, mul_div_cancel_left₀ _ ((StaircaseParams.nonzero_def P).mp hP).2.1]


@[simp] theorem muParams_α (P : StaircaseParams K N) : (muParams P).α = P.α := by rfl
@[simp] theorem muParams_β₀ (P : StaircaseParams K N) : (muParams P).β₀ = P.β₀ := by rfl
@[simp] theorem muParams_γ (P : StaircaseParams K N) : (muParams P).γ = P.δ := by rfl
@[simp] theorem muParams_δ (P : StaircaseParams K N) : (muParams P).δ = P.γ := by rfl
@[simp] theorem muParams_a (P : StaircaseParams K N) : (muParams P).a = P.a := by rfl
@[simp] theorem muParams_b (P : StaircaseParams K N) : (muParams P).b = P.b := by rfl
@[simp] theorem muParams_c (P : StaircaseParams K N) : (muParams P).c = P.δ := by rfl
@[simp] theorem muParams_q (P : StaircaseParams K N) : (muParams P).q = P.q := by rfl
@[simp] theorem muParams_t (P : StaircaseParams K N) : (muParams P).t = P.t := by rfl

end BirationalActions

end Papers.arxiv_2312_16431
