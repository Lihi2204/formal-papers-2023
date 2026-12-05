module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayu Guo, Mejdi Azaiez, Chuanju Xu, "An
   efficient numerical method for the anisotropic phase field dendritic crystal growth model",
   arXiv:2310.10506, https://arxiv.org/abs/2310.10506. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yayu Guo, Mejdi Azaïez, and Chuanju Xu,
"An efficient numerical method for the anisotropic phase field dendritic crystal growth model",
arXiv:2310.10506 (v11), https://arxiv.org/abs/2310.10506.
Original paper copyright (c) 2023 Yayu Guo, Mejdi Azaïez, and Chuanju Xu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2310_10506/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# BDF Time-Stepping Operators and Relaxed SAV Algebra (`arxiv-2310.10506`)

Algebraic and analytical time-discretization core for the stabilized BDF-$k$ ($k = 1, 2, 3$) and
relaxed generalized scalar auxiliary variable (SAV) scheme of Yayu Guo, Mejdi Azaïez, and Chuanju
Xu, *"An efficient numerical method for the anisotropic phase field dendritic crystal growth
model"* (`arXiv:2310.10506v11`, Section 3.1):

- BDF-$k$ leading coefficients $\alpha_k$, step-history linear operators $A_k$, and explicit
  $k$-th order extrapolation operators $B_k$ ($k = 1, 2, 3$) on $\mathbb{Z}$-indexed trajectories
  in real vector and normed spaces, bridged directly to `LinearMultistep.bdf1`,
  `LinearMultistep.bdf2`, and `LinearMultistep.bdf3` with $O(\delta t^k)$ local truncation and
  Taylor extrapolation bounds;
- closed-form scalar auxiliary predictor $\bar{q}^{n+1}$, positivity preservation, and single-step
  monotonicity;
- SAV scaling ratios $\xi_k^{n+1} = \bar{q}^{n+1} / \bar{E}$ and polynomial factors
  $\eta_k^{n+1} = 1 - (1 - \xi_k^{n+1})^{k+1} = \xi_k^{n+1} P_k(\xi_k^{n+1})$, $(k+1)$-th order
  proximity to $1$, and uniform rational stability bounds;
- convex relaxation $q^{n+1} = \zeta^{n+1} \bar{q}^{n+1} + (1 - \zeta^{n+1}) E_{\mathrm{new}}$,
  equivalent linear constraint characterization, optimal parameter selection rule (`selectZeta`),
  and unconditional discrete energy dissipation and positivity preservation.

## Main declarations

- `Papers.arxiv_2310_10506.bdfAlpha`, `Papers.arxiv_2310_10506.bdfA`,
  `Papers.arxiv_2310_10506.bdfB`: BDF-$k$ coefficients and history / extrapolation operators on
  $\mathbb{Z} \to V$ for $k = 1, 2, 3$.
- `Papers.arxiv_2310_10506.bdf1_multistepDefect_eq`,
  `Papers.arxiv_2310_10506.bdf2_multistepDefect_eq`,
  `Papers.arxiv_2310_10506.bdf3_multistepDefect_eq`,
  `Papers.arxiv_2310_10506.norm_bdf1_truncation_le`,
  `Papers.arxiv_2310_10506.norm_bdf2_truncation_le`,
  `Papers.arxiv_2310_10506.norm_bdf3_truncation_le`: exact bridges to `LinearMultistep.bdf1`,
  `LinearMultistep.bdf2`, and `LinearMultistep.bdf3` and normed-space $O(\delta t^k)$ local
  truncation error bounds.
- `Papers.arxiv_2310_10506.bdfB_poly_exact`, `Papers.arxiv_2310_10506.norm_sub_bdfB_one_le`,
  `Papers.arxiv_2310_10506.norm_sub_bdfB_two_le`,
  `Papers.arxiv_2310_10506.norm_sub_bdfB_three_le`: polynomial exactness of degree $< k$ and
  normed-space $O(\delta t^k)$ Taylor extrapolation error bounds for `bdfB`.
- `Papers.arxiv_2310_10506.predictorBarQ`, `Papers.arxiv_2310_10506.predictor_eq_iff_barQ`,
  `Papers.arxiv_2310_10506.predictorBarQ_nonneg`, `Papers.arxiv_2310_10506.predictorBarQ_pos`,
  `Papers.arxiv_2310_10506.predictorBarQ_le`: auxiliary predictor closed form, equivalence,
  positivity, and monotonicity.
- `Papers.arxiv_2310_10506.savXi`, `Papers.arxiv_2310_10506.savEta`,
  `Papers.arxiv_2310_10506.savEtaPoly`, `Papers.arxiv_2310_10506.savPolyBound`,
  `Papers.arxiv_2310_10506.savEta_eq_mul_savEtaPoly`,
  `Papers.arxiv_2310_10506.abs_one_sub_savEta`,
  `Papers.arxiv_2310_10506.savEta_two_pos_of_pos`,
  `Papers.arxiv_2310_10506.abs_savEtaPoly_le`, `Papers.arxiv_2310_10506.abs_savXi_le_div`,
  `Papers.arxiv_2310_10506.abs_savXi_le`, `Papers.arxiv_2310_10506.abs_savEta_savXi_le`,
  `Papers.arxiv_2310_10506.savEta_savXi_sq_mul_le_div_four`,
  `Papers.arxiv_2310_10506.savEta_savXi_sq_mul_le`: SAV scaling factors, polynomial factorization,
  and uniform rational stability bounds.
- `Papers.arxiv_2310_10506.relaxedQ`, `Papers.arxiv_2310_10506.relaxedQ_sub_div_le_iff_opt3`,
  `Papers.arxiv_2310_10506.selectZeta`, `Papers.arxiv_2310_10506.selectZeta_of_le`,
  `Papers.arxiv_2310_10506.selectZeta_of_lt_of_nonneg`,
  `Papers.arxiv_2310_10506.selectZeta_of_lt_of_neg`,
  `Papers.arxiv_2310_10506.selectZeta_mem_Icc`,
  `Papers.arxiv_2310_10506.relaxedQ_selectZeta_satisfies`,
  `Papers.arxiv_2310_10506.selectZeta_le_of_satisfies`,
  `Papers.arxiv_2310_10506.abs_relaxedQ_selectZeta_sub_le`,
  `Papers.arxiv_2310_10506.relaxedQ_le_of_predictor`,
  `Papers.arxiv_2310_10506.relaxedQ_nonneg_of_predictor`,
  `Papers.arxiv_2310_10506.relaxedQ_pos_of_predictor`: relaxation step, parameter selection rule,
  optimality, and discrete dissipation and positivity.

## Source correspondence

- `v11.tex`, Section 3.1 (lines 339–560):
  - `\label{2.4}`, `\label{2.4b}` (lines 350–375): `bdfAlpha`, `bdfA`, `bdfB`,
    `bdf1_multistepDefect_eq`, `bdf2_multistepDefect_eq`, `bdf3_multistepDefect_eq`,
    `norm_bdf1_truncation_le`, `norm_bdf2_truncation_le`, `norm_bdf3_truncation_le`,
    `bdfB_poly_exact`, `norm_sub_bdfB_one_le`, `norm_sub_bdfB_two_le`, `norm_sub_bdfB_three_le`.
  - `\label{2.4c}`, `\label{2.12}` (lines 355, 405–417): `predictorBarQ`,
    `predictor_eq_iff_barQ`, `predictorBarQ_nonneg`, `predictorBarQ_pos`, `predictorBarQ_le`,
    `abs_one_sub_savEta`.
  - `\label{2.4d}`, `\label{2.14}` (lines 377–383,
    489–516): `savXi`, `savEta`, `savEtaPoly`, `savPolyBound`, `savEta_eq_mul_savEtaPoly`,
    `savEta_two_pos_of_pos`, `abs_savEtaPoly_le`, `abs_savXi_le_div`, `abs_savXi_le`,
    `abs_savEta_savXi_le`, `savEta_savXi_sq_mul_le_div_four`, `savEta_savXi_sq_mul_le`.
  - `\label{2.5}`, `\label{2.9}`
    (lines 385–392, 434–487, 535–548): `relaxedQ`, `relaxedQ_sub_div_le_iff_opt3`, `selectZeta`,
    `selectZeta_of_le`, `selectZeta_of_lt_of_nonneg`, `selectZeta_of_lt_of_neg`,
    `selectZeta_mem_Icc`, `relaxedQ_selectZeta_satisfies`, `selectZeta_le_of_satisfies`,
    `abs_relaxedQ_selectZeta_sub_le`, `relaxedQ_selectZeta_of_le`,
    `relaxedQ_selectZeta_of_lt_of_nonneg`, `selectZeta_pos_of_lt_of_neg`,
    `relaxedQ_le_of_predictor`, `relaxedQ_nonneg_of_predictor`, `relaxedQ_pos_of_predictor`,
    `antitone_of_step_dissipation`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2310_10506

/-! ### BDF-$k$ Coefficients, History Operators, and Extrapolation Operators -/

/-- Leading coefficient $\alpha_k$ of the $k$-step Backward Differentiation Formula for
$k = 1, 2, 3$ ($\alpha_1 = 1$, $\alpha_2 = 3/2$, $\alpha_3 = 11/6$, defaulting to $1$ outside
$\{1, 2, 3\}$). -/
noncomputable def bdfAlpha : ℕ → ℝ | 1 => 1 | 2 => 3 / 2 | 3 => 11 / 6 | _ => 1
lemma bdfAlpha_def (k : ℕ) : bdfAlpha k = match k with
  | 1 => 1 | 2 => 3 / 2 | 3 => 11 / 6 | _ => 1 := rfl
@[simp, grind =] lemma bdfAlpha_one : bdfAlpha 1 = 1 := rfl
@[simp, grind =] lemma bdfAlpha_two : bdfAlpha 2 = 3 / 2 := rfl
@[simp, grind =] lemma bdfAlpha_three : bdfAlpha 3 = 11 / 6 := rfl

/-- Every `bdfAlpha k` is bounded below by $1$. -/
theorem one_le_bdfAlpha (k : ℕ) : 1 ≤ bdfAlpha k := by
  match k with | 0 | 1 | _ + 4 => norm_num [bdfAlpha] | 2 | 3 => norm_num [bdfAlpha]

/-- Every `bdfAlpha k` is strictly positive. -/
theorem bdfAlpha_pos (k : ℕ) : 0 < bdfAlpha k := lt_of_lt_of_le zero_lt_one (one_le_bdfAlpha k)

/-- Historical state combination $A_k(\varphi^n)$ of the $k$-step Backward Differentiation Formula
on a $\mathbb{Z}$-indexed trajectory $\varphi : \mathbb{Z} \to V$ for $k = 1, 2, 3$ (defaulting to
$\varphi^n$ outside $\{1, 2, 3\}$). -/
noncomputable def bdfA (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : ℤ → V) (n : ℤ) : V := match k with
  | 1 => φ n | 2 => (2 : ℝ) • φ n - (1 / 2 : ℝ) • φ (n - 1)
  | 3 => (3 : ℝ) • φ n - (3 / 2 : ℝ) • φ (n - 1) + (1 / 3 : ℝ) • φ (n - 2) | _ => φ n

/-- Explicit $k$-th order extrapolation operator $B_k(\varphi^n)$ on a $\mathbb{Z}$-indexed
trajectory $\varphi : \mathbb{Z} \to V$ for $k = 1, 2, 3$ (defaulting to $\varphi^n$ outside
$\{1, 2, 3\}$). -/
noncomputable def bdfB (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : ℤ → V) (n : ℤ) : V := match k with
  | 1 => φ n | 2 => (2 : ℝ) • φ n - φ (n - 1)
  | 3 => (3 : ℝ) • φ n - (3 : ℝ) • φ (n - 1) + φ (n - 2) | _ => φ n

section BDFModule
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma bdfA_def (k : ℕ) (φ : ℤ → V) (n : ℤ) : bdfA k φ n = match k with
  | 1 => φ n | 2 => (2 : ℝ) • φ n - (1 / 2 : ℝ) • φ (n - 1)
  | 3 => (3 : ℝ) • φ n - (3 / 2 : ℝ) • φ (n - 1) + (1 / 3 : ℝ) • φ (n - 2) | _ => φ n := rfl
lemma bdfB_def (k : ℕ) (φ : ℤ → V) (n : ℤ) : bdfB k φ n = match k with
  | 1 => φ n | 2 => (2 : ℝ) • φ n - φ (n - 1)
  | 3 => (3 : ℝ) • φ n - (3 : ℝ) • φ (n - 1) + φ (n - 2) | _ => φ n := rfl

@[simp, grind =] lemma bdfA_one (φ : ℤ → V) (n : ℤ) : bdfA 1 φ n = φ n := rfl
@[simp, grind =] lemma bdfA_two (φ : ℤ → V) (n : ℤ) :
    bdfA 2 φ n = (2 : ℝ) • φ n - (1 / 2 : ℝ) • φ (n - 1) := rfl
@[simp, grind =] lemma bdfA_three (φ : ℤ → V) (n : ℤ) :
    bdfA 3 φ n = (3 : ℝ) • φ n - (3 / 2 : ℝ) • φ (n - 1) + (1 / 3 : ℝ) • φ (n - 2) := rfl
@[simp, grind =] lemma bdfB_one (φ : ℤ → V) (n : ℤ) : bdfB 1 φ n = φ n := rfl
@[simp, grind =] lemma bdfB_two (φ : ℤ → V) (n : ℤ) :
    bdfB 2 φ n = (2 : ℝ) • φ n - φ (n - 1) := rfl
@[simp, grind =] lemma bdfB_three (φ : ℤ → V) (n : ℤ) :
    bdfB 3 φ n = (3 : ℝ) • φ n - (3 : ℝ) • φ (n - 1) + φ (n - 2) := rfl
@[simp, grind =] lemma bdfA_zero (k : ℕ) (n : ℤ) : bdfA k (0 : ℤ → V) n = 0 := by
  match k with | 0 | 1 | _ + 4 => simp [bdfA] | 2 => simp [bdfA] | 3 => simp [bdfA]
@[simp, grind =] lemma bdfB_zero (k : ℕ) (n : ℤ) : bdfB k (0 : ℤ → V) n = 0 := by
  match k with | 0 | 1 | _ + 4 => simp [bdfB] | 2 => simp [bdfB] | 3 => simp [bdfB]

lemma bdfA_add (k : ℕ) (φ ψ : ℤ → V) (n : ℤ) : bdfA k (φ + ψ) n = bdfA k φ n + bdfA k ψ n := by
  match k with
  | 0 | 1 | _ + 4 => rfl
  | 2 => simp only [bdfA, Pi.add_apply, smul_add]; abel
  | 3 => simp only [bdfA, Pi.add_apply, smul_add]; abel
lemma bdfA_smul (k : ℕ) (c : ℝ) (φ : ℤ → V) (n : ℤ) : bdfA k (c • φ) n = c • bdfA k φ n := by
  match k with
  | 0 | 1 | _ + 4 => rfl
  | 2 => simp only [bdfA, Pi.smul_apply, smul_sub, smul_comm _ c]
  | 3 => simp only [bdfA, Pi.smul_apply, smul_add, smul_sub, smul_comm _ c]
lemma bdfA_sub (k : ℕ) (φ ψ : ℤ → V) (n : ℤ) : bdfA k (φ - ψ) n = bdfA k φ n - bdfA k ψ n := by
  rw [sub_eq_add_neg, bdfA_add, ← neg_one_smul ℝ ψ, bdfA_smul, neg_one_smul, ← sub_eq_add_neg]
lemma bdfB_add (k : ℕ) (φ ψ : ℤ → V) (n : ℤ) : bdfB k (φ + ψ) n = bdfB k φ n + bdfB k ψ n := by
  match k with
  | 0 | 1 | _ + 4 => rfl
  | 2 => simp only [bdfB, Pi.add_apply, smul_add]; abel
  | 3 => simp only [bdfB, Pi.add_apply, smul_add]; abel
lemma bdfB_smul (k : ℕ) (c : ℝ) (φ : ℤ → V) (n : ℤ) : bdfB k (c • φ) n = c • bdfB k φ n := by
  match k with
  | 0 | 1 | _ + 4 => rfl
  | 2 => simp only [bdfB, Pi.smul_apply, smul_sub, smul_comm _ c]
  | 3 => simp only [bdfB, Pi.smul_apply, smul_add, smul_sub, smul_comm _ c]
lemma bdfB_sub (k : ℕ) (φ ψ : ℤ → V) (n : ℤ) : bdfB k (φ - ψ) n = bdfB k φ n - bdfB k ψ n := by
  rw [sub_eq_add_neg, bdfB_add, ← neg_one_smul ℝ ψ, bdfB_smul, neg_one_smul, ← sub_eq_add_neg]
lemma map_bdfA {W F : Type*} [AddCommGroup W] [Module ℝ W]
    [FunLike F V W] [LinearMapClass F ℝ V W] (f : F) (k : ℕ) (φ : ℤ → V) (n : ℤ) :
    f (bdfA k φ n) = bdfA k (f ∘ φ) n := by
  match k with
  | 0 | 1 | _ + 4 => rfl
  | 2 => simp only [bdfA, Function.comp_apply, map_sub, map_smul]
  | 3 => simp only [bdfA, Function.comp_apply, map_add, map_sub, map_smul]
lemma map_bdfB {W F : Type*} [AddCommGroup W] [Module ℝ W]
    [FunLike F V W] [LinearMapClass F ℝ V W] (f : F) (k : ℕ) (φ : ℤ → V) (n : ℤ) :
    f (bdfB k φ n) = bdfB k (f ∘ φ) n := by
  match k with
  | 0 | 1 | _ + 4 => rfl
  | 2 => simp only [bdfB, Function.comp_apply, map_sub, map_smul]
  | 3 => simp only [bdfB, Function.comp_apply, map_add, map_sub, map_smul]

/-- Constant-sequence identity $A_k(v) = \alpha_k v$. -/
@[simp] theorem bdfA_const (k : ℕ) (v : V) (n : ℤ) : bdfA k (fun _ ↦ v) n = bdfAlpha k • v := by
  match k with
  | 0 | 1 | _ + 4 => simp [bdfA, bdfAlpha]
  | 2 => rw [bdfA_two, bdfAlpha_two, ← sub_smul]; norm_num
  | 3 => rw [bdfA_three, bdfAlpha_three, ← sub_smul, ← add_smul]; norm_num

/-- Constant-sequence exactness $B_k(v) = v$. -/
@[simp] theorem bdfB_const (k : ℕ) (v : V) (n : ℤ) : bdfB k (fun _ ↦ v) n = v := by
  match k with
  | 0 | 1 | _ + 4 => rfl
  | 2 => rw [bdfB_two, two_smul, add_sub_cancel_right]
  | 3 => rw [bdfB_three, sub_self, zero_add]

/-! ### Bridges to `LinearMultistep.bdf1`, `bdf2`, and `bdf3` -/

/-- Exact identity identifying the BDF-$1$ residual with `LinearMultistep.bdf1.multistepDefect`. -/
theorem bdf1_multistepDefect_eq (y y' : ℝ → V) (t δt : ℝ) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    (bdfAlpha 1 • Y 1 - bdfA 1 Y 0) - δt • y' (t + δt) =
      LinearMultistep.bdf1.multistepDefect y y' t δt := by
  intro Y
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_two,
    show LinearMultistep.bdf1.alpha 0 = -1 from rfl, show LinearMultistep.bdf1.alpha 1 = 1 from rfl,
    show LinearMultistep.bdf1.beta 0 = 0 from rfl, show LinearMultistep.bdf1.beta 1 = 1 from rfl]
  dsimp [Y]
  simp only [Int.cast_one, Int.cast_zero, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
    mul_zero, mul_one, zero_smul, one_smul, neg_one_smul, sub_zero]; abel

/-- Exact identity identifying the unnormalized BDF-$2$ residual with
$\frac{3}{2}\,\mathrm{bdf2}.\mathrm{multistepDefect}$. -/
theorem bdf2_multistepDefect_eq (y y' : ℝ → V) (t δt : ℝ) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    (bdfAlpha 2 • Y 2 - bdfA 2 Y 1) - δt • y' (t + 2 * δt) =
      (3 / 2 : ℝ) • LinearMultistep.bdf2.multistepDefect y y' t δt := by
  intro Y
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_three,
    show LinearMultistep.bdf2.alpha 0 = 1 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 1 = -4 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 2 = 1 from rfl, show LinearMultistep.bdf2.beta 0 = 0 from rfl,
    show LinearMultistep.bdf2.beta 1 = 0 from rfl,
    show LinearMultistep.bdf2.beta 2 = 2 / 3 from rfl]; dsimp [Y]
  simp only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, Nat.cast_zero, Nat.cast_one, zero_mul,
    one_mul, add_zero, mul_zero, zero_smul, sub_zero, smul_add, smul_sub, smul_smul]
  rw [show (3 / 2 * (1 / 3) : ℝ) = 1 / 2 by norm_num,
    show (3 / 2 * (-4 / 3) : ℝ) = -2 by norm_num, show (3 / 2 * 1 : ℝ) = 3 / 2 by norm_num,
    show (3 / 2 * (δt * (2 / 3)) : ℝ) = δt by ring, neg_smul]; abel

/-- Exact identity identifying the unnormalized BDF-$3$ residual with
$\frac{11}{6}\,\mathrm{bdf3}.\mathrm{multistepDefect}$. -/
theorem bdf3_multistepDefect_eq (y y' : ℝ → V) (t δt : ℝ) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    (bdfAlpha 3 • Y 3 - bdfA 3 Y 2) - δt • y' (t + 3 * δt) =
      (11 / 6 : ℝ) • LinearMultistep.bdf3.multistepDefect y y' t δt := by
  intro Y
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_four,
    show LinearMultistep.bdf3.alpha 0 = -2 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 1 = 9 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 2 = -18 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 3 = 1 from rfl,
    show LinearMultistep.bdf3.beta 0 = 0 from rfl, show LinearMultistep.bdf3.beta 1 = 0 from rfl,
    show LinearMultistep.bdf3.beta 2 = 0 from rfl,
    show LinearMultistep.bdf3.beta 3 = 6 / 11 from rfl]; dsimp [Y]
  simp only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, Nat.cast_zero, Nat.cast_one, zero_mul,
    one_mul, add_zero, mul_zero, zero_smul, sub_zero, smul_add, smul_sub, smul_smul]
  rw [show (11 / 6 * (-2 / 11) : ℝ) = -(1 / 3) by norm_num,
    show (11 / 6 * (9 / 11) : ℝ) = 3 / 2 by norm_num,
    show (11 / 6 * (-18 / 11) : ℝ) = -3 by norm_num, show (11 / 6 * 1 : ℝ) = 11 / 6 by norm_num,
    show (11 / 6 * (δt * (6 / 11)) : ℝ) = δt by ring, neg_smul, neg_smul]; abel

end BDFModule

/-! ### Polynomial Exactness of `bdfB` and Normed-Space Local Truncation / Extrapolation Bounds -/

/-- Explicit extrapolation `bdfB k` ($k \in \{1, 2, 3\}$) is exact on every real polynomial $P$ of
degree strictly less than $k$: evaluating $B_k$ on $m \mapsto P(t_0 + m\,\delta t)$ at step $n$
recovers $P(t_0 + (n + 1)\,\delta t)$. -/
theorem bdfB_poly_exact {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {P : ℝ[X]}
    (hdeg : P.degree < k) (t₀ δt : ℝ) (n : ℤ) :
    bdfB k (fun m : ℤ ↦ P.eval (t₀ + (m : ℝ) * δt)) n =
      P.eval (t₀ + ((n + 1 : ℤ) : ℝ) * δt) := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  have hnat : P.natDegree < k := by
    rw [Polynomial.degree_eq_natDegree hP0] at hdeg; exact_mod_cast hdeg
  interval_cases k
  · rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)]; simp
  · have hexp : ∀ τ, P.eval τ = P.coeff 0 + P.coeff 1 * τ := fun τ ↦ by
      simpa [Finset.sum_range_succ] using Polynomial.eval_eq_sum_range' hnat τ
    simp only [bdfB_two, hexp, smul_eq_mul]; push_cast; ring
  · have hexp : ∀ τ, P.eval τ = P.coeff 0 + P.coeff 1 * τ + P.coeff 2 * τ ^ 2 := fun τ ↦ by
      simpa [Finset.sum_range_succ, add_assoc] using Polynomial.eval_eq_sum_range' hnat τ
    simp only [bdfB_three, hexp, smul_eq_mul]; push_cast; ring

section BDFNormedBounds
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma norm_le_of_forall_dual_le {v : V} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ℓ : V →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 → |ℓ v| ≤ B) : ‖v‖ ≤ B := by
  by_cases hv : v = 0
  · simp [hv, hB]
  · obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
    simpa [hℓ_eq, abs_of_nonneg (norm_nonneg v)] using h ℓ hℓ_norm.le

private lemma clm_iteratedDeriv_comp (ℓ : V →L[ℝ] ℝ) {y : ℝ → V} {n i : ℕ}
    (hy : ContDiff ℝ (n : ℕ) y) (hi : i ≤ n) (s : ℝ) :
    iteratedDeriv i (ℓ ∘ y) s = ℓ (iteratedDeriv i y s) := by
  have hi' : (i : WithTop ℕ∞) ≤ (n : ℕ) := by exact_mod_cast hi
  rw [iteratedDeriv, ℓ.iteratedFDeriv_comp_left hy.contDiffAt hi']; rfl

private lemma clm_deriv_comp (ℓ : V →L[ℝ] ℝ) {y : ℝ → V} {n : ℕ} (hn : 1 ≤ n)
    (hy : ContDiff ℝ (n : ℕ) y) : deriv (ℓ ∘ y) = ℓ ∘ deriv y := by
  ext s; simpa only [iteratedDeriv_one, Function.comp_apply] using clm_iteratedDeriv_comp ℓ hy hn s

private lemma clm_map_multistepDefect {k : ℕ} (M : LinearMultistep k) (ℓ : V →L[ℝ] ℝ)
    (y y' : ℝ → V) (t h : ℝ) :
    ℓ (M.multistepDefect y y' t h) = M.multistepDefect (ℓ ∘ y) (ℓ ∘ y') t h := by
  simp only [LinearMultistep.multistepDefect_apply, map_sum, map_sub, map_smul, Function.comp_apply]

private lemma norm_multistepDefect_le_normed {k : ℕ} (M : LinearMultistep k) {p : ℕ}
    (hp : 1 ≤ p) (hcons : M.IsConsistentOfOrder p) {y : ℝ → V} (hy : ContDiff ℝ (p + 1 : ℕ) y)
    {t δt M_bound : ℝ} (hδt : 0 ≤ δt)
    (hy_bound : ∀ s ∈ Set.Icc t (t + (k : ℝ) * δt), ‖iteratedDeriv (p + 1) y s‖ ≤ M_bound) :
    ‖M.multistepDefect y (deriv y) t δt‖ ≤ M_bound * δt ^ (p + 1) *
      ∑ j : Fin (k + 1),
        ((((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) * |M.alpha j| +
          (((j : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |M.beta j|) := by
  have hM0 : 0 ≤ M_bound :=
    (norm_nonneg _).trans (hy_bound t ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩)
  have hC0 : 0 ≤ ∑ j : Fin (k + 1),
      ((((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) * |M.alpha j| +
        (((j : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |M.beta j|) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine norm_le_of_forall_dual_le (by positivity) fun ℓ hℓ ↦ ?_
  rw [clm_map_multistepDefect, ← clm_deriv_comp ℓ (by omega) hy, ← Real.norm_eq_abs]
  refine LinearMultistep.norm_multistepDefect_le_of_isConsistentOfOrder M hp hcons
    (ℓ.contDiff.comp hy) hδt fun s hs ↦ ?_
  rw [clm_iteratedDeriv_comp ℓ hy le_rfl s]
  exact (ℓ.le_opNorm _).trans
    ((mul_le_mul hℓ (hy_bound s hs) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma norm_inv_smul_sub_le {u v : V} {δt C : ℝ} (hδt : 0 < δt) {k : ℕ}
    (hdef : ‖u - δt • v‖ ≤ C * δt ^ (k + 1)) :
    ‖δt⁻¹ • u - v‖ ≤ C * δt ^ k := by
  have heq : δt⁻¹ • u - v = δt⁻¹ • (u - δt • v) := by
    calc δt⁻¹ • u - v = δt⁻¹ • u - δt⁻¹ • (δt • v) := by
          rw [smul_smul, inv_mul_cancel₀ hδt.ne', one_smul]
      _ = δt⁻¹ • (u - δt • v) := (smul_sub _ _ _).symm
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδt)]
  calc δt⁻¹ * ‖u - δt • v‖
      ≤ δt⁻¹ * (C * δt ^ (k + 1)) := mul_le_mul_of_nonneg_left hdef (inv_nonneg.mpr hδt.le)
    _ = C * δt ^ k := by rw [pow_succ]; field_simp [hδt.ne']

/-- BDF-$1$ unscaled defect bound ($O(\delta t^2)$) on a normed space $V$, proved from
`LinearMultistep.isConsistentOfOrder_bdf1`. -/
theorem norm_bdf1_defect_le {y : ℝ → V} (hy : ContDiff ℝ (2 : ℕ) y) {t δt M_bound : ℝ}
    (hδt : 0 ≤ δt)
    (hy_bound : ∀ s ∈ Set.Icc t (t + δt), ‖iteratedDeriv 2 y s‖ ≤ M_bound) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖(bdfAlpha 1 • Y 1 - bdfA 1 Y 0) - δt • deriv y (t + δt)‖ ≤
      (3 / 2 : ℝ) * M_bound * δt ^ 2 := by
  have heq := bdf1_multistepDefect_eq y (deriv y) t δt; dsimp only at heq ⊢; rw [heq]
  have hb := norm_multistepDefect_le_normed LinearMultistep.bdf1 le_rfl
    LinearMultistep.isConsistentOfOrder_bdf1 hy hδt
    (by simpa only [Nat.cast_one, one_mul] using hy_bound)
  rw [Fin.sum_univ_two, show LinearMultistep.bdf1.alpha 0 = -1 from rfl,
    show LinearMultistep.bdf1.alpha 1 = 1 from rfl, show LinearMultistep.bdf1.beta 0 = 0 from rfl,
    show LinearMultistep.bdf1.beta 1 = 1 from rfl] at hb
  refine hb.trans_eq ?_
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.factorial]; norm_num; ring

/-- BDF-$1$ divided-difference local truncation error bound ($O(\delta t)$) on a normed space
$V$. -/
theorem norm_bdf1_truncation_le {y : ℝ → V} (hy : ContDiff ℝ (2 : ℕ) y) {t δt M_bound : ℝ}
    (hδt : 0 < δt) (hy_bound : ∀ s ∈ Set.Icc t (t + δt), ‖iteratedDeriv 2 y s‖ ≤ M_bound) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖δt⁻¹ • (bdfAlpha 1 • Y 1 - bdfA 1 Y 0) - deriv y (t + δt)‖ ≤
      (3 / 2 : ℝ) * M_bound * δt := by
  intro Y
  simpa only [pow_one] using
    norm_inv_smul_sub_le (k := 1) hδt (norm_bdf1_defect_le hy hδt.le hy_bound)

/-- BDF-$2$ unscaled defect bound ($O(\delta t^3)$) on a normed space $V$, proved from
`LinearMultistep.isConsistentOfOrder_bdf2`. -/
theorem norm_bdf2_defect_le {y : ℝ → V} (hy : ContDiff ℝ (3 : ℕ) y) {t δt M_bound : ℝ}
    (hδt : 0 ≤ δt) (hy_bound : ∀ s ∈ Set.Icc t (t + 2 * δt), ‖iteratedDeriv 3 y s‖ ≤ M_bound) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖(bdfAlpha 2 • Y 2 - bdfA 2 Y 1) - δt • deriv y (t + 2 * δt)‖ ≤
      (13 / 3 : ℝ) * M_bound * δt ^ 3 := by
  have heq := bdf2_multistepDefect_eq y (deriv y) t δt; dsimp only at heq ⊢
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hb := norm_multistepDefect_le_normed LinearMultistep.bdf2 (by decide)
    LinearMultistep.isConsistentOfOrder_bdf2 hy hδt
    (by simpa only [Nat.cast_ofNat] using hy_bound)
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [Fin.sum_univ_three, show LinearMultistep.bdf2.alpha 0 = 1 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 1 = -4 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 2 = 1 from rfl, show LinearMultistep.bdf2.beta 0 = 0 from rfl,
    show LinearMultistep.bdf2.beta 1 = 0 from rfl,
    show LinearMultistep.bdf2.beta 2 = 2 / 3 from rfl] at hb
  refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq ?_
  simp only [Fin.val_zero, Fin.val_one, h2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Nat.factorial]; norm_num; ring

/-- BDF-$2$ divided-difference local truncation error bound ($O(\delta t^2)$) on a normed space
$V$. -/
theorem norm_bdf2_truncation_le {y : ℝ → V} (hy : ContDiff ℝ (3 : ℕ) y) {t δt M_bound : ℝ}
    (hδt : 0 < δt) (hy_bound : ∀ s ∈ Set.Icc t (t + 2 * δt), ‖iteratedDeriv 3 y s‖ ≤ M_bound) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖δt⁻¹ • (bdfAlpha 2 • Y 2 - bdfA 2 Y 1) - deriv y (t + 2 * δt)‖ ≤
      (13 / 3 : ℝ) * M_bound * δt ^ 2 := by
  exact norm_inv_smul_sub_le (k := 2) hδt (norm_bdf2_defect_le hy hδt.le hy_bound)

/-- BDF-$3$ unscaled defect bound ($O(\delta t^4)$) on a normed space $V$, proved from
`LinearMultistep.isConsistentOfOrder_bdf3`. -/
theorem norm_bdf3_defect_le {y : ℝ → V} (hy : ContDiff ℝ (4 : ℕ) y) {t δt M_bound : ℝ}
    (hδt : 0 ≤ δt) (hy_bound : ∀ s ∈ Set.Icc t (t + 3 * δt), ‖iteratedDeriv 4 y s‖ ≤ M_bound) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖(bdfAlpha 3 • Y 3 - bdfA 3 Y 2) - δt • deriv y (t + 3 * δt)‖ ≤
      (51 / 4 : ℝ) * M_bound * δt ^ 4 := by
  have heq := bdf3_multistepDefect_eq y (deriv y) t δt; dsimp only at heq ⊢
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hb := norm_multistepDefect_le_normed LinearMultistep.bdf3 (by decide)
    LinearMultistep.isConsistentOfOrder_bdf3 hy hδt
    (by simpa only [Nat.cast_ofNat] using hy_bound)
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Fin.sum_univ_four, show LinearMultistep.bdf3.alpha 0 = -2 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 1 = 9 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 2 = -18 / 11 from rfl,
    show LinearMultistep.bdf3.alpha 3 = 1 from rfl,
    show LinearMultistep.bdf3.beta 0 = 0 from rfl, show LinearMultistep.bdf3.beta 1 = 0 from rfl,
    show LinearMultistep.bdf3.beta 2 = 0 from rfl,
    show LinearMultistep.bdf3.beta 3 = 6 / 11 from rfl] at hb
  refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq ?_
  simp only [Fin.val_zero, Fin.val_one, h2, h3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Nat.factorial]; norm_num; ring

/-- BDF-$3$ divided-difference local truncation error bound ($O(\delta t^3)$) on a normed space
$V$. -/
theorem norm_bdf3_truncation_le {y : ℝ → V} (hy : ContDiff ℝ (4 : ℕ) y) {t δt M_bound : ℝ}
    (hδt : 0 < δt)
    (hy_bound : ∀ s ∈ Set.Icc t (t + 3 * δt), ‖iteratedDeriv 4 y s‖ ≤ M_bound) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖δt⁻¹ • (bdfAlpha 3 • Y 3 - bdfA 3 Y 2) - deriv y (t + 3 * δt)‖ ≤
      (51 / 4 : ℝ) * M_bound * δt ^ 3 := by
  exact norm_inv_smul_sub_le (k := 3) hδt (norm_bdf3_defect_le hy hδt.le hy_bound)

private lemma exists_taylor_rem (g : ℝ → ℝ) (n : ℕ) (t x B : ℝ) (htx : t ≤ x)
    (hg : ContDiff ℝ (n + 1 : ℕ) g)
    (hg_bd : ∀ s ∈ Set.Icc t x, |iteratedDeriv (n + 1) g s| ≤ B) :
    ∃ R : ℝ, g x =
        (∑ q ∈ Finset.range (n + 1), ((x - t) ^ q / (q.factorial : ℝ)) * iteratedDeriv q g t) + R ∧
      |R| ≤ B * (x - t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  refine ⟨∫ s in t..x, ((x - s) ^ n / (n.factorial : ℝ)) * iteratedDeriv (n + 1) g s, ?_, ?_⟩
  · rcases eq_or_ne t x with rfl | hne
    · simp [Finset.sum_range_succ']
    have hu : UniqueDiffOn ℝ (Set.uIcc t x) := uniqueDiffOn_uIcc hne
    have hrem := taylor_integral_remainder (x₀ := t) (x := x) (n := n) hg.contDiffOn
    have hpoly : taylorWithinEval g n (Set.uIcc t x) t x =
        ∑ q ∈ Finset.range (n + 1), ((x - t) ^ q / (q.factorial : ℝ)) * iteratedDeriv q g t := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_le : (q : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans (Nat.le_succ n)
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le hq_le) Set.left_mem_uIcc,
        smul_eq_mul, inv_mul_eq_div]
    rw [hpoly, intervalIntegral.integral_congr fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hg.contDiffAt hs, smul_eq_mul]] at hrem
    exact eq_add_of_sub_eq' hrem
  · have hint : IntervalIntegrable (fun s ↦ ((x - s) ^ n / (n.factorial : ℝ)) * B)
        MeasureTheory.volume t x := Continuous.intervalIntegrable (by fun_prop) t x
    have hdom : ∀ s ∈ Set.Ioc t x, ‖((x - s) ^ n / (n.factorial : ℝ)) *
        iteratedDeriv (n + 1) g s‖ ≤ ((x - s) ^ n / (n.factorial : ℝ)) * B := fun s hs ↦ by
      have hs0 : 0 ≤ x - s := sub_nonneg.mpr hs.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hg_bd s (Set.Ioc_subset_Icc_self hs)) (by positivity)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le htx (Filter.Eventually.of_forall hdom)
      hint
    have hint_pow : ∫ s in t..x, (x - s) ^ n / (n.factorial : ℝ) =
        (x - t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) x,
        sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div,
        Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, hint_pow] at h1
    exact h1.trans_eq (by ring)

private lemma norm_sub_bdfB_of_scalar (k : ℕ) (n : ℤ) {y : ℝ → V} (hy : ContDiff ℝ (k : ℕ) y)
    {t δt M_bound C : ℝ} (hδt : 0 ≤ δt) (hC : 0 ≤ C)
    (hy_bound : ∀ s ∈ Set.Icc t (t + (k : ℝ) * δt), ‖iteratedDeriv k y s‖ ≤ M_bound)
    (hscalar : ∀ g : ℝ → ℝ, ContDiff ℝ (k : ℕ) g →
      (∀ s ∈ Set.Icc t (t + (k : ℝ) * δt), |iteratedDeriv k g s| ≤ M_bound) →
      |g (t + ((n + 1 : ℤ) : ℝ) * δt) - bdfB k (fun m ↦ g (t + (m : ℝ) * δt)) n| ≤
        C * M_bound * δt ^ k) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖Y (n + 1) - bdfB k Y n‖ ≤ C * M_bound * δt ^ k := by
  intro Y
  have hM0 : 0 ≤ M_bound :=
    (norm_nonneg _).trans (hy_bound t ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩)
  refine norm_le_of_forall_dual_le (by positivity) fun ℓ hℓ ↦ ?_
  rw [map_sub, map_bdfB]
  refine hscalar (ℓ ∘ y) (ℓ.contDiff.comp hy) fun s hs ↦ ?_
  rw [clm_iteratedDeriv_comp ℓ hy le_rfl s, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm _).trans
    ((mul_le_mul hℓ (hy_bound s hs) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- First-order Taylor extrapolation error bound ($O(\delta t)$) for `bdfB 1` on a normed space
$V$. -/
theorem norm_sub_bdfB_one_le {y : ℝ → V} (hy : ContDiff ℝ (1 : ℕ) y) {t δt M_bound : ℝ}
    (hδt : 0 ≤ δt)
    (hy_bound : ∀ s ∈ Set.Icc t (t + δt), ‖iteratedDeriv 1 y s‖ ≤ M_bound) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖Y 1 - bdfB 1 Y 0‖ ≤ M_bound * δt := by
  intro Y
  simpa only [zero_add, one_mul, pow_one] using
    norm_sub_bdfB_of_scalar 1 0 hy (C := 1) hδt zero_le_one
    (by simpa only [Nat.cast_one, one_mul] using hy_bound) fun g hg hg_bd ↦ by
      obtain ⟨R1, ht1, hR1⟩ := exists_taylor_rem g 0 t (t + δt) M_bound (by linarith) hg
        (by simpa only [Nat.cast_one, one_mul] using hg_bd)
      simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul, iteratedDeriv_zero] at ht1
      simp only [bdfB_one, zero_add, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero,
        pow_one]
      rw [show g (t + δt) - g t = R1 by linarith]
      exact hR1.trans_eq (by simp [Nat.factorial])

/-- Second-order Taylor extrapolation error bound ($O(\delta t^2)$) for `bdfB 2` on a normed space
$V$. -/
theorem norm_sub_bdfB_two_le {y : ℝ → V} (hy : ContDiff ℝ (2 : ℕ) y) {t δt M_bound : ℝ}
    (hδt : 0 ≤ δt)
    (hy_bound : ∀ s ∈ Set.Icc t (t + 2 * δt), ‖iteratedDeriv 2 y s‖ ≤ M_bound) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖Y 2 - bdfB 2 Y 1‖ ≤ 3 * M_bound * δt ^ 2 :=
  norm_sub_bdfB_of_scalar 2 1 hy (C := 3) hδt (by norm_num)
    (by simpa only [Nat.cast_ofNat] using hy_bound) fun g hg hg_bd ↦ by
      have hbd : ∀ s ∈ Set.Icc t (t + 2 * δt), |iteratedDeriv (1 + 1) g s| ≤ M_bound := by
        simpa only [Nat.cast_ofNat] using hg_bd
      obtain ⟨R1, ht1, hR1⟩ := exists_taylor_rem g 1 t (t + δt) M_bound (by linarith) hg
        fun s hs ↦ hbd s (Set.Icc_subset_Icc_right (by linarith) hs)
      obtain ⟨R2, ht2, hR2⟩ := exists_taylor_rem g 1 t (t + 2 * δt) M_bound (by linarith) hg hbd
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial, Nat.cast_one, div_one, one_mul, iteratedDeriv_zero,
        add_sub_cancel_left] at ht1 ht2 hR1 hR2
      have hz2 : (1 : ℤ) + 1 = 2 := rfl
      simp only [bdfB_two, hz2, sub_self, Int.cast_ofNat, Int.cast_one, Int.cast_zero, one_mul,
        zero_mul, add_zero, smul_eq_mul]
      rw [show g (t + 2 * δt) - (2 * g (t + δt) - g t) = R2 - 2 * R1 by linarith]
      have htri : |R2 - 2 * R1| ≤ |R2| + 2 * |R1| := by simpa [abs_mul] using abs_sub R2 (2 * R1)
      linarith [show M_bound * (2 * δt) ^ 2 / ↑(Nat.succ 1) + 2 * (M_bound * δt ^ 2 / ↑(Nat.succ 1))
        = 3 * M_bound * δt ^ 2 by norm_num; ring]

/-- Third-order Taylor extrapolation error bound ($O(\delta t^3)$) for `bdfB 3` on a normed space
$V$. -/
theorem norm_sub_bdfB_three_le {y : ℝ → V} (hy : ContDiff ℝ (3 : ℕ) y) {t δt M_bound : ℝ}
    (hδt : 0 ≤ δt)
    (hy_bound : ∀ s ∈ Set.Icc t (t + 3 * δt), ‖iteratedDeriv 3 y s‖ ≤ M_bound) :
    let Y : ℤ → V := fun m ↦ y (t + (m : ℝ) * δt)
    ‖Y 3 - bdfB 3 Y 2‖ ≤ 9 * M_bound * δt ^ 3 :=
  norm_sub_bdfB_of_scalar 3 2 hy (C := 9) hδt (by norm_num)
    (by simpa only [Nat.cast_ofNat] using hy_bound) fun g hg hg_bd ↦ by
      have hbd : ∀ s ∈ Set.Icc t (t + 3 * δt), |iteratedDeriv (2 + 1) g s| ≤ M_bound := by
        simpa only [Nat.cast_ofNat] using hg_bd
      obtain ⟨R1, ht1, hR1⟩ := exists_taylor_rem g 2 t (t + δt) M_bound (by linarith) hg
        fun s hs ↦ hbd s (Set.Icc_subset_Icc_right (by linarith) hs)
      obtain ⟨R2, ht2, hR2⟩ := exists_taylor_rem g 2 t (t + 2 * δt) M_bound (by linarith) hg
        fun s hs ↦ hbd s (Set.Icc_subset_Icc_right (by linarith) hs)
      obtain ⟨R3, ht3, hR3⟩ := exists_taylor_rem g 2 t (t + 3 * δt) M_bound (by linarith) hg hbd
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial, Nat.cast_one, div_one, one_mul, iteratedDeriv_zero,
        add_sub_cancel_left] at ht1 ht2 ht3 hR1 hR2 hR3
      have hz3 : (2 : ℤ) + 1 = 3 := rfl
      have hz1 : (2 : ℤ) - 1 = 1 := rfl
      simp only [bdfB_three, hz3, hz1, sub_self, Int.cast_ofNat, Int.cast_one, Int.cast_zero,
        one_mul, zero_mul, add_zero, smul_eq_mul]
      rw [show g (t + 3 * δt) - (3 * g (t + 2 * δt) - 3 * g (t + δt) + g t) =
          R3 - 3 * R2 + 3 * R1 by rw [ht1, ht2, ht3]; ring]
      have htri1 : |R3 - 3 * R2 + 3 * R1| ≤ |R3 - 3 * R2| + 3 * |R1| := by
        simpa [abs_mul] using abs_add_le (R3 - 3 * R2) (3 * R1)
      have htri2 : |R3 - 3 * R2| ≤ |R3| + 3 * |R2| := by simpa [abs_mul] using abs_sub R3 (3 * R2)
      norm_num at hR1 hR2 hR3
      linarith [show M_bound * (3 * δt) ^ 3 / 6 + 3 * (M_bound * (2 * δt) ^ 3 / 6) +
        3 * (M_bound * δt ^ 3 / 6) = 9 * M_bound * δt ^ 3 by ring]

end BDFNormedBounds

/-! ### Auxiliary Predictor Step and Closed Form -/

/-- Closed-form auxiliary predictor $\bar{q}^{n+1} = q^n / (1 + \delta t\,(\bar{H} / \bar{E}))$
solving the implicit scalar predictor step
$(\bar{q}^{n+1} - q^n) / \delta t = -(\bar{q}^{n+1} / \bar{E})\,\bar{H}$. -/
noncomputable def predictorBarQ (δt qn Ebar Hbar : ℝ) : ℝ := qn / (1 + δt * (Hbar / Ebar))
lemma predictorBarQ_def (δt qn Ebar Hbar : ℝ) :
    predictorBarQ δt qn Ebar Hbar = qn / (1 + δt * (Hbar / Ebar)) := rfl

private lemma one_le_predictor_denom {δt Ebar Hbar : ℝ} (hδt : 0 < δt) (hE : 0 < Ebar)
    (hH : 0 ≤ Hbar) : 1 ≤ 1 + δt * (Hbar / Ebar) :=
  le_add_of_nonneg_right (mul_nonneg hδt.le (div_nonneg hH hE.le))
private lemma predictor_denom_pos {δt Ebar Hbar : ℝ} (hδt : 0 < δt) (hE : 0 < Ebar)
    (hH : 0 ≤ Hbar) : 0 < 1 + δt * (Hbar / Ebar) :=
  lt_of_lt_of_le zero_lt_one (one_le_predictor_denom hδt hE hH)

/-- Equivalence between the implicit auxiliary predictor equation
$(\bar{q} - q_n) / \delta t = -(\bar{q} / \bar{E})\,\bar{H}$ and the closed-form solution
$\bar{q} = \mathrm{predictorBarQ}\,\delta t\,q_n\,\bar{E}\,\bar{H}$ when $\delta t > 0$,
$\bar{E} > 0$, and $\bar{H} \ge 0$. -/
theorem predictor_eq_iff_barQ {δt qn qbar Ebar Hbar : ℝ} (hδt : 0 < δt) (hE : 0 < Ebar)
    (hH : 0 ≤ Hbar) :
    (qbar - qn) / δt = -(qbar / Ebar) * Hbar ↔ qbar = predictorBarQ δt qn Ebar Hbar := by
  have hden : 0 < 1 + δt * (Hbar / Ebar) := predictor_denom_pos hδt hE hH
  rw [predictorBarQ_def, div_eq_iff hδt.ne', eq_div_iff hden.ne',
    show -(qbar / Ebar) * Hbar * δt = -(qbar * (δt * (Hbar / Ebar))) by ring]
  constructor <;> intro h <;> linarith

/-- `predictorBarQ` satisfies the implicit predictor equation identically. -/
theorem predictorBarQ_satisfies {δt qn Ebar Hbar : ℝ} (hδt : 0 < δt) (hE : 0 < Ebar)
    (hH : 0 ≤ Hbar) :
    (predictorBarQ δt qn Ebar Hbar - qn) / δt =
      -(predictorBarQ δt qn Ebar Hbar / Ebar) * Hbar :=
  (predictor_eq_iff_barQ hδt hE hH).mpr rfl

/-- Non-negativity preservation of the auxiliary predictor `predictorBarQ`. -/
theorem predictorBarQ_nonneg {δt qn Ebar Hbar : ℝ} (hδt : 0 < δt) (hE : 0 < Ebar)
    (hH : 0 ≤ Hbar) (hq : 0 ≤ qn) : 0 ≤ predictorBarQ δt qn Ebar Hbar :=
  div_nonneg hq (predictor_denom_pos hδt hE hH).le

/-- Strict positivity preservation of the auxiliary predictor `predictorBarQ`. -/
theorem predictorBarQ_pos {δt qn Ebar Hbar : ℝ} (hδt : 0 < δt) (hE : 0 < Ebar)
    (hH : 0 ≤ Hbar) (hq : 0 < qn) : 0 < predictorBarQ δt qn Ebar Hbar :=
  div_pos hq (predictor_denom_pos hδt hE hH)

/-- Single-step monotonicity $\bar{q}^{n+1} \le q^n$ of the auxiliary predictor for $q^n \ge 0$. -/
theorem predictorBarQ_le {δt qn Ebar Hbar : ℝ} (hδt : 0 < δt) (hE : 0 < Ebar)
    (hH : 0 ≤ Hbar) (hq : 0 ≤ qn) : predictorBarQ δt qn Ebar Hbar ≤ qn :=
  div_le_self hq (one_le_predictor_denom hδt hE hH)

/-! ### SAV Scaling Factors, Polynomial Factorization, and Rational Bounds -/

/-- SAV energy ratio $\xi = \bar{q} / \bar{E}$. -/
noncomputable def savXi (qbar Ebar : ℝ) : ℝ := qbar / Ebar
/-- Generalized $(k + 1)$-th order SAV scaling factor $\eta_k(\xi) = 1 - (1 - \xi)^{k + 1}$. -/
noncomputable def savEta (k : ℕ) (ξ : ℝ) : ℝ := 1 - (1 - ξ) ^ (k + 1)
/-- Degree-$k$ quotient polynomial $P_k(\xi) = \sum_{j=0}^k (1 - \xi)^j$ satisfying
$\eta_k(\xi) = \xi\,P_k(\xi)$. -/
noncomputable def savEtaPoly (k : ℕ) (ξ : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), (1 - ξ) ^ j
/-- Explicit majorant $M_k(q_0) = \sum_{j=0}^k (1 + |q_0|)^j$ bounding $|P_k(\xi)|$ whenever
$|\xi| \le |q_0|$. -/
noncomputable def savPolyBound (k : ℕ) (q0 : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), (1 + |q0|) ^ j

lemma savXi_def (qbar Ebar : ℝ) : savXi qbar Ebar = qbar / Ebar := rfl
lemma savEta_def (k : ℕ) (ξ : ℝ) : savEta k ξ = 1 - (1 - ξ) ^ (k + 1) := rfl
lemma savEtaPoly_def (k : ℕ) (ξ : ℝ) :
    savEtaPoly k ξ = ∑ j ∈ Finset.range (k + 1), (1 - ξ) ^ j := rfl
lemma savPolyBound_def (k : ℕ) (q0 : ℝ) :
    savPolyBound k q0 = ∑ j ∈ Finset.range (k + 1), (1 + |q0|) ^ j := rfl
@[simp, grind =] lemma savEta_zero_right (k : ℕ) : savEta k 0 = 0 := by simp [savEta]
@[simp, grind =] lemma savEta_one_right (k : ℕ) : savEta k 1 = 1 := by simp [savEta]

/-- Exact polynomial factorization $\eta_k(\xi) = \xi\,P_k(\xi)$. -/
theorem savEta_eq_mul_savEtaPoly (k : ℕ) (ξ : ℝ) : savEta k ξ = ξ * savEtaPoly k ξ := by
  induction k with
  | zero => simp [savEta, savEtaPoly]
  | succ k ih =>
    rw [savEtaPoly, Finset.sum_range_succ, mul_add, ← savEtaPoly, ← ih, savEta, savEta]; ring

/-- Exact $(k + 1)$-th order proximity identity $|1 - \eta_k(\xi)| = |1 - \xi|^{k + 1}$. -/
theorem abs_one_sub_savEta (k : ℕ) (ξ : ℝ) : |1 - savEta k ξ| = |1 - ξ| ^ (k + 1) := by
  rw [savEta, sub_sub_cancel, abs_pow]

/-- For $k = 2$, $\eta_2(\xi) = 1 - (1 - \xi)^3$ is strictly positive for every $\xi > 0$. -/
theorem savEta_two_pos_of_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < savEta 2 ξ := by
  rw [savEta, show 1 - (1 - ξ) ^ 3 = ξ * ((ξ - 3 / 2) ^ 2 + 3 / 4) by ring]
  exact mul_pos hξ (by positivity)

/-- `savPolyBound k q0` is bounded below by $1$. -/
theorem one_le_savPolyBound (k : ℕ) (q0 : ℝ) : 1 ≤ savPolyBound k q0 := by
  rw [savPolyBound, Finset.sum_range_succ', pow_zero]
  linarith [show 0 ≤ ∑ j ∈ Finset.range k, (1 + |q0|) ^ (j + 1) from
    Finset.sum_nonneg fun _ _ ↦ by positivity]

/-- `savPolyBound k q0` is strictly positive. -/
theorem savPolyBound_pos (k : ℕ) (q0 : ℝ) : 0 < savPolyBound k q0 :=
  lt_of_lt_of_le zero_lt_one (one_le_savPolyBound k q0)

/-- Triangle-inequality bound $|P_k(\xi)| \le M_k(q_0)$ whenever $|\xi| \le |q_0|$. -/
theorem abs_savEtaPoly_le {ξ q0 : ℝ} (k : ℕ) (hξ : |ξ| ≤ |q0|) :
    |savEtaPoly k ξ| ≤ savPolyBound k q0 := by
  rw [savEtaPoly, savPolyBound]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub 1 ξ).trans (by norm_num; linarith)) j

/-- Energy-ratio bound $|\xi| \le q_0 / \bar{E}$ when $0 \le \bar{q} \le q_0$ and
$1 \le \bar{E}$. -/
theorem abs_savXi_le_div {qbar q0 Ebar : ℝ} (hq_nonneg : 0 ≤ qbar) (hq_le : qbar ≤ q0)
    (hE : 1 ≤ Ebar) : |savXi qbar Ebar| ≤ q0 / Ebar := by
  have hE_pos : 0 < Ebar := lt_of_lt_of_le zero_lt_one hE
  rw [savXi, abs_of_nonneg (div_nonneg hq_nonneg hE_pos.le)]
  exact div_le_div_of_nonneg_right hq_le hE_pos.le

/-- Uniform energy-ratio bound $|\xi| \le q_0$ when $0 \le \bar{q} \le q_0$ and $1 \le \bar{E}$. -/
theorem abs_savXi_le {qbar q0 Ebar : ℝ} (hq_nonneg : 0 ≤ qbar) (hq_le : qbar ≤ q0)
    (hE : 1 ≤ Ebar) : |savXi qbar Ebar| ≤ q0 :=
  (abs_savXi_le_div hq_nonneg hq_le hE).trans (div_le_self (hq_nonneg.trans hq_le) hE)

/-- Rational decay bound $|\eta_k(\bar{q} / \bar{E})| \le (q_0\,M_k(q_0)) / (I + 1)$ whenever
$0 \le \bar{q} \le q_0$, $0 \le I$, and $I + 1 \le \bar{E}$. -/
theorem abs_savEta_savXi_le (k : ℕ) {qbar q0 I Ebar : ℝ} (hq_nonneg : 0 ≤ qbar)
    (hq_le : qbar ≤ q0) (hI : 0 ≤ I) (hE : I + 1 ≤ Ebar) :
    |savEta k (savXi qbar Ebar)| ≤ (q0 * savPolyBound k q0) / (I + 1) := by
  have hq0 : 0 ≤ q0 := hq_nonneg.trans hq_le
  have hI1_pos : 0 < I + 1 := by linarith
  have hE1 : 1 ≤ Ebar := by linarith
  have hxi_div : |savXi qbar Ebar| ≤ q0 / (I + 1) :=
    (abs_savXi_le_div hq_nonneg hq_le hE1).trans (div_le_div_of_nonneg_left hq0 hI1_pos hE)
  have hpoly : |savEtaPoly k (savXi qbar Ebar)| ≤ savPolyBound k q0 :=
    abs_savEtaPoly_le k ((abs_savXi_le hq_nonneg hq_le hE1).trans (le_abs_self q0))
  rw [savEta_eq_mul_savEtaPoly, abs_mul]
  calc |savXi qbar Ebar| * |savEtaPoly k (savXi qbar Ebar)|
      ≤ (q0 / (I + 1)) * savPolyBound k q0 :=
        mul_le_mul hxi_div hpoly (abs_nonneg _) (div_nonneg hq0 hI1_pos.le)
    _ = (q0 * savPolyBound k q0) / (I + 1) := div_mul_eq_mul_div q0 (I + 1) _

/-- Sharp AM–GM stability bound
$\eta_k(\bar{q} / \bar{E})^2\,I \le (q_0\,M_k(q_0))^2 / 4$ whenever $0 \le \bar{q} \le q_0$,
$0 \le I$, and $I + 1 \le \bar{E}$. -/
theorem savEta_savXi_sq_mul_le_div_four (k : ℕ) {qbar q0 I Ebar : ℝ} (hq_nonneg : 0 ≤ qbar)
    (hq_le : qbar ≤ q0) (hI : 0 ≤ I) (hE : I + 1 ≤ Ebar) :
    (savEta k (savXi qbar Ebar)) ^ 2 * I ≤ (q0 * savPolyBound k q0) ^ 2 / 4 := by
  let C : ℝ := q0 * savPolyBound k q0
  have hI1_pos : 0 < I + 1 := by linarith
  have hsq : (savEta k (savXi qbar Ebar)) ^ 2 ≤ C ^ 2 / (I + 1) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_savEta_savXi_le k hq_nonneg hq_le hI hE) 2
    rwa [sq_abs, div_pow] at h1
  have hI_div : I / (I + 1) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (pow_pos hI1_pos 2) (by norm_num)]; nlinarith [sq_nonneg (I - 1)]
  calc (savEta k (savXi qbar Ebar)) ^ 2 * I
      ≤ (C ^ 2 / (I + 1) ^ 2) * I := mul_le_mul_of_nonneg_right hsq hI
    _ = C ^ 2 * (I / (I + 1) ^ 2) := by ring
    _ ≤ C ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hI_div (sq_nonneg C)
    _ = C ^ 2 / 4 := by ring

/-- Uniform stability bound
$\eta_k(\bar{q} / \bar{E})^2\,I \le (q_0\,M_k(q_0))^2$ whenever $0 \le \bar{q} \le q_0$,
$0 \le I$, and $I + 1 \le \bar{E}$. -/
theorem savEta_savXi_sq_mul_le (k : ℕ) {qbar q0 I Ebar : ℝ} (hq_nonneg : 0 ≤ qbar)
    (hq_le : qbar ≤ q0) (hI : 0 ≤ I) (hE : I + 1 ≤ Ebar) :
    (savEta k (savXi qbar Ebar)) ^ 2 * I ≤ (q0 * savPolyBound k q0) ^ 2 := by
  linarith [savEta_savXi_sq_mul_le_div_four k hq_nonneg hq_le hI hE,
    sq_nonneg (q0 * savPolyBound k q0)]

/-! ### Relaxation Step, Optimal Parameter Selection, and Discrete Energy Dissipation -/

/-- Convex relaxation update $q^{n+1} = \zeta\,\bar{q}^{n+1} + (1 - \zeta)\,E_{\mathrm{new}}$. -/
noncomputable def relaxedQ (ζ qbar Enew : ℝ) : ℝ := ζ * qbar + (1 - ζ) * Enew
lemma relaxedQ_def (ζ qbar Enew : ℝ) : relaxedQ ζ qbar Enew = ζ * qbar + (1 - ζ) * Enew := rfl
@[simp, grind =] lemma relaxedQ_zero (qbar Enew : ℝ) : relaxedQ 0 qbar Enew = Enew := by
  simp [relaxedQ]
@[simp, grind =] lemma relaxedQ_one (qbar Enew : ℝ) : relaxedQ 1 qbar Enew = qbar := by
  simp [relaxedQ]
@[simp, grind =] lemma relaxedQ_self (ζ q : ℝ) : relaxedQ ζ q q = q := by dsimp [relaxedQ]; ring
lemma relaxedQ_sub_right (ζ qbar Enew : ℝ) :
    relaxedQ ζ qbar Enew - Enew = ζ * (qbar - Enew) := by dsimp [relaxedQ]; ring
lemma relaxedQ_sub_left (ζ qbar Enew : ℝ) :
    relaxedQ ζ qbar Enew - qbar = (1 - ζ) * (Enew - qbar) := by dsimp [relaxedQ]; ring

/-- Equivalence between the relaxation stability constraint
$(q^{n+1} - \bar{q}) / \delta t \le (\bar{q} / \bar{E})\,\bar{H}$ and the linear inequality
$(\bar{q} - E_{\mathrm{new}})\,\zeta \le \bar{q} - E_{\mathrm{new}} +
\delta t\,(\bar{q} / \bar{E})\,\bar{H}$ for $\delta t > 0$. -/
theorem relaxedQ_sub_div_le_iff_opt3 {δt ζ qbar Ebar Hbar Enew : ℝ} (hδt : 0 < δt) :
    (relaxedQ ζ qbar Enew - qbar) / δt ≤ (qbar / Ebar) * Hbar ↔
      (qbar - Enew) * ζ ≤ qbar - Enew + δt * (qbar / Ebar) * Hbar := by
  rw [relaxedQ_def, div_le_iff₀ hδt, show (qbar / Ebar) * Hbar * δt = δt * (qbar / Ebar) * Hbar by
    ring]
  constructor <;> intro h <;> linarith

/-- Optimal relaxation parameter selection $\zeta^{n+1} \in [0, 1]$ choosing $\zeta^{n+1}$ minimal
(closest to $0$) subject to the discrete energy-dissipation constraint. -/
noncomputable def selectZeta (δt qbar Ebar Hbar Enew : ℝ) : ℝ :=
  if Enew ≤ qbar then 0
  else if 0 ≤ qbar - Enew + δt * (qbar / Ebar) * Hbar then 0
  else 1 - (δt * qbar * Hbar) / (Ebar * (Enew - qbar))
lemma selectZeta_def (δt qbar Ebar Hbar Enew : ℝ) :
    selectZeta δt qbar Ebar Hbar Enew =
      if Enew ≤ qbar then 0
      else if 0 ≤ qbar - Enew + δt * (qbar / Ebar) * Hbar then 0
      else 1 - (δt * qbar * Hbar) / (Ebar * (Enew - qbar)) := rfl

/-- Case 1 of the parameter selection rule: if $E_{\mathrm{new}} \le \bar{q}$, then
$\zeta^{n+1} = 0$. -/
theorem selectZeta_of_le {δt qbar Ebar Hbar Enew : ℝ} (h : Enew ≤ qbar) :
    selectZeta δt qbar Ebar Hbar Enew = 0 := by rw [selectZeta, ite_eq_left h]

/-- Case 2 of the parameter selection rule: if $\bar{q} < E_{\mathrm{new}}$ and
$0 \le \bar{q} - E_{\mathrm{new}} + \delta t\,(\bar{q} / \bar{E})\,\bar{H}$, then
$\zeta^{n+1} = 0$. -/
theorem selectZeta_of_lt_of_nonneg {δt qbar Ebar Hbar Enew : ℝ} (hlt : qbar < Enew)
    (hnonneg : 0 ≤ qbar - Enew + δt * (qbar / Ebar) * Hbar) :
    selectZeta δt qbar Ebar Hbar Enew = 0 := by
  rw [selectZeta, ite_eq_right (not_le.mpr hlt), ite_eq_left hnonneg]

/-- Case 3 of the parameter selection rule: if $\bar{q} < E_{\mathrm{new}}$ and
$\bar{q} - E_{\mathrm{new}} + \delta t\,(\bar{q} / \bar{E})\,\bar{H} < 0$, then
$\zeta^{n+1} = 1 - (\delta t\,\bar{q}\,\bar{H}) / (\bar{E}\,(E_{\mathrm{new}} - \bar{q}))$. -/
theorem selectZeta_of_lt_of_neg {δt qbar Ebar Hbar Enew : ℝ} (hlt : qbar < Enew)
    (hneg : qbar - Enew + δt * (qbar / Ebar) * Hbar < 0) :
    selectZeta δt qbar Ebar Hbar Enew =
      1 - (δt * qbar * Hbar) / (Ebar * (Enew - qbar)) := by
  rw [selectZeta, ite_eq_right (not_le.mpr hlt), ite_eq_right (not_le.mpr hneg)]

/-- In Case 1 ($E_{\mathrm{new}} \le \bar{q}$), the relaxed auxiliary variable equals the exact
energy $E_{\mathrm{new}}$. -/
theorem relaxedQ_selectZeta_of_le {δt qbar Ebar Hbar Enew : ℝ} (h : Enew ≤ qbar) :
    relaxedQ (selectZeta δt qbar Ebar Hbar Enew) qbar Enew = Enew := by
  rw [selectZeta_of_le h, relaxedQ_zero]

/-- In Case 2 ($\bar{q} < E_{\mathrm{new}}$ and
$0 \le \bar{q} - E_{\mathrm{new}} + \delta t\,(\bar{q} / \bar{E})\,\bar{H}$), the relaxed auxiliary
variable equals the exact energy $E_{\mathrm{new}}$. -/
theorem relaxedQ_selectZeta_of_lt_of_nonneg {δt qbar Ebar Hbar Enew : ℝ} (hlt : qbar < Enew)
    (hnonneg : 0 ≤ qbar - Enew + δt * (qbar / Ebar) * Hbar) :
    relaxedQ (selectZeta δt qbar Ebar Hbar Enew) qbar Enew = Enew := by
  rw [selectZeta_of_lt_of_nonneg hlt hnonneg, relaxedQ_zero]

/-- In Case 3 ($\bar{q} < E_{\mathrm{new}}$ and
$\bar{q} - E_{\mathrm{new}} + \delta t\,(\bar{q} / \bar{E})\,\bar{H} < 0$), `selectZeta` is
strictly positive. -/
theorem selectZeta_pos_of_lt_of_neg {δt qbar Ebar Hbar Enew : ℝ} (hE : 0 < Ebar)
    (hlt : qbar < Enew) (hneg : qbar - Enew + δt * (qbar / Ebar) * Hbar < 0) :
    0 < selectZeta δt qbar Ebar Hbar Enew := by
  rw [selectZeta_of_lt_of_neg hlt hneg]
  have hd : 0 < Enew - qbar := sub_pos.mpr hlt
  rw [show (δt * qbar * Hbar) / (Ebar * (Enew - qbar)) =
    (δt * (qbar / Ebar) * Hbar) / (Enew - qbar) by field_simp [hE.ne', hd.ne'],
    sub_pos, div_lt_one hd]
  linarith

private lemma selectZeta_cases {δt qbar Ebar Hbar Enew : ℝ} (P : ℝ → Prop)
    (h1 : Enew ≤ qbar → P 0)
    (h2 : qbar < Enew → 0 ≤ qbar - Enew + δt * (qbar / Ebar) * Hbar → P 0)
    (h3 : qbar < Enew → qbar - Enew + δt * (qbar / Ebar) * Hbar < 0 →
      P (1 - (δt * qbar * Hbar) / (Ebar * (Enew - qbar)))) :
    P (selectZeta δt qbar Ebar Hbar Enew) := by
  by_cases hle : Enew ≤ qbar
  · rw [selectZeta_of_le hle]; exact h1 hle
  · push Not at hle
    by_cases hnn : 0 ≤ qbar - Enew + δt * (qbar / Ebar) * Hbar
    · rw [selectZeta_of_lt_of_nonneg hle hnn]; exact h2 hle hnn
    · push Not at hnn; rw [selectZeta_of_lt_of_neg hle hnn]; exact h3 hle hnn

/-- Non-negativity of `selectZeta` whenever $\bar{E} > 0$. -/
theorem selectZeta_nonneg {δt qbar Ebar Hbar Enew : ℝ} (hE : 0 < Ebar) :
    0 ≤ selectZeta δt qbar Ebar Hbar Enew :=
  selectZeta_cases (0 ≤ ·) (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) fun hlt hneg ↦ by
    simpa only [selectZeta_of_lt_of_neg hlt hneg] using
      (selectZeta_pos_of_lt_of_neg hE hlt hneg).le

/-- Concrete positive-parameter witness confirming that Case 3 (`0 < selectZeta < 1`) is inhabited:
for $\delta t = 1$, $\bar{q} = 1$, $\bar{E} = 2$, $\bar{H} = 1$, and $E_{\mathrm{new}} = 3$,
$\mathrm{selectZeta} = 3 / 4$. -/
theorem selectZeta_case_three_example : selectZeta 1 1 2 1 3 = 3 / 4 := by
  rw [selectZeta_of_lt_of_neg (by norm_num) (by norm_num)]; norm_num

/-- `selectZeta` always lies in $[0, 1]$ for $\delta t > 0$, $\bar{q} \ge 0$, $\bar{E} > 0$, and
$\bar{H} \ge 0$. -/
theorem selectZeta_mem_Icc {δt qbar Ebar Hbar Enew : ℝ} (hδt : 0 < δt) (hqbar : 0 ≤ qbar)
    (hE : 0 < Ebar) (hH : 0 ≤ Hbar) :
    selectZeta δt qbar Ebar Hbar Enew ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨selectZeta_nonneg hE, selectZeta_cases (· ≤ 1) (fun _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    fun hlt _ ↦ sub_le_self 1 (div_nonneg (mul_nonneg (mul_nonneg hδt.le hqbar) hH)
      (mul_pos hE (sub_pos.mpr hlt)).le)⟩

/-- The relaxed auxiliary variable evaluated at `selectZeta` satisfies the discrete stability
constraint $(q^{n+1} - \bar{q}) / \delta t \le (\bar{q} / \bar{E})\,\bar{H}$. -/
theorem relaxedQ_selectZeta_satisfies {δt qbar Ebar Hbar Enew : ℝ} (hδt : 0 < δt)
    (hqbar : 0 ≤ qbar) (hE : 0 < Ebar) (hH : 0 ≤ Hbar) :
    (relaxedQ (selectZeta δt qbar Ebar Hbar Enew) qbar Enew - qbar) / δt ≤
      (qbar / Ebar) * Hbar := by
  rw [relaxedQ_sub_div_le_iff_opt3 hδt]
  refine selectZeta_cases (fun z ↦ (qbar - Enew) * z ≤ qbar - Enew + δt * (qbar / Ebar) * Hbar)
    (fun hle ↦ by
      rw [mul_zero]; linarith [mul_nonneg (mul_nonneg hδt.le (div_nonneg hqbar hE.le)) hH])
    (fun _ hnn ↦ by rw [mul_zero]; exact hnn) fun hlt _ ↦ ?_
  have hd : Enew - qbar ≠ 0 := (sub_pos.mpr hlt).ne'
  exact le_of_eq (by field_simp [hE.ne', hd]; ring)

/-- Optimality of `selectZeta` (parameter minimality): for any admissible $\zeta \in [0, 1]$
satisfying $(q(\zeta) - \bar{q}) / \delta t \le (\bar{q} / \bar{E})\,\bar{H}$, one has
$\mathrm{selectZeta} \le \zeta$. -/
theorem selectZeta_le_of_satisfies {δt ζ qbar Ebar Hbar Enew : ℝ} (hδt : 0 < δt) (hE : 0 < Ebar)
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1)
    (hsat : (relaxedQ ζ qbar Enew - qbar) / δt ≤ (qbar / Ebar) * Hbar) :
    selectZeta δt qbar Ebar Hbar Enew ≤ ζ := by
  rw [relaxedQ_sub_div_le_iff_opt3 hδt] at hsat
  refine selectZeta_cases (· ≤ ζ) (fun _ ↦ hζ.1) (fun _ _ ↦ hζ.1) fun hlt _ ↦ ?_
  have hd : 0 < Enew - qbar := sub_pos.mpr hlt
  have hdiv : (Enew - qbar - (δt * qbar * Hbar) / Ebar) / (Enew - qbar) ≤ ζ :=
    (div_le_iff₀ hd).mpr (by
      have hrew : (δt * qbar * Hbar) / Ebar = δt * (qbar / Ebar) * Hbar := by ring
      have hcomm : (Enew - qbar) * ζ = ζ * (Enew - qbar) := mul_comm _ _
      linarith)
  exact (le_of_eq (by field_simp [hE.ne', hd.ne'])).trans hdiv

/-- Optimality of `selectZeta` (energy fidelity): among all admissible $\zeta \in [0, 1]$
satisfying $(q(\zeta) - \bar{q}) / \delta t \le (\bar{q} / \bar{E})\,\bar{H}$, `selectZeta`
minimizes $|q^{n+1} - E_{\mathrm{new}}|$. -/
theorem abs_relaxedQ_selectZeta_sub_le {δt ζ qbar Ebar Hbar Enew : ℝ} (hδt : 0 < δt)
    (hE : 0 < Ebar) (hζ : ζ ∈ Set.Icc (0 : ℝ) 1)
    (hsat : (relaxedQ ζ qbar Enew - qbar) / δt ≤ (qbar / Ebar) * Hbar) :
    |relaxedQ (selectZeta δt qbar Ebar Hbar Enew) qbar Enew - Enew| ≤
      |relaxedQ ζ qbar Enew - Enew| := by
  have hle := selectZeta_le_of_satisfies hδt hE hζ hsat
  have h0 := selectZeta_nonneg (δt := δt) (qbar := qbar) (Hbar := Hbar) (Enew := Enew) hE
  rw [relaxedQ_sub_right, relaxedQ_sub_right, abs_mul, abs_mul, abs_of_nonneg h0,
    abs_of_nonneg hζ.1]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- One-step discrete energy dissipation $q^{n+1} \le q^n$: summing the predictor equation
$(\bar{q} - q_n) / \delta t = -(\bar{q} / \bar{E})\,\bar{H}$ and the relaxation inequality
$(q^{n+1} - \bar{q}) / \delta t \le (\bar{q} / \bar{E})\,\bar{H}$ yields
$\mathrm{relaxedQ}\,\zeta\,\bar{q}\,E_{\mathrm{new}} \le q_n$. -/
theorem relaxedQ_le_of_predictor {δt ζ qn qbar Ebar Hbar Enew : ℝ} (hδt : 0 < δt)
    (hpred : (qbar - qn) / δt = -(qbar / Ebar) * Hbar)
    (hrel : (relaxedQ ζ qbar Enew - qbar) / δt ≤ (qbar / Ebar) * Hbar) :
    relaxedQ ζ qbar Enew ≤ qn := by
  have hsum : (relaxedQ ζ qbar Enew - qn) / δt ≤ 0 := by
    have hsplit : (relaxedQ ζ qbar Enew - qn) / δt =
        (qbar - qn) / δt + (relaxedQ ζ qbar Enew - qbar) / δt := by ring
    linarith
  have hsub : relaxedQ ζ qbar Enew - qn ≤ 0 := by
    have := mul_le_mul_of_nonneg_right hsum hδt.le
    rwa [div_mul_cancel₀ _ hδt.ne', zero_mul] at this
  linarith

/-- One-step non-negativity preservation: if $q_n \ge 0$ and $E_{\mathrm{new}} \ge 0$, then both
the predictor $\bar{q}$ and the relaxed update `relaxedQ ζ qbar Enew` ($\zeta \in [0, 1]$) are
non-negative. -/
theorem relaxedQ_nonneg_of_predictor {δt ζ qn qbar Ebar Hbar Enew : ℝ} (hδt : 0 < δt)
    (hE : 0 < Ebar) (hH : 0 ≤ Hbar)
    (hpred : (qbar - qn) / δt = -(qbar / Ebar) * Hbar)
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1) (hqn : 0 ≤ qn) (hEnew : 0 ≤ Enew) :
    0 ≤ qbar ∧ 0 ≤ relaxedQ ζ qbar Enew := by
  have hqbar : 0 ≤ qbar :=
    ((predictor_eq_iff_barQ hδt hE hH).mp hpred) ▸ predictorBarQ_nonneg hδt hE hH hqn
  refine ⟨hqbar, ?_⟩
  rw [relaxedQ_def]
  exact add_nonneg (mul_nonneg hζ.1 hqbar) (mul_nonneg (sub_nonneg.mpr hζ.2) hEnew)

/-- One-step strict positivity preservation: if $q_n > 0$ and $E_{\mathrm{new}} > 0$, then both
the predictor $\bar{q}$ and the relaxed update `relaxedQ ζ qbar Enew` ($\zeta \in [0, 1]$) are
strictly positive. -/
theorem relaxedQ_pos_of_predictor {δt ζ qn qbar Ebar Hbar Enew : ℝ} (hδt : 0 < δt)
    (hE : 0 < Ebar) (hH : 0 ≤ Hbar)
    (hpred : (qbar - qn) / δt = -(qbar / Ebar) * Hbar)
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1) (hqn : 0 < qn) (hEnew : 0 < Enew) :
    0 < qbar ∧ 0 < relaxedQ ζ qbar Enew := by
  have hqbar : 0 < qbar :=
    ((predictor_eq_iff_barQ hδt hE hH).mp hpred) ▸ predictorBarQ_pos hδt hE hH hqn
  refine ⟨hqbar, ?_⟩
  rw [relaxedQ_def]
  rcases eq_or_lt_of_le hζ.1 with rfl | hζ_pos
  · simp [hEnew]
  · exact add_pos_of_pos_of_nonneg (mul_pos hζ_pos hqbar)
      (mul_nonneg (sub_nonneg.mpr hζ.2) hEnew.le)

/-- Multi-step energy dissipation and uniform bound for any trajectory $(q^n)_{n \ge 0}$ generated
by `predictorBarQ` and `selectZeta`: $q$ is antitone ($q^{n+1} \le q^n$) and satisfies
$0 \le \bar{q}^{n+1} \le q^n \le q^0$ at every step $n \in \mathbb{N}$. -/
theorem antitone_of_step_dissipation {δt : ℝ} (hδt : 0 < δt) {q Ebar Hbar Enew : ℕ → ℝ}
    (hq0 : 0 ≤ q 0) (hE : ∀ n, 0 < Ebar n) (hH : ∀ n, 0 ≤ Hbar n) (hEnew : ∀ n, 0 ≤ Enew n)
    (hstep : ∀ n,
      let qbar := predictorBarQ δt (q n) (Ebar n) (Hbar n)
      q (n + 1) = relaxedQ (selectZeta δt qbar (Ebar n) (Hbar n) (Enew n)) qbar (Enew n)) :
    Antitone q ∧ ∀ n, 0 ≤ predictorBarQ δt (q n) (Ebar n) (Hbar n) ∧
      predictorBarQ δt (q n) (Ebar n) (Hbar n) ≤ q 0 := by
  have hqn_nonneg : ∀ n, 0 ≤ q n := fun n ↦ by
    induction n with
    | zero => exact hq0
    | succ n ih =>
      rw [hstep n]
      let qbar := predictorBarQ δt (q n) (Ebar n) (Hbar n)
      have hqbar : 0 ≤ qbar := predictorBarQ_nonneg hδt (hE n) (hH n) ih
      exact (relaxedQ_nonneg_of_predictor hδt (hE n) (hH n)
        (predictorBarQ_satisfies hδt (hE n) (hH n))
        (selectZeta_mem_Icc hδt hqbar (hE n) (hH n)) ih (hEnew n)).2
  have hdec : ∀ n, q (n + 1) ≤ q n := fun n ↦ by
    rw [hstep n]
    have hqbar : 0 ≤ predictorBarQ δt (q n) (Ebar n) (Hbar n) :=
      predictorBarQ_nonneg hδt (hE n) (hH n) (hqn_nonneg n)
    exact relaxedQ_le_of_predictor hδt (predictorBarQ_satisfies hδt (hE n) (hH n))
      (relaxedQ_selectZeta_satisfies hδt hqbar (hE n) (hH n))
  have hant : Antitone q := antitone_nat_of_succ_le hdec
  exact ⟨hant, fun n ↦ ⟨predictorBarQ_nonneg hδt (hE n) (hH n) (hqn_nonneg n),
    (predictorBarQ_le hδt (hE n) (hH n) (hqn_nonneg n)).trans (hant (Nat.zero_le n))⟩⟩

end Papers.arxiv_2310_10506
