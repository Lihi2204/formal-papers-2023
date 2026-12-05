module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović and Nikola Tuneski, "On a special class of Schwartz functions", arXiv:2311.06277v1
(submitted 2023-10-26), https://arxiv.org/abs/2311.06277v1. Original paper copyright (c) 2023
Milutin Obradović and Nikola Tuneski, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4 (with standard errata repairs); no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Prestarlike.Basic
public import Mathlib.Analysis.Complex.HasPrimitives

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Foundations for the Class $\mathcal{B}'_0$ of Derivative-Bounded Schwarz Functions

This module establishes the foundational definitions, Taylor coefficient calculus on the open unit
disc `Metric.ball (0 : ℂ) 1`, primitive bounds, and extremal functions for the class
$\mathcal{B}'_0$ of holomorphic functions $\omega : \mathbb{D} \to \mathbb{C}$ fixing `0` with
`‖deriv ω z‖ ≤ 1` throughout $\mathbb{D}$, following Section 1 and the extremal constructions of
Section 2 of Milutin Obradović and Nikola Tuneski, *On a special class of Schwartz functions*
(`arXiv:2311.06277`).

## Main declarations

- `Papers.arxiv_2311_06277.taylorCoeffZero_two`, `Papers.arxiv_2311_06277.taylorCoeffZero_three`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_four`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_congr_nhds`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_congr_ball`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_add`, `Papers.arxiv_2311_06277.taylorCoeffZero_sub`,
  `taylorCoeffZero_const_mul`, `taylorCoeffZero_neg`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_const`, `Papers.arxiv_2311_06277.taylorCoeffZero_id`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_pow_id`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_fun_mul`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_id_mul_zero`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_id_mul_succ`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_deriv`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_id_mul_deriv_zero`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_id_mul_deriv_succ`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_dslope_eq`,
  `Papers.arxiv_2311_06277.hasSum_taylorCoeffZero_isSchwarzMap`:
  algebraic and analytic Taylor coefficient API extending `Complex.taylorCoeffZero`.
- `Papers.arxiv_2311_06277.discPrimitive`, `Papers.arxiv_2311_06277.discPrimitive_def`,
  `Papers.arxiv_2311_06277.discPrimitive_apply`, `Papers.arxiv_2311_06277.discPrimitive_zero`,
  `Papers.arxiv_2311_06277.hasDerivAt_discPrimitive`,
  `Papers.arxiv_2311_06277.differentiableOn_discPrimitive`,
  `Papers.arxiv_2311_06277.deriv_discPrimitive`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_discPrimitive_zero`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_discPrimitive_succ`,
  `Papers.arxiv_2311_06277.norm_discPrimitive_le_norm`: holomorphic primitives on
  `Metric.ball (0 : ℂ) 1` via `Complex.wedgeIntegral 0 z g`.
- `Papers.arxiv_2311_06277.IsSchwarzDerivMap`, `Papers.arxiv_2311_06277.isSchwarzDerivMap_iff`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.isSchwarzMap_mul_deriv`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.isSchwarzMap`,
  `Papers.arxiv_2311_06277.isSchwarzDerivMap_zero`, `Papers.arxiv_2311_06277.isSchwarzDerivMap_id`,
  `Papers.arxiv_2311_06277.isSchwarzDerivMap_half_sq`,
  `Papers.arxiv_2311_06277.isSchwarzMap_z_sq`,
  `Papers.arxiv_2311_06277.not_isSchwarzDerivMap_z_sq`: the class $\mathcal{B}'_0$, its maps into
  the Schwarz class $\mathcal{B}_0$ (`Complex.IsSchwarzMap`), and separation witnesses.
- `Papers.arxiv_2311_06277.schwarzExtremalCube`,
  `Papers.arxiv_2311_06277.schwarzExtremalTwoDeriv`,
  `Papers.arxiv_2311_06277.schwarzExtremalThreeDeriv`: the extremal functions
  $\omega_1(z) = z^3 / 3$, $\omega_2(z) = \int_0^z \frac{a + t}{1 + a t}\,dt$, and
  $\omega_3(z) = \int_0^z \frac{a + t^3}{1 + a t^3}\,dt$ (`|a| ≤ 1`), their membership in
  $\mathcal{B}'_0$, and their exact leading Taylor coefficients.

## Source correspondence

In `main.tex` (`lines 175–398`):

- Eq. (1) (`lines 177–181`): `Complex.IsSchwarzMap`,
  `Papers.arxiv_2311_06277.hasSum_taylorCoeffZero_isSchwarzMap`.
- Definition of $\mathcal{B}'_0$ and Eq. (2) (`lines 189–193`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_id_mul_deriv_zero`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_id_mul_deriv_succ`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.isSchwarzMap_mul_deriv`,
  `Papers.arxiv_2311_06277.discPrimitive`, `Papers.arxiv_2311_06277.norm_discPrimitive_le_norm`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.isSchwarzMap`.
- Extremal function $\omega_1$ (`line 260`): `Papers.arxiv_2311_06277.schwarzExtremalCube`,
  `Papers.arxiv_2311_06277.isSchwarzDerivMap_schwarzExtremalCube`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_schwarzExtremalCube`.
- Extremal function $\omega_2$ (`lines 261, 337`):
  `Papers.arxiv_2311_06277.schwarzExtremalTwoDeriv`,
  `Papers.arxiv_2311_06277.isSchwarzDerivMap_schwarzExtremalTwoDeriv`,
  `Papers.arxiv_2311_06277.eqOn_schwarzExtremalTwoDeriv_zero`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_schwarzExtremalTwoDeriv_one`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_schwarzExtremalTwoDeriv_two`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_schwarzExtremalTwoDeriv_three`.
- Extremal function $\omega_3$ (`line 390`):
  `Papers.arxiv_2311_06277.schwarzExtremalThreeDeriv`,
  `Papers.arxiv_2311_06277.isSchwarzDerivMap_schwarzExtremalThreeDeriv`,
  `Papers.arxiv_2311_06277.taylorCoeffZero_schwarzExtremalThreeDeriv_one` through
  `Papers.arxiv_2311_06277.taylorCoeffZero_schwarzExtremalThreeDeriv_seven`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology Complex

namespace Papers.arxiv_2311_06277

/-! ### Taylor coefficient API at the origin -/

section TaylorCoeffZero

private lemma contDiffAt_zero_of_differentiableOn_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) : ContDiffAt ℂ n f 0 :=
  ((hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt).of_le le_top

/-- Explicit formula for the second Taylor coefficient `taylorCoeffZero f 2 = f''(0) / 2`. -/
theorem taylorCoeffZero_two (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]
  norm_num

/-- Explicit formula for the third Taylor coefficient `taylorCoeffZero f 3 = f'''(0) / 6`. -/
theorem taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]
  norm_num

/-- Explicit formula for the fourth Taylor coefficient `taylorCoeffZero f 4 = f⁽⁴⁾(0) / 24`. -/
theorem taylorCoeffZero_four (f : ℂ → ℂ) :
    taylorCoeffZero f 4 = iteratedDeriv 4 f 0 / 24 := by
  rw [taylorCoeffZero_def]
  norm_num

/-- Functions agreeing in a neighborhood of `0` have the same Taylor coefficients at `0`. -/
theorem taylorCoeffZero_congr_nhds {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (n : ℕ) :
    taylorCoeffZero f n = taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, h.iteratedDeriv_eq]

/-- Functions agreeing on `Metric.ball 0 1` have the same Taylor coefficients at `0`. -/
theorem taylorCoeffZero_congr_ball {f g : ℂ → ℂ} (h : Set.EqOn f g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero f n = taylorCoeffZero g n :=
  taylorCoeffZero_congr_nhds (h.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
    n

/-- Additivity of `Complex.taylorCoeffZero` for holomorphic functions on `Metric.ball 0 1`. -/
theorem taylorCoeffZero_add {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z + g z) n = taylorCoeffZero f n + taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def,
    iteratedDeriv_fun_add (contDiffAt_zero_of_differentiableOn_ball hf n)
      (contDiffAt_zero_of_differentiableOn_ball hg n),
    add_div]

/-- Subtractivity of `Complex.taylorCoeffZero` for holomorphic functions on `Metric.ball 0 1`. -/
theorem taylorCoeffZero_sub {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z - g z) n = taylorCoeffZero f n - taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def,
    iteratedDeriv_fun_sub (contDiffAt_zero_of_differentiableOn_ball hf n)
      (contDiffAt_zero_of_differentiableOn_ball hg n),
    sub_div]

/-- Constant scalar multiplication of `Complex.taylorCoeffZero`. -/
theorem taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Negation of `Complex.taylorCoeffZero`. -/
theorem taylorCoeffZero_neg (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ -f z) n = -taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_fun_neg, neg_div]

/-- Taylor coefficients at `0` of a constant function. -/
theorem taylorCoeffZero_const (c : ℂ) (n : ℕ) :
    taylorCoeffZero (fun _ : ℂ ↦ c) n = if n = 0 then c else 0 := by
  rw [taylorCoeffZero_def, iteratedDeriv_const]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- Taylor coefficients at `0` of the identity function. -/
theorem taylorCoeffZero_id (n : ℕ) :
    taylorCoeffZero id n = if n = 1 then 1 else 0 := by
  rw [taylorCoeffZero_def, iteratedDeriv_id]
  by_cases hn0 : n = 0 <;> by_cases hn1 : n = 1 <;> simp [hn0, hn1]

/-- Taylor coefficients at `0` of the monomial `z ↦ z ^ m`. -/
theorem taylorCoeffZero_pow_id (m n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z ^ m) n = if n = m then 1 else 0 := by
  rw [taylorCoeffZero_def, iteratedDeriv_fun_pow_zero]
  split_ifs with hn
  · subst hn; exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · simp

/-- Cauchy product formula for `Complex.taylorCoeffZero` on `Metric.ball 0 1`. -/
theorem taylorCoeffZero_fun_mul {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  rw [taylorCoeffZero_def,
    iteratedDeriv_fun_mul (contDiffAt_zero_of_differentiableOn_ball hf n)
      (contDiffAt_zero_of_differentiableOn_ball hg n),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hni : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hns : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnc : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  simp only [taylorCoeffZero_def]
  rw [← hfac]
  field_simp [hni, hns, hnc]

/-- The zeroth Taylor coefficient of `z ↦ z * f z` vanishes. -/
theorem taylorCoeffZero_id_mul_zero (f : ℂ → ℂ) :
    taylorCoeffZero (fun z ↦ z * f z) 0 = 0 := by
  simp [taylorCoeffZero_zero]

/-- Shift formula for Taylor coefficients of `z ↦ z * f z` on `Metric.ball 0 1`. -/
theorem taylorCoeffZero_id_mul_succ {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (n : ℕ) : taylorCoeffZero (fun z ↦ z * f z) (n + 1) = taylorCoeffZero f n := by
  change taylorCoeffZero (fun z ↦ id z * f z) (n + 1) = taylorCoeffZero f n
  rw [taylorCoeffZero_fun_mul differentiableOn_id hf (n + 1)]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    rw [taylorCoeffZero_id, ite_eq_right hi, zero_mul]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- Taylor coefficients of `deriv f` in terms of shifted Taylor coefficients of `f`. -/
theorem taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = ((n : ℂ) + 1) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn]
  push_cast
  ring

/-- The zeroth Taylor coefficient of `z ↦ z * deriv ω z` vanishes. -/
theorem taylorCoeffZero_id_mul_deriv_zero (ω : ℂ → ℂ) :
    taylorCoeffZero (fun z ↦ z * deriv ω z) 0 = 0 :=
  taylorCoeffZero_id_mul_zero (deriv ω)

/-- Taylor coefficients of `z ↦ z * deriv ω z` for holomorphic `ω` on `Metric.ball 0 1`. -/
theorem taylorCoeffZero_id_mul_deriv_succ {ω : ℂ → ℂ}
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * deriv ω z) (n + 1) =
      ((n : ℂ) + 1) * taylorCoeffZero ω (n + 1) := by
  rw [taylorCoeffZero_id_mul_succ (hω.deriv isOpen_ball), taylorCoeffZero_deriv]

/-- Taylor coefficients of `dslope f 0` equal the shifted Taylor coefficients of `f` when `f 0 = 0`.
-/
theorem taylorCoeffZero_dslope_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (n : ℕ) :
    taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) := by
  have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  have heq : (fun z ↦ z * dslope f 0 z) = f := funext fun z ↦ by
    have h := sub_smul_dslope f 0 z
    rwa [sub_zero, smul_eq_mul, hf0, sub_zero] at h
  rw [← taylorCoeffZero_id_mul_succ hd n, heq]

/-- Convergent origin-vanishing Taylor series of a Schwarz map on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeffZero_isSchwarzMap {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero ω (n + 1) * z ^ (n + 1)) (ω z) := by
  have h := hasSum_taylorCoeffZero_mul_pow hω.differentiableOn hz
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [Finset.sum_range_one, taylorCoeffZero_zero, hω.map_zero] using h

end TaylorCoeffZero

/-! ### Holomorphic primitives on the open unit disc -/

section DiscPrimitive

/-- Canonical primitive of `g : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` anchored at `0`, defined via
`Complex.wedgeIntegral 0 z g`. -/
noncomputable def discPrimitive (g : ℂ → ℂ) (z : ℂ) : ℂ := Complex.wedgeIntegral 0 z g

/-- Definitional formula for `Complex.discPrimitive g`. -/
theorem discPrimitive_def (g : ℂ → ℂ) :
    discPrimitive g = fun z ↦ Complex.wedgeIntegral 0 z g := rfl

/-- Pointwise evaluation formula for `Complex.discPrimitive`. -/
@[simp, grind =]
theorem discPrimitive_apply (g : ℂ → ℂ) (z : ℂ) :
    discPrimitive g z = Complex.wedgeIntegral 0 z g := rfl

/-- `Complex.discPrimitive g` vanishes at the origin. -/
@[simp high]
theorem discPrimitive_zero (g : ℂ → ℂ) : discPrimitive g 0 = 0 := by
  rw [discPrimitive_apply, Complex.wedgeIntegral]
  simp

/-- Derivative of `Complex.discPrimitive g` on `Metric.ball (0 : ℂ) 1` for holomorphic `g`. -/
theorem hasDerivAt_discPrimitive {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : HasDerivAt (discPrimitive g) (g z) z :=
  hg.isConservativeOn.hasDerivAt_wedgeIntegral hg.continuousOn hz

/-- Holomorphicity of `Complex.discPrimitive g` on `Metric.ball (0 : ℂ) 1` for holomorphic `g`. -/
theorem differentiableOn_discPrimitive {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ (discPrimitive g) (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_discPrimitive hg hz).differentiableAt.differentiableWithinAt

/-- Pointwise `deriv` formula for `Complex.discPrimitive g` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_discPrimitive {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv (discPrimitive g) z = g z :=
  (hasDerivAt_discPrimitive hg hz).deriv

/-- The zeroth Taylor coefficient of `Complex.discPrimitive g` at `0` vanishes. -/
theorem taylorCoeffZero_discPrimitive_zero (g : ℂ → ℂ) :
    taylorCoeffZero (discPrimitive g) 0 = 0 := by
  rw [taylorCoeffZero_zero, discPrimitive_zero]

/-- Higher Taylor coefficients of `Complex.discPrimitive g` at `0` for holomorphic `g`. -/
theorem taylorCoeffZero_discPrimitive_succ {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (discPrimitive g) (n + 1) = taylorCoeffZero g n / ((n : ℂ) + 1) := by
  have hev : deriv (discPrimitive g) =ᶠ[𝓝 (0 : ℂ)] g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      fun _ hz ↦ deriv_discPrimitive hg hz
  have hmul : ((n : ℂ) + 1) * taylorCoeffZero (discPrimitive g) (n + 1) =
      taylorCoeffZero g n := by
    rw [← taylorCoeffZero_deriv, taylorCoeffZero_congr_nhds hev]
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (eq_div_iff_mul_eq hn).mpr (by rw [mul_comm]; exact hmul)

/-- Mean-value modulus bound `‖discPrimitive g z‖ ≤ ‖z‖` when `‖g‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`.
-/
theorem norm_discPrimitive_le_norm {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖discPrimitive g z‖ ≤ ‖z‖ := by
  have h := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw ↦ (hasDerivAt_discPrimitive hg hw).hasDerivWithinAt) hg_norm
    (mem_ball_self one_pos) hz
  simpa only [discPrimitive_zero, sub_zero, one_mul] using h

end DiscPrimitive

/-! ### The class $\mathcal{B}'_0$ of derivative-bounded Schwarz functions -/

section SchwarzDerivMap

/-- The class $\mathcal{B}'_0$ of holomorphic functions `ω` on `Metric.ball (0 : ℂ) 1` fixing `0`
with `‖deriv ω z‖ ≤ 1` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsSchwarzDerivMap (ω : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ ω 0 = 0 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1

/-- Definitional characterization of `Complex.IsSchwarzDerivMap`. -/
@[simp, grind =]
theorem isSchwarzDerivMap_iff {ω : ℂ → ℂ} :
    IsSchwarzDerivMap ω ↔
      DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ ω 0 = 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1 :=
  Iff.rfl

/-- Every function in `Complex.IsSchwarzDerivMap` is holomorphic on `Metric.ball 0 1`. -/
theorem IsSchwarzDerivMap.differentiableOn {ω : ℂ → ℂ} (hω : IsSchwarzDerivMap ω) :
    DifferentiableOn ℂ ω (Metric.ball 0 1) :=
  hω.1

/-- Every function in `Complex.IsSchwarzDerivMap` vanishes at `0`. -/
theorem IsSchwarzDerivMap.map_zero {ω : ℂ → ℂ} (hω : IsSchwarzDerivMap ω) : ω 0 = 0 :=
  hω.2.1

/-- Every function in `Complex.IsSchwarzDerivMap` satisfies `‖deriv ω z‖ ≤ 1` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzDerivMap.norm_deriv_le_one {ω : ℂ → ℂ} (hω : IsSchwarzDerivMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖deriv ω z‖ ≤ 1 :=
  hω.2.2 z hz

/-- Membership in `Complex.IsSchwarzDerivMap` is preserved by agreement on `Metric.ball 0 1`. -/
theorem IsSchwarzDerivMap.congr {ω₁ ω₂ : ℂ → ℂ} (hω : IsSchwarzDerivMap ω₁)
    (heq : Set.EqOn ω₁ ω₂ (Metric.ball 0 1)) : IsSchwarzDerivMap ω₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨hω.differentiableOn.congr heq.symm, (heq h0).symm.trans hω.map_zero, fun z hz ↦ ?_⟩
  rw [← (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  exact hω.norm_deriv_le_one hz

/-- If `ω` belongs to `Complex.IsSchwarzDerivMap`, then `z ↦ z * deriv ω z` belongs to
`Complex.IsSchwarzMap`. -/
theorem IsSchwarzDerivMap.isSchwarzMap_mul_deriv {ω : ℂ → ℂ} (hω : IsSchwarzDerivMap ω) :
    IsSchwarzMap (fun z ↦ z * deriv ω z) := by
  refine isSchwarzMap_iff.mpr
    ⟨differentiableOn_id.mul (hω.differentiableOn.deriv isOpen_ball), fun z hz ↦ ?_, zero_mul _⟩
  rw [mem_ball_zero_iff, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg z) (hω.norm_deriv_le_one hz)).trans_lt
    (mem_ball_zero_iff.mp hz)

/-- Inclusion $\mathcal{B}'_0 \subseteq \mathcal{B}_0$: every function in
`Complex.IsSchwarzDerivMap` belongs to `Complex.IsSchwarzMap`. -/
theorem IsSchwarzDerivMap.isSchwarzMap {ω : ℂ → ℂ} (hω : IsSchwarzDerivMap ω) :
    IsSchwarzMap ω := by
  refine isSchwarzMap_iff.mpr ⟨hω.differentiableOn, fun z hz ↦ ?_, hω.map_zero⟩
  have hbound := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
    (fun w hw ↦ hω.norm_deriv_le_one hw) (mem_ball_self one_pos) hz
  rw [hω.map_zero, sub_zero, sub_zero, one_mul] at hbound
  exact mem_ball_zero_iff.mpr (hbound.trans_lt (mem_ball_zero_iff.mp hz))

/-- A holomorphic primitive on `Metric.ball 0 1` of a function bounded by `1` belongs to
`Complex.IsSchwarzDerivMap`. -/
theorem isSchwarzDerivMap_discPrimitive {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) :
    IsSchwarzDerivMap (discPrimitive g) :=
  ⟨differentiableOn_discPrimitive hg, discPrimitive_zero g, fun z hz ↦ by
    rw [deriv_discPrimitive hg hz]; exact hg_norm z hz⟩

/-- Positive witness: the constant zero function belongs to `Complex.IsSchwarzDerivMap`. -/
theorem isSchwarzDerivMap_zero : IsSchwarzDerivMap (fun _ ↦ 0) :=
  ⟨differentiableOn_const 0, rfl, fun _ _ ↦ by simp⟩

/-- Positive witness: the identity map belongs to `Complex.IsSchwarzDerivMap`. -/
theorem isSchwarzDerivMap_id : IsSchwarzDerivMap id :=
  ⟨differentiableOn_id, rfl, fun _ _ ↦ by simp⟩

/-- Positive witness: `z ↦ z ^ 2 / 2` belongs to `Complex.IsSchwarzDerivMap`. -/
theorem isSchwarzDerivMap_half_sq : IsSchwarzDerivMap (fun z : ℂ ↦ z ^ 2 / 2) := by
  have hd : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := fun z ↦
    ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by simp)
  refine ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt, by simp, fun z hz ↦ ?_⟩
  rw [(hd z).deriv]
  exact (mem_ball_zero_iff.mp hz).le

/-- The monomial `z ↦ z ^ 2` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_z_sq : IsSchwarzMap (fun z : ℂ ↦ z ^ 2) := by
  refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow 2, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff, norm_pow]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- Separation witness ($\mathcal{B}'_0 \subsetneq \mathcal{B}_0$): `z ↦ z ^ 2` does not belong
to `Complex.IsSchwarzDerivMap`. -/
theorem not_isSchwarzDerivMap_z_sq : ¬ IsSchwarzDerivMap (fun z : ℂ ↦ z ^ 2) := by
  intro h
  have hz : (3 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hle := h.norm_deriv_le_one hz
  have hd : deriv (fun w : ℂ ↦ w ^ 2) (3 / 4 : ℂ) = 3 / 2 :=
    (hasDerivAt_pow 2 (3 / 4 : ℂ)).deriv.trans (by norm_num)
  rw [hd] at hle
  norm_num at hle

end SchwarzDerivMap

/-! ### Extremal functions in $\mathcal{B}'_0$ -/

section ExtremalFunctions

private lemma one_add_ofReal_mul_ne_zero {a : ℝ} (ha : |a| ≤ 1) {u : ℂ} (hu : ‖u‖ < 1) :
    1 + (a : ℂ) * u ≠ 0 := by
  have hlt : ‖-(a : ℂ) * u‖ < 1 := by
    rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg u) ha).trans_lt hu
  simpa [sub_eq_add_neg, neg_mul] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero

private lemma norm_ofReal_add_div_one_add_mul_le_one {a : ℝ} (ha : |a| ≤ 1) {u : ℂ}
    (hu : ‖u‖ < 1) : ‖((a : ℂ) + u) / (1 + (a : ℂ) * u)‖ ≤ 1 := by
  have hden : 1 + (a : ℂ) * u ≠ 0 := one_add_ofReal_mul_ne_zero ha hu
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
  have hdiff : normSq (1 + (a : ℂ) * u) - normSq ((a : ℂ) + u) =
      (1 - a ^ 2) * (1 - normSq u) := by
    simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
      ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [abs_le.mp ha]
  have hu2 : 0 ≤ 1 - normSq u := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg u]
  have hnsq : normSq ((a : ℂ) + u) ≤ normSq (1 + (a : ℂ) * u) := by
    linarith [mul_nonneg ha2 hu2]
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hnsq
  nlinarith [norm_nonneg ((a : ℂ) + u), norm_nonneg (1 + (a : ℂ) * u)]

private noncomputable def moebiusRealCoeff (a : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then (a : ℂ) else (1 - (a : ℂ) ^ 2) * (-(a : ℂ)) ^ (n - 1)

private lemma hasSum_ofReal_add_div_one_add_mul {a : ℝ} (ha : |a| ≤ 1) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ ↦ moebiusRealCoeff a n * u ^ n) (((a : ℂ) + u) / (1 + (a : ℂ) * u)) := by
  have hden : 1 + (a : ℂ) * u ≠ 0 := one_add_ofReal_mul_ne_zero ha hu
  have hlt : ‖-(a : ℂ) * u‖ < 1 := by
    rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg u) ha).trans_lt hu
  have hgeom : HasSum (fun k : ℕ ↦ ((1 - (a : ℂ) ^ 2) * u) * (-(a : ℂ) * u) ^ k)
      (((1 - (a : ℂ) ^ 2) * u) * (1 + (a : ℂ) * u)⁻¹) := by
    have h0 := (hasSum_geometric_of_norm_lt_one hlt).mul_left ((1 - (a : ℂ) ^ 2) * u)
    simpa [sub_eq_add_neg, neg_mul] using h0
  have hval : ((a : ℂ) + u) / (1 + (a : ℂ) * u) -
      ∑ i ∈ Finset.range 1, moebiusRealCoeff a i * u ^ i =
      ((1 - (a : ℂ) ^ 2) * u) * (1 + (a : ℂ) * u)⁻¹ := by
    simp only [Finset.sum_range_one, moebiusRealCoeff, ↓reduceIte, pow_zero, mul_one]
    field_simp [hden]
    ring
  refine (hasSum_nat_add_iff' (f := fun n : ℕ ↦ moebiusRealCoeff a n * u ^ n) 1).mp ?_
  rw [hval]
  refine hgeom.congr_fun fun k ↦ ?_
  simp only [moebiusRealCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [mul_pow, pow_succ]
  ring

/-- The cubic extremal function $\omega_1(z) = z^3 / 3$ in $\mathcal{B}'_0$. -/
def schwarzExtremalCube (z : ℂ) : ℂ := z ^ 3 / 3

/-- Definitional formula for `Complex.schwarzExtremalCube`. -/
theorem schwarzExtremalCube_def : schwarzExtremalCube = fun z ↦ z ^ 3 / 3 := rfl

/-- Pointwise evaluation formula for `Complex.schwarzExtremalCube`. -/
@[simp, grind =]
theorem schwarzExtremalCube_apply (z : ℂ) : schwarzExtremalCube z = z ^ 3 / 3 := rfl

/-- `Complex.schwarzExtremalCube` belongs to `Complex.IsSchwarzDerivMap`. -/
theorem isSchwarzDerivMap_schwarzExtremalCube : IsSchwarzDerivMap schwarzExtremalCube := by
  have hd : ∀ z : ℂ, HasDerivAt schwarzExtremalCube (z ^ 2) z := fun z ↦ by
    rw [schwarzExtremalCube_def]
    exact ((hasDerivAt_pow 3 z).div_const 3).congr_deriv (by simp)
  refine ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt, by simp, fun z hz ↦ ?_⟩
  rw [(hd z).deriv, norm_pow]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- General Taylor coefficient formula at `0` for `Complex.schwarzExtremalCube`. -/
theorem taylorCoeffZero_schwarzExtremalCube (n : ℕ) :
    taylorCoeffZero schwarzExtremalCube n = if n = 3 then 1 / 3 else 0 := by
  have hfun : schwarzExtremalCube = fun z : ℂ ↦ (1 / 3 : ℂ) * z ^ 3 := by
    ext z; simp [div_eq_mul_inv, mul_comm]
  rw [hfun, taylorCoeffZero_const_mul, taylorCoeffZero_pow_id]
  split_ifs <;> ring

/-- Zeroth Taylor coefficient at `0` of `Complex.schwarzExtremalCube`. -/
theorem taylorCoeffZero_schwarzExtremalCube_zero :
    taylorCoeffZero schwarzExtremalCube 0 = 0 := by
  rw [taylorCoeffZero_schwarzExtremalCube]
  norm_num

/-- First Taylor coefficient at `0` of `Complex.schwarzExtremalCube`. -/
theorem taylorCoeffZero_schwarzExtremalCube_one :
    taylorCoeffZero schwarzExtremalCube 1 = 0 := by
  rw [taylorCoeffZero_schwarzExtremalCube]
  norm_num

/-- Second Taylor coefficient at `0` of `Complex.schwarzExtremalCube`. -/
theorem taylorCoeffZero_schwarzExtremalCube_two :
    taylorCoeffZero schwarzExtremalCube 2 = 0 := by
  rw [taylorCoeffZero_schwarzExtremalCube]
  norm_num

/-- Third Taylor coefficient at `0` of `Complex.schwarzExtremalCube`. -/
theorem taylorCoeffZero_schwarzExtremalCube_three :
    taylorCoeffZero schwarzExtremalCube 3 = 1 / 3 := by
  rw [taylorCoeffZero_schwarzExtremalCube]
  norm_num

/-- Fourth Taylor coefficient at `0` of `Complex.schwarzExtremalCube`. -/
theorem taylorCoeffZero_schwarzExtremalCube_four :
    taylorCoeffZero schwarzExtremalCube 4 = 0 := by
  rw [taylorCoeffZero_schwarzExtremalCube]
  norm_num

/-- The second-order extremal function $\omega_2(a; z) = \int_0^z \frac{a + t}{1 + a t}\,dt$. -/
noncomputable def schwarzExtremalTwoDeriv (a : ℝ) (z : ℂ) : ℂ :=
  discPrimitive (fun t ↦ ((a : ℂ) + t) / (1 + (a : ℂ) * t)) z

/-- Definitional formula for `Complex.schwarzExtremalTwoDeriv a`. -/
theorem schwarzExtremalTwoDeriv_def (a : ℝ) :
    schwarzExtremalTwoDeriv a =
      fun z ↦ discPrimitive (fun t ↦ ((a : ℂ) + t) / (1 + (a : ℂ) * t)) z := rfl

/-- Pointwise evaluation formula for `Complex.schwarzExtremalTwoDeriv`. -/
@[simp, grind =]
theorem schwarzExtremalTwoDeriv_apply (a : ℝ) (z : ℂ) :
    schwarzExtremalTwoDeriv a z =
      discPrimitive (fun t ↦ ((a : ℂ) + t) / (1 + (a : ℂ) * t)) z := rfl

private lemma differentiableOn_twoDerivIntegrand {a : ℝ} (ha : |a| ≤ 1) :
    DifferentiableOn ℂ (fun t ↦ ((a : ℂ) + t) / (1 + (a : ℂ) * t)) (Metric.ball 0 1) :=
  ((differentiableOn_const (a : ℂ)).add differentiableOn_id).div
    ((differentiableOn_const (1 : ℂ)).add
      ((differentiableOn_const (a : ℂ)).mul differentiableOn_id))
    fun _ ht ↦ one_add_ofReal_mul_ne_zero ha (mem_ball_zero_iff.mp ht)

/-- For `|a| ≤ 1`, `Complex.schwarzExtremalTwoDeriv a` belongs to `Complex.IsSchwarzDerivMap`. -/
theorem isSchwarzDerivMap_schwarzExtremalTwoDeriv {a : ℝ} (ha : |a| ≤ 1) :
    IsSchwarzDerivMap (schwarzExtremalTwoDeriv a) :=
  (isSchwarzDerivMap_discPrimitive (differentiableOn_twoDerivIntegrand ha)
    fun _ ht ↦ norm_ofReal_add_div_one_add_mul_le_one ha (mem_ball_zero_iff.mp ht)).congr
    fun _ _ ↦ rfl

/-- At `a = 0`, `Complex.schwarzExtremalTwoDeriv 0` agrees with `z ↦ z ^ 2 / 2` on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_schwarzExtremalTwoDeriv_zero :
    Set.EqOn (schwarzExtremalTwoDeriv 0) (fun z ↦ z ^ 2 / 2) (Metric.ball 0 1) := by
  have hdiff1 : DifferentiableOn ℂ (schwarzExtremalTwoDeriv 0) (Metric.ball 0 1) :=
    (isSchwarzDerivMap_schwarzExtremalTwoDeriv (by norm_num)).differentiableOn
  have hdiff2 : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2 / 2) (Metric.ball 0 1) :=
    (isSchwarzDerivMap_half_sq).differentiableOn
  refine isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) 1).isPreconnected hdiff1 hdiff2
    (fun z hz ↦ ?_) (mem_ball_self one_pos) ?_
  · have hd1 : deriv (schwarzExtremalTwoDeriv 0) z = z := by
      rw [schwarzExtremalTwoDeriv_def,
        deriv_discPrimitive (differentiableOn_twoDerivIntegrand (by norm_num)) hz]
      simp
    have hd2 : deriv (fun w : ℂ ↦ w ^ 2 / 2) z = z :=
      (((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by simp)).deriv
    rw [hd1, hd2]
  · rw [schwarzExtremalTwoDeriv_apply, discPrimitive_zero]
    norm_num

/-- Zeroth Taylor coefficient at `0` of `Complex.schwarzExtremalTwoDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalTwoDeriv_zero (a : ℝ) :
    taylorCoeffZero (schwarzExtremalTwoDeriv a) 0 = 0 := by
  rw [schwarzExtremalTwoDeriv_def, taylorCoeffZero_discPrimitive_zero]

/-- General positive-order Taylor coefficient formula at `0` for
`Complex.schwarzExtremalTwoDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalTwoDeriv_succ {a : ℝ} (ha : |a| ≤ 1) (n : ℕ) :
    taylorCoeffZero (schwarzExtremalTwoDeriv a) (n + 1) =
      (if n = 0 then (a : ℂ) else (1 - (a : ℂ) ^ 2) * (-(a : ℂ)) ^ (n - 1)) / ((n : ℂ) + 1) := by
  rw [schwarzExtremalTwoDeriv_def,
    taylorCoeffZero_discPrimitive_succ (differentiableOn_twoDerivIntegrand ha) n]
  congr 1
  exact taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ ht ↦ hasSum_ofReal_add_div_one_add_mul ha (mem_ball_zero_iff.mp ht)) n

/-- First Taylor coefficient at `0` of `Complex.schwarzExtremalTwoDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalTwoDeriv_one {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalTwoDeriv a) 1 = (a : ℂ) := by
  rw [taylorCoeffZero_schwarzExtremalTwoDeriv_succ ha 0]
  norm_num

/-- Second Taylor coefficient at `0` of `Complex.schwarzExtremalTwoDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalTwoDeriv_two {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalTwoDeriv a) 2 = (1 - (a : ℂ) ^ 2) / 2 := by
  rw [taylorCoeffZero_schwarzExtremalTwoDeriv_succ ha 1]
  norm_num

/-- Third Taylor coefficient at `0` of `Complex.schwarzExtremalTwoDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalTwoDeriv_three {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalTwoDeriv a) 3 = -(a : ℂ) * (1 - (a : ℂ) ^ 2) / 3 := by
  rw [taylorCoeffZero_schwarzExtremalTwoDeriv_succ ha 2]
  norm_num
  ring

/-- The third-order extremal function $\omega_3(a; z) = \int_0^z \frac{a + t^3}{1 + a t^3}\,dt$. -/
noncomputable def schwarzExtremalThreeDeriv (a : ℝ) (z : ℂ) : ℂ :=
  discPrimitive (fun t ↦ ((a : ℂ) + t ^ 3) / (1 + (a : ℂ) * t ^ 3)) z

/-- Definitional formula for `Complex.schwarzExtremalThreeDeriv a`. -/
theorem schwarzExtremalThreeDeriv_def (a : ℝ) :
    schwarzExtremalThreeDeriv a =
      fun z ↦ discPrimitive (fun t ↦ ((a : ℂ) + t ^ 3) / (1 + (a : ℂ) * t ^ 3)) z := rfl

/-- Pointwise evaluation formula for `Complex.schwarzExtremalThreeDeriv`. -/
@[simp, grind =]
theorem schwarzExtremalThreeDeriv_apply (a : ℝ) (z : ℂ) :
    schwarzExtremalThreeDeriv a z =
      discPrimitive (fun t ↦ ((a : ℂ) + t ^ 3) / (1 + (a : ℂ) * t ^ 3)) z := rfl

private lemma norm_cube_lt_one {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) : ‖t ^ 3‖ < 1 := by
  rw [norm_pow]
  have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  exact pow_lt_one₀ (norm_nonneg t) ht1 (by decide)

private lemma differentiableOn_threeDerivIntegrand {a : ℝ} (ha : |a| ≤ 1) :
    DifferentiableOn ℂ (fun t ↦ ((a : ℂ) + t ^ 3) / (1 + (a : ℂ) * t ^ 3)) (Metric.ball 0 1) :=
  ((differentiableOn_const (a : ℂ)).add (differentiableOn_id.pow 3)).div
    ((differentiableOn_const (1 : ℂ)).add
      ((differentiableOn_const (a : ℂ)).mul (differentiableOn_id.pow 3)))
    fun _ ht ↦ one_add_ofReal_mul_ne_zero ha (norm_cube_lt_one ht)

/-- For `|a| ≤ 1`, `Complex.schwarzExtremalThreeDeriv a` belongs to `Complex.IsSchwarzDerivMap`. -/
theorem isSchwarzDerivMap_schwarzExtremalThreeDeriv {a : ℝ} (ha : |a| ≤ 1) :
    IsSchwarzDerivMap (schwarzExtremalThreeDeriv a) :=
  (isSchwarzDerivMap_discPrimitive (differentiableOn_threeDerivIntegrand ha)
    fun _ ht ↦ norm_ofReal_add_div_one_add_mul_le_one ha (norm_cube_lt_one ht)).congr
    fun _ _ ↦ rfl

private lemma hasSum_threeDerivIntegrand {a : ℝ} (ha : |a| ≤ 1) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (if 3 ∣ n then moebiusRealCoeff a (n / 3) else 0) * t ^ n)
      (((a : ℂ) + t ^ 3) / (1 + (a : ℂ) * t ^ 3)) := by
  have hs := hasSum_ofReal_add_div_one_add_mul ha (norm_cube_lt_one ht)
  have hinj : Function.Injective fun k : ℕ ↦ 3 * k := mul_right_injective₀ (by decide)
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp (hs.congr_fun fun k ↦ ?_)
  · split_ifs with h
    · exact absurd ⟨n / 3, Nat.mul_div_cancel' h⟩ hn
    · exact zero_mul _
  · simp [Nat.mul_div_cancel_left _ (by decide : 0 < 3), ← pow_mul]

/-- Zeroth Taylor coefficient at `0` of `Complex.schwarzExtremalThreeDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalThreeDeriv_zero (a : ℝ) :
    taylorCoeffZero (schwarzExtremalThreeDeriv a) 0 = 0 := by
  rw [schwarzExtremalThreeDeriv_def, taylorCoeffZero_discPrimitive_zero]

/-- General positive-order Taylor coefficient formula at `0` for
`Complex.schwarzExtremalThreeDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalThreeDeriv_succ {a : ℝ} (ha : |a| ≤ 1) (n : ℕ) :
    taylorCoeffZero (schwarzExtremalThreeDeriv a) (n + 1) =
      (if 3 ∣ n then
          if n / 3 = 0 then (a : ℂ) else (1 - (a : ℂ) ^ 2) * (-(a : ℂ)) ^ (n / 3 - 1)
        else 0) / ((n : ℂ) + 1) := by
  rw [schwarzExtremalThreeDeriv_def,
    taylorCoeffZero_discPrimitive_succ (differentiableOn_threeDerivIntegrand ha) n]
  congr 1
  exact taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ ht ↦ hasSum_threeDerivIntegrand ha ht) n

/-- First Taylor coefficient at `0` of `Complex.schwarzExtremalThreeDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalThreeDeriv_one {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalThreeDeriv a) 1 = (a : ℂ) := by
  rw [taylorCoeffZero_schwarzExtremalThreeDeriv_succ ha 0]
  norm_num

/-- Second Taylor coefficient at `0` of `Complex.schwarzExtremalThreeDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalThreeDeriv_two {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalThreeDeriv a) 2 = 0 := by
  rw [taylorCoeffZero_schwarzExtremalThreeDeriv_succ ha 1]
  norm_num

/-- Third Taylor coefficient at `0` of `Complex.schwarzExtremalThreeDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalThreeDeriv_three {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalThreeDeriv a) 3 = 0 := by
  rw [taylorCoeffZero_schwarzExtremalThreeDeriv_succ ha 2]
  norm_num

/-- Fourth Taylor coefficient at `0` of `Complex.schwarzExtremalThreeDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalThreeDeriv_four {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalThreeDeriv a) 4 = (1 - (a : ℂ) ^ 2) / 4 := by
  rw [taylorCoeffZero_schwarzExtremalThreeDeriv_succ ha 3]
  norm_num

/-- Fifth Taylor coefficient at `0` of `Complex.schwarzExtremalThreeDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalThreeDeriv_five {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalThreeDeriv a) 5 = 0 := by
  rw [taylorCoeffZero_schwarzExtremalThreeDeriv_succ ha 4]
  norm_num

/-- Sixth Taylor coefficient at `0` of `Complex.schwarzExtremalThreeDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalThreeDeriv_six {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalThreeDeriv a) 6 = 0 := by
  rw [taylorCoeffZero_schwarzExtremalThreeDeriv_succ ha 5]
  norm_num

/-- Seventh Taylor coefficient at `0` of `Complex.schwarzExtremalThreeDeriv a`. -/
theorem taylorCoeffZero_schwarzExtremalThreeDeriv_seven {a : ℝ} (ha : |a| ≤ 1) :
    taylorCoeffZero (schwarzExtremalThreeDeriv a) 7 = -(a : ℂ) * (1 - (a : ℂ) ^ 2) / 7 := by
  rw [taylorCoeffZero_schwarzExtremalThreeDeriv_succ ha 6]
  norm_num
  ring

end ExtremalFunctions

end Papers.arxiv_2311_06277
