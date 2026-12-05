module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpon Jairuk, Sikarin Yoo-Kong,
   "One-parameter discrete-time Calogero-Moser system", arXiv:2305.18168 (v1),
   https://arxiv.org/abs/2305.18168v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2305_18168.LaxSystem
public import Papers.arxiv_2305_18168.AppendixRSDet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Lagrangians, Euler–Lagrange Equations, and Plaquette Closure

This module formalizes Section 1 (`\label{CR1}`, Figs. `\ref{F0}`, `\ref{F1}`,
and the unscaled `λ → 0` behavior of Eq. 1.4) and Section 3 (Eqs. `\label{OCM51}`–`\label{OCM78}`)
of Umpon Jairuk and Sikarin Yoo-Kong, *One-parameter discrete-time Calogero-Moser system*
(`arXiv:2305.18168v1`).

## Main declarations

- `centerOfMass`, `discreteLagrangian`, `plaquetteClosureResidual`, `latticeAction2D`:
  the centre-of-mass coordinate `Ξ`, the one-parameter discrete-time Lagrangians `L_n, L_m`,
  the 2D plaquette closure residual, and the discrete action on 2D lattice paths.
- `latticeAction2D_cornerSwap`, `latticeAction2D_cornerSwap_iff`: equivalence of the local
  corner variation `δS = S' - S = 0` and vanishing `plaquetteClosureResidual`.
- `hasDerivAt_discreteLagrangian_curr`, `hasDerivAt_discreteLagrangian_next`,
  `discreteEulerLagrange_iff_oneParamDiscreteCM`,
  `discreteEulerLagrange_forward_iff_oneParamDiscreteCM`:
  the discrete Euler–Lagrange equations `\label{OCM53}`, `\label{OCM54}` yield
  `oneParamDiscreteCMEq` (and generalize with `p_curr - p_prev`).
- `plaquetteClosureResidual_boundary_eq_zero`, `plaquetteClosureResidual_rigidShift_eq_zero`,
  `plaquetteClosureResidual_logNormDetRS_eq`, `plaquetteClosureResidual_of_commuting_det`,
  `plaquetteClosureResidual_of_commuting_normDet`,
  `plaquetteClosureResidual_of_commuting_rsNormDet`:
  exact closure on boundary terms, rigid shifts, and commuting invertible `M_RS` plaquettes
  over `ℂ`.
- `tendsto_discreteRationalRS_unscaled_zero`: confirms `main.tex:418` requires rescaling
  `(xt, xut)` with `λ` by showing that a fixed trajectory of `standardDiscreteCMEq` fails
  `discreteRationalRSEq` along `𝓝[≠] 0` (`1 ≠ 10 / 11` at `i = 0` and `1 ≠ -2 / 3` at `i = 1`).
- `ocm78_nonrigid_plaquette_nonvacuous`, `ocm78_closure_false`, `rsTemporalMatrix_OCM77_false`:
  Case-2 counterexamples on a genuine `OCM4`-compatible non-rigid `N = 2` plaquette refuting
  universal closure `\label{OCM78}` and the `ℂ` matrix relation `\label{OCM77}` for all
  choices of auxiliary weights satisfying the eight plaquette square equations.

## Source correspondence

- `main.tex`, Section 1 (`main.tex:416–491`, Eqs. 1.4, Figs. `\ref{F0}`, `\ref{F1}`) and Section
  3 (`main.tex:613–661`,
  Eqs. `\label{OCM51}`–`\label{OCM78}`).

## Formalization Notes

- Eq. `\label{OCM77}` (`M̂_RS N_RS = Ñ_RS M_RS`) fails on genuine `OCM4`-compatible non-rigid
  trajectories of `oneParamDiscreteCMEq` over `ℂ` for every choice of auxiliary edge weights
  satisfying all eight `rsAuxSq` / `rsAuxNextSq` equations (`rsTemporalMatrix_OCM77_false`).
- Eq. `\label{OCM78}` (`plaquetteClosureResidual = 0`) does not hold on general `OCM4`-compatible
  non-rigid trajectories satisfying `oneParamDiscreteCMEq` and `\label{OCM41}`/`\label{OCM43}`,
  even though standard (`λ = 0`) Calogero–Moser closure vanishes (`ocm78_closure_false`, yielding
  `Real.log (859775 / 1198553) ≠ 0` for all `p, q : ℝ`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_18168

section Definitions

/-- Centre-of-mass coordinate `Ξ = ∑ i, x i` (`main.tex:635`). -/
def centerOfMass {K : Type*} [AddCommMonoid K] (N : ℕ) (x : Fin N → K) : K :=
  ∑ i : Fin N, x i

/-- Definitional unfolding of `centerOfMass`. -/
theorem centerOfMass_def {K : Type*} [AddCommMonoid K] (N : ℕ) :
    (centerOfMass N : (Fin N → K) → K) = fun x ↦ ∑ i : Fin N, x i := by
  rfl

/-- Evaluation of `centerOfMass`. -/
@[simp]
theorem centerOfMass_apply {K : Type*} [AddCommMonoid K] (N : ℕ) (x : Fin N → K) :
    centerOfMass N x = ∑ i : Fin N, x i := by
  rfl

/-- Discrete-time Lagrangian `L_n(x, x̃)` or `L_m(x, x̂)` of the one-parameter discrete-time
Calogero–Moser system (Eqs. `\label{OCM51}`). -/
noncomputable def discreteLagrangian (N : ℕ) (lam p : ℝ) (x xt : Fin N → ℝ) : ℝ :=
  -∑ i : Fin N, ∑ j : Fin N, Real.log |x i - xt j| +
    ∑ i : Fin N, ∑ j : Fin N, Real.log |x i - x j + lam| +
    p * (centerOfMass N x - centerOfMass N xt)

/-- Definitional unfolding of `discreteLagrangian`. -/
theorem discreteLagrangian_def (N : ℕ) (lam p : ℝ) :
    discreteLagrangian N lam p = fun x xt ↦
      -∑ i : Fin N, ∑ j : Fin N, Real.log |x i - xt j| +
        ∑ i : Fin N, ∑ j : Fin N, Real.log |x i - x j + lam| +
        p * (centerOfMass N x - centerOfMass N xt) := by
  rfl

/-- Evaluation of `discreteLagrangian`. -/
@[simp]
theorem discreteLagrangian_apply (N : ℕ) (lam p : ℝ) (x xt : Fin N → ℝ) :
    discreteLagrangian N lam p x xt =
      -∑ i : Fin N, ∑ j : Fin N, Real.log |x i - xt j| +
        ∑ i : Fin N, ∑ j : Fin N, Real.log |x i - x j + lam| +
        p * (centerOfMass N x - centerOfMass N xt) := by
  rfl

/-- Plaquette closure residual `L_n(x̂, x̂̃) - L_n(x, x̃) - L_m(x̃, x̂̃) + L_m(x, x̂)`
for a 2D lattice plaquette `(x, x̃, x̂, x̂̃)` (Eqs. `\label{CR1}`). -/
def plaquetteClosureResidual {N : ℕ} (Ln Lm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x xt xh xth : Fin N → ℝ) : ℝ :=
  Ln xh xth - Ln x xt - Lm xt xth + Lm x xh

/-- Definitional unfolding of `plaquetteClosureResidual`. -/
theorem plaquetteClosureResidual_def {N : ℕ} (Ln Lm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) :
    plaquetteClosureResidual Ln Lm = fun x xt xh xth ↦
      Ln xh xth - Ln x xt - Lm xt xth + Lm x xh := by
  rfl

/-- Evaluation of `plaquetteClosureResidual`. -/
@[simp]
theorem plaquetteClosureResidual_apply {N : ℕ} (Ln Lm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x xt xh xth : Fin N → ℝ) :
    plaquetteClosureResidual Ln Lm x xt xh xth =
      Ln xh xth - Ln x xt - Lm xt xth + Lm x xh := by
  rfl

/-- Discrete action along a 2D lattice curve starting at `start` with elementary steps
`false` (`+ (1, 0)` in `n`) and `true` (`+ (0, 1)` in `m`) (`main.tex:428–432`). -/
def latticeAction2D {N : ℕ} (Ln Lm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x : ℤ × ℤ → Fin N → ℝ) : ℤ × ℤ → List Bool → ℝ
  | _, [] => 0
  | pos, false :: rest =>
      Ln (x pos) (x (pos.1 + 1, pos.2)) + latticeAction2D Ln Lm x (pos.1 + 1, pos.2) rest
  | pos, true :: rest =>
      Lm (x pos) (x (pos.1, pos.2 + 1)) + latticeAction2D Ln Lm x (pos.1, pos.2 + 1) rest

/-- Empty-path evaluation of `latticeAction2D`. -/
@[simp]
theorem latticeAction2D_nil {N : ℕ} (Ln Lm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x : ℤ × ℤ → Fin N → ℝ) (pos : ℤ × ℤ) :
    latticeAction2D Ln Lm x pos [] = 0 := by
  rfl

/-- `n`-step (`false`) evaluation of `latticeAction2D`. -/
@[simp]
theorem latticeAction2D_cons_false {N : ℕ} (Ln Lm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x : ℤ × ℤ → Fin N → ℝ) (pos : ℤ × ℤ) (rest : List Bool) :
    latticeAction2D Ln Lm x pos (false :: rest) =
      Ln (x pos) (x (pos.1 + 1, pos.2)) + latticeAction2D Ln Lm x (pos.1 + 1, pos.2) rest := by
  rfl

/-- `m`-step (`true`) evaluation of `latticeAction2D`. -/
@[simp]
theorem latticeAction2D_cons_true {N : ℕ} (Ln Lm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x : ℤ × ℤ → Fin N → ℝ) (pos : ℤ × ℤ) (rest : List Bool) :
    latticeAction2D Ln Lm x pos (true :: rest) =
      Lm (x pos) (x (pos.1, pos.2 + 1)) + latticeAction2D Ln Lm x (pos.1, pos.2 + 1) rest := by
  rfl

/-- Swapping a `[true, false]` corner (`Γ`: `x → x̂ → x̂̃`) for `[false, true]`
(`Γ'`: `x → x̃ → x̂̃`) changes the discrete action `S(Γ) - S(Γ')` by the exact
`plaquetteClosureResidual` (Figs. `\ref{F0}`, `\ref{F1}`, Eq. `\label{CR1}`). -/
theorem latticeAction2D_cornerSwap {N : ℕ} (Ln Lm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x : ℤ × ℤ → Fin N → ℝ) (start : ℤ × ℤ) (rest : List Bool) :
    latticeAction2D Ln Lm x start (true :: false :: rest) -
        latticeAction2D Ln Lm x start (false :: true :: rest) =
      plaquetteClosureResidual Ln Lm (x start) (x (start.1 + 1, start.2))
        (x (start.1, start.2 + 1)) (x (start.1 + 1, start.2 + 1)) := by
  simp only [latticeAction2D_cons_true, latticeAction2D_cons_false, plaquetteClosureResidual_apply]
  have h1 : ((start.1, start.2 + 1).1 + 1, (start.1, start.2 + 1).2) =
      (start.1 + 1, start.2 + 1) := rfl
  have h2 : ((start.1 + 1, start.2).1, (start.1 + 1, start.2).2 + 1) =
      (start.1 + 1, start.2 + 1) := rfl
  rw [h1, h2]
  ring

/-- Local corner variation `δS = 0` holds if and only if the plaquette closure residual
vanishes (Eqs. `\label{CR1}`). -/
theorem latticeAction2D_cornerSwap_iff {N : ℕ} (Ln Lm : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x : ℤ × ℤ → Fin N → ℝ) (start : ℤ × ℤ) (rest : List Bool) :
    latticeAction2D Ln Lm x start (false :: true :: rest) =
        latticeAction2D Ln Lm x start (true :: false :: rest) ↔
      plaquetteClosureResidual Ln Lm (x start) (x (start.1 + 1, start.2))
        (x (start.1, start.2 + 1)) (x (start.1 + 1, start.2 + 1)) = 0 := by
  rw [← latticeAction2D_cornerSwap Ln Lm x start rest, sub_eq_zero, eq_comm]

end Definitions

section DiscreteEulerLagrange

private lemma hasDerivAt_log_abs_sub (c a : ℝ) (h : a - c ≠ 0) :
    HasDerivAt (fun q : ℝ ↦ Real.log |q - c|) (a - c)⁻¹ a := by
  have heq : (fun q : ℝ ↦ Real.log |q - c|) = fun q : ℝ ↦ Real.log (q - c) := by
    funext q; exact Real.log_abs (q - c)
  rw [heq]
  have hd : HasDerivAt (fun q : ℝ ↦ q - c) 1 a := (hasDerivAt_id a).sub_const c
  simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_log h).comp a hd

private lemma hasDerivAt_log_abs_const_sub (c a : ℝ) (h : c - a ≠ 0) :
    HasDerivAt (fun q : ℝ ↦ Real.log |c - q|) (-(c - a)⁻¹) a := by
  have heq : (fun q : ℝ ↦ Real.log |c - q|) = fun q : ℝ ↦ Real.log (c - q) := by
    funext q; exact Real.log_abs (c - q)
  rw [heq]
  have hid : HasDerivAt (fun q : ℝ ↦ q) 1 a := hasDerivAt_id a
  have hd : HasDerivAt (fun q : ℝ ↦ c - q) (-1) a := hid.const_sub c
  simpa only [Function.comp_def, mul_neg, mul_one] using (Real.hasDerivAt_log h).comp a hd

private lemma hasDerivAt_log_abs_add_const_sub (c lam a : ℝ) (h : c - a + lam ≠ 0) :
    HasDerivAt (fun q : ℝ ↦ Real.log |c - q + lam|) (a - c - lam)⁻¹ a := by
  have heq : (fun q : ℝ ↦ Real.log |c - q + lam|) = fun q : ℝ ↦ Real.log (c - q + lam) := by
    funext q; exact Real.log_abs (c - q + lam)
  rw [heq]
  have hid : HasDerivAt (fun q : ℝ ↦ q) 1 a := hasDerivAt_id a
  have hd : HasDerivAt (fun q : ℝ ↦ c - q + lam) (-1) a := (hid.const_sub c).add_const lam
  have hcomp := (Real.hasDerivAt_log h).comp a hd
  have hinv : (c - a + lam)⁻¹ * (-1) = (a - c - lam)⁻¹ := by
    have hneg : c - a + lam = -(a - c - lam) := by ring
    rw [hneg, inv_neg]
    ring
  simpa only [Function.comp_def, hinv] using hcomp

private lemma sum_update_eq {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (q : ℝ) (g : ℝ → ℝ) :
    ∑ j : Fin N, g (Function.update x i q j) = g q + ∑ j ∈ Finset.univ.erase i, g (x j) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ g (Function.update x i q j))
    (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Partial derivative of `discreteLagrangian N lam p x xt` with respect to the current coordinate
`x i` (cf. Eqs. `\label{OCM51}`). -/
theorem hasDerivAt_discreteLagrangian_curr {N : ℕ} (lam p : ℝ) (x xt : Fin N → ℝ) (i : Fin N)
    (h_xt : ∀ j : Fin N, x i - xt j ≠ 0)
    (h_xp : ∀ j : Fin N, j ≠ i → x i - x j + lam ≠ 0)
    (h_xm : ∀ j : Fin N, j ≠ i → x j - x i + lam ≠ 0) :
    HasDerivAt (fun q ↦ discreteLagrangian N lam p (Function.update x i q) xt)
      (-∑ k : Fin N, (x i - xt k)⁻¹ +
        ∑ k : Fin N, ((x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹) + p) (x i) := by
  let C1 : ℝ := ∑ a ∈ Finset.univ.erase i, ∑ b : Fin N, Real.log |x a - xt b|
  let C2 : ℝ := Real.log |lam| +
    ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, Real.log |x a - x b + lam|
  let C3 : ℝ := ∑ j ∈ Finset.univ.erase i, x j - ∑ j : Fin N, xt j
  have heq : (fun q : ℝ ↦ discreteLagrangian N lam p (Function.update x i q) xt) =
      fun q : ℝ ↦
        (-∑ j : Fin N, Real.log |q - xt j| - C1) +
        (∑ j ∈ Finset.univ.erase i, (Real.log |q - x j + lam| + Real.log |x j - q + lam|) + C2) +
        p * (q + C3) := by
    funext q
    simp only [discreteLagrangian_apply, centerOfMass_apply]
    have hs1 : ∑ a : Fin N, ∑ b : Fin N, Real.log |Function.update x i q a - xt b| =
        (∑ b : Fin N, Real.log |q - xt b|) + C1 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun a ↦ ∑ b : Fin N, Real.log |Function.update x i q a - xt b|) (Finset.mem_univ i),
        Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    have hs2 : ∑ a : Fin N, ∑ b : Fin N,
        Real.log |Function.update x i q a - Function.update x i q b + lam| =
        (∑ j ∈ Finset.univ.erase i,
          (Real.log |q - x j + lam| + Real.log |x j - q + lam|)) + C2 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun a ↦ ∑ b : Fin N, Real.log |Function.update x i q a - Function.update x i q b + lam|)
        (Finset.mem_univ i), Function.update_self]
      have hrow : ∑ b : Fin N, Real.log |q - Function.update x i q b + lam| =
          Real.log |lam| + ∑ b ∈ Finset.univ.erase i, Real.log |q - x b + lam| := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun b ↦ Real.log |q - Function.update x i q b + lam|) (Finset.mem_univ i),
          Function.update_self, sub_self, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      have hrest : ∑ a ∈ Finset.univ.erase i,
          ∑ b : Fin N, Real.log |Function.update x i q a - Function.update x i q b + lam| =
          ∑ a ∈ Finset.univ.erase i,
            (Real.log |x a - q + lam| +
              ∑ b ∈ Finset.univ.erase i, Real.log |x a - x b + lam|) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hne := Finset.ne_of_mem_erase ha
        rw [← Finset.add_sum_erase Finset.univ
          (fun b ↦ Real.log |Function.update x i q a - Function.update x i q b + lam|)
          (Finset.mem_univ i), Function.update_of_ne hne, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      rw [hrow, hrest, Finset.sum_add_distrib, Finset.sum_add_distrib]
      dsimp only [C2]
      ring
    have hs3 : ∑ j : Fin N, Function.update x i q j - ∑ j : Fin N, xt j = q + C3 := by
      change ∑ j : Fin N, id (Function.update x i q j) - ∑ j : Fin N, xt j = q + C3
      rw [sum_update_eq x i q id]
      dsimp only [C3, id_eq]
      ring
    rw [hs1, hs2, hs3]
    ring
  rw [heq]
  have hd1 : HasDerivAt (fun q : ℝ ↦ -∑ j : Fin N, Real.log |q - xt j| - C1)
      (-∑ j : Fin N, (x i - xt j)⁻¹) (x i) := by
    have hsum : HasDerivAt (fun q : ℝ ↦ ∑ j : Fin N, Real.log |q - xt j|)
        (∑ j : Fin N, (x i - xt j)⁻¹) (x i) :=
      HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_log_abs_sub (xt j) (x i) (h_xt j)
    exact hsum.neg.sub_const C1
  have hd2 : HasDerivAt
      (fun q : ℝ ↦
        ∑ j ∈ Finset.univ.erase i, (Real.log |q - x j + lam| + Real.log |x j - q + lam|) + C2)
      (∑ j : Fin N, ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹)) (x i) := by
    have hsum : HasDerivAt
        (fun q : ℝ ↦
          ∑ j ∈ Finset.univ.erase i, (Real.log |q - x j + lam| + Real.log |x j - q + lam|))
        (∑ j ∈ Finset.univ.erase i, ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹)) (x i) := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hne := Finset.ne_of_mem_erase hj
      have ha : HasDerivAt (fun q : ℝ ↦ Real.log |q - x j + lam|) (x i - x j + lam)⁻¹ (x i) := by
        have hq : (fun q : ℝ ↦ Real.log |q - x j + lam|) =
            fun q : ℝ ↦ Real.log |q - (x j - lam)| := by
          funext q; rw [show q - x j + lam = q - (x j - lam) by ring]
        rw [hq]
        have h' : x i - (x j - lam) ≠ 0 := by
          have hsub : x i - (x j - lam) = x i - x j + lam := by ring
          exact hsub ▸ h_xp j hne
        convert hasDerivAt_log_abs_sub (x j - lam) (x i) h' using 2
        ring
      have hb := hasDerivAt_log_abs_add_const_sub (x j) lam (x i) (h_xm j hne)
      exact ha.add hb
    have hdiag : (x i - x i + lam)⁻¹ + (x i - x i - lam)⁻¹ = 0 := by
      have h1 : x i - x i + lam = lam := by ring
      have h2 : x i - x i - lam = -lam := by ring
      rw [h1, h2, inv_neg, add_neg_cancel]
    have heqsum : ∑ j ∈ Finset.univ.erase i, ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹) =
        ∑ j : Fin N, ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ (x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹) (Finset.mem_univ i), hdiag, zero_add]
    rw [heqsum] at hsum
    exact hsum.add_const C2
  have hd3 : HasDerivAt (fun q : ℝ ↦ p * (q + C3)) p (x i) := by
    have hid : HasDerivAt (fun q : ℝ ↦ q + C3) 1 (x i) := (hasDerivAt_id (x i)).add_const C3
    simpa only [mul_one] using hid.const_mul p
  exact (hd1.add hd2).add hd3

/-- Partial derivative of `discreteLagrangian N lam p x xt` with respect to the next coordinate
`xt i` (cf. Eqs. `\label{OCM51}`). -/
theorem hasDerivAt_discreteLagrangian_next {N : ℕ} (lam p : ℝ) (x xt : Fin N → ℝ) (i : Fin N)
    (h_x : ∀ j : Fin N, x j - xt i ≠ 0) :
    HasDerivAt (fun q ↦ discreteLagrangian N lam p x (Function.update xt i q))
      (-∑ k : Fin N, (xt i - x k)⁻¹ - p) (xt i) := by
  let C1 : ℝ := ∑ a : Fin N, ∑ b ∈ Finset.univ.erase i, Real.log |x a - xt b|
  let C3 : ℝ := ∑ a : Fin N, ∑ b : Fin N, Real.log |x a - x b + lam| +
    p * (∑ j : Fin N, x j - ∑ j ∈ Finset.univ.erase i, xt j)
  have heq : (fun q : ℝ ↦ discreteLagrangian N lam p x (Function.update xt i q)) =
      fun q : ℝ ↦
        (-∑ a : Fin N, Real.log |x a - q| - C1) + (-p * q) + C3 := by
    funext q
    simp only [discreteLagrangian_apply, centerOfMass_apply]
    have hs1 : ∑ a : Fin N, ∑ b : Fin N, Real.log |x a - Function.update xt i q b| =
        (∑ a : Fin N, Real.log |x a - q|) + C1 := by
      have hrow : ∀ a : Fin N, ∑ b : Fin N, Real.log |x a - Function.update xt i q b| =
          Real.log |x a - q| + ∑ b ∈ Finset.univ.erase i, Real.log |x a - xt b| := fun a ↦ by
        rw [← Finset.add_sum_erase Finset.univ
          (fun b ↦ Real.log |x a - Function.update xt i q b|) (Finset.mem_univ i),
          Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      simp_rw [hrow, Finset.sum_add_distrib]
      rfl
    have hs2 : ∑ j : Fin N, Function.update xt i q j = q + ∑ j ∈ Finset.univ.erase i, xt j :=
      sum_update_eq xt i q id
    rw [hs1, hs2]
    dsimp only [C1, C3]
    ring
  rw [heq]
  have hd1 : HasDerivAt (fun q : ℝ ↦ -∑ a : Fin N, Real.log |x a - q| - C1)
      (-∑ k : Fin N, (xt i - x k)⁻¹) (xt i) := by
    have hsum : HasDerivAt (fun q : ℝ ↦ ∑ a : Fin N, Real.log |x a - q|)
        (∑ a : Fin N, (-(x a - xt i)⁻¹)) (xt i) :=
      HasDerivAt.fun_sum fun a _ ↦ hasDerivAt_log_abs_const_sub (x a) (xt i) (h_x a)
    have hneg : -(∑ a : Fin N, (-(x a - xt i)⁻¹)) = -∑ k : Fin N, (xt i - x k)⁻¹ := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hs : x k - xt i = -(xt i - x k) := by ring
      rw [hs, inv_neg, neg_neg]
    exact hneg ▸ hsum.neg.sub_const C1
  have hid : HasDerivAt (fun q : ℝ ↦ q) 1 (xt i) := hasDerivAt_id (xt i)
  have hd2 : HasDerivAt (fun q : ℝ ↦ -p * q) (-p) (xt i) := by
    simpa only [mul_one] using hid.const_mul (-p)
  exact (hd1.add hd2).add_const C3

/-- Exact sum of the discrete Euler–Lagrange derivatives at `(xut, x, xt)` with potentially
step-dependent separation parameters `p_prev, p_curr`, exposing the `p_curr - p_prev` drift. -/
theorem discreteEulerLagrange_add_eq {N : ℕ} (lam p_prev p_curr : ℝ) (xut x xt : Fin N → ℝ)
    (i : Fin N)
    (h_xt : ∀ j : Fin N, x i - xt j ≠ 0)
    (h_xut : ∀ j : Fin N, xut j - x i ≠ 0)
    (h_xp : ∀ j : Fin N, j ≠ i → x i - x j + lam ≠ 0)
    (h_xm : ∀ j : Fin N, j ≠ i → x j - x i + lam ≠ 0) :
    deriv (fun q ↦ discreteLagrangian N lam p_curr (Function.update x i q) xt) (x i) +
        deriv (fun q ↦ discreteLagrangian N lam p_prev xut (Function.update x i q)) (x i) =
      -∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) +
        ∑ k : Fin N, ((x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹) + (p_curr - p_prev) := by
  rw [(hasDerivAt_discreteLagrangian_curr lam p_curr x xt i h_xt h_xp h_xm).deriv,
    (hasDerivAt_discreteLagrangian_next lam p_prev xut x i h_xut).deriv]
  have hsum : ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) =
      ∑ k : Fin N, (x i - xt k)⁻¹ + ∑ k : Fin N, (x i - xut k)⁻¹ :=
    Finset.sum_add_distrib
  rw [hsum]
  ring

/-- Equivalence of the discrete Euler–Lagrange equations with constant parameter `p` and the
one-parameter discrete-time Calogero–Moser equation of motion `oneParamDiscreteCMEq`
(Eqs. `\label{OCM53}`). -/
theorem discreteEulerLagrange_iff_oneParamDiscreteCM {N : ℕ} (lam p : ℝ)
    (xut x xt : Fin N → ℝ)
    (h_xt : ∀ i j : Fin N, x i - xt j ≠ 0)
    (h_xut : ∀ i j : Fin N, xut j - x i ≠ 0)
    (h_xp : ∀ i j : Fin N, j ≠ i → x i - x j + lam ≠ 0)
    (h_xm : ∀ i j : Fin N, j ≠ i → x j - x i + lam ≠ 0) :
    (∀ i : Fin N,
      deriv (fun q ↦ discreteLagrangian N lam p (Function.update x i q) xt) (x i) +
        deriv (fun q ↦ discreteLagrangian N lam p xut (Function.update x i q)) (x i) = 0) ↔
      oneParamDiscreteCMEq N lam x xt xut := by
  rw [oneParamDiscreteCMEq_iff]
  refine forall_congr' fun i ↦ ?_
  rw [discreteEulerLagrange_add_eq lam p p xut x xt i (h_xt i) (h_xut i) (h_xp i) (h_xm i),
    sub_self, add_zero]
  constructor <;> intro h <;> linarith

/-- Forward-shifted discrete Euler–Lagrange equivalence on `(x, x̃, x̃̃)` matching the literal
shift notation in Eqs. `\label{OCM53}` and `\label{OCM54}`. -/
theorem discreteEulerLagrange_forward_iff_oneParamDiscreteCM {N : ℕ} (lam p : ℝ)
    (x xt xtt : Fin N → ℝ)
    (h_xtt : ∀ i j : Fin N, xt i - xtt j ≠ 0)
    (h_x : ∀ i j : Fin N, x j - xt i ≠ 0)
    (h_xtp : ∀ i j : Fin N, j ≠ i → xt i - xt j + lam ≠ 0)
    (h_xtm : ∀ i j : Fin N, j ≠ i → xt j - xt i + lam ≠ 0) :
    (∀ i : Fin N,
      deriv (fun q ↦ discreteLagrangian N lam p (Function.update xt i q) xtt) (xt i) +
        deriv (fun q ↦ discreteLagrangian N lam p x (Function.update xt i q)) (xt i) = 0) ↔
      oneParamDiscreteCMEq N lam xt xtt x :=
  discreteEulerLagrange_iff_oneParamDiscreteCM lam p x xt xtt h_xtt h_x h_xtp h_xtm

end DiscreteEulerLagrange

section ClosureAndRSDet

/-- Any total discrete-time difference `L_bdy x xt = F xt - F x` has identically vanishing
plaquette closure residual. -/
theorem plaquetteClosureResidual_boundary_eq_zero {N : ℕ} (F : (Fin N → ℝ) → ℝ)
    (x xt xh xth : Fin N → ℝ) :
    plaquetteClosureResidual (fun a b ↦ F b - F a) (fun a b ↦ F b - F a) x xt xh xth = 0 := by
  simp only [plaquetteClosureResidual_apply]
  ring

/-- Along any rigid shift `xt i = x i + a`, `xh i = x i + b`, `xth i = x i + a + b`, the
discrete-time Lagrangian satisfies exact plaquette closure for arbitrary `p, q : ℝ`. -/
theorem plaquetteClosureResidual_rigidShift_eq_zero (N : ℕ) (lam p q : ℝ)
    (x : Fin N → ℝ) (a b : ℝ) :
    plaquetteClosureResidual (discreteLagrangian N lam p) (discreteLagrangian N lam q)
      x (fun i ↦ x i + a) (fun i ↦ x i + b) (fun i ↦ x i + a + b) = 0 := by
  simp only [plaquetteClosureResidual_apply, discreteLagrangian_apply, centerOfMass_apply]
  have hc1 : ∀ i j : Fin N, (x i + b) - (x j + a + b) = x i - (x j + a) := fun i j ↦ by ring
  have hc2 : ∀ i j : Fin N, (x i + a) - (x j + a + b) = x i - (x j + b) := fun i j ↦ by ring
  have hs1 : ∀ i j : Fin N, (x i + b) - (x j + b) + lam = x i - x j + lam := fun i j ↦ by ring
  have hs2 : ∀ i j : Fin N, (x i + a) - (x j + a) + lam = x i - x j + lam := fun i j ↦ by ring
  simp_rw [hc1, hc2, hs1, hs2]
  have hm :
      (∑ i : Fin N, (x i + b) - ∑ i : Fin N, (x i + a + b)) -
        (∑ i : Fin N, x i - ∑ i : Fin N, (x i + a)) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hn :
      (∑ i : Fin N, (x i + a) - ∑ i : Fin N, (x i + a + b)) -
        (∑ i : Fin N, x i - ∑ i : Fin N, (x i + b)) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hp : p * (∑ i : Fin N, (x i + b) - ∑ i : Fin N, (x i + a + b)) -
      p * (∑ i : Fin N, x i - ∑ i : Fin N, (x i + a)) = 0 := by
    rw [← mul_sub, hm, mul_zero]
  have hq : q * (∑ i : Fin N, (x i + a) - ∑ i : Fin N, (x i + a + b)) -
      q * (∑ i : Fin N, x i - ∑ i : Fin N, (x i + b)) = 0 := by
    rw [← mul_sub, hn, mul_zero]
  linarith

/-- Complex-weighted plaquette closure identity for `Real.log ‖det M_RS‖` on real lattice
coordinates embedded into `ℂ` (always realizable for any distinct real coordinates,
even `N = 2`). -/
theorem plaquetteClosureResidual_logNormDetRS_eq {N : ℕ} {lam : ℝ}
    {h_edge ht_edge : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℂ}
    {x xt xh xth : Fin N → ℝ}
    (hh_M : ∀ i : Fin N, h_edge x xt i ^ 2 =
      rsAuxSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) i)
    (hht_M : ∀ i : Fin N, ht_edge x xt i ^ 2 =
      rsAuxNextSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) i)
    (hh_Mh : ∀ i : Fin N, h_edge xh xth i ^ 2 =
      rsAuxSq N (lam : ℂ) (fun k ↦ (xh k : ℂ)) (fun k ↦ (xth k : ℂ)) i)
    (hht_Mh : ∀ i : Fin N, ht_edge xh xth i ^ 2 =
      rsAuxNextSq N (lam : ℂ) (fun k ↦ (xh k : ℂ)) (fun k ↦ (xth k : ℂ)) i)
    (hh_N : ∀ i : Fin N, h_edge x xh i ^ 2 =
      rsAuxSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xh k : ℂ)) i)
    (hht_N : ∀ i : Fin N, ht_edge x xh i ^ 2 =
      rsAuxNextSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xh k : ℂ)) i)
    (hh_Nt : ∀ i : Fin N, h_edge xt xth i ^ 2 =
      rsAuxSq N (lam : ℂ) (fun k ↦ (xt k : ℂ)) (fun k ↦ (xth k : ℂ)) i)
    (hht_Nt : ∀ i : Fin N, ht_edge xt xth i ^ 2 =
      rsAuxNextSq N (lam : ℂ) (fun k ↦ (xt k : ℂ)) (fun k ↦ (xth k : ℂ)) i)
    (hd1_M : ∀ i j : Fin N, xt i - x j + lam ≠ 0) (hd2_M : ∀ i j : Fin N, x i - xt j ≠ 0)
    (hd1_Mh : ∀ i j : Fin N, xth i - xh j + lam ≠ 0) (hd2_Mh : ∀ i j : Fin N, xh i - xth j ≠ 0)
    (hd1_N : ∀ i j : Fin N, xh i - x j + lam ≠ 0) (hd2_N : ∀ i j : Fin N, x i - xh j ≠ 0)
    (hd1_Nt : ∀ i j : Fin N, xth i - xt j + lam ≠ 0) (hd2_Nt : ∀ i j : Fin N, xt i - xth j ≠ 0)
    (hx : ∀ i j : Fin N, i ≠ j → x i - x j ≠ 0) (hxt : ∀ i j : Fin N, i ≠ j → xt i - xt j ≠ 0)
    (hxh : ∀ i j : Fin N, i ≠ j → xh i - xh j ≠ 0)
    (hxth : ∀ i j : Fin N, i ≠ j → xth i - xth j ≠ 0)
    (hxlam : ∀ i j : Fin N, x i - x j + lam ≠ 0)
    (hxtlam : ∀ i j : Fin N, xt i - xt j + lam ≠ 0)
    (hxhlam : ∀ i j : Fin N, xh i - xh j + lam ≠ 0)
    (hxthlam : ∀ i j : Fin N, xth i - xth j + lam ≠ 0) :
    plaquetteClosureResidual
        (fun a b ↦ Real.log ‖(rsTemporalMatrix N (lam : ℂ)
          (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) (h_edge a b) (ht_edge a b)).det‖)
        (fun a b ↦ Real.log ‖(rsTemporalMatrix N (lam : ℂ)
          (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) (h_edge a b) (ht_edge a b)).det‖)
        x xt xh xth =
      plaquetteClosureResidual (discreteLagrangian N lam 0) (discreteLagrangian N lam 0)
        x xt xh xth := by
  have c2 : ∀ {f g : Fin N → ℝ}, (∀ i j, f i - g j + lam ≠ 0) →
      ∀ i j : Fin N, (f i : ℂ) - (g j : ℂ) + (lam : ℂ) ≠ 0 := fun h i j ↦ by
    exact_mod_cast h i j
  have c1 : ∀ {f g : Fin N → ℝ}, (∀ i j, f i - g j ≠ 0) →
      ∀ i j : Fin N, (f i : ℂ) - (g j : ℂ) ≠ 0 := fun h i j ↦ by exact_mod_cast h i j
  have cd : ∀ {f : Fin N → ℝ}, (∀ i j, i ≠ j → f i - f j ≠ 0) →
      ∀ i j : Fin N, i ≠ j → (f i : ℂ) - (f j : ℂ) ≠ 0 := fun h i j hij ↦ by
    exact_mod_cast h i j hij
  simp only [plaquetteClosureResidual_apply, discreteLagrangian_apply, zero_mul, add_zero]
  rw [log_norm_det_rsTemporalMatrix_eq_sub_add_boundary hh_Mh hht_Mh (c2 hd1_Mh) (c1 hd2_Mh)
        (cd hxh) (cd hxth) (c2 hxhlam) (c2 hxthlam),
    log_norm_det_rsTemporalMatrix_eq_sub_add_boundary hh_M hht_M (c2 hd1_M) (c1 hd2_M)
        (cd hx) (cd hxt) (c2 hxlam) (c2 hxtlam),
    log_norm_det_rsTemporalMatrix_eq_sub_add_boundary hh_Nt hht_Nt (c2 hd1_Nt) (c1 hd2_Nt)
        (cd hxt) (cd hxth) (c2 hxtlam) (c2 hxthlam),
    log_norm_det_rsTemporalMatrix_eq_sub_add_boundary hh_N hht_N (c2 hd1_N) (c1 hd2_N)
        (cd hx) (cd hxh) (c2 hxlam) (c2 hxhlam)]
  have hn1 : ∀ a b : ℝ, ‖((a : ℂ) - (b : ℂ))‖ = |a - b| := fun a b ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hn2 : ∀ a b : ℝ, ‖((a : ℂ) - (b : ℂ) + (lam : ℂ))‖ = |a - b + lam| := fun a b ↦ by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hn1, hn2]
  ring

/-- Determinant-logarithm identity for any four invertible real matrices satisfying
`Mhat * N = Ntilde * M` (`main.tex:651–655`). -/
theorem plaquetteClosureResidual_of_commuting_det {n : ℕ}
    {M N Mhat Ntilde : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : Mhat * N = Ntilde * M)
    (hM : IsUnit M) (hN : IsUnit N) (hMhat : IsUnit Mhat) (hNtilde : IsUnit Ntilde) :
    Real.log |Mhat.det| - Real.log |M.det| - Real.log |Ntilde.det| + Real.log |N.det| = 0 := by
  have hdet : Mhat.det * N.det = Ntilde.det * M.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hcomm]
  have hM0 : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  have hN0 : N.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det N).mp hN).ne_zero
  have hMh0 : Mhat.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Mhat).mp hMhat).ne_zero
  have hNt0 : Ntilde.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Ntilde).mp hNtilde).ne_zero
  have hlog : Real.log |Mhat.det * N.det| = Real.log |Ntilde.det * M.det| := by rw [hdet]
  rw [abs_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr hMh0) (abs_ne_zero.mpr hN0),
    Real.log_mul (abs_ne_zero.mpr hNt0) (abs_ne_zero.mpr hM0)] at hlog
  linarith

/-- Complex-norm determinant-logarithm identity for commuting invertible complex matrices
`Mhat * N = Ntilde * M`. -/
theorem plaquetteClosureResidual_of_commuting_normDet {n : ℕ}
    {M N Mhat Ntilde : Matrix (Fin n) (Fin n) ℂ}
    (hcomm : Mhat * N = Ntilde * M)
    (hM : IsUnit M) (hN : IsUnit N) (hMhat : IsUnit Mhat) (hNtilde : IsUnit Ntilde) :
    Real.log ‖Mhat.det‖ - Real.log ‖M.det‖ - Real.log ‖Ntilde.det‖ + Real.log ‖N.det‖ = 0 := by
  have hdet : Mhat.det * N.det = Ntilde.det * M.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hcomm]
  have hM0 : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  have hN0 : N.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det N).mp hN).ne_zero
  have hMh0 : Mhat.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Mhat).mp hMhat).ne_zero
  have hNt0 : Ntilde.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Ntilde).mp hNtilde).ne_zero
  have hlog : Real.log ‖Mhat.det * N.det‖ = Real.log ‖Ntilde.det * M.det‖ := by rw [hdet]
  rw [norm_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hMh0) (norm_ne_zero_iff.mpr hN0),
    Real.log_mul (norm_ne_zero_iff.mpr hNt0) (norm_ne_zero_iff.mpr hM0)] at hlog
  linarith

/-- If the four invertible `ℂ`-embedded `M_RS` matrices around a plaquette satisfy
`M̂_RS * N_RS = Ñ_RS * M_RS` and the Appendix A square relations, then the closure residual of
`discreteLagrangian N lam 0` vanishes (`main.tex:649–655`). -/
theorem plaquetteClosureResidual_of_commuting_rsNormDet {N : ℕ} {lam : ℝ}
    {h_edge ht_edge : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℂ}
    {x xt xh xth : Fin N → ℝ}
    (hcomm :
      rsTemporalMatrix N (lam : ℂ) (fun k ↦ (xh k : ℂ)) (fun k ↦ (xth k : ℂ))
          (h_edge xh xth) (ht_edge xh xth) *
        rsTemporalMatrix N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xh k : ℂ))
          (h_edge x xh) (ht_edge x xh) =
        rsTemporalMatrix N (lam : ℂ) (fun k ↦ (xt k : ℂ)) (fun k ↦ (xth k : ℂ))
            (h_edge xt xth) (ht_edge xt xth) *
          rsTemporalMatrix N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ))
            (h_edge x xt) (ht_edge x xt))
    (hu_M : IsUnit (rsTemporalMatrix N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ))
      (h_edge x xt) (ht_edge x xt)))
    (hu_N : IsUnit (rsTemporalMatrix N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xh k : ℂ))
      (h_edge x xh) (ht_edge x xh)))
    (hu_Mh : IsUnit (rsTemporalMatrix N (lam : ℂ) (fun k ↦ (xh k : ℂ)) (fun k ↦ (xth k : ℂ))
      (h_edge xh xth) (ht_edge xh xth)))
    (hu_Nt : IsUnit (rsTemporalMatrix N (lam : ℂ) (fun k ↦ (xt k : ℂ)) (fun k ↦ (xth k : ℂ))
      (h_edge xt xth) (ht_edge xt xth)))
    (hh_M : ∀ i : Fin N, h_edge x xt i ^ 2 =
      rsAuxSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) i)
    (hht_M : ∀ i : Fin N, ht_edge x xt i ^ 2 =
      rsAuxNextSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xt k : ℂ)) i)
    (hh_Mh : ∀ i : Fin N, h_edge xh xth i ^ 2 =
      rsAuxSq N (lam : ℂ) (fun k ↦ (xh k : ℂ)) (fun k ↦ (xth k : ℂ)) i)
    (hht_Mh : ∀ i : Fin N, ht_edge xh xth i ^ 2 =
      rsAuxNextSq N (lam : ℂ) (fun k ↦ (xh k : ℂ)) (fun k ↦ (xth k : ℂ)) i)
    (hh_N : ∀ i : Fin N, h_edge x xh i ^ 2 =
      rsAuxSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xh k : ℂ)) i)
    (hht_N : ∀ i : Fin N, ht_edge x xh i ^ 2 =
      rsAuxNextSq N (lam : ℂ) (fun k ↦ (x k : ℂ)) (fun k ↦ (xh k : ℂ)) i)
    (hh_Nt : ∀ i : Fin N, h_edge xt xth i ^ 2 =
      rsAuxSq N (lam : ℂ) (fun k ↦ (xt k : ℂ)) (fun k ↦ (xth k : ℂ)) i)
    (hht_Nt : ∀ i : Fin N, ht_edge xt xth i ^ 2 =
      rsAuxNextSq N (lam : ℂ) (fun k ↦ (xt k : ℂ)) (fun k ↦ (xth k : ℂ)) i)
    (hd1_M : ∀ i j : Fin N, xt i - x j + lam ≠ 0) (hd2_M : ∀ i j : Fin N, x i - xt j ≠ 0)
    (hd1_Mh : ∀ i j : Fin N, xth i - xh j + lam ≠ 0) (hd2_Mh : ∀ i j : Fin N, xh i - xth j ≠ 0)
    (hd1_N : ∀ i j : Fin N, xh i - x j + lam ≠ 0) (hd2_N : ∀ i j : Fin N, x i - xh j ≠ 0)
    (hd1_Nt : ∀ i j : Fin N, xth i - xt j + lam ≠ 0) (hd2_Nt : ∀ i j : Fin N, xt i - xth j ≠ 0)
    (hx : ∀ i j : Fin N, i ≠ j → x i - x j ≠ 0) (hxt : ∀ i j : Fin N, i ≠ j → xt i - xt j ≠ 0)
    (hxh : ∀ i j : Fin N, i ≠ j → xh i - xh j ≠ 0)
    (hxth : ∀ i j : Fin N, i ≠ j → xth i - xth j ≠ 0)
    (hxlam : ∀ i j : Fin N, x i - x j + lam ≠ 0)
    (hxtlam : ∀ i j : Fin N, xt i - xt j + lam ≠ 0)
    (hxhlam : ∀ i j : Fin N, xh i - xh j + lam ≠ 0)
    (hxthlam : ∀ i j : Fin N, xth i - xth j + lam ≠ 0) :
    plaquetteClosureResidual (discreteLagrangian N lam 0) (discreteLagrangian N lam 0)
      x xt xh xth = 0 := by
  rw [← plaquetteClosureResidual_logNormDetRS_eq hh_M hht_M hh_Mh hht_Mh hh_N hht_N hh_Nt hht_Nt
    hd1_M hd2_M hd1_Mh hd2_Mh hd1_N hd2_N hd1_Nt hd2_Nt hx hxt hxh hxth hxlam hxtlam hxhlam
    hxthlam]
  simp only [plaquetteClosureResidual_apply]
  exact plaquetteClosureResidual_of_commuting_normDet hcomm hu_M hu_N hu_Mh hu_Nt

end ClosureAndRSDet

section Case2Disproofs

private lemma exists_backward_partner_fin_two {lam : ℝ} {x xt : Fin 2 → ℝ}
    {s p : ℝ} (hdisc : 0 < s ^ 2 - 4 * p) (hxne : x 0 ≠ x 1)
    (hq0 : x 0 ^ 2 - s * x 0 + p ≠ 0) (hq1 : x 1 ^ 2 - s * x 1 + p ≠ 0)
    (he0 : (2 * x 0 - s) / (x 0 ^ 2 - s * x 0 + p) =
      ∑ k : Fin 2, ((x 0 - x k + lam)⁻¹ + (x 0 - x k - lam)⁻¹) -
        ∑ k : Fin 2, (x 0 - xt k)⁻¹)
    (he1 : (2 * x 1 - s) / (x 1 ^ 2 - s * x 1 + p) =
      ∑ k : Fin 2, ((x 1 - x k + lam)⁻¹ + (x 1 - x k - lam)⁻¹) -
        ∑ k : Fin 2, (x 1 - xt k)⁻¹) :
    ∃ xut : Fin 2 → ℝ,
      oneParamDiscreteCMEq 2 lam x xt xut ∧
      xut 0 ≠ xut 1 ∧
      (∀ i j : Fin 2, x i - xut j ≠ 0) ∧
      IsUnit (temporalLaxMatrix 2 xut x) := by
  let r : ℝ := Real.sqrt (s ^ 2 - 4 * p)
  let u0 : ℝ := (s + r) / 2
  let u1 : ℝ := (s - r) / 2
  let xut : Fin 2 → ℝ := ![u0, u1]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc
  have hr_sq : r ^ 2 = s ^ 2 - 4 * p := Real.sq_sqrt hdisc.le
  have hsum : u0 + u1 = s := by dsimp [u0, u1]; ring
  have hprod : u0 * u1 = p := by
    dsimp [u0, u1]
    calc ((s + r) / 2) * ((s - r) / 2) = (s ^ 2 - r ^ 2) / 4 := by ring
      _ = (s ^ 2 - (s ^ 2 - 4 * p)) / 4 := by rw [hr_sq]
      _ = p := by ring
  have hfac : ∀ i : Fin 2, (x i - u0) * (x i - u1) = x i ^ 2 - s * x i + p := fun i ↦ by
    have he : (x i - u0) * (x i - u1) = x i ^ 2 - (u0 + u1) * x i + u0 * u1 := by ring
    rw [he, hsum, hprod]
  have hne : ∀ i j : Fin 2, x i - xut j ≠ 0 := by
    intro i j
    have hq : x i ^ 2 - s * x i + p ≠ 0 := by fin_cases i <;> assumption
    have hfi := hfac i
    fin_cases j
    · intro h
      change x i - u0 = 0 at h
      rw [h, zero_mul] at hfi; exact hq hfi.symm
    · intro h
      change x i - u1 = 0 at h
      rw [h, mul_zero] at hfi; exact hq hfi.symm
  have hpair : ∀ i : Fin 2,
      (x i - xut 0)⁻¹ + (x i - xut 1)⁻¹ = (2 * x i - s) / (x i ^ 2 - s * x i + p) := by
    intro i
    have h0 := hne i 0
    have h1 := hne i 1
    simp only [xut, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
    rw [← hfac i]
    rw [← hsum]
    field_simp [h0, h1]
    ring
  refine ⟨xut, ?_, ?_, hne, ?_⟩
  · rw [oneParamDiscreteCMEq_iff]
    intro i
    simp only [Fin.sum_univ_two]
    have hp := hpair i
    simp only [Fin.sum_univ_two] at he0 he1
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · linarith [hp, he0]
    · linarith [hp, he1]
  · intro h
    simp only [xut, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    dsimp [u0, u1] at h
    have hr0 : r = 0 := by linarith
    exact hr_pos.ne' hr0
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp only [temporalLaxMatrix_apply]
    have h00 := hne 0 0
    have h01 := hne 0 1
    have h10 := hne 1 0
    have h11 := hne 1 1
    have hu_ne : u1 - u0 = -r := by dsimp [u0, u1]; ring
    have hdet :
        (x 0 - xut 0)⁻¹ * (x 1 - xut 1)⁻¹ - (x 0 - xut 1)⁻¹ * (x 1 - xut 0)⁻¹ =
          ((x 0 - x 1) * (u1 - u0)) /
            ((x 0 - u0) * (x 0 - u1) * (x 1 - u0) * (x 1 - u1)) := by
      simp only [xut, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11 ⊢
      field_simp [h00, h01, h10, h11]
      ring
    rw [hdet, hu_ne]
    refine div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxne) (neg_ne_zero.mpr hr_pos.ne')) ?_
    simp only [xut, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h00 h01) h10) h11

private lemma discreteLagrangian_fin_two_eq (lam p : ℝ) {x xt : Fin 2 → ℝ}
    (hlam : lam ≠ 0) (hx_p0 : x 0 - x 1 + lam ≠ 0) (hx_p1 : x 1 - x 0 + lam ≠ 0)
    (hxt00 : x 0 - xt 0 ≠ 0) (hxt01 : x 0 - xt 1 ≠ 0)
    (hxt10 : x 1 - xt 0 ≠ 0) (hxt11 : x 1 - xt 1 ≠ 0) :
    discreteLagrangian 2 lam p x xt =
      Real.log ((lam ^ 2 * |x 0 - x 1 + lam| * |x 1 - x 0 + lam|) /
        (|x 0 - xt 0| * |x 0 - xt 1| * |x 1 - xt 0| * |x 1 - xt 1|)) +
        p * ((x 0 + x 1) - (xt 0 + xt 1)) := by
  simp only [discreteLagrangian_apply, centerOfMass_apply, Fin.sum_univ_two, sub_self, zero_add]
  have hn :
      Real.log |x 0 - xt 0| + Real.log |x 0 - xt 1| +
          (Real.log |x 1 - xt 0| + Real.log |x 1 - xt 1|) =
        Real.log (|x 0 - xt 0| * |x 0 - xt 1| * |x 1 - xt 0| * |x 1 - xt 1|) := by
    rw [← Real.log_mul (abs_ne_zero.mpr hxt00) (abs_ne_zero.mpr hxt01),
      ← Real.log_mul (abs_ne_zero.mpr hxt10) (abs_ne_zero.mpr hxt11),
      ← Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hxt00) (abs_ne_zero.mpr hxt01))
        (mul_ne_zero (abs_ne_zero.mpr hxt10) (abs_ne_zero.mpr hxt11))]
    congr 1; ring
  have hp :
      Real.log |lam| + Real.log |x 0 - x 1 + lam| +
          (Real.log |x 1 - x 0 + lam| + Real.log |lam|) =
        Real.log (lam ^ 2 * |x 0 - x 1 + lam| * |x 1 - x 0 + lam|) := by
    have hp1 : Real.log |lam| + Real.log |lam| = Real.log (lam ^ 2) := by
      rw [← Real.log_mul (abs_ne_zero.mpr hlam) (abs_ne_zero.mpr hlam), ← sq, sq_abs]
    have hp2 : Real.log |x 0 - x 1 + lam| + Real.log |x 1 - x 0 + lam| =
        Real.log (|x 0 - x 1 + lam| * |x 1 - x 0 + lam|) :=
      (Real.log_mul (abs_ne_zero.mpr hx_p0) (abs_ne_zero.mpr hx_p1)).symm
    have hsum :
        Real.log |lam| + Real.log |x 0 - x 1 + lam| +
            (Real.log |x 1 - x 0 + lam| + Real.log |lam|) =
          (Real.log |lam| + Real.log |lam|) +
            (Real.log |x 0 - x 1 + lam| + Real.log |x 1 - x 0 + lam|) := by
      ring
    rw [hsum, hp1, hp2, ← Real.log_mul (pow_ne_zero 2 hlam)
      (mul_ne_zero (abs_ne_zero.mpr hx_p0) (abs_ne_zero.mpr hx_p1))]
    congr 1; ring
  have hden_ne : |x 0 - xt 0| * |x 0 - xt 1| * |x 1 - xt 0| * |x 1 - xt 1| ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hxt00) (abs_ne_zero.mpr hxt01))
      (abs_ne_zero.mpr hxt10)) (abs_ne_zero.mpr hxt11)
  have hnum_ne : lam ^ 2 * |x 0 - x 1 + lam| * |x 1 - x 0 + lam| ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam) (abs_ne_zero.mpr hx_p0))
      (abs_ne_zero.mpr hx_p1)
  have hsub :
      -((Real.log |x 0 - xt 0| + Real.log |x 0 - xt 1|) +
          (Real.log |x 1 - xt 0| + Real.log |x 1 - xt 1|)) +
        ((Real.log |lam| + Real.log |x 0 - x 1 + lam|) +
          (Real.log |x 1 - x 0 + lam| + Real.log |lam|)) =
        Real.log (lam ^ 2 * |x 0 - x 1 + lam| * |x 1 - x 0 + lam|) -
          Real.log (|x 0 - xt 0| * |x 0 - xt 1| * |x 1 - xt 0| * |x 1 - xt 1|) := by
    rw [← hn, ← hp]; ring
  rw [add_assoc, ← add_assoc (-_), hsub, ← Real.log_div hnum_ne hden_ne]

private lemma discreteLagrangian_fin_two_zero_eq {x xt : Fin 2 → ℝ}
    (hx_ne : x 0 - x 1 ≠ 0) (hxt00 : x 0 - xt 0 ≠ 0) (hxt01 : x 0 - xt 1 ≠ 0)
    (hxt10 : x 1 - xt 0 ≠ 0) (hxt11 : x 1 - xt 1 ≠ 0) :
    discreteLagrangian 2 0 0 x xt =
      Real.log ((x 0 - x 1) ^ 2 /
        (|x 0 - xt 0| * |x 0 - xt 1| * |x 1 - xt 0| * |x 1 - xt 1|)) := by
  simp only [discreteLagrangian_apply, centerOfMass_apply, Fin.sum_univ_two, zero_mul, add_zero,
    sub_self, abs_zero, Real.log_zero]
  have hn :
      Real.log |x 0 - xt 0| + Real.log |x 0 - xt 1| +
          (Real.log |x 1 - xt 0| + Real.log |x 1 - xt 1|) =
        Real.log (|x 0 - xt 0| * |x 0 - xt 1| * |x 1 - xt 0| * |x 1 - xt 1|) := by
    rw [← Real.log_mul (abs_ne_zero.mpr hxt00) (abs_ne_zero.mpr hxt01),
      ← Real.log_mul (abs_ne_zero.mpr hxt10) (abs_ne_zero.mpr hxt11),
      ← Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hxt00) (abs_ne_zero.mpr hxt01))
        (mul_ne_zero (abs_ne_zero.mpr hxt10) (abs_ne_zero.mpr hxt11))]
    congr 1; ring
  have hx_ne' : x 1 - x 0 ≠ 0 := by intro h; exact hx_ne (by linarith)
  have hp : Real.log |x 0 - x 1| + Real.log |x 1 - x 0| = Real.log ((x 0 - x 1) ^ 2) := by
    rw [← Real.log_mul (abs_ne_zero.mpr hx_ne) (abs_ne_zero.mpr hx_ne'),
      abs_sub_comm (x 1) (x 0), ← sq, sq_abs]
  have hden_ne : |x 0 - xt 0| * |x 0 - xt 1| * |x 1 - xt 0| * |x 1 - xt 1| ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hxt00) (abs_ne_zero.mpr hxt01))
      (abs_ne_zero.mpr hxt10)) (abs_ne_zero.mpr hxt11)
  have hsub :
      -((Real.log |x 0 - xt 0| + Real.log |x 0 - xt 1|) +
          (Real.log |x 1 - xt 0| + Real.log |x 1 - xt 1|)) +
        (0 + Real.log |x 0 - x 1| + Real.log |x 1 - x 0|) =
        Real.log ((x 0 - x 1) ^ 2) -
          Real.log (|x 0 - xt 0| * |x 0 - xt 1| * |x 1 - xt 0| * |x 1 - xt 1|) := by
    rw [← hn, ← hp]; ring
  rw [hsub, ← Real.log_div (pow_ne_zero 2 hx_ne) hden_ne]

/-- Standing-hypothesis non-vacuity for a genuine `OCM4`-compatible non-rigid `N = 2`, `λ = 3`
plaquette `(x, x̃, x̂, x̂̃)`: `M̂ N = Ñ M` and `\label{OCM41}` hold, all four
vertex configurations have distinct particles and nonzero `λ`-interaction denominators, all edge
differences and RS denominators are nonzero, all four edge temporal Lax matrices are invertible,
`oneParamDiscreteCMEq` holds in both `n` and `m` directions at `x` (with `xut`, `xuh`) together
with `\label{OCM43}` and real backward partners `xt_uh`, `xh_ut` at `x̃` and `x̂`, and standard
Calogero–Moser (`λ = 0`) plaquette closure vanishes. -/
theorem ocm78_nonrigid_plaquette_nonvacuous :
    let lam : ℝ := 3
    let x : Fin 2 → ℝ := ![0, 1]
    let xt : Fin 2 → ℝ := ![-6, 7 / 13]
    let xh : Fin 2 → ℝ := ![4 / 9, 5]
    let xth : Fin 2 → ℝ := ![-58 / 13, 31 / 9]
    (temporalLaxMatrix 2 xh xth * temporalLaxMatrix 2 x xh =
        temporalLaxMatrix 2 xt xth * temporalLaxMatrix 2 x xt) ∧
      (∃ d : ℝ, ∀ i : Fin 2, ∑ k : Fin 2, ((x i - xt k)⁻¹ - (x i - xh k)⁻¹) = d) ∧
      (∃ xut xuh : Fin 2 → ℝ,
        oneParamDiscreteCMEq 2 lam x xt xut ∧
        oneParamDiscreteCMEq 2 lam x xh xuh ∧
        xut 0 ≠ xut 1 ∧ xuh 0 ≠ xuh 1 ∧
        (∀ i j : Fin 2, x i - xut j ≠ 0) ∧
        (∀ i j : Fin 2, x i - xuh j ≠ 0) ∧
        IsUnit (temporalLaxMatrix 2 xut x) ∧
        IsUnit (temporalLaxMatrix 2 xuh x) ∧
        (∀ i : Fin 2,
          ∑ k : Fin 2, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) =
            ∑ k : Fin 2, ((x i - xh k)⁻¹ + (x i - xuh k)⁻¹))) ∧
      (∃ xt_uh : Fin 2 → ℝ, oneParamDiscreteCMEq 2 lam xt xth xt_uh ∧
        xt_uh 0 ≠ xt_uh 1 ∧ (∀ i j : Fin 2, xt i - xt_uh j ≠ 0) ∧
        IsUnit (temporalLaxMatrix 2 xt_uh xt)) ∧
      (∃ xh_ut : Fin 2 → ℝ, oneParamDiscreteCMEq 2 lam xh xth xh_ut ∧
        xh_ut 0 ≠ xh_ut 1 ∧ (∀ i j : Fin 2, xh i - xh_ut j ≠ 0) ∧
        IsUnit (temporalLaxMatrix 2 xh_ut xh)) ∧
      (∀ v ∈ ({x, xt, xh, xth} : Finset (Fin 2 → ℝ)),
        (∀ i j : Fin 2, i ≠ j → v i ≠ v j) ∧
        (∀ i j : Fin 2, v i - v j + lam ≠ 0) ∧
        (∀ i j : Fin 2, v i - v j - lam ≠ 0)) ∧
      (∀ i j : Fin 2, x i - xt j ≠ 0) ∧
      (∀ i j : Fin 2, x i - xh j ≠ 0) ∧
      (∀ i j : Fin 2, xt i - xth j ≠ 0) ∧
      (∀ i j : Fin 2, xh i - xth j ≠ 0) ∧
      (∀ i j : Fin 2, x i - xth j ≠ 0) ∧
      (∀ i j : Fin 2, xt i - x j + lam ≠ 0) ∧
      (∀ i j : Fin 2, xh i - x j + lam ≠ 0) ∧
      (∀ i j : Fin 2, xth i - xt j + lam ≠ 0) ∧
      (∀ i j : Fin 2, xth i - xh j + lam ≠ 0) ∧
      IsUnit (temporalLaxMatrix 2 x xt) ∧
      IsUnit (temporalLaxMatrix 2 x xh) ∧
      IsUnit (temporalLaxMatrix 2 xt xth) ∧
      IsUnit (temporalLaxMatrix 2 xh xth) ∧
      |xt 0 - xt 1| ≠ |xh 0 - xh 1| ∧
      |x 0 - x 1| ≠ |xt 0 - xt 1| ∧
      plaquetteClosureResidual (discreteLagrangian 2 0 0) (discreteLagrangian 2 0 0)
        x xt xh xth = 0 := by
  dsimp only
  let x : Fin 2 → ℝ := ![0, 1]
  let xt : Fin 2 → ℝ := ![-6, 7 / 13]
  let xh : Fin 2 → ℝ := ![4 / 9, 5]
  let xth : Fin 2 → ℝ := ![-58 / 13, 31 / 9]
  have hocm4 :
      temporalLaxMatrix 2 xh xth * temporalLaxMatrix 2 x xh =
        temporalLaxMatrix 2 xt xth * temporalLaxMatrix 2 x xt := by
    ext i j
    dsimp [x, xt, xh, xth]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, temporalLaxMatrix_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hocm41 : ∃ d : ℝ, ∀ i : Fin 2,
      ∑ k : Fin 2, ((x i - xt k)⁻¹ - (x i - xh k)⁻¹) = d := by
    refine ⟨319 / 420, fun i ↦ ?_⟩
    dsimp [x, xt, xh]
    fin_cases i <;> simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num
  have hxut : ∃ xut : Fin 2 → ℝ,
      oneParamDiscreteCMEq 2 (3 : ℝ) x xt xut ∧
      xut 0 ≠ xut 1 ∧ (∀ i j : Fin 2, x i - xut j ≠ 0) ∧
      IsUnit (temporalLaxMatrix 2 xut x) := by
    refine exists_backward_partner_fin_two (s := 62429 / 66797) (p := -32172 / 66797)
      (by norm_num) (by dsimp [x]; norm_num) (by dsimp [x]; norm_num)
      (by dsimp [x]; norm_num) ?_ ?_
    · dsimp [x, xt]; simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · dsimp [x, xt]; simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
  have hxuh : ∃ xuh : Fin 2 → ℝ,
      oneParamDiscreteCMEq 2 (3 : ℝ) x xh xuh ∧
      xuh 0 ≠ xuh 1 ∧ (∀ i j : Fin 2, x i - xuh j ≠ 0) ∧
      IsUnit (temporalLaxMatrix 2 xuh x) := by
    refine exists_backward_partner_fin_two (s := 57 / 52) (p := -95 / 234)
      (by norm_num) (by dsimp [x]; norm_num) (by dsimp [x]; norm_num)
      (by dsimp [x]; norm_num) ?_ ?_
    · dsimp [x, xh]; simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · dsimp [x, xh]; simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
  have hcompat_pair :
      ∃ xut xuh : Fin 2 → ℝ,
        oneParamDiscreteCMEq 2 (3 : ℝ) x xt xut ∧
        oneParamDiscreteCMEq 2 (3 : ℝ) x xh xuh ∧
        xut 0 ≠ xut 1 ∧ xuh 0 ≠ xuh 1 ∧
        (∀ i j : Fin 2, x i - xut j ≠ 0) ∧
        (∀ i j : Fin 2, x i - xuh j ≠ 0) ∧
        IsUnit (temporalLaxMatrix 2 xut x) ∧
        IsUnit (temporalLaxMatrix 2 xuh x) ∧
        (∀ i : Fin 2,
          ∑ k : Fin 2, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) =
            ∑ k : Fin 2, ((x i - xh k)⁻¹ + (x i - xuh k)⁻¹)) := by
    rcases hxut with ⟨xut, heom_n, hut_ne, hut_den, hut_u⟩
    rcases hxuh with ⟨xuh, heom_m, huh_ne, huh_den, huh_u⟩
    exact ⟨xut, xuh, heom_n, heom_m, hut_ne, huh_ne, hut_den, huh_den, hut_u, huh_u,
      oneParamDiscreteCMEq_compat heom_n heom_m⟩
  have hxt_uh : ∃ xt_uh : Fin 2 → ℝ,
      oneParamDiscreteCMEq 2 (3 : ℝ) xt xth xt_uh ∧
      xt_uh 0 ≠ xt_uh 1 ∧ (∀ i j : Fin 2, xt i - xt_uh j ≠ 0) ∧
      IsUnit (temporalLaxMatrix 2 xt_uh xt) := by
    refine exists_backward_partner_fin_two (s := -22345140249 / 2342824952)
      (p := 306645058123 / 21085424568) (by norm_num) (by dsimp [xt]; norm_num)
      (by dsimp [xt]; norm_num) (by dsimp [xt]; norm_num) ?_ ?_
    · dsimp [xt, xth]; simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · dsimp [xt, xth]; simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
  have hxh_ut : ∃ xh_ut : Fin 2 → ℝ,
      oneParamDiscreteCMEq 2 (3 : ℝ) xh xth xh_ut ∧
      xh_ut 0 ≠ xh_ut 1 ∧ (∀ i j : Fin 2, xh i - xh_ut j ≠ 0) ∧
      IsUnit (temporalLaxMatrix 2 xh_ut xh) := by
    refine exists_backward_partner_fin_two (s := 5856730933 / 574609149)
      (p := 10768702616 / 574609149) (by norm_num) (by dsimp [xh]; norm_num)
      (by dsimp [xh]; norm_num) (by dsimp [xh]; norm_num) ?_ ?_
    · dsimp [xh, xth]; simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · dsimp [xh, xth]; simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
  have hcm0 : plaquetteClosureResidual (discreteLagrangian 2 0 0) (discreteLagrangian 2 0 0)
      x xt xh xth = 0 := by
    rw [plaquetteClosureResidual_apply,
      discreteLagrangian_fin_two_zero_eq (x := xh) (xt := xth)
        (by dsimp [xh]; norm_num) (by dsimp [xh, xth]; norm_num) (by dsimp [xh, xth]; norm_num)
        (by dsimp [xh, xth]; norm_num) (by dsimp [xh, xth]; norm_num),
      discreteLagrangian_fin_two_zero_eq (x := x) (xt := xt)
        (by dsimp [x]; norm_num) (by dsimp [x, xt]; norm_num) (by dsimp [x, xt]; norm_num)
        (by dsimp [x, xt]; norm_num) (by dsimp [x, xt]; norm_num),
      discreteLagrangian_fin_two_zero_eq (x := xt) (xt := xth)
        (by dsimp [xt]; norm_num) (by dsimp [xt, xth]; norm_num) (by dsimp [xt, xth]; norm_num)
        (by dsimp [xt, xth]; norm_num) (by dsimp [xt, xth]; norm_num),
      discreteLagrangian_fin_two_zero_eq (x := x) (xt := xh)
        (by dsimp [x]; norm_num) (by dsimp [x, xh]; norm_num) (by dsimp [x, xh]; norm_num)
        (by dsimp [x, xh]; norm_num) (by dsimp [x, xh]; norm_num)]
    dsimp [x, xt, xh, xth]
    have hA :
        (4 / 9 - 5 : ℝ) ^ 2 /
            (|4 / 9 - -58 / 13| * |4 / 9 - 31 / 9| * |5 - -58 / 13| * |5 - 31 / 9|) =
          169 / 1764 := by norm_num
    have hB :
        (0 - 1 : ℝ) ^ 2 / (|0 - -6| * |0 - 7 / 13| * |1 - -6| * |1 - 7 / 13|) =
          169 / 1764 := by norm_num
    have hC :
        (-6 - 7 / 13 : ℝ) ^ 2 /
            (|-6 - -58 / 13| * |-6 - 31 / 9| * |7 / 13 - -58 / 13| * |7 / 13 - 31 / 9|) =
          81 / 400 := by norm_num
    have hD :
        (0 - 1 : ℝ) ^ 2 / (|0 - 4 / 9| * |0 - 5| * |1 - 4 / 9| * |1 - 5|) =
          81 / 400 := by norm_num
    rw [hA, hB, hC, hD, ← Real.log_div (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    rw [show (169 / 1764 : ℝ) / (169 / 1764) / (81 / 400) * (81 / 400) = 1 by norm_num,
      Real.log_one]
  refine ⟨hocm4, hocm41, hcompat_pair, hxt_uh, hxh_ut, ?_, ?_⟩
  · clear hocm4 hocm41 hcompat_pair hxt_uh hxh_ut hcm0
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    all_goals
      refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | norm_num
      · fin_cases i <;> fin_cases j <;> norm_num
      · fin_cases i <;> fin_cases j <;> norm_num
  · clear hocm4 hocm41 hcompat_pair hxt_uh hxh_ut
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcm0⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp only [temporalLaxMatrix_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp only [temporalLaxMatrix_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp only [temporalLaxMatrix_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp only [temporalLaxMatrix_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- **Refuted Claim (Universal Lagrangian closure Eq. `\label{OCM78}` fails on `OCM4`-compatible
non-rigid trajectories)**: On the valid `OCM4`-compatible non-rigid `N = 2`, `λ = 3` plaquette
of `ocm78_nonrigid_plaquette_nonvacuous`, the centre-of-mass differences vanish (`p, q` drop out),
and `plaquetteClosureResidual (discreteLagrangian 2 3 p) (discreteLagrangian 2 3 q) x xt xh xth`
equals `Real.log (859775 / 1198553) ≠ 0` for all `p, q : ℝ`. -/
theorem ocm78_closure_false (p q : ℝ) :
    let lam : ℝ := 3
    let x : Fin 2 → ℝ := ![0, 1]
    let xt : Fin 2 → ℝ := ![-6, 7 / 13]
    let xh : Fin 2 → ℝ := ![4 / 9, 5]
    let xth : Fin 2 → ℝ := ![-58 / 13, 31 / 9]
    plaquetteClosureResidual (discreteLagrangian 2 lam p) (discreteLagrangian 2 lam q)
        x xt xh xth = Real.log (859775 / 1198553) ∧
      plaquetteClosureResidual (discreteLagrangian 2 lam p) (discreteLagrangian 2 lam q)
        x xt xh xth ≠ 0 := by
  dsimp only
  let x : Fin 2 → ℝ := ![0, 1]
  let xt : Fin 2 → ℝ := ![-6, 7 / 13]
  let xh : Fin 2 → ℝ := ![4 / 9, 5]
  let xth : Fin 2 → ℝ := ![-58 / 13, 31 / 9]
  have hval : plaquetteClosureResidual (discreteLagrangian 2 (3 : ℝ) p)
      (discreteLagrangian 2 (3 : ℝ) q) x xt xh xth = Real.log (859775 / 1198553) := by
    rw [plaquetteClosureResidual_apply,
      discreteLagrangian_fin_two_eq 3 p (x := xh) (xt := xth) (by norm_num)
        (by dsimp [xh]; norm_num) (by dsimp [xh]; norm_num)
        (by dsimp [xh, xth]; norm_num) (by dsimp [xh, xth]; norm_num)
        (by dsimp [xh, xth]; norm_num) (by dsimp [xh, xth]; norm_num),
      discreteLagrangian_fin_two_eq 3 p (x := x) (xt := xt) (by norm_num)
        (by dsimp [x]; norm_num) (by dsimp [x]; norm_num)
        (by dsimp [x, xt]; norm_num) (by dsimp [x, xt]; norm_num)
        (by dsimp [x, xt]; norm_num) (by dsimp [x, xt]; norm_num),
      discreteLagrangian_fin_two_eq 3 q (x := xt) (xt := xth) (by norm_num)
        (by dsimp [xt]; norm_num) (by dsimp [xt]; norm_num)
        (by dsimp [xt, xth]; norm_num) (by dsimp [xt, xth]; norm_num)
        (by dsimp [xt, xth]; norm_num) (by dsimp [xt, xth]; norm_num),
      discreteLagrangian_fin_two_eq 3 q (x := x) (xt := xh) (by norm_num)
        (by dsimp [x]; norm_num) (by dsimp [x]; norm_num)
        (by dsimp [x, xh]; norm_num) (by dsimp [x, xh]; norm_num)
        (by dsimp [x, xh]; norm_num) (by dsimp [x, xh]; norm_num)]
    dsimp [x, xt, xh, xth]
    have hA :
        ((3 : ℝ) ^ 2 * |4 / 9 - 5 + 3| * |5 - 4 / 9 + 3|) /
            (|4 / 9 - -58 / 13| * |4 / 9 - 31 / 9| * |5 - -58 / 13| * |5 - 31 / 9|) =
          5746 / 11767 := by norm_num
    have hB :
        ((3 : ℝ) ^ 2 * |0 - 1 + 3| * |1 - 0 + 3|) /
            (|0 - -6| * |0 - 7 / 13| * |1 - -6| * |1 - 7 / 13|) =
          338 / 49 := by norm_num
    have hC :
        ((3 : ℝ) ^ 2 * |-6 - 7 / 13 + 3| * |7 / 13 - -6 + 3|) /
            (|-6 - -58 / 13| * |-6 - 31 / 9| * |7 / 13 - -58 / 13| * |7 / 13 - 31 / 9|) =
          519777 / 361250 := by norm_num
    have hD :
        ((3 : ℝ) ^ 2 * |0 - 1 + 3| * |1 - 0 + 3|) /
            (|0 - 4 / 9| * |0 - 5| * |1 - 4 / 9| * |1 - 5|) =
          729 / 50 := by norm_num
    have hpq :
        (Real.log (5746 / 11767) + p * (4 / 9 + 5 - (-58 / 13 + 31 / 9))) -
            (Real.log (338 / 49) + p * (0 + 1 - (-6 + 7 / 13))) -
            (Real.log (519777 / 361250) + q * (-6 + 7 / 13 - (-58 / 13 + 31 / 9))) +
            (Real.log (729 / 50) + q * (0 + 1 - (4 / 9 + 5))) =
          Real.log (5746 / 11767) - Real.log (338 / 49) -
            Real.log (519777 / 361250) + Real.log (729 / 50) := by
      ring
    rw [hA, hB, hC, hD, hpq, ← Real.log_div (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (Real.log_neg (by norm_num) (by norm_num)).ne

private lemma rsAuxSq_ne_zero {K : Type*} [Field K] {N : ℕ} {lam : K} {x xt : Fin N → K}
    (h_den2 : ∀ i j : Fin N, x i - xt j ≠ 0)
    (h_x : ∀ i j : Fin N, i ≠ j → x i - x j ≠ 0)
    (h_xlam : ∀ i j : Fin N, x i - x j + lam ≠ 0)
    (h_den1 : ∀ i j : Fin N, xt i - x j + lam ≠ 0) (i : Fin N) :
    rsAuxSq N lam x xt i ≠ 0 := by
  rw [rsAuxSq_def]
  refine div_ne_zero (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_))
    (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ h_x i j (Finset.ne_of_mem_erase hj).symm)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h_den2 i j))
  have h2 : x i - xt j - lam = -(xt j - x i + lam) := by ring
  exact mul_ne_zero (h_xlam i j) (h2 ▸ neg_ne_zero.mpr (h_den1 j i))

private lemma rsAuxNextSq_ne_zero {K : Type*} [Field K] {N : ℕ} {lam : K} {x xt : Fin N → K}
    (h_den1 : ∀ i j : Fin N, xt i - x j + lam ≠ 0)
    (h_den2 : ∀ i j : Fin N, x i - xt j ≠ 0)
    (h_xt : ∀ i j : Fin N, i ≠ j → xt i - xt j ≠ 0)
    (h_xtlam : ∀ i j : Fin N, xt i - xt j + lam ≠ 0) (i : Fin N) :
    rsAuxNextSq N lam x xt i ≠ 0 := by
  rw [rsAuxNextSq_def]
  refine div_ne_zero (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_))
    (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ h_xt i j (Finset.ne_of_mem_erase hj).symm)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_))
  · have h2 : xt i - xt j - lam = -(xt j - xt i + lam) := by ring
    exact mul_ne_zero (h_den1 i j) (h2 ▸ neg_ne_zero.mpr (h_xtlam j i))
  · have h2 : xt i - x j = -(x j - xt i) := by ring
    exact h2 ▸ neg_ne_zero.mpr (h_den2 j i)

/-- **Refuted Claim (Eq. `\label{OCM77}` fails on valid `OCM4`-compatible non-rigid plaquettes
for every choice of complex auxiliary weights)**: On the valid `OCM4`-compatible non-rigid
`N = 2`, `λ = 3` plaquette of `ocm78_nonrigid_plaquette_nonvacuous` embedded into `ℂ`,
edge functions `h_edge, ht_edge` satisfying all eight `rsAuxSq` / `rsAuxNextSq` square equations
exist, and for *every* choice of `h_edge, ht_edge` satisfying those eight equations, all four
`M_RS` matrices are invertible, yet `M̂_RS * N_RS ≠ Ñ_RS * M_RS` and
`Real.log ‖M̂_RS.det‖ + Real.log ‖N_RS.det‖ ≠ Real.log ‖Ñ_RS.det‖ + Real.log ‖M_RS.det‖`. -/
theorem rsTemporalMatrix_OCM77_false :
    let lam : ℝ := 3
    let x : Fin 2 → ℝ := ![0, 1]
    let xt : Fin 2 → ℝ := ![-6, 7 / 13]
    let xh : Fin 2 → ℝ := ![4 / 9, 5]
    let xth : Fin 2 → ℝ := ![-58 / 13, 31 / 9]
    let xC : Fin 2 → ℂ := fun k ↦ (x k : ℂ)
    let xtC : Fin 2 → ℂ := fun k ↦ (xt k : ℂ)
    let xhC : Fin 2 → ℂ := fun k ↦ (xh k : ℂ)
    let xthC : Fin 2 → ℂ := fun k ↦ (xth k : ℂ)
    (∃ h_edge ht_edge : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℂ,
      (∀ i : Fin 2, h_edge x xt i ^ 2 = rsAuxSq 2 (lam : ℂ) xC xtC i) ∧
      (∀ i : Fin 2, ht_edge x xt i ^ 2 = rsAuxNextSq 2 (lam : ℂ) xC xtC i) ∧
      (∀ i : Fin 2, h_edge xh xth i ^ 2 = rsAuxSq 2 (lam : ℂ) xhC xthC i) ∧
      (∀ i : Fin 2, ht_edge xh xth i ^ 2 = rsAuxNextSq 2 (lam : ℂ) xhC xthC i) ∧
      (∀ i : Fin 2, h_edge x xh i ^ 2 = rsAuxSq 2 (lam : ℂ) xC xhC i) ∧
      (∀ i : Fin 2, ht_edge x xh i ^ 2 = rsAuxNextSq 2 (lam : ℂ) xC xhC i) ∧
      (∀ i : Fin 2, h_edge xt xth i ^ 2 = rsAuxSq 2 (lam : ℂ) xtC xthC i) ∧
      (∀ i : Fin 2, ht_edge xt xth i ^ 2 = rsAuxNextSq 2 (lam : ℂ) xtC xthC i)) ∧
    (∀ h_edge ht_edge : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℂ,
      (∀ i : Fin 2, h_edge x xt i ^ 2 = rsAuxSq 2 (lam : ℂ) xC xtC i) →
      (∀ i : Fin 2, ht_edge x xt i ^ 2 = rsAuxNextSq 2 (lam : ℂ) xC xtC i) →
      (∀ i : Fin 2, h_edge xh xth i ^ 2 = rsAuxSq 2 (lam : ℂ) xhC xthC i) →
      (∀ i : Fin 2, ht_edge xh xth i ^ 2 = rsAuxNextSq 2 (lam : ℂ) xhC xthC i) →
      (∀ i : Fin 2, h_edge x xh i ^ 2 = rsAuxSq 2 (lam : ℂ) xC xhC i) →
      (∀ i : Fin 2, ht_edge x xh i ^ 2 = rsAuxNextSq 2 (lam : ℂ) xC xhC i) →
      (∀ i : Fin 2, h_edge xt xth i ^ 2 = rsAuxSq 2 (lam : ℂ) xtC xthC i) →
      (∀ i : Fin 2, ht_edge xt xth i ^ 2 = rsAuxNextSq 2 (lam : ℂ) xtC xthC i) →
      let M := rsTemporalMatrix 2 (lam : ℂ) xC xtC (h_edge x xt) (ht_edge x xt)
      let N := rsTemporalMatrix 2 (lam : ℂ) xC xhC (h_edge x xh) (ht_edge x xh)
      let Mhat := rsTemporalMatrix 2 (lam : ℂ) xhC xthC (h_edge xh xth) (ht_edge xh xth)
      let Ntilde := rsTemporalMatrix 2 (lam : ℂ) xtC xthC (h_edge xt xth) (ht_edge xt xth)
      IsUnit M ∧ IsUnit N ∧ IsUnit Mhat ∧ IsUnit Ntilde ∧
        Mhat * N ≠ Ntilde * M ∧
        Real.log ‖Mhat.det‖ + Real.log ‖N.det‖ ≠
          Real.log ‖Ntilde.det‖ + Real.log ‖M.det‖) := by
  dsimp only
  let x : Fin 2 → ℝ := ![0, 1]
  let xt : Fin 2 → ℝ := ![-6, 7 / 13]
  let xh : Fin 2 → ℝ := ![4 / 9, 5]
  let xth : Fin 2 → ℝ := ![-58 / 13, 31 / 9]
  refine ⟨?_, ?_⟩
  · let h_edge : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℂ := fun a b i ↦
      (Real.sqrt |rsAuxSq 2 (3 : ℝ) a b i| : ℂ) *
        (if rsAuxSq 2 (3 : ℝ) a b i < 0 then Complex.I else 1)
    let ht_edge : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℂ := fun a b i ↦
      (Real.sqrt |rsAuxNextSq 2 (3 : ℝ) a b i| : ℂ) *
        (if rsAuxNextSq 2 (3 : ℝ) a b i < 0 then Complex.I else 1)
    have hsq : ∀ (a b : Fin 2 → ℝ) (i : Fin 2),
        h_edge a b i ^ 2 = rsAuxSq 2 ((3 : ℝ) : ℂ) (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) i :=
      fun a b i ↦ by
        have hcast : rsAuxSq 2 ((3 : ℝ) : ℂ) (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) i =
            ((rsAuxSq 2 (3 : ℝ) a b i : ℝ) : ℂ) := by
          simp only [rsAuxSq_def]; push_cast; rfl
        rw [hcast]
        dsimp [h_edge]
        rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
        split_ifs with hneg
        · rw [Complex.I_sq, abs_of_neg hneg]; push_cast; ring
        · rw [one_pow, mul_one, abs_of_nonneg (not_lt.mp hneg)]
    have htsq : ∀ (a b : Fin 2 → ℝ) (i : Fin 2),
        ht_edge a b i ^ 2 =
          rsAuxNextSq 2 ((3 : ℝ) : ℂ) (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) i :=
      fun a b i ↦ by
        have hcast :
            rsAuxNextSq 2 ((3 : ℝ) : ℂ) (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) i =
              ((rsAuxNextSq 2 (3 : ℝ) a b i : ℝ) : ℂ) := by
          simp only [rsAuxNextSq_def]; push_cast; rfl
        rw [hcast]
        dsimp [ht_edge]
        rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
        split_ifs with hneg
        · rw [Complex.I_sq, abs_of_neg hneg]; push_cast; ring
        · rw [one_pow, mul_one, abs_of_nonneg (not_lt.mp hneg)]
    exact ⟨h_edge, ht_edge, hsq x xt, htsq x xt, hsq xh xth, htsq xh xth,
      hsq x xh, htsq x xh, hsq xt xth, htsq xt xth⟩
  · intro h_edge ht_edge hh_M hht_M hh_Mh hht_Mh hh_N hht_N hh_Nt hht_Nt
    have hd2_M : ∀ i j : Fin 2, x i - xt j ≠ 0 :=
      fun i j ↦ by dsimp [x, xt]; fin_cases i <;> fin_cases j <;> norm_num
    have hd2_N : ∀ i j : Fin 2, x i - xh j ≠ 0 :=
      fun i j ↦ by dsimp [x, xh]; fin_cases i <;> fin_cases j <;> norm_num
    have hd2_Nt : ∀ i j : Fin 2, xt i - xth j ≠ 0 :=
      fun i j ↦ by dsimp [xt, xth]; fin_cases i <;> fin_cases j <;> norm_num
    have hd2_Mh : ∀ i j : Fin 2, xh i - xth j ≠ 0 :=
      fun i j ↦ by dsimp [xh, xth]; fin_cases i <;> fin_cases j <;> norm_num
    have hd1_M : ∀ i j : Fin 2, xt i - x j + 3 ≠ 0 :=
      fun i j ↦ by dsimp [x, xt]; fin_cases i <;> fin_cases j <;> norm_num
    have hd1_N : ∀ i j : Fin 2, xh i - x j + 3 ≠ 0 :=
      fun i j ↦ by dsimp [x, xh]; fin_cases i <;> fin_cases j <;> norm_num
    have hd1_Nt : ∀ i j : Fin 2, xth i - xt j + 3 ≠ 0 :=
      fun i j ↦ by dsimp [xt, xth]; fin_cases i <;> fin_cases j <;> norm_num
    have hd1_Mh : ∀ i j : Fin 2, xth i - xh j + 3 ≠ 0 :=
      fun i j ↦ by dsimp [xh, xth]; fin_cases i <;> fin_cases j <;> norm_num
    have hx : ∀ i j : Fin 2, i ≠ j → x i - x j ≠ 0 :=
      fun i j hij ↦ by dsimp [x]; fin_cases i <;> fin_cases j <;> simp_all
    have hxt : ∀ i j : Fin 2, i ≠ j → xt i - xt j ≠ 0 :=
      fun i j hij ↦ by dsimp [xt]; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
    have hxh : ∀ i j : Fin 2, i ≠ j → xh i - xh j ≠ 0 :=
      fun i j hij ↦ by dsimp [xh]; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
    have hxth : ∀ i j : Fin 2, i ≠ j → xth i - xth j ≠ 0 :=
      fun i j hij ↦ by dsimp [xth]; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
    have hxlam : ∀ i j : Fin 2, x i - x j + 3 ≠ 0 :=
      fun i j ↦ by dsimp [x]; fin_cases i <;> fin_cases j <;> norm_num
    have hxtlam : ∀ i j : Fin 2, xt i - xt j + 3 ≠ 0 :=
      fun i j ↦ by dsimp [xt]; fin_cases i <;> fin_cases j <;> norm_num
    have hxhlam : ∀ i j : Fin 2, xh i - xh j + 3 ≠ 0 :=
      fun i j ↦ by dsimp [xh]; fin_cases i <;> fin_cases j <;> norm_num
    have hxthlam : ∀ i j : Fin 2, xth i - xth j + 3 ≠ 0 :=
      fun i j ↦ by dsimp [xth]; fin_cases i <;> fin_cases j <;> norm_num
    have c2 : ∀ {f g : Fin 2 → ℝ}, (∀ i j, f i - g j + 3 ≠ 0) →
        ∀ i j : Fin 2, (f i : ℂ) - (g j : ℂ) + ((3 : ℝ) : ℂ) ≠ 0 :=
      fun h i j ↦ by exact_mod_cast h i j
    have c1 : ∀ {f g : Fin 2 → ℝ}, (∀ i j, f i - g j ≠ 0) →
        ∀ i j : Fin 2, (f i : ℂ) - (g j : ℂ) ≠ 0 :=
      fun h i j ↦ by exact_mod_cast h i j
    have cd : ∀ {f : Fin 2 → ℝ}, (∀ i j, i ≠ j → f i - f j ≠ 0) →
        ∀ i j : Fin 2, i ≠ j → (f i : ℂ) - (f j : ℂ) ≠ 0 :=
      fun h i j hij ↦ by exact_mod_cast h i j hij
    have inj : ∀ {f : Fin 2 → ℝ}, (∀ i j, i ≠ j → f i - f j ≠ 0) →
        Function.Injective (fun k ↦ (f k : ℂ)) := by
      intro f hf a b hab
      by_contra hne
      exact cd hf a b hne (sub_eq_zero.mpr hab)
    have hnz : ∀ {w : ℂ} {s : ℂ}, w ^ 2 = s → s ≠ 0 → w ≠ 0 := by
      intro w s hw hs h0
      rw [h0, zero_pow (by norm_num)] at hw
      exact hs hw.symm
    have h_M_ne : ∀ i : Fin 2, h_edge x xt i ≠ 0 := fun i ↦
      hnz (hh_M i) (rsAuxSq_ne_zero (c1 hd2_M) (cd hx) (c2 hxlam) (c2 hd1_M) i)
    have ht_M_ne : ∀ i : Fin 2, ht_edge x xt i ≠ 0 := fun i ↦
      hnz (hht_M i) (rsAuxNextSq_ne_zero (c2 hd1_M) (c1 hd2_M) (cd hxt) (c2 hxtlam) i)
    have h_N_ne : ∀ i : Fin 2, h_edge x xh i ≠ 0 := fun i ↦
      hnz (hh_N i) (rsAuxSq_ne_zero (c1 hd2_N) (cd hx) (c2 hxlam) (c2 hd1_N) i)
    have ht_N_ne : ∀ i : Fin 2, ht_edge x xh i ≠ 0 := fun i ↦
      hnz (hht_N i) (rsAuxNextSq_ne_zero (c2 hd1_N) (c1 hd2_N) (cd hxh) (c2 hxhlam) i)
    have h_Mh_ne : ∀ i : Fin 2, h_edge xh xth i ≠ 0 := fun i ↦
      hnz (hh_Mh i) (rsAuxSq_ne_zero (c1 hd2_Mh) (cd hxh) (c2 hxhlam) (c2 hd1_Mh) i)
    have ht_Mh_ne : ∀ i : Fin 2, ht_edge xh xth i ≠ 0 := fun i ↦
      hnz (hht_Mh i) (rsAuxNextSq_ne_zero (c2 hd1_Mh) (c1 hd2_Mh) (cd hxth) (c2 hxthlam) i)
    have h_Nt_ne : ∀ i : Fin 2, h_edge xt xth i ≠ 0 := fun i ↦
      hnz (hh_Nt i) (rsAuxSq_ne_zero (c1 hd2_Nt) (cd hxt) (c2 hxtlam) (c2 hd1_Nt) i)
    have ht_Nt_ne : ∀ i : Fin 2, ht_edge xt xth i ≠ 0 := fun i ↦
      hnz (hht_Nt i) (rsAuxNextSq_ne_zero (c2 hd1_Nt) (c1 hd2_Nt) (cd hxth) (c2 hxthlam) i)
    have hu_M : IsUnit (rsTemporalMatrix 2 ((3 : ℝ) : ℂ) (fun k ↦ (x k : ℂ))
        (fun k ↦ (xt k : ℂ)) (h_edge x xt) (ht_edge x xt)) :=
      (isUnit_rsTemporalMatrix_iff (c2 hd1_M)).mpr ⟨ht_M_ne, h_M_ne, inj hxt, inj hx⟩
    have hu_N : IsUnit (rsTemporalMatrix 2 ((3 : ℝ) : ℂ) (fun k ↦ (x k : ℂ))
        (fun k ↦ (xh k : ℂ)) (h_edge x xh) (ht_edge x xh)) :=
      (isUnit_rsTemporalMatrix_iff (c2 hd1_N)).mpr ⟨ht_N_ne, h_N_ne, inj hxh, inj hx⟩
    have hu_Mh : IsUnit (rsTemporalMatrix 2 ((3 : ℝ) : ℂ) (fun k ↦ (xh k : ℂ))
        (fun k ↦ (xth k : ℂ)) (h_edge xh xth) (ht_edge xh xth)) :=
      (isUnit_rsTemporalMatrix_iff (c2 hd1_Mh)).mpr ⟨ht_Mh_ne, h_Mh_ne, inj hxth, inj hxh⟩
    have hu_Nt : IsUnit (rsTemporalMatrix 2 ((3 : ℝ) : ℂ) (fun k ↦ (xt k : ℂ))
        (fun k ↦ (xth k : ℂ)) (h_edge xt xth) (ht_edge xt xth)) :=
      (isUnit_rsTemporalMatrix_iff (c2 hd1_Nt)).mpr ⟨ht_Nt_ne, h_Nt_ne, inj hxth, inj hxt⟩
    refine ⟨hu_M, hu_N, hu_Mh, hu_Nt, ?_, ?_⟩
    · intro hcomm
      have h0 := plaquetteClosureResidual_of_commuting_rsNormDet hcomm hu_M hu_N hu_Mh hu_Nt
        hh_M hht_M hh_Mh hht_Mh hh_N hht_N hh_Nt hht_Nt hd1_M hd2_M hd1_Mh hd2_Mh hd1_N hd2_N
        hd1_Nt hd2_Nt hx hxt hxh hxth hxlam hxtlam hxhlam hxthlam
      exact (ocm78_closure_false 0 0).2 h0
    · intro hlog
      have hres :
          plaquetteClosureResidual
              (fun a b ↦ Real.log ‖(rsTemporalMatrix 2 ((3 : ℝ) : ℂ)
                (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) (h_edge a b) (ht_edge a b)).det‖)
              (fun a b ↦ Real.log ‖(rsTemporalMatrix 2 ((3 : ℝ) : ℂ)
                (fun k ↦ (a k : ℂ)) (fun k ↦ (b k : ℂ)) (h_edge a b) (ht_edge a b)).det‖)
              x xt xh xth = 0 := by
        simp only [plaquetteClosureResidual_apply]
        dsimp only [x, xt, xh, xth]
        linarith [hlog]
      rw [plaquetteClosureResidual_logNormDetRS_eq hh_M hht_M hh_Mh hht_Mh hh_N hht_N hh_Nt hht_Nt
        hd1_M hd2_M hd1_Mh hd2_Mh hd1_N hd2_N hd1_Nt hd2_Nt hx hxt hxh hxth hxlam hxtlam hxhlam
        hxthlam] at hres
      exact (ocm78_closure_false 0 0).2 hres

end Case2Disproofs

section UnscaledRSLimit

open Filter Topology

/-- Confirming the `main.tex:418` remark that recovering Eq. 1.3 (`standardDiscreteCMEq`) from
Eq. 1.4 (`discreteRationalRSEq`) as `λ → 0` requires rescaling `(xt, xut)` with `λ`: on the valid
non-colliding `N = 2` trajectory `x = ![0, 1]`, `xt = ![-10, 9 / 2]`, `xut = ![15 / 26, 90 / 13]`
of `standardDiscreteCMEq`, the Eq. 1.4 LHS tends to `1` at both `i = 0` and `i = 1` along `𝓝[≠] 0`,
whereas the RHS tends to `10 / 11` (`i = 0`) and `-2 / 3` (`i = 1`), so `discreteRationalRSEq`
fails eventually along `𝓝[≠] 0`. -/
theorem tendsto_discreteRationalRS_unscaled_zero :
    let x : Fin 2 → ℝ := ![0, 1]
    let xt : Fin 2 → ℝ := ![-10, 9 / 2]
    let xut : Fin 2 → ℝ := ![15 / 26, 90 / 13]
    standardDiscreteCMEq 2 x xt xut ∧
      (∀ i j : Fin 2, i ≠ j → x i - x j ≠ 0) ∧
      (∀ i j : Fin 2, x i - xt j ≠ 0) ∧
      (∀ i j : Fin 2, x i - xut j ≠ 0) ∧
      Filter.Tendsto
        (fun lam : ℝ ↦
          ∏ j ∈ Finset.univ.erase (0 : Fin 2), ((x 0 - x j + lam) / (x 0 - x j - lam)))
        (𝓝[≠] 0) (𝓝 1) ∧
      Filter.Tendsto
        (fun lam : ℝ ↦
          ∏ j : Fin 2,
            (((x j - xt j) * (x 0 - xut j + lam)) / ((x j - xut j) * (x 0 - xt j + lam))))
        (𝓝[≠] 0) (𝓝 (10 / 11)) ∧
      (1 : ℝ) ≠ 10 / 11 ∧
      Filter.Tendsto
        (fun lam : ℝ ↦
          ∏ j ∈ Finset.univ.erase (1 : Fin 2), ((x 1 - x j + lam) / (x 1 - x j - lam)))
        (𝓝[≠] 0) (𝓝 1) ∧
      Filter.Tendsto
        (fun lam : ℝ ↦
          ∏ j : Fin 2,
            (((x j - xt j) * (x 1 - xut j + lam)) / ((x j - xut j) * (x 1 - xt j + lam))))
        (𝓝[≠] 0) (𝓝 (-2 / 3)) ∧
      (1 : ℝ) ≠ -2 / 3 ∧
      ∀ᶠ lam : ℝ in 𝓝[≠] 0, ¬discreteRationalRSEq 2 lam x xt xut := by
  dsimp only
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hL0 : Filter.Tendsto
      (fun lam : ℝ ↦
        ∏ j ∈ Finset.univ.erase (0 : Fin 2),
          (((![0, 1] : Fin 2 → ℝ) 0 - (![0, 1] : Fin 2 → ℝ) j + lam) /
            ((![0, 1] : Fin 2 → ℝ) 0 - (![0, 1] : Fin 2 → ℝ) j - lam)))
      (𝓝[≠] 0) (𝓝 1) := by
    simp only [he0, Finset.prod_singleton, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlim : Filter.Tendsto (fun lam : ℝ ↦ ((0 - 1 + lam) / (0 - 1 - lam))) (𝓝 (0 : ℝ))
        (𝓝 (((0 - 1 + 0) / (0 - 1 - 0)))) :=
      (tendsto_const_nhds.add tendsto_id).div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
    rw [show ((0 : ℝ) - 1 + 0) / (0 - 1 - 0) = 1 by norm_num] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hR0 : Filter.Tendsto
      (fun lam : ℝ ↦
        ∏ j : Fin 2,
          ((((![0, 1] : Fin 2 → ℝ) j - (![-10, 9 / 2] : Fin 2 → ℝ) j) *
              ((![0, 1] : Fin 2 → ℝ) 0 - (![15 / 26, 90 / 13] : Fin 2 → ℝ) j + lam)) /
            (((![0, 1] : Fin 2 → ℝ) j - (![15 / 26, 90 / 13] : Fin 2 → ℝ) j) *
              ((![0, 1] : Fin 2 → ℝ) 0 - (![-10, 9 / 2] : Fin 2 → ℝ) j + lam))))
      (𝓝[≠] 0) (𝓝 (10 / 11)) := by
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht0 : Filter.Tendsto
        (fun lam : ℝ ↦
          ((0 - (-10)) * (0 - 15 / 26 + lam)) / ((0 - 15 / 26) * (0 - (-10) + lam)))
        (𝓝 (0 : ℝ))
        (𝓝 (((0 - (-10)) * (0 - 15 / 26 + 0)) / ((0 - 15 / 26) * (0 - (-10) + 0)))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)).div
        (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)) (by norm_num)
    have ht1 : Filter.Tendsto
        (fun lam : ℝ ↦
          ((1 - 9 / 2) * (0 - 90 / 13 + lam)) / ((1 - 90 / 13) * (0 - 9 / 2 + lam)))
        (𝓝 (0 : ℝ))
        (𝓝 (((1 - 9 / 2) * (0 - 90 / 13 + 0)) / ((1 - 90 / 13) * (0 - 9 / 2 + 0)))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)).div
        (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)) (by norm_num)
    have hmul := ht0.mul ht1
    rw [show (((((0 : ℝ) - (-10)) * (0 - 15 / 26 + 0)) /
          ((0 - 15 / 26) * (0 - (-10) + 0))) *
        (((1 - 9 / 2) * (0 - 90 / 13 + 0)) / ((1 - 90 / 13) * (0 - 9 / 2 + 0)))) =
        10 / 11 by norm_num] at hmul
    exact hmul.mono_left nhdsWithin_le_nhds
  have hL1 : Filter.Tendsto
      (fun lam : ℝ ↦
        ∏ j ∈ Finset.univ.erase (1 : Fin 2),
          (((![0, 1] : Fin 2 → ℝ) 1 - (![0, 1] : Fin 2 → ℝ) j + lam) /
            ((![0, 1] : Fin 2 → ℝ) 1 - (![0, 1] : Fin 2 → ℝ) j - lam)))
      (𝓝[≠] 0) (𝓝 1) := by
    simp only [he1, Finset.prod_singleton, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlim : Filter.Tendsto (fun lam : ℝ ↦ ((1 - 0 + lam) / (1 - 0 - lam))) (𝓝 (0 : ℝ))
        (𝓝 (((1 - 0 + 0) / (1 - 0 - 0)))) :=
      (tendsto_const_nhds.add tendsto_id).div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
    rw [show ((1 : ℝ) - 0 + 0) / (1 - 0 - 0) = 1 by norm_num] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hR1 : Filter.Tendsto
      (fun lam : ℝ ↦
        ∏ j : Fin 2,
          ((((![0, 1] : Fin 2 → ℝ) j - (![-10, 9 / 2] : Fin 2 → ℝ) j) *
              ((![0, 1] : Fin 2 → ℝ) 1 - (![15 / 26, 90 / 13] : Fin 2 → ℝ) j + lam)) /
            (((![0, 1] : Fin 2 → ℝ) j - (![15 / 26, 90 / 13] : Fin 2 → ℝ) j) *
              ((![0, 1] : Fin 2 → ℝ) 1 - (![-10, 9 / 2] : Fin 2 → ℝ) j + lam))))
      (𝓝[≠] 0) (𝓝 (-2 / 3)) := by
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht0 : Filter.Tendsto
        (fun lam : ℝ ↦
          ((0 - (-10)) * (1 - 15 / 26 + lam)) / ((0 - 15 / 26) * (1 - (-10) + lam)))
        (𝓝 (0 : ℝ))
        (𝓝 (((0 - (-10)) * (1 - 15 / 26 + 0)) / ((0 - 15 / 26) * (1 - (-10) + 0)))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)).div
        (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)) (by norm_num)
    have ht1 : Filter.Tendsto
        (fun lam : ℝ ↦
          ((1 - 9 / 2) * (1 - 90 / 13 + lam)) / ((1 - 90 / 13) * (1 - 9 / 2 + lam)))
        (𝓝 (0 : ℝ))
        (𝓝 (((1 - 9 / 2) * (1 - 90 / 13 + 0)) / ((1 - 90 / 13) * (1 - 9 / 2 + 0)))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)).div
        (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)) (by norm_num)
    have hmul := ht0.mul ht1
    rw [show (((((0 : ℝ) - (-10)) * (1 - 15 / 26 + 0)) /
          ((0 - 15 / 26) * (1 - (-10) + 0))) *
        (((1 - 9 / 2) * (1 - 90 / 13 + 0)) / ((1 - 90 / 13) * (1 - 9 / 2 + 0)))) =
        -2 / 3 by norm_num] at hmul
    exact hmul.mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_, ?_, hL0, hR0, by norm_num, hL1, hR1, by norm_num, ?_⟩
  · rw [standardDiscreteCMEq_iff]
    intro i; fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · exact ((hL0.sub hR0).eventually (isOpen_ne.mem_nhds (by norm_num))).mono fun lam hne h ↦
      hne (sub_eq_zero.mpr ((discreteRationalRSEq_iff 2 lam ![0, 1] ![-10, 9 / 2]
        ![15 / 26, 90 / 13]).mp h 0))

end UnscaledRSLimit

end Papers.arxiv_2305_18168

end
