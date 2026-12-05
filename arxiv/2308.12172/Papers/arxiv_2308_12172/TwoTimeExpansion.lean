module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Kozyreff, "Multiple-scale analysis of the simplest large-delay differential equation",
arXiv:2308.12172 (2023), https://arxiv.org/abs/2308.12172v1. Original paper copyright (c) 2023
Gregory Kozyreff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2308_12172.LinearEquation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Time Multiple-Scale Expansion and Solvability Hierarchy (Sections 3.1 & 3.3)

This module formalizes the two-time strained-coordinate multiple-scale expansion from
Sections 3, 3.1, and 3.3 of Gregory Kozyreff,
*Multiple-scale analysis of the simplest large-delay differential equation*
(`arXiv:2308.12172`, `KozySIREV2023pourArxiv.tex`).

## Main declarations

* `Papers.arxiv_2308_12172.strainedFastTime`, `Papers.arxiv_2308_12172.slowTime`: the strained
  fast coordinate `s(T, t) = (1 + a₁ / T + a₂ / T²) * (t / T)` (eq. `\label{eq:strain}`) and slow
  diffusive time `z(T, t) = t / T³`.
* `Papers.arxiv_2308_12172.strainedFastTime_sub_delay`,
  `Papers.arxiv_2308_12172.slowTime_sub_delay`,
  `Papers.arxiv_2308_12172.hasDerivAt_twoTimeComp`: delay shifts and chain-rule time derivative
  for two-time functions `Y(s, z)`.
* `Papers.arxiv_2308_12172.generalMapPeriodicity_iff`,
  `Papers.arxiv_2308_12172.discreteMap_secular_growth`,
  `Papers.arxiv_2308_12172.order1_solvability_forces_a1`: the `O(1)` periodicity map
  `Y₀(s, z) = r * Y₀(s - 1, z)` (so `F₀(s, z) = r⁻ˢ Y₀(s, z)` is `1`-periodic in `s`), the
  discrete secular growth `F₁(s + j, z) = F₁(s, z) - j (1 + a₁) ∂_s(rˢ F₀) / rˢ`
  (eq. `\label{discretegrowth}`), and the `O(1/T)` solvability condition `a₁ = -1`.
* `Papers.arxiv_2308_12172.twoTimeOrder2_diffusion_r_one`,
  `Papers.arxiv_2308_12172.twoTimeOrder2_diffusion_general`: the `O(T⁻²)` solvability conditions
  `∂_z Y₀ = (1 - a₂) ∂_s Y₀ + (1/2) ∂_s² Y₀` (eq. `\label{nearlythere}`, giving `a₂ = 1` for
  strict 1-periodicity when `r = 1`), and for general `r > 0`,
  `∂_z F₀ = l₀ F₀ + l₁ ∂_s F₀ + (1/2) ∂_s² F₀` with
  `l₀ = (log r)² / 2 + log r * (1 - a₂)`, `l₁ = 1 + log r - a₂`, yielding
  `a₂ = 1 + log r`, `l₀ = -(log r)² / 2`, and reduction of `F₀(s, z) = exp(l₀ z) Y(s, z)` to
  the 1-periodic diffusion equation `∂_z Y = (1/2) ∂_s² Y`.

## Source correspondence

* `KozySIREV2023pourArxiv.tex`:
  - eqs. `\label{twotime}`–`\label{eq:strain}` (lines 285–295): `strainedFastTime`, `slowTime`.
  - eqs. `\label{simple2time}`–`\label{nearlythere}` (lines 306–370):
    `strainedFastTime_sub_delay`, `slowTime_sub_delay`, `hasDerivAt_twoTimeComp`,
    `discreteMap_secular_growth`, `order1_solvability_forces_a1`,
    `twoTimeOrder2_diffusion_r_one`.
  - eqs. `\label{rneq1:order0}`–`\label{rneq1:order0bis}` & §3.3 (lines 459–511):
    `generalMapPeriodicity_iff`, `order1_solvability_forces_a1`,
    `twoTimeOrder2_diffusion_general`.

## Formalization Notes

In line 345 of the preprint, `f_1` appears as a leftover symbol for `Y_1` in the prose sentence
"causes a secular divergence of `f_1`" before eq. `\label{discretegrowth}` (which correctly
writes `Y_1(s+j, z)`). No mathematical theorem or equation is affected.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped Real

namespace Papers.arxiv_2308_12172

/-! ### 1. Strained two-time coordinates and chain rule -/

section StrainedCoordinates

/-- The strained fast time coordinate `s = (1 + a₁ / T + a₂ / T²) * (t / T)` from eq.
`\label{eq:strain}`. -/
def strainedFastTime (a₁ a₂ T t : ℝ) : ℝ :=
  (1 + a₁ / T + a₂ / T ^ 2) * (t / T)

/-- Definitional unfolding of `strainedFastTime`. -/
lemma strainedFastTime_def (a₁ a₂ T t : ℝ) :
    strainedFastTime a₁ a₂ T t = (1 + a₁ / T + a₂ / T ^ 2) * (t / T) := rfl

/-- The slow diffusive time coordinate `z = t / T³`. -/
def slowTime (T t : ℝ) : ℝ := t / T ^ 3

/-- Definitional unfolding of `slowTime`. -/
lemma slowTime_def (T t : ℝ) : slowTime T t = t / T ^ 3 := rfl

/-- Exact delay shift in the strained fast coordinate `s(t) - s(t - T) = 1 + a₁ / T + a₂ / T²`
for `T ≠ 0`. -/
theorem strainedFastTime_sub_delay (a₁ a₂ : ℝ) {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    strainedFastTime a₁ a₂ T (t - T) =
      strainedFastTime a₁ a₂ T t - (1 + a₁ / T + a₂ / T ^ 2) := by
  simp only [strainedFastTime_def]
  field_simp [hT]

/-- Exact delay shift in the slow coordinate `z(t - T) = z(t) - 1 / T²` for `T ≠ 0`. -/
theorem slowTime_sub_delay {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    slowTime T (t - T) = slowTime T t - 1 / T ^ 2 := by
  simp only [slowTime_def]
  field_simp [hT]

/-- Derivative of `strainedFastTime a₁ a₂ T` with respect to `t`. -/
theorem hasDerivAt_strainedFastTime (a₁ a₂ T t : ℝ) :
    HasDerivAt (strainedFastTime a₁ a₂ T) ((1 + a₁ / T + a₂ / T ^ 2) / T) t := by
  have h : HasDerivAt (fun u : ℝ ↦ (1 + a₁ / T + a₂ / T ^ 2) * (u / T))
      ((1 + a₁ / T + a₂ / T ^ 2) * (1 / T)) t :=
    ((hasDerivAt_id t).div_const T).const_mul _
  refine h.congr_deriv ?_
  ring

/-- Derivative of `slowTime T` with respect to `t`. -/
theorem hasDerivAt_slowTime (T t : ℝ) :
    HasDerivAt (slowTime T) (1 / T ^ 3) t := by
  have h := (hasDerivAt_id t).div_const (T ^ 3)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp [one_div])

/-- Time derivative of a two-time function `t ↦ Y (strainedFastTime a₁ a₂ T t) (slowTime T t)`
expressed in terms of partial derivatives `∂_s Y` and `∂_z Y`. -/
theorem hasDerivAt_twoTimeComp {Y : ℝ → ℝ → ℝ} {Ys Yz : ℝ → ℝ → ℝ}
    (hY : ∀ s z : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ ↦ Y p.1 p.2)
        (Ys s z • ContinuousLinearMap.fst ℝ ℝ ℝ + Yz s z • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, z))
    (a₁ a₂ T t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Y (strainedFastTime a₁ a₂ T u) (slowTime T u))
      (((1 + a₁ / T + a₂ / T ^ 2) / T) * Ys (strainedFastTime a₁ a₂ T t) (slowTime T t) +
        (1 / T ^ 3) * Yz (strainedFastTime a₁ a₂ T t) (slowTime T t)) t := by
  have hpair : HasDerivAt (fun u : ℝ ↦ (strainedFastTime a₁ a₂ T u, slowTime T u))
      ((1 + a₁ / T + a₂ / T ^ 2) / T, 1 / T ^ 3) t :=
    (hasDerivAt_strainedFastTime a₁ a₂ T t).prodMk (hasDerivAt_slowTime T t)
  have hcomp := (hY (strainedFastTime a₁ a₂ T t) (slowTime T t)).comp_hasDerivAt t hpair
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, add_apply,
    smul_apply]
  ring

end StrainedCoordinates

/-! ### 2. Perturbative hierarchy, secular divergence, and solvability conditions (§3.1 & §3.3) -/

section PerturbativeHierarchy

/-- Leading-order map condition `Y₀(s, z) = r * Y₀(s - 1, z)` (eqs. `\label{2time:order0}` and
`\label{rneq1:order0}`). When `r > 0`, factoring out `r ^ s` as `Y₀(s, z) = r ^ s * F₀(s, z)`
reduces this to strict 1-periodicity `F₀(s, z) = F₀(s - 1, z)`. -/
theorem generalMapPeriodicity_iff {r : ℝ} (hr : 0 < r) (Y₀ F₀ : ℝ → ℝ → ℝ)
    (hfac : ∀ s z : ℝ, Y₀ s z = r ^ s * F₀ s z) :
    (∀ s z : ℝ, Y₀ s z = r * Y₀ (s - 1) z) ↔ ∀ s z : ℝ, F₀ s z = F₀ (s - 1) z := by
  have hrpow : ∀ s : ℝ, r * r ^ (s - 1) = r ^ s := fun s ↦ by
    calc r * r ^ (s - 1) = r ^ (1 : ℝ) * r ^ (s - 1) := by rw [Real.rpow_one]
      _ = r ^ (1 + (s - 1)) := (Real.rpow_add hr 1 (s - 1)).symm
      _ = r ^ s := by congr 1; ring
  have hrpos : ∀ s : ℝ, 0 < r ^ s := fun s ↦ Real.rpow_pos_of_pos hr s
  constructor
  · intro h s z
    have hs := h s z
    rw [hfac s z, hfac (s - 1) z] at hs
    have hs' : r ^ s * F₀ s z = r ^ s * F₀ (s - 1) z := by
      calc r ^ s * F₀ s z = r * (r ^ (s - 1) * F₀ (s - 1) z) := hs
        _ = (r * r ^ (s - 1)) * F₀ (s - 1) z := by ring
        _ = r ^ s * F₀ (s - 1) z := by rw [hrpow s]
    exact mul_left_cancel₀ (hrpos s).ne' hs'
  · intro h s z
    rw [hfac s z, hfac (s - 1) z, ← h s z]
    calc r ^ s * F₀ s z = (r * r ^ (s - 1)) * F₀ s z := by rw [hrpow s]
      _ = r * (r ^ (s - 1) * F₀ s z) := by ring

/-- Discrete secular divergence along the iterated map `F₁(s, z) = F₁(s - 1, z) + G(s, z)` where
`G` is 1-periodic in `s` (eqs. `\label{discretegrowth}` and line 487):
for every `j : ℕ`, `F₁(s + j, z) = F₁(s, z) + j * G(s, z)`. -/
theorem discreteMap_secular_growth (F₁ G : ℝ → ℝ → ℝ)
    (hG : ∀ s z : ℝ, G (s + 1) z = G s z)
    (hstep : ∀ s z : ℝ, F₁ s z = F₁ (s - 1) z + G s z)
    (s z : ℝ) (j : ℕ) :
    F₁ (s + j) z = F₁ s z + (j : ℝ) * G s z := by
  induction j with
  | zero => simp
  | succ k ih =>
      have hG_shift : ∀ m : ℕ, G (s + m) z = G s z := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
            have : s + ((m + 1 : ℕ) : ℝ) = (s + m) + 1 := by push_cast; ring
            rw [this, hG, ihm]
      have h1 : s + ((k + 1 : ℕ) : ℝ) = (s + k) + 1 := by push_cast; ring
      have h2 := hstep (s + k + 1) z
      have h3 : s + k + 1 - 1 = s + k := by ring
      rw [h3] at h2
      have hG_succ : G (s + (k : ℝ) + 1) z = G s z := by
        rw [hG, hG_shift k]
      rw [h1, h2, ih, hG_succ]
      push_cast
      ring

/-- Secular non-divergence criterion at `O(1/T)` (eqs. `\label{discretegrowth}`, lines 346–353 and
485–492): for a 1-periodic spatial profile `G`, if `F₁(s + j, z) - F₁(s, z)` stays bounded as
`j → ∞`, then the forcing term `G(s, z)` must vanish identically; in particular, when
`G(s, z) = -(1 + a₁) * (log r * F₀(s, z) + ∂_s F₀(s, z))` with `log r * F₀ + ∂_s F₀ ≠ 0` at
some `(s, z)`, non-divergence forces `a₁ = -1`. -/
theorem order1_solvability_forces_a1 {F₁ F₀ F₀s : ℝ → ℝ → ℝ} {r a₁ : ℝ}
    (hper : ∀ s z : ℝ, F₀ (s + 1) z = F₀ s z)
    (hper_deriv : ∀ s z : ℝ, F₀s (s + 1) z = F₀s s z)
    (hstep : ∀ s z : ℝ, F₁ s z = F₁ (s - 1) z -
      (1 + a₁) * (Real.log r * F₀ s z + F₀s s z))
    (hbdd : ∀ s z : ℝ, ∃ M : ℝ, ∀ j : ℕ, |F₁ (s + j) z| ≤ M)
    (hnontriv : ∃ s z : ℝ, Real.log r * F₀ s z + F₀s s z ≠ 0) :
    a₁ = -1 := by
  let G : ℝ → ℝ → ℝ := fun s z ↦ -(1 + a₁) * (Real.log r * F₀ s z + F₀s s z)
  have hG : ∀ s z : ℝ, G (s + 1) z = G s z := fun s z ↦ by
    simp only [G, hper s z, hper_deriv s z]
  have hstep' : ∀ s z : ℝ, F₁ s z = F₁ (s - 1) z + G s z := fun s z ↦ by
    have := hstep s z
    simp only [G]
    linarith
  obtain ⟨s₀, z₀, hne⟩ := hnontriv
  obtain ⟨M, hM⟩ := hbdd s₀ z₀
  have hG0 : G s₀ z₀ = 0 := by
    by_contra hGne
    have hpos : 0 < |G s₀ z₀| := abs_pos.mpr hGne
    obtain ⟨j, hj⟩ := exists_nat_gt ((M + |F₁ s₀ z₀|) / |G s₀ z₀|)
    have hgrow := discreteMap_secular_growth F₁ G hG hstep' s₀ z₀ j
    have hbd_j : (j : ℝ) * |G s₀ z₀| ≤ M + |F₁ s₀ z₀| := by
      have h1 : (j : ℝ) * |G s₀ z₀| = |F₁ (s₀ + j) z₀ - F₁ s₀ z₀| := by
        have hjabs : (j : ℝ) = |(j : ℝ)| := (abs_of_nonneg (Nat.cast_nonneg j)).symm
        calc (j : ℝ) * |G s₀ z₀| = |(j : ℝ)| * |G s₀ z₀| := congrArg (· * |G s₀ z₀|) hjabs
          _ = |(j : ℝ) * G s₀ z₀| := (abs_mul _ _).symm
          _ = |F₁ (s₀ + j) z₀ - F₁ s₀ z₀| := by rw [hgrow, add_sub_cancel_left]
      calc (j : ℝ) * |G s₀ z₀| = |F₁ (s₀ + j) z₀ - F₁ s₀ z₀| := h1
        _ ≤ |F₁ (s₀ + j) z₀| + |F₁ s₀ z₀| := abs_sub _ _
        _ ≤ M + |F₁ s₀ z₀| := add_le_add_left (hM j) _
    have hlt : M + |F₁ s₀ z₀| < (j : ℝ) * |G s₀ z₀| := (div_lt_iff₀ hpos).mp hj
    linarith
  have hmul : (1 + a₁) * (Real.log r * F₀ s₀ z₀ + F₀s s₀ z₀) = 0 := by
    dsimp only [G] at hG0
    linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · linarith
  · exact absurd h2 hne

/-- `O(T⁻²)` solvability equation for `r = 1` with `a₁ = -1` (eq. `\label{nearlythere}`, lines
355–369): setting `a₂ = 1` eliminates the drift `(1 - a₂) ∂_s Y₀`, reducing to the diffusion
equation `∂_z Y₀ = (1/2) ∂_s² Y₀`. -/
theorem twoTimeOrder2_diffusion_r_one (Y₀z Y₀s Y₀ss : ℝ → ℝ → ℝ) (a₂ : ℝ)
    (hsolv : ∀ s z : ℝ, Y₀z s z = (1 - a₂) * Y₀s s z + (1 / 2) * Y₀ss s z)
    (ha₂ : a₂ = 1) :
    ∀ s z : ℝ, Y₀z s z = (1 / 2) * Y₀ss s z := fun s z ↦ by
  have h := hsolv s z
  rw [ha₂] at h
  linarith

/-- `O(T⁻²)` solvability equation for general `r > 0` with `a₁ = -1` (lines 494–510):
`∂_z F₀ = l₀ F₀ + l₁ ∂_s F₀ + (1/2) ∂_s² F₀` with
`l₀ = (log r)² / 2 + log r * (1 - a₂)` and `l₁ = 1 + log r - a₂`.
Choosing `a₂ = 1 + log r` sets `l₁ = 0` and `l₀ = -(log r)² / 2`, and substituting
`F₀(s, z) = exp(l₀ z) Y(s, z)` yields `∂_z Y = (1/2) ∂_s² Y`. -/
theorem twoTimeOrder2_diffusion_general {r : ℝ} (F₀ F₀s F₀ss F₀z : ℝ → ℝ → ℝ) (a₂ : ℝ)
    (hsolv : ∀ s z : ℝ, F₀z s z =
      ((Real.log r) ^ 2 / 2 + Real.log r * (1 - a₂)) * F₀ s z +
        (1 + Real.log r - a₂) * F₀s s z + (1 / 2) * F₀ss s z)
    (ha₂ : a₂ = 1 + Real.log r)
    (Y Yz Yss : ℝ → ℝ → ℝ)
    (hY_def : ∀ s z : ℝ, F₀ s z = Real.exp ((-(Real.log r) ^ 2 / 2) * z) * Y s z)
    (hYz : ∀ s z : ℝ, F₀z s z =
      Real.exp ((-(Real.log r) ^ 2 / 2) * z) *
        ((-(Real.log r) ^ 2 / 2) * Y s z + Yz s z))
    (hYss : ∀ s z : ℝ, F₀ss s z = Real.exp ((-(Real.log r) ^ 2 / 2) * z) * Yss s z) :
    ∀ s z : ℝ, Yz s z = (1 / 2) * Yss s z := by
  intro s z
  have h := hsolv s z
  rw [ha₂, hY_def s z, hYz s z, hYss s z] at h
  have hexp_ne : Real.exp ((-(Real.log r) ^ 2 / 2) * z) ≠ 0 := (Real.exp_pos _).ne'
  have hl0 : (Real.log r) ^ 2 / 2 + Real.log r * (1 - (1 + Real.log r)) =
      -(Real.log r) ^ 2 / 2 := by ring
  have hl1 : 1 + Real.log r - (1 + Real.log r) = 0 := by ring
  rw [hl0, hl1, zero_mul, add_zero] at h
  have hfac : Real.exp ((-(Real.log r) ^ 2 / 2) * z) * (Yz s z - (1 / 2) * Yss s z) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hfac with he | hd
  · exact absurd he hexp_ne
  · exact sub_eq_zero.mp hd

end PerturbativeHierarchy

end Papers.arxiv_2308_12172
