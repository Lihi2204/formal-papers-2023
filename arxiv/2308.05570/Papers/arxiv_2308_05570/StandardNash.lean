module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Kant Bansal, Yue Chen, Pengcheng You,
   Enrique Mallada, "Intercept Function and Quantity Bidding in Two-stage Electricity Market
   with Market Power Mitigation", arXiv:2308.05570, https://arxiv.org/abs/2308.05570. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05570.StandardMarket

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard Two-Stage Symmetric Nash Equilibrium (Theorem 3 & Corollary 1)

This module formalizes the two-stage symmetric Nash equilibrium analysis of Section 3.2 and
Appendix C of *Intercept Function and Quantity Bidding in Two-stage Electricity Market with
Market Power Mitigation* (`arXiv:2308.05570`), for homogeneous generators ($c_j = c > 0$) with
$|\mathcal{G}| > 1$ and nonempty load set $\mathcal{L}$.

## Main declarations

- `Papers.arxiv_2308_05570.stdNashDenom`, `stdNashTotalDA`, `stdNashTotalRT`, `stdNashBetaD`,
  `stdNashBetaR`, `stdNashLoadDA`, `stdNashPriceDA`, `stdNashPriceRT`: exact closed-form
  equilibrium values.
- `Papers.arxiv_2308_05570.stdNash_isTwoStageNash`: existence, subgame optimality, and full
  generator/load best-response optimality on the canonical real-time subgame solver
  `(augDispatch (fun _ ↦ c), augPrice (fun _ ↦ c))`.
- `Papers.arxiv_2308_05570.stdNash_unique_symmetric`: uniqueness among all symmetric
  two-stage Nash equilibria, matching any two-stage Nash equilibrium
  with `IsSymmetricBids`.
- `Papers.arxiv_2308_05570.stdNash_prices_and_dispatches`: clearing-price formulas
  (`\eqref{nash_eqbm_wout_mpm.d}`–`\eqref{nash_eqbm_wout_mpm.e}`) and symmetric dispatches
  $g_j^d = d^d / |\mathcal{G}|$, $g_j^r = d^r / |\mathcal{G}|$.
- `stdNash_da_ge_rt_iff`: exact threshold from Corollary 1 determining when $d^d \ge d^r$.

## Source correspondence

Anchored to `main.tex`:
- `\label{nash_eqbm_wout_mpm_thrm}`, Appendix C.
- `\label{load_corollary}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_05570

open GameTheory Finset
open scoped BigOperators

section StandardSymmetricNash

variable {G L : Type*} [Fintype G] [Fintype L]

/-- Common denominator in the closed-form standard two-stage Nash equilibrium:
$b^d\left(b^r c + \frac{|\mathcal{L}|+1}{|\mathcal{G}|-1}\right)
 + b^r\left(b^r c + \frac{1}{|\mathcal{G}|-1}\right)(|\mathcal{G}|+|\mathcal{L}|-1)$. -/
noncomputable def stdNashDenom (bd br c : ℝ) (cardG cardL : ℕ) : ℝ :=
  bd * (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) +
    br * (br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1)

/-- Definitional unfolding of `stdNashDenom`. -/
theorem stdNashDenom_def (bd br c : ℝ) (cardG cardL : ℕ) :
    stdNashDenom bd br c cardG cardL =
      bd * (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) +
        br * (br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1) := rfl

private lemma card_sub_one_pos {n : ℕ} (hn : 1 < n) : (0 : ℝ) < (n : ℝ) - 1 :=
  sub_pos.mpr (Nat.one_lt_cast.mpr hn)

private lemma stdNash_param_facts {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c)
    {cardG : ℕ} (hG : 1 < cardG) :
    (cardG : ℝ) ≠ 0 ∧ (0 : ℝ) < (cardG : ℝ) - 1 ∧ (cardG : ℝ) - 1 ≠ 0 ∧
      bd ≠ 0 ∧ br ≠ 0 ∧ augCost br cardG c ≠ 0 := by
  have hGne : (cardG : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG1 := card_sub_one_pos hG
  exact ⟨hGne, hG1, hG1.ne', hbd.ne', hbr.ne', (augCost_pos hbr hG hc).ne'⟩

private lemma sum_update_add {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (a : α) (δ : ℝ) :
    ∑ x : α, Function.update f a (f a + δ) x = (∑ x : α, f x) + δ := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update f a (f a + δ)) (Finset.mem_univ a),
    Function.update_self, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  have hrest : ∑ x ∈ Finset.univ.erase a, Function.update f a (f a + δ) x =
      ∑ x ∈ Finset.univ.erase a, f x :=
    Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [hrest]; ring

/-- Positivity of `stdNashDenom bd br c cardG cardL` when `bd > 0`, `br > 0`, `c > 0`,
`1 < cardG`, and `0 < cardL`. -/
theorem stdNashDenom_pos {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c)
    {cardG cardL : ℕ} (hG : 1 < cardG) (hL : 0 < cardL) :
    0 < stdNashDenom bd br c cardG cardL := by
  rw [stdNashDenom_def]
  have hG1 := card_sub_one_pos hG
  have hGL : (0 : ℝ) < (cardG : ℝ) + (cardL : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (cardL : ℝ) := Nat.one_le_cast.mpr hL
    linarith
  have hLpos : (0 : ℝ) < (cardL : ℝ) + 1 := by positivity
  have h1 : 0 < bd * (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) := by positivity
  have h2 : 0 < br * (br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1) := by
    positivity
  linarith

/-- Total equilibrium day-ahead demand $d^d$ in the standard market. -/
noncomputable def stdNashTotalDA (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) : ℝ :=
  bd * (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) /
    stdNashDenom bd br c cardG cardL * totalD

/-- Definitional unfolding of `stdNashTotalDA`. -/
theorem stdNashTotalDA_def (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) :
    stdNashTotalDA bd br c cardG cardL totalD =
      bd * (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) /
        stdNashDenom bd br c cardG cardL * totalD := rfl

/-- Total equilibrium real-time demand $d^r$ in the standard market. -/
noncomputable def stdNashTotalRT (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) : ℝ :=
  br * (br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1) /
    stdNashDenom bd br c cardG cardL * totalD

/-- Definitional unfolding of `stdNashTotalRT`. -/
theorem stdNashTotalRT_def (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) :
    stdNashTotalRT bd br c cardG cardL totalD =
      br * (br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1) /
        stdNashDenom bd br c cardG cardL * totalD := rfl

/-- Partition identity $d^d + d^r = d$ for the standard two-stage equilibrium demand split. -/
theorem stdNashTotalDA_add_stdNashTotalRT {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c)
    {cardG cardL : ℕ} (hG : 1 < cardG) (hL : 0 < cardL) (totalD : ℝ) :
    stdNashTotalDA bd br c cardG cardL totalD + stdNashTotalRT bd br c cardG cardL totalD =
      totalD := by
  have hD : stdNashDenom bd br c cardG cardL ≠ 0 :=
    (stdNashDenom_pos hbd hbr hc hG hL).ne'
  rw [stdNashTotalDA_def, stdNashTotalRT_def, stdNashDenom_def]
  rw [stdNashDenom_def] at hD
  field_simp

/-- Equilibrium symmetric day-ahead intercept bid $\beta_j^d$ (`\eqref{nash_eqbm_wout_mpm.a1}`). -/
noncomputable def stdNashBetaD (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) : ℝ :=
  bd * c / (cardG : ℝ) * totalD +
    (br * c - ((cardG : ℝ) - 2) / ((cardG : ℝ) - 1)) /
      (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) *
      (((cardL : ℝ) + 1) / ((cardG : ℝ) * ((cardG : ℝ) - 1))) *
      stdNashTotalDA bd br c cardG cardL totalD

/-- Definitional unfolding of `stdNashBetaD`. -/
theorem stdNashBetaD_def (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) :
    stdNashBetaD bd br c cardG cardL totalD =
      bd * c / (cardG : ℝ) * totalD +
        (br * c - ((cardG : ℝ) - 2) / ((cardG : ℝ) - 1)) /
          (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) *
          (((cardL : ℝ) + 1) / ((cardG : ℝ) * ((cardG : ℝ) - 1))) *
          stdNashTotalDA bd br c cardG cardL totalD := rfl

/-- Equilibrium symmetric real-time intercept bid $\beta_j^r$ (`\eqref{nash_eqbm_wout_mpm.a2}`). -/
noncomputable def stdNashBetaR (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) : ℝ :=
  br * c / (cardG : ℝ) * totalD -
    (((cardG : ℝ) - 2) / ((cardG : ℝ) * ((cardG : ℝ) - 1))) *
      stdNashTotalRT bd br c cardG cardL totalD

/-- Definitional unfolding of `stdNashBetaR`. -/
theorem stdNashBetaR_def (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) :
    stdNashBetaR bd br c cardG cardL totalD =
      br * c / (cardG : ℝ) * totalD -
        (((cardG : ℝ) - 2) / ((cardG : ℝ) * ((cardG : ℝ) - 1))) *
          stdNashTotalRT bd br c cardG cardL totalD := rfl

/-- Equilibrium day-ahead bid $d_l^d$ of load $l \in \mathcal{L}$
(`\eqref{nash_eqbm_wout_mpm.c1}`). -/
noncomputable def stdNashLoadDA (bd br c : ℝ) (cardG cardL : ℕ) (d : L → ℝ) (l : L) : ℝ :=
  let totalD := totalDemand d
  let d_d := stdNashTotalDA bd br c cardG cardL totalD
  let d_r := stdNashTotalRT bd br c cardG cardL totalD
  bd * d l / (bd + br * ((cardG : ℝ) - 1)) +
    (bd / (1 + br * c * ((cardG : ℝ) - 1))) / (bd + br * ((cardG : ℝ) - 1)) * d_r -
    br / (bd + br * ((cardG : ℝ) - 1)) * d_d

/-- Definitional unfolding of `stdNashLoadDA`. -/
theorem stdNashLoadDA_def (bd br c : ℝ) (cardG cardL : ℕ) (d : L → ℝ) (l : L) :
    stdNashLoadDA bd br c cardG cardL d l =
      bd * d l / (bd + br * ((cardG : ℝ) - 1)) +
        (bd / (1 + br * c * ((cardG : ℝ) - 1))) / (bd + br * ((cardG : ℝ) - 1)) *
          stdNashTotalRT bd br c cardG cardL (totalDemand d) -
        br / (bd + br * ((cardG : ℝ) - 1)) *
          stdNashTotalDA bd br c cardG cardL (totalDemand d) := rfl

/-- Equilibrium day-ahead price $\lambda^d$ (`\eqref{nash_eqbm_wout_mpm.d}`). -/
noncomputable def stdNashPriceDA (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) : ℝ :=
  (br * c * ((cardG : ℝ) - 1) + 2) / (br * c * ((cardG : ℝ) - 1) + 1) * (c / (cardG : ℝ)) *
      totalD +
    (((br / bd - 1) * c + 1 / (bd * ((cardG : ℝ) - 1))) /
        (br * c * ((cardG : ℝ) - 1) + 1)) *
      (stdNashTotalDA bd br c cardG cardL totalD / (cardG : ℝ))

/-- Definitional unfolding of `stdNashPriceDA`. -/
theorem stdNashPriceDA_def (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) :
    stdNashPriceDA bd br c cardG cardL totalD =
      (br * c * ((cardG : ℝ) - 1) + 2) / (br * c * ((cardG : ℝ) - 1) + 1) * (c / (cardG : ℝ)) *
          totalD +
        (((br / bd - 1) * c + 1 / (bd * ((cardG : ℝ) - 1))) /
            (br * c * ((cardG : ℝ) - 1) + 1)) *
          (stdNashTotalDA bd br c cardG cardL totalD / (cardG : ℝ)) := rfl

/-- Equilibrium real-time price $\lambda^r$ (`\eqref{nash_eqbm_wout_mpm.e}`). -/
noncomputable def stdNashPriceRT (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) : ℝ :=
  stdNashPriceDA bd br c cardG cardL totalD +
    ((1 / ((cardG : ℝ) * ((cardG : ℝ) - 1))) *
        (((cardG : ℝ) - 2) / ((cardG : ℝ) - 1) - br * c) * totalD) /
      stdNashDenom bd br c cardG cardL

/-- Definitional unfolding of `stdNashPriceRT`. -/
theorem stdNashPriceRT_def (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) :
    stdNashPriceRT bd br c cardG cardL totalD =
      stdNashPriceDA bd br c cardG cardL totalD +
        ((1 / ((cardG : ℝ) * ((cardG : ℝ) - 1))) *
            (((cardG : ℝ) - 2) / ((cardG : ℝ) - 1) - br * c) * totalD) /
          stdNashDenom bd br c cardG cardL := rfl

private lemma sum_stdNashLoadDA_alg {bd br c u m totalD : ℝ}
    (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c) (hu : 0 < u) (hm : 0 < m) :
    let den := bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m)
    let Dd := bd * (br * c + (m + 1) / u) / den * totalD
    let Dr := br * (br * c + 1 / u) * (u + m) / den * totalD
    bd * totalD / (bd + br * u) +
        m * ((bd / (1 + br * c * u)) / (bd + br * u) * Dr) -
        m * (br / (bd + br * u) * Dd) =
      Dd := by
  dsimp only
  have hden : bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m) ≠ 0 := by positivity
  have h1 : bd + br * u ≠ 0 := by positivity
  have h2 : 1 + br * c * u ≠ 0 := by positivity
  field_simp
  ring

/-- Sum of `stdNashLoadDA` across all loads equals `stdNashTotalDA`. -/
theorem sum_stdNashLoadDA {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c)
    (hG : 1 < Fintype.card G) [Nonempty L] (d : L → ℝ) :
    ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l =
      stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hu : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := card_sub_one_pos hG
  have hm : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr hL
  simp only [stdNashLoadDA_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div,
    ← Finset.mul_sum, ← totalDemand_def, stdNashTotalDA_def, stdNashTotalRT_def,
    stdNashDenom_def]
  have halg := sum_stdNashLoadDA_alg hbd hbr hc hu hm (totalD := totalDemand d)
  have hcard : (Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1 =
      ((Fintype.card G : ℝ) - 1) + (Fintype.card L : ℝ) := by ring
  dsimp only at halg
  rw [hcard]
  exact halg

private lemma hom_invAugCostSum (br c : ℝ) :
    invAugCostSum br (fun _ : G ↦ c) = (Fintype.card G : ℝ) / augCost br (Fintype.card G) c := by
  rw [invAugCostSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]

private lemma hom_augPrice {br c : ℝ} (hbr : 0 < br) (hc : 0 < c)
    (hG : 1 < Fintype.card G) (g_d : G → ℝ) (d_r : ℝ) :
    augPrice (fun _ : G ↦ c) g_d br d_r =
      (augCost br (Fintype.card G) c * d_r + c * ∑ j : G, g_d j) / (Fintype.card G : ℝ) := by
  have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : augCost br (Fintype.card G) c ≠ 0 := (augCost_pos hbr hG hc).ne'
  have hS : invAugCostSum br (fun _ : G ↦ c) ≠ 0 :=
    (invAugCostSum_pos hbr (fun _ ↦ hc) hG).ne'
  rw [augPrice_def, hom_invAugCostSum]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

private lemma hom_augDispatch {br c : ℝ} (hbr : 0 < br) (hc : 0 < c)
    (hG : 1 < Fintype.card G) (g_d : G → ℝ) (d_r : ℝ) (j : G) :
    augDispatch (fun _ : G ↦ c) g_d br d_r j =
      (d_r + (c / augCost br (Fintype.card G) c) *
        ((∑ k : G, g_d k) - (Fintype.card G : ℝ) * g_d j)) / (Fintype.card G : ℝ) := by
  have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : augCost br (Fintype.card G) c ≠ 0 := (augCost_pos hbr hG hc).ne'
  rw [augDispatch_def, hom_augPrice hbr hc hG]
  field_simp
  ring

private lemma gen_profit_expand [DecidableEq G] {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br)
    (hc : 0 < c) (hG : 1 < Fintype.card G) (j : G) (b : G → ℝ) (D_d d_r : ℝ) (δ : ℝ) :
    let rtD : (G → ℝ) → ℝ → G → ℝ := fun gd dr ↦ augDispatch (fun _ ↦ c) gd br dr
    let rtP : (G → ℝ) → ℝ → ℝ := fun gd dr ↦ augPrice (fun _ ↦ c) gd br dr
    let b' := Function.update b j (b j + δ)
    let lam_d := clearingPrice bd D_d b
    let g_d := fun k ↦ interceptDispatch bd lam_d (b k)
    let lam_d' := clearingPrice bd D_d b'
    let g_d' := fun k ↦ interceptDispatch bd lam_d' (b' k)
    let n : ℝ := (Fintype.card G : ℝ)
    let C := augCost br (Fintype.card G) c
    let lam_r := rtP g_d d_r
    let g_r := rtD g_d d_r j
    let alpha := (n - 1) / n
    let Lgen := (lam_r * (c / C) - lam_d + c * (g_d j + g_r) * (1 - c / C)) * alpha +
        g_d j / (bd * n)
    let Qgen := alpha / (bd * n) + (c / 2) * (alpha * (1 - c / C)) ^ 2
    generatorProfit c (g_d' j) (rtD g_d' d_r j) lam_d' (rtP g_d' d_r) -
      generatorProfit c (g_d j) (rtD g_d d_r j) lam_d (rtP g_d d_r) =
        Lgen * δ - Qgen * δ ^ 2 := by
  dsimp only
  have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : augCost br (Fintype.card G) c ≠ 0 := (augCost_pos hbr hG hc).ne'
  have hbdne : bd ≠ 0 := hbd.ne'
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hsum_gd : ∀ beta : G → ℝ,
      ∑ k : G, interceptDispatch bd (clearingPrice bd D_d beta) (beta k) = D_d :=
    fun beta ↦ (@clearingPrice_iff G _ hne bd hbdne D_d beta _).mpr rfl
  have hsum_upd : ∑ k : G, Function.update b j (b j + δ) k = (∑ k : G, b k) + δ :=
    sum_update_add b j δ
  set n : ℝ := (Fintype.card G : ℝ)
  set C := augCost br (Fintype.card G) c
  set lam_d := clearingPrice bd D_d b
  set g_d := fun k ↦ interceptDispatch bd lam_d (b k)
  set lam_d' := clearingPrice bd D_d (Function.update b j (b j + δ))
  set g_d' := fun k ↦ interceptDispatch bd lam_d' (Function.update b j (b j + δ) k)
  have hlamd' : lam_d' = lam_d + δ / (bd * n) := by
    simp only [lam_d', lam_d, clearingPrice_def, hsum_upd]
    field_simp
    ring
  have hgdj' : g_d' j = g_d j - ((n - 1) / n) * δ := by
    simp only [g_d', g_d, interceptDispatch_def, Function.update_self, hlamd']
    field_simp
    ring
  have hlamp' : augPrice (fun _ : G ↦ c) g_d' br d_r =
      augPrice (fun _ : G ↦ c) g_d br d_r := by
    rw [hom_augPrice hbr hc hG, hom_augPrice hbr hc hG, hsum_gd, hsum_gd]
  have hgrj' : augDispatch (fun _ : G ↦ c) g_d' br d_r j =
      augDispatch (fun _ : G ↦ c) g_d br d_r j + (c / C) * (((n - 1) / n) * δ) := by
    rw [hom_augDispatch hbr hc hG, hom_augDispatch hbr hc hG, hsum_gd, hsum_gd, hgdj']
    dsimp only [C, n] at hC hGne ⊢
    field_simp
    ring
  simp only [generatorProfit_def]
  dsimp only [g_d', lam_d', g_d, lam_d] at hlamd' hgdj' hlamp' hgrj' ⊢
  rw [hlamp', hgrj', hgdj', hlamd']
  dsimp only [lam_d, g_d, n, C] at hC hGne ⊢
  field_simp
  ring

private lemma load_pay_expand [DecidableEq L] {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br)
    (hc : 0 < c) (hG : 1 < Fintype.card G) (d : L → ℝ) (beta_d : G → ℝ) (d_d : L → ℝ)
    (l : L) (δ : ℝ) :
    let d_d' := Function.update d_d l (d_d l + δ)
    let D_d := ∑ m : L, d_d m
    let D_d' := ∑ m : L, d_d' m
    let lam_d := clearingPrice bd D_d beta_d
    let lam_d' := clearingPrice bd D_d' beta_d
    let g_d := fun k ↦ interceptDispatch bd lam_d (beta_d k)
    let g_d' := fun k ↦ interceptDispatch bd lam_d' (beta_d k)
    let lam_r := augPrice (fun _ ↦ c) g_d br (totalDemand d - D_d)
    let lam_r' := augPrice (fun _ ↦ c) g_d' br (totalDemand d - D_d')
    let n : ℝ := (Fintype.card G : ℝ)
    let Lload := lam_d - lam_r + d_d l / (bd * n) -
        (d l - d_d l) / (br * n * (n - 1))
    let Qload := 1 / (bd * n) + 1 / (br * n * (n - 1))
    (-loadPayment (d l) (d_d' l) lam_d' lam_r') -
      (-loadPayment (d l) (d_d l) lam_d lam_r) =
        -(Lload * δ + Qload * δ ^ 2) := by
  dsimp only
  rcases stdNash_param_facts hbd hbr hc hG with ⟨hGne, hG1, hG1ne, hbdne, hbrne, -⟩
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hsum_gd : ∀ Dd : ℝ,
      ∑ k : G, interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k) = Dd :=
    fun Dd ↦ (@clearingPrice_iff G _ hne bd hbdne Dd beta_d _).mpr rfl
  have hsum_upd : ∑ m : L, Function.update d_d l (d_d l + δ) m = (∑ m : L, d_d m) + δ :=
    sum_update_add d_d l δ
  have hlamd' : clearingPrice bd (∑ m : L, Function.update d_d l (d_d l + δ) m) beta_d =
      clearingPrice bd (∑ m : L, d_d m) beta_d + δ / (bd * (Fintype.card G : ℝ)) := by
    simp only [clearingPrice_def, hsum_upd]
    field_simp
    ring
  have hlamr : augPrice (fun _ : G ↦ c)
      (fun k ↦ interceptDispatch bd (clearingPrice bd (∑ m : L, d_d m) beta_d) (beta_d k))
      br (totalDemand d - ∑ m : L, d_d m) =
      (augCost br (Fintype.card G) c * (totalDemand d - ∑ m : L, d_d m) + c * ∑ m : L, d_d m) /
        (Fintype.card G : ℝ) := by
    rw [hom_augPrice hbr hc hG, hsum_gd]
  have hlamr' : augPrice (fun _ : G ↦ c)
      (fun k ↦ interceptDispatch bd
        (clearingPrice bd (∑ m : L, Function.update d_d l (d_d l + δ) m) beta_d) (beta_d k))
      br (totalDemand d - ∑ m : L, Function.update d_d l (d_d l + δ) m) =
      augPrice (fun _ : G ↦ c)
        (fun k ↦ interceptDispatch bd (clearingPrice bd (∑ m : L, d_d m) beta_d) (beta_d k))
        br (totalDemand d - ∑ m : L, d_d m) -
        δ / (br * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1)) := by
    rw [hom_augPrice hbr hc hG, hsum_gd, hlamr, hsum_upd, augCost_def]
    field_simp
    ring
  simp only [loadPayment_def, Function.update_self]
  rw [hlamr', hlamd']
  ring

private lemma stdNash_algebraic_core {bd br c u m totalD : ℝ}
    (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c) (hu : 0 < u) (hm : 0 < m) :
    let n := u + 1
    let den := bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m)
    let Dd := bd * (br * c + (m + 1) / u) / den * totalD
    let Dr := br * (br * c + 1 / u) * (u + m) / den * totalD
    let b0 := bd * c / n * totalD +
      (br * c - (u - 1) / u) / (br * c + (m + 1) / u) * ((m + 1) / (n * u)) * Dd
    let C := 1 / (br * u) + c
    let lam_d := (Dd + n * b0) / (bd * n)
    let lam_r := (C * Dr + c * Dd) / n
    let g_d := Dd / n
    let g_r := Dr / n
    let priceDA := (br * c * u + 2) / (br * c * u + 1) * (c / n) * totalD +
      (((br / bd - 1) * c + 1 / (bd * u)) / (br * c * u + 1)) * (Dd / n)
    let priceRT := priceDA + ((1 / (n * u)) * ((u - 1) / u - br * c) * totalD) / den
    b0 = bd * c / n * totalD + bd * c * (Dr / n) * (1 - c / C) - (Dd / n) * ((u - 1) / u) ∧
      ((lam_r * (c / C) - lam_d + c * (g_d + g_r) * (1 - c / C)) * (u / n) +
        g_d / (bd * n)) = 0 ∧
      m * (lam_d - lam_r) + Dd / (bd * n) - Dr / (br * n * u) = 0 ∧
      lam_d = priceDA ∧
      lam_r = priceRT := by
  dsimp only
  have hden : bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m) ≠ 0 := by positivity
  have hC : 1 / (br * u) + c ≠ 0 := by positivity
  have h1 : br * c + (m + 1) / u ≠ 0 := by positivity
  have h2 : br * c * u + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · field_simp; ring

private lemma stdNash_algebraic_relations {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c)
    (hG : 1 < Fintype.card G) [Nonempty L] (totalD : ℝ) :
    let n : ℝ := (Fintype.card G : ℝ)
    let m : ℝ := (Fintype.card L : ℝ)
    let b0 := stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) totalD
    let Dd := stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) totalD
    let Dr := stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) totalD
    let lam_d := (Dd + n * b0) / (bd * n)
    let C := augCost br (Fintype.card G) c
    let lam_r := (C * Dr + c * Dd) / n
    let g_d := Dd / n
    let g_r := Dr / n
    b0 = bd * c / n * totalD + bd * c * (Dr / n) * (1 - c / C) - (Dd / n) * ((n - 2) / (n - 1)) ∧
      ((lam_r * (c / C) - lam_d + c * (g_d + g_r) * (1 - c / C)) * ((n - 1) / n) +
        g_d / (bd * n)) = 0 ∧
      m * (lam_d - lam_r) + Dd / (bd * n) - Dr / (br * n * (n - 1)) = 0 ∧
      lam_d = stdNashPriceDA bd br c (Fintype.card G) (Fintype.card L) totalD ∧
      lam_r = stdNashPriceRT bd br c (Fintype.card G) (Fintype.card L) totalD := by
  have hL : 0 < Fintype.card L := Fintype.card_pos
  have hu : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := card_sub_one_pos hG
  have hm : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr hL
  have hcore := stdNash_algebraic_core hbd hbr hc hu hm (totalD := totalD)
  dsimp only at hcore ⊢
  have hn : ((Fintype.card G : ℝ) - 1) + 1 = (Fintype.card G : ℝ) := by ring
  have hn2 : ((Fintype.card G : ℝ) - 1) - 1 = (Fintype.card G : ℝ) - 2 := by ring
  have hnm : ((Fintype.card G : ℝ) - 1) + (Fintype.card L : ℝ) =
      (Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1 := by ring
  rw [hn, hn2, hnm] at hcore
  simpa only [stdNashBetaD_def, stdNashTotalDA_def, stdNashTotalRT_def, stdNashDenom_def,
    stdNashPriceDA_def, stdNashPriceRT_def, augCost_def] using hcore

/-- Existence and full two-stage strategic Nash verification (`\label{nash_eqbm_wout_mpm_thrm}`,
Appendix C): for homogeneous generators with cost $c > 0$, $|\mathcal{G}| > 1$, nonempty loads,
and $b^d, b^r > 0$, the closed-form profile `(fun _ ↦ stdNashBetaD ..., stdNashLoadDA ...)` is a
two-stage Nash equilibrium on the unique real-time subgame solver
`(augDispatch (fun _ ↦ c), augPrice (fun _ ↦ c))`. -/
theorem stdNash_isTwoStageNash [DecidableEq G] [DecidableEq L] [Nonempty L]
    {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c) (hG : 1 < Fintype.card G)
    (d : L → ℝ) :
    IsTwoStageNash (fun _ : G ↦ c) d bd br
      (fun g_d d_r ↦ augDispatch (fun _ : G ↦ c) g_d br d_r)
      (fun g_d d_r ↦ augPrice (fun _ : G ↦ c) g_d br d_r)
      (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d))
      (stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d) := by
  have hne : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hL : 0 < Fintype.card L := Fintype.card_pos
  rcases stdNash_param_facts hbd hbr hc hG with ⟨hGne, hG1, hG1ne, hbdne, hbrne, hCne⟩
  rw [isTwoStageNash_def]
  refine ⟨fun g_d d_r ↦ ⟨?_, ?_⟩, ?_⟩
  · refine (isRealTimeSubgameNash_iff (fun _ ↦ hc) g_d hbr hG d_r _).mpr fun j ↦ ?_
    simp only [interceptDispatch_def]
  · refine (@clearingPrice_iff G _ hne br hbrne d_r _ _).mp ?_
    have hterm : ∀ k : G,
        interceptDispatch br (augPrice (fun _ : G ↦ c) g_d br d_r)
          (interceptDispatch br (augPrice (fun _ : G ↦ c) g_d br d_r)
            (augDispatch (fun _ : G ↦ c) g_d br d_r k)) =
          augDispatch (fun _ : G ↦ c) g_d br d_r k := fun k ↦ by
      simp only [interceptDispatch_def]; ring
    simp_rw [hterm]
    exact sum_augDispatch g_d (fun _ ↦ hc) hbr hG d_r
  · rw [GameTheory.isNashEquilibrium_iff]
    set beta_d : G → ℝ := fun _ ↦
      stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)
    set d_d : L → ℝ := stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d
    set b0 := stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)
    set Dd := stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)
    set Dr := stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)
    have hDd_sum : ∑ l : L, d_d l = Dd := sum_stdNashLoadDA hbd hbr hc hG d
    have hDr_eq : totalDemand d - Dd = Dr := by
      have hsum := stdNashTotalDA_add_stdNashTotalRT hbd hbr hc hG hL (totalDemand d)
      linarith
    have hlam_d : clearingPrice bd Dd beta_d =
        (Dd + (Fintype.card G : ℝ) * b0) / (bd * (Fintype.card G : ℝ)) := by
      rw [clearingPrice_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hgd : ∀ k : G, interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k) =
        Dd / (Fintype.card G : ℝ) := fun k ↦ by
      rw [interceptDispatch_def, hlam_d]
      change bd * ((Dd + (Fintype.card G : ℝ) * b0) / (bd * (Fintype.card G : ℝ))) - b0 =
        Dd / (Fintype.card G : ℝ)
      field_simp
      ring
    have hsum_gd : ∑ k : G, interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k) = Dd := by
      simp_rw [hgd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    have hlam_r : augPrice (fun _ : G ↦ c)
        (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k)) br Dr =
        (augCost br (Fintype.card G) c * Dr + c * Dd) / (Fintype.card G : ℝ) := by
      rw [hom_augPrice hbr hc hG, hsum_gd]
    have hgr : ∀ k : G, augDispatch (fun _ : G ↦ c)
        (fun m ↦ interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d m)) br Dr k =
        Dr / (Fintype.card G : ℝ) := fun k ↦ by
      rw [hom_augDispatch hbr hc hG, hsum_gd, hgd k]
      field_simp
      ring
    have halg := @stdNash_algebraic_relations G L _ _ bd br c hbd hbr hc hG _ (totalDemand d)
    rcases halg with ⟨-, hLgen0, hLload_sum0, -, -⟩
    rintro (j | l) y
    · have hupd : Function.update (Sum.elim beta_d d_d) (Sum.inl j) y =
          Sum.elim (Function.update beta_d j y) d_d := by
        ext (k | m) <;> simp [Function.update_apply]
      rw [hupd, twoStageUtility_inl, twoStageUtility_inl]
      dsimp only
      have hlam_d' : ∑ m : L, Sum.elim (Function.update beta_d j y) d_d (Sum.inr m) = Dd :=
        hDd_sum
      have hlam_d0 : ∑ m : L, Sum.elim beta_d d_d (Sum.inr m) = Dd := hDd_sum
      simp only [Sum.elim_inl] at hlam_d' hlam_d0 ⊢
      rw [hlam_d', hlam_d0, hDr_eq]
      have hexp := gen_profit_expand hbd hbr hc hG j beta_d Dd Dr (y - b0)
      dsimp only at hexp
      have hupd_b : Function.update beta_d j (beta_d j + (y - b0)) =
          Function.update beta_d j y := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [beta_d, b0]
        · simp [hk]
      rw [hupd_b] at hexp
      have hL0 : ((augPrice (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
            (beta_d k)) br Dr * (c / augCost br (Fintype.card G) c) -
            clearingPrice bd Dd beta_d +
            c * (interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d j) +
              augDispatch (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
                (beta_d k)) br Dr j) * (1 - c / augCost br (Fintype.card G) c)) *
            (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) +
            interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d j) /
              (bd * (Fintype.card G : ℝ))) = 0 := by
        have hsum_aug_eq : augDispatch (fun _ : G ↦ c)
            (fun k ↦ interceptDispatch bd ((Dd + (Fintype.card G : ℝ) * b0) /
              (bd * (Fintype.card G : ℝ))) (beta_d k)) br Dr j = Dr / (Fintype.card G : ℝ) := by
          rw [← hlam_d]; exact hgr j
        have hgd_eq : interceptDispatch bd ((Dd + (Fintype.card G : ℝ) * b0) /
            (bd * (Fintype.card G : ℝ))) (beta_d j) = Dd / (Fintype.card G : ℝ) := by
          rw [← hlam_d]; exact hgd j
        rw [hlam_r, hlam_d, hsum_aug_eq, hgd_eq]
        exact hLgen0
      rw [hL0, zero_mul, zero_sub] at hexp
      have hQnn : 0 ≤ (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ) /
            (bd * (Fintype.card G : ℝ)) +
            c / 2 * ((((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) *
              (1 - c / augCost br (Fintype.card G) c)) ^ 2) * (y - b0) ^ 2 := by
        have h1 : 0 ≤ (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) /
            (bd * (Fintype.card G : ℝ)) := by positivity
        have h2 : 0 ≤ c / 2 * ((((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) *
            (1 - c / augCost br (Fintype.card G) c)) ^ 2 := by positivity
        exact mul_nonneg (add_nonneg h1 h2) (sq_nonneg _)
      linarith
    · have hupd : Function.update (Sum.elim beta_d d_d) (Sum.inr l) y =
          Sum.elim beta_d (Function.update d_d l y) := by
        ext (k | m) <;> simp [Function.update_apply]
      rw [hupd, twoStageUtility_inr, twoStageUtility_inr]
      dsimp only
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hexp := load_pay_expand hbd hbr hc hG d beta_d d_d l (y - d_d l)
      dsimp only at hexp
      have hupd_d : Function.update d_d l (d_d l + (y - d_d l)) = Function.update d_d l y := by
        ext m; simp [Function.update_apply]
      rw [hupd_d] at hexp
      have hLload_l0 : clearingPrice bd (∑ m : L, d_d m) beta_d -
          augPrice (fun _ ↦ c) (fun k ↦ interceptDispatch bd
            (clearingPrice bd (∑ m : L, d_d m) beta_d) (beta_d k)) br
            (totalDemand d - ∑ m : L, d_d m) +
          d_d l / (bd * (Fintype.card G : ℝ)) -
          (d l - d_d l) / (br * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1)) = 0 := by
        rw [hDd_sum, hDr_eq, hlam_r, hlam_d]
        have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr hL
        have hLne : (Fintype.card L : ℝ) ≠ 0 := hLpos.ne'
        have hdiff_lr : ((Dd + (Fintype.card G : ℝ) * b0) / (bd * (Fintype.card G : ℝ)) -
            (augCost br (Fintype.card G) c * Dr + c * Dd) / (Fintype.card G : ℝ)) =
            (Dr / (br * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1)) -
              Dd / (bd * (Fintype.card G : ℝ))) / (Fintype.card L : ℝ) := by
          field_simp at hLload_sum0 ⊢
          linarith
        rw [hdiff_lr]
        have hdl_val : d_d l =
            bd * d l / (bd + br * ((Fintype.card G : ℝ) - 1)) +
              (bd / (1 + br * c * ((Fintype.card G : ℝ) - 1))) /
                (bd + br * ((Fintype.card G : ℝ) - 1)) * Dr -
              br / (bd + br * ((Fintype.card G : ℝ) - 1)) * Dd := stdNashLoadDA_def _ _ _ _ _ d l
        have hDne : stdNashDenom bd br c (Fintype.card G) (Fintype.card L) ≠ 0 :=
          (stdNashDenom_pos hbd hbr hc hG hL).ne'
        have hden1 : bd + br * ((Fintype.card G : ℝ) - 1) ≠ 0 := by positivity
        have hden2 : 1 + br * c * ((Fintype.card G : ℝ) - 1) ≠ 0 := by positivity
        rw [hdl_val]
        change _ = 0
        have hDd' : Dd = bd * (br * c + ((Fintype.card L : ℝ) + 1) / ((Fintype.card G : ℝ) - 1)) /
            stdNashDenom bd br c (Fintype.card G) (Fintype.card L) * totalDemand d := rfl
        have hDr' : Dr = br * (br * c + 1 / ((Fintype.card G : ℝ) - 1)) *
            ((Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1) /
            stdNashDenom bd br c (Fintype.card G) (Fintype.card L) * totalDemand d := rfl
        rw [hDd', hDr', stdNashDenom_def] at *
        field_simp
        ring
      have hQnn : 0 ≤ (1 / (bd * (Fintype.card G : ℝ)) +
          1 / (br * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1))) * (y - d_d l) ^ 2 := by
        positivity
      rw [hLload_l0, zero_mul, zero_add] at hexp
      linarith

/-- Uniqueness of the symmetric two-stage Nash equilibrium (`\label{nash_eqbm_wout_mpm_thrm}`,
Appendix C): for homogeneous generators with $c > 0$, $|\mathcal{G}| > 1$, nonempty loads, and
$b^d, b^r > 0$, any two-stage Nash equilibrium `(rtDispatch, rtPrice, beta_d, d_d)` with symmetric
day-ahead generator bids `IsSymmetricProfile beta_d` must agree identically with
`(stdNashBetaD ..., stdNashLoadDA ..., augDispatch, augPrice)`. -/
theorem stdNash_unique_symmetric [DecidableEq G] [DecidableEq L] [Nonempty L]
    {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c) (hG : 1 < Fintype.card G)
    (d : L → ℝ) {rtDispatch : (G → ℝ) → ℝ → G → ℝ} {rtPrice : (G → ℝ) → ℝ → ℝ}
    {beta_d : G → ℝ} {d_d : L → ℝ}
    (hne_eq : IsTwoStageNash (fun _ : G ↦ c) d bd br rtDispatch rtPrice beta_d d_d)
    (hsymm : GameTheory.IsSymmetricProfile beta_d) :
    (∀ j : G, beta_d j = stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) ∧
      (∀ l : L, d_d l = stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) ∧
      (∀ g_d d_r j, rtDispatch g_d d_r j = augDispatch (fun _ : G ↦ c) g_d br d_r j) ∧
      (∀ g_d d_r, rtPrice g_d d_r = augPrice (fun _ : G ↦ c) g_d br d_r) := by
  have hneG : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hL : 0 < Fintype.card L := Fintype.card_pos
  rcases stdNash_param_facts hbd hbr hc hG with ⟨hGne, hG1, hG1ne, hbdne, hbrne, hCne⟩
  rw [isTwoStageNash_def] at hne_eq
  rcases hne_eq with ⟨hrt, hstage1⟩
  have hrtD : ∀ g_d d_r j, rtDispatch g_d d_r j = augDispatch (fun _ : G ↦ c) g_d br d_r j := by
    intro g_d d_r j
    rcases hrt g_d d_r with ⟨hsub, hpr⟩
    have hbeta_r := (isRealTimeSubgameNash_iff (fun _ ↦ hc) g_d hbr hG d_r _).mp hsub j
    have hclear_eq : clearingPrice br d_r
        (fun k ↦ interceptDispatch br (rtPrice g_d d_r) (rtDispatch g_d d_r k)) =
        augPrice (fun _ : G ↦ c) g_d br d_r := by
      refine ((@clearingPrice_iff G _ hneG br hbrne d_r _ _).mp ?_).symm
      have hterm : ∀ k : G,
          interceptDispatch br (augPrice (fun _ : G ↦ c) g_d br d_r)
            (interceptDispatch br (rtPrice g_d d_r) (rtDispatch g_d d_r k)) =
          augDispatch (fun _ : G ↦ c) g_d br d_r k := fun k ↦ by
        have hk := (isRealTimeSubgameNash_iff (fun _ ↦ hc) g_d hbr hG d_r _).mp hsub k
        simp only [interceptDispatch_def] at hk ⊢
        linarith
      simp_rw [hterm]
      exact sum_augDispatch g_d (fun _ ↦ hc) hbr hG d_r
    have hrteq : rtPrice g_d d_r = augPrice (fun _ : G ↦ c) g_d br d_r := hpr.trans hclear_eq
    simp only [interceptDispatch_def] at hbeta_r
    rw [hrteq] at hbeta_r
    linarith
  have hrtP : ∀ g_d d_r, rtPrice g_d d_r = augPrice (fun _ : G ↦ c) g_d br d_r := by
    intro g_d d_r
    rcases hrt g_d d_r with ⟨hsub, hpr⟩
    have hclear_eq : clearingPrice br d_r
        (fun k ↦ interceptDispatch br (rtPrice g_d d_r) (rtDispatch g_d d_r k)) =
        augPrice (fun _ : G ↦ c) g_d br d_r := by
      refine ((@clearingPrice_iff G _ hneG br hbrne d_r _ _).mp ?_).symm
      have hterm : ∀ k : G,
          interceptDispatch br (augPrice (fun _ : G ↦ c) g_d br d_r)
            (interceptDispatch br (rtPrice g_d d_r) (rtDispatch g_d d_r k)) =
          augDispatch (fun _ : G ↦ c) g_d br d_r k := fun k ↦ by
        have hk := (isRealTimeSubgameNash_iff (fun _ ↦ hc) g_d hbr hG d_r _).mp hsub k
        simp only [interceptDispatch_def] at hk ⊢
        linarith
      simp_rw [hterm]
      exact sum_augDispatch g_d (fun _ ↦ hc) hbr hG d_r
    exact hpr.trans hclear_eq
  have hrtD_fun : rtDispatch = fun g_d d_r ↦ augDispatch (fun _ : G ↦ c) g_d br d_r := by
    funext g_d d_r j; exact hrtD g_d d_r j
  have hrtP_fun : rtPrice = fun g_d d_r ↦ augPrice (fun _ : G ↦ c) g_d br d_r := by
    funext g_d d_r; exact hrtP g_d d_r
  rw [hrtD_fun, hrtP_fun, GameTheory.isNashEquilibrium_iff] at hstage1
  rw [GameTheory.isSymmetricProfile_iff] at hsymm
  obtain ⟨j₀⟩ := hneG
  set b0 := beta_d j₀
  have hbeta_eq : beta_d = fun _ ↦ b0 := funext fun k ↦ hsymm k j₀
  set Dd := ∑ l : L, d_d l
  set Dr := totalDemand d - Dd
  have hLgen : ((augPrice (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
        (beta_d k)) br Dr * (c / augCost br (Fintype.card G) c) -
        clearingPrice bd Dd beta_d +
        c * (interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d j₀) +
          augDispatch (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
            (beta_d k)) br Dr j₀) * (1 - c / augCost br (Fintype.card G) c)) *
        (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) +
        interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d j₀) /
          (bd * (Fintype.card G : ℝ))) = 0 := by
    set Lgen := (augPrice (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
        (beta_d k)) br Dr * (c / augCost br (Fintype.card G) c) -
        clearingPrice bd Dd beta_d +
        c * (interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d j₀) +
          augDispatch (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
            (beta_d k)) br Dr j₀) * (1 - c / augCost br (Fintype.card G) c)) *
        (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) +
        interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d j₀) /
          (bd * (Fintype.card G : ℝ))
    set Qgen := (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) /
        (bd * (Fintype.card G : ℝ)) +
        c / 2 * ((((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) *
          (1 - c / augCost br (Fintype.card G) c)) ^ 2
    have hQpos : 0 < Qgen := by positivity
    have hle : ∀ δ : ℝ, Lgen * δ ≤ Qgen * δ ^ 2 := fun δ ↦ by
      have hne_j := hstage1 (Sum.inl j₀) (beta_d j₀ + δ)
      have hupd : Function.update (Sum.elim beta_d d_d) (Sum.inl j₀) (beta_d j₀ + δ) =
          Sum.elim (Function.update beta_d j₀ (beta_d j₀ + δ)) d_d := by
        ext (k | m) <;> simp [Function.update_apply]
      rw [hupd, twoStageUtility_inl, twoStageUtility_inl] at hne_j
      dsimp only at hne_j
      simp only [Sum.elim_inl, Sum.elim_inr] at hne_j
      have hexp := gen_profit_expand hbd hbr hc hG j₀ beta_d Dd Dr δ
      dsimp only at hexp
      change _ ≤ _ at hne_j
      have hdiff : generatorProfit c
            (interceptDispatch bd
              (clearingPrice bd Dd (Function.update beta_d j₀ (beta_d j₀ + δ)))
              (Function.update beta_d j₀ (beta_d j₀ + δ) j₀))
            (augDispatch (fun _ ↦ c)
              (fun k ↦ interceptDispatch bd
                (clearingPrice bd Dd (Function.update beta_d j₀ (beta_d j₀ + δ)))
                (Function.update beta_d j₀ (beta_d j₀ + δ) k)) br Dr j₀)
            (clearingPrice bd Dd (Function.update beta_d j₀ (beta_d j₀ + δ)))
            (augPrice (fun _ ↦ c)
              (fun k ↦ interceptDispatch bd
                (clearingPrice bd Dd (Function.update beta_d j₀ (beta_d j₀ + δ)))
                (Function.update beta_d j₀ (beta_d j₀ + δ) k)) br Dr) -
          generatorProfit c (interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d j₀))
            (augDispatch (fun _ ↦ c)
              (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k)) br Dr j₀)
            (clearingPrice bd Dd beta_d)
            (augPrice (fun _ ↦ c)
              (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k)) br Dr) ≤ 0 :=
        sub_nonpos.mpr hne_j
      change _ = Lgen * δ - Qgen * δ ^ 2 at hexp
      linarith
    by_contra hne0
    have h := hle (Lgen / (2 * Qgen))
    have hcontra : Lgen * (Lgen / (2 * Qgen)) - Qgen * (Lgen / (2 * Qgen)) ^ 2 =
        Lgen ^ 2 / (4 * Qgen) := by
      have hQne : Qgen ≠ 0 := hQpos.ne'
      field_simp; ring
    have hpos : 0 < Lgen ^ 2 / (4 * Qgen) := div_pos (sq_pos_of_ne_zero hne0) (by linarith)
    linarith
  have hLload : ∀ l : L,
      clearingPrice bd Dd beta_d -
        augPrice (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
          (beta_d k)) br Dr +
        d_d l / (bd * (Fintype.card G : ℝ)) -
        (d l - d_d l) / (br * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1)) = 0 := by
    intro l
    set Lload := clearingPrice bd Dd beta_d -
        augPrice (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
          (beta_d k)) br Dr +
        d_d l / (bd * (Fintype.card G : ℝ)) -
        (d l - d_d l) / (br * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1))
    set Qload := 1 / (bd * (Fintype.card G : ℝ)) +
        1 / (br * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1))
    have hQpos : 0 < Qload := by positivity
    have hle : ∀ δ : ℝ, -(Lload * δ) ≤ Qload * δ ^ 2 := fun δ ↦ by
      have hne_l := hstage1 (Sum.inr l) (d_d l + δ)
      have hupd : Function.update (Sum.elim beta_d d_d) (Sum.inr l) (d_d l + δ) =
          Sum.elim beta_d (Function.update d_d l (d_d l + δ)) := by
        ext (k | m) <;> simp [Function.update_apply]
      rw [hupd, twoStageUtility_inr, twoStageUtility_inr] at hne_l
      dsimp only at hne_l
      simp only [Sum.elim_inl, Sum.elim_inr] at hne_l
      have hexp := load_pay_expand hbd hbr hc hG d beta_d d_d l δ
      dsimp only at hexp
      change _ ≤ _ at hne_l
      linarith
    by_contra hne0
    have h := hle (-Lload / (2 * Qload))
    have hcontra : -(Lload * (-Lload / (2 * Qload))) - Qload * (-Lload / (2 * Qload)) ^ 2 =
        Lload ^ 2 / (4 * Qload) := by
      have hQne : Qload ≠ 0 := hQpos.ne'
      field_simp; ring
    have hpos : 0 < Lload ^ 2 / (4 * Qload) := div_pos (sq_pos_of_ne_zero hne0) (by linarith)
    linarith
  have hlam_d_val : clearingPrice bd Dd beta_d =
      (Dd + (Fintype.card G : ℝ) * b0) / (bd * (Fintype.card G : ℝ)) := by
    rw [clearingPrice_def, hbeta_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hgd_val : ∀ k : G, interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k) =
      Dd / (Fintype.card G : ℝ) := fun k ↦ by
    rw [interceptDispatch_def, hlam_d_val, hbeta_eq]
    field_simp
    ring
  have hsum_gd_val :
      ∑ k : G, interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k) = Dd := by
    simp_rw [hgd_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hlam_r_val : augPrice (fun _ : G ↦ c)
      (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k)) br Dr =
      (augCost br (Fintype.card G) c * Dr + c * Dd) / (Fintype.card G : ℝ) := by
    rw [hom_augPrice hbr hc hG, hsum_gd_val]
  have hgr_val : augDispatch (fun _ : G ↦ c)
      (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d) (beta_d k)) br Dr j₀ =
      Dr / (Fintype.card G : ℝ) := by
    rw [hom_augDispatch hbr hc hG, hsum_gd_val, hgd_val j₀]
    field_simp
    ring
  rw [hlam_r_val, hgd_val j₀, hgr_val, hlam_d_val] at hLgen
  set n : ℝ := (Fintype.card G : ℝ)
  set m : ℝ := (Fintype.card L : ℝ)
  set u : ℝ := (Fintype.card G : ℝ) - 1
  have hu : 0 < u := hG1
  have hm : 0 < m := Nat.cast_pos.mpr hL
  have hn_eq : n = u + 1 := by dsimp only [n, u]; ring
  have haug_val : augCost br (Fintype.card G) c = (1 + br * c * u) / (br * u) := by
    rw [augCost_def]
    have hbr_u : br * ((Fintype.card G : ℝ) - 1) = br * u := rfl
    rw [hbr_u]
    field_simp
  have hC1 : 1 - c / augCost br (Fintype.card G) c = 1 / (1 + br * c * u) := by
    rw [haug_val]
    have hden1 : 1 + br * c * u ≠ 0 := by positivity
    field_simp
    ring
  have hb0_in_Dd : b0 =
      bd * c / n * totalDemand d +
        bd * c * (Dr / n) * (1 - c / augCost br (Fintype.card G) c) -
        (Dd / n) * ((n - 2) / (n - 1)) := by
    have hLgen' : (((1 + br * c * u) / (br * u) * Dr + c * Dd) / (u + 1) *
          (c / ((1 + br * c * u) / (br * u))) - (Dd + (u + 1) * b0) / (bd * (u + 1)) +
          c * (Dd / (u + 1) + Dr / (u + 1)) * (1 / (1 + br * c * u))) * (u / (u + 1)) +
          Dd / (u + 1) / (bd * (u + 1)) = 0 := by
      have htmp := hLgen
      rw [hC1, haug_val] at htmp
      rw [hn_eq] at htmp
      exact htmp
    have hden_pos : 1 + br * c * u ≠ 0 := by positivity
    have hsol : b0 = bd * c / (u + 1) * totalDemand d +
        bd * c * (Dr / (u + 1)) * (1 / (1 + br * c * u)) -
        (Dd / (u + 1)) * ((u - 1) / u) := by
      have hDr_sub : Dr = totalDemand d - Dd := rfl
      rw [hDr_sub] at hLgen' ⊢
      field_simp at hLgen' ⊢
      linarith
    have hn2 : (u - 1) / u = (n - 2) / (n - 1) := by
      dsimp only [n, u]; ring
    rw [hC1, ← hn2, hn_eq]
    exact hsol
  have hLload_sum : ∑ l : L, (clearingPrice bd Dd beta_d -
        augPrice (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
          (beta_d k)) br Dr +
        d_d l / (bd * n) -
        (d l - d_d l) / (br * n * (n - 1))) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ hLload l
  have hLload_simp : m * (clearingPrice bd Dd beta_d -
      augPrice (fun _ ↦ c) (fun k ↦ interceptDispatch bd (clearingPrice bd Dd beta_d)
        (beta_d k)) br Dr) +
      Dd / (bd * n) -
      (totalDemand d - Dd) / (br * n * (n - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← totalDemand_def] at hLload_sum
    exact hLload_sum
  rw [hlam_r_val, hlam_d_val] at hLload_simp
  have hD1 : stdNashDenom bd br c (Fintype.card G) (Fintype.card L) =
      bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m) := by
    rw [stdNashDenom_def]
    have hu_eq : (Fintype.card G : ℝ) - 1 = u := rfl
    have hm_eq : (Fintype.card L : ℝ) = m := rfl
    have hgm : (Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1 = u + m := by
      dsimp only [u, m]; ring
    rw [hu_eq, hm_eq, hgm]
  have hden_big : bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m) ≠ 0 := by
    positivity
  have hDd_eq : Dd = stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    have hlin : m * ((Dd + (u + 1) * (bd * c / (u + 1) * totalDemand d +
          bd * c * ((totalDemand d - Dd) / (u + 1)) * (1 / (1 + br * c * u)) -
          Dd / (u + 1) * ((u - 1) / u))) / (bd * (u + 1)) -
        ((1 + br * c * u) / (br * u) * (totalDemand d - Dd) + c * Dd) / (u + 1)) +
        Dd / (bd * (u + 1)) - (totalDemand d - Dd) / (br * (u + 1) * u) = 0 := by
      have htmp := hLload_simp
      rw [hb0_in_Dd, hC1, haug_val] at htmp
      have hDr_sub : Dr = totalDemand d - Dd := rfl
      have hn2 : (n - 2) / (n - 1) = (u - 1) / u := by dsimp only [n, u]; ring
      have hu_eq : n - 1 = u := rfl
      rw [hDr_sub, hn2, hu_eq, hn_eq] at htmp
      exact htmp
    have hden4 : 1 + br * c * u ≠ 0 := by positivity
    rw [stdNashTotalDA_def, hD1]
    have hu_eq : (Fintype.card G : ℝ) - 1 = u := rfl
    have hm_eq : (Fintype.card L : ℝ) = m := rfl
    rw [hu_eq, hm_eq]
    have hdiff_Dd : (bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m)) *
        (Dd - bd * (br * c + (m + 1) / u) /
          (bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m)) * totalDemand d) =
        0 := by
      have hscaled : (bd * br * (u + 1) * (1 + br * c * u)) *
          (m * ((Dd + (u + 1) * (bd * c / (u + 1) * totalDemand d +
            bd * c * ((totalDemand d - Dd) / (u + 1)) * (1 / (1 + br * c * u)) -
            Dd / (u + 1) * ((u - 1) / u))) / (bd * (u + 1)) -
          ((1 + br * c * u) / (br * u) * (totalDemand d - Dd) + c * Dd) / (u + 1)) +
          Dd / (bd * (u + 1)) - (totalDemand d - Dd) / (br * (u + 1) * u)) = 0 := by
        rw [hlin, mul_zero]
      field_simp at hscaled ⊢
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_Dd).resolve_left hden_big)
  have hDr_eq : Dr = stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    have hsum := stdNashTotalDA_add_stdNashTotalRT hbd hbr hc hG hL (totalDemand d)
    dsimp only [Dr]; linarith
  have hb0_eq : b0 = stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    have halg := @stdNash_algebraic_relations G L _ _ bd br c hbd hbr hc hG _ (totalDemand d)
    rcases halg with ⟨hb0_rel, -, -, -, -⟩
    rw [hb0_in_Dd, hDd_eq, hDr_eq, ← hb0_rel]
  refine ⟨fun j ↦ ?_, fun l ↦ ?_, hrtD, hrtP⟩
  · rw [congr_fun hbeta_eq j, hb0_eq]
  · have hl := hLload l
    rw [hlam_r_val, hlam_d_val, hDd_eq, hDr_eq, hb0_eq] at hl
    obtain ⟨-, -, -, hlamd_eq, hlamr_eq⟩ :=
      @stdNash_algebraic_relations G L _ _ bd br c hbd hbr hc hG _ (totalDemand d)
    have hl2 : stdNashPriceDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) -
        stdNashPriceRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) +
        d_d l / (bd * (u + 1)) - (d l - d_d l) / (br * (u + 1) * u) = 0 := by
      have htmp := hl
      rw [hlamd_eq, hlamr_eq, hn_eq] at htmp
      exact htmp
    rw [stdNashPriceRT_def, hD1] at hl2
    rw [stdNashLoadDA_def, stdNashTotalDA_def, stdNashTotalRT_def, hD1]
    have hu_eq : (Fintype.card G : ℝ) - 1 = u := rfl
    have hm_eq : (Fintype.card L : ℝ) = m := rfl
    have hn_eq2 : (Fintype.card G : ℝ) = u + 1 := by dsimp only [u]; ring
    have hn2_eq : (Fintype.card G : ℝ) - 2 = u - 1 := by dsimp only [u]; ring
    have hgm_eq : (Fintype.card G : ℝ) + (Fintype.card L : ℝ) - 1 = u + m := by
      dsimp only [u, m]; ring
    rw [hu_eq, hn2_eq, hn_eq2] at hl2
    rw [hgm_eq, hu_eq, hm_eq]
    have h1 : bd + br * u ≠ 0 := by positivity
    have h2 : 1 + br * c * u ≠ 0 := by positivity
    have h3 : br * c + (m + 1) / u ≠ 0 := by positivity
    have h4 : br * c + 1 / u ≠ 0 := by positivity
    have hdiff_cancel : (1 / (bd * (u + 1)) + 1 / (br * (u + 1) * u)) * d_d l =
        (1 / (bd * (u + 1)) + 1 / (br * (u + 1) * u)) *
          (bd * d l / (bd + br * u) +
            (bd / (1 + br * c * u)) / (bd + br * u) *
              (br * (br * c + 1 / u) * (u + m) /
                (bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m)) *
                totalDemand d) -
            br / (bd + br * u) *
              (bd * (br * c + (m + 1) / u) /
                (bd * (br * c + (m + 1) / u) + br * (br * c + 1 / u) * (u + m)) *
                totalDemand d)) := by
      field_simp at hl2 ⊢
      linear_combination (1 + u * br * c) * hl2
    have hcoeff : 1 / (bd * (u + 1)) + 1 / (br * (u + 1) * u) ≠ 0 := by positivity
    exact mul_left_cancel₀ hcoeff hdiff_cancel

/-- Equilibrium dispatches and prices
(`\eqref{nash_eqbm_wout_mpm.a2}`–`\eqref{nash_eqbm_wout_mpm.e}`)
at the unique standard symmetric two-stage Nash equilibrium. -/
theorem stdNash_prices_and_dispatches [Nonempty L] {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br)
    (hc : 0 < c) (hG : 1 < Fintype.card G) (d : L → ℝ) :
    let beta_d : G → ℝ := fun _ ↦
      stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)
    let d_d : L → ℝ := stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d
    let Dd := ∑ l : L, d_d l
    let Dr := totalDemand d - Dd
    let lam_d := clearingPrice bd Dd beta_d
    let g_d := fun j ↦ interceptDispatch bd lam_d (beta_d j)
    let lam_r := augPrice (fun _ : G ↦ c) g_d br Dr
    let g_r := augDispatch (fun _ : G ↦ c) g_d br Dr
    let beta_r := fun j ↦ interceptDispatch br lam_r (g_r j)
    Dd = stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ∧
      Dr = stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ∧
      (∀ j : G, g_d j = Dd / (Fintype.card G : ℝ)) ∧
      (∀ j : G, g_r j = Dr / (Fintype.card G : ℝ)) ∧
      (∀ j : G, beta_r j = stdNashBetaR bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) ∧
      lam_d = stdNashPriceDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) ∧
      lam_r = stdNashPriceRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
  dsimp only
  have hL : 0 < Fintype.card L := Fintype.card_pos
  rcases stdNash_param_facts hbd hbr hc hG with ⟨hGne, hG1, hG1ne, hbdne, hbrne, -⟩
  have hDd : ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l =
      stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) :=
    sum_stdNashLoadDA hbd hbr hc hG d
  have hDr : totalDemand d -
      ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l =
      stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    rw [hDd]
    have hsum := stdNashTotalDA_add_stdNashTotalRT hbd hbr hc hG hL (totalDemand d)
    linarith
  have halg := @stdNash_algebraic_relations G L _ _ bd br c hbd hbr hc hG _ (totalDemand d)
  rcases halg with ⟨-, -, -, hlam_d_alg, hlam_r_alg⟩
  have hlam_d : clearingPrice bd
      (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
      (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) =
      stdNashPriceDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    rw [clearingPrice_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hDd]
    exact hlam_d_alg
  have hgd : ∀ j : G, interceptDispatch bd (clearingPrice bd
      (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
      (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
      (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) =
      (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) /
        (Fintype.card G : ℝ) := fun j ↦ by
    rw [interceptDispatch_def, clearingPrice_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hsum_gd : ∑ j : G, interceptDispatch bd (clearingPrice bd
      (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
      (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
      (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) =
      ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l := by
    rw [Finset.sum_congr rfl fun j _ ↦ hgd j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hlam_r : augPrice (fun _ : G ↦ c)
      (fun j ↦ interceptDispatch bd (clearingPrice bd
        (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
        (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
        (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
      br (totalDemand d -
        ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) =
      stdNashPriceRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    rw [hom_augPrice hbr hc hG, hsum_gd, hDd]
    rw [hDd] at hDr
    rw [hDr]
    exact hlam_r_alg
  have hgr : ∀ j : G, augDispatch (fun _ : G ↦ c)
      (fun k ↦ interceptDispatch bd (clearingPrice bd
        (∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l)
        (fun _ : G ↦ stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
        (stdNashBetaD bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)))
      br (totalDemand d -
        ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) j =
      (totalDemand d - ∑ l : L, stdNashLoadDA bd br c (Fintype.card G) (Fintype.card L) d l) /
        (Fintype.card G : ℝ) := fun j ↦ by
    rw [hom_augDispatch hbr hc hG, hsum_gd, hgd j]
    field_simp
    ring
  refine ⟨hDd, hDr, hgd, hgr, fun j ↦ ?_, hlam_d, hlam_r⟩
  rw [interceptDispatch_def, hlam_r, hgr j, hDr, stdNashBetaR_def]
  have hsum := stdNashTotalDA_add_stdNashTotalRT hbd hbr hc hG hL (totalDemand d)
  have hlam_r' : stdNashPriceRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) =
      ((1 / (br * ((Fintype.card G : ℝ) - 1)) + c) *
        stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) +
        c * stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) /
        (Fintype.card G : ℝ) := by
    rw [← hlam_r_alg, augCost_def]
  rw [hlam_r']
  have hda_plus_rt : c * stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) +
      c * stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) =
      c * totalDemand d := by linear_combination c * hsum
  have hsplit : br * (((1 / (br * ((Fintype.card G : ℝ) - 1)) + c) *
        stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) +
        c * stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) /
        (Fintype.card G : ℝ)) -
      stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) /
        (Fintype.card G : ℝ) =
      br * (c * stdNashTotalDA bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) +
        c * stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d)) /
        (Fintype.card G : ℝ) -
      (((Fintype.card G : ℝ) - 2) / ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1))) *
        stdNashTotalRT bd br c (Fintype.card G) (Fintype.card L) (totalDemand d) := by
    field_simp
    ring
  rw [hsplit, hda_plus_rt]
  ring

/-- Corollary 1: when $b^d, b^r, c > 0$, $|\mathcal{G}| > 1$,
$|\mathcal{L}| > 0$, and aggregate demand $d > 0$, day-ahead load allocation exceeds real-time
load allocation ($d^d \ge d^r$) if and only if
$b^d \ge b^r \frac{(b^r c + \frac{1}{|\mathcal{G}|-1})(|\mathcal{G}| + |\mathcal{L}| - 1)}
{b^r c + \frac{|\mathcal{L}|+1}{|\mathcal{G}|-1}}$. -/
theorem stdNash_da_ge_rt_iff {bd br c : ℝ} (hbd : 0 < bd) (hbr : 0 < br) (hc : 0 < c)
    {cardG cardL : ℕ} (hG : 1 < cardG) (hL : 0 < cardL) {totalD : ℝ} (hd : 0 < totalD) :
    stdNashTotalRT bd br c cardG cardL totalD ≤ stdNashTotalDA bd br c cardG cardL totalD ↔
      br * ((br * c + 1 / ((cardG : ℝ) - 1)) * ((cardG : ℝ) + (cardL : ℝ) - 1)) /
          (br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1)) ≤
        bd := by
  have hG1 : (0 : ℝ) < (cardG : ℝ) - 1 := by
    have : (1 : ℝ) < (cardG : ℝ) := Nat.one_lt_cast.mpr hG
    linarith
  have hDpos : 0 < stdNashDenom bd br c cardG cardL := stdNashDenom_pos hbd hbr hc hG hL
  have hLpos : 0 < br * c + ((cardL : ℝ) + 1) / ((cardG : ℝ) - 1) := by positivity
  rw [stdNashTotalRT_def, stdNashTotalDA_def]
  rw [mul_le_mul_iff_left₀ hd, div_le_div_iff₀ hDpos hDpos, mul_le_mul_iff_left₀ hDpos,
    div_le_iff₀ hLpos]
  constructor
  · intro h; linarith
  · intro h; linarith

omit [Fintype G] in
/-- The standard Nash equilibrium strategies satisfy `IsSymmetricBids`
(`Definition \ref{symm_market_eqbm}`). -/
theorem stdNash_isSymmetricBids (bd br c : ℝ) (cardG cardL : ℕ) (totalD : ℝ) :
    IsSymmetricBids (G := G) (fun _ ↦ stdNashBetaD bd br c cardG cardL totalD)
      (fun _ ↦ stdNashBetaR bd br c cardG cardL totalD) := by
  rw [isSymmetricBids_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Monopolist two-stage nonexistence (`main.tex:377`): when $|\mathcal{G}| = 1$ and $b^r > 0$, no
two-stage Nash equilibrium `IsTwoStageNash` exists under any real-time subgame selector
`(rtDispatch, rtPrice)` because the Stage-2 subgame fails to admit an equilibrium at nonzero
real-time residual demand (`d_r = 1`). -/
theorem not_exists_isTwoStageNash_card_one [DecidableEq G] [DecidableEq L] (c : G → ℝ)
    (d : L → ℝ) {bd br : ℝ} (hbr : 0 < br) (hG : Fintype.card G = 1)
    (rtDispatch : (G → ℝ) → ℝ → G → ℝ) (rtPrice : (G → ℝ) → ℝ → ℝ) :
    ¬ ∃ beta_d : G → ℝ, ∃ d_d : L → ℝ,
      IsTwoStageNash c d bd br rtDispatch rtPrice beta_d d_d := by
  rintro ⟨beta_d, d_d, hne⟩
  rw [isTwoStageNash_def] at hne
  have hsub := (hne.1 (fun _ ↦ 0) (1 : ℝ)).1
  exact not_exists_isRealTimeSubgameNash_card_one c (fun _ ↦ 0) hbr hG one_ne_zero ⟨_, hsub⟩

end StandardSymmetricNash

end Papers.arxiv_2308_05570
