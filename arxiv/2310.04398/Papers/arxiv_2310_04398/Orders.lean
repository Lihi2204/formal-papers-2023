module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Johnson, Andrew Lavengood-Ryan,
   "Analysis and Algorithmic Construction of Self-Assembled DNA Complexes", arXiv:2310.04398 (v1),
   https://arxiv.org/abs/2310.04398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2310_04398.Spectrum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diophantine Graph-Order Classifications and Lower Density Bounds

This module formalizes Subsection 3.1 (`Results.tex` lines 135--391) of Cory Johnson and Andrew
Lavengood-Ryan, *Analysis and Algorithmic Construction of Self-Assembled DNA Complexes*
(`arXiv:2310.04398v1`).

We analyze the two-variable linear Diophantine equation $(e_1 + 1)x + (-e_2 + 1)y = n$ governing
realized graph orders of $P = \{\{a^{e_1}\}, \{\hat{a}^{e_2}\}, \{\hat{a}\}\}$, prove forward
necessity of gcd divisibility, exhibit a counterexample ($e_1 = 9$, $e_2 = 7$, $n = 6$) to the
unguarded converse alongside a sharp repaired threshold sufficiency theorem, prove the odd-$e_1$
equal-arm characterization and its $e_1 = e_2 = 3$ specialization, and establish the coprime
threshold bound $\eta$ and lower density bound $\zeta$, including the complete realized-order
classification for $P = \{\{a^6\}, \{\hat{a}^4\}, \{\hat{a}\}\}$.

## Main declarations

* `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_iff_diophantine`,
  `Papers.«arxiv-2310.04398».dvd_and_minOrder_le_of_realizesOrder`,
  `Papers.«arxiv-2310.04398».minOrder_singleBondPot_nine_seven`,
  `Papers.«arxiv-2310.04398».not_realizesOrder_singleBondPot_nine_seven_six`,
  `Papers.«arxiv-2310.04398».counterexample_mainthm_converse`: two-variable Diophantine
  reformulation, gcd divisibility, and $e_1 = 9$, $e_2 = 7$ counterexample.
* `Papers.«arxiv-2310.04398».etaBound`, `Papers.«arxiv-2310.04398».etaBoundRat`,
  `Papers.«arxiv-2310.04398».realizesOrder_of_dvd_of_ge_etaBound_div`,
  `Papers.«arxiv-2310.04398».realizesOrder_of_ge_etaBound`,
  `Papers.«arxiv-2310.04398».lowerDensityBound_le_ceil_etaBound`: threshold $\eta$, repaired
  gcd-$d$ and coprime sufficiency theorems, and lower density bound $\zeta \le \lceil \eta \rceil$.
* `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_odd_self_iff`,
  `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_three_three`,
  `Papers.«arxiv-2310.04398».spectrum_singleBondTiles_six_four`,
  `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_six_four_iff`,
  `Papers.«arxiv-2310.04398».lowerDensityBound_singleBondPot_six_four`: odd equal-arm
  characterization and complete order classification for
  $P = \{\{a^6\}, \{\hat{a}^4\}, \{\hat{a}\}\}$.

## Source correspondence

Source file: `Results.tex` (`\label{sec:Results}`, lines 135--391):

* `\label{mainthm}`, `\label{equ:system}`, `\label{dioequ}`, `\label{cor:e1_odd}`
  (`Results.tex` lines 141--221): `realizesOrder_singleBondPot_iff_diophantine`,
  `realizesOrder_singleBondPot_iff_int_diophantine`, `dvd_and_minOrder_le_of_realizesOrder`,
  `exists_mul_gcd_and_minOrder_le_of_realizesOrder`,
  `realizesOrder_singleBondPot_iff_dvd_and_diophantine`,
  `exists_realizesWithDist_singleBondTiles_nine_seven_min`, `minOrder_singleBondPot_nine_seven`,
  `not_realizesOrder_singleBondPot_nine_seven_six`, `realizesOrder_singleBondPot_nine_seven_lt_ten`,
  `counterexample_mainthm_converse`, `realizesOrder_of_dvd_of_ge_etaBound_div`,
  `gcd_singleBondPot_eq_two_of_odd_of_eq`, `minOrder_singleBondPot_of_eq`,
  `realizesOrder_singleBondPot_of_eq`, `realizesOrder_singleBondPot_odd_self_iff`,
  `minOrder_singleBondPot_three_three`, `realizesOrder_singleBondPot_three_three`.
* `\label{canonex}`, `\label{zeta}`, `\label{thm:lwrbnd}` and Remark (`Results.tex` lines
  238--391): `etaBound`, `etaBoundRat`, `etaBound_eq_of_pos`, `realizesOrder_of_ge_etaBound`,
  `realizesOrder_of_ge_etaBoundRat`, `counterexample_thm_lwrbnd_proof_step`,
  `lowerDensitySet_nonempty_of_coprime`, `lowerDensityBound_le_ceil_etaBound`,
  `lowerDensityBound_eq_of_mem_of_not_realizesOrder_pred`, `spectrum_singleBondTiles_six_four`,
  `exists_realizesWithDist_singleBondTiles_six_four_min`,
  `realizesOrder_singleBondPot_six_four_iff`, `realizesOrder_singleBondPot_six_four_five`,
  `minOrder_singleBondPot_six_four`, `lowerDensityBound_singleBondPot_six_four`.

## Formalization notes

* In `\label{mainthm}` (`Results.tex` lines 141--173), the forward implication ($n$ is a positive
  multiple of $d = \gcd(e_1 + 1, -e_2 + 1)$ with $n \ge m_P$) holds unconditionally, whereas the
  converse omits the nonnegativity constraints $x, y, z \ge 0$ when reducing to the two-variable
  linear Diophantine equation $(e_1 + 1)x + (-e_2 + 1)y = n$. For $e_1 = 9$, $e_2 = 7$, one has
  $d = \gcd(10, -6) = 2 \ne 1$ and $m_P = 4$, yet $n = 6 = 3 \cdot 2 \ge m_P$ is not realized
  (`counterexample_mainthm_converse`); sufficiency holds for all multiples $n$ of $d$ above
  $\eta / d$ (`realizesOrder_of_dvd_of_ge_etaBound_div`).
* In the prose following `\label{canonex}` (`Results.tex` line 275), order $5$ is written in place
  of the excluded order $6$ for $P = \{\{a^6\}, \{\hat{a}^4\}, \{\hat{a}\}\}$ (after the preceding
  sentence notes the excluded orders $1, 2, 3, 6$); order $5$ is realized with distribution
  $(2, 3, 0)$ (`realizesOrder_singleBondPot_six_four_five`,
  `realizesOrder_singleBondPot_six_four_iff`).
* In the proof of `\label{thm:lwrbnd}` (`Results.tex` lines 358--362), the inequality
  $x_1 - (e_2 - 1) < e_2 - 1$ for the minimal lattice point $(x_1, f(x_1))$ with $x \ge e_2 - 1$
  and $f(x) \ge e_1 + 1$ fails for sufficiently large $n$: at $e_1 = 7$, $e_2 = 4$, and
  $n = 20 \ge \eta = 88/7$, the minimal point is $(7, 12)$, for which $7 - (4 - 1) = 4 \ge 3$
  (`counterexample_thm_lwrbnd_proof_step`). Theorem `\label{thm:lwrbnd}` itself remains valid
  (`realizesOrder_of_ge_etaBound`).
-/

public section

namespace Papers.arxiv_2310_04398

open Set Graph
open scoped BigOperators Graph

universe w

/-! ### Linear Diophantine Order Analysis, Counterexample, and Repaired Sufficiency -/

/-- Two-variable nonnegative Diophantine reformulation of realized orders (`0 < e₁`, `1 < e₂`):
`singleBondPot e₁ e₂` realizes order `n` if and only if `0 < n` and there exist `x y : ℕ` with
`(e₁ + 1) * x = n + (e₂ - 1) * y` and `e₂ * y ≤ e₁ * x`. -/
theorem realizesOrder_singleBondPot_iff_diophantine {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    (n : ℕ) :
    RealizesOrder (singleBondPot e₁ e₂) n ↔
      0 < n ∧ ∃ x y : ℕ, (e₁ + 1) * x = n + (e₂ - 1) * y ∧ e₂ * y ≤ e₁ * x := by
  rw [realizesOrder_singleBondPot_iff he₁ he₂ n]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, y, z, hsum, hbal⟩; refine ⟨x, y, ?_, by omega⟩; zify [he₂.le]; linarith
  · rintro ⟨x, y, hdio, hle⟩; refine ⟨x, y, e₁ * x - e₂ * y, ?_, by omega⟩
    zify [he₂.le, hle] at hdio ⊢; linarith

/-- Integer linear Diophantine reformulation of realized orders (`0 < e₁`, `1 < e₂`):
`singleBondPot e₁ e₂` realizes order `n` if and only if `0 < n` and there exist `x y : ℕ` satisfying
$(e_1 + 1)x + (-e_2 + 1)y = n$ with $e_2 y \le e_1 x$. -/
theorem realizesOrder_singleBondPot_iff_int_diophantine {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    (n : ℕ) :
    RealizesOrder (singleBondPot e₁ e₂) n ↔
      0 < n ∧ ∃ x y : ℕ,
        ((e₁ : ℤ) + 1) * (x : ℤ) + (-(e₂ : ℤ) + 1) * (y : ℤ) = (n : ℤ) ∧ e₂ * y ≤ e₁ * x := by
  rw [realizesOrder_singleBondPot_iff_diophantine he₁ he₂ n]
  refine and_congr_right fun _ ↦ exists_congr fun x ↦ exists_congr fun y ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h ↦ by zify [he₂.le] at h; linarith, fun h ↦ by zify [he₂.le]; linarith⟩

/-- Forward necessity of gcd divisibility and minimum-order bound: if `0 < e₁`, `1 < e₂`, and
`singleBondPot e₁ e₂` realizes order `n`, then $\gcd(e_1 + 1, -e_2 + 1) \mid n$ and
`minOrder (singleBondPot e₁ e₂) ≤ n`. -/
theorem dvd_and_minOrder_le_of_realizesOrder {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) {n : ℕ}
    (hn : RealizesOrder (singleBondPot e₁ e₂) n) :
    Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) ∣ n ∧ minOrder (singleBondPot e₁ e₂) ≤ n := by
  refine ⟨?_, minOrder_le_of_realizesOrder hn⟩
  obtain ⟨_, x, y, hdio, _⟩ := (realizesOrder_singleBondPot_iff_int_diophantine he₁ he₂ n).mp hn
  set a : ℤ := (e₁ : ℤ) + 1; set b : ℤ := -(e₂ : ℤ) + 1
  exact Int.natCast_dvd_natCast.mp
    (hdio ▸ dvd_add ((Int.gcd_dvd_left a b).mul_right _) ((Int.gcd_dvd_right a b).mul_right _))

/-- Multiplicative form of the forward necessity theorem: every order `n` realized by
`singleBondPot e₁ e₂` (`0 < e₁`, `1 < e₂`) has the form `n = k * d` for some `0 < k` with
`d = Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1)` and `minOrder (singleBondPot e₁ e₂) ≤ n`. -/
theorem exists_mul_gcd_and_minOrder_le_of_realizesOrder {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    {n : ℕ} (hn : RealizesOrder (singleBondPot e₁ e₂) n) :
    ∃ k : ℕ, 0 < k ∧ n = k * Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) ∧
      minOrder (singleBondPot e₁ e₂) ≤ n := by
  obtain ⟨⟨k, hk⟩, hmin⟩ := dvd_and_minOrder_le_of_realizesOrder he₁ he₂ hn
  have hn_pos : 0 < n := hn.pos
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    exacts [by simp at hk; omega, hpos]
  exact ⟨k, hk_pos, by rw [hk, mul_comm], hmin⟩

/-- Exact characterization combining gcd divisibility with the two-variable nonnegative Diophantine
system (`0 < e₁`, `1 < e₂`). -/
theorem realizesOrder_singleBondPot_iff_dvd_and_diophantine {e₁ e₂ : ℕ} (he₁ : 0 < e₁)
    (he₂ : 1 < e₂) (n : ℕ) :
    RealizesOrder (singleBondPot e₁ e₂) n ↔
      Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) ∣ n ∧ 0 < n ∧
        ∃ x y : ℕ, (e₁ + 1) * x = n + (e₂ - 1) * y ∧ e₂ * y ≤ e₁ * x :=
  ⟨fun h ↦ ⟨(dvd_and_minOrder_le_of_realizesOrder he₁ he₂ h).1,
      (realizesOrder_singleBondPot_iff_diophantine he₁ he₂ n).mp h⟩,
    fun ⟨_, h⟩ ↦ (realizesOrder_singleBondPot_iff_diophantine he₁ he₂ n).mpr h⟩

/-- Complete classification of orders `n < 10` realized by `singleBondPot 9 7`
($P = \{\{a^9\}, \{\hat{a}^7\}, \{\hat{a}\}\}$): only orders `4` and `8` are realized below `10`. -/
theorem realizesOrder_singleBondPot_nine_seven_lt_ten :
    {n : ℕ | n < 10 ∧ RealizesOrder (singleBondPot 9 7) n} = {4, 8} := by
  ext n; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    realizesOrder_singleBondPot_iff_diophantine (by decide : 0 < 9) (by decide : 1 < 7)]
  refine ⟨fun ⟨_, _, _, _, _, _⟩ ↦ by omega, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  exacts [⟨by decide, by decide, 1, 1, by decide, by decide⟩,
    ⟨by decide, by decide, 2, 2, by decide, by decide⟩]

/-- The pot `singleBondTiles 9 7` realizes a loopless multigraph of order `4` with tile
distribution `![1, 1, 2]`. -/
theorem exists_realizesWithDist_singleBondTiles_nine_seven_min :
    ∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ V(G).ncard = 4 ∧ RealizesWithDist (singleBondTiles 9 7) G ![1, 1, 2] := by
  simpa using exists_realizesWithDist_singleBondTiles_divAlg (by decide : 0 < 9) (by decide : 1 < 7)

/-- The pot `singleBondPot 9 7` has minimum realized order `4` (realized by `![1, 1, 2]`). -/
theorem minOrder_singleBondPot_nine_seven : minOrder (singleBondPot 9 7) = 4 := by
  have h4_mem : 4 ∈ ({4, 8} : Set ℕ) := by simp
  rw [← realizesOrder_singleBondPot_nine_seven_lt_ten] at h4_mem
  have hle : minOrder (singleBondPot 9 7) ≤ 4 := minOrder_le_of_realizesOrder h4_mem.2
  have hmem : minOrder (singleBondPot 9 7) ∈ ({4, 8} : Set ℕ) :=
    realizesOrder_singleBondPot_nine_seven_lt_ten ▸ ⟨by omega, minOrder_mem ⟨4, h4_mem.2⟩⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h4 | h8 <;> omega

/-- Order `6` is not realized by `singleBondPot 9 7`, even though $\gcd(9 + 1, -7 + 1) = 2 \ne 1$
divides `6` and `minOrder (singleBondPot 9 7) = 4 ≤ 6`. -/
theorem not_realizesOrder_singleBondPot_nine_seven_six :
    ¬ RealizesOrder (singleBondPot 9 7) 6 := fun h6 ↦ by
  have hmem : 6 ∈ ({4, 8} : Set ℕ) :=
    realizesOrder_singleBondPot_nine_seven_lt_ten ▸ ⟨by decide, h6⟩
  simp at hmem

/-- Counterexample to the unguarded converse of the gcd-multiple characterization: at `e₁ = 9`,
`e₂ = 7` (`0 < e₁`, `1 < e₂`, `e₂ ≤ e₁`), `d = Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = 2 ≠ 1` and
`minOrder (singleBondPot 9 7) = 4 ≤ 6`, yet `n = 3 * 2 = 6` (`0 < k`) is not realized. -/
theorem counterexample_mainthm_converse :
    ∃ e₁ e₂ d k n : ℕ,
      0 < e₁ ∧ 1 < e₂ ∧ e₂ ≤ e₁ ∧ 0 < k ∧
      Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = d ∧ d ≠ 1 ∧
      n = k * d ∧ minOrder (singleBondPot e₁ e₂) ≤ n ∧
      ¬ RealizesOrder (singleBondPot e₁ e₂) n :=
  ⟨9, 7, 2, 3, 6, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
    minOrder_singleBondPot_nine_seven.le.trans (by decide),
    not_realizesOrder_singleBondPot_nine_seven_six⟩

/-- Real threshold $\eta = \max\{\frac{(e_1 + 1)(e_1 + e_2)}{e_1},
\frac{(e_2 - 1)(e_1 + e_2)}{e_2}\}$ bounding the Frobenius / lower-density gap. -/
noncomputable def etaBound (e₁ e₂ : ℕ) : ℝ :=
  max (((e₁ : ℝ) + 1) * (e₁ + e₂) / e₁) (((e₂ : ℝ) - 1) * (e₁ + e₂) / e₂)

theorem etaBound_def (e₁ e₂ : ℕ) :
    etaBound e₁ e₂ =
      max (((e₁ : ℝ) + 1) * (e₁ + e₂) / e₁) (((e₂ : ℝ) - 1) * (e₁ + e₂) / e₂) := (rfl)

/-- Rational counterpart of `etaBound e₁ e₂`. -/
def etaBoundRat (e₁ e₂ : ℕ) : ℚ :=
  max (((e₁ : ℚ) + 1) * (e₁ + e₂) / e₁) (((e₂ : ℚ) - 1) * (e₁ + e₂) / e₂)

theorem etaBoundRat_def (e₁ e₂ : ℕ) :
    etaBoundRat e₁ e₂ =
      max (((e₁ : ℚ) + 1) * (e₁ + e₂) / e₁) (((e₂ : ℚ) - 1) * (e₁ + e₂) / e₂) := (rfl)
@[simp] theorem cast_etaBoundRat (e₁ e₂ : ℕ) : (etaBoundRat e₁ e₂ : ℝ) = etaBound e₁ e₂ := by
  simp [etaBound_def, etaBoundRat_def]

/-- For `0 < e₁` and `0 < e₂`, $\eta = \frac{(e_1 + 1)(e_1 + e_2)}{e_1}$ since
$\frac{e_2 - 1}{e_2} < 1 < \frac{e_1 + 1}{e_1}$. -/
theorem etaBound_eq_of_pos {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    etaBound e₁ e₂ = ((e₁ : ℝ) + 1) * (e₁ + e₂) / e₁ := by
  rw [etaBound_def, max_eq_left_iff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Repaired gcd-$d$ threshold sufficiency theorem: for any `0 < e₁` and `1 < e₂`, let
`d := Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1)`. Every multiple `n` of `d` satisfying
`etaBound e₁ e₂ / d ≤ n` is realized by `singleBondPot e₁ e₂`. -/
theorem realizesOrder_of_dvd_of_ge_etaBound_div {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) {n : ℕ}
    (hdn : Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) ∣ n)
    (hη : etaBound e₁ e₂ / (Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) : ℝ) ≤ (n : ℝ)) :
    RealizesOrder (singleBondPot e₁ e₂) n := by
  set d : ℕ := Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1)
  set a : ℕ := e₁ + 1; set b : ℕ := e₂ - 1
  have hd_eq : d = Nat.gcd a b := by
    have ha_z : (e₁ : ℤ) + 1 = (a : ℤ) := by omega
    have hb_z : -(e₂ : ℤ) + 1 = -(b : ℤ) := by omega
    change Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = Nat.gcd a b
    rw [ha_z, hb_z, Int.gcd_neg, Int.gcd_natCast_natCast]
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hd_pos : 0 < d := hd_eq ▸ Nat.gcd_pos_of_pos_left b ha_pos
  have hbound_r : ((e₁ : ℝ) + 1) * ((e₁ : ℝ) + e₂) ≤ (n : ℝ) * e₁ * d := by
    have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have he₁_r : (0 : ℝ) < e₁ := Nat.cast_pos.mpr he₁
    have h2 : ((e₁ : ℝ) + 1) * (e₁ + e₂) / e₁ / d ≤ (n : ℝ) :=
      (div_le_div_of_nonneg_right (le_max_left _ _) hd_r.le).trans hη
    rw [div_div] at h2; linarith [(div_le_iff₀ (mul_pos he₁_r hd_r)).mp h2]
  have hbound_nat : a * (e₁ + e₂) ≤ n * e₁ * d :=
    Nat.cast_le (α := ℝ).mp (by push_cast [a]; exact hbound_r)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; nlinarith
  obtain ⟨m, rfl⟩ := hdn
  set a' : ℕ := a / d; set b' : ℕ := b / d
  have hda' : d * a' = a := Nat.mul_div_cancel' (hd_eq ▸ Nat.gcd_dvd_left a b)
  have hdb' : d * b' = b := Nat.mul_div_cancel' (hd_eq ▸ Nat.gcd_dvd_right a b)
  have ha_def : a = e₁ + 1 := rfl; have hb_def : b = e₂ - 1 := rfl
  have hcop : Nat.Coprime a' b' := by
    change Nat.Coprime (a / d) (b / d); rw [hd_eq]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha_pos)
  have hb'_pos : 0 < b' := by nlinarith
  set x₀ : ℕ := (d * m + e₁) / a
  have hdiv_x₀ : a * x₀ + (d * m + e₁) % a = d * m + e₁ := Nat.div_add_mod (d * m + e₁) a
  have hmod_x₀ : (d * m + e₁) % a < a := Nat.mod_lt (d * m + e₁) ha_pos
  have hx₀_lb : d * m ≤ a * x₀ := by omega
  have hx₀_ub : a * x₀ ≤ d * m + e₁ := by omega
  set u : ℤ := (m : ℤ) - (a' : ℤ) * (x₀ : ℤ)
  set gA : ℤ := Nat.gcdA a' b'; set gB : ℤ := Nat.gcdB a' b'
  have hbez : (a' : ℤ) * gA + (b' : ℤ) * gB = 1 := by
    simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab a' b').symm
  set z_r : ℤ := (u * gA) % (b' : ℤ); set q_r : ℤ := (u * gA) / (b' : ℤ); set r : ℕ := z_r.toNat
  have hb'_zpos : (0 : ℤ) < b' := Nat.cast_pos.mpr hb'_pos
  have hr_cast : (r : ℤ) = z_r := Int.toNat_of_nonneg (Int.emod_nonneg _ hb'_zpos.ne')
  have hr_lt : r < b' := by zify; linarith [Int.emod_lt_of_pos (u * gA) hb'_zpos]
  have hmod : (r : ℤ) + (b' : ℤ) * q_r = u * gA := by
    rw [hr_cast, add_comm]; exact Int.mul_ediv_add_emod (u * gA) (b' : ℤ)
  set x : ℕ := x₀ + r
  have hm_le : m ≤ a' * x := by
    have hd_le : d * m ≤ d * (a' * x₀) := by rw [← mul_assoc, hda']; exact hx₀_lb
    exact (Nat.le_of_mul_le_mul_left hd_le hd_pos).trans
      (Nat.mul_le_mul_left a' (Nat.le_add_right x₀ r))
  have hdvd_nat : b' ∣ (a' * x - m) := by
    apply Int.natCast_dvd_natCast.mp; rw [Nat.cast_sub hm_le]
    refine ⟨-(a' : ℤ) * q_r - u * gB, ?_⟩
    have hu_def : u = (m : ℤ) - (a' : ℤ) * (x₀ : ℤ) := rfl; push_cast [x]
    linear_combination (a' : ℤ) * hmod + u * hbez - ((a' : ℤ) * gA + (b' : ℤ) * gB - 1) * hu_def
  set y : ℕ := (a' * x - m) / b'
  have hb'y : b' * y = a' * x - m := Nat.mul_div_cancel' hdvd_nat
  have ha'x : a' * x = m + b' * y := by omega
  have hax_eq : a * x = d * m + b * y := by
    calc a * x = d * (m + b' * y) := by rw [← hda', mul_assoc, ha'x]
      _ = d * m + b * y := by rw [← hdb']; ring
  have hax_ub : a * x ≤ d * m + a * b' := by
    have hr1 : a * r + a ≤ a * b' := by
      simpa [mul_add, mul_one] using Nat.mul_le_mul_left a (Nat.succ_le_of_lt hr_lt)
    have hax_add : a * x = a * x₀ + a * r := Nat.mul_add a x₀ r; omega
  have hx_rect : (e₁ + e₂) * x ≤ e₂ * (d * m) := by
    have hmul_b' : a * (e₁ + e₂) * b' ≤ d * m * e₁ * b := by
      calc a * (e₁ + e₂) * b' ≤ (d * m * e₁ * d) * b' := Nat.mul_le_mul_right b' hbound_nat
        _ = d * m * e₁ * b := by rw [← hdb']; ring
    have hid : e₁ + e₂ + e₁ * b = e₂ * a := by rw [ha_def, hb_def]; zify [he₂.le]; ring
    have hmul_a : a * ((e₁ + e₂) * x) ≤ a * (e₂ * (d * m)) := by
      calc a * ((e₁ + e₂) * x) = (e₁ + e₂) * (a * x) := by ring
        _ ≤ (e₁ + e₂) * (d * m) + a * (e₁ + e₂) * b' := by
            linarith [Nat.mul_le_mul_left (e₁ + e₂) hax_ub]
        _ ≤ (e₁ + e₂ + e₁ * b) * (d * m) := by linarith
        _ = a * (e₂ * (d * m)) := by rw [hid]; ring
    exact Nat.le_of_mul_le_mul_left hmul_a ha_pos
  have hy_le : e₂ * y ≤ e₁ * x := by
    refine Nat.le_of_mul_le_mul_left ?_ hb_pos
    rw [ha_def] at hax_eq; rw [hb_def] at hax_eq ⊢; zify [he₂.le] at hax_eq hx_rect ⊢; nlinarith
  exact (realizesOrder_singleBondPot_iff_diophantine he₁ he₂ (d * m)).mpr
    ⟨hn_pos, x, y, hax_eq, hy_le⟩

/-! ### Odd Equal-Arm Characterization and Order-2/6 Specialization -/

/-- When `e₁` is odd and `e₁ = e₂`, $\gcd(e_1 + 1, -e_2 + 1) = 2$. -/
theorem gcd_singleBondPot_eq_two_of_odd_of_eq {e₁ e₂ : ℕ} (hodd : Odd e₁) (heq : e₁ = e₂) :
    Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = 2 := by
  subst heq; obtain ⟨m, rfl⟩ := hodd
  have h1 : ((2 * m + 1 : ℕ) : ℤ) + 1 = ((2 * (m + 1) : ℕ) : ℤ) := by push_cast; ring
  have h2 : -((2 * m + 1 : ℕ) : ℤ) + 1 = -((2 * m : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, Int.gcd_neg, Int.gcd_natCast_natCast, Nat.gcd_mul_left,
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m)).gcd_eq_one, mul_one]

/-- Whenever `1 < e₁` and `e₁ = e₂`, the minimum order of a multigraph realized by
`singleBondPot e₁ e₂` is `2` (realized with tile distribution `![1, 1, 0]`). -/
theorem minOrder_singleBondPot_of_eq {e₁ e₂ : ℕ} (he₁ : 1 < e₁) (heq : e₁ = e₂) :
    minOrder (singleBondPot e₁ e₂) = 2 := by
  subst heq
  have h2 : RealizesOrder (singleBondPot e₁ e₁) 2 :=
    (realizesOrder_singleBondPot_iff (by omega) he₁ 2).mpr ⟨by decide, 1, 1, 0, rfl, by omega⟩
  exact le_antisymm (minOrder_le_of_realizesOrder h2) (two_le_minOrder_singleBondPot (by omega) he₁)

/-- If `1 < e₁` and `e₁ = e₂`, then `singleBondPot e₁ e₂` realizes a multigraph of every positive
even order `n` (using tile distribution `![n / 2, n / 2, 0]`). -/
theorem realizesOrder_singleBondPot_of_eq {e₁ e₂ : ℕ} (he₁ : 1 < e₁)
    (heq : e₁ = e₂) {n : ℕ} (hn_pos : 0 < n) (heven : Even n) :
    RealizesOrder (singleBondPot e₁ e₂) n := by
  subst heq; obtain ⟨k, rfl⟩ := heven
  exact (realizesOrder_singleBondPot_iff (by omega) he₁ (k + k)).mpr
    ⟨hn_pos, k, k, 0, by omega, by omega⟩

/-- Exact characterization of orders realized by `singleBondPot e₁ e₂` when `1 < e₁`, `Odd e₁`, and
`e₁ = e₂`: an order `n` is realized if and only if `0 < n` and `Even n`. -/
theorem realizesOrder_singleBondPot_odd_self_iff {e₁ e₂ : ℕ} (he₁ : 1 < e₁) (hodd : Odd e₁)
    (heq : e₁ = e₂) (n : ℕ) :
    RealizesOrder (singleBondPot e₁ e₂) n ↔ 0 < n ∧ Even n := by
  refine ⟨fun hn ↦ ⟨hn.pos, ?_⟩, fun ⟨hpos, hev⟩ ↦
    realizesOrder_singleBondPot_of_eq he₁ heq hpos hev⟩
  have hdvd := (dvd_and_minOrder_le_of_realizesOrder (by omega) (heq ▸ he₁) hn).1
  exact even_iff_two_dvd.mpr (gcd_singleBondPot_eq_two_of_odd_of_eq hodd heq ▸ hdvd)

/-- The pot `singleBondPot 3 3` ($P = \{\{a^3\}, \{\hat{a}^3\}, \{\hat{a}\}\}$) has minimum
realized order `2`. -/
theorem minOrder_singleBondPot_three_three : minOrder (singleBondPot 3 3) = 2 :=
  minOrder_singleBondPot_of_eq (by decide) rfl

/-- Specialization to `singleBondPot 3 3`: every positive even order is realized, including `2`
and `6`. -/
theorem realizesOrder_singleBondPot_three_three :
    (∀ n : ℕ, RealizesOrder (singleBondPot 3 3) n ↔ 0 < n ∧ Even n) ∧
      RealizesOrder (singleBondPot 3 3) 2 ∧ RealizesOrder (singleBondPot 3 3) 6 := by
  have hiff := realizesOrder_singleBondPot_odd_self_iff (by decide : 1 < 3) ⟨1, rfl⟩ rfl
  exact ⟨hiff, (hiff 2).mpr ⟨by decide, by decide⟩, (hiff 6).mpr ⟨by decide, by decide⟩⟩

/-! ### Coprime Threshold Theorem, Lower Density Bound $\zeta$, and `singleBondPot 6 4` -/

/-- Coprime threshold theorem: if `0 < e₁`, `1 < e₂`, and $\gcd(e_1 + 1, -e_2 + 1) = 1$, then
`singleBondPot e₁ e₂` realizes a multigraph of every order `n` satisfying `etaBound e₁ e₂ ≤ n`. -/
theorem realizesOrder_of_ge_etaBound {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    (hcop : Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = 1) {n : ℕ} (hη : etaBound e₁ e₂ ≤ (n : ℝ)) :
    RealizesOrder (singleBondPot e₁ e₂) n :=
  realizesOrder_of_dvd_of_ge_etaBound_div he₁ he₂ (hcop.symm ▸ one_dvd n) (by simpa [hcop] using hη)

/-- Rational formulation of `realizesOrder_of_ge_etaBound`. -/
theorem realizesOrder_of_ge_etaBoundRat {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    (hcop : Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = 1) {n : ℕ}
    (hη : etaBoundRat e₁ e₂ ≤ (n : ℚ)) : RealizesOrder (singleBondPot e₁ e₂) n :=
  realizesOrder_of_ge_etaBound he₁ he₂ hcop (cast_etaBoundRat e₁ e₂ ▸ by exact_mod_cast hη)

/-- Counterexample to the proof-step bound `x₁ - (e₂ - 1) < e₂ - 1` for `\label{thm:lwrbnd}`: at
`e₁ = 7`, `e₂ = 4` (`e₂ ≤ e₁`, coprime, `etaBound 7 4 = 88 / 7 ≤ 20`), the minimal lattice point
`(x₁, y₁) ∈ ℤ × ℤ` on `(e₁ + 1)x + (-e₂ + 1)y = 20` satisfying `e₂ - 1 ≤ x₁` and `e₁ + 1 ≤ y₁`
is `(7, 12)`, for which `e₂ - 1 ≤ x₁ - (e₂ - 1)` (`7 - 3 = 4 ≥ 3`). -/
theorem counterexample_thm_lwrbnd_proof_step :
    ∃ e₁ e₂ n x₁ y₁ : ℕ,
      0 < e₁ ∧ 1 < e₂ ∧ e₂ ≤ e₁ ∧
      Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = 1 ∧
      etaBound e₁ e₂ ≤ (n : ℝ) ∧
      ((e₁ : ℤ) + 1) * x₁ + (-(e₂ : ℤ) + 1) * y₁ = n ∧
      e₂ - 1 ≤ x₁ ∧ e₁ + 1 ≤ y₁ ∧
      (∀ x y : ℤ, ((e₁ : ℤ) + 1) * x + (-(e₂ : ℤ) + 1) * y = n →
        (e₂ : ℤ) - 1 ≤ x → (e₁ : ℤ) + 1 ≤ y → (x₁ : ℤ) ≤ x ∧ (y₁ : ℤ) ≤ y) ∧
      e₂ - 1 ≤ x₁ - (e₂ - 1) := by
  refine ⟨7, 4, 20, 7, 12, by decide, by decide, by decide, by decide, ?_, by decide,
    by decide, by decide, fun x y hline hx hy ↦ ?_, by decide⟩
  · rw [etaBound_eq_of_pos (by decide : 0 < 7) (by decide : 0 < 4), div_le_iff₀ (by positivity)]
    exact_mod_cast (by decide : (7 + 1) * (7 + 4) ≤ 20 * 7)
  · omega

/-- Whenever `0 < e₁`, `1 < e₂`, and $\gcd(e_1 + 1, -e_2 + 1) = 1$, `⌈etaBound e₁ e₂⌉₊` belongs to
`lowerDensitySet (singleBondPot e₁ e₂)`; in particular `lowerDensitySet` is nonempty. -/
theorem lowerDensitySet_nonempty_of_coprime {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    (hcop : Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = 1) :
    (lowerDensitySet (singleBondPot e₁ e₂)).Nonempty :=
  ⟨⌈etaBound e₁ e₂⌉₊, mem_lowerDensitySet_iff.mpr fun k ↦
    realizesOrder_of_ge_etaBound he₁ he₂ hcop <|
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ k)⟩

/-- Under $\gcd(e_1 + 1, -e_2 + 1) = 1$ (`0 < e₁`, `1 < e₂`), $\zeta \le \lceil \eta \rceil$. -/
theorem lowerDensityBound_le_ceil_etaBound {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    (hcop : Int.gcd ((e₁ : ℤ) + 1) (-(e₂ : ℤ) + 1) = 1) :
    lowerDensityBound (singleBondPot e₁ e₂) ≤ ⌈etaBound e₁ e₂⌉₊ :=
  lowerDensityBound_le <| mem_lowerDensitySet_iff.mpr fun k ↦
    realizesOrder_of_ge_etaBound he₁ he₂ hcop <|
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ k)

/-- Exact certificate for `lowerDensityBound P`: if `P` realizes order `ζ₀ + k` for every
`k : ℕ`, and `P` does not realize order `ζ₀ - 1`, then `lowerDensityBound P = ζ₀`. -/
theorem lowerDensityBound_eq_of_mem_of_not_realizesOrder_pred {ι : Type w} {P : Set (Tile ι)}
    {ζ₀ : ℕ} (hmem : ∀ k : ℕ, RealizesOrder P (ζ₀ + k))
    (hnot : ¬ RealizesOrder P (ζ₀ - 1)) : lowerDensityBound P = ζ₀ := by
  have hS : ζ₀ ∈ lowerDensitySet P := mem_lowerDensitySet_iff.mpr hmem
  have hle : lowerDensityBound P ≤ ζ₀ := lowerDensityBound_le hS
  by_contra hne; exact hnot (realizesOrder_of_lowerDensityBound_le ⟨ζ₀, hS⟩ (by omega))

/-- Rational spectrum parameterization for `singleBondTiles 6 4`:
$\mathcal{S}(P) = \{\frac{1}{10k}\langle 4k - 3z, 6k - 7z, 10z \rangle \mid k \in \mathbb{Z}^+,\;
z \in \mathbb{Q} \cap [0, \frac{6k}{7}]\}$. -/
theorem spectrum_singleBondTiles_six_four :
    spectrum (singleBondTiles 6 4) =
      {r | ∃ k : ℕ, 0 < k ∧ ∃ z : ℚ, 0 ≤ z ∧ z ≤ (6 * k : ℚ) / 7 ∧
        r = ![(4 * k - 3 * z) / (10 * k), (6 * k - 7 * z) / (10 * k), (10 * z) / (10 * k)]} := by
  rw [spectrum_singleBondTiles (by decide : 0 < 6) (by decide : 1 ≤ 4)]
  ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ exists_congr fun z ↦
    and_congr_right fun _ ↦ ?_
  have hbnd : ((k : ℚ) * (6 : ℕ)) / ((6 : ℕ) + 1) = (6 * (k : ℚ)) / 7 := by push_cast; ring
  have hvec : ![(k * (4 : ℕ) - ((4 : ℕ) - 1) * z) / (k * ((6 : ℕ) + (4 : ℕ))),
      (k * (6 : ℕ) - ((6 : ℕ) + 1) * z) / (k * ((6 : ℕ) + (4 : ℕ))),
      (((6 : ℕ) + (4 : ℕ)) * z) / (k * ((6 : ℕ) + (4 : ℕ)))] =
      ![(4 * (k : ℚ) - 3 * z) / (10 * k), (6 * k - 7 * z) / (10 * k), (10 * z) / (10 * k)] := by
    funext j; fin_cases j <;> simp <;> ring
  rw [hbnd, hvec]

/-- `singleBondTiles 6 4` realizes a loopless multigraph of order `4` with `![1, 1, 2]`. -/
theorem exists_realizesWithDist_singleBondTiles_six_four_min :
    ∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ V(G).ncard = 4 ∧ RealizesWithDist (singleBondTiles 6 4) G ![1, 1, 2] := by
  simpa using exists_realizesWithDist_singleBondTiles_divAlg (by decide : 0 < 6) (by decide : 1 < 4)

/-- Complete characterization of graph orders realized by `singleBondPot 6 4`: `n` is realized if
and only if `4 ≤ n ∧ n ≠ 6` (excluding `0, 1, 2, 3, 6` and realizing `4, 5` and all `n ≥ 7`). -/
theorem realizesOrder_singleBondPot_six_four_iff (n : ℕ) :
    RealizesOrder (singleBondPot 6 4) n ↔ 4 ≤ n ∧ n ≠ 6 := by
  rw [realizesOrder_singleBondPot_iff_diophantine (by decide : 0 < 6) (by decide : 1 < 4) n]
  refine ⟨fun ⟨_, x, _, _, _⟩ ↦ by rcases x with _ | _ | x <;> exact ⟨by omega, by omega⟩,
    fun ⟨_, _⟩ ↦ ⟨by omega, ?_⟩⟩
  set m : ℕ := (n - 4) / 4
  rcases (show n = 4 * m + 4 ∨ n = 4 * m + 5 ∨ n = 4 * m + 7 ∨ (1 ≤ m ∧ n = 4 * m + 6) by
    omega) with h0 | h1 | h3 | ⟨hm, h2⟩
  exacts [⟨m + 1, m + 1, by omega, by omega⟩, ⟨m + 2, m + 3, by omega, by omega⟩,
    ⟨m + 1, m, by omega, by omega⟩, ⟨m + 3, m + 5, by omega, by omega⟩]

/-- Order `5` is realized by `singleBondPot 6 4` (with tile distribution `(2, 3, 0)`), whereas
order `6` is not realized. -/
theorem realizesOrder_singleBondPot_six_four_five :
    RealizesOrder (singleBondPot 6 4) 5 ∧ ¬ RealizesOrder (singleBondPot 6 4) 6 :=
  ⟨(realizesOrder_singleBondPot_six_four_iff 5).mpr ⟨by decide, by decide⟩,
    by rw [realizesOrder_singleBondPot_six_four_iff]; omega⟩

/-- The minimum order of a multigraph realized by `singleBondPot 6 4` is `4`. -/
theorem minOrder_singleBondPot_six_four : minOrder (singleBondPot 6 4) = 4 := by
  have h4 : RealizesOrder (singleBondPot 6 4) 4 :=
    (realizesOrder_singleBondPot_six_four_iff 4).mpr ⟨le_rfl, by decide⟩
  have hle := minOrder_le_of_realizesOrder h4
  have hge := ((realizesOrder_singleBondPot_six_four_iff _).mp (minOrder_mem ⟨4, h4⟩)).1
  omega

/-- The lower density bound of `singleBondPot 6 4` is `7`. -/
theorem lowerDensityBound_singleBondPot_six_four : lowerDensityBound (singleBondPot 6 4) = 7 :=
  lowerDensityBound_eq_of_mem_of_not_realizesOrder_pred
    (fun k ↦ (realizesOrder_singleBondPot_six_four_iff (7 + k)).mpr ⟨by omega, by omega⟩)
    (by rw [realizesOrder_singleBondPot_six_four_iff]; omega)

end Papers.arxiv_2310_04398
