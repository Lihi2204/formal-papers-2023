module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Rastegaev, "On the sufficient
   conditions for the S-shaped Buckley--Leverett function", arXiv:2303.16803,
   https://arxiv.org/abs/2303.16803. Original paper copyright (c) 2023 Nikita Rastegaev,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2303_16803.Defs
public import Papers.arxiv_2303_16803.SufficientConditions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Counterexamples to Source Claims on Buckley--Leverett Sufficient Conditions

This module formalizes concrete counterexamples documenting three statement discrepancies in
Nikita Rastegaev, "On the sufficient conditions for the S-shaped Buckley--Leverett function"
(`arXiv:2303.16803v2`), using genuine real functions satisfying all standing and local assumptions
of the paper:

1. **Product closure of `(C4*)` without convexity or `C^2` regularity** (`\label{thm_closed}`,
   lines 235--259): `thm2CounterexampleLeft s = s ^ 2` and
   `thm2CounterexampleRight s = 1 - (1 - s) ^ 3` are `C^∞` (`ContDiff ℝ (⊤ : ℕ∞)`), positive,
   and strictly increasing on `(0, 1)`, and both satisfy `HasC4Star`, yet their product fails
   `HasC4Star` on `(0, 1)` (at `9 / 10 < 19 / 20`, where `m'' / m'` increases from `8 / 9` to
   `2960 / 3211`).
2. **Brooks--Corey mobility model outside `(C4)` and `ℳ`** (Appendix B.2, lines 425 and 462):
   the Brooks--Corey oil mobility `m_b(s) = s ^ 2 * (1 - (1 - s) ^ 3)` (`η = 2`, `λ = 1`, `α = 3`)
   is `C^∞` (`ContDiff ℝ (⊤ : ℕ∞)`) on `ℝ` and satisfies `IsConvexMobility` (`(C1)`--`(C3)`), yet
   fails both `HasC4Star` and `IsMobilityClass`. More generally, for every `η > 1` and `α ∈ (2, 3)`
   (`1 < λ < 2`), `m_b(s) = s ^ η * (1 - (1 - s) ^ α)` fails `IsMobilityClass`, because
   `m_b''(s) / m_b'(s)` approaches `η - 1` from strictly below as `s → 1⁻`.
3. **Failure of `C^2[0, 1]` regularity for power-law mobilities with `1 < a < 2`**
   (`\label{main_def}`, lines 87--99; `\label{rem:Corey}`; Section 3; Appendix B.1): for every
   `a ∈ (1, 2)` (including `a = 3 / 2` and `a = 11 / 10`), `s ↦ s ^ a` is not `ContDiffOn ℝ 2`
   on `[0, 1]`, because its second derivative blows up as `s → 0⁺`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2303.16803»`:

- `Papers.«arxiv-2303.16803».thm2CounterexampleLeft`,
  `Papers.«arxiv-2303.16803».thm2CounterexampleLeft_def`,
  `Papers.«arxiv-2303.16803».thm2CounterexampleRight`,
  `Papers.«arxiv-2303.16803».thm2CounterexampleRight_def`,
  `Papers.«arxiv-2303.16803».contDiff_thm2CounterexampleLeft`,
  `Papers.«arxiv-2303.16803».contDiff_thm2CounterexampleRight`,
  `Papers.«arxiv-2303.16803».thm2CounterexampleLeft_pos_of_mem_Ioo`,
  `Papers.«arxiv-2303.16803».thm2CounterexampleRight_pos_of_mem_Ioo`,
  `Papers.«arxiv-2303.16803».strictMonoOn_thm2CounterexampleLeft`,
  `Papers.«arxiv-2303.16803».strictMonoOn_thm2CounterexampleRight`,
  `Papers.«arxiv-2303.16803».hasC4Star_thm2CounterexampleLeft`,
  `Papers.«arxiv-2303.16803».hasC4Star_thm2CounterexampleRight`,
  `Papers.«arxiv-2303.16803».not_antitoneOn_deriv_deriv_div_deriv_thm2Counterexample_mul`,
  `Papers.«arxiv-2303.16803».not_hasC4Star_thm2Counterexample_mul`,
  `Papers.«arxiv-2303.16803».refutes_thm_closed`.
- `Papers.«arxiv-2303.16803».contDiff_brooksCorey_two_three`,
  `Papers.«arxiv-2303.16803».isConvexMobility_brooksCorey_two_three`,
  `Papers.«arxiv-2303.16803».not_hasC4Star_brooksCorey_two_three`,
  `Papers.«arxiv-2303.16803».not_isMobilityClass_brooksCorey_two_three`,
  `Papers.«arxiv-2303.16803».not_antitoneOn_deriv_deriv_div_deriv_brooksCorey_of_Ioo_two_three`,
  `Papers.«arxiv-2303.16803».not_isMobilityClass_brooksCorey_of_Ioo_two_three`,
  `Papers.«arxiv-2303.16803».refutes_appendixB2_general`.
- `Papers.«arxiv-2303.16803».not_contDiffOn_two_rpow_Icc`,
  `Papers.«arxiv-2303.16803».not_contDiffOn_two_rpow_three_halves_Icc`,
  `Papers.«arxiv-2303.16803».not_contDiffOn_two_rpow_eleven_tenths_Icc`.

## Source correspondence

- `main.tex`:
  - Section 2, `\label{thm_closed}` (lines 235--259):
    `Papers.«arxiv-2303.16803».thm2CounterexampleLeft`,
    `Papers.«arxiv-2303.16803».thm2CounterexampleRight`,
    `Papers.«arxiv-2303.16803».hasC4Star_thm2CounterexampleLeft`,
    `Papers.«arxiv-2303.16803».hasC4Star_thm2CounterexampleRight`,
    `Papers.«arxiv-2303.16803».not_antitoneOn_deriv_deriv_div_deriv_thm2Counterexample_mul`,
    `Papers.«arxiv-2303.16803».not_hasC4Star_thm2Counterexample_mul`,
    `Papers.«arxiv-2303.16803».refutes_thm_closed`.
  - Appendix B.2 (lines 425 and 462):
    `Papers.«arxiv-2303.16803».isConvexMobility_brooksCorey_two_three`,
    `Papers.«arxiv-2303.16803».not_hasC4Star_brooksCorey_two_three`,
    `Papers.«arxiv-2303.16803».not_isMobilityClass_brooksCorey_two_three`,
    `Papers.«arxiv-2303.16803».not_antitoneOn_deriv_deriv_div_deriv_brooksCorey_of_Ioo_two_three`,
    `Papers.«arxiv-2303.16803».not_isMobilityClass_brooksCorey_of_Ioo_two_three`,
    `Papers.«arxiv-2303.16803».refutes_appendixB2_general`.
  - Section 2, `\label{main_def}` (lines 87--95) vs `\label{rem:Corey}` (lines 97--99),
    Section 3, and Appendix B.1:
    `Papers.«arxiv-2303.16803».not_contDiffOn_two_rpow_Icc`,
    `Papers.«arxiv-2303.16803».not_contDiffOn_two_rpow_three_halves_Icc`,
    `Papers.«arxiv-2303.16803».not_contDiffOn_two_rpow_eleven_tenths_Icc`.
-/

public section

namespace Papers.arxiv_2303_16803

noncomputable section

open Filter Set
open scoped Topology

/-! ### Erratum 1: Product closure counterexample for Theorem 2 (`\label{thm_closed}`) -/

section Theorem2Counterexample

/-- Left factor `thm2CounterexampleLeft s = s ^ 2` for the product counterexample to closure of
condition `(C4*)` without convexity. -/
def thm2CounterexampleLeft (s : ℝ) : ℝ := s ^ 2

/-- Definitional expansion of `Papers.«arxiv-2303.16803».thm2CounterexampleLeft`. -/
theorem thm2CounterexampleLeft_def (s : ℝ) : thm2CounterexampleLeft s = s ^ 2 := by rfl

/-- Right factor `thm2CounterexampleRight s = 1 - (1 - s) ^ 3` for the product counterexample to
closure of condition `(C4*)` without convexity. -/
def thm2CounterexampleRight (s : ℝ) : ℝ := 1 - (1 - s) ^ 3

/-- Definitional expansion of `Papers.«arxiv-2303.16803».thm2CounterexampleRight`. -/
theorem thm2CounterexampleRight_def (s : ℝ) :
    thm2CounterexampleRight s = 1 - (1 - s) ^ 3 := by rfl

/-- `thm2CounterexampleLeft` is `C^∞` (`ContDiff ℝ (⊤ : ℕ∞)`) on `ℝ`. -/
theorem contDiff_thm2CounterexampleLeft : ContDiff ℝ (⊤ : ℕ∞) thm2CounterexampleLeft := by
  have heq : thm2CounterexampleLeft = fun s : ℝ ↦ s ^ 2 := funext thm2CounterexampleLeft_def
  rw [heq]
  exact contDiff_id.pow 2

/-- `thm2CounterexampleRight` is `C^∞` (`ContDiff ℝ (⊤ : ℕ∞)`) on `ℝ`. -/
theorem contDiff_thm2CounterexampleRight : ContDiff ℝ (⊤ : ℕ∞) thm2CounterexampleRight := by
  have heq : thm2CounterexampleRight = fun s : ℝ ↦ 1 - (1 - s) ^ 3 :=
    funext thm2CounterexampleRight_def
  rw [heq]
  exact contDiff_const.sub ((contDiff_const.sub contDiff_id).pow 3)

/-- `thm2CounterexampleLeft` is strictly positive on `Set.Ioo (0 : ℝ) 1`. -/
theorem thm2CounterexampleLeft_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < thm2CounterexampleLeft s := by
  rw [thm2CounterexampleLeft_def]
  exact sq_pos_of_pos hs.1

/-- `thm2CounterexampleRight` is strictly positive on `Set.Ioo (0 : ℝ) 1`. -/
theorem thm2CounterexampleRight_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < thm2CounterexampleRight s := by
  rw [thm2CounterexampleRight_def]
  have h1 : (1 - s) ^ 3 < 1 := pow_lt_one₀ (sub_pos.mpr hs.2).le (sub_lt_self 1 hs.1) (by decide)
  linarith

/-- `thm2CounterexampleLeft` is strictly increasing on `Set.Ioo (0 : ℝ) 1`. -/
theorem strictMonoOn_thm2CounterexampleLeft :
    StrictMonoOn thm2CounterexampleLeft (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [thm2CounterexampleLeft_def, thm2CounterexampleLeft_def]
  nlinarith [hx.1, hy.1]

/-- `thm2CounterexampleRight` is strictly increasing on `Set.Ioo (0 : ℝ) 1`. -/
theorem strictMonoOn_thm2CounterexampleRight :
    StrictMonoOn thm2CounterexampleRight (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [thm2CounterexampleRight_def, thm2CounterexampleRight_def]
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hsub : 1 - y < 1 - x := sub_lt_sub_left hxy 1
  have hdiff : (1 - x) ^ 3 - (1 - y) ^ 3 =
      ((1 - x) - (1 - y)) * ((1 - x) ^ 2 + (1 - x) * (1 - y) + (1 - y) ^ 2) := by ring
  have hpos : 0 < (1 - x) ^ 2 + (1 - x) * (1 - y) + (1 - y) ^ 2 := by nlinarith
  have hpow : (1 - y) ^ 3 < (1 - x) ^ 3 := by nlinarith [mul_pos (sub_pos.mpr hsub) hpos]
  linarith

private lemma deriv_thm2CounterexampleLeft (s : ℝ) :
    deriv thm2CounterexampleLeft s = 2 * s := by
  have heq : thm2CounterexampleLeft = fun x : ℝ ↦ x ^ 2 := funext thm2CounterexampleLeft_def
  rw [heq]
  simp

private lemma deriv_deriv_thm2CounterexampleLeft (s : ℝ) :
    deriv (deriv thm2CounterexampleLeft) s = 2 := by
  have heq : deriv thm2CounterexampleLeft = fun x : ℝ ↦ 2 * x :=
    funext deriv_thm2CounterexampleLeft
  rw [heq]
  have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  exact hd.deriv

/-- `thm2CounterexampleLeft` satisfies condition `(C4*)` on `Set.Ioo (0 : ℝ) 1`. -/
theorem hasC4Star_thm2CounterexampleLeft : HasC4Star thm2CounterexampleLeft := by
  rw [hasC4Star_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    dsimp only
    rw [deriv_thm2CounterexampleLeft x, deriv_thm2CounterexampleLeft y,
      thm2CounterexampleLeft_def, thm2CounterexampleLeft_def]
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hy_ne : y ≠ 0 := hy.1.ne'
    rw [show 2 * y / y ^ 2 = 2 / y by field_simp, show 2 * x / x ^ 2 = 2 / x by field_simp]
    exact div_lt_div_of_pos_left (by norm_num) hx.1 hxy
  · intro x hx y hy hxy
    dsimp only
    rw [deriv_deriv_thm2CounterexampleLeft x, deriv_deriv_thm2CounterexampleLeft y,
      deriv_thm2CounterexampleLeft x, deriv_thm2CounterexampleLeft y]
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hy_ne : y ≠ 0 := hy.1.ne'
    rw [show (2 : ℝ) / (2 * y) = 1 / y by field_simp,
      show (2 : ℝ) / (2 * x) = 1 / x by field_simp]
    exact div_lt_div_of_pos_left one_pos hx.1 hxy

private lemma hasDerivAt_one_sub_local (s : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
  ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)

private lemma deriv_thm2CounterexampleRight (s : ℝ) :
    deriv thm2CounterexampleRight s = 3 * (1 - s) ^ 2 := by
  have heq : thm2CounterexampleRight = fun x : ℝ ↦ 1 - (1 - x) ^ 3 :=
    funext thm2CounterexampleRight_def
  rw [heq]
  have hp : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) (-(3 * (1 - s) ^ 2)) s := by
    refine ((hasDerivAt_pow 3 (1 - s)).comp s (hasDerivAt_one_sub_local s)).congr_deriv ?_
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ 3) (3 * (1 - s) ^ 2) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub hp).congr_deriv (by ring)
  exact hd.deriv

private lemma deriv_deriv_thm2CounterexampleRight (s : ℝ) :
    deriv (deriv thm2CounterexampleRight) s = -6 * (1 - s) := by
  have heq : deriv thm2CounterexampleRight = fun x : ℝ ↦ 3 * (1 - x) ^ 2 :=
    funext deriv_thm2CounterexampleRight
  rw [heq]
  have hp : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-(2 * (1 - s))) s := by
    refine ((hasDerivAt_pow 2 (1 - s)).comp s (hasDerivAt_one_sub_local s)).congr_deriv ?_
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ 3 * (1 - x) ^ 2) (-6 * (1 - s)) s :=
    (hp.const_mul 3).congr_deriv (by ring)
  exact hd.deriv

/-- `thm2CounterexampleRight` satisfies condition `(C4*)` on `Set.Ioo (0 : ℝ) 1`. -/
theorem hasC4Star_thm2CounterexampleRight : HasC4Star thm2CounterexampleRight := by
  rw [hasC4Star_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    dsimp only
    rw [deriv_thm2CounterexampleRight x, deriv_thm2CounterexampleRight y,
      thm2CounterexampleRight_def, thm2CounterexampleRight_def]
    set u : ℝ := 1 - x
    set v : ℝ := 1 - y
    have hv_pos : 0 < v := sub_pos.mpr hy.2
    have hvu : v < u := sub_lt_sub_left hxy 1
    have hu_lt : u < 1 := sub_lt_self 1 hx.1
    have hu_pos : 0 < u := hv_pos.trans hvu
    have hdu : 0 < 1 - u ^ 3 := sub_pos.mpr (pow_lt_one₀ hu_pos.le hu_lt (by decide))
    have hdv : 0 < 1 - v ^ 3 :=
      sub_pos.mpr (pow_lt_one₀ hv_pos.le (hvu.trans hu_lt) (by decide))
    rw [div_lt_div_iff₀ hdv hdu]
    have hdiff : 3 * u ^ 2 * (1 - v ^ 3) - 3 * v ^ 2 * (1 - u ^ 3) =
        3 * (u - v) * (u + v) + 3 * u ^ 2 * v ^ 2 * (u - v) := by ring
    have hpos : 0 < 3 * (u - v) * (u + v) + 3 * u ^ 2 * v ^ 2 * (u - v) := by
      have h1 : 0 < u - v := sub_pos.mpr hvu
      have h2 : 0 < u + v := add_pos hu_pos hv_pos
      positivity
    linarith
  · intro x hx y hy hxy
    dsimp only
    rw [deriv_deriv_thm2CounterexampleRight x, deriv_deriv_thm2CounterexampleRight y,
      deriv_thm2CounterexampleRight x, deriv_thm2CounterexampleRight y]
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    have hx_ne : 1 - x ≠ 0 := hx1.ne'
    have hy_ne : 1 - y ≠ 0 := hy1.ne'
    rw [show -6 * (1 - y) / (3 * (1 - y) ^ 2) = -(2 / (1 - y)) by field_simp; ring,
      show -6 * (1 - x) / (3 * (1 - x) ^ 2) = -(2 / (1 - x)) by field_simp; ring]
    exact neg_lt_neg (div_lt_div_of_pos_left (by norm_num) hy1 (sub_lt_sub_left hxy 1))

private lemma thm2Counterexample_mul_eq_poly :
    (fun s : ℝ ↦ thm2CounterexampleLeft s * thm2CounterexampleRight s) =
      fun s : ℝ ↦ 3 * s ^ 3 - 3 * s ^ 4 + s ^ 5 := by
  ext s
  rw [thm2CounterexampleLeft_def, thm2CounterexampleRight_def]
  ring

private lemma hasDerivAt_thm2Counterexample_mul (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ thm2CounterexampleLeft x * thm2CounterexampleRight x)
      (9 * s ^ 2 - 12 * s ^ 3 + 5 * s ^ 4) s := by
  rw [thm2Counterexample_mul_eq_poly]
  have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 3) (9 * s ^ 2) s := by
    refine ((hasDerivAt_pow 3 s).const_mul 3).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 4) (12 * s ^ 3) s := by
    refine ((hasDerivAt_pow 4 s).const_mul 3).congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 5) (5 * s ^ 4) s := by
    simpa using hasDerivAt_pow 5 s
  exact (h1.fun_sub h2).fun_add h3

private lemma deriv_thm2Counterexample_mul (s : ℝ) :
    deriv (fun x : ℝ ↦ thm2CounterexampleLeft x * thm2CounterexampleRight x) s =
      9 * s ^ 2 - 12 * s ^ 3 + 5 * s ^ 4 :=
  (hasDerivAt_thm2Counterexample_mul s).deriv

private lemma deriv_deriv_thm2Counterexample_mul (s : ℝ) :
    deriv (deriv fun x : ℝ ↦ thm2CounterexampleLeft x * thm2CounterexampleRight x) s =
      18 * s - 36 * s ^ 2 + 20 * s ^ 3 := by
  have heq : deriv (fun x : ℝ ↦ thm2CounterexampleLeft x * thm2CounterexampleRight x) =
      fun x : ℝ ↦ 9 * x ^ 2 - 12 * x ^ 3 + 5 * x ^ 4 :=
    funext deriv_thm2Counterexample_mul
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ 9 * x ^ 2) (18 * s) s := by
    refine ((hasDerivAt_pow 2 s).const_mul 9).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ 12 * x ^ 3) (36 * s ^ 2) s := by
    refine ((hasDerivAt_pow 3 s).const_mul 12).congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun x : ℝ ↦ 5 * x ^ 4) (20 * s ^ 3) s := by
    refine ((hasDerivAt_pow 4 s).const_mul 5).congr_deriv ?_
    ring
  exact ((h1.fun_sub h2).fun_add h3).deriv

/-- For `thm2CounterexampleLeft * thm2CounterexampleRight`, `m'' / m'` is not even antitone on
`Set.Ioo (0 : ℝ) 1` (since it strictly increases from `9 / 10` to `19 / 20`). -/
theorem not_antitoneOn_deriv_deriv_div_deriv_thm2Counterexample_mul :
    ¬ AntitoneOn
      (fun s ↦
        deriv (deriv fun x ↦ thm2CounterexampleLeft x * thm2CounterexampleRight x) s /
          deriv (fun x ↦ thm2CounterexampleLeft x * thm2CounterexampleRight x) s)
      (Set.Ioo 0 1) := by
  intro hm
  have hle := hm
    (by norm_num : (9 / 10 : ℝ) ∈ Set.Ioo 0 1)
    (by norm_num : (19 / 20 : ℝ) ∈ Set.Ioo 0 1)
    (by norm_num)
  dsimp only at hle
  rw [deriv_deriv_thm2Counterexample_mul, deriv_thm2Counterexample_mul,
    deriv_deriv_thm2Counterexample_mul, deriv_thm2Counterexample_mul] at hle
  norm_num at hle

/-- The product `thm2CounterexampleLeft * thm2CounterexampleRight` fails condition `(C4*)` on
`Set.Ioo (0 : ℝ) 1` (since `m'' / m'` strictly increases from `9 / 10` to `19 / 20`). -/
theorem not_hasC4Star_thm2Counterexample_mul :
    ¬ HasC4Star (fun s ↦ thm2CounterexampleLeft s * thm2CounterexampleRight s) :=
  fun hm ↦ not_antitoneOn_deriv_deriv_div_deriv_thm2Counterexample_mul
    hm.strictAntiOn_deriv_deriv_div_deriv.antitoneOn

/-- Refutation of Theorem 2 (`\label{thm_closed}`): `thm2CounterexampleLeft` and
`thm2CounterexampleRight` are `C^∞` (`ContDiff ℝ (⊤ : ℕ∞)`), strictly positive, and strictly
increasing on `Set.Ioo (0 : ℝ) 1`, and both satisfy `HasC4Star`, yet their product fails both
`HasC4Star` and even weak (`AntitoneOn`) monotonicity of `m'' / m'` on `Set.Ioo (0 : ℝ) 1`. -/
theorem refutes_thm_closed :
    ∃ m₁ m₂ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) m₁ ∧ ContDiff ℝ (⊤ : ℕ∞) m₂ ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < m₁ s) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < m₂ s) ∧
        StrictMonoOn m₁ (Set.Ioo 0 1) ∧ StrictMonoOn m₂ (Set.Ioo 0 1) ∧
        HasC4Star m₁ ∧ HasC4Star m₂ ∧
        ¬ HasC4Star (fun s ↦ m₁ s * m₂ s) ∧
        ¬ AntitoneOn
          (fun s ↦ deriv (deriv fun x ↦ m₁ x * m₂ x) s / deriv (fun x ↦ m₁ x * m₂ x) s)
          (Set.Ioo 0 1) :=
  ⟨thm2CounterexampleLeft, thm2CounterexampleRight,
    contDiff_thm2CounterexampleLeft, contDiff_thm2CounterexampleRight,
    fun _ hs ↦ thm2CounterexampleLeft_pos_of_mem_Ioo hs,
    fun _ hs ↦ thm2CounterexampleRight_pos_of_mem_Ioo hs,
    strictMonoOn_thm2CounterexampleLeft, strictMonoOn_thm2CounterexampleRight,
    hasC4Star_thm2CounterexampleLeft, hasC4Star_thm2CounterexampleRight,
    not_hasC4Star_thm2Counterexample_mul,
    not_antitoneOn_deriv_deriv_div_deriv_thm2Counterexample_mul⟩

end Theorem2Counterexample

/-! ### Erratum 2: Brooks--Corey model counterexamples (Appendix B.2) -/

section BrooksCoreyCounterexamples

private lemma brooksCorey_two_three_eq_mul :
    (fun s : ℝ ↦ s ^ (2 : ℝ) * (1 - (1 - s) ^ (3 : ℝ))) =
      fun s ↦ thm2CounterexampleLeft s * thm2CounterexampleRight s := by
  ext s
  rw [thm2CounterexampleLeft_def, thm2CounterexampleRight_def, Real.rpow_two,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The Brooks--Corey mobility `s ↦ s ^ (2 : ℝ) * (1 - (1 - s) ^ (3 : ℝ))` is `C^∞`
(`ContDiff ℝ (⊤ : ℕ∞)`) on `ℝ`. -/
theorem contDiff_brooksCorey_two_three :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ s ^ (2 : ℝ) * (1 - (1 - s) ^ (3 : ℝ))) := by
  rw [brooksCorey_two_three_eq_mul]
  exact contDiff_thm2CounterexampleLeft.mul contDiff_thm2CounterexampleRight

/-- The Brooks--Corey mobility `s ↦ s ^ (2 : ℝ) * (1 - (1 - s) ^ (3 : ℝ))` (`η = 2`, `λ = 1`,
`α = 3`) satisfies `IsConvexMobility` (`(C1)`--`(C3)`). -/
theorem isConvexMobility_brooksCorey_two_three :
    IsConvexMobility (fun s : ℝ ↦ s ^ (2 : ℝ) * (1 - (1 - s) ^ (3 : ℝ))) := by
  rw [brooksCorey_two_three_eq_mul]
  refine isConvexMobility_of_contDiffOn_two
    ((contDiff_thm2CounterexampleLeft.mul contDiff_thm2CounterexampleRight).of_le
      (by simp)).contDiffOn
    ?_ ?_ ?_
  · rw [thm2CounterexampleLeft_def, thm2CounterexampleRight_def]
    norm_num
  · have h0 : HasDerivWithinAt (fun x : ℝ ↦ thm2CounterexampleLeft x * thm2CounterexampleRight x)
        0 (Set.Icc 0 1) 0 := by
      simpa using (hasDerivAt_thm2Counterexample_mul 0).hasDerivWithinAt
    exact h0.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))
  · intro s hs
    rw [deriv_deriv_thm2Counterexample_mul]
    have hfac : 18 * s - 36 * s ^ 2 + 20 * s ^ 3 =
        s * (2 * (10 * s - 9) ^ 2 / 10 + 9 / 5) := by ring
    rw [hfac]
    have hs_pos : 0 < s := hs.1
    positivity

/-- The Brooks--Corey mobility `s ↦ s ^ (2 : ℝ) * (1 - (1 - s) ^ (3 : ℝ))` fails `HasC4Star`. -/
theorem not_hasC4Star_brooksCorey_two_three :
    ¬ HasC4Star (fun s : ℝ ↦ s ^ (2 : ℝ) * (1 - (1 - s) ^ (3 : ℝ))) := by
  rw [brooksCorey_two_three_eq_mul]
  exact not_hasC4Star_thm2Counterexample_mul

/-- The Brooks--Corey mobility `s ↦ s ^ (2 : ℝ) * (1 - (1 - s) ^ (3 : ℝ))` (`η = 2`, `λ = 1`,
`α = 3`) does not belong to `IsMobilityClass`. -/
theorem not_isMobilityClass_brooksCorey_two_three :
    ¬ IsMobilityClass (fun s : ℝ ↦ s ^ (2 : ℝ) * (1 - (1 - s) ^ (3 : ℝ))) :=
  fun hm ↦ not_hasC4Star_brooksCorey_two_three hm.hasC4Star

private def bcDeriv (η α s : ℝ) : ℝ :=
  η * s ^ (η - 1) * (1 - (1 - s) ^ α) + α * s ^ η * (1 - s) ^ (α - 1)

private def bcSecondDeriv (η α s : ℝ) : ℝ :=
  η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) +
    2 * η * α * s ^ (η - 1) * (1 - s) ^ (α - 1) -
    α * (α - 1) * s ^ η * (1 - s) ^ (α - 2)

private lemma hasDerivAt_brooksCorey (η α : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ x ^ η * (1 - (1 - x) ^ α)) (bcDeriv η α s) s := by
  have hs_ne : s ≠ 0 := hs.1.ne'
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hp1 : HasDerivAt (fun x : ℝ ↦ x ^ η) (η * s ^ (η - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs_ne)
  have hp2 : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ α) (α * (1 - s) ^ (α - 1)) s := by
    have hpow := (Real.hasDerivAt_rpow_const (p := α) (Or.inl h1s_ne)).comp s
      (hasDerivAt_one_sub_local s)
    exact ((hasDerivAt_const s (1 : ℝ)).fun_sub hpow).congr_deriv (by ring)
  exact (hp1.fun_mul hp2).congr_deriv (by dsimp only [bcDeriv]; ring)

private lemma hasDerivAt_deriv_brooksCorey (η α : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv fun x : ℝ ↦ x ^ η * (1 - (1 - x) ^ α)) (bcSecondDeriv η α s) s := by
  have hs_ne : s ≠ 0 := hs.1.ne'
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hev : (deriv fun x : ℝ ↦ x ^ η * (1 - (1 - x) ^ α)) =ᶠ[𝓝 s] bcDeriv η α := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    exact (hasDerivAt_brooksCorey η α hx).deriv
  have hterm1 : HasDerivAt (fun x : ℝ ↦ η * x ^ (η - 1) * (1 - (1 - x) ^ α))
      (η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) +
        η * s ^ (η - 1) * (α * (1 - s) ^ (α - 1))) s := by
    have hA : HasDerivAt (fun x : ℝ ↦ η * x ^ (η - 1)) (η * (η - 1) * s ^ (η - 2)) s := by
      have h := (Real.hasDerivAt_rpow_const (p := η - 1) (Or.inl hs_ne)).const_mul η
      rw [show η - 1 - 1 = η - 2 by ring] at h
      exact h.congr_deriv (by ring)
    have hB : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ α) (α * (1 - s) ^ (α - 1)) s := by
      have hpow := (Real.hasDerivAt_rpow_const (p := α) (Or.inl h1s_ne)).comp s
        (hasDerivAt_one_sub_local s)
      exact ((hasDerivAt_const s (1 : ℝ)).fun_sub hpow).congr_deriv (by ring)
    exact hA.fun_mul hB
  have hterm2 : HasDerivAt (fun x : ℝ ↦ α * x ^ η * (1 - x) ^ (α - 1))
      (α * η * s ^ (η - 1) * (1 - s) ^ (α - 1) -
        α * (α - 1) * s ^ η * (1 - s) ^ (α - 2)) s := by
    have hC : HasDerivAt (fun x : ℝ ↦ α * x ^ η) (α * η * s ^ (η - 1)) s :=
      ((Real.hasDerivAt_rpow_const (Or.inl hs_ne)).const_mul α).congr_deriv (by ring)
    have hD : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (α - 1))
        (-((α - 1) * (1 - s) ^ (α - 2))) s := by
      have h := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl h1s_ne)).comp s
        (hasDerivAt_one_sub_local s)
      rw [show α - 1 - 1 = α - 2 by ring] at h
      exact h.congr_deriv (by ring)
    exact (hC.fun_mul hD).congr_deriv (by ring)
  exact ((hterm1.fun_add hterm2).congr_of_eventuallyEq hev).congr_deriv
    (by dsimp only [bcSecondDeriv]; ring)

private lemma tendsto_rpow_nhdsLT_one (p : ℝ) :
    Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ p) 1 :=
    Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)
  simpa [Real.one_rpow] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := (continuous_const.sub continuous_id).continuousAt
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_rpow_nhdsLT_one {p : ℝ} (hp : 0 < p) :
    Tendsto (fun s : ℝ ↦ (1 - s) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have ht : Tendsto (fun s : ℝ ↦ (1 - s) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 ((0 : ℝ) ^ p)) :=
    hc.tendsto.comp tendsto_one_sub_nhdsLT_one
  simpa [Real.zero_rpow hp.ne'] using ht

private lemma bcSecondDeriv_sub_ratio_eq {η α s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (bcSecondDeriv η α s - (η - 1) * bcDeriv η α s) / (1 - s) ^ (α - 2) =
      η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) * (1 - s) ^ (3 - α) +
        (2 * η * α * s ^ (η - 1) - (η - 1) * α * s ^ η) * (1 - s) -
        α * (α - 1) * s ^ η := by
  have hs_pos : 0 < s := hs.1
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hs_eta1 : s ^ (η - 1) = s ^ (η - 2) * s := by
    conv_lhs => rw [show η - 1 = (η - 2) + 1 by ring, Real.rpow_add hs_pos, Real.rpow_one]
  have h1s_pow1 : (1 - s) ^ (α - 1) = (1 - s) ^ (α - 2) * (1 - s) := by
    conv_lhs => rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add h1s_pos, Real.rpow_one]
  have h1s_pow3 : (1 - s) ^ (3 - α) * (1 - s) ^ (α - 2) = 1 - s := by
    rw [← Real.rpow_add h1s_pos, show (3 - α) + (α - 2) = 1 by ring, Real.rpow_one]
  have hden : (1 - s) ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos h1s_pos _).ne'
  rw [div_eq_iff hden]
  dsimp only [bcSecondDeriv, bcDeriv]
  calc
    η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) +
        2 * η * α * s ^ (η - 1) * (1 - s) ^ (α - 1) -
        α * (α - 1) * s ^ η * (1 - s) ^ (α - 2) -
        (η - 1) * (η * s ^ (η - 1) * (1 - (1 - s) ^ α) + α * s ^ η * (1 - s) ^ (α - 1))
        = η * (η - 1) * (s ^ (η - 2) - s ^ (η - 1)) * (1 - (1 - s) ^ α) +
            (2 * η * α * s ^ (η - 1) - (η - 1) * α * s ^ η) * (1 - s) ^ (α - 1) -
            α * (α - 1) * s ^ η * (1 - s) ^ (α - 2) := by ring
    _ = η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) * (1 - s) +
          (2 * η * α * s ^ (η - 1) - (η - 1) * α * s ^ η) * (1 - s) * (1 - s) ^ (α - 2) -
          α * (α - 1) * s ^ η * (1 - s) ^ (α - 2) := by
        rw [hs_eta1, h1s_pow1]
        ring
    _ = (η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) * (1 - s) ^ (3 - α) +
            (2 * η * α * s ^ (η - 1) - (η - 1) * α * s ^ η) * (1 - s) -
            α * (α - 1) * s ^ η) * (1 - s) ^ (α - 2) := by
        have h1 : η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) * (1 - s) =
            η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) *
              ((1 - s) ^ (3 - α) * (1 - s) ^ (α - 2)) := by rw [h1s_pow3]
        rw [h1]
        ring

/-- Across the parameter strip `1 < η` and `α ∈ Set.Ioo (2 : ℝ) 3` (equivalently `1 < λ < 2`),
for the generalized Brooks--Corey mobility `m(s) = s ^ η * (1 - (1 - s) ^ α)`, `m'' / m'` is
not even antitone on `Set.Ioo (0 : ℝ) 1` (since it approaches `η - 1` from strictly below as
`s → 1⁻`). -/
theorem not_antitoneOn_deriv_deriv_div_deriv_brooksCorey_of_Ioo_two_three {η α : ℝ}
    (hη : 1 < η) (hα : α ∈ Set.Ioo (2 : ℝ) 3) :
    ¬ AntitoneOn
      (fun s ↦
        deriv (deriv fun x : ℝ ↦ x ^ η * (1 - (1 - x) ^ α)) s /
          deriv (fun x : ℝ ↦ x ^ η * (1 - (1 - x) ^ α)) s)
      (Set.Ioo 0 1) := by
  intro hm
  let m : ℝ → ℝ := fun s ↦ s ^ η * (1 - (1 - s) ^ α)
  have hD_lim : Tendsto (fun s ↦ bcDeriv η α s) (𝓝[<] (1 : ℝ)) (𝓝 η) := by
    have h1 := ((tendsto_rpow_nhdsLT_one (η - 1)).const_mul η).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_sub_rpow_nhdsLT_one (p := α) (by linarith [hα.1])))
    have h2 := ((tendsto_rpow_nhdsLT_one η).const_mul α).mul
      (tendsto_one_sub_rpow_nhdsLT_one (p := α - 1) (by linarith [hα.1]))
    have ht : Tendsto (fun s : ℝ ↦
        η * s ^ (η - 1) * (1 - (1 - s) ^ α) + α * s ^ η * (1 - s) ^ (α - 1))
        (𝓝[<] (1 : ℝ)) (𝓝 η) := by simpa using h1.add h2
    exact ht
  have hN_lim : Tendsto (fun s ↦ bcSecondDeriv η α s) (𝓝[<] (1 : ℝ)) (𝓝 (η * (η - 1))) := by
    have h1 := ((tendsto_rpow_nhdsLT_one (η - 2)).const_mul (η * (η - 1))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_sub_rpow_nhdsLT_one (p := α) (by linarith [hα.1])))
    have h2 := ((tendsto_rpow_nhdsLT_one (η - 1)).const_mul (2 * η * α)).mul
      (tendsto_one_sub_rpow_nhdsLT_one (p := α - 1) (by linarith [hα.1]))
    have h3 := ((tendsto_rpow_nhdsLT_one η).const_mul (α * (α - 1))).mul
      (tendsto_one_sub_rpow_nhdsLT_one (p := α - 2) (sub_pos.mpr hα.1))
    have ht : Tendsto (fun s : ℝ ↦
        η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) +
          2 * η * α * s ^ (η - 1) * (1 - s) ^ (α - 1) -
          α * (α - 1) * s ^ η * (1 - s) ^ (α - 2))
        (𝓝[<] (1 : ℝ)) (𝓝 (η * (η - 1))) := by simpa using (h1.add h2).sub h3
    exact ht
  have hq_lim : Tendsto (fun s ↦ deriv (deriv m) s / deriv m s) (𝓝[<] (1 : ℝ)) (𝓝 (η - 1)) := by
    have hdiv : Tendsto (fun s ↦ bcSecondDeriv η α s / bcDeriv η α s) (𝓝[<] (1 : ℝ))
        (𝓝 (η - 1)) := by
      have hne : η ≠ 0 := by linarith
      have hq : Tendsto (fun s ↦ bcSecondDeriv η α s / bcDeriv η α s) (𝓝[<] (1 : ℝ))
          (𝓝 (η * (η - 1) / η)) := hN_lim.div hD_lim hne
      simpa [mul_div_cancel_left₀ _ hne] using hq
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    rw [(hasDerivAt_deriv_brooksCorey η α hs).deriv, (hasDerivAt_brooksCorey η α hs).deriv]
  have hres_lim : Tendsto
      (fun s ↦ (bcSecondDeriv η α s - (η - 1) * bcDeriv η α s) / (1 - s) ^ (α - 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (-(α * (α - 1)))) := by
    have h1 : Tendsto (fun s : ℝ ↦
        η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) * (1 - s) ^ (3 - α))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have ht := (((tendsto_rpow_nhdsLT_one (η - 2)).const_mul (η * (η - 1))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_sub_rpow_nhdsLT_one (p := α) (by linarith [hα.1])))).mul
        (tendsto_one_sub_rpow_nhdsLT_one (p := 3 - α) (sub_pos.mpr hα.2))
      simpa using ht
    have h2 : Tendsto (fun s : ℝ ↦
        (2 * η * α * s ^ (η - 1) - (η - 1) * α * s ^ η) * (1 - s))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have ht := (((tendsto_rpow_nhdsLT_one (η - 1)).const_mul (2 * η * α)).sub
        ((tendsto_rpow_nhdsLT_one η).const_mul ((η - 1) * α))).mul tendsto_one_sub_nhdsLT_one
      simpa using ht
    have h3 : Tendsto (fun s : ℝ ↦ α * (α - 1) * s ^ η) (𝓝[<] (1 : ℝ)) (𝓝 (α * (α - 1))) := by
      simpa using (tendsto_rpow_nhdsLT_one η).const_mul (α * (α - 1))
    have htot : Tendsto (fun s : ℝ ↦
        η * (η - 1) * s ^ (η - 2) * (1 - (1 - s) ^ α) * (1 - s) ^ (3 - α) +
          (2 * η * α * s ^ (η - 1) - (η - 1) * α * s ^ η) * (1 - s) -
          α * (α - 1) * s ^ η) (𝓝[<] (1 : ℝ)) (𝓝 (-(α * (α - 1)))) := by
      simpa using (h1.add h2).sub h3
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact (bcSecondDeriv_sub_ratio_eq hs).symm
  have hneg_lim : -(α * (α - 1)) < 0 := by
    have ha1 : 0 < α - 1 := by linarith [hα.1]
    have ha0 : 0 < α := by linarith [hα.1]
    nlinarith
  obtain ⟨s₀, hs₀_neg, hs₀_Ioo⟩ :=
    ((hres_lim.eventually (gt_mem_nhds hneg_lim)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have h1s₀_pos : 0 < 1 - s₀ := sub_pos.mpr hs₀_Ioo.2
  have hpow_pos : 0 < (1 - s₀) ^ (α - 2) := Real.rpow_pos_of_pos h1s₀_pos _
  have hsub_neg : bcSecondDeriv η α s₀ - (η - 1) * bcDeriv η α s₀ < 0 := by
    by_contra! hge
    exact not_le_of_gt hs₀_neg (div_nonneg hge hpow_pos.le)
  have hD_pos : 0 < bcDeriv η α s₀ := by
    have h1 : (1 - s₀) ^ α < 1 :=
      Real.rpow_lt_one h1s₀_pos.le (sub_lt_self 1 hs₀_Ioo.1) (by linarith [hα.1])
    have hs₀_pos : 0 < s₀ := hs₀_Ioo.1
    have hα_pos : 0 < α := by linarith [hα.1]
    have hη_pos : 0 < η := by linarith
    dsimp only [bcDeriv]
    have hsub1 : 0 < 1 - (1 - s₀) ^ α := sub_pos.mpr h1
    positivity
  have hq_lt : deriv (deriv m) s₀ / deriv m s₀ < η - 1 := by
    rw [(hasDerivAt_deriv_brooksCorey η α hs₀_Ioo).deriv,
      (hasDerivAt_brooksCorey η α hs₀_Ioo).deriv, div_lt_iff₀ hD_pos]
    linarith
  have hq_ge : η - 1 ≤ deriv (deriv m) s₀ / deriv m s₀ := by
    refine le_of_tendsto hq_lim ?_
    filter_upwards [Ioo_mem_nhdsLT hs₀_Ioo.2] with t ht
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₀_Ioo.1.trans ht.1, ht.2⟩
    exact hm hs₀_Ioo ht_Ioo ht.1.le
  linarith

/-- Across the parameter strip `1 < η` and `α ∈ Set.Ioo (2 : ℝ) 3` (equivalently `1 < λ < 2`),
the generalized Brooks--Corey mobility `s ↦ s ^ η * (1 - (1 - s) ^ α)` does not belong to
`IsMobilityClass`. -/
theorem not_isMobilityClass_brooksCorey_of_Ioo_two_three {η α : ℝ}
    (hη : 1 < η) (hα : α ∈ Set.Ioo (2 : ℝ) 3) :
    ¬ IsMobilityClass (fun s : ℝ ↦ s ^ η * (1 - (1 - s) ^ α)) :=
  fun hm ↦ not_antitoneOn_deriv_deriv_div_deriv_brooksCorey_of_Ioo_two_three hη hα
    hm.strictAntiOn_deriv_deriv_div_deriv.antitoneOn

private lemma not_antitoneOn_deriv_deriv_div_deriv_brooksCorey_two_three :
    ¬ AntitoneOn
      (fun s ↦
        deriv (deriv fun x : ℝ ↦ x ^ (2 : ℝ) * (1 - (1 - x) ^ (3 : ℝ))) s /
          deriv (fun x : ℝ ↦ x ^ (2 : ℝ) * (1 - (1 - x) ^ (3 : ℝ))) s)
      (Set.Ioo 0 1) := by
  rw [brooksCorey_two_three_eq_mul]
  exact not_antitoneOn_deriv_deriv_div_deriv_thm2Counterexample_mul

/-- Refutation of Appendix B.2 (`m_b ∈ ℳ` for all `α, η ≥ 2`): witnessed by
`η = 2`, `α = 3` (`λ = 1`), where `s ↦ s ^ 2 * (1 - (1 - s) ^ 3)` is `C^∞` and satisfies
`IsConvexMobility`, yet fails `IsMobilityClass` and even weak (`AntitoneOn`) monotonicity of
`m_b'' / m_b'` on `Set.Ioo (0 : ℝ) 1`. -/
theorem refutes_appendixB2_general :
    ∃ η α : ℝ,
      2 ≤ η ∧ 2 ≤ α ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ s ^ η * (1 - (1 - s) ^ α)) ∧
        IsConvexMobility (fun s : ℝ ↦ s ^ η * (1 - (1 - s) ^ α)) ∧
        ¬ IsMobilityClass (fun s : ℝ ↦ s ^ η * (1 - (1 - s) ^ α)) ∧
        ¬ AntitoneOn
          (fun s ↦
            deriv (deriv fun x : ℝ ↦ x ^ η * (1 - (1 - x) ^ α)) s /
              deriv (fun x : ℝ ↦ x ^ η * (1 - (1 - x) ^ α)) s)
          (Set.Ioo 0 1) :=
  ⟨2, 3, le_rfl, by norm_num,
    contDiff_brooksCorey_two_three,
    isConvexMobility_brooksCorey_two_three,
    not_isMobilityClass_brooksCorey_two_three,
    not_antitoneOn_deriv_deriv_div_deriv_brooksCorey_two_three⟩

end BrooksCoreyCounterexamples

/-! ### Erratum 3: Failure of `C^2[0, 1]` regularity for `s ↦ s ^ a` (`1 < a < 2`) -/

section PowerRegularityCounterexamples

/-- For every `a ∈ Set.Ioo (1 : ℝ) 2`, the power function `s ↦ s ^ a` is not `ContDiffOn ℝ 2` on
`Set.Icc (0 : ℝ) 1`. -/
theorem not_contDiffOn_two_rpow_Icc {a : ℝ} (ha : a ∈ Set.Ioo (1 : ℝ) 2) :
    ¬ ContDiffOn ℝ 2 (fun s : ℝ ↦ s ^ a) (Set.Icc 0 1) := by
  intro h
  have h1 : ContDiffOn ℝ 1 (derivWithin (fun s : ℝ ↦ s ^ a) (Set.Icc 0 1)) (Set.Icc 0 1) :=
    h.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hdiff_Icc : DifferentiableWithinAt ℝ
      (derivWithin (fun s : ℝ ↦ s ^ a) (Set.Icc 0 1)) (Set.Icc 0 1) 0 :=
    (h1.differentiableOn one_ne_zero) 0 (left_mem_Icc.2 zero_le_one)
  have hdiff_Ioi : DifferentiableWithinAt ℝ
      (derivWithin (fun s : ℝ ↦ s ^ a) (Set.Icc 0 1)) (Set.Ioi 0) 0 :=
    hdiff_Icc.mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
  have htend_pow : Tendsto (fun s : ℝ ↦ a * (a - 1) * s ^ (a - 2)) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr ha.2)).const_mul_atTop
      (mul_pos (by linarith [ha.1]) (sub_pos.mpr ha.1))
  have htend : Tendsto (deriv (derivWithin (fun s : ℝ ↦ s ^ a) (Set.Icc 0 1)))
      (𝓝[>] (0 : ℝ)) atTop := by
    refine htend_pow.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hev : derivWithin (fun x : ℝ ↦ x ^ a) (Set.Icc 0 1) =ᶠ[𝓝 s]
        fun x : ℝ ↦ a * x ^ (a - 1) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), Real.deriv_rpow_const]
    have hd : HasDerivAt (fun x : ℝ ↦ a * x ^ (a - 1)) (a * (a - 1) * s ^ (a - 2)) s := by
      have hr := (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hs.1.ne')).const_mul a
      rw [show a - 1 - 1 = a - 2 by ring] at hr
      exact hr.congr_deriv (by ring)
    exact (hd.congr_of_eventuallyEq hev).deriv.symm
  exact not_differentiableWithinAt_of_deriv_tendsto_atTop_Ioi
    (derivWithin (fun s : ℝ ↦ s ^ a) (Set.Icc 0 1)) htend hdiff_Ioi

/-- `s ↦ s ^ (3 / 2 : ℝ)` is not `ContDiffOn ℝ 2` on `Set.Icc (0 : ℝ) 1`. -/
theorem not_contDiffOn_two_rpow_three_halves_Icc :
    ¬ ContDiffOn ℝ 2 (fun s : ℝ ↦ s ^ (3 / 2 : ℝ)) (Set.Icc 0 1) :=
  not_contDiffOn_two_rpow_Icc (by norm_num)

/-- `s ↦ s ^ (11 / 10 : ℝ)` is not `ContDiffOn ℝ 2` on `Set.Icc (0 : ℝ) 1`. -/
theorem not_contDiffOn_two_rpow_eleven_tenths_Icc :
    ¬ ContDiffOn ℝ 2 (fun s : ℝ ↦ s ^ (11 / 10 : ℝ)) (Set.Icc 0 1) :=
  not_contDiffOn_two_rpow_Icc (by norm_num)

end PowerRegularityCounterexamples

end

end Papers.arxiv_2303_16803

end
