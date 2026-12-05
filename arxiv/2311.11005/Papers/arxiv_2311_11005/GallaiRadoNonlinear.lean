module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueliang Li, Yuan Si, "Rainbow and
   Gallai-Rado numbers involving binary function equations", arXiv:2311.11005,
   https://arxiv.org/abs/2311.11005. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11005.RadoDefs
public import Papers.arxiv_2311_11005.ColoredStructure
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Gallai--Rado Numbers for Shift Rainbow Equations

This module formalizes the nonlinear results in Section 4 of Xueliang Li and Yuan Si, *Rainbow
and Gallai--Rado numbers involving binary function equations* (`arXiv:2311.11005`,
`main.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Exact formula and nonexistence criterion for `GR_b(y = x + b : y = f(x))` (`StrictMono f`,
  `b ≥ 2`), with the sharp threshold `max b (f x_min)` (correcting the boundary case `f(1) = 1`
  where `b > f(x_min) = 1`).
- Exact 2-color classification for `GR_2(y = x + 2 : y = a * x ^ c + b)` (`a ≥ 1`, `b ≥ 0`,
  `c ≥ 2`), with the sharp different-parity threshold `max 2 (a + b)` (correcting `(a, b) =
  (1, 0)` where `GR_2 = 2 ≠ 1 + 0`).
- Joint non-vacuity and concrete evaluation witnesses.

## Main declarations

- `Papers.arxiv_2311_11005.leastDivPreimage`: smallest `x : ℕ+` with `b ∣ f(x) - x`.
- `Papers.arxiv_2311_11005.not_hasGallaiRadoNumber_shiftEq_binFunEq`,
  `Papers.arxiv_2311_11005.gallaiRadoNumber_shiftEq_binFunEq`,
  `Papers.arxiv_2311_11005.gallaiRadoNumber_shiftEq_binFunEq_of_two_le`,
  `Papers.arxiv_2311_11005.refute_binFunEq_fixed_one`,
  `Papers.arxiv_2311_11005.not_forall_gallaiRadoNumber_shiftEq_binFunEq`:
  general nonlinear threshold `GR_b(y = x + b : y = f(x))` and boundary disproof.
- `Papers.arxiv_2311_11005.not_hasGallaiRadoNumber_powerBinEq_odd_odd`,
  `Papers.arxiv_2311_11005.gallaiRadoNumber_powerBinEq_diff_parity`,
  `Papers.arxiv_2311_11005.gallaiRadoNumber_powerBinEq_diff_parity_of_two_le`,
  `Papers.arxiv_2311_11005.refute_powerBinEq_one_zero`,
  `Papers.arxiv_2311_11005.not_forall_gallaiRadoNumber_powerBinEq_diff_parity`,
  `Papers.arxiv_2311_11005.gallaiRadoNumber_powerBinEq_even_even`:
  `GR_2(y = x + 2 : y = a * x ^ c + b)` classification and boundary disproof.

## Source correspondence

Corresponds to Section 4 (nonlinear theorems) of `main.tex`:
- Power equation theorem (`lines 420–453`): `not_hasGallaiRadoNumber_powerBinEq_odd_odd`,
  `gallaiRadoNumber_powerBinEq_diff_parity`, `gallaiRadoNumber_powerBinEq_even_even`.
- General strictly monotone binary function theorem (`lines 457–468`):
  `not_hasGallaiRadoNumber_shiftEq_binFunEq`, `gallaiRadoNumber_shiftEq_binFunEq`.

## Formalization Notes

Two boundary discrepancies in Section 4 (`main.tex:426`, `main.tex:460`) are documented and
refuted under all standing hypotheses:
1. In `main.tex:426`, when `a` and `b` have different parity and `(a, b) = (1, 0)`, the paper
   claims `GR_2(y = x + 2 : y = x^c) = 1 + 0 = 1`, whereas any 2-color Gallai--Rado threshold
   requires `N ≥ 2` and `(1, 1)` is always monochromatic; the exact value is `max 2 (a + b) = 2`
   (`refute_powerBinEq_one_zero`, `not_forall_gallaiRadoNumber_powerBinEq_diff_parity`).
2. In `main.tex:460`, when `f(1) = 1` (e.g. `f(x) = x^2`), `x_min = 1` gives `f(x_min) = 1 < b`
   for `b ≥ 2`, whereas `GR_b ≥ b` is forced by exact `b`-colorability; the exact value is
   `max b (f x_min)` (`refute_binFunEq_fixed_one`,
   `not_forall_gallaiRadoNumber_shiftEq_binFunEq`). Whenever `f(1) ≥ 2`, `f(x_min) ≥ b + 1` holds
   and the stated formula `f(x_min)` is exact (`gallaiRadoNumber_shiftEq_binFunEq_of_two_le`).
-/

public section

namespace Papers.arxiv_2311_11005

/-! ### 1. General Strictly Monotone Binary Equations `GR_b(y = x + b : y = f(x))` -/

section GeneralBinaryNonlinear

private lemma mod_eq_iff_dvd_int_sub {b : ℕ} (hb : 0 < b) (x y : ℕ+) :
    (y : ℕ) % b = (x : ℕ) % b ↔ (b : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
  have hyZ : (y : ℤ) = (b : ℤ) * ((y : ℕ) / b : ℤ) + ((y : ℕ) % b : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (y : ℕ) b).symm
  have hxZ : (x : ℤ) = (b : ℤ) * ((x : ℕ) / b : ℤ) + ((x : ℕ) % b : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (x : ℕ) b).symm
  constructor
  · intro h
    have hmodZ : ((y : ℕ) % b : ℤ) = ((x : ℕ) % b : ℤ) := congrArg Nat.cast h
    refine ⟨((y : ℕ) / b : ℤ) - ((x : ℕ) / b : ℤ), ?_⟩
    linarith [hyZ, hxZ, hmodZ]
  · rintro ⟨k, hk⟩
    have hdiff : ((y : ℕ) % b : ℤ) - ((x : ℕ) % b : ℤ) =
        (b : ℤ) * (k - ((y : ℕ) / b : ℤ) + ((x : ℕ) / b : ℤ)) := by
      linarith [hyZ, hxZ, hk]
    have hry : (y : ℕ) % b < b := Nat.mod_lt _ hb
    have hrx : (x : ℕ) % b < b := Nat.mod_lt _ hb
    let q : ℤ := k - ((y : ℕ) / b : ℤ) + ((x : ℕ) / b : ℤ)
    have hq_eq : ((y : ℕ) % b : ℤ) - ((x : ℕ) % b : ℤ) = (b : ℤ) * q := hdiff
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : q ≤ -1 := by omega
        have hmul : (b : ℤ) * q ≤ -(b : ℤ) := by nlinarith
        omega
      · have hge : 1 ≤ q := by omega
        have hmul : (b : ℤ) ≤ (b : ℤ) * q := by nlinarith
        omega
    rw [hq0, mul_zero] at hq_eq
    have hZ : ((y : ℕ) % b : ℤ) = ((x : ℕ) % b : ℤ) := by omega
    exact Nat.cast_injective hZ

private lemma shiftEq_no_rainbow_mod {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ¬ HasRainbowSol n (shiftEq b)
      (fun z : IccOne n ↦ (⟨(z.val : ℕ) % b, Nat.mod_lt _ hb⟩ : Fin b)) := by
  have heq : shiftEq b = binFunEq (shiftFun b) :=
    funext fun _ ↦ propext (shiftEq_iff.trans binFunEq_iff.symm)
  rw [heq, hasRainbowSol_binFunEq_iff]
  push Not
  intro x y hxy
  ext
  have hval : (y.val : ℕ) = (x.val : ℕ) + b := by
    simpa [coe_shiftFun] using congrArg PNat.val hxy
  simp only [hval, Nat.add_mod_right]

private lemma shiftEq_no_rainbowInf_mod {b : ℕ} (hb : 0 < b) :
    ¬ HasRainbowSolInf (shiftEq b)
      (fun z : ℕ+ ↦ (⟨(z : ℕ) % b, Nat.mod_lt _ hb⟩ : Fin b)) := by
  have heq : shiftEq b = binFunEq (shiftFun b) :=
    funext fun _ ↦ propext (shiftEq_iff.trans binFunEq_iff.symm)
  rw [heq, hasRainbowSolInf_binFunEq_iff]
  push Not
  intro x
  ext
  simp [coe_shiftFun, Nat.add_mod_right]

private lemma mod_coloring_surjective_inf {b : ℕ} (hb : 1 ≤ b) :
    Function.Surjective (fun z : ℕ+ ↦ (⟨(z : ℕ) % b, Nat.mod_lt _ hb⟩ : Fin b)) := by
  intro c
  refine ⟨⟨c.1 + b, Nat.add_pos_right c.1 hb⟩, Fin.ext ?_⟩
  change (c.1 + b) % b = c.1
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt c.2]

private lemma mod_coloring_surjective_fin {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    Function.Surjective (fun z : IccOne n ↦ (⟨(z.val : ℕ) % b, Nat.mod_lt _ hb⟩ : Fin b)) := by
  intro c
  rcases Nat.eq_zero_or_pos c.1 with hc0 | hcpos
  · refine ⟨⟨⟨b, hb⟩, hbn⟩, Fin.ext ?_⟩
    change b % b = c.1
    rw [Nat.mod_self, hc0]
  · refine ⟨⟨⟨c.1, hcpos⟩, le_trans (le_of_lt c.2) hbn⟩, Fin.ext ?_⟩
    change c.1 % b = c.1
    exact Nat.mod_eq_of_lt c.2

/-- The smallest positive integer `x : ℕ+` satisfying `(b : ℤ) ∣ (f x : ℤ) - (x : ℤ)`,
given `hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)`. -/
noncomputable def leastDivPreimage (f : ℕ+ → ℕ+) (b : ℕ)
    (hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)) : ℕ+ := by
  classical
  have hex_nat : ∃ m : ℕ, ∃ x : ℕ+, (x : ℕ) = m ∧ (b : ℤ) ∣ (f x : ℤ) - (x : ℤ) := by
    rcases hex with ⟨x, hx⟩
    exact ⟨(x : ℕ), x, rfl, hx⟩
  exact ⟨Nat.find hex_nat, by
    rcases Nat.find_spec hex_nat with ⟨x, hx, _⟩
    have := x.pos
    omega⟩

private lemma leastDivPreimage_spec (f : ℕ+ → ℕ+) (b : ℕ)
    (hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)) :
    (b : ℤ) ∣ (f (leastDivPreimage f b hex) : ℤ) - (leastDivPreimage f b hex : ℤ) ∧
      ∀ y : ℕ+, (b : ℤ) ∣ (f y : ℤ) - (y : ℤ) → leastDivPreimage f b hex ≤ y := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ x : ℕ+, (x : ℕ) = m ∧ (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)
  have hex_nat : ∃ m : ℕ, P m := by
    rcases hex with ⟨x, hx⟩
    exact ⟨(x : ℕ), x, rfl, hx⟩
  rcases Nat.find_spec hex_nat with ⟨x₀, hx₀, hdvd₀⟩
  have heq : leastDivPreimage f b hex = x₀ := PNat.eq (by
    change Nat.find hex_nat = (x₀ : ℕ)
    exact hx₀.symm)
  refine ⟨heq ▸ hdvd₀, fun y hy ↦ ?_⟩
  have hle : (leastDivPreimage f b hex : ℕ) ≤ (y : ℕ) := by
    change Nat.find hex_nat ≤ (y : ℕ)
    exact Nat.find_min' hex_nat ⟨y, rfl, hy⟩
  exact (PNat.coe_le_coe _ _).mpr hle

/-- `leastDivPreimage f b hex` satisfies `(b : ℤ) ∣ (f x : ℤ) - (x : ℤ)`. -/
theorem leastDivPreimage_dvd (f : ℕ+ → ℕ+) (b : ℕ)
    (hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)) :
    (b : ℤ) ∣ (f (leastDivPreimage f b hex) : ℤ) - (leastDivPreimage f b hex : ℤ) :=
  (leastDivPreimage_spec f b hex).1

/-- Minimality of `leastDivPreimage f b hex`: any `y : ℕ+` with `(b : ℤ) ∣ (f y : ℤ) - (y : ℤ)`
satisfies `leastDivPreimage f b hex ≤ y`. -/
theorem leastDivPreimage_le (f : ℕ+ → ℕ+) (b : ℕ)
    (hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)) {y : ℕ+}
    (hy : (b : ℤ) ∣ (f y : ℤ) - (y : ℤ)) :
    leastDivPreimage f b hex ≤ y :=
  (leastDivPreimage_spec f b hex).2 y hy

/-- Characterization of `leastDivPreimage f b hex` via divisibility and minimality. -/
theorem leastDivPreimage_eq_of_le {f : ℕ+ → ℕ+} {b : ℕ}
    (hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)) {x : ℕ+}
    (hx : (b : ℤ) ∣ (f x : ℤ) - (x : ℤ))
    (hmin : ∀ y : ℕ+, (b : ℤ) ∣ (f y : ℤ) - (y : ℤ) → x ≤ y) :
    leastDivPreimage f b hex = x :=
  le_antisymm (leastDivPreimage_le f b hex hx) (hmin _ (leastDivPreimage_dvd f b hex))

/-- Nonexistence criterion for `GR_b(y = x + b : y = f(x))`: if no `x : ℕ+` satisfies
`b ∣ f(x) - x` (with `b ≥ 2`), then `GR_b(y = x + b : y = f(x))` does not exist. -/
theorem not_hasGallaiRadoNumber_shiftEq_binFunEq {f : ℕ+ → ℕ+} {b : ℕ} (hb : 2 ≤ b)
    (hno : ∀ x : ℕ+, ¬ ((b : ℤ) ∣ (f x : ℤ) - (x : ℤ))) :
    ¬ HasGallaiRadoNumber b (shiftEq b) (binFunEq f) := by
  have hb1 : 1 ≤ b := by omega
  let χ : ℕ+ → Fin b := fun z ↦ ⟨(z : ℕ) % b, Nat.mod_lt _ hb1⟩
  refine not_hasGallaiRadoNumber_of_inf χ (mod_coloring_surjective_inf hb1)
    (shiftEq_no_rainbowInf_mod hb1) ?_
  rw [hasMonoSolInf_binFunEq_iff]
  rintro ⟨x, hx⟩
  have hmod : (f x : ℕ) % b = (x : ℕ) % b := (congrArg Fin.val hx).symm
  exact hno x ((mod_eq_iff_dvd_int_sub hb1 x (f x)).mp hmod)

/-- Explicit threshold formula for `GR_b(y = x + b : y = f(x))` in terms of any minimal element
`x_min : ℕ+` satisfying `b ∣ f(x_min) - x_min`: when `f` is strictly monotone and `b ≥ 2`,
`HasGallaiRadoNumber b (shiftEq b) (binFunEq f)` holds and
`GR_b(y = x + b : y = f(x)) = max b (f x_min)`. -/
theorem gallaiRadoNumber_shiftEq_binFunEq_of_min {f : ℕ+ → ℕ+} (hf : StrictMono f)
    {b : ℕ} (hb : 2 ≤ b) {x_min : ℕ+}
    (hdvd : (b : ℤ) ∣ (f x_min : ℤ) - (x_min : ℤ))
    (hmin : ∀ y : ℕ+, (b : ℤ) ∣ (f y : ℤ) - (y : ℤ) → x_min ≤ y) :
    HasGallaiRadoNumber b (shiftEq b) (binFunEq f) ∧
      gallaiRadoNumber b (shiftEq b) (binFunEq f) = max b (f x_min : ℕ) := by
  have hb1 : 1 ≤ b := by omega
  let N : ℕ := max b (f x_min : ℕ)
  have hN1 : 1 ≤ N := le_trans hb1 (le_max_left b _)
  have hbN : b ≤ N := le_max_left b _
  have hupper : HasGallaiRadoNumber b (shiftEq b) (binFunEq f) ∧
      gallaiRadoNumber b (shiftEq b) (binFunEq f) ≤ N := by
    refine gallaiRadoNumber_le_of_forall hb1 hN1 hbN fun n hn χ hχ ↦ ?_
    by_cases hrb : HasRainbowSol n (shiftEq b) χ
    · exact Or.inl hrb
    · refine Or.inr ?_
      have hbn : b ≤ n := le_trans hbN hn
      have hsame := same_color_iff_mod_eq_of_no_rainbowSol_shiftEq hb1 hbn hχ hrb
      have hfx_le : (f x_min : ℕ) ≤ n := le_trans (le_max_right b _) hn
      have hx_le_fx : x_min ≤ f x_min := self_le_of_strictMono_pnat hf x_min
      have hx_le : (x_min : ℕ) ≤ n :=
        le_trans ((PNat.coe_le_coe x_min (f x_min)).mp hx_le_fx) hfx_le
      let x₀ : IccOne n := ⟨x_min, hx_le⟩
      let y₀ : IccOne n := ⟨f x_min, hfx_le⟩
      rw [hasMonoSol_binFunEq_iff]
      refine ⟨x₀, y₀, rfl, ?_⟩
      rw [hsame x₀ y₀]
      exact ((mod_eq_iff_dvd_int_sub hb1 x_min (f x_min)).mpr hdvd).symm
  have hT := isGallaiRadoThreshold_iff.mp (isGallaiRadoThreshold_gallaiRadoNumber hupper.1)
  have hb_le_gr : b ≤ gallaiRadoNumber b (shiftEq b) (binFunEq f) := hT.2.2.1
  have hfx_le_gr : (f x_min : ℕ) ≤ gallaiRadoNumber b (shiftEq b) (binFunEq f) := by
    by_cases hcmp : (f x_min : ℕ) ≤ b
    · exact le_trans hcmp hb_le_gr
    · have hlt : b < (f x_min : ℕ) := Nat.lt_of_not_ge hcmp
      have hbm : b ≤ (f x_min : ℕ) - 1 := by omega
      let M : ℕ := (f x_min : ℕ) - 1
      let χ : IccOne M → Fin b := fun z ↦ ⟨(z.val : ℕ) % b, Nat.mod_lt _ hb1⟩
      have hno_mono : ¬ HasMonoSol M (binFunEq f) χ := by
        rw [hasMonoSol_binFunEq_iff]
        rintro ⟨x, y, hxy, hcol⟩
        have hmod : (f x.val : ℕ) % b = (x.val : ℕ) % b := by
          have hval : (y.val : ℕ) % b = (x.val : ℕ) % b := (congrArg Fin.val hcol).symm
          rw [← hxy]
          exact hval
        have hmin_x : x_min ≤ x.val :=
          hmin x.val ((mod_eq_iff_dvd_int_sub hb1 x.val (f x.val)).mp hmod)
        have hfx_le_fy : f x_min ≤ f x.val := hf.monotone hmin_x
        have hle_y : (f x_min : ℕ) ≤ (y.val : ℕ) := by
          rw [hxy]
          exact (PNat.coe_le_coe (f x_min) (f x.val)).mp hfx_le_fy
        have hy_le : (y.val : ℕ) ≤ (f x_min : ℕ) - 1 := y.le
        omega
      have hle_raw := le_gallaiRadoNumber_of_not hupper.1 χ
        (mod_coloring_surjective_fin hb1 hbm) (shiftEq_no_rainbow_mod hb1 M) hno_mono
      exact hle_raw
  exact ⟨hupper.1, le_antisymm hupper.2 (max_le hb_le_gr hfx_le_gr)⟩

/-- General threshold formula for `GR_b(y = x + b : y = f(x))` using `leastDivPreimage`:
for `f : ℕ+ → ℕ+` strictly monotone, `b ≥ 2`, and `hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)`,
`HasGallaiRadoNumber b (shiftEq b) (binFunEq f)` holds and
`GR_b(y = x + b : y = f(x)) = max b (f (leastDivPreimage f b hex))`. -/
theorem gallaiRadoNumber_shiftEq_binFunEq {f : ℕ+ → ℕ+} (hf : StrictMono f)
    {b : ℕ} (hb : 2 ≤ b) (hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)) :
    HasGallaiRadoNumber b (shiftEq b) (binFunEq f) ∧
      gallaiRadoNumber b (shiftEq b) (binFunEq f) =
        max b (f (leastDivPreimage f b hex) : ℕ) :=
  gallaiRadoNumber_shiftEq_binFunEq_of_min hf hb
    (leastDivPreimage_dvd f b hex) (fun _ ↦ leastDivPreimage_le f b hex)

/-- Sharp corollary when `f 1 ≥ 2`: `b + 1 ≤ f (leastDivPreimage f b hex)`, so
`GR_b(y = x + b : y = f(x)) = f (leastDivPreimage f b hex)` matches the paper's formula. -/
theorem gallaiRadoNumber_shiftEq_binFunEq_of_two_le {f : ℕ+ → ℕ+} (hf : StrictMono f)
    (hf1 : 2 ≤ (f 1 : ℕ)) {b : ℕ} (hb : 2 ≤ b)
    (hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)) :
    HasGallaiRadoNumber b (shiftEq b) (binFunEq f) ∧
      gallaiRadoNumber b (shiftEq b) (binFunEq f) =
        (f (leastDivPreimage f b hex) : ℕ) := by
  have hmain := gallaiRadoNumber_shiftEq_binFunEq hf hb hex
  let x₀ := leastDivPreimage f b hex
  have hstep : (x₀ : ℕ) + 1 ≤ (f x₀ : ℕ) := add_one_le_of_strictMono_pnat hf hf1 x₀
  have hpos : (0 : ℤ) < (f x₀ : ℤ) - (x₀ : ℤ) := by omega
  have hdvd : (b : ℤ) ∣ (f x₀ : ℤ) - (x₀ : ℤ) := leastDivPreimage_dvd f b hex
  have hleZ : (b : ℤ) ≤ (f x₀ : ℤ) - (x₀ : ℤ) := Int.le_of_dvd hpos hdvd
  have hx0_pos : 1 ≤ (x₀ : ℕ) := x₀.pos
  have hb_le_fx : b ≤ (f x₀ : ℕ) := by omega
  exact ⟨hmain.1, hmain.2.trans (Nat.max_eq_right hb_le_fx)⟩

/-- Whenever `f : ℕ+ → ℕ+` is strictly monotone with `f 1 = 1` and `b ≥ 2`, we have
`leastDivPreimage f b hex = 1`, `f 1 = 1`, and `GR_b(y = x + b : y = f(x)) = b ≠ 1`. -/
theorem gallaiRadoNumber_shiftEq_binFunEq_of_map_one {f : ℕ+ → ℕ+} (hf : StrictMono f)
    (hf1 : f 1 = 1) {b : ℕ} (hb : 2 ≤ b) :
    ∃ hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ),
      leastDivPreimage f b hex = 1 ∧
      (f (leastDivPreimage f b hex) : ℕ) = 1 ∧
      HasGallaiRadoNumber b (shiftEq b) (binFunEq f) ∧
      gallaiRadoNumber b (shiftEq b) (binFunEq f) = b ∧
      gallaiRadoNumber b (shiftEq b) (binFunEq f) ≠ (f (leastDivPreimage f b hex) : ℕ) := by
  have h1 : (b : ℤ) ∣ (f 1 : ℤ) - ((1 : ℕ+) : ℤ) := by
    rw [hf1]
    simp
  have hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ) := ⟨1, h1⟩
  have hmin : leastDivPreimage f b hex = 1 :=
    leastDivPreimage_eq_of_le hex h1 (fun y _ ↦ (PNat.coe_le_coe 1 y).mp y.pos)
  have hmain := gallaiRadoNumber_shiftEq_binFunEq hf hb hex
  have hval1 : (f (leastDivPreimage f b hex) : ℕ) = 1 := by
    rw [hmin, hf1]
    rfl
  have hgr_eq : gallaiRadoNumber b (shiftEq b) (binFunEq f) = b := by
    rw [hmain.2, hval1]
    exact Nat.max_eq_left (by omega)
  refine ⟨hex, hmin, hval1, hmain.1, hgr_eq, ?_⟩
  rw [hgr_eq, hval1]
  omega

/-- Refutation of the general binary-function boundary claim on the strictly monotone nonlinear
function `f(x) = x ^ 2` for every `b ≥ 2`: `x_min = 1` gives `f(x_min) = 1`, yet
`GR_b(y = x + b : y = x ^ 2) = b ≠ 1`. -/
theorem refute_binFunEq_fixed_one {b : ℕ} (hb : 2 ≤ b) :
    let f : ℕ+ → ℕ+ := fun x ↦ x * x
    StrictMono f ∧
      ∃ hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ),
        leastDivPreimage f b hex = 1 ∧
        (f (leastDivPreimage f b hex) : ℕ) = 1 ∧
        HasGallaiRadoNumber b (shiftEq b) (binFunEq f) ∧
        gallaiRadoNumber b (shiftEq b) (binFunEq f) = b ∧
        gallaiRadoNumber b (shiftEq b) (binFunEq f) ≠ 1 := by
  let f : ℕ+ → ℕ+ := fun x ↦ x * x
  have hf : StrictMono f := fun x y hxy ↦ by
    have hlt : (x : ℕ) < (y : ℕ) := (PNat.coe_lt_coe x y).mpr hxy
    rw [← PNat.coe_lt_coe]
    change (x : ℕ) * (x : ℕ) < (y : ℕ) * (y : ℕ)
    nlinarith [x.pos, y.pos]
  have hf1 : f 1 = 1 := by decide
  obtain ⟨hex, hmin, hval1, hhas, hgr, _⟩ :=
    gallaiRadoNumber_shiftEq_binFunEq_of_map_one hf hf1 hb
  refine ⟨hf, hex, hmin, hval1, hhas, hgr, ?_⟩
  rw [hgr]
  omega

/-- Exact literal negation of the unrestricted universal claim `GR_b(y = x + b : y = f(x)) =
f(x_min)` under all standing hypotheses (`StrictMono f`, `b ≥ 2`, `x_min` exists). -/
theorem not_forall_gallaiRadoNumber_shiftEq_binFunEq :
    ¬ ∀ (f : ℕ+ → ℕ+), StrictMono f → ∀ (b : ℕ), 2 ≤ b →
      ∀ (hex : ∃ x : ℕ+, (b : ℤ) ∣ (f x : ℤ) - (x : ℤ)),
        gallaiRadoNumber b (shiftEq b) (binFunEq f) = (f (leastDivPreimage f b hex) : ℕ) := by
  intro hall
  obtain ⟨hf, hex, _, hval1, _, _, hne⟩ := refute_binFunEq_fixed_one (b := 2) (by decide)
  exact hne ((hall (fun x ↦ x * x) hf 2 (by decide) hex).trans hval1)

end GeneralBinaryNonlinear

/-! ### 2. Nonlinear Power Equations `GR_2(y = x + 2 : y = a * x ^ c + b)` -/

section PowerBinaryNonlinear

private lemma powerBinEq_eq_binFunEq (a : ℕ+) (c b : ℕ) :
    powerBinEq a c b = binFunEq (powerBinFun a c b) :=
  funext fun _ ↦ propext (powerBinEq_iff.trans binFunEq_iff.symm)

/-- When `a` and `b` are both odd and `c ≥ 2`, `GR_2(y = x + 2 : y = a * x ^ c + b)` does not
exist. -/
theorem not_hasGallaiRadoNumber_powerBinEq_odd_odd {a : ℕ+} {c b : ℕ} (hc : 2 ≤ c)
    (ha : Odd (a : ℕ)) (hb : Odd b) :
    ¬ HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b) := by
  rw [powerBinEq_eq_binFunEq]
  refine not_hasGallaiRadoNumber_shiftEq_binFunEq (by decide) fun x hdiv ↦ ?_
  have hmod : (powerBinFun a c b x : ℕ) % 2 = (x : ℕ) % 2 :=
    (mod_eq_iff_dvd_int_sub (by decide) x (powerBinFun a c b x)).mpr hdiv
  rw [coe_powerBinFun] at hmod
  have ha_mod : (a : ℕ) % 2 = 1 := Nat.odd_iff.mp ha
  have hb_mod : b % 2 = 1 := Nat.odd_iff.mp hb
  have hc_ne : c ≠ 0 := by omega
  rcases Nat.even_or_odd (x : ℕ) with hx_even | hx_odd
  · have hpow_even : Even ((x : ℕ) ^ c) := hx_even.pow_of_ne_zero hc_ne
    have hpow_mod : ((x : ℕ) ^ c) % 2 = 0 := Nat.even_iff.mp hpow_even
    have hx_mod : (x : ℕ) % 2 = 0 := Nat.even_iff.mp hx_even
    have hmul_mod : ((a : ℕ) * (x : ℕ) ^ c) % 2 = 0 := by
      rw [Nat.mul_mod, ha_mod, hpow_mod]
    have hlhs : ((a : ℕ) * (x : ℕ) ^ c + b) % 2 = 1 := by
      rw [Nat.add_mod, hmul_mod, hb_mod]
    omega
  · have hpow_odd : Odd ((x : ℕ) ^ c) := hx_odd.pow
    have hpow_mod : ((x : ℕ) ^ c) % 2 = 1 := Nat.odd_iff.mp hpow_odd
    have hx_mod : (x : ℕ) % 2 = 1 := Nat.odd_iff.mp hx_odd
    have hmul_mod : ((a : ℕ) * (x : ℕ) ^ c) % 2 = 1 := by
      rw [Nat.mul_mod, ha_mod, hpow_mod]
    have hlhs : ((a : ℕ) * (x : ℕ) ^ c + b) % 2 = 0 := by
      rw [Nat.add_mod, hmul_mod, hb_mod]
    omega

/-- When `a` and `b` have opposite parity and `c ≥ 2`,
`HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b)` holds and
`GR_2(y = x + 2 : y = a * x ^ c + b) = max 2 (a + b)`. -/
theorem gallaiRadoNumber_powerBinEq_diff_parity {a : ℕ+} {c b : ℕ} (hc : 2 ≤ c)
    (hpar : (a : ℕ) % 2 ≠ b % 2) :
    HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b) ∧
      gallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b) = max 2 ((a : ℕ) + b) := by
  rw [powerBinEq_eq_binFunEq]
  have hf : StrictMono (powerBinFun a c b) := strictMono_powerBinFun a (by omega) b
  have hdvd : (2 : ℤ) ∣ (powerBinFun a c b 1 : ℤ) - ((1 : ℕ+) : ℤ) := by
    have hval : (powerBinFun a c b 1 : ℕ) = (a : ℕ) + b := by
      rw [coe_powerBinFun]
      simp
    have hodd : ((a : ℕ) + b) % 2 = 1 := by omega
    refine Int.dvd_of_emod_eq_zero ?_
    change (((powerBinFun a c b 1 : ℕ) : ℤ) - (1 : ℤ)) % 2 = 0
    rw [hval]
    omega
  have hres := gallaiRadoNumber_shiftEq_binFunEq_of_min hf (by decide) hdvd
    (fun y _ ↦ (PNat.coe_le_coe 1 y).mp y.pos)
  have hval : (powerBinFun a c b 1 : ℕ) = (a : ℕ) + b := by
    rw [coe_powerBinFun]
    simp
  simpa [hval] using hres

/-- Corollary of `gallaiRadoNumber_powerBinEq_diff_parity`: whenever `2 ≤ a + b` (equivalently
`(a, b) ≠ (1, 0)`), the different-parity value equals `a + b`. -/
theorem gallaiRadoNumber_powerBinEq_diff_parity_of_two_le {a : ℕ+} {c b : ℕ} (hc : 2 ≤ c)
    (hpar : (a : ℕ) % 2 ≠ b % 2) (hab : 2 ≤ (a : ℕ) + b) :
    HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b) ∧
      gallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b) = (a : ℕ) + b := by
  have hmain := gallaiRadoNumber_powerBinEq_diff_parity hc hpar
  exact ⟨hmain.1, hmain.2.trans (Nat.max_eq_right hab)⟩

/-- Refutation of the literal `a + b` formula at `(a, b) = (1, 0)` for every `c ≥ 2`:
`1` and `0` have opposite parity, yet `GR_2(y = x + 2 : y = x ^ c) = 2 ≠ 1 + 0`. -/
theorem refute_powerBinEq_one_zero {c : ℕ} (hc : 2 ≤ c) :
    ((1 : ℕ+) : ℕ) % 2 ≠ 0 % 2 ∧
      HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq 1 c 0) ∧
      gallaiRadoNumber 2 (shiftEq 2) (powerBinEq 1 c 0) = 2 ∧
      gallaiRadoNumber 2 (shiftEq 2) (powerBinEq 1 c 0) ≠ ((1 : ℕ+) : ℕ) + 0 := by
  have hpar : ((1 : ℕ+) : ℕ) % 2 ≠ 0 % 2 := by decide
  have hmain := gallaiRadoNumber_powerBinEq_diff_parity (a := 1) (c := c) (b := 0) hc hpar
  have hgr : gallaiRadoNumber 2 (shiftEq 2) (powerBinEq 1 c 0) = 2 := by
    simpa using hmain.2
  refine ⟨hpar, hmain.1, hgr, ?_⟩
  rw [hgr]
  decide

/-- Exact literal negation of the unrestricted universal claim
`GR_2(y = x + 2 : y = a * x ^ c + b) = a + b` in the opposite-parity case under all standing
hypotheses (`a ≥ 1`, `b ≥ 0`, `c ≥ 2`, `a % 2 ≠ b % 2`). -/
theorem not_forall_gallaiRadoNumber_powerBinEq_diff_parity :
    ¬ ∀ (a : ℕ+) (c b : ℕ), 2 ≤ c → (a : ℕ) % 2 ≠ b % 2 →
      gallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b) = (a : ℕ) + b := by
  intro hall
  obtain ⟨hpar, _, _, hne⟩ := refute_powerBinEq_one_zero (c := 2) (by decide)
  exact hne (hall 1 2 0 (by decide) hpar)

/-- When `a` and `b` are both even and `c ≥ 2`,
`HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b)` holds and
`GR_2(y = x + 2 : y = a * x ^ c + b) = a * 2 ^ c + b`. -/
theorem gallaiRadoNumber_powerBinEq_even_even {a : ℕ+} {c b : ℕ} (hc : 2 ≤ c)
    (ha : Even (a : ℕ)) (hb : Even b) :
    HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b) ∧
      gallaiRadoNumber 2 (shiftEq 2) (powerBinEq a c b) = (a : ℕ) * 2 ^ c + b := by
  rw [powerBinEq_eq_binFunEq]
  have hf : StrictMono (powerBinFun a c b) := strictMono_powerBinFun a (by omega) b
  have ha_mod : (a : ℕ) % 2 = 0 := Nat.even_iff.mp ha
  have hb_mod : b % 2 = 0 := Nat.even_iff.mp hb
  have hdvd : (2 : ℤ) ∣ (powerBinFun a c b 2 : ℤ) - ((2 : ℕ+) : ℤ) := by
    have hval : (powerBinFun a c b 2 : ℕ) = (a : ℕ) * 2 ^ c + b := by
      rw [coe_powerBinFun]
      rfl
    have hmul_mod : ((a : ℕ) * 2 ^ c) % 2 = 0 := by
      rw [Nat.mul_mod, ha_mod, Nat.zero_mul, Nat.zero_mod]
    have heven : ((a : ℕ) * 2 ^ c + b) % 2 = 0 := by
      rw [Nat.add_mod, hmul_mod, hb_mod]
    refine Int.dvd_of_emod_eq_zero ?_
    change (((powerBinFun a c b 2 : ℕ) : ℤ) - (2 : ℤ)) % 2 = 0
    rw [hval]
    omega
  have hmin : ∀ y : ℕ+, (2 : ℤ) ∣ (powerBinFun a c b y : ℤ) - (y : ℤ) → (2 : ℕ+) ≤ y := by
    intro y hy
    by_contra hlt
    have hy1 : y = 1 := PNat.eq (by
      have hy_lt : (y : ℕ) < 2 := (PNat.coe_lt_coe y 2).mpr (lt_of_not_ge hlt)
      have hy_pos : 1 ≤ (y : ℕ) := y.pos
      change (y : ℕ) = 1
      omega)
    rw [hy1] at hy
    have hmod_eq : (powerBinFun a c b 1 : ℕ) % 2 = ((1 : ℕ+) : ℕ) % 2 :=
      (mod_eq_iff_dvd_int_sub (by decide) 1 (powerBinFun a c b 1)).mpr hy
    simp only [coe_powerBinFun, PNat.val_ofNat, one_pow, mul_one] at hmod_eq
    have heven1 : ((a : ℕ) + b) % 2 = 0 := by
      rw [Nat.add_mod, ha_mod, hb_mod]
    omega
  have hres := gallaiRadoNumber_shiftEq_binFunEq_of_min hf (by decide) hdvd hmin
  have hval2 : (powerBinFun a c b 2 : ℕ) = (a : ℕ) * 2 ^ c + b := by
    rw [coe_powerBinFun]
    rfl
  have ha2 : 2 ≤ (a : ℕ) := by
    have hapos : 1 ≤ (a : ℕ) := a.pos
    omega
  have hpow : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
  have h2le : 2 ≤ (a : ℕ) * 2 ^ c + b := by nlinarith
  refine ⟨hres.1, ?_⟩
  rw [hres.2, hval2]
  exact Nat.max_eq_right h2le

end PowerBinaryNonlinear

/-! ### 3. Joint Non-Vacuity and Concrete Sanity Evaluations -/

section NonVacuityAndWitnesses

/-- Joint non-vacuity and concrete evaluation for the odd-odd power case: `y = 3 x ^ 2 + 1`
has no 2-color Gallai--Rado number against `y = x + 2`. -/
theorem witness_powerBinEq_odd_odd :
    ¬ HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq 3 2 1) :=
  not_hasGallaiRadoNumber_powerBinEq_odd_odd (a := 3) (c := 2) (b := 1)
    (by decide) (by decide) (by decide)

/-- Joint non-vacuity and concrete evaluation for the different-parity power case:
`GR_2(y = x + 2 : y = 2 x ^ 2 + 3) = 5`. -/
theorem witness_powerBinEq_diff_parity :
    HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq 2 2 3) ∧
      gallaiRadoNumber 2 (shiftEq 2) (powerBinEq 2 2 3) = 5 :=
  gallaiRadoNumber_powerBinEq_diff_parity_of_two_le (a := 2) (c := 2) (b := 3)
    (by decide) (by decide) (by decide)

/-- Joint non-vacuity and concrete evaluation for the even-even power case:
`GR_2(y = x + 2 : y = 2 x ^ 2 + 2) = 10`. -/
theorem witness_powerBinEq_even_even :
    HasGallaiRadoNumber 2 (shiftEq 2) (powerBinEq 2 2 2) ∧
      gallaiRadoNumber 2 (shiftEq 2) (powerBinEq 2 2 2) = 10 := by
  simpa using gallaiRadoNumber_powerBinEq_even_even (a := 2) (c := 2) (b := 2)
    (by decide) (by decide) (by decide)

/-- Joint non-vacuity for nonexistence in the general nonlinear theorem: for `f(x) = x ^ 2 + 1`
and `b = 2`, `f(x) - x` is always odd, so `GR_2(y = x + 2 : y = x ^ 2 + 1)` does not exist. -/
theorem witness_binFunEq_nonexistent :
    StrictMono (powerBinFun 1 2 1) ∧
      ¬ HasGallaiRadoNumber 2 (shiftEq 2) (binFunEq (powerBinFun 1 2 1)) := by
  refine ⟨strictMono_powerBinFun 1 (by decide) 1,
    not_hasGallaiRadoNumber_shiftEq_binFunEq (by decide) fun x hdiv ↦ ?_⟩
  have hmod : (powerBinFun 1 2 1 x : ℕ) % 2 = (x : ℕ) % 2 :=
    (mod_eq_iff_dvd_int_sub (by decide) x (powerBinFun 1 2 1 x)).mpr hdiv
  rw [coe_powerBinFun] at hmod
  simp only [PNat.val_ofNat, one_mul] at hmod
  rcases Nat.even_or_odd (x : ℕ) with hx | hx
  · have hx0 : (x : ℕ) % 2 = 0 := Nat.even_iff.mp hx
    have hp0 : ((x : ℕ) ^ 2) % 2 = 0 := by rw [Nat.pow_mod, hx0]
    omega
  · have hx1 : (x : ℕ) % 2 = 1 := Nat.odd_iff.mp hx
    have hp1 : ((x : ℕ) ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hx1]
    omega

/-- Joint non-vacuity and concrete evaluation for the general nonlinear theorem: for
`f(x) = x ^ 2 + 1` and `b = 3`, `x_min = 2` and `GR_3(y = x + 3 : y = x ^ 2 + 1) = 5`. -/
theorem witness_binFunEq_sq_plus_one_mod_three :
    StrictMono (powerBinFun 1 2 1) ∧
      (∃ hex : ∃ x : ℕ+, (3 : ℤ) ∣ (powerBinFun 1 2 1 x : ℤ) - (x : ℤ),
        leastDivPreimage (powerBinFun 1 2 1) 3 hex = 2) ∧
      HasGallaiRadoNumber 3 (shiftEq 3) (binFunEq (powerBinFun 1 2 1)) ∧
      gallaiRadoNumber 3 (shiftEq 3) (binFunEq (powerBinFun 1 2 1)) = 5 := by
  have hf : StrictMono (powerBinFun 1 2 1) := strictMono_powerBinFun 1 (by decide) 1
  have h2 : (3 : ℤ) ∣ (powerBinFun 1 2 1 2 : ℤ) - ((2 : ℕ+) : ℤ) := by
    rw [coe_powerBinFun]
    decide
  have hmin : ∀ y : ℕ+, (3 : ℤ) ∣ (powerBinFun 1 2 1 y : ℤ) - (y : ℤ) → (2 : ℕ+) ≤ y := by
    intro y hy
    by_contra hlt
    have hy1 : y = 1 := PNat.eq (by
      have hy_lt : (y : ℕ) < 2 := (PNat.coe_lt_coe y 2).mpr (lt_of_not_ge hlt)
      have hy_pos : 1 ≤ (y : ℕ) := y.pos
      change (y : ℕ) = 1
      omega)
    rw [hy1, coe_powerBinFun] at hy
    revert hy
    decide
  have hex : ∃ x : ℕ+, (3 : ℤ) ∣ (powerBinFun 1 2 1 x : ℤ) - (x : ℤ) := ⟨2, h2⟩
  have hleast : leastDivPreimage (powerBinFun 1 2 1) 3 hex = 2 :=
    leastDivPreimage_eq_of_le hex h2 hmin
  have hmain := gallaiRadoNumber_shiftEq_binFunEq_of_two_le hf (by rw [coe_powerBinFun]; decide)
    (by decide) hex
  have hval2 : (powerBinFun 1 2 1 2 : ℕ) = 5 := by rw [coe_powerBinFun]; decide
  refine ⟨hf, ⟨hex, hleast⟩, hmain.1, ?_⟩
  rw [hmain.2, hleast, hval2]

end NonVacuityAndWitnesses

end Papers.arxiv_2311_11005
