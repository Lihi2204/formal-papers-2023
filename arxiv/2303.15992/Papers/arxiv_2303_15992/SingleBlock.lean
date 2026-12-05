module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.Representation
public import Papers.arxiv_2303_15992.DiscontinuousBlock

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Step–Sawtooth Model Regularity and Exact Single-Block Discrepancy Counts

This module provides the 4-argument step–sawtooth model observable
`g(t) = A₀ * ({t} - 1 / 2) + ∑ i, w i * (1_{[x_{i-1}, x_i)}({t}) - (x_i - x_{i-1}))`,
its bridge to `ratDiscModelFun x (breakJump f x)`, regularity and Birkhoff-sum linearity properties,
rational-breakpoint denominator products, and exact single-block discrepancy evaluations on shifted
convergent blocks of length `convDen α (K - 1)`:

- **Step–sawtooth model and bridge** (`stepSawtoothModelFun`,
  `ratDiscModelFun_breakJump_eq_stepSawtoothModelFun`, `stepSawtoothModelFun_periodic`,
  `stepSawtoothModelFun_integrableOn`, `boundedVariationOn_stepSawtoothModelFun_Icc`,
  `periodicBirkhoffSum_stepSawtoothModelFun`): parameterized step–sawtooth observable decoupling the
  sawtooth coefficient `A₀` and step weights `w : Fin ν → ℝ`, exact identification with
  `ratDiscModelFun x (breakJump f x)` at `A₀ = totalBreakJump f x` and `w = tailBreakJump f x`,
  `1`-periodicity, integrability on `[0, 1)`, bounded variation on `[0, 1]`, and Birkhoff-sum
  linearity.
- **Denominator product and interval helpers** (`ratBreakDenProd`, `ratBreakDenProd_pos`,
  `den_dvd_ratBreakDenProd`, `ratBreakPrev_den_dvd_ratBreakDenProd`, `ratBreakPrev_nonneg`,
  `ratBreakPrev_le`, `ratBreakPrev_lt_of_pos`): common multiple `∏ i, (x i).den` of all rational
  breakpoint denominators and endpoint ordering lemmas.
- **Exact single-block indicator counts** (`abs_single_block_indicator_Ico_le`,
  `periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_odd_one`,
  `periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_even_neg_one`,
  `periodicBirkhoffSum_mul_eq_sum_blocks`): uniform `≤ 4` single-block Denjoy–Koksma bound and exact
  closed-form discrepancy counts on a shifted block of length `convDen α (K - 1)` starting at phase
  `(u * convDen α (K - 1)) * α` when `convDen α (K - 1) ≡ ±1 (mod M)` and `u` avoids the narrow
  rational crossing strips.

## Main declarations

- `ratBreakDenProd`, `ratBreakDenProd_pos`, `den_dvd_ratBreakDenProd`,
  `ratBreakPrev_den_dvd_ratBreakDenProd`: product of reduced denominators and divisibility lemmas.
- `stepSawtoothModelFun`, `ratDiscModelFun_breakJump_eq_stepSawtoothModelFun`,
  `stepSawtoothModelFun_periodic`, `stepSawtoothModelFun_integrableOn`,
  `boundedVariationOn_stepSawtoothModelFun_Icc`, `periodicBirkhoffSum_stepSawtoothModelFun`:
  step–sawtooth model observable, bridge to `ratDiscModelFun`, regularity, and linearity.
- `abs_single_block_indicator_Ico_le`,
  `periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_odd_one`,
  `periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_even_neg_one`,
  `periodicBirkhoffSum_mul_eq_sum_blocks`: single-block variation bound, exact shifted-block
  evaluations for odd/even scale parities, and decomposition of `b * m`-horizon Birkhoff sums into
  `b` blocks of length `m`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`, Section 3, lines 393–425 and
  619–738):
  - `\label{LemRepresentationf}` (Lemma 3.1): `stepSawtoothModelFun`,
    `ratDiscModelFun_breakJump_eq_stepSawtoothModelFun`.
  - Supporting single-block counts for `\label{lem_case_ud1}` (Lemma 3.4) and
    `\label{lem_case_posud}` (Lemma 3.5):
    `periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_odd_one`,
    `periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_even_neg_one`.

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open PaperLib.Dynamics
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2303_15992

/-! ### Denominator Product, Step–Sawtooth Model, and Regularity -/

section ModelDefs

/-- Product of reduced denominators `∏ i, (x i).den` (always `≥ 1`). -/
def ratBreakDenProd {ν : ℕ} (x : Fin ν → ℚ) : ℕ :=
  ∏ i : Fin ν, (x i).den

/-- Unfolding identity for `ratBreakDenProd`. -/
lemma ratBreakDenProd_def {ν : ℕ} (x : Fin ν → ℚ) :
    ratBreakDenProd x = ∏ i : Fin ν, (x i).den := rfl

/-- The denominator product `ratBreakDenProd x` is at least `1`. -/
lemma ratBreakDenProd_pos {ν : ℕ} (x : Fin ν → ℚ) : 1 ≤ ratBreakDenProd x := by
  rw [ratBreakDenProd_def]
  exact Finset.one_le_prod fun i _ ↦ (x i).pos

/-- Every breakpoint denominator `(x i).den` divides `ratBreakDenProd x`. -/
lemma den_dvd_ratBreakDenProd {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    (x i).den ∣ ratBreakDenProd x := by
  rw [ratBreakDenProd_def]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- Every predecessor-breakpoint denominator `(ratBreakPrev x i).den` divides
`ratBreakDenProd x`. -/
lemma ratBreakPrev_den_dvd_ratBreakDenProd {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    (ratBreakPrev x i).den ∣ ratBreakDenProd x := by
  rw [ratBreakPrev_def]
  split_ifs with h
  · simp
  · exact den_dvd_ratBreakDenProd x ⟨i.1 - 1, by omega⟩

/-- Nonnegativity `0 ≤ ratBreakPrev x i` when all breakpoints lie in `[0, 1)`. -/
lemma ratBreakPrev_nonneg {ν : ℕ} {x : Fin ν → ℚ}
    (hx01 : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) (i : Fin ν) :
    (0 : ℝ) ≤ (ratBreakPrev x i : ℝ) := by
  rw [coe_ratBreakPrev]
  split_ifs with h
  · exact le_rfl
  · exact (hx01 ⟨i.1 - 1, by omega⟩).1

/-- Ordering `ratBreakPrev x i ≤ x i` for strictly increasing breakpoints in `[0, 1)`. -/
lemma ratBreakPrev_le {ν : ℕ} {x : Fin ν → ℚ} (hx_mono : StrictMono x)
    (hx01 : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) (i : Fin ν) :
    (ratBreakPrev x i : ℝ) ≤ (x i : ℝ) :=
  (ratBreakPrev_bounds hx_mono hx01 i).2.1

/-- Strict ordering `ratBreakPrev x i < x i` at positive indices `0 < i.1` when `StrictMono x`. -/
lemma ratBreakPrev_lt_of_pos {ν : ℕ} {x : Fin ν → ℚ} (hx_mono : StrictMono x)
    {i : Fin ν} (hi : 0 < i.1) : (ratBreakPrev x i : ℝ) < (x i : ℝ) := by
  rw [coe_ratBreakPrev, dite_eq_right_iff.mpr fun h ↦ absurd h hi.ne']
  exact_mod_cast hx_mono (show (⟨i.1 - 1, by omega⟩ : Fin ν) < i by simp [Fin.lt_def]; omega)

/-- Step–sawtooth model observable
`g(t) = A₀ * ({t} - 1 / 2) + ∑ i, w i * (1_{[x_{i-1}, x_i)}({t}) - (x_i - x_{i-1}))`. -/
noncomputable def stepSawtoothModelFun {ν : ℕ} (x : Fin ν → ℚ) (A₀ : ℝ) (w : Fin ν → ℝ)
    (t : ℝ) : ℝ :=
  A₀ * (Int.fract t - 1 / 2) +
    ∑ i : Fin ν, w i *
      ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
        ((x i : ℝ) - (ratBreakPrev x i : ℝ)))

/-- Unfolding identity for `stepSawtoothModelFun`. -/
lemma stepSawtoothModelFun_def {ν : ℕ} (x : Fin ν → ℚ) (A₀ : ℝ) (w : Fin ν → ℝ) (t : ℝ) :
    stepSawtoothModelFun x A₀ w t =
      A₀ * (Int.fract t - 1 / 2) +
        ∑ i : Fin ν, w i *
          ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ))) := rfl

/-- Exact pointwise bridge identifying `ratDiscModelFun x (breakJump f x)` with
`stepSawtoothModelFun x (totalBreakJump f x) (tailBreakJump f x)`. -/
@[simp]
lemma ratDiscModelFun_breakJump_eq_stepSawtoothModelFun (f : ℝ → ℝ) {ν : ℕ}
    (x : Fin ν → ℚ) (t : ℝ) :
    ratDiscModelFun x (breakJump f x) t =
      stepSawtoothModelFun x (totalBreakJump f x) (tailBreakJump f x) t := by
  rw [ratDiscModelFun_def, stepSawtoothModelFun_def, totalBreakJump_def, mul_comm]
  simp_rw [← tailBreakJump_def]

/-- Function-level equality between `ratDiscModelFun x (breakJump f x)` and
`stepSawtoothModelFun x (totalBreakJump f x) (tailBreakJump f x)`. -/
lemma ratDiscModelFun_breakJump_eq_stepSawtoothModelFun_fun (f : ℝ → ℝ) {ν : ℕ}
    (x : Fin ν → ℚ) :
    ratDiscModelFun x (breakJump f x) =
      stepSawtoothModelFun x (totalBreakJump f x) (tailBreakJump f x) :=
  funext (ratDiscModelFun_breakJump_eq_stepSawtoothModelFun f x)

/-- `stepSawtoothModelFun x A₀ w` is `1`-periodic. -/
theorem stepSawtoothModelFun_periodic {ν : ℕ} (x : Fin ν → ℚ) (A₀ : ℝ) (w : Fin ν → ℝ) :
    Function.Periodic (stepSawtoothModelFun x A₀ w) 1 := fun t ↦ by
  unfold stepSawtoothModelFun; simp only [Int.fract_add_one]

private lemma integrableOn_centered_indicator_Ico_fract (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract t) - (b - a))
      (Set.Ico (0 : ℝ) 1) := by
  have heq : Set.EqOn (fun t : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract t))
      ((Set.Ico a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only; rw [Int.fract_eq_self.mpr ht]
  exact (((integrableOn_const (hs := by simp)).indicator measurableSet_Ico).congr_fun
    heq.symm measurableSet_Ico).sub (integrableOn_const (hs := by simp))

private lemma integrableOn_sawtooth_Ico :
    IntegrableOn (fun t : ℝ ↦ Int.fract t - 1 / 2) (Set.Ico (0 : ℝ) 1) := by
  have heq : Set.EqOn (fun t : ℝ ↦ Int.fract t - 1 / 2) (fun t : ℝ ↦ t - 1 / 2)
      (Set.Ico (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only; rw [Int.fract_eq_self.mpr ht]
  exact ((continuous_id.sub continuous_const).continuousOn.integrableOn_Icc.mono_set
    Set.Ico_subset_Icc_self).congr_fun heq.symm measurableSet_Ico

private lemma integrableOn_finset_sum_Ico {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, IntegrableOn (F i) (Set.Ico (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, F i t) (Set.Ico (0 : ℝ) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (fun t ↦ ∑ i ∈ insert a s, F i t) = fun t ↦ F a t + ∑ i ∈ s, F i t :=
      funext fun t ↦ Finset.sum_insert ha
    rw [hEq]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- `stepSawtoothModelFun x A₀ w` is integrable on `[0, 1)`. -/
theorem stepSawtoothModelFun_integrableOn {ν : ℕ} (x : Fin ν → ℚ) (A₀ : ℝ) (w : Fin ν → ℝ) :
    IntegrableOn (stepSawtoothModelFun x A₀ w) (Set.Ico (0 : ℝ) 1) := by
  unfold stepSawtoothModelFun
  exact (integrableOn_sawtooth_Ico.const_mul A₀).add
    (integrableOn_finset_sum_Ico Finset.univ _ fun i _ ↦
      (integrableOn_centered_indicator_Ico_fract _ _).const_mul (w i))

private lemma eVariationOn_centered_indicator_Ico_fract_le (a b : ℝ) :
    eVariationOn (fun x : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a))
      (Set.Ico (0 : ℝ) 1) ≤ 2 := by
  have heq : Set.EqOn
      (fun x : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a))
      (fun x : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) x - (b - a))
      (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by dsimp only; rw [Int.fract_eq_self.mpr hx]
  rw [eVariationOn.congr heq]
  refine iSup_le ?_; rintro ⟨n, v, hv_mono, _⟩
  have hsplit : ∀ i ∈ Finset.range n,
      edist ((Set.Ico a b).indicator (1 : ℝ → ℝ) (v (i + 1)) - (b - a))
        ((Set.Ico a b).indicator (1 : ℝ → ℝ) (v i) - (b - a)) ≤
        (if v i < a ∧ a ≤ v (i + 1) then (1 : ℝ≥0∞) else 0) +
        (if v i < b ∧ b ≤ v (i + 1) then (1 : ℝ≥0∞) else 0) := fun i _ ↦ by
    rw [show edist ((Set.Ico a b).indicator (1 : ℝ → ℝ) (v (i + 1)) - (b - a))
          ((Set.Ico a b).indicator (1 : ℝ → ℝ) (v i) - (b - a)) =
        edist ((Set.Ico a b).indicator (1 : ℝ → ℝ) (v (i + 1)))
          ((Set.Ico a b).indicator (1 : ℝ → ℝ) (v i)) by simp [edist_dist, Real.dist_eq]]
    have hle : v i ≤ v (i + 1) := hv_mono (Nat.le_succ i)
    by_cases h1 : v i ∈ Set.Ico a b <;> by_cases h2 : v (i + 1) ∈ Set.Ico a b
    · simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply]
      have hb2 : b ≤ v (i + 1) := by
        by_contra hlt; push Not at hlt; exact h2 ⟨h1.1.trans hle, hlt⟩
      have hite : (if v i < b ∧ b ≤ v (i + 1) then (1 : ℝ≥0∞) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.2, hb2⟩ h
      rw [show edist (0 : ℝ) 1 = 1 by simp [edist_dist], hite]; exact le_add_self
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply]
      have ha1 : v i < a := by
        by_contra hge; push Not at hge; exact h1 ⟨hge, hle.trans_lt h2.2⟩
      have hite : (if v i < a ∧ a ≤ v (i + 1) then (1 : ℝ≥0∞) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha1, h2.1⟩ h
      rw [show edist (1 : ℝ) 0 = 1 by simp [edist_dist], hite]; exact le_self_add
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hcard_le1 : ∀ t : ℝ,
      ∑ i ∈ Finset.range n,
        (if v i < t ∧ t ≤ v (i + 1) then (1 : ℝ≥0∞) else 0) ≤ 1 := fun t ↦ by
    have hcard : ((Finset.range n).filter (fun i ↦ v i < t ∧ t ≤ v (i + 1))).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj ↦ by
        obtain ⟨_, hi1, hi2⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.mp hj
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hv_mono (Nat.succ_le_of_lt hlt)]
        · linarith [hv_mono (Nat.succ_le_of_lt hgt)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
  calc _ ≤ _ := Finset.sum_le_sum hsplit
    _ = _ := Finset.sum_add_distrib
    _ ≤ 1 + 1 := add_le_add (hcard_le1 a) (hcard_le1 b)
    _ = 2 := by norm_num

private lemma boundedVariationOn_const_mul_fun {f : ℝ → ℝ} {S : Set ℝ}
    (hf : BoundedVariationOn f S) (c : ℝ) :
    BoundedVariationOn (fun t ↦ c * f t) S := by
  have hlip : LipschitzWith ‖c‖₊ (fun y : ℝ ↦ c * y) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact hlip.comp_boundedVariationOn hf

private lemma boundedVariationOn_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ}
    {S : Set ℝ} (hF : ∀ i ∈ s, BoundedVariationOn (F i) S) :
    BoundedVariationOn (fun t ↦ ∑ i ∈ s, F i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : eVariationOn (fun _ : ℝ ↦ (0 : ℝ)) S = 0 :=
      (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp
    simp [BoundedVariationOn, h0]
  | @insert i s hi ih =>
    have hsum : (fun t ↦ ∑ j ∈ insert i s, F j t) = F i + fun t ↦ ∑ j ∈ s, F j t := by
      ext t; simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- `stepSawtoothModelFun x A₀ w` has bounded variation on `[0, 1]`. -/
theorem boundedVariationOn_stepSawtoothModelFun_Icc {ν : ℕ} (x : Fin ν → ℚ) (A₀ : ℝ)
    (w : Fin ν → ℝ) :
    BoundedVariationOn (stepSawtoothModelFun x A₀ w) (Set.Icc (0 : ℝ) 1) := by
  have hsaw_per : Function.Periodic (fun t : ℝ ↦ Int.fract t - 1 / 2) 1 := fun t ↦ by simp
  have hsaw_bv : BoundedVariationOn (fun t : ℝ ↦ Int.fract t - 1 / 2) (Set.Icc (0 : ℝ) 1) :=
    (boundedVariationOn_Icc_iff_Ico_of_periodic hsaw_per).mpr
      (by rw [BoundedVariationOn, eVariationOn_sawtooth_Ico]; exact ENNReal.one_ne_top)
  have hsum_bv : BoundedVariationOn
      (fun t : ℝ ↦ ∑ i : Fin ν, w i *
        ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
          ((x i : ℝ) - (ratBreakPrev x i : ℝ))))
      (Set.Icc (0 : ℝ) 1) := by
    refine boundedVariationOn_finset_sum Finset.univ fun i _ ↦
      boundedVariationOn_const_mul_fun ?_ (w i)
    have hper : Function.Periodic
        (fun t : ℝ ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ)
          (Int.fract t) - ((x i : ℝ) - (ratBreakPrev x i : ℝ))) 1 :=
      fun t ↦ by dsimp only; rw [Int.fract_add_one]
    exact (boundedVariationOn_Icc_iff_Ico_of_periodic hper).mpr
      (ne_top_of_le_ne_top (by simp) (eVariationOn_centered_indicator_Ico_fract_le _ _))
  exact (boundedVariationOn_const_mul_fun hsaw_bv A₀).add hsum_bv

/-- Linearity of `periodicBirkhoffSum` on `stepSawtoothModelFun x A₀ w`. -/
theorem periodicBirkhoffSum_stepSawtoothModelFun {ν : ℕ} (x : Fin ν → ℚ) (A₀ : ℝ)
    (w : Fin ν → ℝ) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum (stepSawtoothModelFun x A₀ w) α q N =
      A₀ * periodicBirkhoffSum (fun t ↦ Int.fract t - 1 / 2) α q N +
        ∑ i : Fin ν, w i * periodicBirkhoffSum
          (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ))) α q N := by
  unfold stepSawtoothModelFun
  have h1 := integrableOn_sawtooth_Ico.const_mul A₀
  have h2 := integrableOn_finset_sum_Ico Finset.univ (fun i t ↦ w i *
      ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
        ((x i : ℝ) - (ratBreakPrev x i : ℝ))))
    fun i _ ↦ (integrableOn_centered_indicator_Ico_fract _ _).const_mul (w i)
  rw [periodicBirkhoffSum_add_fun h1 h2, periodicBirkhoffSum_smul_fun]
  congr 1
  suffices hsum : ∀ s : Finset (Fin ν),
      periodicBirkhoffSum (fun t ↦ ∑ i ∈ s, w i *
        ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
          ((x i : ℝ) - (ratBreakPrev x i : ℝ)))) α q N =
      ∑ i ∈ s, w i * periodicBirkhoffSum
        (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
          ((x i : ℝ) - (ratBreakPrev x i : ℝ))) α q N from hsum Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp [periodicBirkhoffSum_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int := (integrableOn_centered_indicator_Ico_fract
      (ratBreakPrev x a : ℝ) (x a : ℝ)).const_mul (w a)
    have hs_int := integrableOn_finset_sum_Ico s (fun i t ↦ w i *
        ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
          ((x i : ℝ) - (ratBreakPrev x i : ℝ))))
      fun i _ ↦ (integrableOn_centered_indicator_Ico_fract _ _).const_mul (w i)
    rw [periodicBirkhoffSum_add_fun ha_int hs_int, periodicBirkhoffSum_smul_fun, ih]

end ModelDefs

/-! ### Exact Single-Block Indicator Counts for Shifted Convergent Blocks -/

section SingleBlock

private lemma rat_num_nonneg_of_cast_nonneg {q : ℚ} (hq : (0 : ℝ) ≤ (q : ℝ)) : 0 ≤ q.num :=
  Rat.num_nonneg.mpr (by exact_mod_cast hq)

private lemma rat_cast_eq_nat_div {q : ℚ} (hq : (0 : ℝ) ≤ (q : ℝ)) :
    (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) := by
  have hnum : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (rat_num_nonneg_of_cast_nonneg hq)
  rw [Rat.cast_def, ← hnum, Int.cast_natCast]

private lemma dvd_add_one_of_mod_pred {m M : ℕ} (hM : 2 ≤ M) (hmod : m % M = M - 1) :
    M ∣ m + 1 := by
  have hdiv : M * (m / M) + m % M = m := Nat.div_add_mod m M
  refine ⟨m / M + 1, ?_⟩; rw [mul_add, mul_one]; omega

private lemma sum_range_ite_lt' {m K : ℕ} (hKm : K ≤ m) :
    ∑ i ∈ Finset.range m, (if i < K then (1 : ℝ) else 0) = (K : ℝ) := by
  have hsub : (Finset.range m).filter (· < K) = Finset.range K := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter, hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma sum_range_ite_wrap_le' {m K : ℕ} (hm : 1 ≤ m) (hKm : K ≤ m) :
    ∑ i ∈ Finset.range m, (if (if i = 0 then m else i) ≤ K then (1 : ℝ) else 0) = (K : ℝ) := by
  rcases eq_or_lt_of_le hKm with rfl | hlt
  · have hall : ∀ i ∈ Finset.range K,
        (if (if i = 0 then K else i) ≤ K then (1 : ℝ) else 0) = 1 := fun i hi ↦ by
      have hi_lt : i < K := Finset.mem_range.mp hi
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by split_ifs <;> omega) h
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hsub : (Finset.range m).filter (fun i ↦ (if i = 0 then m else i) ≤ K) =
        Finset.Icc 1 K := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      split_ifs <;> omega
    rw [← Finset.sum_filter, hsub, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one]

private lemma sum_grid_fract_lt_rat_general {m r s ℓ : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hrs : r < s) {η : ℕ → ℝ} (hη01 : ∀ i < m, 0 < η i ∧ η i < 1) :
    let rem : ℕ := (r * m) % s
    (Even ℓ →
      ((∀ i < m, η i < (rem : ℝ) / (s : ℝ)) →
        (∑ i ∈ Finset.range m,
          (if Int.fract (((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ)
            then (1 : ℝ) else 0)) =
          (m : ℝ) * ((r : ℝ) / (s : ℝ)) + 1 - (rem : ℝ) / (s : ℝ)) ∧
      ((∀ i < m, (rem : ℝ) / (s : ℝ) < η i) →
        (∑ i ∈ Finset.range m,
          (if Int.fract (((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ)
            then (1 : ℝ) else 0)) =
          (m : ℝ) * ((r : ℝ) / (s : ℝ)) - (rem : ℝ) / (s : ℝ))) ∧
    (Odd ℓ →
      ((∀ i < m, η i < 1 - (rem : ℝ) / (s : ℝ)) →
        (∑ i ∈ Finset.range m,
          (if Int.fract (((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ)
            then (1 : ℝ) else 0)) =
          (m : ℝ) * ((r : ℝ) / (s : ℝ)) - (rem : ℝ) / (s : ℝ)) ∧
      ((∀ i < m, 1 - (rem : ℝ) / (s : ℝ) < η i) →
        (∑ i ∈ Finset.range m,
          (if Int.fract (((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ)
            then (1 : ℝ) else 0)) =
          (m : ℝ) * ((r : ℝ) / (s : ℝ)) + 1 - (rem : ℝ) / (s : ℝ))) := by
  intro rem; set q : ℕ := (r * m) / s
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hrem_lt_one : (rem : ℝ) / (s : ℝ) < 1 :=
    (div_lt_one hsR).mpr (by exact_mod_cast Nat.mod_lt (r * m) hs)
  have hrem0 : 0 ≤ (rem : ℝ) / (s : ℝ) := by positivity
  have hrm_eq : ((r : ℝ) / (s : ℝ)) * (m : ℝ) = (q : ℝ) + (rem : ℝ) / (s : ℝ) := by
    have hcast : (s : ℝ) * (q : ℝ) + (rem : ℝ) = (r : ℝ) * (m : ℝ) := by
      exact_mod_cast Nat.div_add_mod (r * m) s
    field_simp [hsR.ne']; linarith
  have hq_lt_m : q < m := Nat.lt_of_mul_lt_mul_left <|
    (Nat.mul_div_le (r * m) s).trans_lt (Nat.mul_lt_mul_of_pos_right hrs hm)
  have hmr_eq : (m : ℝ) * ((r : ℝ) / (s : ℝ)) = (q : ℝ) + (rem : ℝ) / (s : ℝ) := by linarith
  constructor
  · rintro ⟨t, rfl⟩
    have hpow : (-1 : ℝ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have hpt : ∀ i < m, Int.fract (((i : ℝ) + η i) / (m : ℝ)) = ((i : ℝ) + η i) / (m : ℝ) :=
      fun i hi ↦ by
        obtain ⟨h0, h1⟩ := hη01 i hi
        have hi_le : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
        exact Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hmR).mpr (by linarith)⟩
    refine ⟨fun hbelow ↦ ?_, fun habove ↦ ?_⟩
    · rw [Finset.sum_congr rfl fun i hi ↦ ?_, sum_range_ite_lt' hq_lt_m]
      · push_cast; linarith
      · have hi_lt := Finset.mem_range.mp hi; rw [hpow, one_mul, hpt i hi_lt]
        have := hbelow i hi_lt; obtain ⟨_, _⟩ := hη01 i hi_lt
        by_cases hiq : i < q + 1
        · have : (i : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hiq
          simp [show ((i : ℝ) + η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith, hiq]
        · have : (q : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ i)
          simp [show ¬ ((i : ℝ) + η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith, hiq]
    · rw [Finset.sum_congr rfl fun i hi ↦ ?_, sum_range_ite_lt' hq_lt_m.le]
      · linarith
      · have hi_lt := Finset.mem_range.mp hi; rw [hpow, one_mul, hpt i hi_lt]
        have := habove i hi_lt; obtain ⟨_, _⟩ := hη01 i hi_lt
        by_cases hiq : i < q
        · have : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hiq
          simp [show ((i : ℝ) + η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith, hiq]
        · have : (q : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.le_of_not_lt hiq
          simp [show ¬ ((i : ℝ) + η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith, hiq]
  · rintro ⟨t, rfl⟩
    have hpow : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hfr : ∀ i < m, Int.fract (((i : ℝ) - η i) / (m : ℝ)) =
        (((if i = 0 then m else i : ℕ) : ℝ) - η i) / (m : ℝ) := fun i hi ↦ by
      obtain ⟨h0, h1⟩ := hη01 i hi
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte, Nat.cast_zero, zero_sub]
        have hrew : -η 0 / (m : ℝ) = ((-1 : ℤ) : ℝ) + ((m : ℝ) - η 0) / (m : ℝ) := by
          push_cast; field_simp [hmR.ne']; ring
        rw [hrew, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨div_nonneg
          (by linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]) hmR.le,
          (div_lt_one hmR).mpr (by linarith)⟩]
      · simp only [hi0, ↓reduceIte]
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
        have him : (i : ℝ) < (m : ℝ) := by exact_mod_cast hi
        exact Int.fract_eq_self.mpr ⟨div_nonneg (by linarith) hmR.le,
          (div_lt_one hmR).mpr (by linarith)⟩
    refine ⟨fun hbelow ↦ ?_, fun habove ↦ ?_⟩
    · rw [Finset.sum_congr rfl fun i hi ↦ ?_, sum_range_ite_wrap_le' hm hq_lt_m.le]
      · linarith
      · have hi_lt := Finset.mem_range.mp hi
        rw [hpow, neg_one_mul, ← sub_eq_add_neg, hfr i hi_lt]
        have := hbelow i hi_lt; obtain ⟨_, _⟩ := hη01 i hi_lt; set ti : ℕ := if i = 0 then m else i
        by_cases hti : ti ≤ q
        · have : (ti : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hti
          simp [show ((ti : ℝ) - η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith, hti]
        · have : (q : ℝ) + 1 ≤ (ti : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ ti)
          simp [show ¬ ((ti : ℝ) - η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith, hti]
    · rw [Finset.sum_congr rfl fun i hi ↦ ?_, sum_range_ite_wrap_le' hm hq_lt_m]
      · push_cast; linarith
      · have hi_lt := Finset.mem_range.mp hi
        rw [hpow, neg_one_mul, ← sub_eq_add_neg, hfr i hi_lt]
        have := habove i hi_lt; obtain ⟨_, _⟩ := hη01 i hi_lt; set ti : ℕ := if i = 0 then m else i
        by_cases hti : ti ≤ q + 1
        · have : (ti : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hti
          simp [show ((ti : ℝ) - η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith, hti]
        · have : (q : ℝ) + 2 ≤ (ti : ℝ) := by exact_mod_cast (by omega : q + 2 ≤ ti)
          simp [show ¬ ((ti : ℝ) - η i) / (m : ℝ) < (r : ℝ) / (s : ℝ) by
            rw [div_lt_iff₀ hmR, hrm_eq]; linarith, hti]

private lemma sum_block_fract_lt_rat_general {α : ℝ} (hα : Irrational α) (ℓ u : ℕ)
    {r s : ℕ} (hs : 1 ≤ s) (hrs : r < s)
    (hη_lt1 : ∀ n ∈ Finset.Icc 1 (convDen α ℓ),
      (((n + u * convDen α ℓ : ℕ) : ℝ) * cfApproxDist α ℓ) < 1) :
    let m : ℕ := convDen α ℓ
    let rem : ℕ := (r * m) % s
    (Even ℓ →
      ((∀ n ∈ Finset.Icc 1 m,
          (((n + u * m : ℕ) : ℝ) * cfApproxDist α ℓ) < (rem : ℝ) / (s : ℝ)) →
        (∑ n ∈ Finset.Icc 1 m,
          (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0)) =
          (m : ℝ) * ((r : ℝ) / (s : ℝ)) + 1 - (rem : ℝ) / (s : ℝ)) ∧
      ((∀ n ∈ Finset.Icc 1 m,
          (rem : ℝ) / (s : ℝ) < (((n + u * m : ℕ) : ℝ) * cfApproxDist α ℓ)) →
        (∑ n ∈ Finset.Icc 1 m,
          (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0)) =
          (m : ℝ) * ((r : ℝ) / (s : ℝ)) - (rem : ℝ) / (s : ℝ))) ∧
    (Odd ℓ →
      ((∀ n ∈ Finset.Icc 1 m,
          (((n + u * m : ℕ) : ℝ) * cfApproxDist α ℓ) < 1 - (rem : ℝ) / (s : ℝ)) →
        (∑ n ∈ Finset.Icc 1 m,
          (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0)) =
          (m : ℝ) * ((r : ℝ) / (s : ℝ)) - (rem : ℝ) / (s : ℝ)) ∧
      ((∀ n ∈ Finset.Icc 1 m,
          1 - (rem : ℝ) / (s : ℝ) < (((n + u * m : ℕ) : ℝ) * cfApproxDist α ℓ)) →
        (∑ n ∈ Finset.Icc 1 m,
          (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0)) =
          (m : ℝ) * ((r : ℝ) / (s : ℝ)) + 1 - (rem : ℝ) / (s : ℝ))) := by
  classical
  intro m rem; set p : ℤ := convNum α ℓ
  have hm : 1 ≤ m := one_le_convDen hα ℓ
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let res : ℕ → ℕ := fun n ↦ (((n : ℤ) * p) % (m : ℤ)).toNat
  have hres_cast : ∀ n, (res n : ℤ) = ((n : ℤ) * p) % (m : ℤ) := fun n ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hres_lt : ∀ n, res n < m := fun n ↦ by
    have hlt := Int.emod_lt_of_pos ((n : ℤ) * p) hmZ
    rw [← hres_cast n] at hlt; exact_mod_cast hlt
  have hinj : Set.InjOn res (Finset.Icc 1 m) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    have hmod : ((n₁ : ℤ) * p) % (m : ℤ) = ((n₂ : ℤ) * p) % (m : ℤ) := by
      rw [← hres_cast n₁, ← hres_cast n₂, heq]
    have hdvd_p : (m : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) * p := by
      rw [show ((n₁ : ℤ) - (n₂ : ℤ)) * p = (n₁ : ℤ) * p - (n₂ : ℤ) * p by ring,
        Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    obtain ⟨d, hd⟩ :=
      (isCoprime_convNum_convDen_of_le_cfLength α ℓ).symm.dvd_of_dvd_mul_right hdvd_p
    have hd0 : d = 0 := by nlinarith
    rw [hd0, mul_zero] at hd; omega
  have himg : (Finset.Icc 1 m).image res = Finset.range m := by
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_range.mpr (hres_lt n)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have herr : (m : ℝ) * α - (p : ℝ) = (-1 : ℝ) ^ ℓ * cfApproxDist α ℓ := by
    have hmul := congrArg ((-1 : ℝ) ^ ℓ * ·) (cfApproxDist_eq_neg_one_pow_mul hα ℓ)
    rw [← mul_assoc, ← mul_pow] at hmul; norm_num at hmul; exact hmul.symm
  have hα_eq : α = (p : ℝ) / (m : ℝ) + (-1 : ℝ) ^ ℓ * cfApproxDist α ℓ / (m : ℝ) := by
    field_simp [hmR.ne']; linarith
  have hsurj : ∀ i < m, ∃ n ∈ Finset.Icc 1 m, res n = i := fun i hi ↦
    Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr hi)
  let g : ℕ → ℕ := fun i ↦ if hi : i < m then (hsurj i hi).choose else 0
  have hg_mem : ∀ i < m, g i ∈ Finset.Icc 1 m := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.1
  have hg_res : ∀ i < m, res (g i) = i := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.2
  let η : ℕ → ℝ := fun i ↦ ((g i + u * m : ℕ) : ℝ) * cfApproxDist α ℓ
  have hη01 : ∀ i < m, 0 < η i ∧ η i < 1 := fun i hi ↦ by
    have hgi := hg_mem i hi
    have hpos_n : (0 : ℝ) < ((g i + u * m : ℕ) : ℝ) := by
      have := (Finset.mem_Icc.mp hgi).1; exact_mod_cast (by omega : 0 < g i + u * m)
    exact ⟨mul_pos hpos_n (cfApproxDist_pos hα ℓ), hη_lt1 (g i) hgi⟩
  have hsum_bij :
      (∑ n ∈ Finset.Icc 1 m,
          (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0)) =
        ∑ i ∈ Finset.range m,
          (if Int.fract (((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ)
            then (1 : ℝ) else 0) := by
    rw [← Finset.sum_bij (fun i _ ↦ g i) (fun i hi ↦ hg_mem i (Finset.mem_range.mp hi))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        rw [← hg_res i₁ (Finset.mem_range.mp hi₁), ← hg_res i₂ (Finset.mem_range.mp hi₂), h])
      (fun n hn ↦ ⟨res n, Finset.mem_range.mpr (hres_lt n),
        hinj (hg_mem (res n) (hres_lt n)) hn (hg_res (res n) (hres_lt n))⟩)
      (fun _ _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt := Finset.mem_range.mp hi; set c : ℤ := ((g i : ℤ) * p) / (m : ℤ)
    have hdiv_real : (g i : ℝ) * (p : ℝ) = (m : ℝ) * (c : ℝ) + (i : ℝ) := by
      have h := (Int.mul_ediv_add_emod ((g i : ℤ) * p) (m : ℤ)).symm
      rw [← hres_cast (g i), hg_res i hi_lt] at h; exact_mod_cast h
    have harg : ((g i + u * m : ℕ) : ℝ) * α =
        (((c + (u : ℤ) * p : ℤ) : ℝ) + ((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) := by
      rw [congrArg (((g i + u * m : ℕ) : ℝ) * ·) hα_eq]
      dsimp only [η]; push_cast; field_simp [hmR.ne']; linarith
    rw [harg, Int.fract_intCast_add]
  rw [hsum_bij]
  have hgen := sum_grid_fract_lt_rat_general (ℓ := ℓ) hm hs hrs hη01
  exact ⟨fun hev ↦ ⟨fun hb ↦ (hgen.1 hev).1 fun i hi ↦ hb (g i) (hg_mem i hi),
      fun ha ↦ (hgen.1 hev).2 fun i hi ↦ ha (g i) (hg_mem i hi)⟩,
    fun hodd ↦ ⟨fun hb ↦ (hgen.2 hodd).1 fun i hi ↦ hb (g i) (hg_mem i hi),
      fun ha ↦ (hgen.2 hodd).2 fun i hi ↦ ha (g i) (hg_mem i hi)⟩⟩

/-- Uniform Denjoy–Koksma bound `≤ 4` on a single `convDen α ℓ`-block of a mean-centered half-open
interval indicator observable `x ↦ 1_{[a, b)}({x}) - (b - a)` at phase `(u * convDen α ℓ) * α`. -/
theorem abs_single_block_indicator_Ico_le {α : ℝ} (hα : Irrational α) (ℓ u : ℕ) {a b : ℝ} :
    |periodicBirkhoffSum
        (fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a))
        α (((u * convDen α ℓ : ℕ) : ℝ) * α) (convDen α ℓ)| ≤ 4 := by
  let g : ℝ → ℝ := fun x ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract x) - (b - a)
  have hg_per : Function.Periodic g 1 := fun x ↦ by dsimp only [g]; rw [Int.fract_add_one]
  have hvar_g : eVariationOn g (Set.Ico (0 : ℝ) 1) ≤ 2 :=
    eVariationOn_centered_indicator_Ico_fract_le a b
  have hdk := abs_periodicBirkhoffSum_convDen_le_two_mul_Ico hg_per
    (ne_top_of_le_ne_top (by simp) hvar_g) hα ℓ (((u * convDen α ℓ : ℕ) : ℝ) * α)
  have htoReal : (eVariationOn g (Set.Ico (0 : ℝ) 1)).toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by simp) hvar_g
  linarith

private lemma single_block_perturbation_bounds {α : ℝ} (hα : Irrational α) (K u : ℕ) {n : ℕ}
    (hK : 1 ≤ K) (hn : n ∈ Finset.Icc 1 (convDen α (K - 1))) :
    (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2) <
      (((n + u * convDen α (K - 1) : ℕ) : ℝ) * cfApproxDist α (K - 1)) ∧
    (((n + u * convDen α (K - 1) : ℕ) : ℝ) * cfApproxDist α (K - 1)) <
      ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [Nat.add_sub_cancel] at hn ⊢
  set m : ℕ := convDen α ℓ
  set a : ℕ := cfPartQuotNat α (ℓ + 1)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα ℓ)
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
  have hD_pos : 0 < cfApproxDist α ℓ := cfApproxDist_pos hα ℓ
  have hq_succ := convDen_succ_eq α ℓ
  have hq_ge : (a : ℝ) * (m : ℝ) ≤ (convDen α (ℓ + 1) : ℝ) := by
    rw [hq_succ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (convDenPred α ℓ)]
  have hq_add_le : (convDen α (ℓ + 1) : ℝ) + (m : ℝ) ≤ ((a : ℝ) + 2) * (m : ℝ) := by
    rw [hq_succ]; push_cast
    have : (convDenPred α ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast convDenPred_le_convDen hα ℓ
    linarith
  have hD_lo : 1 / (((a : ℝ) + 2) * (m : ℝ)) < cfApproxDist α ℓ :=
    (one_div_le_one_div_of_le (by positivity) hq_add_le).trans_lt
      (one_div_convDen_add_lt_cfApproxDist hα ℓ)
  have hD_hi : cfApproxDist α ℓ < 1 / ((a : ℝ) * (m : ℝ)) :=
    (cfApproxDist_lt_one_div_convDen hα ℓ).trans_le
      (one_div_le_one_div_of_le (mul_pos haR hmR) hq_ge)
  obtain ⟨hn1, hnm⟩ := Finset.mem_Icc.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_le : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
  constructor
  · have hnu_gt : (u : ℝ) * (m : ℝ) < ((n + u * m : ℕ) : ℝ) := by push_cast; linarith
    calc (u : ℝ) / ((a : ℝ) + 2)
        = (u : ℝ) * (m : ℝ) * (1 / (((a : ℝ) + 2) * (m : ℝ))) := by
          have ha2 : (a : ℝ) + 2 ≠ 0 := by positivity
          field_simp [ha2, hmR.ne']
      _ ≤ (u : ℝ) * (m : ℝ) * cfApproxDist α ℓ :=
          mul_le_mul_of_nonneg_left hD_lo.le (by positivity)
      _ < ((n + u * m : ℕ) : ℝ) * cfApproxDist α ℓ := mul_lt_mul_of_pos_right hnu_gt hD_pos
  · have hnu_le : ((n + u * m : ℕ) : ℝ) ≤ ((u : ℝ) + 1) * (m : ℝ) := by push_cast; linarith
    have hnu_pos : (0 : ℝ) < ((n + u * m : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ (u : ℝ) * (m : ℝ) := by positivity
      push_cast; linarith
    calc ((n + u * m : ℕ) : ℝ) * cfApproxDist α ℓ
        < ((n + u * m : ℕ) : ℝ) * (1 / ((a : ℝ) * (m : ℝ))) :=
          mul_lt_mul_of_pos_left hD_hi hnu_pos
      _ ≤ ((u : ℝ) + 1) * (m : ℝ) * (1 / ((a : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hnu_le (by positivity)
      _ = ((u : ℝ) + 1) / (a : ℝ) := by field_simp [haR.ne', hmR.ne']

private lemma indicator_Ico_eq_sub_ite {a b t : ℝ} (hab : a ≤ b) :
    (Set.Ico a b).indicator (1 : ℝ → ℝ) t =
      (if t < b then (1 : ℝ) else 0) - (if t < a then (1 : ℝ) else 0) := by
  by_cases hlt_a : t < a
  · simp [hlt_a, hlt_a.trans_le hab]
  · by_cases hlt_b : t < b <;> simp [hlt_a, hlt_b, not_lt.mp hlt_a]

private lemma div_add_two_le_add_one_div {u aK : ℕ} (haK : (0 : ℝ) < (aK : ℝ)) :
    (u : ℝ) / ((aK : ℝ) + 2) ≤ ((u : ℝ) + 1) / (aK : ℝ) :=
  (div_le_div_of_nonneg_left (Nat.cast_nonneg u) haK (by linarith)).trans
    (div_le_div_of_nonneg_right (by linarith) haK.le)

/-- Exact single-block evaluation for `x ↦ 1_{[a, b)}({x}) - (b - a)` when `Odd K` and
`convDen α (K - 1) ≡ 1 (mod M)` with `a.den, b.den ∣ M`. -/
theorem periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_odd_one
    {α : ℝ} (hα : Irrational α) {a b : ℚ} (ha : (0 : ℝ) ≤ (a : ℝ)) (hab : (a : ℝ) ≤ (b : ℝ))
    (hb : (b : ℝ) < 1) {K u M : ℕ} (hK : 1 ≤ K) (hK_odd : Odd K)
    (haM : a.den ∣ M) (hbM : b.den ∣ M)
    (hmod : convDen α (K - 1) % M = 1 % M)
    (hu_lt : (u : ℝ) + 1 < (cfPartQuotNat α K : ℝ))
    (hshift_a : (a : ℝ) = 0 ∨ ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < (a : ℝ) ∨
      (a : ℝ) < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2))
    (hshift_b : (b : ℝ) = 0 ∨ ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < (b : ℝ) ∨
      (b : ℝ) < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2)) :
    periodicBirkhoffSum
        (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
          ((b : ℝ) - (a : ℝ)))
        α (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) =
      (if (b : ℝ) ≠ 0 ∧ ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < (b : ℝ)
        then (1 : ℝ) else 0) -
        (if (a : ℝ) ≠ 0 ∧ ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < (a : ℝ)
          then (1 : ℝ) else 0) -
        ((b : ℝ) - (a : ℝ)) := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [Nat.add_sub_cancel] at hmod ⊢
  have hℓ_even : Even ℓ := by obtain ⟨t, ht⟩ := hK_odd; exact ⟨t, by omega⟩
  set m : ℕ := convDen α ℓ
  set aK : ℕ := cfPartQuotNat α (ℓ + 1)
  have haK_pos : (0 : ℝ) < (aK : ℝ) := Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
  have hη_lt1 : ∀ n ∈ Finset.Icc 1 m,
      (((n + u * m : ℕ) : ℝ) * cfApproxDist α ℓ) < 1 := fun n hn ↦ by
    have hhi := (single_block_perturbation_bounds hα (ℓ + 1) u (by omega)
      (by simpa only [Nat.add_sub_cancel] using hn)).2
    rw [Nat.add_sub_cancel] at hhi; exact hhi.trans ((div_lt_one haK_pos).mpr hu_lt)
  have heval_pt : ∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) < 1 → q.den ∣ M →
      ((q : ℝ) = 0 ∨ ((u : ℝ) + 1) / (aK : ℝ) < (q : ℝ) ∨
        (q : ℝ) < (u : ℝ) / ((aK : ℝ) + 2)) →
      (∑ n ∈ Finset.Icc 1 m,
        (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (q : ℝ) then (1 : ℝ) else 0)) =
        (m : ℝ) * (q : ℝ) +
          (if (q : ℝ) ≠ 0 ∧ ((u : ℝ) + 1) / (aK : ℝ) < (q : ℝ) then (1 : ℝ) else 0) -
          (q : ℝ) := by
    intro q hq0 hq1 hqM hshift
    rcases eq_or_ne (q : ℝ) 0 with hq_zero | hq_ne
    · simp only [hq_zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero, add_zero,
        sub_zero]
      exact Finset.sum_eq_zero fun n _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Int.fract_nonneg _))
    · let r : ℕ := q.num.toNat; let s : ℕ := q.den
      have hs : 1 ≤ s := q.pos; have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
      have hq_eq : (q : ℝ) = (r : ℝ) / (s : ℝ) := rat_cast_eq_nat_div hq0
      have hrs : r < s := by
        have hlt : (r : ℝ) / (s : ℝ) < 1 := by rwa [← hq_eq]
        exact_mod_cast (div_lt_one hsR).mp hlt
      have hm_mod_s : m % s = 1 % s := by
        have h1 := congrArg (· % s) hmod
        rwa [Nat.mod_mod_of_dvd _ hqM, Nat.mod_mod_of_dvd _ hqM] at h1
      have hrem : (r * m) % s = r := by
        rw [Nat.mul_mod, hm_mod_s, ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt hrs]
      have hgen := (sum_block_fract_lt_rat_general hα ℓ u hs hrs hη_lt1).1 hℓ_even
      rcases hshift.resolve_left hq_ne with hbelow | habove
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq_ne, hbelow⟩ h]
        have hres := hgen.1 fun n hn ↦ by
          rw [hrem, ← hq_eq]
          have hhi := (single_block_perturbation_bounds hα (ℓ + 1) u (by omega)
            (by simpa only [Nat.add_sub_cancel] using hn)).2
          rw [Nat.add_sub_cancel] at hhi; exact hhi.trans hbelow
        rwa [hrem, ← hq_eq] at hres
      · have hnot : ¬ ((u : ℝ) + 1) / (aK : ℝ) < (q : ℝ) := by
          linarith [div_add_two_le_add_one_div (u := u) haK_pos]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnot]
        have hres := hgen.2 fun n hn ↦ by
          rw [hrem, ← hq_eq]
          have hlo := (single_block_perturbation_bounds hα (ℓ + 1) u (by omega)
            (by simpa only [Nat.add_sub_cancel] using hn)).1
          rw [Nat.add_sub_cancel] at hlo; exact habove.trans hlo
        rw [hrem, ← hq_eq] at hres; linarith
  rw [(periodicBirkhoffSum_indicator_Ico_fract_sub_eq ha hab hb.le _ _ _).2]
  have hsplit : ∀ n ∈ Finset.Icc 1 m,
      (Set.Ico (a : ℝ) (b : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract ((n : ℝ) * α +
        ((u * m : ℕ) : ℝ) * α)) =
        (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (b : ℝ) then (1 : ℝ) else 0) -
          (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (a : ℝ) then (1 : ℝ) else 0) :=
    fun n _ ↦ by
      rw [show (n : ℝ) * α + ((u * m : ℕ) : ℝ) * α = ((n + u * m : ℕ) : ℝ) * α by push_cast; ring]
      exact indicator_Ico_eq_sub_ite hab
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
    heval_pt b (ha.trans hab) hb hbM hshift_b, heval_pt a ha (hab.trans_lt hb) haM hshift_a,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- Exact single-block evaluation for `x ↦ 1_{[a, b)}({x}) - (b - a)` when `Even K` and
`convDen α (K - 1) ≡ M - 1 (mod M)` with `a.den, b.den ∣ M` and `2 ≤ M`. -/
theorem periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_even_neg_one
    {α : ℝ} (hα : Irrational α) {a b : ℚ} (ha : (0 : ℝ) ≤ (a : ℝ)) (hab : (a : ℝ) ≤ (b : ℝ))
    (hb : (b : ℝ) < 1) {K u M : ℕ} (hK : 1 ≤ K) (hK_even : Even K)
    (hM : 2 ≤ M) (haM : a.den ∣ M) (hbM : b.den ∣ M)
    (hmod : convDen α (K - 1) % M = M - 1)
    (hu_lt : (u : ℝ) + 1 < (cfPartQuotNat α K : ℝ))
    (hshift_a : (a : ℝ) = 0 ∨ ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < (a : ℝ) ∨
      (a : ℝ) < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2))
    (hshift_b : (b : ℝ) = 0 ∨ ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < (b : ℝ) ∨
      (b : ℝ) < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2)) :
    periodicBirkhoffSum
        (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
          ((b : ℝ) - (a : ℝ)))
        α (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) =
      (if (b : ℝ) ≠ 0 ∧ (b : ℝ) < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2)
        then (1 : ℝ) else 0) -
        (if (a : ℝ) ≠ 0 ∧ (a : ℝ) < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2)
          then (1 : ℝ) else 0) -
        (if (b : ℝ) ≠ 0 then (1 : ℝ) else 0) + (if (a : ℝ) ≠ 0 then (1 : ℝ) else 0) +
        ((b : ℝ) - (a : ℝ)) := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [Nat.add_sub_cancel] at hmod ⊢
  have hℓ_odd : Odd ℓ := by obtain ⟨t, ht⟩ := hK_even; exact ⟨t - 1, by omega⟩
  set m : ℕ := convDen α ℓ
  set aK : ℕ := cfPartQuotNat α (ℓ + 1)
  have haK_pos : (0 : ℝ) < (aK : ℝ) := Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
  have hη_lt1 : ∀ n ∈ Finset.Icc 1 m,
      (((n + u * m : ℕ) : ℝ) * cfApproxDist α ℓ) < 1 := fun n hn ↦ by
    have hhi := (single_block_perturbation_bounds hα (ℓ + 1) u (by omega)
      (by simpa only [Nat.add_sub_cancel] using hn)).2
    rw [Nat.add_sub_cancel] at hhi; exact hhi.trans ((div_lt_one haK_pos).mpr hu_lt)
  have heval_pt : ∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) < 1 → q.den ∣ M →
      ((q : ℝ) = 0 ∨ ((u : ℝ) + 1) / (aK : ℝ) < (q : ℝ) ∨
        (q : ℝ) < (u : ℝ) / ((aK : ℝ) + 2)) →
      (∑ n ∈ Finset.Icc 1 m,
        (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (q : ℝ) then (1 : ℝ) else 0)) =
        (m : ℝ) * (q : ℝ) +
          (if (q : ℝ) ≠ 0 ∧ (q : ℝ) < (u : ℝ) / ((aK : ℝ) + 2) then (1 : ℝ) else 0) -
          (if (q : ℝ) ≠ 0 then (1 : ℝ) else 0) + (q : ℝ) := by
    intro q hq0 hq1 hqM hshift
    rcases eq_or_ne (q : ℝ) 0 with hq_zero | hq_ne
    · simp only [hq_zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero, add_zero,
        sub_zero]
      exact Finset.sum_eq_zero fun n _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Int.fract_nonneg _))
    · let r : ℕ := q.num.toNat; let s : ℕ := q.den
      have hs : 1 ≤ s := q.pos; have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
      have hq_eq : (q : ℝ) = (r : ℝ) / (s : ℝ) := rat_cast_eq_nat_div hq0
      have hrs : r < s := by
        have hlt : (r : ℝ) / (s : ℝ) < 1 := by rwa [← hq_eq]
        exact_mod_cast (div_lt_one hsR).mp hlt
      have hr_pos : 1 ≤ r := by
        by_contra hr0; have hr0' : r = 0 := by omega
        apply hq_ne; rw [hq_eq, hr0']; simp
      obtain ⟨k, hk⟩ := dvd_trans hqM (dvd_add_one_of_mod_pred hM hmod)
      have hrm_add : r * m + r = s * (r * k) := by
        calc r * m + r = r * (m + 1) := by ring
          _ = r * (s * k) := by rw [hk]
          _ = s * (r * k) := by ring
      have hpos_rk : 1 ≤ r * k := by
        by_contra h0
        have hrk0 : r * k = 0 := by omega
        rw [hrk0, mul_zero] at hrm_add
        omega
      have hrem : (r * m) % s = s - r := by
        have hrew : r * m = s * (r * k - 1) + (s - r) := by
          have : s * (r * k) = s * (r * k - 1) + s := by
            have h1 : r * k = (r * k - 1) + 1 := by omega
            conv_lhs => rw [h1, mul_add, mul_one]
          omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s - r < s)]
      have hrem_real : (((r * m) % s : ℕ) : ℝ) / (s : ℝ) = 1 - (q : ℝ) := by
        rw [hrem, hq_eq, Nat.cast_sub hrs.le]; field_simp [hsR.ne']
      have hgen := (sum_block_fract_lt_rat_general hα ℓ u hs hrs hη_lt1).2 hℓ_odd
      rcases hshift.resolve_left hq_ne with hbelow | habove
      · have hnot : ¬ (q : ℝ) < (u : ℝ) / ((aK : ℝ) + 2) := by
          linarith [div_add_two_le_add_one_div (u := u) haK_pos]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnot,
          ite_eq_left_iff.mpr fun h ↦ absurd hq_ne h]
        have hres := hgen.1 fun n hn ↦ by
          rw [hrem_real, sub_sub_cancel]
          have hhi := (single_block_perturbation_bounds hα (ℓ + 1) u (by omega)
            (by simpa only [Nat.add_sub_cancel] using hn)).2
          rw [Nat.add_sub_cancel] at hhi; exact hhi.trans hbelow
        rw [hrem_real, ← hq_eq] at hres; linarith
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq_ne, habove⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd hq_ne h]
        have hres := hgen.2 fun n hn ↦ by
          rw [hrem_real, sub_sub_cancel]
          have hlo := (single_block_perturbation_bounds hα (ℓ + 1) u (by omega)
            (by simpa only [Nat.add_sub_cancel] using hn)).1
          rw [Nat.add_sub_cancel] at hlo; exact habove.trans hlo
        rw [hrem_real, ← hq_eq] at hres; linarith
  rw [(periodicBirkhoffSum_indicator_Ico_fract_sub_eq ha hab hb.le _ _ _).2]
  have hsplit : ∀ n ∈ Finset.Icc 1 m,
      (Set.Ico (a : ℝ) (b : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract ((n : ℝ) * α +
        ((u * m : ℕ) : ℝ) * α)) =
        (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (b : ℝ) then (1 : ℝ) else 0) -
          (if Int.fract (((n + u * m : ℕ) : ℝ) * α) < (a : ℝ) then (1 : ℝ) else 0) :=
    fun n _ ↦ by
      rw [show (n : ℝ) * α + ((u * m : ℕ) : ℝ) * α = ((n + u * m : ℕ) : ℝ) * α by push_cast; ring]
      exact indicator_Ico_eq_sub_ite hab
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
    heval_pt b (ha.trans hab) hb hbM hshift_b, heval_pt a ha (hab.trans_lt hb) haM hshift_a,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- Decomposition of `periodicBirkhoffSum f α 0 (b * m)` into `b` consecutive blocks of length `m`
starting at phases `(u * m) * α` (`u = 0, ..., b - 1`). -/
lemma periodicBirkhoffSum_mul_eq_sum_blocks (f : ℝ → ℝ) (α : ℝ) (m b : ℕ) :
    periodicBirkhoffSum f α 0 (b * m) =
      ∑ u ∈ Finset.range b, periodicBirkhoffSum f α (((u * m : ℕ) : ℝ) * α) m := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, periodicBirkhoffSum_add, Finset.sum_range_succ, ih, zero_add]

end SingleBlock

end Papers.arxiv_2303_15992
