module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Renzi, Sonia Marfia, Giuseppe
   Tomassetti, Giuseppe Zurlo, "A discrete model for layered growth", arXiv:2309.14001 (v1),
   https://arxiv.org/abs/2309.14001. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2309_14001.Equilibrium
public import Papers.arxiv_2309_14001.Accretion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Problem: Examples and Protocol Comparisons

Formalizes the direct-problem examples and quantitative/qualitative comparisons between fast-glue
and slow-glue layered accretion protocols in Section 4 of the paper.

## Main declarations

* `Papers.«arxiv-2309.14001».weightInc`, `weightUnif`, `weightDec`: increasing, uniform, and
  decreasing block-weight distributions sharing the common total weight `n * (n + 1) / 2 * E`.
* `Papers.«arxiv-2309.14001».fastStress_weightInc`, `fastStress_weightUnif_strictMono`,
  `fastStress_weightUnif_second_diff`, `fastStress_weightDec_nonmonotone`: monotonicity,
  concavity, and non-monotonicity of fast-glue horizontal stresses for the three equal-weight
  protocols at zero pre-stress.
* `Papers.«arxiv-2309.14001».fastStress_weightUnif_eq_midpoint`: midpoint identity explaining the
  common intersection points of the three equal-weight fast-glue stress profiles.
* `Papers.«arxiv-2309.14001».fastStress_constPrestress_second_diff`,
  `fastStress_constPrestress_pencil`: concavity/convexity transition and common crossing point
  under uniform pre-stress `σ0x = c` on `weightInc E`.
* `Papers.«arxiv-2309.14001».fastGlue_postDepositionStress_eq`,
  `postDepositionStress_zero_uniformWeight`, `postDepositionStress_linear_uniformWeight`:
  general post-deposition top-block stress formula and uniform boundedness of pre- vs
  post-deposition stress differences for `b_i = E`.
* `Papers.«arxiv-2309.14001».fast_sub_slow_incomp`, `slowResidual_strictAnti`,
  `slowResidual_weightUnif`, `fast_sub_slow_residual_weightInc`,
  `slowResidual_weightDec_second_diff`, `fastResidual_weightDec_second_diff`: comparisons of
  stored incompatibilities and unloaded residual stresses between fast and slow glue protocols.

## Source correspondence

* Section 4 (`lines 527–545`): `weightInc`, `weightUnif`, `weightDec`, `totalWeight_weightInc`,
  `totalWeight_weightUnif`, `totalWeight_weightDec`.
* Section 4.1 (`Figure 6`): `fastGlueIncomp_weightInc`, `fastStress_weightInc`,
  `fastStress_step_diff`, `fastStress_weightUnif_step_diff`, `fastStress_weightUnif_strictMono`,
  `fastStress_weightUnif_second_diff`, `fastStress_weightDec_step_diff`,
  `fastStress_weightDec_nonmonotone`, `fastStress_weightUnif_eq_midpoint`,
  `fastStress_constPrestress_step_diff`, `fastStress_constPrestress_second_diff`,
  `fastPrestressProfile`, `fastStress_constPrestress_pencil`.
* Section 4.2 (`Figure 7`): `fastGlue_postDepositionStress_eq`,
  `postDepositionStress_zero_uniformWeight`, `postDepositionStress_linear_uniformWeight`.
* Section 4.3 (`Figures 8–9`): `fast_sub_slow_incomp`, `fast_sub_slow_incomp_weightInc`,
  `fast_sub_slow_incomp_const`, `fast_sub_slow_incomp_weightDec`, `slowResidual_step_diff`,
  `slowResidual_strictAnti`, `slowResidual_weightUnif`, `fast_sub_slow_residual`,
  `fast_sub_slow_residual_weightInc`, `slowResidual_weightDec_second_diff`,
  `fastResidual_weightDec_second_diff`.
-/

namespace Papers.arxiv_2309_14001

public section

/-! ### Equal-Total-Weight Loading Protocols -/

/-- Linearly increasing block weight `b_i = (i + 1) * E` (0-based `i`, i.e. `i * E` in 1-based
indexing, Section 4). -/
noncomputable def weightInc (E : ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) * E

@[simp]
lemma weightInc_apply (E : ℝ) (i : ℕ) :
    weightInc E i = ((i : ℝ) + 1) * E := by
  rw [weightInc]

/-- Uniform block weight `b_i = ((n + 1) / 2) * E` sharing total weight with `weightInc`
(Section 4). -/
noncomputable def weightUnif (n : ℕ) (E : ℝ) (_i : ℕ) : ℝ :=
  (((n : ℝ) + 1) / 2) * E

@[simp]
lemma weightUnif_apply (n : ℕ) (E : ℝ) (i : ℕ) :
    weightUnif n E i = (((n : ℝ) + 1) / 2) * E := by
  rw [weightUnif]

/-- Linearly decreasing block weight `b_i = (n - i) * E` (0-based `i`, i.e. `(n + 1 - i) * E` in
1-based indexing, Section 4). -/
noncomputable def weightDec (n : ℕ) (E : ℝ) (i : ℕ) : ℝ :=
  ((n : ℝ) - (i : ℝ)) * E

@[simp]
lemma weightDec_apply (n : ℕ) (E : ℝ) (i : ℕ) :
    weightDec n E i = ((n : ℝ) - (i : ℝ)) * E := by
  rw [weightDec]

/-- Pointwise midpoint relation between `weightInc`, `weightDec`, and `weightUnif`. -/
lemma weightUnif_eq_midpoint (n : ℕ) (E : ℝ) (i : ℕ) :
    weightUnif n E i = (weightInc E i + weightDec n E i) / 2 := by
  rw [weightUnif_apply, weightInc_apply, weightDec_apply]
  ring

/-- Total weight of the linearly increasing protocol (`Section 4`). -/
theorem totalWeight_weightInc (n : ℕ) (E : ℝ) :
    (∑ i : Fin n, weightInc E i.1) = (n : ℝ) * ((n : ℝ) + 1) / 2 * E := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, weightInc_apply]
    push_cast
    ring

/-- Total weight of the uniform protocol (`Section 4`). -/
theorem totalWeight_weightUnif (n : ℕ) (E : ℝ) :
    (∑ i : Fin n, weightUnif n E i.1) = (n : ℝ) * ((n : ℝ) + 1) / 2 * E := by
  simp only [weightUnif_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Total weight of the linearly decreasing protocol (`Section 4`). -/
theorem totalWeight_weightDec (n : ℕ) (E : ℝ) :
    (∑ i : Fin n, weightDec n E i.1) = (n : ℝ) * ((n : ℝ) + 1) / 2 * E := by
  have hmid : (∑ i : Fin n, weightInc E i.1) + ∑ i : Fin n, weightDec n E i.1 =
      2 * ∑ i : Fin n, weightUnif n E i.1 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm := weightUnif_eq_midpoint n E i.1
    linarith
  rw [totalWeight_weightInc, totalWeight_weightUnif] at hmid
  linarith

/-! ### Section 4.1: Fast Glue Stress Profiles -/

/-- Closed-form fast-glue incompatibility for `weightInc E` at zero pre-stress (`Section 4.1`). -/
theorem fastGlueIncomp_weightInc {E : ℝ} (hE : E ≠ 0) (ν : ℝ) (k : ℕ) :
    fastGlueIncomp E ν 0 (weightInc E) k = ν * (2 - ((k : ℝ) + 1)) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [fastGlueIncomp_apply, preStrainX_apply, preStrainX_apply, weightInc_apply, weightInc_apply]
  simp only [Pi.zero_apply, zero_add]
  push_cast
  field_simp [hE, hk1]
  ring

/-- For linearly increasing weights `b_i = (i + 1) * E` and zero pre-stress, the fast-glue
horizontal stress profile is exactly affine (`Section 4.1`, `Figure 6a`). -/
theorem fastStress_weightInc {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0) (ν : ℝ) (i : Fin n) :
    heavyStressX n E ν
        (fun k : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightInc E) k.1)
        (fun m : Fin n ↦ weightInc E m.1) i =
      (((i : ℝ) + 1) - ((n : ℝ) + 1) / 2) * (2 * ν * E) := by
  have h1 := heavy_uniform_stress_and_strain hn one_ne_zero 1 (2 * ν * E) 0 i
  have hst := h1.1
  simp only [one_mul, mul_zero, add_zero] at hst
  rw [← hst, heavyStressX_apply, heavyStressX_apply]
  have hsum1 : ∑ k ∈ Finset.range i,
      (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightInc E) k else 0) +
       ν * (if hkb : k < n then weightInc E k else 0)) =
      ∑ k ∈ Finset.range i,
        (1 * (if hk : k < n - 1 then 2 * ν * E else 0) +
         1 * (if hkb : k < n then (0 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : k < n - 1 := by omega
    simp only [dite_eq_left hk1, dite_eq_left (Nat.lt_of_lt_pred hk1),
      fastGlueIncomp_weightInc hE ν k, weightInc_apply]
    ring
  have hsum2 : ∑ k ∈ Finset.range (n - 1),
      ((n - 1 - k : ℕ) : ℝ) *
        (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightInc E) k else 0) +
         ν * (if hkb : k < n then weightInc E k else 0)) =
      ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (1 * (if hk : k < n - 1 then 2 * ν * E else 0) +
           1 * (if hkb : k < n then (0 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [dite_eq_left hk, dite_eq_left (Nat.lt_of_lt_pred hk),
      fastGlueIncomp_weightInc hE ν k, weightInc_apply]
    ring
  rw [hsum1, hsum2]

/-- Adjacent block horizontal stress difference for fast-glue accretion (`Section 4.1`). -/
theorem fastStress_step_diff (n : ℕ) (E ν : ℝ) (σ0x b : ℕ → ℝ) (k : ℕ) (hk : k + 1 < n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν σ0x b m.1)
        (fun m : Fin n ↦ b m.1) ⟨k + 1, hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν σ0x b m.1)
        (fun m : Fin n ↦ b m.1) ⟨k, Nat.lt_of_succ_lt hk⟩ =
      E * fastGlueIncomp E ν σ0x b k + ν * b k := by
  have hk1 : k < n - 1 := Nat.lt_sub_of_add_lt hk
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  rw [heavyStressX_apply, heavyStressX_apply]
  simp only [Finset.sum_range_succ, dite_eq_left hk1, dite_eq_left hk0]
  ring

/-- Step-to-step horizontal stress increment for `weightUnif n E` with zero pre-stress. -/
theorem fastStress_weightUnif_step_diff (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightUnif n E) m.1)
        (fun m : Fin n ↦ weightUnif n E m.1) ⟨k + 1, hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightUnif n E) m.1)
        (fun m : Fin n ↦ weightUnif n E m.1) ⟨k, Nat.lt_of_succ_lt hk⟩ =
      ν * E * ((n : ℝ) + 1) / (2 * ((k : ℝ) + 1)) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [fastStress_step_diff, fastGlueIncomp_apply, preStrainX_apply, preStrainX_apply,
    weightUnif_apply, weightUnif_apply]
  simp only [Pi.zero_apply, zero_add]
  field_simp [hE, hk1]
  ring

private lemma strictMono_of_step_pos {n : ℕ} {f : Fin n → ℝ}
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n), f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩) :
    StrictMono f := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a < b at hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hab
  induction d with
  | zero => exact hstep a hb
  | succ d ih =>
    have hlt1 : f ⟨a, ha⟩ < f ⟨a + (d + 1), by omega⟩ := ih (by omega)
    have hlt2 : f ⟨a + (d + 1), by omega⟩ < f ⟨a + (d + 1) + 1, hb⟩ :=
      hstep (a + (d + 1)) hb
    exact lt_trans hlt1 hlt2

private lemma strictAnti_of_step_neg {n : ℕ} {f : Fin n → ℝ}
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n), f ⟨k + 1, hk⟩ < f ⟨k, Nat.lt_of_succ_lt hk⟩) :
    StrictAnti f := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a < b at hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hab
  induction d with
  | zero => exact hstep a hb
  | succ d ih =>
    have hlt1 : f ⟨a + (d + 1), by omega⟩ < f ⟨a, ha⟩ := ih (by omega)
    have hlt2 : f ⟨a + (d + 1) + 1, hb⟩ < f ⟨a + (d + 1), by omega⟩ :=
      hstep (a + (d + 1)) hb
    exact lt_trans hlt2 hlt1

/-- For uniform weights `weightUnif n E` and zero pre-stress with `0 < ν * E`, the fast-glue
horizontal stress is strictly increasing from bottom to top (`Section 4.1`, `Figure 6a`). -/
theorem fastStress_weightUnif_strictMono (n : ℕ) {E : ℝ} (hE : E ≠ 0) {ν : ℝ}
    (hνE : 0 < ν * E) :
    StrictMono (heavyStressX n E ν
      (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightUnif n E) m.1)
      (fun m : Fin n ↦ weightUnif n E m.1)) := by
  refine strictMono_of_step_pos fun k hk ↦ ?_
  have hstep := fastStress_weightUnif_step_diff n hE ν k hk
  have hpos : 0 < ν * E * ((n : ℝ) + 1) / (2 * ((k : ℝ) + 1)) := by positivity
  linarith

/-- Second difference of the fast-glue horizontal stress for `weightUnif n E`: strictly negative
when `0 < ν * E` (`3 ≤ n`), proving strict discrete concavity and non-linearity
(`Section 4.1`). -/
theorem fastStress_weightUnif_second_diff (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (k : ℕ) (hk : k + 2 < n) :
    (heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightUnif n E) m.1)
        (fun m : Fin n ↦ weightUnif n E m.1) ⟨k + 2, hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightUnif n E) m.1)
        (fun m : Fin n ↦ weightUnif n E m.1) ⟨k + 1, Nat.lt_of_succ_lt hk⟩) -
    (heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightUnif n E) m.1)
        (fun m : Fin n ↦ weightUnif n E m.1) ⟨k + 1, Nat.lt_of_succ_lt hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightUnif n E) m.1)
        (fun m : Fin n ↦ weightUnif n E m.1) ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩) =
      -(ν * E * ((n : ℝ) + 1)) / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  rw [fastStress_weightUnif_step_diff n hE ν (k + 1) hk,
    fastStress_weightUnif_step_diff n hE ν k (Nat.lt_of_succ_lt hk)]
  push_cast
  field_simp [hk1, hk2]
  ring

/-- Step-to-step horizontal stress increment for `weightDec n E` with zero pre-stress. -/
theorem fastStress_weightDec_step_diff (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1)
        (fun m : Fin n ↦ weightDec n E m.1) ⟨k + 1, hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1)
        (fun m : Fin n ↦ weightDec n E m.1) ⟨k, Nat.lt_of_succ_lt hk⟩ =
      ν * E * (((n : ℝ) + 1) - 2 * ((k : ℝ) + 1)) / ((k : ℝ) + 1) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [fastStress_step_diff, fastGlueIncomp_apply, preStrainX_apply, preStrainX_apply,
    weightDec_apply, weightDec_apply]
  simp only [Pi.zero_apply, zero_add]
  push_cast
  field_simp [hE, hk1]
  ring

/-- For decreasing weights `weightDec n E` (`4 ≤ n`, `ν * E ≠ 0`) and zero pre-stress, the
fast-glue horizontal stress is non-monotonic: neither monotone nor antitone
(`Section 4.1`, `Figure 6a`). -/
theorem fastStress_weightDec_nonmonotone {n : ℕ} (hn : 4 ≤ n) {E : ℝ} (hE : E ≠ 0) {ν : ℝ}
    (hνE : ν * E ≠ 0) :
    ¬Monotone (heavyStressX n E ν
      (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1)
      (fun m : Fin n ↦ weightDec n E m.1)) ∧
    ¬Antitone (heavyStressX n E ν
      (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1)
      (fun m : Fin n ↦ weightDec n E m.1)) := by
  let σx := heavyStressX n E ν
    (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1)
    (fun m : Fin n ↦ weightDec n E m.1)
  have hbot := fastStress_weightDec_step_diff n hE ν 0 (by omega)
  have htop := fastStress_weightDec_step_diff n hE ν (n - 2) (by omega)
  have hbot_eq : σx ⟨1, by omega⟩ - σx ⟨0, by omega⟩ = ν * E * ((n : ℝ) - 1) := by
    have h0 := hbot
    simp only [Nat.cast_zero, zero_add, mul_one, div_one] at h0
    linarith
  have htop_eq : σx ⟨n - 1, by omega⟩ - σx ⟨n - 2, by omega⟩ =
      -ν * E * ((n : ℝ) - 3) / ((n : ℝ) - 1) := by
    have hidx : n - 2 + 1 = n - 1 := by omega
    have ht : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hidx
    rw [ht] at htop
    have hden : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    rw [hden] at htop
    change σx ⟨n - 1, by omega⟩ - σx ⟨n - 2, by omega⟩ = _
    rw [htop]
    field_simp [hn1]
    ring
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnum1 : 0 < (n : ℝ) - 1 := by linarith
  have hnum3 : 0 < (n : ℝ) - 3 := by linarith
  rcases lt_or_gt_of_ne hνE with hneg | hpos
  · constructor
    · intro hmono
      have hle : σx ⟨0, by omega⟩ ≤ σx ⟨1, by omega⟩ := hmono (Fin.mk_le_mk.mpr (by omega))
      have hbot_neg : σx ⟨1, by omega⟩ - σx ⟨0, by omega⟩ < 0 := by
        rw [hbot_eq]
        exact mul_neg_of_neg_of_pos hneg hnum1
      linarith
    · intro hanti
      have hle : σx ⟨n - 1, by omega⟩ ≤ σx ⟨n - 2, by omega⟩ :=
        hanti (Fin.mk_le_mk.mpr (by omega))
      have htop_pos : 0 < σx ⟨n - 1, by omega⟩ - σx ⟨n - 2, by omega⟩ := by
        rw [htop_eq]
        have hpos1 : 0 < -ν * E := by linarith
        exact div_pos (mul_pos hpos1 hnum3) hnum1
      linarith
  · constructor
    · intro hmono
      have hle : σx ⟨n - 2, by omega⟩ ≤ σx ⟨n - 1, by omega⟩ :=
        hmono (Fin.mk_le_mk.mpr (by omega))
      have htop_neg : σx ⟨n - 1, by omega⟩ - σx ⟨n - 2, by omega⟩ < 0 := by
        rw [htop_eq]
        have hneg1 : -ν * E < 0 := by linarith
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg1 hnum3) hnum1
      linarith
    · intro hanti
      have hle : σx ⟨1, by omega⟩ ≤ σx ⟨0, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
      have hbot_pos : 0 < σx ⟨1, by omega⟩ - σx ⟨0, by omega⟩ := by
        rw [hbot_eq]
        exact mul_pos hpos hnum1
      linarith

/-- Midpoint identity (`Section 4.1`, `Figure 6a`): for zero pre-stress, the fast-glue horizontal
stress under `weightUnif n E` is the pointwise average of the stresses under `weightInc E` and
`weightDec n E`; hence all three curves pass through every crossing of the increasing and
decreasing stress profiles. -/
theorem fastStress_weightUnif_eq_midpoint (n : ℕ) (E ν : ℝ) (i : Fin n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightUnif n E) m.1)
        (fun m : Fin n ↦ weightUnif n E m.1) i =
      (heavyStressX n E ν
          (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightInc E) m.1)
          (fun m : Fin n ↦ weightInc E m.1) i +
        heavyStressX n E ν
          (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1)
          (fun m : Fin n ↦ weightDec n E m.1) i) / 2 := by
  have hmid_incomp : ∀ k : ℕ,
      fastGlueIncomp E ν 0 (weightUnif n E) k =
        (fastGlueIncomp E ν 0 (weightInc E) k + fastGlueIncomp E ν 0 (weightDec n E) k) / 2 := by
    intro k
    rw [fastGlueIncomp_apply, fastGlueIncomp_apply, fastGlueIncomp_apply,
      preStrainX_apply, preStrainX_apply, preStrainX_apply,
      preStrainX_apply, preStrainX_apply, preStrainX_apply,
      weightUnif_apply, weightUnif_apply, weightInc_apply, weightInc_apply,
      weightDec_apply, weightDec_apply]
    simp only [Pi.zero_apply, zero_add]
    ring
  rw [heavyStressX_apply, heavyStressX_apply, heavyStressX_apply]
  have h1 : ∑ k ∈ Finset.range i,
      (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightUnif n E) k else 0) +
       ν * (if hkb : k < n then weightUnif n E k else 0)) =
      (∑ k ∈ Finset.range i,
        (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightInc E) k else 0) +
         ν * (if hkb : k < n then weightInc E k else 0)) +
       ∑ k ∈ Finset.range i,
        (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightDec n E) k else 0) +
         ν * (if hkb : k < n then weightDec n E k else 0))) / 2 := by
    apply eq_div_of_mul_eq two_ne_zero
    rw [mul_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [hmid_incomp k, weightUnif_eq_midpoint n E k]; ring
    · rw [hmid_incomp k]; ring
    · rw [weightUnif_eq_midpoint n E k]; ring
    · ring
  have h2 : ∑ k ∈ Finset.range (n - 1),
      ((n - 1 - k : ℕ) : ℝ) *
        (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightUnif n E) k else 0) +
         ν * (if hkb : k < n then weightUnif n E k else 0)) =
      (∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightInc E) k else 0) +
           ν * (if hkb : k < n then weightInc E k else 0)) +
       ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightDec n E) k else 0) +
           ν * (if hkb : k < n then weightDec n E k else 0))) / 2 := by
    apply eq_div_of_mul_eq two_ne_zero
    rw [mul_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [hmid_incomp k, weightUnif_eq_midpoint n E k]; ring
    · rw [hmid_incomp k]; ring
    · rw [weightUnif_eq_midpoint n E k]; ring
    · ring
  rw [h1, h2]
  ring

/-- Step-to-step horizontal stress increment on `weightInc E` under constant pre-stress
`σ0x _ = c` (`Section 4.1`, `Figure 6b`). -/
theorem fastStress_constPrestress_step_diff (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν c : ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) m.1)
        (fun m : Fin n ↦ weightInc E m.1) ⟨k + 1, hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) m.1)
        (fun m : Fin n ↦ weightInc E m.1) ⟨k, Nat.lt_of_succ_lt hk⟩ =
      2 * ν * E + c / ((k : ℝ) + 1) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [fastStress_step_diff, fastGlueIncomp_apply, preStrainX_apply, preStrainX_apply,
    weightInc_apply, weightInc_apply]
  push_cast
  field_simp [hE, hk1]
  ring

/-- Second difference of the fast-glue horizontal stress on `weightInc E` under constant
pre-stress `σ0x _ = c`: zero (affine) for `c = 0`, strictly negative (concave) for `0 < c`, and
strictly positive (convex) for `c < 0` (`Section 4.1`, `Figure 6b`). -/
theorem fastStress_constPrestress_second_diff (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν c : ℝ)
    (k : ℕ) (hk : k + 2 < n) :
    (heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) m.1)
        (fun m : Fin n ↦ weightInc E m.1) ⟨k + 2, hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) m.1)
        (fun m : Fin n ↦ weightInc E m.1) ⟨k + 1, Nat.lt_of_succ_lt hk⟩) -
    (heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) m.1)
        (fun m : Fin n ↦ weightInc E m.1) ⟨k + 1, Nat.lt_of_succ_lt hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) m.1)
        (fun m : Fin n ↦ weightInc E m.1) ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩) =
      -c / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  rw [fastStress_constPrestress_step_diff n hE ν c (k + 1) hk,
    fastStress_constPrestress_step_diff n hE ν c k (Nat.lt_of_succ_lt hk)]
  push_cast
  field_simp [hk1, hk2]
  ring

/-- Universal zero-sum, strictly increasing unit pre-stress response profile for `n` blocks
(`Section 4.1`, `Figure 6b`). -/
noncomputable def fastPrestressProfile (n : ℕ) (i : Fin n) : ℝ :=
  heavyStressX n 1 0 (fun k : Fin (n - 1) ↦ 1 / ((k.1 : ℝ) + 1)) 0 i

@[simp]
lemma fastPrestressProfile_apply (n : ℕ) (i : Fin n) :
    fastPrestressProfile n i =
      heavyStressX n 1 0 (fun k : Fin (n - 1) ↦ 1 / ((k.1 : ℝ) + 1)) 0 i := by
  rw [fastPrestressProfile]

/-- `fastPrestressProfile n` has zero horizontal resultant and is strictly increasing. -/
theorem fastPrestressProfile_zero_sum_and_strictMono {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, fastPrestressProfile n i) = 0 ∧ StrictMono (fastPrestressProfile n) := by
  refine ⟨?_, ?_⟩
  · have hsol := heavy_closed_form_solves hn one_ne_zero 0
      (fun k : Fin (n - 1) ↦ 1 / ((k.1 : ℝ) + 1)) 0
    have heq := hsol.2.2
    rw [isHeavyEquilibrium_def] at heq
    simp_rw [fastPrestressProfile_apply]
    exact heq.1
  · refine strictMono_of_step_pos fun k hk ↦ ?_
    have hk1 : k < n - 1 := Nat.lt_sub_of_add_lt hk
    rw [fastPrestressProfile_apply, fastPrestressProfile_apply,
      heavyStressX_apply, heavyStressX_apply]
    simp only [Finset.sum_range_succ, dite_eq_left hk1, Pi.zero_apply,
      one_mul, zero_mul, add_zero]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

/-- Pencil decomposition (`Section 4.1`, `Figure 6b`): on `weightInc E`, varying constant
pre-stress `σ0x _ = c` shifts the zero-prestress profile by `c * fastPrestressProfile n`, so
all profiles in the family intersect at the zero-crossings of `fastPrestressProfile n`. -/
theorem fastStress_constPrestress_pencil (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν c : ℝ) (i : Fin n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) m.1)
        (fun m : Fin n ↦ weightInc E m.1) i =
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightInc E) m.1)
        (fun m : Fin n ↦ weightInc E m.1) i +
      c * fastPrestressProfile n i := by
  have hdiff_incomp : ∀ k : ℕ,
      E * fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) k =
        E * fastGlueIncomp E ν 0 (weightInc E) k + c * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [fastGlueIncomp_apply, fastGlueIncomp_apply, preStrainX_apply, preStrainX_apply,
      preStrainX_apply, preStrainX_apply]
    simp only [Pi.zero_apply, zero_add]
    field_simp [hE, hk1]
    ring
  rw [fastPrestressProfile_apply, heavyStressX_apply, heavyStressX_apply, heavyStressX_apply]
  have h1 : ∑ k ∈ Finset.range i,
      (E * (if hk : k < n - 1 then fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) k else 0) +
       ν * (if hkb : k < n then weightInc E k else 0)) =
      ∑ k ∈ Finset.range i,
        (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightInc E) k else 0) +
         ν * (if hkb : k < n then weightInc E k else 0)) +
      c * ∑ k ∈ Finset.range i,
        (1 * (if hk : k < n - 1 then 1 / ((k : ℝ) + 1) else 0) +
         0 * (if hkb : k < n then (0 : Fin n → ℝ) ⟨k, hkb⟩ else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : k < n - 1 := by omega
    simp only [dite_eq_left hk1, dite_eq_left (Nat.lt_of_lt_pred hk1),
      one_mul, zero_mul, add_zero]
    rw [hdiff_incomp k]
    ring
  have h2 : ∑ k ∈ Finset.range (n - 1),
      ((n - 1 - k : ℕ) : ℝ) *
        (E * (if hk : k < n - 1 then fastGlueIncomp E ν (fun _ ↦ c) (weightInc E) k else 0) +
         ν * (if hkb : k < n then weightInc E k else 0)) =
      ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (E * (if hk : k < n - 1 then fastGlueIncomp E ν 0 (weightInc E) k else 0) +
           ν * (if hkb : k < n then weightInc E k else 0)) +
      c * ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (1 * (if hk : k < n - 1 then 1 / ((k : ℝ) + 1) else 0) +
           0 * (if hkb : k < n then (0 : Fin n → ℝ) ⟨k, hkb⟩ else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [dite_eq_left hk, dite_eq_left (Nat.lt_of_lt_pred hk), one_mul, zero_mul, add_zero]
    rw [hdiff_incomp k]
    ring
  rw [h1, h2]
  ring

/-! ### Section 4.2: Pre- vs Post-Deposition Top-Block Stress -/

/-- Closed-form post-deposition horizontal stress `σx^{m+1,m+1}` of the newly deposited top block
(0-based index `m` in an `(m + 1)`-block stack) under the fast-glue protocol (`Section 4.2`). -/
theorem fastGlue_postDepositionStress_eq (m : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (σ0x b : ℕ → ℝ) :
    heavyStressX (m + 1) E ν
        (fun k : Fin m ↦ fastGlueIncomp E ν σ0x b k.1)
        (fun i : Fin (m + 1) ↦ b i.1) ⟨m, Nat.lt_succ_self m⟩ =
      ((m : ℝ) / ((m : ℝ) + 1)) * (σ0x m + ν * b m) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [heavyStressX_top_eq]
  have hsum : ∑ r ∈ Finset.range m,
      ((r : ℝ) + 1) *
        (E * (if hr : r < m then fastGlueIncomp E ν σ0x b r else 0) +
         ν * (if hrb : r < m + 1 then b r else 0)) =
      (m : ℝ) * (σ0x m + ν * b m) := by
    have hcongr : ∑ r ∈ Finset.range m,
        ((r : ℝ) + 1) *
          (E * (if hr : r < m then fastGlueIncomp E ν σ0x b r else 0) +
           ν * (if hrb : r < m + 1 then b r else 0)) =
        ∑ r ∈ Finset.range m,
          (((r : ℝ) + 1) * (σ0x (r + 1) + ν * b (r + 1)) -
           (r : ℝ) * (σ0x r + ν * b r)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
      rw [dite_eq_left hr, dite_eq_left (Nat.lt_trans hr (Nat.lt_succ_self m)),
        fastGlueIncomp_apply, preStrainX_apply, preStrainX_apply]
      field_simp [hE, hr1]
      ring
    rw [hcongr]
    clear hcongr hm1
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hsum]
  ring

/-- Post-deposition top-block stress for uniform weight `b_i = E` and zero pre-stress
`σ0x = 0` (`Section 4.2`, `Figure 7a`): equals `(1 - 1 / (m + 1)) * ν * E`, bounded uniformly by
`|ν * E|`, and non-zero for every `1 ≤ m` (`2 ≤ j`) when `ν * E ≠ 0`. -/
theorem postDepositionStress_zero_uniformWeight (m : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ) :
    heavyStressX (m + 1) E ν
        (fun k : Fin m ↦ fastGlueIncomp E ν 0 (fun _ ↦ E) k.1)
        (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ =
      (1 - 1 / ((m : ℝ) + 1)) * ν * E ∧
    |heavyStressX (m + 1) E ν
        (fun k : Fin m ↦ fastGlueIncomp E ν 0 (fun _ ↦ E) k.1)
        (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ - 0| ≤ |ν * E| ∧
    (1 ≤ m → ν * E ≠ 0 →
      heavyStressX (m + 1) E ν
        (fun k : Fin m ↦ fastGlueIncomp E ν 0 (fun _ ↦ E) k.1)
        (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ ≠ 0) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hval : heavyStressX (m + 1) E ν
      (fun k : Fin m ↦ fastGlueIncomp E ν 0 (fun _ ↦ E) k.1)
      (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ =
      (1 - 1 / ((m : ℝ) + 1)) * ν * E := by
    rw [fastGlue_postDepositionStress_eq m hE ν 0 (fun _ ↦ E)]
    simp only [Pi.zero_apply, zero_add]
    field_simp [hm1]
    ring
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, sub_zero, mul_assoc, abs_mul]
    have habs : |1 - 1 / ((m : ℝ) + 1)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have : 1 / ((m : ℝ) + 1) ≤ 1 :=
          (div_le_one hm1_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
        linarith
      · have : 0 < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    calc
      |1 - 1 / ((m : ℝ) + 1)| * |ν * E| ≤ 1 * |ν * E| :=
        mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |ν * E| := one_mul _
  · intro hm hνE
    rw [hval, mul_assoc]
    refine mul_ne_zero ?_ hνE
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hlt : 1 / ((m : ℝ) + 1) < 1 := (div_lt_one hm1_pos).mpr (by linarith)
    linarith

/-- Post-deposition top-block stress for uniform weight `b_i = E` and linear pre-stress
`σ0x m = (m + 1) * E` (`Section 4.2`, `Figure 7b`): equals `(m + (1 - 1 / (m + 1)) * ν) * E`,
differing from pre-deposition stress by `(1 - (1 - 1 / (m + 1)) * ν) * E`, uniformly bounded
by `(1 + |ν|) * |E|`. -/
theorem postDepositionStress_linear_uniformWeight (m : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ) :
    heavyStressX (m + 1) E ν
        (fun k : Fin m ↦ fastGlueIncomp E ν (fun r ↦ ((r : ℝ) + 1) * E) (fun _ ↦ E) k.1)
        (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ =
      ((m : ℝ) + (1 - 1 / ((m : ℝ) + 1)) * ν) * E ∧
    ((m : ℝ) + 1) * E -
      heavyStressX (m + 1) E ν
        (fun k : Fin m ↦ fastGlueIncomp E ν (fun r ↦ ((r : ℝ) + 1) * E) (fun _ ↦ E) k.1)
        (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ =
      (1 - (1 - 1 / ((m : ℝ) + 1)) * ν) * E ∧
    |heavyStressX (m + 1) E ν
        (fun k : Fin m ↦ fastGlueIncomp E ν (fun r ↦ ((r : ℝ) + 1) * E) (fun _ ↦ E) k.1)
        (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ -
      ((m : ℝ) + 1) * E| ≤ (1 + |ν|) * |E| := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hval : heavyStressX (m + 1) E ν
      (fun k : Fin m ↦ fastGlueIncomp E ν (fun r ↦ ((r : ℝ) + 1) * E) (fun _ ↦ E) k.1)
      (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ =
      ((m : ℝ) + (1 - 1 / ((m : ℝ) + 1)) * ν) * E := by
    rw [fastGlue_postDepositionStress_eq m hE ν (fun r ↦ ((r : ℝ) + 1) * E) (fun _ ↦ E)]
    field_simp [hm1]
    ring
  have hdiff : ((m : ℝ) + 1) * E -
      heavyStressX (m + 1) E ν
        (fun k : Fin m ↦ fastGlueIncomp E ν (fun r ↦ ((r : ℝ) + 1) * E) (fun _ ↦ E) k.1)
        (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ =
      (1 - (1 - 1 / ((m : ℝ) + 1)) * ν) * E := by
    rw [hval]
    ring
  refine ⟨hval, hdiff, ?_⟩
  have hneg : heavyStressX (m + 1) E ν
      (fun k : Fin m ↦ fastGlueIncomp E ν (fun r ↦ ((r : ℝ) + 1) * E) (fun _ ↦ E) k.1)
      (fun _ : Fin (m + 1) ↦ E) ⟨m, Nat.lt_succ_self m⟩ - ((m : ℝ) + 1) * E =
      -(1 - (1 - 1 / ((m : ℝ) + 1)) * ν) * E := by
    linarith
  rw [hneg, abs_mul]
  have habs_fac : |1 - (1 - 1 / ((m : ℝ) + 1)) * ν| ≤ 1 + |ν| := by
    have habs_c : |1 - 1 / ((m : ℝ) + 1)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have : 1 / ((m : ℝ) + 1) ≤ 1 :=
          (div_le_one hm1_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
        linarith
      · have : 0 < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    calc
      |1 - (1 - 1 / ((m : ℝ) + 1)) * ν| ≤ |1| + |(1 - 1 / ((m : ℝ) + 1)) * ν| :=
        abs_sub _ _
      _ = 1 + |1 - 1 / ((m : ℝ) + 1)| * |ν| := by rw [abs_one, abs_mul]
      _ ≤ 1 + 1 * |ν| := by
        gcongr
      _ = 1 + |ν| := by ring
  have hneg_abs : |-(1 - (1 - 1 / ((m : ℝ) + 1)) * ν)| ≤ 1 + |ν| := by
    rw [abs_neg]
    exact habs_fac
  exact mul_le_mul_of_nonneg_right hneg_abs (abs_nonneg _)

/-! ### Section 4.3: Fast vs Slow Glue Incompatibility and Residual Stress Comparisons -/

/-- Difference between fast-glue (`σ0x = 0`) and slow-glue incompatibilities at interface `k`
(`Section 4.3`, `Figure 8`). -/
theorem fast_sub_slow_incomp {E : ℝ} (hE : E ≠ 0) (ν : ℝ) (b : ℕ → ℝ) (k : ℕ) :
    fastGlueIncomp E ν 0 b k - slowGlueIncomp E ν b k =
      (ν / E) * (b (k + 1) - ((k : ℝ) / ((k : ℝ) + 1)) * b k) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [fastGlueIncomp_apply, slowGlueIncomp_apply, preStrainX_apply, preStrainX_apply]
  simp only [Pi.zero_apply, zero_add]
  field_simp [hE, hk1]
  ring

/-- For linearly increasing weights `weightInc E`, the fast-minus-slow incompatibility difference
is constant `2 * ν` across all layers (`Section 4.3`, `Figure 8` left). -/
theorem fast_sub_slow_incomp_weightInc {E : ℝ} (hE : E ≠ 0) (ν : ℝ) (k : ℕ) :
    fastGlueIncomp E ν 0 (weightInc E) k - slowGlueIncomp E ν (weightInc E) k = 2 * ν := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [fast_sub_slow_incomp hE ν (weightInc E) k, weightInc_apply, weightInc_apply]
  push_cast
  field_simp [hE, hk1]
  ring

/-- For uniform weights `fun _ ↦ b₀`, the fast-minus-slow incompatibility difference decays as
`(ν * b₀ / E) / (k + 1)` (`Section 4.3`, `Figure 8` middle). -/
theorem fast_sub_slow_incomp_const {E : ℝ} (hE : E ≠ 0) (ν b₀ : ℝ) (k : ℕ) :
    fastGlueIncomp E ν 0 (fun _ ↦ b₀) k - slowGlueIncomp E ν (fun _ ↦ b₀) k =
      (ν * b₀ / E) / ((k : ℝ) + 1) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [fast_sub_slow_incomp hE ν (fun _ ↦ b₀) k]
  field_simp [hE, hk1]
  ring

/-- For decreasing weights `weightDec n E`, the fast-minus-slow incompatibility difference equals
`ν * ((n + 1) - 2 * (k + 1)) / (k + 1)` (`Section 4.3`, `Figure 8` right). -/
theorem fast_sub_slow_incomp_weightDec (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ) (k : ℕ) :
    fastGlueIncomp E ν 0 (weightDec n E) k - slowGlueIncomp E ν (weightDec n E) k =
      ν * (((n : ℝ) + 1) - 2 * ((k : ℝ) + 1)) / ((k : ℝ) + 1) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [fast_sub_slow_incomp hE ν (weightDec n E) k, weightDec_apply, weightDec_apply]
  push_cast
  field_simp [hE, hk1]
  ring

/-- Step-to-step difference of the unloaded slow-glue residual stress (`Section 4.3`). -/
theorem slowResidual_step_diff (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ) (b : ℕ → ℝ)
    (k : ℕ) (hk : k + 1 < n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν b m.1) 0 ⟨k + 1, hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν b m.1) 0 ⟨k, Nat.lt_of_succ_lt hk⟩ =
      -ν * b k := by
  have hk1 : k < n - 1 := Nat.lt_sub_of_add_lt hk
  rw [slowGlue_unloaded_residual n hE ν b, slowGlue_unloaded_residual n hE ν b]
  simp only [Finset.sum_range_succ, dite_eq_left hk1]
  ring

/-- When `0 < ν` and the lower `n - 1` block weights are strictly positive (`b k > 0`), the
unloaded slow-glue residual stress is strictly decreasing (`StrictAnti`) from bottom to top
(`Section 4.3`, `Figure 9`). -/
theorem slowResidual_strictAnti (n : ℕ) {E : ℝ} (hE : E ≠ 0) {ν : ℝ} (hν : 0 < ν)
    (b : ℕ → ℝ) (hb : ∀ k : ℕ, k < n - 1 → 0 < b k) :
    StrictAnti (heavyStressX n E ν
      (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν b m.1) 0) := by
  refine strictAnti_of_step_neg fun k hk ↦ ?_
  have hstep := slowResidual_step_diff n hE ν b k hk
  have hbpos : 0 < b k := hb k (Nat.lt_sub_of_add_lt hk)
  have hneg : -ν * b k < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hν) hbpos
  linarith

/-- For uniform weights `weightUnif n E`, the unloaded slow-glue residual stress is affine
(`Section 4.3`, `Figure 9` middle). -/
theorem slowResidual_weightUnif {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (i : Fin n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν (weightUnif n E) m.1) 0 i =
      (((n : ℝ) + 1) / 2 - ((i : ℝ) + 1)) * ν * (((n : ℝ) + 1) / 2) * E := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [slowGlue_unloaded_residual n hE ν (weightUnif n E) i]
  have h1 : (∑ k ∈ Finset.range i, if _hk : k < n - 1 then weightUnif n E k else 0) =
      (i : ℝ) * (((n : ℝ) + 1) / 2) * E := by
    have hcongr : (∑ k ∈ Finset.range i, if _hk : k < n - 1 then weightUnif n E k else 0) =
        ∑ _k ∈ Finset.range i, (((n : ℝ) + 1) / 2) * E := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [dite_eq_left (by omega), weightUnif_apply]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have h2 : ∑ k ∈ Finset.range (n - 1),
      ((n - 1 - k : ℕ) : ℝ) * weightUnif n E k =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (((n : ℝ) + 1) / 2) * E := by
    have hswap := sum_range_sum_range_eq n (fun _ ↦ (((n : ℝ) + 1) / 2) * E)
    have hcongr : ∑ k ∈ Finset.range (n - 1), ((n - 1 - k : ℕ) : ℝ) * weightUnif n E k =
        ∑ k ∈ Finset.range (n - 1), ((n - 1 - k : ℕ) : ℝ) * ((((n : ℝ) + 1) / 2) * E) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [weightUnif_apply]
    rw [hcongr, ← hswap]
    have hinner : ∑ a ∈ Finset.range n, ∑ _k ∈ Finset.range a, (((n : ℝ) + 1) / 2) * E =
        (∑ a ∈ Finset.range n, (a : ℝ)) * ((((n : ℝ) + 1) / 2) * E) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_id : ∀ m : ℕ,
        (2 : ℝ) * ∑ a ∈ Finset.range m, (a : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        linarith
    rw [hinner, show ∑ a ∈ Finset.range n, (a : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 by
      linarith [hsum_id n]]
    ring
  rw [h1, h2]
  field_simp [hnR]
  ring

private lemma weightlessStressX_eq_heavyStressX_zero (n : ℕ) (E ν : ℝ)
    (δ : Fin (n - 1) → ℝ) (i : Fin n) :
    weightlessStressX n E δ i = heavyStressX n E ν δ 0 i := by
  rw [weightlessStressX_apply, heavyStressX_apply, sum_range_sum_range_eq]
  have h1 : E * ∑ k ∈ Finset.range i, (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) =
      ∑ k ∈ Finset.range i,
        (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
         ν * (if hkb : k < n then (0 : Fin n → ℝ) ⟨k, hkb⟩ else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have h2 : E * ((1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0)) =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
           ν * (if hkb : k < n then (0 : Fin n → ℝ) ⟨k, hkb⟩ else 0)) := by
    rw [← mul_assoc, mul_comm E (1 / (n : ℝ)), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp only [Pi.zero_apply, mul_zero, add_zero] <;> ring
  rw [mul_sub, h1, h2]

/-- General residual-stress difference between fast-glue and slow-glue protocols: since the
loaded slow-glue horizontal stress vanishes identically, `fastResidual - slowResidual` equals
the loaded fast-glue horizontal stress (`Section 4.3`). -/
theorem fast_sub_slow_residual (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (σ0x b : ℕ → ℝ) (i : Fin n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν σ0x b m.1) 0 i -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν b m.1) 0 i =
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν σ0x b m.1)
        (fun m : Fin n ↦ b m.1) i := by
  have hsup_fast := heavy_superposition n E ν
    (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν σ0x b m.1) (fun m : Fin n ↦ b m.1) i
  have hsup_slow := heavy_superposition n E ν
    (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν b m.1) (fun m : Fin n ↦ b m.1) i
  rw [weightlessStressX_eq_heavyStressX_zero n E ν] at hsup_fast hsup_slow
  have hzero : heavyStressX n E ν
      (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν b m.1) (fun m : Fin n ↦ b m.1) i = 0 := by
    refine (heavy_horizontal_stress_eq_zero_iff n hE ν _ _).mpr ?_ i
    intro k
    rw [slowGlueIncomp_apply]
  linarith

/-- For linearly increasing weights `weightInc E` and zero pre-stress, the fast-minus-slow
unloaded residual stress difference is affine (`Section 4.3`, `Figure 9` left). -/
theorem fast_sub_slow_residual_weightInc {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (i : Fin n) :
    heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightInc E) m.1) 0 i -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν (weightInc E) m.1) 0 i =
      (((i : ℝ) + 1) - ((n : ℝ) + 1) / 2) * (2 * ν * E) := by
  rw [fast_sub_slow_residual n hE ν 0 (weightInc E) i, fastStress_weightInc hn hE ν i]

/-- Second difference of the unloaded slow-glue residual stress for `weightDec n E`: identically
equal to `ν * E`, hence strictly convex (`> 0`) whenever `0 < ν * E` (`Section 4.3`, `Figure 9`
right). -/
theorem slowResidual_weightDec_second_diff (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (k : ℕ) (hk : k + 2 < n) :
    (heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν (weightDec n E) m.1) 0 ⟨k + 2, hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν (weightDec n E) m.1) 0
          ⟨k + 1, Nat.lt_of_succ_lt hk⟩) -
    (heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν (weightDec n E) m.1) 0
          ⟨k + 1, Nat.lt_of_succ_lt hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ slowGlueIncomp E ν (weightDec n E) m.1) 0
          ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩) =
      ν * E := by
  rw [slowResidual_step_diff n hE ν (weightDec n E) (k + 1) hk,
    slowResidual_step_diff n hE ν (weightDec n E) k (Nat.lt_of_succ_lt hk),
    weightDec_apply, weightDec_apply]
  push_cast
  ring

/-- Second difference of the unloaded fast-glue residual stress for `weightDec n E` (`σ0x = 0`):
equals `ν * E * (1 - (n + 1) / ((k + 1) * (k + 2)))`, which is negative at `k = 0` when `2 ≤ n`
and `0 < ν * E`, and becomes positive once `(k + 1) * (k + 2) > n + 1` (`Section 4.3`, `Figure 9`
right). -/
theorem fastResidual_weightDec_second_diff (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (k : ℕ) (hk : k + 2 < n) :
    (heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1) 0 ⟨k + 2, hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1) 0
          ⟨k + 1, Nat.lt_of_succ_lt hk⟩) -
    (heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1) 0
          ⟨k + 1, Nat.lt_of_succ_lt hk⟩ -
      heavyStressX n E ν
        (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1) 0
          ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩) =
      ν * E * (1 - ((n : ℝ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hstep : ∀ (r : ℕ) (hr : r + 1 < n),
      heavyStressX n E ν
          (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1) 0 ⟨r + 1, hr⟩ -
        heavyStressX n E ν
          (fun m : Fin (n - 1) ↦ fastGlueIncomp E ν 0 (weightDec n E) m.1) 0
            ⟨r, Nat.lt_of_succ_lt hr⟩ =
        E * fastGlueIncomp E ν 0 (weightDec n E) r := by
    intro r hr
    have hr1 : r < n - 1 := Nat.lt_sub_of_add_lt hr
    have hr0 : r < n := Nat.lt_of_succ_lt hr
    rw [heavyStressX_apply, heavyStressX_apply]
    simp only [Finset.sum_range_succ, dite_eq_left hr1, dite_eq_left hr0, Pi.zero_apply,
      mul_zero, add_zero]
    ring
  rw [hstep (k + 1) hk, hstep k (Nat.lt_of_succ_lt hk)]
  simp only [fastGlueIncomp_apply, preStrainX_apply, weightDec_apply, Pi.zero_apply, zero_add]
  push_cast
  field_simp [hE, hk1, hk2]
  ring

end

end Papers.arxiv_2309_14001
