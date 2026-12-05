module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2305_19338.ApproxMeasure
public import Papers.arxiv_2305_19338.Functionals

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2305_19338.Minimization

/-!
# Two-Point Reduction and Three-Type Classification of Minimizers

This module proves that for `k ≥ 3`, `F_{k,m}` attains its minimum on `M_φ` at a measure
supported on at most two points, formalizes Lemma `\ref{measuretypes}` of `arXiv:2305.19338v1`
(Section 3, lines 549–614) under standard Lean axioms, and deduces the three-type reduction
used in Sections 4–6.

## Main declarations

* `Papers.arxiv_2305_19338.twoPointProb_swap`: symmetry
  `(1 - p) δ_a + p δ_b = p δ_b + (1 - p) δ_a`.
* `Papers.arxiv_2305_19338.exists_twoPointProb_le_finCombProb`: every finite-support measure in
  `M_φ` bounds a two-point measure in `M_φ` from above under `F_{k,m}` when `k ≥ 3`.
* `Papers.arxiv_2305_19338.exists_isMinOn_M_phi`: existence of a global minimizer on `M_φ`.
* `Papers.arxiv_2305_19338.exists_twoPointProb_isMinOn_F_km`: existence of an at-most-two-point
  minimizer of `F_{k,m}` on `M_φ` for `k ≥ 3`.
* `Papers.arxiv_2305_19338.measuretypes`, `measuretypes_symm`: Lemma `\ref{measuretypes}` — any
  two-point minimizer of `F_{k,m}` on `M_φ` with `φ < 1 / 2` and `k ≥ 3` has `0` or `1` in its
  support.
* `Papers.arxiv_2305_19338.twoPointProb_min_dichotomy`: classification of a minimizer into
  Type I (`δ_φ`), Type II (`(1 - φ/x) δ_0 + (φ/x) δ_x`), or Type III
  (`((1 - φ)/(1 - x)) δ_x + ((φ - x)/(1 - x)) δ_1`).
* `Papers.arxiv_2305_19338.forall_F_km_pos_of_three_types`: positivity of `F_{k,m}` on all
  `μ ∈ M_φ` from positivity on Types I, II, and III.

## Source correspondence

* Section 3 (`arXiv:2305.19338v1`, lines 549–551): `exists_twoPointProb_isMinOn_F_km`.
* Section 3 (`arXiv:2305.19338v1`, lines 550–608): `measuretypes`, `measuretypes_symm`.
* Section 3 (`arXiv:2305.19338v1`, lines 609–615): `twoPointProb_min_dichotomy`,
  `forall_F_km_pos_of_three_types`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

open MeasureTheory Filter Function
open scoped ENNReal NNReal Topology

section TwoPointUtilities

/-- Swapping the two atoms of `twoPointProb a b p` replaces `p` with `1 - p`. -/
theorem twoPointProb_swap (a b p : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    twoPointProb a b p ha hb hp =
      twoPointProb b a (1 - p) hb ha
        ⟨sub_nonneg.mpr (Set.mem_Icc.mp hp).2, sub_le_self _ (Set.mem_Icc.mp hp).1⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hp' : 1 - p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Set.mem_Icc.mp hp).2, sub_le_self _ (Set.mem_Icc.mp hp).1⟩
  rw [toMeasure_twoPointProb a b p ha hb hp, toMeasure_twoPointProb b a (1 - p) hb ha hp',
    sub_sub_cancel, add_comm]

/-- Type III parameterization identity:
`((1 - φ)/(1 - x)) δ_x + ((φ - x)/(1 - x)) δ_1 =
  ((φ - x)/(1 - x)) δ_1 + ((1 - φ)/(1 - x)) δ_x`. -/
theorem twoPointProb_typeIII_eq {φ x : ℝ} (hx0 : 0 ≤ x) (hxφ : x ≤ φ) (hφ1 : φ < 1) :
    twoPointProb x 1 ((φ - x) / (1 - x)) ⟨hx0, hxφ.trans hφ1.le⟩ ⟨zero_le_one, le_rfl⟩
        ⟨div_nonneg (sub_nonneg.mpr hxφ) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩ =
      twoPointProb 1 x ((1 - φ) / (1 - x)) ⟨zero_le_one, le_rfl⟩ ⟨hx0, hxφ.trans hφ1.le⟩
        ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  have h1x : 1 - x ≠ 0 := by linarith
  have hsub1 : 1 - (φ - x) / (1 - x) = (1 - φ) / (1 - x) := by field_simp [h1x]; ring
  have hsub2 : 1 - (1 - φ) / (1 - x) = (φ - x) / (1 - x) := by field_simp [h1x]; ring
  have hp1 : (φ - x) / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hxφ) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hp2 : (1 - φ) / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hxφ.trans hφ1.le⟩
  rw [toMeasure_twoPointProb x 1 ((φ - x) / (1 - x)) hx_mem ⟨zero_le_one, le_rfl⟩ hp1,
    toMeasure_twoPointProb 1 x ((1 - φ) / (1 - x)) ⟨zero_le_one, le_rfl⟩ hx_mem hp2,
    hsub1, hsub2, add_comm]

private lemma finCombProb_pair {x y : Set.Icc (0 : ℝ) 1} (hxy : x ≠ y)
    {w : Set.Icc (0 : ℝ) 1 → ℝ} (hw0 : ∀ u ∈ ({x, y} : Finset (Set.Icc (0 : ℝ) 1)), 0 ≤ w u)
    (hw1 : ∑ u ∈ ({x, y} : Finset (Set.Icc (0 : ℝ) 1)), w u = 1) :
    finCombProb {x, y} w hw0 hw1 =
      twoPointProb (x : ℝ) (y : ℝ) (w y) x.2 y.2
        ⟨hw0 y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)), by
          have hpair : w x + w y = 1 := by simpa [Finset.sum_pair hxy] using hw1
          linarith [hw0 x (Finset.mem_insert_self x {y})]⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hpair : w x + w y = 1 := by simpa [Finset.sum_pair hxy] using hw1
  have hwy : w y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hw0 y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)),
      by linarith [hw0 x (Finset.mem_insert_self x {y})]⟩
  have hsub : 1 - w y = w x := by linarith
  rw [toMeasure_finCombProb, finCombMeasure_def, Finset.sum_pair hxy,
    toMeasure_twoPointProb (x : ℝ) (y : ℝ) (w y) x.2 y.2 hwy, hsub]

private lemma sum_eq_of_mem_single {α β : Type*} [AddCommMonoid β]
    {s : Finset α} {a : α} (ha : a ∈ s) (f : α → β) (hf : ∀ x ∈ s, x ≠ a → f x = 0) :
    ∑ x ∈ s, f x = f a := by
  classical
  rw [← Finset.add_sum_erase s f ha,
    Finset.sum_eq_zero fun x hx ↦ hf x (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1,
    add_zero]

private lemma sum_eq_of_mem_two {α β : Type*} [AddCommMonoid β]
    {s : Finset α} {a c : α} (ha : a ∈ s) (hc : c ∈ s) (hac : a ≠ c) (f : α → β)
    (hf : ∀ x ∈ s, x ≠ a → x ≠ c → f x = 0) :
    ∑ x ∈ s, f x = f a + f c := by
  classical
  have hc_er : c ∈ s.erase a := Finset.mem_erase.mpr ⟨hac.symm, hc⟩
  rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hc_er,
    Finset.sum_eq_zero fun x hx ↦ hf x
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1,
    add_zero]

private lemma convexComb_finCombProb {s : Finset (Set.Icc (0 : ℝ) 1)}
    {w w₁ w₂ : Set.Icc (0 : ℝ) 1 → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (hw10 : ∀ x ∈ s, 0 ≤ w₁ x) (hw11 : ∑ x ∈ s, w₁ x = 1)
    (hw20 : ∀ x ∈ s, 0 ≤ w₂ x) (hw21 : ∑ x ∈ s, w₂ x = 1)
    (hcomb : ∀ x ∈ s, t * w₁ x + (1 - t) * w₂ x = w x) :
    ProbabilityMeasure.convexComb (a := ENNReal.ofReal t) (b := ENNReal.ofReal (1 - t))
        (by rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)]; simp)
        (finCombProb s w₁ hw10 hw11) (finCombProb s w₂ hw20 hw21) =
      finCombProb s w hw0 hw1 := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_convexComb, toMeasure_finCombProb, toMeasure_finCombProb,
    toMeasure_finCombProb, finCombMeasure_def, finCombMeasure_def, finCombMeasure_def,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [smul_smul, smul_smul, ← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul h1t,
    ← add_smul, ← ENNReal.ofReal_add (mul_nonneg ht0 (hw10 x hx))
      (mul_nonneg h1t (hw20 x hx)), hcomb x hx]

private lemma finCombProb_erase_zero {s : Finset (Set.Icc (0 : ℝ) 1)} {x₀ : Set.Icc (0 : ℝ) 1}
    (hx₀ : x₀ ∈ s) {w : Set.Icc (0 : ℝ) 1 → ℝ} (hwx₀ : w x₀ = 0)
    (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1) :
    let s' := s.erase x₀
    ∃ (hw0' : ∀ x ∈ s', 0 ≤ w x) (hw1' : ∑ x ∈ s', w x = 1),
      finCombProb s' w hw0' hw1' = finCombProb s w hw0 hw1 := by
  intro s'
  have hw0' : ∀ x ∈ s', 0 ≤ w x := fun x hx ↦ hw0 x (Finset.mem_of_mem_erase hx)
  have hw1' : ∑ x ∈ s', w x = 1 := by
    have hadd := Finset.add_sum_erase s w hx₀
    rw [hwx₀, zero_add] at hadd
    exact hadd.trans hw1
  refine ⟨hw0', hw1', ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_finCombProb, toMeasure_finCombProb]
  exact finCombMeasure_subset (Finset.erase_subset x₀ s) fun x hx hxns ↦ by
    have hxeq : x = x₀ := by by_contra hne; exact hxns (Finset.mem_erase.mpr ⟨hne, hx⟩)
    rw [hxeq, hwx₀]

private lemma conc_branch {k m : ℕ} (hk : 3 ≤ k) {φ t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {μ μ₁ μ₂ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)}
    (hμ₁ : μ₁ ∈ M_phi φ) (hμ₂ : μ₂ ∈ M_phi φ)
    (hcomb : ProbabilityMeasure.convexComb (a := ENNReal.ofReal t) (b := ENNReal.ofReal (1 - t))
      (by rw [← ENNReal.ofReal_add ht0.le (sub_nonneg.mpr ht1.le)]; simp) μ₁ μ₂ = μ) :
    F_km k m μ₁ ≤ F_km k m μ ∨ F_km k m μ₂ ≤ F_km k m μ := by
  have hconc := concavity_real k m hk ht0.le ht1.le hμ₁ hμ₂
  rw [hcomb] at hconc
  by_cases h1 : F_km k m μ₁ ≤ F_km k m μ
  · exact Or.inl h1
  · right
    push Not at h1
    by_contra h2
    push Not at h2
    have hbad : F_km k m μ < t * F_km k m μ₁ + (1 - t) * F_km k m μ₂ := by nlinarith
    linarith

private lemma exists_twoPointProb_le_finCombProb_aux (k m : ℕ) (hk : 3 ≤ k) (φ : ℝ)
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (n : ℕ) (s : Finset (Set.Icc (0 : ℝ) 1)), s.card ≤ n →
      ∀ (w : Set.Icc (0 : ℝ) 1 → ℝ) (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1),
        ∑ x ∈ s, w x * (x : ℝ) = φ →
        ∃ a b p : ℝ, ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, ∃ hb : b ∈ Set.Icc (0 : ℝ) 1,
          ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, (1 - p) * a + p * b = φ ∧
          F_km k m (twoPointProb a b p ha hb hp) ≤ F_km k m (finCombProb s w hw0 hw1) := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs w hw0 hw1 hmean
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs), Finset.sum_empty] at hw1
    linarith
  | succ n ih =>
    intro s hs w hw0 hw1 hmean
    by_cases hle : s.card ≤ n
    · exact ih s hle w hw0 hw1 hmean
    have hcard : s.card = n + 1 := by omega
    by_cases hc1 : s.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
      have hwx : w x = 1 := by simpa using hw1
      have hxφ : (x : ℝ) = φ := by simpa [hwx] using hmean
      have hdir : finCombProb {x} w hw0 hw1 =
          twoPointProb φ φ 0 hφ hφ ⟨le_rfl, zero_le_one⟩ := by
        rw [twoPointProb_zero]
        apply ProbabilityMeasure.toMeasure_injective
        rw [toMeasure_finCombProb, finCombMeasure_def, Finset.sum_singleton, hwx,
          ENNReal.ofReal_one, one_smul, toMeasure_diracProb,
          show x = ⟨φ, hφ⟩ from Subtype.ext hxφ]
      refine ⟨φ, φ, 0, hφ, hφ, ⟨le_rfl, zero_le_one⟩, by ring, ?_⟩
      rw [hdir]
    by_cases hc2 : s.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      have hpair : w x + w y = 1 := by simpa [Finset.sum_pair hxy] using hw1
      have hmean_pair : w x * (x : ℝ) + w y * (y : ℝ) = φ := by
        simpa [Finset.sum_pair hxy] using hmean
      have hwy0 : 0 ≤ w y := hw0 y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hwy1 : w y ≤ 1 := by linarith [hw0 x (Finset.mem_insert_self x {y})]
      have hmean2 : (1 - w y) * (x : ℝ) + w y * (y : ℝ) = φ := by
        rw [show 1 - w y = w x by linarith]; exact hmean_pair
      refine ⟨(x : ℝ), (y : ℝ), w y, x.2, y.2, ⟨hwy0, hwy1⟩, hmean2, ?_⟩
      rw [finCombProb_pair hxy hw0 hw1]
    have hcard3 : 3 ≤ s.card := by
      have : s.card ≠ 0 := fun hz ↦ by
        rw [Finset.card_eq_zero.mp hz, Finset.sum_empty] at hw1; linarith
      omega
    by_cases hzero : ∃ x₀ ∈ s, w x₀ = 0
    · obtain ⟨x₀, hx₀, hwx₀⟩ := hzero
      obtain ⟨hw0', hw1', heq⟩ := finCombProb_erase_zero hx₀ hwx₀ hw0 hw1
      have hmean' : ∑ x ∈ s.erase x₀, w x * (x : ℝ) = φ := by
        have hadd := Finset.add_sum_erase s (fun x ↦ w x * (x : ℝ)) hx₀
        rw [hwx₀, zero_mul, zero_add] at hadd; exact hadd.trans hmean
      obtain ⟨a, b, p, ha, hb, hp, hm, hleF⟩ :=
        ih (s.erase x₀) (by rw [Finset.card_erase_of_mem hx₀]; omega) w hw0' hw1' hmean'
      exact ⟨a, b, p, ha, hb, hp, hm, heq ▸ hleF⟩
    have hwpos : ∀ x ∈ s, 0 < w x := fun x hx ↦
      lt_of_le_of_ne (hw0 x hx) fun heq ↦ hzero ⟨x, hx, heq.symm⟩
    by_cases hphi : ∃ x₀ ∈ s, (x₀ : ℝ) = φ
    · obtain ⟨x₀, hx₀, hx₀_eq⟩ := hphi
      let s' := s.erase x₀
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hx₀]; omega : 0 < s'.card)
      let t : ℝ := w x₀
      have ht0 : 0 < t := hwpos x₀ hx₀
      have hsum_er : t + ∑ x ∈ s', w x = 1 := (Finset.add_sum_erase s w hx₀).trans hw1
      have ht1 : t < 1 := by
        linarith [Finset.sum_pos (fun x hx ↦ hwpos x (Finset.mem_of_mem_erase hx)) ⟨y₀, hy₀⟩]
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      let w₁ : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ if x = x₀ then 1 else 0
      let w₂ : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ if x = x₀ then 0 else w x / (1 - t)
      have hw10 : ∀ x ∈ s, 0 ≤ w₁ x := fun x _ ↦ by dsimp only [w₁]; split_ifs <;> norm_num
      have hw11 : ∑ x ∈ s, w₁ x = 1 := by
        rw [sum_eq_of_mem_single hx₀ w₁ fun x _ hx ↦ ite_eq_right hx]
        exact ite_eq_left rfl
      have hw20 : ∀ x ∈ s, 0 ≤ w₂ x := fun x hx ↦ by
        dsimp only [w₂]; split_ifs
        · exact le_rfl
        · exact div_nonneg (hw0 x hx) h1t.le
      have hw21 : ∑ x ∈ s, w₂ x = 1 := by
        have h := Finset.add_sum_erase s w₂ hx₀
        have hcon : ∑ x ∈ s', w₂ x = ∑ x ∈ s', w x / (1 - t) :=
          Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1
        rw [show w₂ x₀ = 0 from ite_eq_left rfl, zero_add, hcon, ← Finset.sum_div,
          show ∑ x ∈ s', w x = 1 - t by linarith, div_self h1t.ne'] at h
        exact h.symm
      have hmean2 : ∑ x ∈ s', (w x / (1 - t)) * (x : ℝ) = φ := by
        have hadd := Finset.add_sum_erase s (fun x ↦ w x * (x : ℝ)) hx₀
        rw [hx₀_eq] at hadd
        have hsum_m : ∑ x ∈ s', w x * (x : ℝ) = (1 - t) * φ := by
          change t * φ + ∑ x ∈ s', w x * (x : ℝ) = ∑ x ∈ s, w x * (x : ℝ) at hadd
          linarith [hadd, hmean]
        rw [show ∑ x ∈ s', (w x / (1 - t)) * (x : ℝ) = (∑ x ∈ s', w x * (x : ℝ)) / (1 - t) by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hsum_m, mul_div_cancel_left₀ _ h1t.ne']
      have hμ₁_eq : finCombProb s w₁ hw10 hw11 = diracProb φ hφ := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [toMeasure_finCombProb, finCombMeasure_def, toMeasure_diracProb,
          sum_eq_of_mem_single hx₀ (fun x ↦ ENNReal.ofReal (w₁ x) • Measure.dirac x)
            fun x _ hx ↦ by
              rw [show w₁ x = 0 from ite_eq_right hx, ENNReal.ofReal_zero, zero_smul],
          show w₁ x₀ = 1 from ite_eq_left rfl, ENNReal.ofReal_one, one_smul,
          show x₀ = ⟨φ, hφ⟩ from Subtype.ext hx₀_eq]
      obtain ⟨hw20', hw21', hμ₂_eq⟩ := finCombProb_erase_zero hx₀ (ite_eq_left rfl : w₂ x₀ = 0)
        hw20 hw21
      have hμ₂_fin : finCombProb s' w₂ hw20' hw21' =
          finCombProb s' (fun x ↦ w x / (1 - t)) (fun x hx ↦ div_nonneg (hw0 x
            (Finset.mem_of_mem_erase hx)) h1t.le)
            (by
              rw [← Finset.sum_div, show ∑ x ∈ s', w x = 1 - t by linarith,
                div_self h1t.ne']) := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [toMeasure_finCombProb, toMeasure_finCombProb, finCombMeasure_def, finCombMeasure_def]
        exact Finset.sum_congr rfl fun x hx ↦ by
          rw [show w₂ x = w x / (1 - t) from ite_eq_right (Finset.mem_erase.mp hx).1]
      have hcomb_eq := convexComb_finCombProb ht0.le ht1.le hw0 hw1 hw10 hw11 hw20 hw21
        fun x _ ↦ by
          dsimp only [w₁, w₂]; split_ifs with h
          · subst h; simp [t]
          · rw [mul_zero, zero_add, mul_div_cancel₀ _ h1t.ne']
      have hμ₁_mem : finCombProb s w₁ hw10 hw11 ∈ M_phi φ := by
        rw [hμ₁_eq]; exact diracProb_mem_M_phi φ hφ
      have hμ₂_mem : finCombProb s w₂ hw20 hw21 ∈ M_phi φ := by
        rw [← hμ₂_eq, hμ₂_fin]; exact finCombProb_mem_M_phi _ _ hmean2
      rcases conc_branch hk ht0 ht1 hμ₁_mem hμ₂_mem hcomb_eq with h1 | h2
      · rw [hμ₁_eq] at h1
        refine ⟨φ, φ, 0, hφ, hφ, ⟨le_rfl, zero_le_one⟩, by ring, ?_⟩
        rw [twoPointProb_zero]; exact h1
      · rw [← hμ₂_eq, hμ₂_fin] at h2
        obtain ⟨a, b, p, ha, hb, hp, hm, hleF⟩ :=
          ih s' (by rw [Finset.card_erase_of_mem hx₀]; omega) (fun x ↦ w x / (1 - t)) _ _ hmean2
        exact ⟨a, b, p, ha, hb, hp, hm, hleF.trans h2⟩
    · have hne_phi : ∀ x ∈ s, (x : ℝ) ≠ φ := fun x hx heq ↦ hphi ⟨x, hx, heq⟩
      have hdiff_sum : ∑ x ∈ s, w x * ((x : ℝ) - φ) = 0 := by
        have hsub : (∑ x ∈ s, w x * ((x : ℝ) - φ)) =
            (∑ x ∈ s, w x * (x : ℝ)) - φ * ∑ x ∈ s, w x := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsub, hmean, hw1, mul_one, sub_self]
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      have hlt_ex : ∃ a ∈ s, (a : ℝ) < φ := by
        by_contra hno; push Not at hno
        have hgt_all : ∀ x ∈ s, φ < (x : ℝ) := fun x hx ↦
          lt_of_le_of_ne (hno x hx) (hne_phi x hx).symm
        linarith [Finset.sum_pos (fun x hx ↦ mul_pos (hwpos x hx) (sub_pos.mpr (hgt_all x hx)))
          hs_ne]
      have hgt_ex : ∃ c ∈ s, φ < (c : ℝ) := by
        by_contra hno; push Not at hno
        have hlt_all : ∀ x ∈ s, (x : ℝ) < φ := fun x hx ↦
          lt_of_le_of_ne (hno x hx) (hne_phi x hx)
        have hpos_sum : 0 < ∑ x ∈ s, w x * (φ - (x : ℝ)) :=
          Finset.sum_pos (fun x hx ↦ mul_pos (hwpos x hx) (sub_pos.mpr (hlt_all x hx))) hs_ne
        have hneg : ∑ x ∈ s, w x * (φ - (x : ℝ)) = -(∑ x ∈ s, w x * ((x : ℝ) - φ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      obtain ⟨a, ha_s, ha_lt⟩ := hlt_ex
      obtain ⟨c, hc_s, hc_gt⟩ := hgt_ex
      have hac : a ≠ c := fun h ↦ by subst h; linarith
      obtain ⟨d, hd_er⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac.symm, hc_s⟩),
          Finset.card_erase_of_mem ha_s]; omega : 0 < ((s.erase a).erase c).card)
      have hdc : d ≠ c := (Finset.mem_erase.mp hd_er).1
      have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_er).2).1
      have hd_s : d ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_er).2).2
      have hwa_wc_lt : w a + w c < 1 := by
        have hsub : ({a, c, d} : Finset (Set.Icc (0 : ℝ) 1)) ⊆ s := fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ hw0 u hu
        rw [Finset.sum_insert (by simp [hac, hda.symm]),
          Finset.sum_insert (by simp [hdc.symm]), Finset.sum_singleton, hw1] at hle1
        linarith [hwpos d hd_s]
      have hca_pos : 0 < (c : ℝ) - (a : ℝ) := sub_pos.mpr (ha_lt.trans hc_gt)
      let p_ac : ℝ := (φ - (a : ℝ)) / ((c : ℝ) - (a : ℝ))
      have hp_pos : 0 < p_ac := div_pos (sub_pos.mpr ha_lt) hca_pos
      have hp_lt1 : p_ac < 1 := (div_lt_one hca_pos).mpr (sub_lt_sub_right hc_gt (a : ℝ))
      have h1p_pos : 0 < 1 - p_ac := sub_pos.mpr hp_lt1
      have hmean_ac : (1 - p_ac) * (a : ℝ) + p_ac * (c : ℝ) = φ := by
        dsimp only [p_ac]; field_simp [hca_pos.ne']; ring
      let ε : ℝ := min (w a / (1 - p_ac)) (w c / p_ac)
      have hε_pos : 0 < ε := lt_min (div_pos (hwpos a ha_s) h1p_pos)
        (div_pos (hwpos c hc_s) hp_pos)
      have hε_a : ε * (1 - p_ac) ≤ w a := (le_div_iff₀ h1p_pos).mp (min_le_left _ _)
      have hε_c : ε * p_ac ≤ w c := (le_div_iff₀ hp_pos).mp (min_le_right _ _)
      have hε_lt1 : ε < 1 := by linarith [hwa_wc_lt]
      have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt1
      let w₁ : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦
        if x = a then 1 - p_ac else if x = c then p_ac else 0
      let w₂ : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ (w x - ε * w₁ x) / (1 - ε)
      have hw1_a : w₁ a = 1 - p_ac := ite_eq_left rfl
      have hw1_c : w₁ c = p_ac := by dsimp only [w₁]; rw [ite_eq_right hac.symm, ite_eq_left rfl]
      have hw1_out : ∀ x ∈ s, x ≠ a → x ≠ c → w₁ x = 0 := fun x _ hxa hxc ↦ by
        dsimp only [w₁]; rw [ite_eq_right hxa, ite_eq_right hxc]
      have hw10 : ∀ x ∈ s, 0 ≤ w₁ x := fun x _ ↦ by
        dsimp only [w₁]; split_ifs <;> linarith [h1p_pos, hp_pos]
      have hw11 : ∑ x ∈ s, w₁ x = 1 := by
        rw [sum_eq_of_mem_two ha_s hc_s hac w₁ hw1_out, hw1_a, hw1_c]; ring
      have hw20 : ∀ x ∈ s, 0 ≤ w₂ x := fun x hx ↦ by
        dsimp only [w₂, w₁]
        by_cases hxa : x = a
        · subst hxa; simp only [↓reduceIte]; exact div_nonneg (sub_nonneg.mpr hε_a) h1ε_pos.le
        · by_cases hxc : x = c
          · subst hxc; simp only [hxa, ↓reduceIte]
            exact div_nonneg (sub_nonneg.mpr hε_c) h1ε_pos.le
          · simp only [hxa, hxc, ↓reduceIte, mul_zero, sub_zero]
            exact div_nonneg (hw0 x hx) h1ε_pos.le
      have hw21 : ∑ x ∈ s, w₂ x = 1 := by
        have hsub : ∑ x ∈ s, w₂ x = ((∑ x ∈ s, w x) - ε * ∑ x ∈ s, w₁ x) / (1 - ε) := by
          simp only [w₂, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsub, hw1, hw11, mul_one, div_self h1ε_pos.ne']
      have hdrop : w₂ a = 0 ∨ w₂ c = 0 := by
        rcases le_total (w a / (1 - p_ac)) (w c / p_ac) with hle | hle
        · left; dsimp only [w₂]; rw [hw1_a]; dsimp only [ε]
          rw [min_eq_left hle, div_mul_cancel₀ _ h1p_pos.ne', sub_self, zero_div]
        · right; dsimp only [w₂]; rw [hw1_c]; dsimp only [ε]
          rw [min_eq_right hle, div_mul_cancel₀ _ hp_pos.ne', sub_self, zero_div]
      let x_drop : Set.Icc (0 : ℝ) 1 := if w₂ a = 0 then a else c
      have hx_drop_s : x_drop ∈ s := by dsimp only [x_drop]; split_ifs <;> assumption
      have hw2_drop : w₂ x_drop = 0 := by
        dsimp only [x_drop]; split_ifs with hwa
        · exact hwa
        · exact hdrop.resolve_left hwa
      have hmean1 : ∑ x ∈ s, w₁ x * (x : ℝ) = φ := by
        rw [sum_eq_of_mem_two ha_s hc_s hac (fun x ↦ w₁ x * (x : ℝ))
          fun x hx hxa hxc ↦ by rw [hw1_out x hx hxa hxc, zero_mul], hw1_a, hw1_c]
        exact hmean_ac
      have hmean2_s : ∑ x ∈ s, w₂ x * (x : ℝ) = φ := by
        have hsub : ∑ x ∈ s, w₂ x * (x : ℝ) =
            ((∑ x ∈ s, w x * (x : ℝ)) - ε * ∑ x ∈ s, w₁ x * (x : ℝ)) / (1 - ε) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w₂]; ring
        rw [hsub, hmean, hmean1, show φ - ε * φ = (1 - ε) * φ by ring,
          mul_div_cancel_left₀ _ h1ε_pos.ne']
      have hmean2 : ∑ x ∈ s.erase x_drop, w₂ x * (x : ℝ) = φ := by
        have hadd := Finset.add_sum_erase s (fun x ↦ w₂ x * (x : ℝ)) hx_drop_s
        rw [hw2_drop, zero_mul, zero_add] at hadd
        exact hadd.trans hmean2_s
      have hμ₁_eq : finCombProb s w₁ hw10 hw11 =
          twoPointProb (a : ℝ) (c : ℝ) p_ac a.2 c.2 ⟨hp_pos.le, hp_lt1.le⟩ := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [toMeasure_finCombProb, finCombMeasure_def,
          toMeasure_twoPointProb (a : ℝ) (c : ℝ) p_ac a.2 c.2 ⟨hp_pos.le, hp_lt1.le⟩,
          sum_eq_of_mem_two ha_s hc_s hac (fun x ↦ ENNReal.ofReal (w₁ x) • Measure.dirac x)
            fun x hx hxa hxc ↦ by rw [hw1_out x hx hxa hxc, ENNReal.ofReal_zero, zero_smul],
          hw1_a, hw1_c]
      obtain ⟨hw20', hw21', hμ₂_eq⟩ := finCombProb_erase_zero hx_drop_s hw2_drop hw20 hw21
      have hcomb_eq := convexComb_finCombProb hε_pos.le hε_lt1.le hw0 hw1 hw10 hw11 hw20 hw21
        fun x _ ↦ by dsimp only [w₂]; rw [mul_div_cancel₀ _ h1ε_pos.ne']; ring
      have hμ₁_mem : finCombProb s w₁ hw10 hw11 ∈ M_phi φ :=
        finCombProb_mem_M_phi hw10 hw11 hmean1
      have hμ₂_mem : finCombProb s w₂ hw20 hw21 ∈ M_phi φ :=
        finCombProb_mem_M_phi hw20 hw21 hmean2_s
      rcases conc_branch hk hε_pos hε_lt1 hμ₁_mem hμ₂_mem hcomb_eq with h1 | h2
      · rw [hμ₁_eq] at h1
        exact ⟨(a : ℝ), (c : ℝ), p_ac, a.2, c.2, ⟨hp_pos.le, hp_lt1.le⟩, hmean_ac, h1⟩
      · rw [← hμ₂_eq] at h2
        obtain ⟨a', b', p', ha', hb', hp', hm', hleF⟩ :=
          ih (s.erase x_drop) (by rw [Finset.card_erase_of_mem hx_drop_s]; omega) w₂ hw20' hw21'
            hmean2
        exact ⟨a', b', p', ha', hb', hp', hm', hleF.trans h2⟩

/-- For `k ≥ 3`, every finite-support probability measure in `M_φ` bounds a two-point measure
in `M_φ` from above under `F_{k,m}`. -/
theorem exists_twoPointProb_le_finCombProb {k m : ℕ} (hk : 3 ≤ k) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) {s : Finset (Set.Icc (0 : ℝ) 1)}
    {w : Set.Icc (0 : ℝ) 1 → ℝ} (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (hmean : ∑ x ∈ s, w x * (x : ℝ) = φ) :
    ∃ a b p : ℝ, ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, ∃ hb : b ∈ Set.Icc (0 : ℝ) 1,
      ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, (1 - p) * a + p * b = φ ∧
      F_km k m (twoPointProb a b p ha hb hp) ≤ F_km k m (finCombProb s w hw0 hw1) :=
  exists_twoPointProb_le_finCombProb_aux k m hk φ hφ s.card s le_rfl w hw0 hw1 hmean

/-- Existence of a global minimizer of `F_{k,m}` on the compact space `M_φ`. -/
theorem exists_isMinOn_M_phi (k m : ℕ) {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ μ ∈ M_phi φ, IsMinOn (F_km k m) (M_phi φ) μ :=
  (isCompact_M_phi φ).exists_isMinOn ⟨diracProb φ hφ, diracProb_mem_M_phi φ hφ⟩
    (continuous_F_km k m).continuousOn

/-- For `k ≥ 3` and `φ ∈ [0, 1]`, `F_{k,m}` attains its minimum on `M_φ` at a measure
supported on at most two points. -/
theorem exists_twoPointProb_isMinOn_F_km (k m : ℕ) (hk : 3 ≤ k) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b p : ℝ, ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, ∃ hb : b ∈ Set.Icc (0 : ℝ) 1,
      ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, (1 - p) * a + p * b = φ ∧
      IsMinOn (F_km k m) (M_phi φ) (twoPointProb a b p ha hb hp) := by
  let Q := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1
  let K : Set Q := {q | (1 - (q.2.2 : ℝ)) * (q.1 : ℝ) + (q.2.2 : ℝ) * (q.2.1 : ℝ) = φ}
  have hK_closed : IsClosed K := by
    refine isClosed_eq ?_ continuous_const
    exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp
      continuous_snd))).mul (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hK_ne : K.Nonempty := ⟨(⟨φ, hφ⟩, ⟨φ, hφ⟩, ⟨0, le_rfl, zero_le_one⟩), by simp [K]⟩
  let Φ : Q → ℝ := fun q ↦
    (1 - (q.2.2 : ℝ)) ^ 2 * g_km k m ((q.1 : ℝ) / k) ((q.1 : ℝ) / k) +
      2 * (q.2.2 : ℝ) * (1 - (q.2.2 : ℝ)) * g_km k m ((q.1 : ℝ) / k) ((q.2.1 : ℝ) / k) +
      (q.2.2 : ℝ) ^ 2 * g_km k m ((q.2.1 : ℝ) / k) ((q.2.1 : ℝ) / k) -
      ((1 - (q.2.2 : ℝ)) * h_km k m ((q.1 : ℝ) / k) +
        (q.2.2 : ℝ) * h_km k m ((q.2.1 : ℝ) / k))
  have hΦ_eq : ∀ q : Q,
      F_km k m (twoPointProb (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2 : ℝ) q.1.2 q.2.1.2 q.2.2.2) =
        Φ q := fun q ↦ F_km_twoPointProb k m q.1.2 q.2.1.2 q.2.2.2
  have hΦ_cont : Continuous Φ := by
    have hq1 : Continuous fun q : Q ↦ (q.1 : ℝ) / k :=
      (continuous_subtype_val.comp continuous_fst).div_const _
    have hq2 : Continuous fun q : Q ↦ (q.2.1 : ℝ) / k :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).div_const _
    have hp : Continuous fun q : Q ↦ (q.2.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have h1p : Continuous fun q : Q ↦ 1 - (q.2.2 : ℝ) := continuous_const.sub hp
    exact (((((h1p.pow 2).mul ((continuous_g_km k m).comp (hq1.prodMk hq1))).add
      (((continuous_const.mul hp).mul h1p).mul
        ((continuous_g_km k m).comp (hq1.prodMk hq2)))).add
      ((hp.pow 2).mul ((continuous_g_km k m).comp (hq2.prodMk hq2)))).sub
      ((h1p.mul ((continuous_h_km k m).comp hq1)).add
        (hp.mul ((continuous_h_km k m).comp hq2))))
  obtain ⟨q₀, hq₀_K, hq₀_min⟩ := hK_closed.isCompact.exists_isMinOn hK_ne hΦ_cont.continuousOn
  refine ⟨(q₀.1 : ℝ), (q₀.2.1 : ℝ), (q₀.2.2 : ℝ), q₀.1.2, q₀.2.1.2, q₀.2.2.2, hq₀_K, ?_⟩
  intro μ hμ
  have hle_approx : ∀ n : ℕ,
      F_km k m (twoPointProb (q₀.1 : ℝ) (q₀.2.1 : ℝ) (q₀.2.2 : ℝ)
        q₀.1.2 q₀.2.1.2 q₀.2.2.2) ≤ F_km k m (approxProb μ n) := fun n ↦ by
    have hμn := approxProb_mem_M_phi hμ n
    rw [mem_M_phi_iff, approxProb_def, integral_finCombProb _ _ continuous_subtype_val] at hμn
    obtain ⟨a, b, p, ha, hb, hp, hm, hleF⟩ :=
      exists_twoPointProb_le_finCombProb (m := m) hk hφ (fun x _ ↦ approxWeight_nonneg μ n x)
        (approxWeight_sum μ n) hμn
    let qn : Q := (⟨a, ha⟩, ⟨b, hb⟩, ⟨p, hp⟩)
    have hΦ_le : Φ q₀ ≤ Φ qn := hq₀_min hm
    rw [← hΦ_eq q₀, ← hΦ_eq qn] at hΦ_le
    rw [approxProb_def]
    exact hΦ_le.trans hleF
  exact ge_of_tendsto ((continuous_F_km k m).continuousAt.tendsto.comp (tendsto_approxProb μ))
    (Eventually.of_forall hle_approx)

end TwoPointUtilities

section MeasureTypesProof

private noncomputable def mtAlpha (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) / 2 - 1

private noncomputable def mtC0 (k : ℕ) (a : ℝ) : ℝ :=
  1 / (k : ℝ) + mtAlpha k * a / (k : ℝ) ^ 2

private noncomputable def mtCj (k j : ℕ) (a : ℝ) : ℝ :=
  1 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * a / (k : ℝ) ^ 2

private noncomputable def mtF (k m : ℕ) (x y p s : ℝ) : ℝ :=
  2 * ((1 - p) * g_km k m (x / k) (s / k) + p * g_km k m (y / k) (s / k)) - h_km k m (s / k)

private noncomputable def mtGDeriv1 (k : ℕ) (a s : ℝ) : ℝ :=
  (1 - a) * (Real.log ((1 - a) * (1 - s)) + 1) -
    (mtC0 k a * Real.log (a / k + mtC0 k a * s) + mtC0 k a) -
    ∑ j ∈ Finset.Ico 1 k, (mtCj k j a * Real.log (a / k + mtCj k j a * s) + mtCj k j a)

private noncomputable def mtFp (k m : ℕ) (φ x y p s : ℝ) : ℝ :=
  2 * ((1 - p) * mtGDeriv1 k x s + p * mtGDeriv1 k y s) +
    Real.log s - Real.log (1 - s) - Real.log k - (1 - 2 * φ) * Real.log m

private noncomputable def mtFpp (k : ℕ) (φ x y p s : ℝ) : ℝ :=
  -(1 - 2 * φ) / (1 - s) + 1 / s -
    2 * (1 - p) * ((mtC0 k x) ^ 2 / (x / k + mtC0 k x * s) +
      ∑ j ∈ Finset.Ico 1 k, (mtCj k j x) ^ 2 / (x / k + mtCj k j x * s)) -
    2 * p * ((mtC0 k y) ^ 2 / (y / k + mtC0 k y * s) +
      ∑ j ∈ Finset.Ico 1 k, (mtCj k j y) ^ 2 / (y / k + mtCj k j y * s))

private noncomputable def mtSFppDeriv (k : ℕ) (φ x y p s : ℝ) : ℝ :=
  -(1 - 2 * φ) / (1 - s) ^ 2 -
    2 * (1 - p) * ((mtC0 k x) ^ 2 * (x / k) / (x / k + mtC0 k x * s) ^ 2 +
      ∑ j ∈ Finset.Ico 1 k, (mtCj k j x) ^ 2 * (x / k) / (x / k + mtCj k j x * s) ^ 2) -
    2 * p * ((mtC0 k y) ^ 2 * (y / k) / (y / k + mtC0 k y * s) ^ 2 +
      ∑ j ∈ Finset.Ico 1 k, (mtCj k j y) ^ 2 * (y / k) / (y / k + mtCj k j y * s) ^ 2)

private lemma mtC0_arg_pos {k : ℕ} (hk : 3 ≤ k) {a s : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < a / k + mtC0 k a * s := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have halpha : 0 < mtAlpha k := by dsimp only [mtAlpha]; nlinarith
  have hk_pos : (0 : ℝ) < k := by linarith
  have hc0 : 0 < mtC0 k a := by dsimp only [mtC0]; have := ha.1; positivity
  nlinarith [div_pos ha.1 hk_pos, mul_pos hc0 hs.1]

private lemma mtCj_arg_pos {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j)
    {a s : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < a / k + mtCj k j a * s := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hj1_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hcoef : (2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
  have hcomb : 0 < a * (1 - s) + s * (1 - a) :=
    add_pos (mul_pos ha.1 (sub_pos.mpr hs.2)) (mul_pos hs.1 (sub_pos.mpr ha.2))
  have hnum : 0 < a + s - ((2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ)) * (a * s) := by
    linarith [mul_le_mul_of_nonneg_right hcoef (mul_pos ha.1 hs.1).le]
  have hdiv : (a + s - ((2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ)) * (a * s)) / (k : ℝ) =
      a / k + mtCj k j a * s := by
    dsimp only [mtCj]; field_simp [hk_pos.ne']; ring
  rw [← hdiv]
  exact div_pos hnum hk_pos

private lemma g_km_div_eq {k m : ℕ} (hk : 1 ≤ k) (a s : ℝ) :
    g_km k m (a / k) (s / k) =
      Real.negMulLog ((1 - a) * (1 - s)) + Real.negMulLog (a / k + mtC0 k a * s) +
        (∑ j ∈ Finset.Ico 1 k, Real.negMulLog (a / k + mtCj k j a * s)) +
        (1 - a) * (1 - s) * Real.log m := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [g_km_apply]
  have h1 : (1 - (k : ℝ) * (a / k)) * (1 - (k : ℝ) * (s / k)) = (1 - a) * (1 - s) := by
    field_simp [hk_ne]
  have h2 : a / k + s / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * (a / k) * (s / k) =
      a / k + mtC0 k a * s := by dsimp only [mtC0, mtAlpha]; field_simp [hk_ne]; ring
  have h3 : (∑ j ∈ Finset.Ico 1 k,
      Real.negMulLog (a / k + s / k - (2 * (k : ℝ) - (j : ℝ) + 1) * (a / k) * (s / k))) =
      ∑ j ∈ Finset.Ico 1 k, Real.negMulLog (a / k + mtCj k j a * s) :=
    Finset.sum_congr rfl fun j _ ↦ congrArg Real.negMulLog
      (by dsimp only [mtCj]; field_simp [hk_ne]; ring)
  rw [h1, h2, h3]

private lemma hasDerivAt_negMulLog_affine {u0 c s : ℝ} (hpos : 0 < u0 + c * s) :
    HasDerivAt (fun t ↦ Real.negMulLog (u0 + c * t))
      (-c * Real.log (u0 + c * s) - c) s := by
  have hu : HasDerivAt (fun t : ℝ ↦ u0 + c * t) c s := by
    simpa using ((hasDerivAt_id' s).const_mul c).const_add u0
  refine ((Real.hasDerivAt_negMulLog hpos.ne').comp s hu).congr_deriv ?_
  ring

private lemma hasDerivAt_g_km_div {k m : ℕ} (hk : 3 ≤ k) {a s : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ g_km k m (a / k) (t / k)) (mtGDeriv1 k a s - (1 - a) * Real.log m) s := by
  have hfun : (fun t ↦ g_km k m (a / k) (t / k)) = fun t ↦
      Real.negMulLog ((1 - a) + -(1 - a) * t) + Real.negMulLog (a / k + mtC0 k a * t) +
        (∑ j ∈ Finset.Ico 1 k, Real.negMulLog (a / k + mtCj k j a * t)) +
        (1 - a) * (1 - t) * Real.log m := by
    ext t
    rw [g_km_div_eq (by omega) a t, show (1 - a) * (1 - t) = (1 - a) + -(1 - a) * t by ring]
  rw [hfun]
  have hpos1 : 0 < (1 - a) + -(1 - a) * s := by
    rw [show (1 - a) + -(1 - a) * s = (1 - a) * (1 - s) by ring]
    exact mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hs.2)
  have hd1 := hasDerivAt_negMulLog_affine hpos1
  have hd2 := hasDerivAt_negMulLog_affine (mtC0_arg_pos hk ha hs)
  have hd3 : HasDerivAt (fun t ↦ ∑ j ∈ Finset.Ico 1 k, Real.negMulLog (a / k + mtCj k j a * t))
      (∑ j ∈ Finset.Ico 1 k, (-mtCj k j a * Real.log (a / k + mtCj k j a * s) - mtCj k j a))
      s := HasDerivAt.fun_sum fun j hj ↦
    hasDerivAt_negMulLog_affine (mtCj_arg_pos (by omega) (Finset.mem_Ico.mp hj).1 ha hs)
  have hd4 : HasDerivAt (fun t : ℝ ↦ (1 - a) * (1 - t) * Real.log m)
      (-(1 - a) * Real.log m) s := by
    have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
    exact ((h1t.const_mul (1 - a)).mul_const (Real.log m)).congr_deriv (by ring)
  refine (((hd1.add hd2).add hd3).add hd4).congr_deriv ?_
  dsimp only [mtGDeriv1]
  have hsum_neg : (∑ j ∈ Finset.Ico 1 k,
      (-mtCj k j a * Real.log (a / k + mtCj k j a * s) - mtCj k j a)) =
      -∑ j ∈ Finset.Ico 1 k, (mtCj k j a * Real.log (a / k + mtCj k j a * s) + mtCj k j a) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_neg, show (1 - a) + -(1 - a) * s = (1 - a) * (1 - s) by ring]
  ring

private lemma hasDerivAt_mtF {k m : ℕ} (hk : 3 ≤ k) {φ x y p s : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hmean : (1 - p) * x + p * y = φ) :
    HasDerivAt (mtF k m x y p) (mtFp k m φ x y p s) s := by
  have hfun : mtF k m x y p = fun t ↦
      2 * ((1 - p) * g_km k m (x / k) (t / k) + p * g_km k m (y / k) (t / k)) -
        (Real.negMulLog t + t * Real.log k + Real.negMulLog (1 - t) +
          (1 - t) * Real.log m) := by
    ext t; dsimp only [mtF]; rw [h_km_div k m (by omega) t]
  rw [hfun]
  have hg := (((hasDerivAt_g_km_div (m := m) hk hx hs).const_mul (1 - p)).add
    ((hasDerivAt_g_km_div (m := m) hk hy hs).const_mul p)).const_mul 2
  have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
  have hh1 := Real.hasDerivAt_negMulLog hs.1.ne'
  have hh2 : HasDerivAt (fun t : ℝ ↦ t * Real.log k) (Real.log k) s := by
    simpa using (hasDerivAt_id' s).mul_const (Real.log k)
  have hh3 : HasDerivAt (fun t : ℝ ↦ Real.negMulLog (1 - t)) (Real.log (1 - s) + 1) s :=
    ((Real.hasDerivAt_negMulLog (sub_pos.mpr hs.2).ne').comp s h1t).congr_deriv (by ring)
  have hh4 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log m) (-Real.log m) s :=
    (h1t.mul_const (Real.log m)).congr_deriv (by ring)
  refine (hg.sub (((hh1.add hh2).add hh3).add hh4)).congr_deriv ?_
  dsimp only [mtFp]
  have hm_eq : 2 * ((1 - p) * -((1 - x) * Real.log m) + p * -((1 - y) * Real.log m)) +
      Real.log m = -(1 - 2 * φ) * Real.log m := by
    have hlin : (1 - p) * (1 - x) + p * (1 - y) = 1 - φ := by linarith
    calc 2 * ((1 - p) * -((1 - x) * Real.log m) + p * -((1 - y) * Real.log m)) + Real.log m
        = (-2 * ((1 - p) * (1 - x) + p * (1 - y)) + 1) * Real.log m := by ring
      _ = (-2 * (1 - φ) + 1) * Real.log m := by rw [hlin]
      _ = -(1 - 2 * φ) * Real.log m := by ring
  linarith [hm_eq]

private lemma hasDerivAt_mtGDeriv1 {k : ℕ} (hk : 3 ≤ k) {a s : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (mtGDeriv1 k a)
      (-(1 - a) / (1 - s) - (mtC0 k a) ^ 2 / (a / k + mtC0 k a * s) -
        ∑ j ∈ Finset.Ico 1 k, (mtCj k j a) ^ 2 / (a / k + mtCj k j a * s)) s := by
  have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hd1 : HasDerivAt (fun t ↦ (1 - a) * (Real.log ((1 - a) * (1 - t)) + 1))
      (-(1 - a) / (1 - s)) s := by
    have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
    refine (((((h1t.const_mul (1 - a)).log
      (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hs.2)).ne').add_const 1).const_mul
        (1 - a))).congr_deriv ?_
    field_simp [h1a, h1s]
  have hd2 : HasDerivAt (fun t ↦ mtC0 k a * Real.log (a / k + mtC0 k a * t) + mtC0 k a)
      ((mtC0 k a) ^ 2 / (a / k + mtC0 k a * s)) s := by
    have hu : HasDerivAt (fun t : ℝ ↦ a / k + mtC0 k a * t) (mtC0 k a) s := by
      simpa using ((hasDerivAt_id' s).const_mul (mtC0 k a)).const_add (a / k)
    refine (((hu.log (mtC0_arg_pos hk ha hs).ne').const_mul (mtC0 k a)).add_const
      (mtC0 k a)).congr_deriv ?_
    ring
  have hd3 : HasDerivAt
      (fun t ↦ ∑ j ∈ Finset.Ico 1 k,
        (mtCj k j a * Real.log (a / k + mtCj k j a * t) + mtCj k j a))
      (∑ j ∈ Finset.Ico 1 k, (mtCj k j a) ^ 2 / (a / k + mtCj k j a * s)) s := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hpos := mtCj_arg_pos (k := k) (by omega) (Finset.mem_Ico.mp hj).1 ha hs
    have hu : HasDerivAt (fun t : ℝ ↦ a / k + mtCj k j a * t) (mtCj k j a) s := by
      simpa using ((hasDerivAt_id' s).const_mul (mtCj k j a)).const_add (a / k)
    refine (((hu.log hpos.ne').const_mul (mtCj k j a)).add_const (mtCj k j a)).congr_deriv ?_
    ring
  exact (hd1.sub hd2).sub hd3

private lemma hasDerivAt_mtFp {k m : ℕ} (hk : 3 ≤ k) {φ x y p s : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hmean : (1 - p) * x + p * y = φ) :
    HasDerivAt (mtFp k m φ x y p) (mtFpp k φ x y p s) s := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hg := (((hasDerivAt_mtGDeriv1 hk hx hs).const_mul (1 - p)).add
    ((hasDerivAt_mtGDeriv1 hk hy hs).const_mul p)).const_mul 2
  have hl1s : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - s)⁻¹) s := by
    have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
    exact (h1t.log h1s).congr_deriv (by ring)
  refine ((((hg.add (Real.hasDerivAt_log hs0)).sub hl1s).sub_const (Real.log k)).sub_const
    ((1 - 2 * φ) * Real.log m)).congr_deriv ?_
  dsimp only [mtFpp]
  have h1m : 2 * ((1 - p) * (-(1 - x) / (1 - s)) + p * (-(1 - y) / (1 - s))) +
      s⁻¹ - -(1 - s)⁻¹ = -(1 - 2 * φ) / (1 - s) + 1 / s := by
    have hlin : (1 - p) * (1 - x) + p * (1 - y) = 1 - φ := by linarith
    calc 2 * ((1 - p) * (-(1 - x) / (1 - s)) + p * (-(1 - y) / (1 - s))) + s⁻¹ - -(1 - s)⁻¹
        = (-2 * ((1 - p) * (1 - x) + p * (1 - y)) + 1) / (1 - s) + s⁻¹ := by
          field_simp [h1s, hs0]; ring
      _ = (-2 * (1 - φ) + 1) / (1 - s) + s⁻¹ := by rw [hlin]
      _ = -(1 - 2 * φ) / (1 - s) + 1 / s := by ring
  linarith [h1m]

private lemma hasDerivAt_mul_affine_div {u0 c s : ℝ} (hpos : 0 < u0 + c * s) :
    HasDerivAt (fun t : ℝ ↦ t * (c ^ 2 / (u0 + c * t)))
      (c ^ 2 * u0 / (u0 + c * s) ^ 2) s := by
  have hu : HasDerivAt (fun t : ℝ ↦ u0 + c * t) c s := by
    simpa using ((hasDerivAt_id' s).const_mul c).const_add u0
  have hmul := ((hasDerivAt_id' s).div hu hpos.ne').const_mul (c ^ 2)
  change HasDerivAt (fun t : ℝ ↦ c ^ 2 * (t / (u0 + c * t))) _ s at hmul
  have hfn : (fun t : ℝ ↦ c ^ 2 * (t / (u0 + c * t))) =
      fun t : ℝ ↦ t * (c ^ 2 / (u0 + c * t)) := by ext t; ring
  rw [hfn] at hmul
  refine hmul.congr_deriv ?_
  field_simp [hpos.ne']
  ring

private lemma hasDerivAt_s_mul_mtFpp {k : ℕ} (hk : 3 ≤ k) {φ x y p s : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ t * mtFpp k φ x y p t) (mtSFppDeriv k φ x y p s) s := by
  have hev : (fun t ↦ t * mtFpp k φ x y p t) =ᶠ[𝓝 s] fun t ↦
      -(1 - 2 * φ) * (t / (1 - t)) + 1 -
        2 * (1 - p) * (t * ((mtC0 k x) ^ 2 / (x / k + mtC0 k x * t)) +
          ∑ j ∈ Finset.Ico 1 k, t * ((mtCj k j x) ^ 2 / (x / k + mtCj k j x * t))) -
        2 * p * (t * ((mtC0 k y) ^ 2 / (y / k + mtC0 k y * t)) +
          ∑ j ∈ Finset.Ico 1 k, t * ((mtCj k j y) ^ 2 / (y / k + mtCj k j y * t))) := by
    refine Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun t ht ↦ ?_
    simp only [mtFpp, mul_sub, mul_add, Finset.mul_sum]
    field_simp [ht.1.ne']
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hd_head : HasDerivAt (fun t : ℝ ↦ -(1 - 2 * φ) * (t / (1 - t)) + 1)
      (-(1 - 2 * φ) / (1 - s) ^ 2) s := by
    have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
    refine
      ((((hasDerivAt_id' s).div h1t h1s).const_mul (-(1 - 2 * φ))).add_const 1).congr_deriv ?_
    field_simp [h1s]
    ring
  have hd_side : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt
        (fun t : ℝ ↦ t * ((mtC0 k a) ^ 2 / (a / k + mtC0 k a * t)) +
          ∑ j ∈ Finset.Ico 1 k, t * ((mtCj k j a) ^ 2 / (a / k + mtCj k j a * t)))
        ((mtC0 k a) ^ 2 * (a / k) / (a / k + mtC0 k a * s) ^ 2 +
          ∑ j ∈ Finset.Ico 1 k,
            (mtCj k j a) ^ 2 * (a / k) / (a / k + mtCj k j a * s) ^ 2) s := fun a ha ↦
    (hasDerivAt_mul_affine_div (mtC0_arg_pos hk ha hs)).add
      (HasDerivAt.fun_sum fun j hj ↦
        hasDerivAt_mul_affine_div
          (mtCj_arg_pos (k := k) (by omega) (Finset.mem_Ico.mp hj).1 ha hs))
  exact ((hd_head.sub ((hd_side x hx).const_mul (2 * (1 - p)))).sub
    ((hd_side y hy).const_mul (2 * p))).congr_of_eventuallyEq hev

private lemma strictAntiOn_s_mul_mtFpp {k : ℕ} (hk : 3 ≤ k) {φ x y p : ℝ} (hφ1 : φ < 1 / 2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (fun s ↦ s * mtFpp k φ x y p s) (Set.Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := mtSFppDeriv k φ x y p) (convex_Ioo 0 1)
    (fun s hs ↦ (hasDerivAt_s_mul_mtFpp hk hx hy hs).continuousAt.continuousWithinAt)
    (fun (s : ℝ) hs ↦ by
      rw [interior_Ioo] at hs
      exact (hasDerivAt_s_mul_mtFpp hk hx hy hs).hasDerivWithinAt)
    fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  rw [mtSFppDeriv]
  have hhead : -(1 - 2 * φ) / (1 - s) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by linarith)) (sq_pos_of_pos (sub_pos.mpr hs.2))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hterm_nn : ∀ a : ℝ, 0 < a →
      0 ≤ (mtC0 k a) ^ 2 * (a / k) / (a / k + mtC0 k a * s) ^ 2 +
        ∑ j ∈ Finset.Ico 1 k, (mtCj k j a) ^ 2 * (a / k) / (a / k + mtCj k j a * s) ^ 2 :=
    fun a ha0 ↦ add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg ha0.le hk_pos.le))
        (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦
        div_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg ha0.le hk_pos.le)) (sq_nonneg _))
  linarith [mul_nonneg (by linarith : 0 ≤ 2 * (1 - p)) (hterm_nn x hx.1),
    mul_nonneg (by linarith : 0 ≤ 2 * p) (hterm_nn y hy.1)]

private lemma second_deriv_nonneg_of_isLocalMin {ψ ψp : ℝ → ℝ} {a d2 : ℝ}
    (hmin : IsLocalMin ψ a)
    (hd1 : ∀ᶠ s in 𝓝 a, HasDerivAt ψ (ψp s) s)
    (hd2 : HasDerivAt ψp d2 a) : 0 ≤ d2 := by
  by_contra hd2_neg
  push Not at hd2_neg
  have hψp_a : ψp a = 0 := hmin.hasDerivAt_eq_zero hd1.self_of_nhds
  have hslope : Tendsto (fun h : ℝ ↦ (ψp (a + h) - ψp a) / h) (𝓝[>] (0 : ℝ)) (𝓝 d2) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hd2.tendsto_slope_zero_right
  have hneg_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (ψp (a + h) - ψp a) / h < 0 :=
    hslope.eventually (gt_mem_nhds hd2_neg)
  have hmin_nhds : ∀ᶠ x in 𝓝 a, ψ a ≤ ψ x := hmin
  rw [Metric.eventually_nhds_iff] at hd1 hmin_nhds
  obtain ⟨r1, hr1_pos, hr1⟩ := hd1
  obtain ⟨r2, hr2_pos, hr2⟩ := hmin_nhds
  have hall_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Set.Icc a (a + h), HasDerivAt ψ (ψp t) t) ∧
      (∀ t ∈ Set.Icc a (a + h), ψ a ≤ ψ t) ∧
      (ψp (a + h) - ψp a) / h < 0 := by
    have hball : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < min r1 r2 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hr1_pos hr2_pos))
    filter_upwards [hball, hneg_ev, self_mem_nhdsWithin] with h hh hsl _
    refine ⟨fun t ht ↦ hr1 ?_, fun t ht ↦ hr2 ?_, hsl⟩
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_iff_le_add'.mpr ht.2).trans_lt (hh.trans_le (min_le_left _ _))
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_iff_le_add'.mpr ht.2).trans_lt (hh.trans_le (min_le_right _ _))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hall_ev
  have hh_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    linarith
  have h1 := hδ (Metric.mem_ball.mp hh_mem) (Set.mem_Ioi.mpr (by positivity))
  obtain ⟨c, hc_oo, hcmvt⟩ := exists_hasDerivAt_eq_slope ψ ψp (by linarith)
    (fun t ht ↦ (h1.1 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ h1.1 t ⟨ht.1.le, ht.2.le⟩)
  have hc_h_pos : 0 < c - a := sub_pos.mpr hc_oo.1
  have hc_h_ball : c - a ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hc_h_pos.le]
    linarith [hc_oo.2]
  have hslope_neg : (ψp c - 0) / (c - a) < 0 := by
    have h := (hδ (Metric.mem_ball.mp hc_h_ball) (Set.mem_Ioi.mpr hc_h_pos)).2.2
    simpa [add_sub_cancel, hψp_a] using h
  have hψpc_neg : ψp c < 0 := by
    rw [sub_zero] at hslope_neg
    by_contra hnn; push Not at hnn
    linarith [div_nonneg hnn hc_h_pos.le]
  have hmul : ψ (a + δ / 2) - ψ a = ψp c * (δ / 2) := by
    rw [show a + δ / 2 - a = δ / 2 by ring] at hcmvt
    rw [hcmvt, div_mul_cancel₀ _ (by positivity)]
  have hle_min := h1.2.1 (a + δ / 2) ⟨by linarith, le_rfl⟩
  nlinarith [show (0 : ℝ) < δ / 2 by positivity]

private lemma variational_ineq_twoPoint {k m : ℕ} {φ x y p : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hyx : y < x) (hmean : (1 - p) * x + p * y = φ)
    (hmin : IsMinOn (F_km k m) (M_phi φ)
      (twoPointProb x y p hx hy ⟨hp0.le, hp1.le⟩))
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let lam : ℝ := (z - y) / (x - y)
    0 ≤ mtF k m x y p z - lam * mtF k m x y p x - (1 - lam) * mtF k m x y p y := by
  classical
  intro lam
  by_cases hzx : z = x
  · subst hzx; rw [show lam = 1 from div_self (sub_pos.mpr hyx).ne']; norm_num
  by_cases hzy : z = y
  · subst hzy; rw [show lam = 0 by dsimp only [lam]; simp]; norm_num
  let hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  let ptX : Set.Icc (0 : ℝ) 1 := ⟨x, hx⟩
  let ptY : Set.Icc (0 : ℝ) 1 := ⟨y, hy⟩
  let ptZ : Set.Icc (0 : ℝ) 1 := ⟨z, hz⟩
  have hXY : ptX ≠ ptY := fun h ↦ by have := congrArg Subtype.val h; linarith
  have hZX : ptZ ≠ ptX := fun h ↦ hzx (congrArg Subtype.val h)
  have hZY : ptZ ≠ ptY := fun h ↦ hzy (congrArg Subtype.val h)
  let S : Finset (Set.Icc (0 : ℝ) 1) := {ptX, ptY, ptZ}
  let qx : ℝ := 1 - p
  let qy : ℝ := p
  have hqx_pos : 0 < qx := sub_pos.mpr hp1
  let v : Set.Icc (0 : ℝ) 1 → ℝ := fun u ↦
    (if u = ptX then qx else 0) + (if u = ptY then qy else 0)
  let d : Set.Icc (0 : ℝ) 1 → ℝ := fun u ↦
    (if u = ptX then -lam else 0) + (if u = ptY then -(1 - lam) else 0) +
      (if u = ptZ then 1 else 0)
  let w : ℝ → Set.Icc (0 : ℝ) 1 → ℝ := fun t u ↦ v u + t * d u
  have hX_not : ptX ∉ ({ptY, ptZ} : Finset (Set.Icc (0 : ℝ) 1)) := by simp [hXY, hZX.symm]
  have hY_not : ptY ∉ ({ptZ} : Finset (Set.Icc (0 : ℝ) 1)) := by simp [hZY.symm]
  have h_sum_v : ∀ Φ : Set.Icc (0 : ℝ) 1 → ℝ,
      ∑ u ∈ S, v u * Φ u = qx * Φ ptX + qy * Φ ptY := fun Φ ↦ by
    dsimp only [S]
    rw [Finset.sum_insert hX_not, Finset.sum_insert hY_not, Finset.sum_singleton]
    simp only [v, ↓reduceIte, hXY, hXY.symm, hZX, hZY]
    ring
  have h_sum_d : ∀ Φ : Set.Icc (0 : ℝ) 1 → ℝ,
      ∑ u ∈ S, d u * Φ u = Φ ptZ - lam * Φ ptX - (1 - lam) * Φ ptY := fun Φ ↦ by
    dsimp only [S]
    rw [Finset.sum_insert hX_not, Finset.sum_insert hY_not, Finset.sum_singleton]
    simp only [d, ↓reduceIte, hXY, hXY.symm, hZX, hZX.symm, hZY, hZY.symm]
    ring
  let G : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := fun u₁ u₂ ↦
    g_km k m ((u₁ : ℝ) / k) ((u₂ : ℝ) / k)
  let H : Set.Icc (0 : ℝ) 1 → ℝ := fun u ↦ h_km k m ((u : ℝ) / k)
  let A : ℝ := mtF k m x y p z - lam * mtF k m x y p x - (1 - lam) * mtF k m x y p y
  let C : ℝ := ∑ u₁ ∈ S, ∑ u₂ ∈ S, d u₁ * d u₂ * G u₁ u₂
  let t0 : ℝ := min (qx / (|lam| + 1)) (qy / (|1 - lam| + 1))
  have ht0_pos : 0 < t0 := lt_min (div_pos hqx_pos (by positivity)) (div_pos hp0 (by positivity))
  have hpoly : ∀ t : ℝ, 0 < t → t ≤ t0 → 0 ≤ t * A + t ^ 2 * C := fun t ht_pos ht_le ↦ by
    have hw0 : ∀ u ∈ S, 0 ≤ w t u := fun u _ ↦ by
      dsimp only [w, v, d]
      by_cases h1 : u = ptX
      · subst h1; simp only [↓reduceIte, hXY, hZX.symm, add_zero]
        have hmul : t * |lam| ≤ qx := by
          have : t * (|lam| + 1) ≤ qx :=
            (le_div_iff₀ (by positivity)).mp (ht_le.trans (min_le_left _ _))
          linarith
        linarith [mul_le_mul_of_nonneg_left (le_abs_self lam) ht_pos.le]
      · by_cases h2 : u = ptY
        · subst h2; simp only [h1, ↓reduceIte, hZY.symm, zero_add, add_zero]
          have hmul : t * |1 - lam| ≤ qy := by
            have : t * (|1 - lam| + 1) ≤ qy :=
              (le_div_iff₀ (by positivity)).mp (ht_le.trans (min_le_right _ _))
            linarith
          linarith [mul_le_mul_of_nonneg_left (le_abs_self (1 - lam)) ht_pos.le]
        · by_cases h3 : u = ptZ
          · subst h3; simp only [h1, h2, ↓reduceIte, add_zero, zero_add, mul_one]; exact ht_pos.le
          · simp [h1, h2, h3]
    have hw1 : ∑ u ∈ S, w t u = 1 := by
      have hv1 : ∑ u ∈ S, v u = qx + qy := by simpa only [mul_one] using h_sum_v (fun _ ↦ 1)
      have hd0 : ∑ u ∈ S, d u = 0 := by
        have h := h_sum_d (fun _ ↦ 1); simp only [mul_one] at h; rw [h]; ring
      have hlin : (∑ u ∈ S, w t u) = (∑ u ∈ S, v u) + t * ∑ u ∈ S, d u := by
        simp only [w, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hlin, hv1, hd0, mul_zero, add_zero]; dsimp only [qx, qy]; ring
    have hmean_t : ∑ u ∈ S, w t u * (u : ℝ) = φ := by
      have hmv : ∑ u ∈ S, v u * (u : ℝ) = φ := by
        have h := h_sum_v (fun u ↦ (u : ℝ))
        dsimp only [qx, qy, ptX, ptY] at h; rw [h]; exact hmean
      have hmd : ∑ u ∈ S, d u * (u : ℝ) = 0 := by
        have h1 := h_sum_d (fun u ↦ (u : ℝ))
        have h2 : z - lam * x - (1 - lam) * y = 0 := by
          dsimp only [lam]; field_simp [(sub_pos.mpr hyx).ne']; ring
        dsimp only [ptX, ptY, ptZ] at h1; rw [h1, h2]
      have hlin : (∑ u ∈ S, w t u * (u : ℝ)) =
          (∑ u ∈ S, v u * (u : ℝ)) + t * ∑ u ∈ S, d u * (u : ℝ) := by
        simp only [w, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, hmv, hmd, mul_zero, add_zero]
    have hge : F_km k m (twoPointProb x y p hx hy hp_mem) ≤
        F_km k m (finCombProb S (w t) hw0 hw1) := hmin (finCombProb_mem_M_phi hw0 hw1 hmean_t)
    have hcontG : Continuous fun q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ G q.1 q.2 :=
      (continuous_g_km k m).comp
        (((continuous_subtype_val.comp continuous_fst).div_const _).prodMk
          ((continuous_subtype_val.comp continuous_snd).div_const _))
    have hF_t : F_km k m (finCombProb S (w t) hw0 hw1) =
        (∑ u₁ ∈ S, ∑ u₂ ∈ S, w t u₁ * w t u₂ * G u₁ u₂) - ∑ u ∈ S, w t u * H u := by
      rw [F_km_apply, integral_prod_finCombProb hw0 hw1 hw0 hw1 hcontG,
        integral_finCombProb (f := H) hw0 hw1
          ((continuous_h_km k m).comp (continuous_subtype_val.div_const _))]
    have hF_0 : F_km k m (twoPointProb x y p hx hy hp_mem) =
        (∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * v u₂ * G u₁ u₂) - ∑ u ∈ S, v u * H u := by
      rw [F_km_twoPointProb k m hx hy hp_mem]
      have hGG : (∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * v u₂ * G u₁ u₂) =
          qx ^ 2 * G ptX ptX + 2 * qy * qx * G ptX ptY + qy ^ 2 * G ptY ptY := by
        have h1 : ∀ u₁ ∈ S, (∑ u₂ ∈ S, v u₁ * v u₂ * G u₁ u₂) =
            v u₁ * (qx * G u₁ ptX + qy * G u₁ ptY) := fun u₁ _ ↦ by
          rw [← h_sum_v (fun u₂ ↦ G u₁ u₂), Finset.mul_sum]
          exact Finset.sum_congr rfl fun u₂ _ ↦ by ring
        rw [Finset.sum_congr rfl h1, h_sum_v (fun u₁ ↦ qx * G u₁ ptX + qy * G u₁ ptY),
          show G ptY ptX = G ptX ptY from g_km_symm k m _ _]
        ring
      rw [hGG, h_sum_v H]
    have hlin_t : 2 * (∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * d u₂ * G u₁ u₂) - ∑ u ∈ S, d u * H u = A := by
      have hswap : (∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * d u₂ * G u₁ u₂) =
          ∑ u₂ ∈ S, d u₂ * (qx * G ptX u₂ + qy * G ptY u₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [← h_sum_v (fun u₁ ↦ G u₁ u₂), Finset.mul_sum]
        exact Finset.sum_congr rfl fun u₁ _ ↦ by ring
      rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib,
        show (∑ x_1 ∈ S, (2 * (d x_1 * (qx * G ptX x_1 + qy * G ptY x_1)) - d x_1 * H x_1)) =
          ∑ u₂ ∈ S, d u₂ * (2 * (qx * G ptX u₂ + qy * G ptY u₂) - H u₂) from
          Finset.sum_congr rfl fun _ _ ↦ by ring,
        h_sum_d (fun u₂ ↦ 2 * (qx * G ptX u₂ + qy * G ptY u₂) - H u₂)]
      dsimp only [A, mtF, G, H, ptX, ptY, ptZ, qx, qy]
    have hsym : (∑ u₁ ∈ S, ∑ u₂ ∈ S, d u₁ * v u₂ * G u₁ u₂) =
        ∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * d u₂ * G u₁ u₂ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ by
        dsimp only [G]; rw [g_km_symm k m ((u₂ : ℝ) / k) ((u₁ : ℝ) / k)]; ring
    have hquad : (∑ u₁ ∈ S, ∑ u₂ ∈ S, w t u₁ * w t u₂ * G u₁ u₂) -
        (∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * v u₂ * G u₁ u₂) =
        t * (2 * (∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * d u₂ * G u₁ u₂)) + t ^ 2 * C := by
      have hexp : ∀ u₁ u₂ : Set.Icc (0 : ℝ) 1,
          w t u₁ * w t u₂ * G u₁ u₂ - v u₁ * v u₂ * G u₁ u₂ =
            t * (v u₁ * d u₂ * G u₁ u₂) + t * (d u₁ * v u₂ * G u₁ u₂) +
              t ^ 2 * (d u₁ * d u₂ * G u₁ u₂) := fun _ _ ↦ by dsimp only [w]; ring
      rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib, hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [C]; rw [hsym]; ring
    have hlin_h : (∑ u ∈ S, w t u * H u) - ∑ u ∈ S, v u * H u = t * ∑ u ∈ S, d u * H u := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; ring
    have hdiff : F_km k m (finCombProb S (w t) hw0 hw1) -
        F_km k m (twoPointProb x y p hx hy hp_mem) = t * A + t ^ 2 * C := by
      rw [hF_t, hF_0, ← hlin_t]
      calc ((∑ u₁ ∈ S, ∑ u₂ ∈ S, w t u₁ * w t u₂ * G u₁ u₂) - ∑ u ∈ S, w t u * H u) -
            ((∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * v u₂ * G u₁ u₂) - ∑ u ∈ S, v u * H u)
          = ((∑ u₁ ∈ S, ∑ u₂ ∈ S, w t u₁ * w t u₂ * G u₁ u₂) -
              (∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * v u₂ * G u₁ u₂)) -
            ((∑ u ∈ S, w t u * H u) - ∑ u ∈ S, v u * H u) := by ring
        _ = (t * (2 * (∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * d u₂ * G u₁ u₂)) + t ^ 2 * C) -
            t * (∑ u ∈ S, d u * H u) := by rw [hquad, hlin_h]
        _ = t * (2 * (∑ u₁ ∈ S, ∑ u₂ ∈ S, v u₁ * d u₂ * G u₁ u₂) - ∑ u ∈ S, d u * H u) +
            t ^ 2 * C := by ring
    linarith [hge, hdiff]
  by_contra hA_neg
  push Not at hA_neg
  let t1 : ℝ := min t0 (-A / (2 * (|C| + 1)))
  have ht1_pos : 0 < t1 := lt_min ht0_pos (div_pos (neg_pos.mpr hA_neg) (by positivity))
  have hpoly1 := hpoly t1 ht1_pos (min_le_left _ _)
  have hmul : t1 * (2 * (|C| + 1)) ≤ -A := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hC_bound : t1 * C ≤ -A / 2 := by
    have := mul_le_mul_of_nonneg_left (le_abs_self C) ht1_pos.le
    linarith [show 2 * (t1 * |C|) ≤ t1 * (2 * (|C| + 1)) by nlinarith]
  have hpos_sum : 0 ≤ A + t1 * C := by
    nlinarith [show t1 * A + t1 ^ 2 * C = t1 * (A + t1 * C) by ring]
  linarith

/-- If `k ≥ 3`, `φ < 1 / 2`, and `twoPointProb x y p` (`0 < p < 1`, `y < x`) with mean `φ`
minimizes `F_{k,m}` on `M_φ`, then `y = 0` or `x = 1`. -/
theorem measuretypes {k m : ℕ} (hk : 3 ≤ k) {φ x y p : ℝ} (hφ1 : φ < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hyx : y < x) (hmean : (1 - p) * x + p * y = φ)
    (hmin : IsMinOn (F_km k m) (M_phi φ) (twoPointProb x y p hx hy ⟨hp0.le, hp1.le⟩)) :
    y = 0 ∨ x = 1 := by
  by_contra hneither
  push Not at hneither
  have hy_pos : 0 < y := lt_of_le_of_ne hy.1 hneither.1.symm
  have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hneither.2
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy_pos.trans hyx, hx_lt1⟩
  have hy_oo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy_pos, hyx.trans hx_lt1⟩
  let slope0 : ℝ := (mtF k m x y p x - mtF k m x y p y) / (x - y)
  let ψ : ℝ → ℝ := fun s ↦ mtF k m x y p s - (mtF k m x y p y + slope0 * (s - y))
  let ψp : ℝ → ℝ := fun s ↦ mtFp k m φ x y p s - slope0
  have hψ_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ s := fun s hs ↦ by
    have hineq := variational_ineq_twoPoint hx hy hp0 hp1 hyx hmean hmin hs
    have heq : ψ s = mtF k m x y p s - ((s - y) / (x - y)) * mtF k m x y p x -
        (1 - (s - y) / (x - y)) * mtF k m x y p y := by
      dsimp only [ψ, slope0]; field_simp [(sub_pos.mpr hyx).ne']; ring
    linarith [hineq, heq]
  have hψy : ψ y = 0 := by dsimp only [ψ]; ring
  have hψx : ψ x = 0 := by dsimp only [ψ, slope0]; field_simp [(sub_pos.mpr hyx).ne']; ring
  have hψ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψp s) s := fun s hs ↦ by
    have hd := hasDerivAt_mtF (m := m) hk hx_oo hy_oo hs hmean
    have hl : HasDerivAt (fun t : ℝ ↦ mtF k m x y p y + slope0 * (t - y)) slope0 s := by
      simpa using (((hasDerivAt_id' s).sub_const y).const_mul slope0).const_add (mtF k m x y p y)
    exact hd.sub hl
  have hloc_y : IsLocalMin ψ y := Filter.Eventually.mono (Icc_mem_nhds hy_oo.1 hy_oo.2)
    fun s hs ↦ hψy.symm ▸ hψ_nonneg s hs
  have hloc_x : IsLocalMin ψ x := Filter.Eventually.mono (Icc_mem_nhds hx_oo.1 hx_oo.2)
    fun s hs ↦ hψx.symm ▸ hψ_nonneg s hs
  have hfp_eq : mtFp k m φ x y p y = mtFp k m φ x y p x := by
    have hy0 : ψp y = 0 := hloc_y.hasDerivAt_eq_zero (hψ_deriv y hy_oo)
    have hx0 : ψp x = 0 := hloc_x.hasDerivAt_eq_zero (hψ_deriv x hx_oo)
    dsimp only [ψp] at hy0 hx0; linarith
  have hfpp_x_nonneg : 0 ≤ mtFpp k φ x y p x :=
    second_deriv_nonneg_of_isLocalMin hloc_x
      (Filter.Eventually.mono (Ioo_mem_nhds hx_oo.1 hx_oo.2) hψ_deriv)
      ((hasDerivAt_mtFp hk hx_oo hy_oo hx_oo hmean).sub_const slope0)
  obtain ⟨z₀, hz₀_yx, hz₀_zero⟩ := exists_hasDerivAt_eq_zero hyx
    (fun s hs ↦ (hasDerivAt_mtFp hk hx_oo hy_oo
      ⟨hy_pos.trans_le hs.1, hs.2.trans_lt hx_lt1⟩ hmean).continuousAt.continuousWithinAt)
    hfp_eq
    (fun s hs ↦ hasDerivAt_mtFp hk hx_oo hy_oo ⟨hy_pos.trans hs.1, hs.2.trans hx_lt1⟩ hmean)
  have hlt := strictAntiOn_s_mul_mtFpp hk hφ1 hx_oo hy_oo hp0 hp1
    ⟨hy_pos.trans hz₀_yx.1, hz₀_yx.2.trans hx_lt1⟩ hx_oo hz₀_yx.2
  dsimp only at hlt
  rw [hz₀_zero, mul_zero] at hlt
  linarith [mul_nonneg hx_oo.1.le hfpp_x_nonneg]

/-- Symmetric form of `measuretypes` without ordering `a` and `b`. -/
theorem measuretypes_symm {k m : ℕ} (hk : 3 ≤ k) {φ a b p : ℝ} (hφ1 : φ < 1 / 2)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hab : a ≠ b) (hmean : (1 - p) * a + p * b = φ)
    (hmin : IsMinOn (F_km k m) (M_phi φ) (twoPointProb a b p ha hb ⟨hp0.le, hp1.le⟩)) :
    a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [twoPointProb_swap a b p ha hb ⟨hp0.le, hp1.le⟩] at hmin
    rcases measuretypes hk hφ1 hb ha (sub_pos.mpr hp1) (sub_lt_self _ hp0) hlt
      (by linarith) hmin with ha0 | hb1
    · exact Or.inl ha0
    · exact Or.inr (Or.inr (Or.inr hb1))
  · rcases measuretypes hk hφ1 ha hb hp0 hp1 hgt hmean hmin with hb0 | ha1
    · exact Or.inr (Or.inr (Or.inl hb0))
    · exact Or.inr (Or.inl ha1)

/-- Three-type classification of a minimizer of `F_{k,m}` on `M_φ` for `k ≥ 3` and
`0 < φ < 1 / 2`. -/
theorem twoPointProb_min_dichotomy (k m : ℕ) (hk : 3 ≤ k) {φ : ℝ} (hφ0 : 0 < φ)
    (hφ1 : φ < 1 / 2) :
    let hφ_mem : φ ∈ Set.Icc (0 : ℝ) 1 := ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩
    ∃ ν ∈ M_phi φ, IsMinOn (F_km k m) (M_phi φ) ν ∧
      (ν = diracProb φ hφ_mem ∨
        (∃ x : ℝ, ∃ hx : x ∈ Set.Ioc φ 1,
          ν = twoPointProb 0 x (φ / x) ⟨le_rfl, zero_le_one⟩ ⟨hφ0.le.trans hx.1.le, hx.2⟩
            ⟨div_nonneg hφ0.le (hφ0.le.trans hx.1.le),
              (div_le_one (hφ0.trans hx.1)).mpr hx.1.le⟩) ∨
        (∃ x : ℝ, ∃ hx : x ∈ Set.Ico 0 φ,
          ν = twoPointProb x 1 ((φ - x) / (1 - x)) ⟨hx.1, hx.2.le.trans hφ_mem.2⟩
            ⟨zero_le_one, le_rfl⟩
            ⟨div_nonneg (sub_nonneg.mpr hx.2.le) (by linarith [hx.2, hφ1]),
              (div_le_one (by linarith [hx.2, hφ1])).mpr (by linarith [hx.1])⟩)) := by
  intro hφ_mem
  obtain ⟨a, b, p, ha, hb, hp, hmean, hmin⟩ := exists_twoPointProb_isMinOn_F_km k m hk hφ_mem
  let μ := twoPointProb a b p ha hb hp
  have hμ_mem : μ ∈ M_phi φ := twoPointProb_mem_M_phi ha hb hp hmean
  by_cases hp0 : p = 0
  · refine ⟨μ, hμ_mem, hmin, Or.inl ?_⟩
    have ha_eq : a = φ := by rw [hp0] at hmean; linarith
    dsimp only [μ]; subst hp0; rw [twoPointProb_zero]; congr 1
  by_cases hp1 : p = 1
  · refine ⟨μ, hμ_mem, hmin, Or.inl ?_⟩
    have hb_eq : b = φ := by rw [hp1] at hmean; linarith
    dsimp only [μ]; subst hp1; rw [twoPointProb_one]; congr 1
  by_cases hab : a = b
  · refine ⟨μ, hμ_mem, hmin, Or.inl ?_⟩
    have ha_eq : a = φ := by rw [← hab] at hmean; linarith [show (1 - p) * a + p * a = a by ring]
    dsimp only [μ]; subst hab; rw [twoPointProb_self]; congr 1
  have hp0_lt : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
  have hp1_lt : p < 1 := lt_of_le_of_ne hp.2 hp1
  have hord : ∃ x y q : ℝ, ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, ∃ hy : y ∈ Set.Icc (0 : ℝ) 1,
      ∃ hq0 : 0 < q, ∃ hq1 : q < 1, y < x ∧ (1 - q) * x + q * y = φ ∧
      μ = twoPointProb x y q hx hy ⟨hq0.le, hq1.le⟩ := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨b, a, 1 - p, hb, ha, sub_pos.mpr hp1_lt, sub_lt_self _ hp0_lt, hlt,
        by linarith, twoPointProb_swap a b p ha hb hp⟩
    · exact ⟨a, b, p, ha, hb, hp0_lt, hp1_lt, hgt, hmean, rfl⟩
  obtain ⟨x, y, q, hx, hy, hq0, hq1, hyx, hmean', hμ_eq⟩ := hord
  change IsMinOn (F_km k m) (M_phi φ) μ at hmin
  rw [hμ_eq] at hmin hμ_mem
  rcases measuretypes hk hφ1 hx hy hq0 hq1 hyx hmean' hmin with rfl | rfl
  · refine ⟨_, hμ_mem, hmin, Or.inr (Or.inl ?_)⟩
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hx_pos : 0 < x := by linarith
    have hq_eq : 1 - q = φ / x := (eq_div_iff hx_pos.ne').mpr (by linarith)
    have hφx : φ < x := by
      linarith [mul_lt_mul_of_pos_right (sub_lt_self (1 : ℝ) hq0) hx_pos]
    refine ⟨x, ⟨hφx, hx.2⟩, ?_⟩
    rw [twoPointProb_swap x 0 q hx hy ⟨hq0.le, hq1.le⟩]
    simp only [hq_eq]
  · refine ⟨_, hμ_mem, hmin, Or.inr (Or.inr ?_)⟩
    have h1y_pos : 0 < 1 - y := sub_pos.mpr hyx
    have h1q_eq : 1 - q = (φ - y) / (1 - y) := (eq_div_iff h1y_pos.ne').mpr (by linarith)
    have hyφ : y < φ := sub_pos.mp ((div_pos_iff_of_pos_right h1y_pos).mp
      (h1q_eq ▸ sub_pos.mpr hq1))
    refine ⟨y, ⟨hy.1, hyφ⟩, ?_⟩
    rw [twoPointProb_swap 1 y q hx hy ⟨hq0.le, hq1.le⟩]
    simp only [h1q_eq]

/-- Reduction principle for positivity of `F_{k,m}` on `M_φ`: for `k ≥ 3` and `0 < φ < 1 / 2`,
positivity on Type I, Type II (`x ∈ (φ, 1]`), and Type III (`x ∈ [0, φ)`) measures implies
positivity of `F_{k,m} μ` for all `μ ∈ M_φ`. -/
theorem forall_F_km_pos_of_three_types {k m : ℕ} (hk : 3 ≤ k) {φ : ℝ} (hφ0 : 0 < φ)
    (hφ1 : φ < 1 / 2)
    (hI : 0 < F_km k m (diracProb φ ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩))
    (hII : ∀ x : ℝ, ∀ hx : x ∈ Set.Ioc φ 1,
      0 < F_km k m (twoPointProb 0 x (φ / x) ⟨le_rfl, zero_le_one⟩ ⟨hφ0.le.trans hx.1.le, hx.2⟩
        ⟨div_nonneg hφ0.le (hφ0.le.trans hx.1.le), (div_le_one (hφ0.trans hx.1)).mpr hx.1.le⟩))
    (hIII : ∀ x : ℝ, ∀ hx : x ∈ Set.Ico 0 φ,
      0 < F_km k m (twoPointProb x 1 ((φ - x) / (1 - x)) ⟨hx.1, hx.2.le.trans (by linarith)⟩
        ⟨zero_le_one, le_rfl⟩
        ⟨div_nonneg (sub_nonneg.mpr hx.2.le) (by linarith [hx.2, hφ1]),
          (div_le_one (by linarith [hx.2, hφ1])).mpr (by linarith [hx.1])⟩)) :
    ∀ μ ∈ M_phi φ, 0 < F_km k m μ := by
  obtain ⟨ν, _, hν_min, hν_cases⟩ := twoPointProb_min_dichotomy k m hk hφ0 hφ1
  have hν_pos : 0 < F_km k m ν := by
    rcases hν_cases with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact hI
    · exact hII x hx
    · exact hIII x hx
  exact fun μ hμ ↦ hν_pos.trans_le (hν_min hμ)

/-- Equivalent form of `forall_F_km_pos_of_three_types` using the Type III orientation
`twoPointProb 1 x ((1 - φ) / (1 - x))`. -/
theorem forall_F_km_pos_of_three_types' {k m : ℕ} (hk : 3 ≤ k) {φ : ℝ} (hφ0 : 0 < φ)
    (hφ1 : φ < 1 / 2)
    (hI : 0 < F_km k m (diracProb φ ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩))
    (hII : ∀ x : ℝ, ∀ hx : x ∈ Set.Ioc φ 1,
      0 < F_km k m (twoPointProb 0 x (φ / x) ⟨le_rfl, zero_le_one⟩ ⟨hφ0.le.trans hx.1.le, hx.2⟩
        ⟨div_nonneg hφ0.le (hφ0.le.trans hx.1.le), (div_le_one (hφ0.trans hx.1)).mpr hx.1.le⟩))
    (hIII : ∀ x : ℝ, ∀ hx : x ∈ Set.Ico 0 φ,
      0 < F_km k m (twoPointProb 1 x ((1 - φ) / (1 - x)) ⟨zero_le_one, le_rfl⟩
        ⟨hx.1, hx.2.le.trans (by linarith)⟩
        ⟨div_nonneg (by linarith) (by linarith [hx.2, hφ1]),
          (div_le_one (by linarith [hx.2, hφ1])).mpr (by linarith [hx.2])⟩)) :
    ∀ μ ∈ M_phi φ, 0 < F_km k m μ := by
  refine forall_F_km_pos_of_three_types hk hφ0 hφ1 hI hII fun x hx ↦ ?_
  rw [twoPointProb_typeIII_eq hx.1 hx.2.le (by linarith)]
  exact hIII x hx

end MeasureTypesProof

end Papers.arxiv_2305_19338
