module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Galganov, Andrii Ilienko, "Short
   cycles of random permutations with cycle weights: point processes approach",
   arXiv:2309.10721, https://arxiv.org/abs/2309.10721, DOI:
   https://doi.org/10.1016/j.spl.2024.110169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2309_10721.CycleWeightedPerm

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Positivity

/-!
# Concrete Cycle-Weight Models: Uniform, Ewens, and Fixed-Point Tilted

Verification of positive normalizations and the cycle-weight stability condition
$\lim_{n \to \infty} h_{n-1} / h_n = 1$ for concrete non-degenerate cycle-weight families
from Section 1 of Galganov--Ilienko (2024):

1. **Uniform weights** ($\theta_k = 1$, $h_n = 1$).
2. **Ewens random permutations** ($\theta_k = c > 0$, $h_{n+1} = \frac{c + n}{n + 1} h_n$).
3. **Fixed-point tilted permutations** ($\theta_1 = 2$, $\theta_k = 1$ for $k \ge 2$,
   $h_n = \sum_{j=0}^n \frac{1}{j!} \to \mathrm{e}$).

## Main declarations

- `cycleWeightStable_const_one`: stability for uniform random permutations.
- `cycleWeightNorm_const_succ`, `cycleWeightStable_ewens`:
  Ewens normalization recurrence and stability for any $c > 0$.
- `cycleWeightNorm_tilted_fixedPoints`,
  `cycleWeightStable_tilted_fixedPoints`: closed-form normalization and
  stability for fixed-point tilted cycle weights.
- `isEquivalent_contains_one_and_twoThree_ewens`: concrete `r = 2` (`(1)` and `(2, 3)`)
  asymptotic equivalence for Ewens random permutations ($c > 0$).

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Section 1 (`\eqref{eq:dist}`, `\eqref{eq:stab}`, Lemma `\ref{lem:Pcycles}`, uniform and Ewens
  examples): `cycleWeightStable_const_one`, `cycleWeightNorm_const_succ`,
  `cycleWeightStable_ewens`, `cycleWeightStable_tilted_fixedPoints`,
  `isEquivalent_contains_one_and_twoThree_ewens`.

-/

@[expose] public section

noncomputable section

open Equiv Equiv.Perm Filter Finset Function Topology
open scoped BigOperators Nat NNReal

namespace Papers.arxiv_2309_10721

section CycleWeightModels

private lemma card_multiset_eq_sum_count (s : Multiset ℕ) {t : Finset ℕ} (hs : ∀ k ∈ s, k ∈ t) :
    s.card = ∑ k ∈ t, s.count k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ t := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.card_cons, ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)]
    simp [Multiset.count_cons, Finset.sum_add_distrib, ha]

private lemma prod_cycleCount_succ_card {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (c : ℝ≥0) :
    cycleWeight (fun _ ↦ c) σ = c ^ totalCycleCount σ := by
  rw [cycleWeight_def]
  have h1 : ∏ k ∈ Finset.Icc 1 (Fintype.card α), c ^ cycleCount σ k =
      c ^ ∑ k ∈ Finset.Icc 1 (Fintype.card α), cycleCount σ k := by
    rw [← Finset.prod_pow_eq_pow_sum]
  rw [h1]
  congr 1
  rw [totalCycleCount_eq_card_cycleType_add_fixedPointCount]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hc0 | hcpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hc0
    have : Subsingleton (Perm α) := inferInstance
    rw [Subsingleton.elim σ 1]
    simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hcpos⟩), cycleCount_one,
      add_comm]
    congr 1
    have hcongr : ∑ k ∈ (Finset.Icc 1 (Fintype.card α)).erase 1, cycleCount σ k =
        ∑ k ∈ Finset.Icc 2 (Fintype.card α), σ.cycleType.count k := by
      refine Finset.sum_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h)
        (fun k hk ↦ ⟨k, ?_, rfl⟩) (fun k hk ↦ cycleCount_of_ne_one σ (Finset.mem_erase.mp hk).1)
      · have hk' := Finset.mem_erase.mp hk
        have hkIcc := Finset.mem_Icc.mp hk'.2
        exact Finset.mem_Icc.mpr ⟨by omega, hkIcc.2⟩
      · have hkIcc := Finset.mem_Icc.mp hk
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hkIcc.2⟩⟩
    rw [hcongr]
    exact (card_multiset_eq_sum_count σ.cycleType fun k hk ↦
      Finset.mem_Icc.mpr ⟨two_le_of_mem_cycleType hk,
        (Multiset.le_sum_of_mem hk).trans σ.sum_cycleType_le⟩).symm

private lemma ne_zero_subtypePerm_iff {n : ℕ} {σ : Perm (Fin (n + 1))} (h0 : σ 0 = 0)
    (z : Fin (n + 1)) : σ z ≠ 0 ↔ z ≠ 0 :=
  ⟨fun hz h0z ↦ hz ((congrArg σ h0z).trans h0),
    fun hz h0σ ↦ hz (σ.injective (h0σ.trans h0.symm))⟩

private lemma sameCycle_permCongr_mod {α β : Type*} (e : α ≃ β) (σ : Perm α) (x y : α) :
    (Equiv.permCongr e σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  have hinv (w : α) : (Equiv.permCongr e σ)⁻¹ (e w) = e (σ⁻¹ w) := by
    apply (Equiv.permCongr e σ).injective
    change (Equiv.permCongr e σ) ((Equiv.permCongr e σ).symm (e w)) = _
    rw [Equiv.apply_symm_apply, Equiv.permCongr_apply, e.symm_apply_apply]
    exact congrArg e (σ.apply_symm_apply w).symm
  have hpow (m : ℤ) (z : α) : ((Equiv.permCongr e σ) ^ m) (e z) = e ((σ ^ m) z) := by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one, ih, Equiv.permCongr_apply,
        e.symm_apply_apply, zpow_add, Perm.mul_apply, zpow_one]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, Perm.mul_apply, zpow_neg_one, ih, hinv,
        zpow_add, Perm.mul_apply, zpow_neg_one]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, e.injective (hm ▸ (hpow m x).symm)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, hpow m x⟩

private lemma totalCycleCount_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (τ : Perm α) :
    (totalCycleCount (Equiv.permCongr e τ)) = totalCycleCount τ := by
  rw [← natCard_quotient_sameCycle, ← natCard_quotient_sameCycle]
  refine Nat.card_congr
    { toFun := Quotient.lift (fun z ↦ Quotient.mk (SameCycle.setoid τ) (e.symm z)) fun a b h ↦ by
        rw [← e.apply_symm_apply a, ← e.apply_symm_apply b] at h
        exact Quotient.sound ((sameCycle_permCongr_mod e τ _ _).mp h)
      invFun := Quotient.lift (fun z ↦ Quotient.mk (SameCycle.setoid (Equiv.permCongr e τ)) (e z))
        fun a b h ↦ Quotient.sound ((sameCycle_permCongr_mod e τ a b).mpr h)
      left_inv := Quotient.ind fun z ↦ by simp
      right_inv := Quotient.ind fun z ↦ by simp }

private lemma sameCycle_splice_iff {n : ℕ} (y : {z : Fin (n + 1) // z ≠ 0})
    (τ : Perm {z : Fin (n + 1) // z ≠ 0}) (u v : {z : Fin (n + 1) // z ≠ 0}) :
    (Equiv.swap 0 y.1 * Equiv.Perm.ofSubtype τ).SameCycle u.1 v.1 ↔ τ.SameCycle u v := by
  let σ : Perm (Fin (n + 1)) := Equiv.swap 0 y.1 * Equiv.Perm.ofSubtype τ
  let proj : Fin (n + 1) → Quotient (SameCycle.setoid τ) := fun w ↦
    if hw : w = 0 then Quotient.mk (SameCycle.setoid τ) y
    else Quotient.mk (SameCycle.setoid τ) ⟨w, hw⟩
  have hstep_ne (z : {z : Fin (n + 1) // z ≠ 0}) (hz : τ z ≠ y) :
      σ z.1 = (τ z).1 := by
    dsimp only [σ, Perm.mul_apply]
    rw [ofSubtype_apply_of_mem (p := (· ≠ 0)) τ z.2]
    exact Equiv.swap_apply_of_ne_of_ne (τ z).2 (Subtype.coe_ne_coe.mpr hz)
  have hstep_eq (z : {z : Fin (n + 1) // z ≠ 0}) (hz : τ z = y) :
      σ z.1 = 0 := by
    dsimp only [σ, Perm.mul_apply]
    rw [ofSubtype_apply_of_mem (p := (· ≠ 0)) τ z.2, hz, Equiv.swap_apply_right]
  have hstep_zero : σ 0 = y.1 := by
    dsimp only [σ, Perm.mul_apply]
    rw [ofSubtype_apply_of_not_mem (p := (· ≠ 0)) τ (not_not.mpr rfl), Equiv.swap_apply_left]
  have hproj_step (w : Fin (n + 1)) : proj (σ w) = proj w := by
    by_cases hw : w = 0
    · subst hw; simp [proj, hstep_zero, y.2]
    · let z : {z : Fin (n + 1) // z ≠ 0} := ⟨w, hw⟩
      by_cases hτ : τ z = y
      · have hs : σ w = 0 := hstep_eq z hτ
        simp only [proj, dite_eq_left hs, dite_eq_right hw]
        exact Quotient.sound (by
          rw [← hτ]; exact (sameCycle_apply_right.mpr (SameCycle.refl _ _)).symm)
      · have hs : σ w = (τ z).1 := hstep_ne z hτ
        simp only [proj, hs, dite_eq_right (τ z).2, dite_eq_right hw]
        exact Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))
  have hproj_inv (w : Fin (n + 1)) : proj (σ⁻¹ w) = proj w := by
    have h := hproj_step (σ⁻¹ w)
    have hss : σ (σ⁻¹ w) = w := by simp
    rw [hss] at h
    exact h.symm
  have hproj_zpow (m : ℤ) (w : Fin (n + 1)) : proj ((σ ^ m) w) = proj w := by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one, hproj_step, ih]
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, Perm.mul_apply, zpow_neg_one,
        hproj_inv, ih]
  constructor
  · rintro ⟨m, hm⟩
    have hq : proj v.1 = proj u.1 := hm ▸ hproj_zpow m u.1
    exact Quotient.exact (by simpa [proj, dite_eq_right v.2, dite_eq_right u.2] using hq.symm)
  · intro h
    obtain ⟨m, rfl⟩ := h
    have hf_to (a : {z : Fin (n + 1) // z ≠ 0}) : σ.SameCycle a.1 (τ a).1 := by
      by_cases hτ : τ a = y
      · exact ⟨2, by rw [zpow_two, Perm.mul_apply, hstep_eq a hτ, hstep_zero, ← hτ]⟩
      · exact ⟨1, by simp [hstep_ne a hτ]⟩
    induction m using Int.induction_on with
    | zero => simp [SameCycle.rfl]
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one]
      exact ih.trans (hf_to ((τ ^ (k : ℤ)) u))
    | pred k ih =>
      have hk := hf_to ((τ ^ (-(k : ℤ) - 1)) u)
      rw [← Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring] at hk
      exact ih.trans hk.symm

private lemma totalCycleCount_splice {n : ℕ} (y : {z : Fin (n + 1) // z ≠ 0})
    (τ : Perm {z : Fin (n + 1) // z ≠ 0}) :
    (totalCycleCount (Equiv.swap 0 y.1 * Equiv.Perm.ofSubtype τ)) = totalCycleCount τ := by
  let σ : Perm (Fin (n + 1)) := Equiv.swap 0 y.1 * Equiv.Perm.ofSubtype τ
  have hzero_same : σ.SameCycle 0 y.1 := ⟨1, by
    simp [σ, ofSubtype_apply_of_not_mem (p := (· ≠ 0)) τ (not_not.mpr rfl)]⟩
  rw [← natCard_quotient_sameCycle, ← natCard_quotient_sameCycle]
  refine Nat.card_congr
    { toFun := Quotient.lift (fun w ↦
        if hw : w = 0 then Quotient.mk (SameCycle.setoid τ) y
        else Quotient.mk (SameCycle.setoid τ) ⟨w, hw⟩) fun w₁ w₂ hw ↦ by
        by_cases h1 : w₁ = 0 <;> by_cases h2 : w₂ = 0
        · simp [h1, h2]
        · rw [dite_eq_left h1, dite_eq_right h2]
          rw [h1] at hw
          exact Quotient.sound
            ((sameCycle_splice_iff y τ y ⟨w₂, h2⟩).mp (hzero_same.symm.trans hw))
        · rw [dite_eq_right h1, dite_eq_left h2]
          rw [h2] at hw
          exact Quotient.sound ((sameCycle_splice_iff y τ ⟨w₁, h1⟩ y).mp (hw.trans hzero_same))
        · rw [dite_eq_right h1, dite_eq_right h2]
          exact Quotient.sound ((sameCycle_splice_iff y τ ⟨w₁, h1⟩ ⟨w₂, h2⟩).mp hw)
      invFun := Quotient.lift (fun z ↦ Quotient.mk (SameCycle.setoid σ) z.1) fun z₁ z₂ hz ↦
        Quotient.sound ((sameCycle_splice_iff y τ z₁ z₂).mpr hz)
      left_inv := Quotient.ind fun w ↦ by
        rw [Quotient.lift_mk]
        by_cases hw : w = 0
        · rw [dite_eq_left hw, Quotient.lift_mk, hw]
          exact Quotient.sound hzero_same.symm
        · rw [dite_eq_right hw, Quotient.lift_mk]
      right_inv := Quotient.ind fun z ↦ by
        rw [Quotient.lift_mk, Quotient.lift_mk, dite_eq_right z.2] }

private lemma totalCycleCount_fix_zero {n : ℕ} (σ : Perm (Fin (n + 1))) (h0 : σ 0 = 0) :
    totalCycleCount σ =
      totalCycleCount (σ.subtypePerm (p := (· ≠ 0)) (ne_zero_subtypePerm_iff h0)) + 1 := by
  let τ := σ.subtypePerm (p := (· ≠ 0)) (ne_zero_subtypePerm_iff h0)
  rw [← natCard_quotient_sameCycle, ← natCard_quotient_sameCycle]
  let q0 : Quotient (SameCycle.setoid σ) := Quotient.mk (SameCycle.setoid σ) 0
  have heq : Quotient (SameCycle.setoid σ) ≃ Option (Quotient (SameCycle.setoid τ)) :=
    { toFun := Quotient.lift (fun w ↦
        if hw : w = 0 then none
        else some (Quotient.mk (SameCycle.setoid τ) ⟨w, hw⟩)) fun w₁ w₂ hw ↦ by
        by_cases h1 : w₁ = 0 <;> by_cases h2 : w₂ = 0
        · simp [h1, h2]
        · have hw1 : Function.IsFixedPt σ w₁ := by rw [Function.IsFixedPt, h1, h0]
          exact absurd (h1 ▸ (hw.eq_of_left hw1).symm) h2
        · have hw2 : Function.IsFixedPt σ w₂ := by rw [Function.IsFixedPt, h2, h0]
          exact absurd (h2 ▸ (hw.symm.eq_of_left hw2).symm) h1
        · rw [dite_eq_right h1, dite_eq_right h2]
          exact congrArg some (Quotient.sound (sameCycle_subtypePerm.mpr hw))
      invFun := fun o ↦ Option.elim o q0 (Quotient.lift
        (fun z : {z : Fin (n + 1) // z ≠ 0} ↦ Quotient.mk (SameCycle.setoid σ) z.1)
        fun _ _ hz ↦ Quotient.sound (sameCycle_subtypePerm.mp hz))
      left_inv := Quotient.ind fun w ↦ by
        rw [Quotient.lift_mk]
        by_cases hw : w = 0
        · rw [dite_eq_left hw, hw]; rfl
        · rw [dite_eq_right hw]; rfl
      right_inv := fun o ↦ by
        cases o with
        | none => rfl
        | some q =>
          induction q using Quotient.ind with
          | _ z =>
            dsimp only
            rw [Option.elim_some, Quotient.lift_mk, Quotient.lift_mk, dite_eq_right z.2] }
  have : Finite (Quotient (SameCycle.setoid τ)) :=
    Finite.of_surjective _ fun q ↦ Quotient.exists_rep q
  rw [Nat.card_congr heq, Finite.card_option]

private lemma sum_pow_totalCycleCount_succ (c : ℝ≥0) (n : ℕ) :
    ∑ σ : Perm (Fin (n + 1)), c ^ totalCycleCount σ =
      (c + n) * ∑ τ : Perm (Fin n), c ^ totalCycleCount τ := by
  classical
  have hcompl : Fintype.card {z : Fin (n + 1) // z ≠ 0} = n := by
    rw [Fintype.card_of_subtype ({0}ᶜ : Finset (Fin (n + 1))) (by simp), Finset.card_compl,
      Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
  let eCompl : {z : Fin (n + 1) // z ≠ 0} ≃ Fin n := Fintype.equivFinOfCardEq hcompl
  have hsum_compl : ∑ τ : Perm {z : Fin (n + 1) // z ≠ 0}, c ^ totalCycleCount τ =
      ∑ τ : Perm (Fin n), c ^ totalCycleCount τ :=
    Fintype.sum_equiv (Equiv.permCongr eCompl) _ _ fun τ ↦ by rw [totalCycleCount_permCongr]
  have hsplit : ∑ σ : Perm (Fin (n + 1)), c ^ totalCycleCount σ =
      (∑ σ ∈ Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ 0 = 0, c ^ totalCycleCount σ) +
      (∑ σ ∈ Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ 0 ≠ 0, c ^ totalCycleCount σ) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Perm (Fin (n + 1)) ↦ σ 0 = 0) _).symm
  have hfix : (∑ σ ∈ Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ 0 = 0,
        c ^ totalCycleCount σ) =
      c * ∑ τ : Perm {z : Fin (n + 1) // z ≠ 0}, c ^ totalCycleCount τ := by
    let eqvFix : {σ : Perm (Fin (n + 1)) // σ 0 = 0} ≃ Perm {z : Fin (n + 1) // z ≠ 0} :=
      { toFun := fun ⟨σ, h0⟩ ↦ σ.subtypePerm (p := (· ≠ 0)) (ne_zero_subtypePerm_iff h0)
        invFun := fun τ ↦ ⟨Equiv.Perm.ofSubtype τ,
          ofSubtype_apply_of_not_mem (p := (· ≠ 0)) τ (not_not.mpr rfl)⟩
        left_inv := fun ⟨σ, h0⟩ ↦ Subtype.ext <| Perm.ext fun z ↦ by
          by_cases hz : z = 0
          · subst hz; rw [h0, ofSubtype_apply_of_not_mem (p := (· ≠ 0)) _ (not_not.mpr rfl)]
          · rw [ofSubtype_apply_of_mem (p := (· ≠ 0)) _ hz]; rfl
        right_inv := fun τ ↦ Perm.ext fun z ↦ Subtype.ext (by simp) }
    refine (Finset.sum_bij
      (g := fun τ : Perm {z : Fin (n + 1) // z ≠ 0} ↦ c * c ^ totalCycleCount τ)
      (fun σ hσ ↦ eqvFix ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ h1 σ₂ h2 heq ↦ congrArg Subtype.val (eqvFix.injective heq))
      (fun τ _ ↦ ⟨(eqvFix.symm τ).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqvFix.symm τ).2⟩,
        by simp⟩)
      (fun σ hσ ↦ ?_)).trans ?_
    · rw [totalCycleCount_fix_zero σ (Finset.mem_filter.mp hσ).2, pow_succ']
      rfl
    · rw [← Finset.mul_sum]
  have hmove : (∑ σ ∈ Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ 0 ≠ 0,
        c ^ totalCycleCount σ) =
      (n : ℝ≥0) * ∑ τ : Perm {z : Fin (n + 1) // z ≠ 0}, c ^ totalCycleCount τ := by
    let eqvMove : {σ : Perm (Fin (n + 1)) // σ 0 ≠ 0} ≃
        {z : Fin (n + 1) // z ≠ 0} × Perm {z : Fin (n + 1) // z ≠ 0} :=
      { toFun := fun ⟨σ, hne⟩ ↦ ⟨⟨σ 0, hne⟩,
          (Equiv.swap 0 (σ 0) * σ).subtypePerm (p := (· ≠ 0))
            (ne_zero_subtypePerm_iff (by rw [Perm.mul_apply, Equiv.swap_apply_right]))⟩
        invFun := fun ⟨y, τ⟩ ↦ ⟨Equiv.swap 0 y.1 * Equiv.Perm.ofSubtype τ, by
          simp [Perm.mul_apply, ofSubtype_apply_of_not_mem (p := (· ≠ 0)) τ (not_not.mpr rfl), y.2]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| Perm.ext fun z ↦ by
          dsimp only
          by_cases hz : z = 0
          · subst hz
            rw [Perm.mul_apply, ofSubtype_apply_of_not_mem (p := (· ≠ 0)) _ (not_not.mpr rfl),
              Equiv.swap_apply_left]
          · rw [Perm.mul_apply, ofSubtype_apply_of_mem (p := (· ≠ 0)) _ hz]
            simp only [subtypePerm_apply, Perm.mul_apply, Equiv.swap_apply_self]
        right_inv := fun ⟨y, τ⟩ ↦ by
          have hs0 : (Equiv.swap 0 y.1 * Equiv.Perm.ofSubtype τ) 0 = y.1 := by
            simp [Perm.mul_apply, ofSubtype_apply_of_not_mem (p := (· ≠ 0)) τ (not_not.mpr rfl)]
          refine Prod.ext (Subtype.ext hs0) (Perm.ext fun z ↦ Subtype.ext ?_)
          dsimp only
          rw [subtypePerm_apply]
          dsimp only
          rw [hs0, Perm.mul_apply, Perm.mul_apply, ofSubtype_apply_of_mem (p := (· ≠ 0)) τ z.2,
            Equiv.swap_apply_self] }
    refine (Finset.sum_bij
      (g := fun p : {z : Fin (n + 1) // z ≠ 0} × Perm {z : Fin (n + 1) // z ≠ 0} ↦
        c ^ totalCycleCount p.2)
      (fun σ hσ ↦ eqvMove ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ h1 σ₂ h2 heq ↦ congrArg Subtype.val (eqvMove.injective heq))
      (fun p _ ↦ ⟨(eqvMove.symm p).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqvMove.symm p).2⟩,
        by simp⟩)
      (fun σ hσ ↦ ?_)).trans ?_
    · have hs := totalCycleCount_splice (eqvMove ⟨σ, (Finset.mem_filter.mp hσ).2⟩).1
        (eqvMove ⟨σ, (Finset.mem_filter.mp hσ).2⟩).2
      have heq : Equiv.swap 0 (eqvMove ⟨σ, (Finset.mem_filter.mp hσ).2⟩).1.1 *
          Equiv.Perm.ofSubtype (eqvMove ⟨σ, (Finset.mem_filter.mp hσ).2⟩).2 = σ :=
        congrArg Subtype.val (eqvMove.symm_apply_apply ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
      rw [heq] at hs
      rw [hs]
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, hcompl, nsmul_eq_mul]
  rw [hsplit, hfix, hmove, hsum_compl]
  ring

/-- Uniform weights `θ _ = 1` are stable with positive normalization `1`. -/
theorem cycleWeightStable_const_one : CycleWeightStable (fun _ ↦ 1) := by
  simp only [cycleWeightStable_def, cycleWeightNorm_const_one, NNReal.coe_one, div_one]
  exact tendsto_const_nhds

/-- Ewens cycle-weight recurrence: for `θ _ = c`, `h_{n+1} = ((c + n) / (n + 1)) * h_n`. -/
theorem cycleWeightNorm_const_succ (c : ℝ≥0) (n : ℕ) :
    cycleWeightNorm (fun _ ↦ c) (n + 1) =
      ((c + (n : ℝ≥0)) / ((n + 1 : ℕ) : ℝ≥0)) * cycleWeightNorm (fun _ ↦ c) n := by
  rw [cycleWeightNorm_def, cycleWeightNorm_def]
  simp_rw [prod_cycleCount_succ_card]
  rw [sum_pow_totalCycleCount_succ c n, Nat.factorial_succ, Nat.cast_mul]
  have h1 : (((n + 1 : ℕ) : ℝ≥0) * (n.factorial : ℝ≥0)) ≠ 0 := by positivity
  have hn1 : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, hn1, hnf]

/-- For Ewens cycle weights `θ _ = c` with `0 < c`, the normalization `h_n` is strictly positive
for all `n : ℕ` and satisfies the stability condition. -/
theorem cycleWeightStable_ewens {c : ℝ≥0} (hc : 0 < c) :
    (∀ n, 0 < cycleWeightNorm (fun _ ↦ c) n) ∧ CycleWeightStable (fun _ ↦ c) := by
  have hpos : ∀ n, 0 < cycleWeightNorm (fun _ ↦ c) n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [cycleWeightNorm_const_succ]
      positivity
  refine ⟨hpos, ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((c : ℝ) + ((n - 1 : ℕ) : ℝ))))
      Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((c : ℝ) / (n : ℝ) + ((n - 1 : ℕ) : ℝ) / (n : ℝ)))
        Filter.atTop (𝓝 (1 / (0 + 1))) := by
      refine tendsto_const_nhds.div ?_ (by norm_num)
      refine Filter.Tendsto.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ?_
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp [hn0]
    rw [zero_add, div_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, cycleWeightNorm_const_succ]
  have hm_pos : 0 < (cycleWeightNorm (fun _ ↦ c) m : ℝ) := hpos m
  have hcm : (0 : ℝ) < (c : ℝ) + (m : ℝ) := by positivity
  simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast]
  field_simp [hm_pos.ne', hcm.ne']

/-- Exact normalization for fixed-point tilted weights `θ 1 = 2, θ (k ≥ 2) = 1`:
$h_n = \sum_{j=0}^n \frac{1}{j!}$. -/
theorem cycleWeightNorm_tilted_fixedPoints (n : ℕ) :
    cycleWeightNorm (fun k ↦ if k = 1 then 2 else 1) n =
      ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ≥0))⁻¹ := by
  let θ : ℕ → ℝ≥0 := fun k ↦ if k = 1 then 2 else 1
  have hw (σ : Perm (Fin n)) : cycleWeight θ σ = (2 : ℝ≥0) ^ σ.fixedPointCount := by
    rw [cycleWeight_def]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (Perm (Fin 0)) := inferInstance
      simp [Subsingleton.elim σ 1]
    · rw [Fintype.card_fin, ← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)]
      simp only [θ, ↓reduceIte, cycleCount_one]
      have h1 : ∏ k ∈ (Finset.Icc 1 n).erase 1, (if k = 1 then (2 : ℝ≥0) else 1) ^ cycleCount σ k =
          1 := Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
      rw [h1, mul_one]
  have htwo (σ : Perm (Fin n)) :
      (2 : ℝ≥0) ^ σ.fixedPointCount =
        ∑ S : Finset (Fin n), if S ⊆ σ.fixedPointFinset then (1 : ℝ≥0) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have heq : (Finset.univ.filter fun S : Finset (Fin n) ↦ S ⊆ σ.fixedPointFinset) =
        σ.fixedPointFinset.powerset := by ext S; simp
    rw [heq, Finset.card_powerset, fixedPointCount_def]
    norm_cast
  have hsum : ∑ σ : Perm (Fin n), cycleWeight θ σ =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ≥0) * ((n - j).factorial : ℝ≥0) := by
    simp_rw [hw, htwo]
    rw [Finset.sum_comm]
    have hinner (S : Finset (Fin n)) :
        (∑ σ : Perm (Fin n), if S ⊆ σ.fixedPointFinset then (1 : ℝ≥0) else 0) =
          ((n - #S).factorial : ℝ≥0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (Finset.univ.filter fun σ : Perm (Fin n) ↦ S ⊆ σ.fixedPointFinset) =
          Finset.univ.filter fun σ : Perm (Fin n) ↦ ∀ x ∈ S, σ x = id x := by
        ext σ; simp [Finset.subset_iff]
      rw [hsub]
      congr 1
      convert card_filter_eqOn_finset S id (_root_.Set.injOn_id _)
      rw [Fintype.card_fin]
    simp_rw [hinner]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
      (g := Finset.card)
      (fun S _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ #S = j),
        ((n - #S).factorial : ℝ≥0) = ((n - j).factorial : ℝ≥0) := fun S hS ↦ by
      rw [(Finset.mem_filter.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hpc : #((Finset.univ : Finset (Fin n)).powersetCard j) = n.choose j := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hpow : #(Finset.univ.filter fun S : Finset (Fin n) ↦ #S = j) = n.choose j := by
      rw [← hpc]; congr 1; ext S; simp
    rw [hpow, ← Nat.cast_mul, mul_comm, Nat.cast_mul]
  rw [cycleWeightNorm_def, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (n.choose j : ℝ≥0) * ((n - j).factorial : ℝ≥0) * ((j.factorial : ℝ≥0)) =
      (n.factorial : ℝ≥0) := by
    exact_mod_cast (by
      rw [mul_right_comm]
      exact Nat.choose_mul_factorial_mul_factorial hj_le :
        n.choose j * (n - j).factorial * j.factorial = n.factorial)
  have hnf : (n.factorial : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hjf : (j.factorial : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  calc (n.factorial : ℝ≥0)⁻¹ * ((n.choose j : ℝ≥0) * ((n - j).factorial : ℝ≥0))
      = (n.factorial : ℝ≥0)⁻¹ * ((n.factorial : ℝ≥0) * (j.factorial : ℝ≥0)⁻¹) := by
          congr 1; rw [← hch]; field_simp [hjf]
    _ = (j.factorial : ℝ≥0)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hnf, one_mul]

/-- Fixed-point tilted weights (`θ 1 = 2, θ (k ≥ 2) = 1`) have strictly positive normalization
for all `n` and satisfy the stability condition. -/
theorem cycleWeightStable_tilted_fixedPoints :
    (∀ n, 0 < cycleWeightNorm (fun k ↦ if k = 1 then 2 else 1) n) ∧
      CycleWeightStable (fun k ↦ if k = 1 then 2 else 1) := by
  let θ : ℕ → ℝ≥0 := fun k ↦ if k = 1 then 2 else 1
  have hpos (n : ℕ) : (1 : ℝ≥0) ≤ cycleWeightNorm θ n := by
    rw [cycleWeightNorm_tilted_fixedPoints]
    exact Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.succ_pos n)) |>.trans' (by simp)
  refine ⟨fun n ↦ zero_lt_one.trans_le (hpos n), ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (cycleWeightNorm θ n : ℝ)) Filter.atTop
      (𝓝 (Real.exp 1)) := by
    have hs : HasSum (fun j : ℕ ↦ ((j.factorial : ℝ))⁻¹) (Real.exp 1) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      simpa only [one_pow, one_div] using (Real.summable_pow_div_factorial 1).hasSum
    have ht : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ))⁻¹)
        Filter.atTop (𝓝 (Real.exp 1)) :=
      hs.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    refine ht.congr fun n ↦ ?_
    rw [cycleWeightNorm_tilted_fixedPoints]
    push_cast
    rfl
  have hshift := hlim.comp (Filter.tendsto_sub_atTop_nat 1)
  have hdiv := hshift.div hlim (Real.exp_pos 1).ne'
  rw [cycleWeightStable_def]
  rw [div_self (Real.exp_pos 1).ne'] at hdiv
  exact hdiv.congr fun n ↦ by dsimp [θ]

open scoped Asymptotics CycleDiscrete in
/-- Non-vacuous concrete `r = 2` (`k = ![1, 2]`, fixed point `1` and transposition `(2, 3)`)
instantiation of `isEquivalent_cycleWeightedMeasure_real_contains_fixed_cycles` for Ewens random
permutations with parameter `c > 0`: the probability of containing both `(1)` and `(2, 3)` is
asymptotically equivalent to $c^2 / n^3$. -/
theorem isEquivalent_contains_one_and_twoThree_ewens {c : ℝ≥0} (hc : 0 < c) :
    (fun n : ℕ ↦
      if hn : 3 ≤ n then
        (cycleWeightedMeasure (fun _ ↦ c) n).real
          {σ : Perm (Fin n) |
            IsCycleTuple σ zero_lt_one (fun _ : Fin 1 ↦ ⟨0, by omega⟩) ∧
            IsCycleTuple σ zero_lt_two (fun a : Fin 2 ↦ ⟨a.val + 1, by omega⟩)}
      else 0) ~[Filter.atTop]
      (fun n : ℕ ↦ (c : ℝ) ^ 2 / (n : ℝ) ^ 3) := by
  let k : Fin 2 → ℕ
    | 0 => 1
    | 1 => 2
  have hk : ∀ j : Fin 2, 0 < k j := Fin.forall_fin_two.mpr ⟨zero_lt_one, zero_lt_two⟩
  let tup : ∀ j : Fin 2, Fin (k j) → ℕ
    | 0 => fun _ ↦ 1
    | 1 => fun a ↦ a.val + 2
  have hpos : ∀ j a, 1 ≤ tup j a := Fin.forall_fin_two.mpr
    ⟨fun _ ↦ le_rfl, fun a ↦ by dsimp [tup]; omega⟩
  have hinj : ∀ j, Function.Injective (tup j) := Fin.forall_fin_two.mpr
    ⟨fun a₁ a₂ _ ↦ Fin.ext (by have := a₁.isLt; have := a₂.isLt; dsimp [k] at *; omega),
      fun a₁ a₂ h ↦ Fin.ext (by dsimp [tup] at h; omega)⟩
  have hdisj :
      Pairwise (fun j₁ j₂ ↦ _root_.Disjoint (Set.range (tup j₁)) (Set.range (tup j₂))) := by
    intro j₁ j₂ hne
    rw [_root_.Set.disjoint_left]
    rintro _ ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
    fin_cases j₁ <;> fin_cases j₂
    · exact hne rfl
    · dsimp [tup] at ha₂; omega
    · dsimp [tup] at ha₂; omega
    · exact hne rfl
  have heq := isEquivalent_cycleWeightedMeasure_real_contains_fixed_cycles
    (cycleWeightStable_ewens hc).2 hk tup hpos hinj hdisj
  have hrhs : (fun n : ℕ ↦ (∏ j : Fin 2, (c : ℝ)) / (n : ℝ) ^ (∑ j : Fin 2, k j)) =
      fun n : ℕ ↦ (c : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
    funext n
    rw [Fin.prod_univ_two, Fin.sum_univ_two]
    dsimp [k]
    ring_nf
  rw [hrhs] at heq
  refine heq.congr_left ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hbound : ∀ j a, tup j a ≤ n := Fin.forall_fin_two.mpr
    ⟨fun _ ↦ by dsimp [tup]; omega,
      fun a ↦ by have := a.isLt; dsimp [k, tup] at *; omega⟩
  rw [dite_eq_left hn3, dite_eq_left hbound]
  congr 2; ext σ
  simp only [Fin.forall_fin_two]
  congr! 2

end CycleWeightModels

end Papers.arxiv_2309_10721
