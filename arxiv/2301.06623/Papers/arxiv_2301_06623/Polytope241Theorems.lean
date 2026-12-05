module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06623.Polytope241
public import Papers.arxiv_2301_06623.DelsarteTheorems

import Mathlib.Tactic.FinCases

/-!
# Design Properties, `Lemma E_8`, and Universal Minima for the $2_{41}$ Polytope

Formalizes the remainder of Section 4 of Sergiy Borodachov's paper *"Universal minima of
potentials of certain spherical designs contained in the fewest parallel hyperplanes"*
(`arXiv:2301.06623`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06623».polytope241_inner_distribution`, `polytope241_double_sum_eq`,
  `polytope241_double_sum_even`, `polytope241_double_sum_odd`: inner-product distribution of
  $\overline{\omega}_{2160}$.
* `Papers.«arxiv-2301.06623».polytope241_gegenbauer_identity`, `polytope241_mem_indexSet`,
  `eight_notMem_indexSet_omega2160`, `polytope241_isSphericalDesign_seven`,
  `polytope241_not_isSphericalDesign_eight`: equation `\eqref{10}` and design strength `7`.
* `Papers.«arxiv-2301.06623».lemma_E8_dotSet_e8Root`, `lemma_E8_dualConfig_five`,
  `lemma_E8_dualConfig_five_eq_range`, `lemma_E8_card_ge_five`, `lemma_E8_dualConfig_four_empty`,
  `lemma_E8_not_isMStiff_four`: `Lemma \ref{E_8}`.
* `Papers.«arxiv-2301.06623».theorem_2_41p`: `Theorem \ref{2_41p}` (`\eqref{star1}`).

## Source correspondence & errata

* `main.tex` lines 474–512. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06623

open Finset Polynomial Quadrature Set
open scoped RealInnerProductSpace

private abbrev R8 := EuclideanSpace ℝ (Fin 8)

/-! ### 1. $W(D_8)$ Symmetry and $E_8$ Reflection on `polytope241IntFinset` -/

private def actD8 (σ : Equiv.Perm (Fin 8)) (E : Finset (Fin 8)) (v : Fin 8 → ℤ) (i : Fin 8) : ℤ :=
  (if i ∈ E then -1 else 1) * v (σ i)

private lemma intDot8_actD8 (σ : Equiv.Perm (Fin 8)) (E : Finset (Fin 8)) (v w : Fin 8 → ℤ) :
    intDot8 (actD8 σ E v) (actD8 σ E w) = intDot8 v w := by
  rw [intDot8_def, intDot8_def,
    Finset.sum_congr rfl fun i _ ↦ show actD8 σ E v i * actD8 σ E w i = v (σ i) * w (σ i) by
      simp only [actD8]; split_ifs <;> ring]
  exact Equiv.sum_comp σ fun j ↦ v j * w j

private lemma actD8_inv_left (σ : Equiv.Perm (Fin 8)) (E : Finset (Fin 8)) (v : Fin 8 → ℤ) :
    actD8 σ.symm (E.map σ.toEmbedding) (actD8 σ E v) = v := by
  ext i; simp only [actD8, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
  have hm : (∃ a ∈ E, σ a = i) ↔ σ.symm i ∈ E :=
    ⟨fun ⟨_, ha, h⟩ ↦ by rw [← h, Equiv.symm_apply_apply]; exact ha,
      fun h ↦ ⟨σ.symm i, h, Equiv.apply_symm_apply σ i⟩⟩
  simp only [hm]; split_ifs <;> ring

private lemma actD8_inv_right (σ : Equiv.Perm (Fin 8)) (E : Finset (Fin 8)) (v : Fin 8 → ℤ) :
    actD8 σ E (actD8 σ.symm (E.map σ.toEmbedding) v) = v := by
  ext i; simp only [actD8, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  have hm : (∃ a ∈ E, σ a = σ i) ↔ i ∈ E :=
    ⟨fun ⟨_, ha, h⟩ ↦ σ.injective h ▸ ha, fun h ↦ ⟨i, h, rfl⟩⟩
  simp only [hm]; split_ifs <;> ring

private lemma card_symmDiff_parity {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 := Finset.card_union_of_disjoint (s := symmDiff A B) (t := A ∩ B)
    (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Finset.mem_symmDiff] at h1; rw [Finset.mem_inter] at h2
      exact h1.elim (fun h ↦ h.2 h2.2) (fun h ↦ h.2 h2.1))
  rw [show symmDiff A B ∪ (A ∩ B) = A ∪ B by
    ext x; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto] at h1
  have := Finset.card_union_add_card_inter A B; omega

private lemma actD8_mem_polytope241 (σ : Equiv.Perm (Fin 8)) {E : Finset (Fin 8)} (hE : Even E.card)
    {v : Fin 8 → ℤ} (hv : v ∈ polytope241IntFinset) : actD8 σ E v ∈ polytope241IntFinset := by
  rw [mem_polytope241IntFinset_iff_char] at hv ⊢
  rcases hv with ⟨hnorm, ⟨q, hq⟩, hpar⟩
  refine ⟨by rw [intDot8_actD8, hnorm], ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i _ ↦ show actD8 σ E v i =
        v (σ i) - if i ∈ E then 2 * v (σ i) else 0 by simp only [actD8]; split_ifs <;> ring,
      Finset.sum_sub_distrib, Equiv.sum_comp σ v, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum]
    have hev : Even (∑ i ∈ E, v (σ i)) := by
      rcases hpar with hev | hodd
      · exact Finset.even_sum _ fun i _ ↦ hev (σ i)
      · choose a ha using fun i ↦ hodd (σ i)
        rw [Finset.sum_congr rfl fun i _ ↦ ha i, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        rcases hE with ⟨r, hr⟩; exact ⟨∑ i ∈ E, a i + r, by omega⟩
    rcases hev with ⟨s, hs⟩; exact ⟨q - s, by omega⟩
  · rcases hpar with hev | hodd
    · left; intro i; simp only [actD8]; split_ifs
      · simpa using (hev (σ i)).neg
      · simpa using hev (σ i)
    · right; intro i; simp only [actD8]; split_ifs
      · rcases hodd (σ i) with ⟨a, ha⟩; exact ⟨-a - 1, by omega⟩
      · simpa using hodd (σ i)

private lemma sum_intDot8_actD8 (σ : Equiv.Perm (Fin 8)) {E : Finset (Fin 8)} (hE : Even E.card)
    (v : Fin 8 → ℤ) (g : ℤ → ℝ) :
    ∑ w ∈ polytope241IntFinset, g (intDot8 (actD8 σ E v) w) =
      ∑ w ∈ polytope241IntFinset, g (intDot8 v w) := by
  have hEm : Even (E.map σ.toEmbedding).card := by simpa using hE
  refine Finset.sum_bij (fun w _ ↦ actD8 σ.symm (E.map σ.toEmbedding) w)
    (fun _ hw ↦ actD8_mem_polytope241 σ.symm hEm hw)
    (fun _ _ _ _ h ↦ by
      have := congrArg (actD8 σ E) h; rwa [actD8_inv_right, actD8_inv_right] at this)
    (fun w hw ↦ ⟨actD8 σ E w, actD8_mem_polytope241 σ hE hw, actD8_inv_left σ E w⟩)
    (fun _ _ ↦ by congr 1; rw [← intDot8_actD8 σ.symm (E.map σ.toEmbedding), actD8_inv_left])

private def reflAllOnes (v : Fin 8 → ℤ) (i : Fin 8) : ℤ := v i - (∑ j : Fin 8, v j) / 4

private lemma reflAllOnes_apply_of_sum {v : Fin 8 → ℤ} {q : ℤ} (hq : ∑ j : Fin 8, v j = 4 * q)
    (i : Fin 8) : reflAllOnes v i = v i - q := by
  simp only [reflAllOnes, hq, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)]

private lemma reflAllOnes_involutive {v : Fin 8 → ℤ} (hdvd : 4 ∣ ∑ j : Fin 8, v j) :
    reflAllOnes (reflAllOnes v) = v := by
  rcases hdvd with ⟨q, hq⟩
  have hsum : ∑ j : Fin 8, reflAllOnes v j = 4 * (-q) := by
    rw [Finset.sum_congr rfl fun j _ ↦ reflAllOnes_apply_of_sum hq j, Finset.sum_sub_distrib, hq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
  ext i; rw [reflAllOnes_apply_of_sum hsum i, reflAllOnes_apply_of_sum hq i]; ring

private lemma intDot8_reflAllOnes {v w : Fin 8 → ℤ}
    (hv : 4 ∣ ∑ j : Fin 8, v j) (hw : 4 ∣ ∑ j : Fin 8, w j) :
    intDot8 (reflAllOnes v) (reflAllOnes w) = intDot8 v w := by
  rcases hv with ⟨qv, hqv⟩; rcases hw with ⟨qw, hqw⟩
  rw [intDot8_def, intDot8_def,
    Finset.sum_congr rfl fun i _ ↦ show reflAllOnes v i * reflAllOnes w i =
      v i * w i - qw * v i - qv * w i + qv * qw by
      rw [reflAllOnes_apply_of_sum hqv i, reflAllOnes_apply_of_sum hqw i]; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hqv, hqw, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num; ring

private lemma reflAllOnes_mem_polytope241 {v : Fin 8 → ℤ} (hv : v ∈ polytope241IntFinset) :
    reflAllOnes v ∈ polytope241IntFinset := by
  rw [mem_polytope241IntFinset_iff_char] at hv ⊢
  rcases hv with ⟨hnorm, ⟨q, hq⟩, hpar⟩
  refine ⟨by rw [intDot8_reflAllOnes ⟨q, hq⟩ ⟨q, hq⟩, hnorm], ⟨-q, ?_⟩, ?_⟩
  · rw [Finset.sum_congr rfl fun j _ ↦ reflAllOnes_apply_of_sum hq j, Finset.sum_sub_distrib, hq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
  · rcases Int.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
    · rcases hpar with hev | hodd
      · left; intro i; rcases hev i with ⟨a, ha⟩
        exact ⟨a - r, by rw [reflAllOnes_apply_of_sum hq i]; omega⟩
      · right; intro i; rcases hodd i with ⟨a, ha⟩
        exact ⟨a - r, by rw [reflAllOnes_apply_of_sum hq i]; omega⟩
    · rcases hpar with hev | hodd
      · right; intro i; rcases hev i with ⟨a, ha⟩
        exact ⟨a - r - 1, by rw [reflAllOnes_apply_of_sum hq i]; omega⟩
      · left; intro i; rcases hodd i with ⟨a, ha⟩
        exact ⟨a - r, by rw [reflAllOnes_apply_of_sum hq i]; omega⟩

private lemma sum_intDot8_reflAllOnes {v : Fin 8 → ℤ} (hv : 4 ∣ ∑ j : Fin 8, v j) (g : ℤ → ℝ) :
    ∑ w ∈ polytope241IntFinset, g (intDot8 (reflAllOnes v) w) =
      ∑ w ∈ polytope241IntFinset, g (intDot8 v w) :=
  Finset.sum_bij (fun w _ ↦ reflAllOnes w) (fun _ hw ↦ reflAllOnes_mem_polytope241 hw)
    (fun w₁ hw₁ w₂ hw₂ h ↦ by
      have := congrArg reflAllOnes h
      rwa [reflAllOnes_involutive (four_dvd_sum_of_mem_polytope241IntFinset hw₁),
        reflAllOnes_involutive (four_dvd_sum_of_mem_polytope241IntFinset hw₂)] at this)
    (fun w hw ↦ ⟨reflAllOnes w, reflAllOnes_mem_polytope241 hw,
      reflAllOnes_involutive (four_dvd_sum_of_mem_polytope241IntFinset hw)⟩)
    (fun w hw ↦ by
      congr 1
      have h1 := intDot8_reflAllOnes hv
        (four_dvd_sum_of_mem_polytope241IntFinset (reflAllOnes_mem_polytope241 hw))
      rwa [reflAllOnes_involutive (four_dvd_sum_of_mem_polytope241IntFinset hw)] at h1)

private def repII : Fin 8 → ℤ := vec241II 0 false

private lemma sum_intDot8_eq_repII {v : Fin 8 → ℤ} (hv : v ∈ polytope241IntFinset) (g : ℤ → ℝ) :
    ∑ w ∈ polytope241IntFinset, g (intDot8 v w) =
      ∑ w ∈ polytope241IntFinset, g (intDot8 repII w) := by
  have hIII_to_II : ∀ k : Fin 8, ∀ T' : Finset (Fin 8), k ∉ T' →
      ∑ w ∈ polytope241IntFinset, g (intDot8 (vec241III k T') w) =
        ∑ w ∈ polytope241IntFinset, g (intDot8 repII w) := by
    intro k T' hk_not
    set Nv : Finset (Fin 8) := if Even T'.card then insert k T' else T'
    have hNv_odd : Odd Nv.card := by
      dsimp only [Nv]; split_ifs with he
      · rw [Finset.card_insert_of_notMem hk_not]; rcases he with ⟨m, hm⟩; exact ⟨m, by omega⟩
      · exact Nat.not_even_iff_odd.mp he
    let σ : Equiv.Perm (Fin 8) := Equiv.swap 0 k
    set M : Finset (Fin 8) := Nv.map σ.toEmbedding
    let E : Finset (Fin 8) := if (0 : Fin 8) ∈ M then M.erase 0 else insert 0 M
    have hE_even : Even E.card := by
      have hmo : Odd M.card := by simpa [M] using hNv_odd
      dsimp only [E]; split_ifs with h0
      · have := Finset.card_erase_add_one h0; rcases hmo with ⟨m, hm⟩; exact ⟨m, by omega⟩
      · rw [Finset.card_insert_of_notMem h0]; rcases hmo with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hu_eq : actD8 σ E (vec241III k T') = fun i ↦ if i = 0 then -3 else 1 := by
      ext i; simp only [actD8, vec241III_apply]
      have hmap : σ i ∈ Nv ↔ i ∈ M := by
        simp only [M, Finset.mem_map, Equiv.toEmbedding_apply, σ]
        exact ⟨fun h ↦ ⟨Equiv.swap 0 k i, h, Equiv.swap_apply_self _ _ _⟩,
          fun ⟨a, ha, h⟩ ↦ by rw [← h, Equiv.swap_apply_self]; exact ha⟩
      change (if i ∈ E then (-1 : ℤ) else 1) *
        ((if σ i = k then 3 else 1) * (if σ i ∈ Nv then -1 else 1)) = _
      by_cases hi0 : i = 0
      · subst hi0
        have hσ0 : σ 0 = k := Equiv.swap_apply_left 0 k
        have hmap0 : k ∈ Nv ↔ (0 : Fin 8) ∈ M := by simpa [hσ0] using hmap
        have h0E : (0 : Fin 8) ∈ E ↔ (0 : Fin 8) ∉ M := by
          dsimp only [E]; split_ifs with h0 <;> simp [h0]
        simp only [hσ0, hmap0, h0E, ↓reduceIte]; by_cases h0 : (0 : Fin 8) ∈ M <;> simp [h0]
      · have hne : σ i ≠ k := fun h ↦ hi0 (by simpa [σ] using congrArg σ h)
        have hiE : i ∈ E ↔ i ∈ M := by dsimp only [E]; split_ifs <;> simp [hi0]
        simp only [hi0, hne, hmap, hiE, ↓reduceIte]; by_cases hm : i ∈ M <;> simp [hm]
    have hrefl_u :
        reflAllOnes (fun i : Fin 8 ↦ if i = 0 then (-3 : ℤ) else 1) = vec241II 0 true := by
      ext i; simp only [reflAllOnes, vec241II_apply]; fin_cases i <;> decide
    have hflip : actD8 (Equiv.refl (Fin 8)) {0, 1} (vec241II 0 true) = repII := by
      ext i; simp only [actD8, Equiv.refl_apply, vec241II_apply, repII]
      by_cases hi0 : i = 0 <;> simp [hi0]
    rw [← sum_intDot8_actD8 σ hE_even, hu_eq,
      ← sum_intDot8_reflAllOnes (⟨1, by decide⟩ : 4 ∣ ∑ j : Fin 8, if j = 0 then (-3 : ℤ) else 1),
      hrefl_u,
      ← sum_intDot8_actD8 (Equiv.refl (Fin 8)) (by decide : Even ({0, 1} : Finset (Fin 8)).card),
      hflip]
  rcases (mem_polytope241IntFinset_iff v).mp hv with h1 | h2 | h3
  · rcases (mem_typeIIntFinset_iff v).mp h1 with ⟨S, hS, T, _, rfl⟩
    let S0 : Finset (Fin 8) := {0, 1, 2, 3}
    have h1 : S0.card = S.card := by rw [show S0.card = 4 by decide, hS]
    let e1 : {x // x ∈ S0} ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simp [h1])
    let e2 : {x // x ∉ S0} ≃ {x // x ∉ S} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, h1])
    let σ : Equiv.Perm (Fin 8) :=
      (Equiv.sumCompl (· ∈ S0)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S)))
    have hmemS : ∀ i : Fin 8, σ i ∈ S ↔ i ∈ S0 := fun i ↦ by
      by_cases hi : i ∈ S0
      · simp [σ, Equiv.sumCompl_symm_apply_of_pos hi, (e1 ⟨i, hi⟩).2, hi]
      · simp [σ, Equiv.sumCompl_symm_apply_of_neg hi, (e2 ⟨i, hi⟩).2, hi]
    let T1 : Finset (Fin 8) := S0.filter fun i ↦ (vec241I S T) (σ i) = -2
    let E : Finset (Fin 8) :=
      if Even (symmDiff T1 {0}).card then symmDiff T1 {0} else insert 4 (symmDiff T1 {0})
    have hE_even : Even E.card := by
      dsimp only [E]; split_ifs with he
      · exact he
      · rw [Finset.card_insert_of_notMem fun hm ↦
          (Finset.mem_symmDiff.mp hm).elim (fun h ↦ absurd (Finset.mem_filter.mp h.1).1 (by decide))
            (fun h ↦ absurd h.1 (by decide))]
        exact (Nat.not_even_iff_odd.mp he).add_one
    have hact_eq : actD8 σ E (vec241I S T) = vec241I S0 {0} := by
      ext i; simp only [actD8, vec241I_apply]
      by_cases hi0 : i ∈ S0
      · have hσi : σ i ∈ S := (hmemS i).mpr hi0
        have hiE : i ∈ E ↔ i ∈ symmDiff T1 {0} := by
          dsimp only [E]; split_ifs <;> simp [show i ≠ 4 from fun h ↦ absurd (h ▸ hi0) (by decide)]
        have hiT1 : i ∈ T1 ↔ σ i ∈ T := by
          simp only [T1, Finset.mem_filter, hi0, true_and, vec241I_apply, hσi, ↓reduceIte]
          by_cases hm : σ i ∈ T <;> simp [hm]
        simp only [hiE, Finset.mem_symmDiff, hiT1]
        by_cases h0 : i ∈ ({0} : Finset (Fin 8)) <;> by_cases hm : σ i ∈ T <;>
          simp [hi0, hσi, h0, hm]
      · simp [hi0, show σ i ∉ S from fun h ↦ hi0 ((hmemS i).mp h)]
    have hreflI : reflAllOnes (vec241I S0 {0}) = vec241III 0 {4, 5, 6, 7} := by
      ext i; simp only [reflAllOnes, vec241I_apply, vec241III_apply, S0]; fin_cases i <;> decide
    rw [← sum_intDot8_actD8 σ hE_even, hact_eq,
      ← sum_intDot8_reflAllOnes (⟨1, by simp only [vec241I_apply, S0]; decide⟩ :
        4 ∣ ∑ j : Fin 8, vec241I S0 {0} j),
      hreflI]
    exact hIII_to_II 0 {4, 5, 6, 7} (by decide)
  · rcases (mem_typeIIIntFinset_iff v).mp h2 with ⟨k, neg, rfl⟩
    let σ : Equiv.Perm (Fin 8) := Equiv.swap 0 k
    let E : Finset (Fin 8) := if neg then {0, 1} else ∅
    have hact_eq : actD8 σ E (vec241II k neg) = repII := by
      ext i; simp only [actD8, vec241II_apply, repII, σ, E]
      by_cases hi0 : i = 0
      · subst hi0; cases neg <;> simp
      · have hne : Equiv.swap 0 k i ≠ k := fun h ↦ hi0 (by simpa using congrArg (Equiv.swap 0 k) h)
        cases neg <;> simp [hi0, hne]
    rw [← sum_intDot8_actD8 σ (by cases neg <;> decide : Even E.card), hact_eq]
  · rcases (mem_typeIIIIntFinset_iff v).mp h3 with ⟨k, T', hk_not, rfl⟩
    exact hIII_to_II k T' hk_not

/-! ### 2. Inner-Product Distribution and Equation `\eqref{10}` -/

private lemma intDot8_repII (w : Fin 8 → ℤ) : intDot8 repII w = 4 * w 0 := by
  rw [intDot8_def, Finset.sum_eq_single 0
    (fun i _ hi ↦ by simp [repII, vec241II_apply, hi]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
  simp [repII, vec241II_apply]

private lemma card_powerset_even_eq_odd {α : Type*} (s : Finset α)
    {a : α} (ha : a ∈ s) :
    (s.powerset.filter fun T ↦ Even T.card).card = 2 ^ (s.card - 1) ∧
      (s.powerset.filter fun T ↦ ¬ Even T.card).card = 2 ^ (s.card - 1) := by
  classical
  let flip : Finset α → Finset α := fun T ↦ if a ∈ T then T.erase a else insert a T
  have hinv : ∀ T, flip (flip T) = T := fun T ↦ by
    dsimp only [flip]; by_cases h : a ∈ T
    · simp [h, Finset.insert_erase h]
    · simp [h, Finset.erase_insert h]
  have hpar : ∀ T, Even (flip T).card ↔ ¬ Even T.card := fun T ↦ by
    dsimp only [flip]; by_cases h : a ∈ T
    · simp only [h, ↓reduceIte]; have := Finset.card_erase_add_one h
      exact ⟨fun ⟨m, hm⟩ ⟨r, hr⟩ ↦ by omega,
        fun ho ↦ by rcases Nat.not_even_iff_odd.mp ho with ⟨m, hm⟩; exact ⟨m, by omega⟩⟩
    · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem h]
      exact ⟨fun ⟨m, hm⟩ ⟨r, hr⟩ ↦ by omega,
        fun ho ↦ by rcases Nat.not_even_iff_odd.mp ho with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩⟩
  have hsub : ∀ {T}, T ⊆ s → flip T ⊆ s := fun hTs ↦ by
    dsimp only [flip]; split_ifs
    · exact (Finset.erase_subset a _).trans hTs
    · exact Finset.insert_subset ha hTs
  have hbij : (s.powerset.filter fun T ↦ Even T.card).card =
      (s.powerset.filter fun T ↦ ¬ Even T.card).card :=
    Finset.card_bij (fun T _ ↦ flip T)
      (fun T hT ↦ by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact ⟨hsub hT.1, mt (hpar T).mp (not_not.mpr hT.2)⟩)
      (fun _ _ _ _ h ↦ by simpa [hinv] using congrArg flip h)
      (fun T hT ↦ by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        exact ⟨flip T, by simp [Finset.mem_powerset, hsub hT.1, (hpar T).mpr hT.2], hinv T⟩)
  have hsum := Finset.card_filter_add_card_filter_not (s := s.powerset) (fun T ↦ Even T.card)
  rw [Finset.card_powerset] at hsum
  have : 2 ^ s.card = 2 * 2 ^ (s.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩), pow_succ']
  omega

private lemma card_powerset_mem_eq_notMem {α : Type*} [DecidableEq α] (s : Finset α)
    {a : α} (ha : a ∈ s) :
    (s.powerset.filter fun T ↦ a ∈ T).card = 2 ^ (s.card - 1) ∧
      (s.powerset.filter fun T ↦ a ∉ T).card = 2 ^ (s.card - 1) := by
  have h2 : (s.powerset.filter fun T ↦ a ∉ T).card = 2 ^ (s.card - 1) := by
    rw [show (s.powerset.filter fun T ↦ a ∉ T) = (s.erase a).powerset by
      ext T; simp [Finset.subset_erase], Finset.card_powerset, Finset.card_erase_of_mem ha]
  have hsum := Finset.card_filter_add_card_filter_not (s := s.powerset) (fun T ↦ a ∈ T)
  rw [Finset.card_powerset] at hsum
  have : 2 ^ s.card = 2 * 2 ^ (s.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩), pow_succ']
  omega

private lemma sum_repII_typeII (g : ℤ → ℝ) :
    ∑ w ∈ typeIIIntFinset, g (intDot8 repII w) = g 16 + g (-16) + 14 * g 0 := by
  rw [typeIIIntFinset_eq_biUnion, Finset.sum_biUnion]
  · rw [Finset.sum_congr rfl fun k _ ↦ show
        ∑ w ∈ ({false, true} : Finset Bool).image (vec241II k), g (intDot8 repII w) =
          if k = 0 then g 16 + g (-16) else 2 * g 0 by
        rw [Finset.sum_image (fun b₁ _ b₂ _ heq ↦ by
          have hk := congrFun heq k; simp only [vec241II_apply, ↓reduceIte] at hk
          cases b₁ <;> cases b₂ <;> simp_all),
          show ({false, true} : Finset Bool) = insert false {true} from rfl,
          Finset.sum_insert (by decide), Finset.sum_singleton, intDot8_repII, intDot8_repII]
        simp only [vec241II_apply]; by_cases hk0 : k = 0 <;> simp [hk0, eq_comm]; ring,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      show (Finset.univ.filter fun k : Fin 8 ↦ k = 0).card = 1 by decide,
      show (Finset.univ.filter fun k : Fin 8 ↦ ¬ k = 0).card = 7 by decide]
    norm_num; ring
  · intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases Finset.mem_image.mp hv1 with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨_, _, heq⟩
    have hk := congrFun heq k₁; simp only [vec241II_apply, hne, ↓reduceIte] at hk
    cases b₁ <;> simp at hk

private lemma sum_repII_typeI (g : ℤ → ℝ) :
    ∑ w ∈ typeIIntFinset, g (intDot8 repII w) = 280 * g 8 + 280 * g (-8) + 560 * g 0 := by
  rw [typeIIntFinset_eq_biUnion, Finset.sum_biUnion]
  · rw [Finset.sum_congr rfl fun S hS ↦ show
        ∑ w ∈ S.powerset.image (vec241I S), g (intDot8 repII w) =
          if (0 : Fin 8) ∈ S then 8 * g 8 + 8 * g (-8) else 16 * g 0 by
        have hSc : S.card = 4 := (Finset.mem_filter.mp hS).2
        rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦ by
          ext i; have hi := congrFun heq i; simp only [vec241I_apply] at hi
          by_cases hiS : i ∈ S
          · simp only [hiS, ↓reduceIte] at hi
            constructor <;> intro hm <;> by_contra hnm <;> simp_all
          · exact ⟨fun h ↦ absurd ((Finset.mem_powerset.mp hT₁) h) hiS,
              fun h ↦ absurd ((Finset.mem_powerset.mp hT₂) h) hiS⟩)]
        simp only [intDot8_repII, vec241I_apply]
        by_cases h0S : (0 : Fin 8) ∈ S
        · simp only [h0S, ↓reduceIte, mul_ite, mul_neg, apply_ite g, Finset.sum_ite,
            Finset.sum_const]
          obtain ⟨hc1, hc2⟩ := card_powerset_mem_eq_notMem S h0S; rw [hc1, hc2, hSc]; norm_num; ring
        · simp only [h0S, ↓reduceIte, mul_zero, Finset.sum_const, Finset.card_powerset, hSc]
          norm_num,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    set F := (Finset.univ : Finset (Finset (Fin 8))).filter fun S ↦ S.card = 4
    have hnot_c : (F.filter fun S ↦ (0 : Fin 8) ∉ S).card = 35 := by
      rw [show (F.filter fun S ↦ (0 : Fin 8) ∉ S) =
          ((Finset.univ : Finset (Fin 8)).erase 0).powersetCard 4 by
        ext S; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_erase, Finset.subset_univ]; tauto,
        Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, Fintype.card_fin]; decide
    have htot : F.card = 70 := by
      rw [show F = (Finset.univ : Finset (Fin 8)).powersetCard 4 by
        ext S; simp [F, Finset.mem_powersetCard],
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    have hmem_c : (F.filter fun S ↦ (0 : Fin 8) ∈ S).card = 35 := by
      have := Finset.card_filter_add_card_filter_not (s := F) (fun S ↦ (0 : Fin 8) ∈ S); omega
    rw [hmem_c, hnot_c]; norm_num; ring
  · intro S₁ _ S₂ _ hne; refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨_, _, heq⟩
    apply hne; ext i; have hi := congrFun heq i; simp only [vec241I_apply] at hi
    constructor <;> intro hm <;> by_contra hnm <;>
      simp [hm, hnm] at hi <;> split_ifs at hi <;> omega

private lemma sum_repII_typeIII (g : ℤ → ℝ) :
    ∑ w ∈ typeIIIIntFinset, g (intDot8 repII w) =
      64 * g 12 + 64 * g (-12) + 448 * g 4 + 448 * g (-4) := by
  rw [typeIIIIntFinset_eq_biUnion, Finset.sum_biUnion]
  · rw [Finset.sum_congr rfl fun k _ ↦ show
        ∑ w ∈ ((Finset.univ : Finset (Fin 8)).erase k).powerset.image (vec241III k),
          g (intDot8 repII w) =
          if k = 0 then 64 * g 12 + 64 * g (-12) else 64 * g 4 + 64 * g (-4) by
        rw [Finset.sum_image (fun T₁' hT₁' T₂' hT₂' heq ↦ by
          have hk₁ : k ∉ T₁' := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powerset.mp hT₁') h)).1 rfl
          have hk₂ : k ∉ T₂' := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powerset.mp hT₂') h)).1 rfl
          have her := congrArg (fun s ↦ s.erase k) (show
              (if Even T₁'.card then insert k T₁' else T₁') =
                (if Even T₂'.card then insert k T₂' else T₂') by
            ext i; have hi := congrFun heq i; simp only [vec241III_apply] at hi
            by_cases hm1 : i ∈ (if Even T₁'.card then insert k T₁' else T₁') <;>
              by_cases hm2 : i ∈ (if Even T₂'.card then insert k T₂' else T₂') <;>
              simp [hm1, hm2] at hi ⊢ <;> split_ifs at hi)
          by_cases he1 : Even T₁'.card <;> by_cases he2 : Even T₂'.card <;>
            simp only [he1, he2, ↓reduceIte, Finset.erase_insert hk₁, Finset.erase_insert hk₂,
              Finset.erase_eq_of_notMem hk₁, Finset.erase_eq_of_notMem hk₂] at her ⊢ <;> exact her),
          Finset.sum_congr rfl fun T' hT' ↦ congrArg g (show intDot8 repII (vec241III k T') =
            if k = 0 then (if Even T'.card then -12 else 12)
            else (if (0 : Fin 8) ∈ T' then -4 else 4) by
            have hkT' : k ∉ T' := fun h ↦
              (Finset.mem_erase.mp ((Finset.mem_powerset.mp hT') h)).1 rfl
            rw [intDot8_repII, vec241III_apply]
            by_cases hk0 : k = 0
            · subst hk0; by_cases he : Even T'.card <;> simp [he, hkT']
            · by_cases he : Even T'.card <;> by_cases hm : (0 : Fin 8) ∈ T' <;>
                simp [hk0, Ne.symm hk0, he, hm])]
        have hcard7 : ((Finset.univ : Finset (Fin 8)).erase k).card = 7 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
        by_cases hk0 : k = 0
        · subst hk0; simp only [↓reduceIte, apply_ite g, Finset.sum_ite, Finset.sum_const]
          obtain ⟨hc1, hc2⟩ := card_powerset_even_eq_odd
            ((Finset.univ : Finset (Fin 8)).erase 0) (a := (1 : Fin 8)) (by decide)
          rw [hc1, hc2, hcard7]; norm_num; ring
        · simp only [hk0, ↓reduceIte, apply_ite g, Finset.sum_ite, Finset.sum_const]
          obtain ⟨hc1, hc2⟩ := card_powerset_mem_eq_notMem
            ((Finset.univ : Finset (Fin 8)).erase k) (a := (0 : Fin 8))
            (Finset.mem_erase.mpr ⟨Ne.symm hk0, Finset.mem_univ 0⟩)
          rw [hc1, hc2, hcard7]; norm_num; ring,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      show (Finset.univ.filter fun k : Fin 8 ↦ k = 0).card = 1 by decide,
      show (Finset.univ.filter fun k : Fin 8 ↦ ¬ k = 0).card = 7 by decide]
    norm_num; ring
  · intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨_, _, heq⟩
    have hk := congrFun heq k₁; simp only [vec241III_apply, hne, ↓reduceIte] at hk
    split_ifs at hk <;> omega

/-- Per-point inner-product distribution of the $2_{41}$ polytope $\overline{\omega}_{2160}$:
for every `v ∈ polytope241IntFinset` and every `f : ℝ → ℝ`, the inner products with `omega2160`
occur with multiplicities `1` at `±1`, `64` at `±3/4`, `280` at `±1/2`, `448` at `±1/4`, and
`574` at `0`. -/
theorem polytope241_inner_distribution {v : Fin 8 → ℤ} (hv : v ∈ polytope241IntFinset)
    (f : ℝ → ℝ) :
    ∑ w ∈ polytope241IntFinset, f ((intDot8 v w : ℝ) / 16) =
      (f 1 + f (-1)) + 64 * (f (3 / 4) + f (-(3 / 4))) +
        280 * (f (1 / 2) + f (-(1 / 2))) + 448 * (f (1 / 4) + f (-(1 / 4))) + 574 * f 0 := by
  let g : ℤ → ℝ := fun z ↦ f ((z : ℝ) / 16)
  change ∑ w ∈ polytope241IntFinset, g (intDot8 v w) = _
  rw [sum_intDot8_eq_repII hv g, polytope241IntFinset_def,
    Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨disjoint_typeI_typeIII, disjoint_typeII_typeIII⟩),
    Finset.sum_union disjoint_typeI_typeII,
    sum_repII_typeI g, sum_repII_typeII g, sum_repII_typeIII g]
  simp only [g]; norm_num; ring

/-- Double-sum evaluation over $\overline{\omega}_{2160}$ for an arbitrary function `f : ℝ → ℝ`. -/
theorem polytope241_double_sum_eq (f : ℝ → ℝ) :
    ∑ i : Fin 2160, ∑ j : Fin 2160,
        f ⟪(omega2160 i : EuclideanSpace ℝ (Fin 8)), (omega2160 j : EuclideanSpace ℝ (Fin 8))⟫ =
      2160 * ((f 1 + f (-1)) + 64 * (f (3 / 4) + f (-(3 / 4))) +
        280 * (f (1 / 2) + f (-(1 / 2))) + 448 * (f (1 / 4) + f (-(1 / 4))) + 574 * f 0) := by
  rw [sum_omega2160_double_eq_intDot8,
    Finset.sum_congr rfl fun v hv ↦ polytope241_inner_distribution hv f,
    Finset.sum_const, polytope241IntFinset_card, nsmul_eq_mul]
  norm_num

/-- Equation `\eqref{10}` for even functions `f` (`f (-t) = f t`): the double sum over
$\overline{\omega}_{2160}$ equals
`4320 * (f 1 + 64 * f (3/4) + 280 * f (1/2) + 448 * f (1/4) + 287 * f 0)`. -/
theorem polytope241_double_sum_even {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t) :
    ∑ i : Fin 2160, ∑ j : Fin 2160,
        f ⟪(omega2160 i : EuclideanSpace ℝ (Fin 8)), (omega2160 j : EuclideanSpace ℝ (Fin 8))⟫ =
      4320 * (f 1 + 64 * f (3 / 4) + 280 * f (1 / 2) + 448 * f (1 / 4) + 287 * f 0) := by
  rw [polytope241_double_sum_eq, heven 1, heven (3 / 4), heven (1 / 2), heven (1 / 4)]; ring

/-- Double sum over $\overline{\omega}_{2160}$ vanishes for every odd function `f`. -/
theorem polytope241_double_sum_odd {f : ℝ → ℝ} (hodd : ∀ t, f (-t) = -f t) :
    ∑ i : Fin 2160, ∑ j : Fin 2160,
        f ⟪(omega2160 i : EuclideanSpace ℝ (Fin 8)), (omega2160 j : EuclideanSpace ℝ (Fin 8))⟫ =
      0 := by
  have h0 : f 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  rw [polytope241_double_sum_eq, hodd 1, hodd (3 / 4), hodd (1 / 2), hodd (1 / 4), h0]; ring

private def evalP8QPair : ℕ → ℚ → ℚ × ℚ
  | 0, t => (1, t)
  | k + 1, t =>
      let p := evalP8QPair k t
      (p.2, ((2 * (k : ℚ) + 8) / ((k : ℚ) + 7)) * t * p.2 -
        (((k : ℚ) + 1) / ((k : ℚ) + 7)) * p.1)

private lemma eval_sphericalGegenbauerPoly_eight_pair (n : ℕ) (q : ℚ) :
    (sphericalGegenbauerPoly ℝ 8 n).eval (q : ℝ) = ((evalP8QPair n q).1 : ℝ) ∧
      (sphericalGegenbauerPoly ℝ 8 (n + 1)).eval (q : ℝ) = ((evalP8QPair n q).2 : ℝ) := by
  induction n with
  | zero => simp [evalP8QPair]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [sphericalGegenbauerPoly_add_two]
    simp only [eval_sub, eval_mul, eval_C, eval_X, evalP8QPair, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, ih.1, ih.2]
    ring

/-- Equation `\eqref{10}`: exact Gegenbauer double-sum formula for even `n`, vanishing for
`n ∈ {2, 4, 6, 10}`. -/
theorem polytope241_gegenbauer_identity {n : ℕ} (hn : Even n) :
    ∑ i : Fin 2160, ∑ j : Fin 2160,
        (sphericalGegenbauerPoly ℝ 8 n).eval
          ⟪(omega2160 i : EuclideanSpace ℝ (Fin 8)), (omega2160 j : EuclideanSpace ℝ (Fin 8))⟫ =
      4320 * ((sphericalGegenbauerPoly ℝ 8 n).eval 1 +
        64 * (sphericalGegenbauerPoly ℝ 8 n).eval (3 / 4) +
        280 * (sphericalGegenbauerPoly ℝ 8 n).eval (1 / 2) +
        448 * (sphericalGegenbauerPoly ℝ 8 n).eval (1 / 4) +
        287 * (sphericalGegenbauerPoly ℝ 8 n).eval 0) :=
  polytope241_double_sum_even (f := fun t ↦ (sphericalGegenbauerPoly ℝ 8 n).eval t) fun t ↦ by
    rw [sphericalGegenbauerPoly_eval_neg, hn.neg_one_pow, one_mul]

private lemma polytope241_gegenbauer_eq_rat {n : ℕ} (he : Even n) :
    ∑ i : Fin 2160, ∑ j : Fin 2160,
        (sphericalGegenbauerPoly ℝ 8 n).eval
          ⟪(omega2160 i : EuclideanSpace ℝ (Fin 8)), (omega2160 j : EuclideanSpace ℝ (Fin 8))⟫ =
      4320 * (((evalP8QPair n 1).1 + 64 * (evalP8QPair n (3 / 4)).1 +
        280 * (evalP8QPair n (1 / 2)).1 + 448 * (evalP8QPair n (1 / 4)).1 +
        287 * (evalP8QPair n 0).1 : ℚ) : ℝ) := by
  have hev (q : ℚ) := (eval_sphericalGegenbauerPoly_eight_pair n q).1
  rw [polytope241_gegenbauer_identity he,
    show (sphericalGegenbauerPoly ℝ 8 n).eval 1 = _ by simpa using hev 1,
    show (sphericalGegenbauerPoly ℝ 8 n).eval (3 / 4) = _ by simpa using hev (3 / 4),
    show (sphericalGegenbauerPoly ℝ 8 n).eval (1 / 2) = _ by simpa using hev (1 / 2),
    show (sphericalGegenbauerPoly ℝ 8 n).eval (1 / 4) = _ by simpa using hev (1 / 4),
    show (sphericalGegenbauerPoly ℝ 8 n).eval 0 = _ by simpa using hev 0]
  push_cast; simp only [one_div]

/-- Every odd positive integer belongs to `indexSet omega2160`. -/
theorem odd_mem_indexSet_omega2160 {n : ℕ} (hn : Odd n) : n ∈ indexSet omega2160 := by
  rw [mem_indexSet_iff]
  refine ⟨by rcases hn with ⟨k, rfl⟩; omega,
    polytope241_double_sum_odd (f := fun t ↦ (sphericalGegenbauerPoly ℝ 8 n).eval t) fun t ↦ ?_⟩
  rw [sphericalGegenbauerPoly_eval_neg, hn.neg_one_pow, neg_one_mul]

/-- Index-set membership for the $2_{41}$ polytope: `{1, 2, 3, 4, 5, 6, 7, 9, 10} ⊆ I(ω_{2160})`. -/
theorem polytope241_mem_indexSet :
    ∀ n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10} : Set ℕ), n ∈ indexSet omega2160 := by
  intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact odd_mem_indexSet_omega2160 (by decide)
    | exact (mem_indexSet_iff _ _).mpr ⟨by omega, by
        rw [polytope241_gegenbauer_eq_rat (by decide)]; norm_num [evalP8QPair]⟩

/-- `8 ∉ indexSet omega2160` (the degree-`8` Gegenbauer double sum is strictly positive). -/
theorem eight_notMem_indexSet_omega2160 : 8 ∉ indexSet omega2160 := by
  rw [mem_indexSet_iff]; rintro ⟨_, hsum⟩
  rw [polytope241_gegenbauer_eq_rat ⟨4, rfl⟩] at hsum; norm_num [evalP8QPair] at hsum

/-- $\overline{\omega}_{2160}$ is a spherical $7$-design on $S^7$. -/
theorem polytope241_isSphericalDesign_seven : IsSphericalDesign 7 7 omega2160 := by
  rw [theorem_cd_i_iff_ii (by omega) (by omega)]
  intro k hk; rw [Set.mem_Icc] at hk
  exact polytope241_mem_indexSet k (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)

/-- $\overline{\omega}_{2160}$ is not a spherical $8$-design on $S^7$. -/
theorem polytope241_not_isSphericalDesign_eight : ¬ IsSphericalDesign 7 8 omega2160 := by
  intro h8; rw [theorem_cd_i_iff_ii (by omega) (by omega)] at h8
  exact eight_notMem_indexSet_omega2160 (h8 8 ⟨by omega, le_rfl⟩)

/-! ### 3. Dot-Product Set of Every Point in $\overline{\omega}_{240}$ -/

private lemma mem_dotSet_omega2160_iff (x : UnitSphere 7) (t : ℝ) :
    t ∈ dotSet omega2160 x ↔ ∃ y ∈ polytope241Set, ⟪(x : R8), (y : R8)⟫ = t := by
  rw [mem_dotSet_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨omega2160 i, range_omega2160 ▸ Set.mem_range_self i, hi⟩,
    fun ⟨_, hy, ht⟩ ↦ by rcases range_omega2160 ▸ hy with ⟨i, rfl⟩; exact ⟨i, ht⟩⟩

private lemma mem_dotSet_omega2160_iff_intFinset (x : UnitSphere 7) (t : ℝ) :
    t ∈ dotSet omega2160 x ↔
      ∃ w ∈ polytope241IntFinset, ⟪(x : R8), vecOfIntScaled (1 / 4) w⟫ = t := by
  rw [mem_dotSet_omega2160_iff]
  constructor
  · rintro ⟨_, hy, rfl⟩; rcases range_omega2160 ▸ hy with ⟨i, rfl⟩
    have hsum := sum_omega2160_eq_sum_intFinset
      (fun z : UnitSphere 7 ↦ if z = omega2160 i then (1 : ℕ) else 0)
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [omega2160_injective.ne hji])
      (fun h ↦ absurd (Finset.mem_univ i) h)] at hsum
    simp only [↓reduceIte] at hsum
    obtain ⟨⟨w, hw⟩, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
      (∑ v ∈ polytope241IntFinset.attach,
        if poly241ToSphere v.1 (mem_polytope241IntFinset_norm v.2) = omega2160 i then (1 : ℕ)
        else 0) ≠ 0)
    have hweq : poly241ToSphere w (mem_polytope241IntFinset_norm hw) = omega2160 i := by
      by_contra h; simp [h] at hne
    exact ⟨w, hw, by rw [← hweq, poly241ToSphere_coe]⟩
  · rintro ⟨w, hw, rfl⟩
    have hsum := sum_omega2160_eq_sum_intFinset (fun z : UnitSphere 7 ↦
      if z = poly241ToSphere w (mem_polytope241IntFinset_norm hw) then (1 : ℕ) else 0)
    have hpos : 0 < ∑ j : Fin 2160,
        (if omega2160 j = poly241ToSphere w (mem_polytope241IntFinset_norm hw) then (1 : ℕ)
          else 0) :=
      hsum.symm ▸ Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨⟨w, hw⟩, Finset.mem_attach _ _, by simp⟩
    obtain ⟨i, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hieq : omega2160 i = poly241ToSphere w (mem_polytope241IntFinset_norm hw) := by
      by_contra h; simp [h] at hne
    exact ⟨omega2160 i, range_omega2160 ▸ Set.mem_range_self i, by rw [hieq, poly241ToSphere_coe]⟩

private def e8IntRep : Fin 8 → ℤ := fun i ↦ if i = 0 ∨ i = 1 then 2 else 0

private lemma intDot8_e8IntRep_set :
    {z : ℤ | ∃ w ∈ polytope241IntFinset, intDot8 e8IntRep w = z} =
      ({0, -4, 4, -8, 8} : Set ℤ) := by
  have hdot : ∀ w : Fin 8 → ℤ, intDot8 e8IntRep w = 2 * (w 0 + w 1) := fun w ↦ by
    rw [intDot8_def]; simp [e8IntRep, Fin.sum_univ_eight]; ring
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; rw [hdot]
    obtain ⟨hnorm, _, hpar⟩ := (mem_polytope241IntFinset_iff_char w).mp hw
    rw [intDot8_def, Fin.sum_univ_eight] at hnorm
    have hsq : w 0 * w 0 + w 1 * w 1 ≤ 16 := by
      nlinarith [mul_self_nonneg (w 2), mul_self_nonneg (w 3), mul_self_nonneg (w 4),
        mul_self_nonneg (w 5), mul_self_nonneg (w 6), mul_self_nonneg (w 7)]
    have hev : ∃ p : ℤ, w 0 + w 1 = 2 * p := by
      rcases hpar with h | h
      · rcases h 0 with ⟨a, ha⟩; rcases h 1 with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
      · rcases h 0 with ⟨a, ha⟩; rcases h 1 with ⟨b, hb⟩; exact ⟨a + b + 1, by omega⟩
    rcases hev with ⟨p, hp⟩
    have : -2 ≤ p ∧ p ≤ 2 :=
      ⟨by nlinarith [mul_self_nonneg (w 0 - w 1)], by nlinarith [mul_self_nonneg (w 0 - w 1)]⟩
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨vec241II 2 false, (mem_polytope241IntFinset_iff _).mpr (Or.inr (Or.inl
        ((mem_typeIIIntFinset_iff _).mpr ⟨2, false, rfl⟩))), by rw [hdot]; simp [vec241II_apply]⟩
    · exact ⟨vec241I {0, 2, 3, 4} {0}, (mem_polytope241IntFinset_iff _).mpr (Or.inl
        ((mem_typeIIntFinset_iff _).mpr ⟨{0, 2, 3, 4}, by decide, {0}, by decide, rfl⟩)),
        by rw [hdot]; simp [vec241I_apply]⟩
    · exact ⟨vec241I {0, 2, 3, 4} ∅, (mem_polytope241IntFinset_iff _).mpr (Or.inl
        ((mem_typeIIntFinset_iff _).mpr ⟨{0, 2, 3, 4}, by decide, ∅, by decide, rfl⟩)),
        by rw [hdot]; simp [vec241I_apply]⟩
    · exact ⟨vec241II 0 true, (mem_polytope241IntFinset_iff _).mpr (Or.inr (Or.inl
        ((mem_typeIIIntFinset_iff _).mpr ⟨0, true, rfl⟩))), by rw [hdot]; simp [vec241II_apply]⟩
    · exact ⟨vec241II 0 false, (mem_polytope241IntFinset_iff _).mpr (Or.inr (Or.inl
        ((mem_typeIIIntFinset_iff _).mpr ⟨0, false, rfl⟩))), by rw [hdot]; simp [vec241II_apply]⟩

private lemma intDot8_set_actD8 (σ : Equiv.Perm (Fin 8)) {E : Finset (Fin 8)} (hE : Even E.card)
    (v : Fin 8 → ℤ) :
    {z : ℤ | ∃ w ∈ polytope241IntFinset, intDot8 (actD8 σ E v) w = z} =
      {z : ℤ | ∃ w ∈ polytope241IntFinset, intDot8 v w = z} := by
  have hEm : Even (E.map σ.toEmbedding).card := by simpa using hE
  ext z
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨actD8 σ.symm (E.map σ.toEmbedding) w,
      actD8_mem_polytope241 σ.symm hEm hw,
      by rw [← intDot8_actD8 σ.symm (E.map σ.toEmbedding), actD8_inv_left] at h; exact h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨actD8 σ E w, actD8_mem_polytope241 σ hE hw, by rw [intDot8_actD8]; exact h⟩⟩

private lemma intDot8_set_reflAllOnes {v : Fin 8 → ℤ} (hv : 4 ∣ ∑ j : Fin 8, v j) :
    {z : ℤ | ∃ w ∈ polytope241IntFinset, intDot8 (reflAllOnes v) w = z} =
      {z : ℤ | ∃ w ∈ polytope241IntFinset, intDot8 v w = z} := by
  ext z
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨reflAllOnes w, reflAllOnes_mem_polytope241 hw, by
      have h1 := intDot8_reflAllOnes hv
        (four_dvd_sum_of_mem_polytope241IntFinset (reflAllOnes_mem_polytope241 hw))
      rw [reflAllOnes_involutive (four_dvd_sum_of_mem_polytope241IntFinset hw)] at h1
      exact h1.symm.trans h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨reflAllOnes w, reflAllOnes_mem_polytope241 hw,
      (intDot8_reflAllOnes hv (four_dvd_sum_of_mem_polytope241IntFinset hw)).trans h⟩⟩

/-- **`Lemma \ref{E_8}` (dot-product set of $E_8$ minimal vectors)**: every `x ∈ e8RootSet`
forms exactly the five inner products `{0, ± 1/(2√2), ± 1/√2}` with $\overline{\omega}_{2160}$. -/
theorem lemma_E8_dotSet_e8Root {x : UnitSphere 7} (hx : x ∈ e8RootSet) :
    dotSet omega2160 x =
      {0, -(1 / (2 * Real.sqrt 2)), 1 / (2 * Real.sqrt 2),
        -(1 / Real.sqrt 2), 1 / Real.sqrt 2} := by
  have hex : ∃ u : Fin 8 → ℤ, (x : R8) = vecOfIntScaled (1 / (2 * Real.sqrt 2)) u ∧
      {z : ℤ | ∃ w ∈ polytope241IntFinset, intDot8 u w = z} = ({0, -4, 4, -8, 8} : Set ℤ) := by
    rcases (mem_e8RootSet_iff x).mp hx with h1 | h2
    · rw [mem_e8Type1Set_iff] at h1
      let S := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0
      let u : Fin 8 → ℤ := fun i ↦
        if (x : R8) i = 1 / Real.sqrt 2 then 2
        else if (x : R8) i = -(1 / Real.sqrt 2) then -2 else 0
      have hpos : 0 < 1 / Real.sqrt 2 := by positivity
      have hne_pm : -(1 / Real.sqrt 2) ≠ 1 / Real.sqrt 2 := by linarith
      have hx_eq : (x : R8) = vecOfIntScaled (1 / (2 * Real.sqrt 2)) u := by
        ext i; simp only [vecOfIntScaled_apply, u]
        rcases h1.2 i with h0 | hp | hn
        · rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne,
            ite_eq_right_iff.mpr fun h ↦ by linarith]; simp
        · rw [hp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num; ring
        · rw [hn, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pm,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num; ring
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by rw [h1.1]; norm_num)
      obtain ⟨i₂, hi₂⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hi₁, h1.1])
      have hi₂S : i₂ ∈ S := (Finset.mem_erase.mp (hi₂ ▸ Finset.mem_singleton_self i₂)).2
      have hne12 : i₁ ≠ i₂ := (Finset.mem_erase.mp (hi₂ ▸ Finset.mem_singleton_self i₂)).1.symm
      have hSeq : S = {i₁, i₂} := by
        ext i; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hi ↦ if h : i = i₁ then Or.inl h else
            Or.inr (Finset.mem_singleton.mp (hi₂ ▸ Finset.mem_erase.mpr ⟨h, hi⟩)),
          fun h ↦ h.elim (· ▸ hi₁) (· ▸ hi₂S)⟩
      let σ₁ : Equiv.Perm (Fin 8) := Equiv.swap 0 i₁
      let σ₂ : Equiv.Perm (Fin 8) := Equiv.swap 1 (σ₁.symm i₂)
      let σ : Equiv.Perm (Fin 8) := σ₂.trans σ₁
      have hne0 : σ₁.symm i₂ ≠ 0 := fun h ↦ hne12 (by simpa [σ₁] using (congrArg σ₁ h).symm)
      have hσ0 : σ 0 = i₁ := by
        simp only [σ, Equiv.trans_apply,
          show σ₂ 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm]
        exact Equiv.swap_apply_left 0 i₁
      have hσ1 : σ 1 = i₂ := by simp [σ, σ₂]
      let E0 : Finset (Fin 8) := ({0, 1} : Finset (Fin 8)).filter fun i ↦ u (σ i) = -2
      let E : Finset (Fin 8) := if Even E0.card then E0 else insert 2 E0
      have hE_even : Even E.card := by
        dsimp only [E]; split_ifs with he
        · exact he
        · rw [Finset.card_insert_of_notMem fun h ↦ absurd (Finset.mem_filter.mp h).1 (by decide)]
          exact (Nat.not_even_iff_odd.mp he).add_one
      have hact : actD8 σ E u = e8IntRep := by
        ext i; simp only [actD8, e8IntRep]
        by_cases hi : i = 0 ∨ i = 1
        · have hσi : σ i ∈ S := by rw [hSeq]; rcases hi with rfl | rfl <;> simp [hσ0, hσ1]
          have h2ne : i ≠ 2 := by rcases hi with rfl | rfl <;> decide
          have hiE : i ∈ E ↔ u (σ i) = -2 := by
            rw [show i ∈ E ↔ i ∈ E0 by dsimp only [E]; split_ifs <;> simp [h2ne]]; simp [E0, hi]
          have hpm : u (σ i) = 2 ∨ u (σ i) = -2 := by
            rcases h1.2 (σ i) with h0 | hp | hn
            · exact absurd h0 (Finset.mem_filter.mp hσi).2
            · left; simp [u, hp]
            · right; dsimp only [u]; rw [hn, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pm,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          simp only [hiE, hi, ↓reduceIte]; rcases hpm with h2 | h2 <;> simp [h2]
        · push Not at hi
          have hσi : σ i ∉ S := by
            rw [hSeq, Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · exact hi.1 (σ.injective (h.trans hσ0.symm))
            · exact hi.2 (σ.injective (h.trans hσ1.symm))
          have h0 : (x : R8) (σ i) = 0 := by
            by_contra hne; exact hσi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hu0 : u (σ i) = 0 := by
            dsimp only [u]; rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne,
              ite_eq_right_iff.mpr fun h ↦ by linarith]
          simp [hi.1, hi.2, hu0]
      exact ⟨u, hx_eq, by rw [← intDot8_set_actD8 σ hE_even u, hact, intDot8_e8IntRep_set]⟩
    · rw [mem_e8Type2Set_iff] at h2
      let u : Fin 8 → ℤ := fun i ↦ if (x : R8) i < 0 then -1 else 1
      have hpos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
      have hx_eq : (x : R8) = vecOfIntScaled (1 / (2 * Real.sqrt 2)) u := by
        ext i; simp only [vecOfIntScaled_apply, u]
        rcases h2.1 i with hp | hn
        · rw [hp, ite_eq_right_iff.mpr fun h ↦ by linarith]; simp
        · rw [hn, ite_eq_left_iff.mpr fun h ↦ by linarith]; simp
      let NegX : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i < 0
      let Target : Finset (Fin 8) := {2, 3, 4, 5, 6, 7}
      let E : Finset (Fin 8) := symmDiff NegX Target
      have hNegX_even : Even NegX.card := h2.2
      have hE_even : Even E.card := by
        have hpar : E.card + 2 * (NegX ∩ Target).card = NegX.card + Target.card :=
          card_symmDiff_parity NegX Target
        have hTc : Target.card = 6 := by decide
        rcases hNegX_even with ⟨m, hm⟩; exact ⟨m + 3 - (NegX ∩ Target).card, by omega⟩
      let u' : Fin 8 → ℤ := fun i ↦ if i = 0 ∨ i = 1 then 1 else -1
      have hact : actD8 (Equiv.refl (Fin 8)) E u = u' := by
        ext i
        have hNX : i ∈ NegX ↔ (x : R8) i < 0 := by simp [NegX]
        have hTG : i ∈ Target ↔ ¬ (i = 0 ∨ i = 1) := by fin_cases i <;> decide
        simp only [actD8, Equiv.refl_apply, u, u', E, Finset.mem_symmDiff, hNX, hTG]
        by_cases hlt : (x : R8) i < 0 <;> by_cases h01 : i = 0 ∨ i = 1 <;> simp [hlt, h01]
      have hrefl : reflAllOnes u' = e8IntRep := by
        ext i; simp only [reflAllOnes, u', e8IntRep]; fin_cases i <;> decide
      exact ⟨u, hx_eq, by
        rw [← intDot8_set_actD8 (Equiv.refl (Fin 8)) hE_even u, hact,
          ← intDot8_set_reflAllOnes (⟨-1, by decide⟩ : 4 ∣ ∑ j : Fin 8, u' j),
          hrefl, intDot8_e8IntRep_set]⟩
  obtain ⟨u, hx_eq, hset⟩ := hex
  have hinner : ∀ w : Fin 8 → ℤ,
      ⟪(x : R8), vecOfIntScaled (1 / 4) w⟫ = (intDot8 u w : ℝ) / (8 * Real.sqrt 2) := fun w ↦ by
    rw [hx_eq, inner_vecOfIntScaled]; ring
  ext t; rw [mem_dotSet_omega2160_iff_intFinset]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; rw [hinner w]
    have hz : intDot8 u w ∈ ({0, -4, 4, -8, 8} : Set ℤ) := hset ▸ ⟨w, hw, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h | h | h <;> rw [h] <;> push_cast
    · left; norm_num
    · right; left; ring
    · right; right; left; ring
    · right; right; right; left; ring
    · right; right; right; right; ring
  · have hhit : ∀ z : ℤ, z ∈ ({0, -4, 4, -8, 8} : Set ℤ) →
        ∃ w ∈ polytope241IntFinset, ⟪(x : R8), vecOfIntScaled (1 / 4) w⟫ =
          (z : ℝ) / (8 * Real.sqrt 2) := fun z hz ↦ by
      rcases hset.symm ▸ hz with ⟨w, hw, hdot⟩; exact ⟨w, hw, by rw [hinner w, hdot]⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    · rcases hhit 0 (by simp) with ⟨w, hw, h⟩; exact ⟨w, hw, by rw [h]; norm_num⟩
    · rcases hhit (-4) (by simp) with ⟨w, hw, h⟩; exact ⟨w, hw, by rw [h]; push_cast; ring⟩
    · rcases hhit 4 (by simp) with ⟨w, hw, h⟩; exact ⟨w, hw, by rw [h]; push_cast; ring⟩
    · rcases hhit (-8) (by simp) with ⟨w, hw, h⟩; exact ⟨w, hw, by rw [h]; push_cast; ring⟩
    · rcases hhit 8 (by simp) with ⟨w, hw, h⟩; exact ⟨w, hw, by rw [h]; push_cast; ring⟩

private lemma encard_e8_dotValues :
    ({0, -(1 / (2 * Real.sqrt 2)), 1 / (2 * Real.sqrt 2),
      -(1 / Real.sqrt 2), 1 / Real.sqrt 2} : Set ℝ).encard = 5 := by
  have hpos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
  have hlt : 1 / (2 * Real.sqrt 2) < 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 = 2 * (1 / (2 * Real.sqrt 2)) := by ring
    linarith
  rw [Set.encard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩),
    Set.encard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith, by linarith⟩),
    Set.encard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩),
    Set.encard_insert_of_notMem (by simp only [Set.mem_singleton_iff]; linarith),
    Set.encard_singleton]; norm_num

/-! ### 4. Proof of `Lemma \ref{E_8}` -/

private lemma neg_mem_dotSet_omega2160 {x : UnitSphere 7} {t : ℝ}
    (ht : t ∈ dotSet omega2160 x) : -t ∈ dotSet omega2160 x := by
  rw [mem_dotSet_omega2160_iff] at ht ⊢; rcases ht with ⟨y, hy, rfl⟩
  exact ⟨-y, (neg_mem_polytope241Set_iff y).mpr hy, by rw [coe_neg_sphere, inner_neg_right]⟩

private lemma not_three_pos_in_dotSet_of_encard_le_five {x : UnitSphere 7}
    (hx : (dotSet omega2160 x).encard ≤ 5) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haD : a ∈ dotSet omega2160 x) (hbD : b ∈ dotSet omega2160 x)
    (hcD : c ∈ dotSet omega2160 x) : False := by
  let S : Finset ℝ := {a, -a, b, -b, c, -c}
  have hsub : (S : Set ℝ) ⊆ dotSet omega2160 x := fun t ht ↦ by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact haD | exact hbD | exact hcD |
        exact neg_mem_dotSet_omega2160 haD | exact neg_mem_dotSet_omega2160 hbD |
        exact neg_mem_dotSet_omega2160 hcD
  have hcard : S.card = 6 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by linarith, hab, by linarith, hac, by linarith⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, neg_inj, Finset.mem_singleton, not_or]
        exact ⟨by linarith, hab, by linarith, hac⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by linarith, hbc, by linarith⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, neg_inj, not_or]
        exact ⟨by linarith, hbc⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
      Finset.card_singleton]
  have h6 : (6 : ENat) ≤ (dotSet omega2160 x).encard :=
    (show (6 : ENat) = (S : Set ℝ).encard by rw [Set.encard_coe_eq_coe_finsetCard, hcard]; rfl) ▸
      Set.encard_le_encard hsub
  exact absurd (h6.trans hx) (by decide)

private lemma abs_coord_mem_dotSet_omega2160 (x : UnitSphere 7) (i : Fin 8) :
    |(x : R8) i| ∈ dotSet omega2160 x := by
  rw [mem_dotSet_omega2160_iff_intFinset]
  let b : Bool := decide ((x : R8) i < 0)
  refine ⟨vec241II i b, (mem_polytope241IntFinset_iff _).mpr (Or.inr (Or.inl
    ((mem_typeIIIntFinset_iff _).mpr ⟨i, b, rfl⟩))), ?_⟩
  rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
    simp [RCLike.inner_apply, vecOfIntScaled_apply, vec241II_apply, hji])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [RCLike.inner_apply, conj_trivial, vecOfIntScaled_apply, vec241II_apply, ↓reduceIte, b]
  by_cases hlt : (x : R8) i < 0
  · simp [hlt, abs_of_neg hlt]
  · simp [hlt, abs_of_nonneg (not_lt.mp hlt)]

private lemma typeI_abs_sum_mem_dotSet (x : UnitSphere 7) {S : Finset (Fin 8)} (hS : S.card = 4)
    (flip : Finset (Fin 8)) :
    (∑ i ∈ S, (if i ∈ flip then -|(x : R8) i| else |(x : R8) i|)) / 2 ∈ dotSet omega2160 x := by
  let NegX := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i < 0
  let neg := symmDiff NegX flip
  rw [mem_dotSet_omega2160_iff_intFinset]
  refine ⟨vec241I S (S ∩ neg), (mem_polytope241IntFinset_iff _).mpr (Or.inl
    ((mem_typeIIntFinset_iff _).mpr ⟨S, hS, S ∩ neg, Finset.inter_subset_left, rfl⟩)), ?_⟩
  rw [PiLp.inner_apply, Finset.sum_congr rfl fun i _ ↦ show
    inner ℝ ((x : R8) i) ((vecOfIntScaled (1 / 4) (vec241I S (S ∩ neg))) i) =
      if i ∈ S then (if i ∈ flip then -|(x : R8) i| else |(x : R8) i|) / 2 else 0 by
    have hNX : i ∈ NegX ↔ (x : R8) i < 0 := by simp [NegX]
    simp only [RCLike.inner_apply, conj_trivial, vecOfIntScaled_apply, vec241I_apply,
      Finset.mem_inter, neg, Finset.mem_symmDiff, hNX]
    by_cases hiS : i ∈ S
    · by_cases hlt : (x : R8) i < 0
      · by_cases hf : i ∈ flip <;> simp [hiS, hlt, hf, abs_of_neg hlt] <;> ring
      · by_cases hf : i ∈ flip <;> simp [hiS, hlt, hf, abs_of_nonneg (not_lt.mp hlt)] <;> ring
    · simp [hiS],
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]

private lemma typeIII_signed_sum_mem_dotSet (x : UnitSphere 7) (k : Fin 8)
    {T : Finset (Fin 8)} (hodd : Odd T.card) :
    (∑ i : Fin 8, (if i = k then (3 : ℝ) else 1) *
      (if i ∈ T then -((x : R8) i) else (x : R8) i)) / 4 ∈ dotSet omega2160 x := by
  rw [mem_dotSet_omega2160_iff_intFinset]
  let T' := T.erase k
  have hTeq : (if Even T'.card then insert k T' else T') = T := by
    by_cases hmem : k ∈ T
    · have hc : T'.card + 1 = T.card := Finset.card_erase_add_one hmem
      have he : Even T'.card := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd he h, Finset.insert_erase hmem]
    · have hTe : T' = T := Finset.erase_eq_of_notMem hmem
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (hTe ▸ h) (Nat.not_even_iff_odd.mpr hodd), hTe]
  refine ⟨vec241III k T', (mem_polytope241IntFinset_iff _).mpr (Or.inr (Or.inr
    ((mem_typeIIIIntFinset_iff _).mpr ⟨k, T', Finset.notMem_erase k T, rfl⟩))), ?_⟩
  rw [PiLp.inner_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, vecOfIntScaled_apply, vec241III_apply, hTeq]
  by_cases hik : i = k
  · subst hik; by_cases hiT : i ∈ T <;> simp [hiT] <;> ring
  · by_cases hiT : i ∈ T <;> simp [hik, hiT] <;> ring

private lemma typeIII_abs_sum_of_zero_mem_dotSet (x : UnitSphere 7) {k₀ : Fin 8}
    (hk₀ : (x : R8) k₀ = 0) (flip : Finset (Fin 8)) :
    (∑ i : Fin 8, if i ∈ flip then -|(x : R8) i| else |(x : R8) i|) / 4 ∈ dotSet omega2160 x := by
  let NegX := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i < 0
  set N := (symmDiff NegX flip).erase k₀
  let T := if Odd N.card then N else insert k₀ N
  have hT_odd : Odd T.card := by
    dsimp only [T]; split_ifs with ho
    · exact ho
    · have hkN : k₀ ∉ N := Finset.notMem_erase k₀ _
      rw [Finset.card_insert_of_notMem hkN]
      rcases Nat.not_odd_iff_even.mp ho with ⟨m, hm⟩; exact ⟨m, by omega⟩
  convert typeIII_signed_sum_mem_dotSet x k₀ hT_odd using 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i = k₀
  · subst hik; simp [hk₀]
  · have hiT : i ∈ T ↔ i ∈ symmDiff NegX flip := by dsimp only [T, N]; split_ifs <;> simp [hik]
    have hNX : i ∈ NegX ↔ (x : R8) i < 0 := by simp [NegX]
    simp only [hik, ↓reduceIte, one_mul, hiT, Finset.mem_symmDiff, hNX]
    by_cases hlt : (x : R8) i < 0
    · by_cases hf : i ∈ flip <;> simp [hlt, hf, abs_of_neg hlt]
    · by_cases hf : i ∈ flip <;> simp [hlt, hf, abs_of_nonneg (not_lt.mp hlt)]

private lemma card_four_of_ne {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset (Fin 8)).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

private lemma sum_four_of_ne {a b c d : Fin 8} (f : Fin 8 → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ i ∈ ({a, b, c, d} : Finset (Fin 8)), f i = f a + f b + f c + f d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]; ring

private def nonzeroAbs (x : UnitSphere 7) : Finset ℝ :=
  (Finset.univ.image fun i : Fin 8 ↦ |(x : R8) i|).erase 0

private lemma nonzeroAbs_pos {x : UnitSphere 7} {v : ℝ} (hv : v ∈ nonzeroAbs x) : 0 < v := by
  rcases Finset.mem_erase.mp hv with ⟨hne, himg⟩
  rcases Finset.mem_image.mp himg with ⟨_, _, rfl⟩
  exact lt_of_le_of_ne (abs_nonneg _) hne.symm

private lemma nonzeroAbs_mem_dotSet {x : UnitSphere 7} {v : ℝ} (hv : v ∈ nonzeroAbs x) :
    v ∈ dotSet omega2160 x := by
  rcases Finset.mem_image.mp (Finset.mem_erase.mp hv).2 with ⟨i, _, rfl⟩
  exact abs_coord_mem_dotSet_omega2160 x i

private lemma two_absVals_card_bounds {x : UnitSphere 7} {b c : ℝ} (hb0 : 0 < b) (hbc : b < c)
    (honly : ∀ u : ℝ, 0 < u → u ∈ dotSet omega2160 x → u = b ∨ u = c)
    (hSb_ne : (Finset.univ.filter fun i : Fin 8 ↦ |(x : R8) i| = b).Nonempty)
    (hSc_ne : (Finset.univ.filter fun i : Fin 8 ↦ |(x : R8) i| = c).Nonempty) :
    (Finset.univ.filter fun i : Fin 8 ↦ |(x : R8) i| = c).card = 1 ∧
      (Finset.univ.filter fun i : Fin 8 ↦ |(x : R8) i| = b).card ≤ 2 := by
  set Sb := Finset.univ.filter fun i : Fin 8 ↦ |(x : R8) i| = b
  set Sc := Finset.univ.filter fun i : Fin 8 ↦ |(x : R8) i| = c
  have hne_bc : ∀ i ∈ Sb, ∀ j ∈ Sc, i ≠ j := fun i hi j hj h ↦ by
    have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp (h ▸ hj)).2; linarith
  constructor
  · by_contra hne1
    obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ :=
      Finset.one_lt_card.mp (by have := Finset.card_pos.mpr hSc_ne; omega : 1 < Sc.card)
    obtain ⟨j₁, hj₁⟩ := hSb_ne
    have hlt : ({i₁, i₂, j₁} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
      have h3 : ({i₁, i₂, j₁} : Finset (Fin 8)).card ≤ 3 :=
        (Finset.card_insert_le i₁ {i₂, j₁}).trans
          (Nat.succ_le_succ ((Finset.card_insert_le i₂ {j₁}).trans (by simp)))
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨j₂, _, hj₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₂
    have hdot := typeI_abs_sum_mem_dotSet x (card_four_of_ne hj₂.1 hj₂.2.1 hj₂.2.2 h12
      (hne_bc j₁ hj₁ i₁ hi₁).symm (hne_bc j₁ hj₁ i₂ hi₂).symm) ∅
    simp only [Finset.notMem_empty, ↓reduceIte] at hdot
    rw [sum_four_of_ne (fun i ↦ |(x : R8) i|) hj₂.1 hj₂.2.1 hj₂.2.2 h12
        (hne_bc j₁ hj₁ i₁ hi₁).symm (hne_bc j₁ hj₁ i₂ hi₂).symm,
      (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2,
      (Finset.mem_filter.mp hj₁).2] at hdot
    have := abs_nonneg ((x : R8) j₂)
    rcases honly _ (by linarith) hdot with h | h <;> linarith
  · by_contra hgt2; push Not at hgt2
    obtain ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt2
    obtain ⟨i₁, hi₁⟩ := hSc_ne
    have hi1j1 := (hne_bc j₁ hj₁ i₁ hi₁).symm
    have hi1j2 := (hne_bc j₂ hj₂ i₁ hi₁).symm
    have hi1j3 := (hne_bc j₃ hj₃ i₁ hi₁).symm
    have hdot := typeI_abs_sum_mem_dotSet x (card_four_of_ne hi1j1 hi1j2 hi1j3 h12 h13 h23) {j₃}
    rw [sum_four_of_ne _ hi1j1 hi1j2 hi1j3 h12 h13 h23] at hdot
    simp only [Finset.mem_singleton, hi1j3, h13, h23, ↓reduceIte, (Finset.mem_filter.mp hi₁).2,
      (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2, (Finset.mem_filter.mp hj₃).2]
      at hdot
    rcases honly _ (by linarith) hdot with h | h <;> linarith

private lemma card_nonzeroAbs_ne_two {x : UnitSphere 7} (hx : (dotSet omega2160 x).encard ≤ 5) :
    (nonzeroAbs x).card ≠ 2 := by
  intro hcard2
  obtain ⟨v₁, v₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
  obtain ⟨b, c, hbc, hpair'⟩ : ∃ b c : ℝ, b < c ∧ nonzeroAbs x = {b, c} :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨v₁, v₂, h, hpair⟩)
      (fun h ↦ ⟨v₂, v₁, h, by rw [hpair, Finset.pair_comm]⟩)
  have hb_mem : b ∈ nonzeroAbs x := by rw [hpair']; simp
  have hc_mem : c ∈ nonzeroAbs x := by rw [hpair']; simp
  have hb0 : 0 < b := nonzeroAbs_pos hb_mem
  have hc0 : 0 < c := nonzeroAbs_pos hc_mem
  have honly : ∀ u : ℝ, 0 < u → u ∈ dotSet omega2160 x → u = b ∨ u = c := fun u hu huD ↦ by
    by_contra hnot; push Not at hnot
    exact not_three_pos_in_dotSet_of_encard_le_five hx hu hb0 hc0 hnot.1 hnot.2 hbc.ne
      huD (nonzeroAbs_mem_dotSet hb_mem) (nonzeroAbs_mem_dotSet hc_mem)
  set Sb := Finset.univ.filter fun i : Fin 8 ↦ |(x : R8) i| = b
  set Sc := Finset.univ.filter fun i : Fin 8 ↦ |(x : R8) i| = c
  set S0 := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i = 0
  have hSb_ne : Sb.Nonempty := by
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hb_mem).2 with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hSc_ne : Sc.Nonempty := by
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hc_mem).2 with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hpart : ∀ i : Fin 8, i ∈ Sb ∨ i ∈ Sc ∨ i ∈ S0 := fun i ↦ by
    by_cases h0 : (x : R8) i = 0
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩))
    · have hm : |(x : R8) i| ∈ nonzeroAbs x :=
        Finset.mem_erase.mpr ⟨abs_ne_zero.mpr h0, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      rw [hpair', Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun h ↦ Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        (fun h ↦ Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
  obtain ⟨hSc_card, hSb_le⟩ := two_absVals_card_bounds hb0 hbc honly hSb_ne hSc_ne
  change Sc.card = 1 at hSc_card; change Sb.card ≤ 2 at hSb_le
  have hsum_all : ∑ i : Fin 8, |(x : R8) i| = c + (Sb.card : ℝ) * b := by
    rw [show (Finset.univ : Finset (Fin 8)) = (Sb ∪ Sc) ∪ S0 by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
        rcases hpart i with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h,
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have h0 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;>
          (have := (Finset.mem_filter.mp h).2; rw [h0, abs_zero] at this; linarith)),
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith),
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, hSc_card,
      one_nsmul,
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, abs_zero],
      Finset.sum_const_zero]; ring
  obtain ⟨k₀, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have := Finset.card_union_le Sb Sc; rw [Finset.card_univ, Fintype.card_fin]; omega :
    (Sb ∪ Sc).card < (Finset.univ : Finset (Fin 8)).card)
  rw [Finset.mem_union, not_or] at hnot
  have hk₀_zero : (x : R8) k₀ = 0 := (Finset.mem_filter.mp
    ((hpart k₀).resolve_left hnot.1 |>.resolve_left hnot.2)).2
  have hu1 := typeIII_abs_sum_of_zero_mem_dotSet x hk₀_zero ∅
  simp only [Finset.notMem_empty, ↓reduceIte, hsum_all] at hu1
  obtain ⟨j₁, hj₁⟩ := hSb_ne
  have hu2 := typeIII_abs_sum_of_zero_mem_dotSet x hk₀_zero {j₁}
  rw [Finset.sum_congr rfl fun i _ ↦ show
      (if i ∈ ({j₁} : Finset (Fin 8)) then -|(x : R8) i| else |(x : R8) i|) =
        |(x : R8) i| - if i = j₁ then 2 * b else 0 by
      by_cases hij : i = j₁
      · subst hij; simp [(Finset.mem_filter.mp hj₁).2]; ring
      · simp [hij],
    Finset.sum_sub_distrib, Finset.sum_ite_eq', hsum_all] at hu2
  simp only [Finset.mem_univ, ↓reduceIte] at hu2
  rcases (by have := Finset.card_pos.mpr ⟨j₁, hj₁⟩; omega : Sb.card = 1 ∨ Sb.card = 2) with h1 | h2
  · rw [h1] at hu1 hu2; simp only [Nat.cast_one, one_mul] at hu1 hu2
    rcases honly _ (by linarith only [hb0, hc0]) hu1 with h1eq | h1eq <;>
      rcases honly _ (by linarith only [hb0, hc0, hbc]) hu2 with h2eq | h2eq <;>
      (rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)] at h1eq h2eq
       linarith only [h1eq, h2eq, hb0, hc0, hbc])
  · rw [h2] at hu1 hu2; simp only [Nat.cast_ofNat] at hu1 hu2
    rcases honly _ (by linarith only [hb0, hc0]) hu1 with h1eq | h1eq <;>
      rcases honly _ (by linarith only [hb0, hc0]) hu2 with h2eq | h2eq <;>
      (rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)] at h1eq h2eq
       linarith only [h1eq, h2eq, hb0, hc0, hbc])

private lemma card_support_two_or_eight {x : UnitSphere 7}
    (hx : (dotSet omega2160 x).encard ≤ 5) {a : ℝ} (ha0 : 0 < a) (haD : a ∈ dotSet omega2160 x)
    (hcoord : ∀ i : Fin 8, (x : R8) i = 0 ∨ |(x : R8) i| = a)
    (hS_pos : 1 ≤ (Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0).card) :
    (Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0).card = 2 ∨
      (Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0).card = 8 := by
  set S := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0
  have hS_le : S.card ≤ 8 := (Finset.card_le_univ S).trans (by simp)
  have hne1 : S.card ≠ 1 := by
    intro h1; obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h1
    have hk₀_abs : |(x : R8) k₀| = a :=
      (hcoord k₀).resolve_left (Finset.mem_filter.mp (show k₀ ∈ S by rw [hk₀]; simp)).2
    have hother : ∀ i ≠ k₀, (x : R8) i = 0 := fun i hik ↦ by
      by_contra hne
      exact hik (Finset.mem_singleton.mp (hk₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase k₀)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
          omega : 3 ≤ (Finset.univ.erase k₀).card)
    have hkR : k₀ ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
    have h12D : a / 2 ∈ dotSet omega2160 x := by
      have hdot := typeI_abs_sum_mem_dotSet x
        (show (insert k₀ R).card = 4 by rw [Finset.card_insert_of_notMem hkR, hRcard]) ∅
      simp only [Finset.notMem_empty, ↓reduceIte] at hdot
      rwa [Finset.sum_eq_single k₀ (fun i _ hik ↦ by rw [hother i hik, abs_zero])
        (fun h ↦ absurd (Finset.mem_insert_self k₀ R) h), hk₀_abs] at hdot
    have h34D : 3 * a / 4 ∈ dotSet omega2160 x := by
      let T : Finset (Fin 8) := if (x : R8) k₀ < 0 then {k₀} else {if k₀ = 0 then 1 else 0}
      have hdot := typeIII_signed_sum_mem_dotSet x k₀ (T := T)
        (by dsimp only [T]; split_ifs <;> simp)
      rw [Finset.sum_eq_single k₀ (fun i _ hik ↦ by rw [hother i hik]; simp)
        (fun h ↦ absurd (Finset.mem_univ k₀) h)] at hdot
      simp only [↓reduceIte, T] at hdot
      by_cases hlt : (x : R8) k₀ < 0
      · simp only [hlt, ↓reduceIte, Finset.mem_singleton] at hdot
        rw [abs_of_neg hlt] at hk₀_abs; convert hdot using 1; linarith
      · have hne' : k₀ ≠ (if k₀ = 0 then (1 : Fin 8) else 0) := by
          by_cases h0 : k₀ = 0 <;> simp [h0]
        simp only [hlt, ↓reduceIte, Finset.mem_singleton, hne'] at hdot
        rw [abs_of_nonneg (not_lt.mp hlt)] at hk₀_abs; convert hdot using 1; linarith
    exact not_three_pos_in_dotSet_of_encard_le_five hx (by linarith) (by linarith) ha0
      (by linarith) (by linarith) (by linarith) h12D h34D haD
  have hne3 : S.card ≠ 3 := by
    intro h3
    obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < S.card)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
      rw [Finset.card_univ, Fintype.card_fin]; omega : S.card < (Finset.univ : Finset (Fin 8)).card)
    have hj0_zero : (x : R8) j₀ = 0 := by
      by_contra hne; exact hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hne⟩)
    have hj01 : j₀ ≠ i₁ := fun h ↦ hj₀ (h ▸ hi₁)
    have hj02 : j₀ ≠ i₂ := fun h ↦ hj₀ (h ▸ hi₂)
    have hj03 : j₀ ≠ i₃ := fun h ↦ hj₀ (h ▸ hi₃)
    have hQ4 := card_four_of_ne hj01 hj02 hj03 h12 h13 h23
    have hi1a := (hcoord i₁).resolve_left (Finset.mem_filter.mp hi₁).2
    have hi2a := (hcoord i₂).resolve_left (Finset.mem_filter.mp hi₂).2
    have hi3a := (hcoord i₃).resolve_left (Finset.mem_filter.mp hi₃).2
    have h32D : 3 * a / 2 ∈ dotSet omega2160 x := by
      have hdot := typeI_abs_sum_mem_dotSet x hQ4 ∅
      simp only [Finset.notMem_empty, ↓reduceIte] at hdot
      rw [sum_four_of_ne _ hj01 hj02 hj03 h12 h13 h23, hj0_zero, abs_zero, hi1a, hi2a, hi3a]
        at hdot; convert hdot using 1; ring
    have h12D : a / 2 ∈ dotSet omega2160 x := by
      have hdot := typeI_abs_sum_mem_dotSet x hQ4 {i₃}
      rw [sum_four_of_ne _ hj01 hj02 hj03 h12 h13 h23] at hdot
      simp only [Finset.mem_singleton, hj03, h13, h23, ↓reduceIte,
        hj0_zero, abs_zero, hi1a, hi2a, hi3a] at hdot; convert hdot using 1; ring
    exact not_three_pos_in_dotSet_of_encard_le_five hx (by linarith) ha0 (by linarith)
      (by linarith) (by linarith) (by linarith) h12D haD h32D
  have hnot_4_to_7 : ¬ (4 ≤ S.card ∧ S.card ≤ 7) := by
    rintro ⟨hge4, hle7⟩
    obtain ⟨Q, hQsub, hQ4⟩ := Finset.exists_subset_card_eq hge4
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
      rw [Finset.card_univ, Fintype.card_fin]; omega : S.card < (Finset.univ : Finset (Fin 8)).card)
    have hj0_zero : (x : R8) j₀ = 0 := by
      by_contra hne; exact hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hne⟩)
    have h2aD : 2 * a ∈ dotSet omega2160 x := by
      have hdot := typeI_abs_sum_mem_dotSet x hQ4 ∅
      simp only [Finset.notMem_empty, ↓reduceIte] at hdot
      rw [Finset.sum_congr rfl fun i hi ↦
          (hcoord i).resolve_left (Finset.mem_filter.mp (hQsub hi)).2,
        Finset.sum_const, hQ4, nsmul_eq_mul] at hdot; convert hdot using 1; norm_num; ring
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    have hj0Q : j₀ ∉ Q.erase q₀ := fun h ↦ hj₀ (hQsub (Finset.mem_of_mem_erase h))
    have h32D : 3 * a / 2 ∈ dotSet omega2160 x := by
      have hdot := typeI_abs_sum_mem_dotSet x (show (insert j₀ (Q.erase q₀)).card = 4 by
        rw [Finset.card_insert_of_notMem hj0Q, Finset.card_erase_of_mem hq₀, hQ4]) ∅
      simp only [Finset.notMem_empty, ↓reduceIte] at hdot
      rw [Finset.sum_insert hj0Q, hj0_zero, abs_zero, zero_add,
        Finset.sum_congr rfl fun i hi ↦
          (hcoord i).resolve_left (Finset.mem_filter.mp (hQsub (Finset.mem_of_mem_erase hi))).2,
        Finset.sum_const, Finset.card_erase_of_mem hq₀, hQ4, nsmul_eq_mul] at hdot
      convert hdot using 1
    exact not_three_pos_in_dotSet_of_encard_le_five hx ha0 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) haD h32D h2aD
  omega

private lemma mem_e8RootSet_of_mem_dualConfig_five {x : UnitSphere 7}
    (hx : x ∈ dualConfig 5 omega2160) : x ∈ e8RootSet := by
  rw [mem_dualConfig_iff] at hx
  have hnorm : ∑ i : Fin 8, ((x : R8) i) ^ 2 = 1 := by
    rw [← show ‖(x : R8)‖ ^ 2 = ∑ i : Fin 8, ((x : R8) i) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs],
      mem_sphere_zero_iff_norm.mp x.2, one_pow]
  have habs_ne : (nonzeroAbs x).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ i : Fin 8, (x : R8) i = 0 := fun i ↦ by
      by_contra hne
      have : |(x : R8) i| ∈ nonzeroAbs x :=
        Finset.mem_erase.mpr ⟨abs_ne_zero.mpr hne, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    simp [hall0] at hnorm
  have habs_le : (nonzeroAbs x).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
    exact not_three_pos_in_dotSet_of_encard_le_five hx (nonzeroAbs_pos ha) (nonzeroAbs_pos hb)
      (nonzeroAbs_pos hc) hab hac hbc (nonzeroAbs_mem_dotSet ha) (nonzeroAbs_mem_dotSet hb)
      (nonzeroAbs_mem_dotSet hc)
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by
    have := card_nonzeroAbs_ne_two hx; have := Finset.card_pos.mpr habs_ne; omega :
    (nonzeroAbs x).card = 1)
  have ha_mem : a ∈ nonzeroAbs x := ha_eq ▸ Finset.mem_singleton_self a
  have ha0 : 0 < a := nonzeroAbs_pos ha_mem
  let S := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0
  have hcoord : ∀ i : Fin 8, (x : R8) i = 0 ∨ |(x : R8) i| = a := fun i ↦ by
    by_cases h0 : (x : R8) i = 0
    · exact Or.inl h0
    · exact Or.inr (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_erase.mpr
        ⟨abs_ne_zero.mpr h0, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩))
  have hS_norm : (S.card : ℝ) * a ^ 2 = 1 := by
    rw [Finset.sum_congr rfl fun i _ ↦ show ((x : R8) i) ^ 2 = if i ∈ S then a ^ 2 else 0 by
        by_cases hiS : i ∈ S
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiS h, ← sq_abs,
            (hcoord i).resolve_left (Finset.mem_filter.mp hiS).2]
        · have h0 : (x : R8) i = 0 := by
            by_contra hne; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiS, h0, zero_pow (by norm_num)],
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hnorm
    exact hnorm
  have hS_pos : 1 ≤ S.card := by
    by_contra h0; rw [show S.card = 0 by omega] at hS_norm; norm_num at hS_norm
  rcases card_support_two_or_eight hx ha0 (nonzeroAbs_mem_dotSet ha_mem) hcoord hS_pos with h2 | h8
  · refine (mem_e8RootSet_iff x).mpr (Or.inl ((mem_e8Type1Set_iff x).mpr ⟨h2, fun i ↦ ?_⟩))
    have ha_eq2 : a = 1 / Real.sqrt 2 := by
      rw [h2] at hS_norm; norm_num at hS_norm
      exact (sq_eq_sq₀ ha0.le (by positivity)).mp (by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; linarith only [hS_norm])
    exact (hcoord i).elim Or.inl fun habs ↦
      (eq_or_eq_neg_of_abs_eq (ha_eq2 ▸ habs)).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  · refine (mem_e8RootSet_iff x).mpr (Or.inr ((mem_e8Type2Set_iff x).mpr ?_))
    have ha_eq8 : a = 1 / (2 * Real.sqrt 2) := by
      rw [h8] at hS_norm; norm_num at hS_norm
      exact (sq_eq_sq₀ ha0.le (by positivity)).mp (by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; linarith only [hS_norm])
    have habs_all : ∀ i : Fin 8, |(x : R8) i| = a := fun i ↦
      (hcoord i).resolve_left (Finset.mem_filter.mp
        (show i ∈ S by rw [Finset.eq_univ_of_card S (by rw [h8, Fintype.card_fin])]; simp)).2
    refine ⟨fun i ↦ eq_or_eq_neg_of_abs_eq (ha_eq8 ▸ habs_all i), ?_⟩
    by_contra hnot_even
    let NegX := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i < 0
    have hoddX : Odd NegX.card := Nat.not_even_iff_odd.mp hnot_even
    have heval_E : ∀ E : Finset (Fin 8), Even E.card → (0 : Fin 8) ∉ E →
        (10 - 2 * (E.card : ℝ)) * a / 4 ∈ dotSet omega2160 x := fun E hE_even h0E ↦ by
      let T := symmDiff NegX E
      have hT_odd : Odd T.card := by
        have hpar : T.card + 2 * (NegX ∩ E).card = NegX.card + E.card :=
          card_symmDiff_parity NegX E
        rcases hoddX with ⟨m, hm⟩; rcases hE_even with ⟨r, hr⟩
        exact ⟨m + r - (NegX ∩ E).card, by omega⟩
      have hdot := typeIII_signed_sum_mem_dotSet x 0 hT_odd
      rw [Finset.sum_congr rfl fun i _ ↦ show (if i = 0 then (3 : ℝ) else 1) *
          (if i ∈ T then -((x : R8) i) else (x : R8) i) =
          a + (if i = 0 then 2 * a else 0) - (if i ∈ E then 2 * a else 0) by
          have hiNX : i ∈ NegX ↔ (x : R8) i < 0 := by simp [NegX]
          have hiT : i ∈ T ↔ (i ∈ NegX ∧ i ∉ E ∨ i ∈ E ∧ i ∉ NegX) := Finset.mem_symmDiff
          have habs := habs_all i
          by_cases hi0 : i = 0
          · subst hi0; by_cases hlt : (x : R8) 0 < 0
            · rw [abs_of_neg hlt] at habs; simp [hiT, hiNX.mpr hlt, h0E]; linarith
            · rw [abs_of_nonneg (not_lt.mp hlt)] at habs; simp [hiT, hiNX, hlt, h0E]; linarith
          · by_cases hlt : (x : R8) i < 0
            · rw [abs_of_neg hlt] at habs; by_cases hiE : i ∈ E <;>
                simp [hi0, hiT, hiNX.mpr hlt, hiE] <;> linarith
            · rw [abs_of_nonneg (not_lt.mp hlt)] at habs; by_cases hiE : i ∈ E <;>
                simp [hi0, hiT, hiNX, hlt, hiE] <;> linarith,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Finset.sum_ite_eq', Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const] at hdot
      simp only [Finset.mem_univ, ↓reduceIte, nsmul_eq_mul] at hdot
      convert hdot using 1; norm_num; ring
    exact not_three_pos_in_dotSet_of_encard_le_five hx (a := 2 * a / 4) (b := 6 * a / 4)
      (c := 10 * a / 4) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
      (by have h := heval_E {1, 2, 3, 4} (by decide) (by decide)
          rw [show ({1, 2, 3, 4} : Finset (Fin 8)).card = 4 by decide] at h
          convert h using 1; norm_num)
      (by have h := heval_E {1, 2} (by decide) (by decide)
          rw [show ({1, 2} : Finset (Fin 8)).card = 2 by decide] at h
          convert h using 1; norm_num)
      (by simpa using heval_E ∅ ⟨0, rfl⟩ (by simp))

/-- **`Lemma \ref{E_8}` (dual configuration)**: `dualConfig 5 omega2160 = e8RootSet`. -/
theorem lemma_E8_dualConfig_five : dualConfig 5 omega2160 = e8RootSet := by
  ext x
  exact ⟨mem_e8RootSet_of_mem_dualConfig_five, fun hx ↦ by
    rw [mem_dualConfig_iff, lemma_E8_dotSet_e8Root hx, encard_e8_dotValues]; exact le_rfl⟩

/-- **`Lemma \ref{E_8}` (range form)**: `dualConfig 5 omega2160 = Set.range omega240`. -/
theorem lemma_E8_dualConfig_five_eq_range : dualConfig 5 omega2160 = Set.range omega240 := by
  rw [lemma_E8_dualConfig_five, range_omega240]

/-- **`Lemma \ref{E_8}` (lower bound on dot-product count)**: every `x ∈ S^7` forms at least
five distinct inner products with $\overline{\omega}_{2160}$. -/
theorem lemma_E8_card_ge_five (x : UnitSphere 7) : 5 ≤ (dotSet omega2160 x).encard := by
  by_cases hle : (dotSet omega2160 x).encard ≤ 5
  · have hx := mem_e8RootSet_of_mem_dualConfig_five ((mem_dualConfig_iff _ _ _).mpr hle)
    rw [lemma_E8_dotSet_e8Root hx, encard_e8_dotValues]
  · exact (lt_of_not_ge hle).le

/-- Corollary of `Lemma \ref{E_8}`: `dualConfig 4 omega2160 = ∅`. -/
theorem lemma_E8_dualConfig_four_empty : dualConfig 4 omega2160 = ∅ := by
  ext x; simp only [mem_dualConfig_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact lt_of_lt_of_le (by decide : (4 : ENat) < 5) (lemma_E8_card_ge_five x)

/-- Corollary of `Lemma \ref{E_8}`: $\overline{\omega}_{2160}$ is not `4`-stiff. -/
theorem lemma_E8_not_isMStiff_four : ¬ IsMStiff 4 omega2160 := fun hstiff ↦ by
  have hne := hstiff.dualConfig_nonempty
  rw [lemma_E8_dualConfig_four_empty] at hne; exact Set.not_nonempty_empty hne

/-! ### 5. `Theorem \ref{2_41p}`: Universal Minima of the $2_{41}$ Potential -/

/-- **`Theorem \ref{2_41p}` (`\eqref{star1}`)**: let `g` be an admissible potential function
whose derivatives `g^{(8)}`, `g^{(9)}`, and `g^{(10)}` are nonnegative on `(-1, 1)`. Then every
point `x* ∈ e8RootSet` (`= Set.range omega240`) achieves the absolute minimum of the `g`-potential
of the $2_{41}$ polytope $\overline{\omega}_{2160}$ on `S^7`. If in addition `g^{(10)} > 0` on
`(-1, 1)`, then the absolute minimum is achieved only at points of `e8RootSet`. -/
theorem theorem_2_41p {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 10,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hnonneg8 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv 8 (fun s ↦ (g s).toReal) s)
    (hnonneg9 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv 9 (fun s ↦ (g s).toReal) s)
    (hnonneg10 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv 10 (fun s ↦ (g s).toReal) s) :
    (∀ xstar ∈ e8RootSet,
      IsMinOnSphere (potential g omega2160) xstar ∧
        infPotential g omega2160 = potential g omega2160 xstar) ∧
      ((∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        0 < iteratedDeriv 10 (fun s ↦ (g s).toReal) s) →
        ∀ x : UnitSphere 7, IsMinOnSphere (potential g omega2160) x → x ∈ e8RootSet) := by
  let t : Fin 5 → ℝ := fun j ↦ match j.1 with
    | 0 => -(1 / Real.sqrt 2)
    | 1 => -(1 / (2 * Real.sqrt 2))
    | 2 => 0
    | 3 => 1 / (2 * Real.sqrt 2)
    | _ => 1 / Real.sqrt 2
  have hsq_pos : 0 < Real.sqrt 2 := by positivity
  have hsq_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhalf_pos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
  have hhalf_lt : 1 / (2 * Real.sqrt 2) < 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 = 2 * (1 / (2 * Real.sqrt 2)) := by ring
    linarith
  have hinv_lt1 : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hsq_pos]; exact hsq_gt1
  have hsum_t : ∑ j : Fin 5, t j = 0 := by simp [Fin.sum_univ_five, t]
  have hrange_t : Set.range t =
      {0, -(1 / (2 * Real.sqrt 2)), 1 / (2 * Real.sqrt 2),
        -(1 / Real.sqrt 2), 1 / Real.sqrt 2} := by
    ext s; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ by fin_cases j <;> simp [t], fun h ↦ by
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨2, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨0, rfl⟩ | exact ⟨4, rfl⟩⟩
  have hD_eq : {x : UnitSphere 7 | dotSet omega2160 x ⊆ Set.range t} = e8RootSet := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hsub ↦ mem_e8RootSet_of_mem_dualConfig_five ((mem_dualConfig_iff _ _ _).mpr ?_),
      fun hx ↦ by rw [lemma_E8_dotSet_e8Root hx, hrange_t]⟩
    calc (dotSet omega2160 x).encard ≤ (Set.range t).encard := Set.encard_le_encard hsub
      _ = 5 := by rw [hrange_t, encard_e8_dotValues]
  have hgen := theorem_generalth (d := 7) (m := 5) (N := 2160) (by omega) (by omega)
    omega2160
    (fun k hk _ ↦ polytope241_mem_indexSet k (by
      rw [Set.mem_Icc] at hk; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega))
    t
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;>
        first | omega | (simp only [t]; linarith))
    (fun j ↦ by fin_cases j <;> simp only [Set.mem_Ioo, t] <;> constructor <;> linarith)
    (by rw [hsum_t]; change (0 : ℝ) < (1 / Real.sqrt 2) / 2; positivity)
    (by
      rw [hsum_t]
      simp only [Fin.sum_univ_five, t, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
      rw [neg_sq, neg_sq, div_pow, div_pow, one_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num)
    (by rw [hD_eq]; exact ⟨omega240 0, range_omega240 ▸ Set.mem_range_self 0⟩)
    hg hreg hnonneg8 hnonneg9 hnonneg10
  dsimp only at hgen; rwa [hD_eq] at hgen

end Papers.arxiv_2301_06623

end
