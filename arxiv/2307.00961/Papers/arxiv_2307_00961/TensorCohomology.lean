module

public import Papers.arxiv_2307_00961.HigherCohomology

import Papers.arxiv_2307_00961.TensorCoboundarySquare
import Mathlib.Tactic.Abel

/-!
# General 3-Hom-Leibniz Cohomology Groups (`δ² = 0` in All Degrees)

Proves `δ ∘ δ = 0` in every degree `n + 1 ≥ 1` on `ThreeHomLeibnizRep.TensorCochainN` and constructs
the general 3-Hom-Leibniz cocycles `Z^{n+1}_{3HLei}(L, V)`, coboundaries `B^{n+1}_{3HLei}(L, V)`,
and cohomology groups `H^{n+1}_{3HLei}(L, V)` for all `n : ℕ` (`n + 1 ≥ 1`).

## Main declarations

- `ThreeHomLeibnizRep.tensorCoboundaryN_comp_tensorCoboundaryN`: proof that `δ ∘ δ = 0` on
  `M.TensorCochainN n` for every `n : ℕ`.
- `ThreeHomLeibnizRep.TensorCocyclesN`, `ThreeHomLeibnizRep.TensorCoboundariesN`,
  `ThreeHomLeibnizRep.TensorCohomologyN`, `ThreeHomLeibnizRep.tensorCohomologyClassN`:
  cocycles, coboundaries, and cohomology quotients `H^{n+1}_{3HLei}(L, V)` for all `n : ℕ`.
-/

public section

namespace Papers.arxiv_2307_00961

open scoped TensorProduct

universe u v w

namespace ThreeHomLeibnizRep

open CoboundarySq

section DeltaSquaredZeroRest

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLeibnizAlgebra K L}

private lemma pairTwist_pow_apply_succ (A : ThreeHomLeibnizAlgebra K L) (n : ℕ)
    (x : L ⊗[K] L) :
    (A.pairTwist ^ n) (A.pairTwist x) = (A.pairTwist ^ (n + 1)) x := by
  change ((A.pairTwist ^ n) * A.pairTwist) x = (A.pairTwist ^ (n + 1)) x
  rw [← pow_succ]

/-! #### Group B: `(O1, I2) + (O2, I1) + (O2, I2) = 0` -/

private noncomputable def tO1I2Term (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L)
    (j₁ k₁ : Fin (n + 2)) (hjk₁ : j₁ < k₁) (j₂ : Fin (n + 1)) : V :=
  ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
    f (fun i ↦ A.pairTwist (q1 A j₁ k₁ hjk₁ p (j₂.succAbove i)))
      (A.pairAct (q1 A j₁ k₁ hjk₁ p j₂) (A.twist z))

private noncomputable def tO1I2OffSum (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ j₂ : Fin (n + 1),
        if _hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
          tO1I2Term A f p z j₁ k₁ hjk₁ j₂
        else 0
    else 0

private noncomputable def tO1I2DiagSum (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      tO1I2Term A f p z j₁ k₁ hjk₁ (k₁.pred (Fin.ne_zero_of_lt hjk₁))
    else 0

private noncomputable def tO1I2FTerm (A : ThreeHomLeibnizAlgebra K L) {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ L ⊗[K] L) (L →ₗ[K] V))
    (p : Fin (n + 2) → L ⊗[K] L) (z : L)
    (j₁ : Fin (n + 2)) (j₂ : Fin (n + 1)) (k₁ : Fin (n + 2)) : V :=
  if hjk₁ : j₁ < k₁ ∧ k₁ ≠ j₁.succAbove j₂ then
    ((-1 : ℤ) ^ (j₁.1 + j₂.1)) •
      f (j₂.removeNth (Function.update
          (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove i))))
          (k₁.pred (Fin.ne_zero_of_lt hjk₁.1)) (A.pairTwist (A.pairBracket (p j₁) (p k₁)))))
        (A.twist (A.pairAct (p (j₁.succAbove j₂)) z))
  else 0

private lemma tO1I2_off_add_tO2I1 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I2OffSum A f.1 p z + tO2I1 M f p z = 0 := by
  let F (j₁ : Fin (n + 2)) (j₂ : Fin (n + 1)) : V :=
    ∑ k₁ : Fin (n + 2), tO1I2FTerm A f.1 p z j₁ j₂ k₁
  have hL : tO1I2OffSum A f.1 p z = ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), F j₁ j₂ := by
    dsimp only [tO1I2OffSum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have hpush : (∑ k₁ : Fin (n + 2),
        if hjk₁ : j₁ < k₁ then
          ∑ j₂ : Fin (n + 1),
            if hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
              tO1I2Term A f.1 p z j₁ k₁ hjk₁ j₂
            else 0
        else 0) =
        ∑ j₂ : Fin (n + 1), ∑ k₁ : Fin (n + 2),
          if hjk₁ : j₁ < k₁ then
            if hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
              tO1I2Term A f.1 p z j₁ k₁ hjk₁ j₂
            else 0
          else 0 := by
      have hsplit_if : ∀ k₁ : Fin (n + 2),
          (if hjk₁ : j₁ < k₁ then
            ∑ j₂ : Fin (n + 1),
              if hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
                tO1I2Term A f.1 p z j₁ k₁ hjk₁ j₂
              else 0
          else 0) =
          ∑ j₂ : Fin (n + 1),
            if hjk₁ : j₁ < k₁ then
              if hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
                tO1I2Term A f.1 p z j₁ k₁ hjk₁ j₂
              else 0
            else 0 := fun k₁ ↦ by by_cases hjk₁ : j₁ < k₁ <;> simp [hjk₁]
      simp_rw [hsplit_if]
      exact Finset.sum_comm
    rw [hpush]
    dsimp only [F, tO1I2Term, tO1I2FTerm]
    refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
    by_cases hjk₁ : j₁ < k₁
    · have hiff : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) ↔ k₁ ≠ j₁.succAbove j₂ := by
        constructor
        · intro h heq; apply h
          exact Fin.succAbove_right_injective (heq.symm.trans (succAbove_pred_of_lt hjk₁).symm)
        · intro h heq; apply h; rw [heq, succAbove_pred_of_lt hjk₁]
      by_cases hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁)
      · have hcond : j₁ < k₁ ∧ k₁ ≠ j₁.succAbove j₂ := ⟨hjk₁, hiff.mp hj₂⟩
        rw [dite_eq_left hjk₁, dite_eq_left hj₂, dite_eq_left hcond]
        rw [q1_apply_ne hjk₁ p hj₂, A.twist_pairAct]
        congr 1; congr 1
        refine congrArg f.1 (funext fun i ↦ ?_)
        simp only [Fin.removeNth_apply]
        by_cases hi : j₂.succAbove i = k₁.pred (Fin.ne_zero_of_lt hjk₁)
        · rw [hi, q1_apply_self, Function.update_self]
        · rw [q1_apply_ne hjk₁ p hi, Function.update_of_ne hi]
      · have hcond : ¬ (j₁ < k₁ ∧ k₁ ≠ j₁.succAbove j₂) := fun hh ↦ hj₂ (hiff.mpr hh.2)
        rw [dite_eq_left hjk₁, dite_eq_right hj₂, dite_eq_right hcond]
    · have hcond : ¬ (j₁ < k₁ ∧ k₁ ≠ j₁.succAbove j₂) := fun hh ↦ hjk₁ hh.1
      rw [dite_eq_right hjk₁, dite_eq_right hcond]
  have hR : tO2I1 M f p z = ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), (-F j₁ j₂) := by
    rw [tO2I1_eq]
    simp_rw [← A.pairTwist_pairBracket]
    refine sum_fin_swap_succAbove
      (fun m j₁' ↦
        ∑ k₂ : Fin (n + 1),
          if hjk₂ : j₁' < k₂ then
            ((-1 : ℤ) ^ (m.1 + j₁'.1)) •
              f.1 (Function.update
                  (fun i ↦ A.pairTwist (A.pairTwist (p (m.succAbove (j₁'.succAbove i)))))
                  (k₂.pred (Fin.ne_zero_of_lt hjk₂))
                  (A.pairTwist (A.pairBracket (p (m.succAbove j₁')) (p (m.succAbove k₂)))))
                (A.twist (A.pairAct (p m) z))
          else 0)
      (fun j₁ j₂ ↦ -F j₁ j₂) ?_
    intro j₁ j₂
    dsimp only [F]
    have hneg : -(∑ k₁ : Fin (n + 2), tO1I2FTerm A f.1 p z j₁ j₂ k₁) =
        ∑ k₁ : Fin (n + 2), -tO1I2FTerm A f.1 p z j₁ j₂ k₁ := by
      rw [← Finset.sum_neg_distrib]
    rw [hneg]
    refine (sum_fin_succAbove_eq (j₁.succAbove j₂)
      (fun k₁ ↦ -tO1I2FTerm A f.1 p z j₁ j₂ k₁) (by
        dsimp only [tO1I2FTerm]
        have hne : ¬ (j₁ < j₁.succAbove j₂ ∧ j₁.succAbove j₂ ≠ j₁.succAbove j₂) :=
          fun hh ↦ hh.2 rfl
        rw [dite_eq_right hne, neg_zero])).symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hback : (j₁.succAbove j₂).succAbove (j₂.predAbove j₁) = j₁ :=
      predAbove_of_succAbove_eq j₁ j₂
    have hk_iff : j₂.predAbove j₁ < k₂ ↔ j₁ < (j₁.succAbove j₂).succAbove k₂ ∧
        (j₁.succAbove j₂).succAbove k₂ ≠ j₁.succAbove j₂ := by
      constructor
      · intro h
        refine ⟨?_, Fin.succAbove_ne _ _⟩
        conv_lhs => rw [← hback]
        exact Fin.succAbove_lt_succAbove_iff.mpr h
      · rintro ⟨h1, _⟩
        conv_lhs at h1 => rw [← hback]
        exact Fin.succAbove_lt_succAbove_iff.mp h1
    dsimp only [tO1I2FTerm]
    by_cases hjk₂ : j₂.predAbove j₁ < k₂
    · have hcond := hk_iff.mp hjk₂
      rw [dite_eq_left hjk₂, dite_eq_left hcond]
      rw [neg_one_pow_succAbove_predAbove j₁ j₂, hback]
      simp_rw [neg_smul]
      congr 1; congr 1; congr 1
      refine congrArg f.1 (funext fun i ↦ ?_)
      simp only [Fin.removeNth_apply]
      by_cases hi : i = k₂.pred (Fin.ne_zero_of_lt hjk₂)
      · subst hi
        rw [Function.update_self]
        have heq : j₂.succAbove (k₂.pred (Fin.ne_zero_of_lt hjk₂)) =
            ((j₁.succAbove j₂).succAbove k₂).pred (Fin.ne_zero_of_lt hcond.1) := by
          apply Fin.succAbove_right_injective (p := j₁)
          rw [succAbove_pred_of_lt hcond.1]
          have hs := succAbove_succAbove_eq j₁ j₂ (k₂.pred (Fin.ne_zero_of_lt hjk₂))
          rw [succAbove_pred_of_lt hjk₂] at hs
          exact hs
        rw [heq, Function.update_self]
      · rw [Function.update_of_ne hi]
        have hne : j₂.succAbove i ≠
            ((j₁.succAbove j₂).succAbove k₂).pred (Fin.ne_zero_of_lt hcond.1) := by
          intro hh; apply hi
          apply Fin.succAbove_right_injective (p := j₂.predAbove j₁)
          rw [succAbove_pred_of_lt hjk₂]
          apply Fin.succAbove_right_injective (p := j₁.succAbove j₂)
          rw [← succAbove_succAbove_eq j₁ j₂ i, hh, succAbove_pred_of_lt hcond.1]
        rw [Function.update_of_ne hne, ← succAbove_succAbove_eq j₁ j₂ i]
    · have hcond : ¬ (j₁ < (j₁.succAbove j₂).succAbove k₂ ∧
          (j₁.succAbove j₂).succAbove k₂ ≠ j₁.succAbove j₂) := fun hh ↦ hjk₂ (hk_iff.mpr hh)
      rw [dite_eq_right hjk₂, dite_eq_right hcond, neg_zero]
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  simp

private lemma tO1I2_diag_add_tO2I2 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I2DiagSum A f.1 p z + tO2I2 M f p z = 0 := by
  have h1 :
      tO1I2DiagSum A f.1 p z =
      ∑ j₁ : Fin (n + 2), ∑ k₂ : Fin (n + 1),
        if h : j₁ < j₁.succAbove k₂ then
          (-((-1 : ℤ) ^ (j₁.1 + (j₁.succAbove k₂).1))) •
            f.1 (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (k₂.succAbove i)))))
              (A.pairAct (A.pairBracket (p j₁) (p (j₁.succAbove k₂))) (A.twist z))
        else 0 := by
    dsimp only [tO1I2DiagSum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    refine (sum_fin_succAbove_eq j₁ (fun k₁ ↦
      if hjk₁ : j₁ < k₁ then
        tO1I2Term A f.1 p z j₁ k₁ hjk₁ (k₁.pred (Fin.ne_zero_of_lt hjk₁))
      else 0) (by simp)).symm.trans ?_
    dsimp only [tO1I2Term]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    by_cases h : j₁ < j₁.succAbove k₂
    · simp only [h, ↓reduceDIte]
      have hpred : (j₁.succAbove k₂).pred (Fin.ne_zero_of_lt h) = k₂ :=
        Fin.succAbove_right_injective (succAbove_pred_of_lt h)
      rw [neg_one_pow_pred_of_lt h, q1_apply_self, hpred]
      congr 1; congr 1
      refine congrArg f.1 (funext fun i ↦ ?_)
      have hne : k₂.succAbove i ≠ (j₁.succAbove k₂).pred (Fin.ne_zero_of_lt h) := by
        rw [hpred]
        exact Fin.succAbove_ne k₂ i
      rw [q1_apply_ne h p hne]
    · simp [h]
  have h2 :
      tO2I2 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ k₂ : Fin (n + 1),
        if h : j₁ < j₁.succAbove k₂ then
          ((-1 : ℤ) ^ (j₁.1 + k₂.1)) •
            (f.1 (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (k₂.succAbove i)))))
              (A.pairAct (A.pairTwist (p (j₁.succAbove k₂))) (A.pairAct (p j₁) z)) -
             f.1 (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (k₂.succAbove i)))))
              (A.pairAct (A.pairTwist (p j₁)) (A.pairAct (p (j₁.succAbove k₂)) z)))
        else 0 := by
    rw [tO2I2_eq, sum_fin_pair_eq_sum_lt, Fintype.sum_prod_type]
    dsimp only
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    by_cases h : j₁ < j₁.succAbove k₂
    · rw [ite_eq_left h, dite_eq_left h]
      rw [neg_one_pow_succAbove_predAbove j₁ k₂, neg_smul, ← sub_eq_add_neg, ← smul_sub]
      have hback : (j₁.succAbove k₂).succAbove (k₂.predAbove j₁) = j₁ :=
        predAbove_of_succAbove_eq j₁ k₂
      have hp : (fun i ↦ A.pairTwist (A.pairTwist
            (p ((j₁.succAbove k₂).succAbove ((k₂.predAbove j₁).succAbove i))))) =
          fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (k₂.succAbove i)))) := by
        ext i; rw [← succAbove_succAbove_eq j₁ k₂ i]
      rw [hback, hp]
    · rw [ite_eq_right h, dite_eq_right h]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
  by_cases h : j₁ < j₁.succAbove k₂
  · simp only [h, ↓reduceDIte]
    have hpred : (j₁.succAbove k₂).pred (Fin.ne_zero_of_lt h) = k₂ :=
      Fin.succAbove_right_injective (succAbove_pred_of_lt h)
    have hsign : ((-1 : ℤ) ^ (j₁.1 + k₂.1)) = -((-1 : ℤ) ^ (j₁.1 + (j₁.succAbove k₂).1)) := by
      conv_lhs => rw [← hpred]
      exact neg_one_pow_pred_of_lt h
    rw [hsign, neg_smul, neg_smul, ← smul_neg, ← smul_neg, ← smul_add]
    have hid := A.pairAct_homLeibniz (p j₁) (p (j₁.succAbove k₂)) z
    have harg :
        -(A.pairAct (A.pairBracket (p j₁) (p (j₁.succAbove k₂))) (A.twist z)) +
        -(A.pairAct (A.pairTwist (p (j₁.succAbove k₂))) (A.pairAct (p j₁) z) -
         A.pairAct (A.pairTwist (p j₁)) (A.pairAct (p (j₁.succAbove k₂)) z)) = 0 := by
      rw [hid]; abel
    rw [show -(f.1 (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (k₂.succAbove i)))))
          (A.pairAct (A.pairBracket (p j₁) (p (j₁.succAbove k₂))) (A.twist z))) +
        -(f.1 (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (k₂.succAbove i)))))
            (A.pairAct (A.pairTwist (p (j₁.succAbove k₂))) (A.pairAct (p j₁) z)) -
          f.1 (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (k₂.succAbove i)))))
            (A.pairAct (A.pairTwist (p j₁)) (A.pairAct (p (j₁.succAbove k₂)) z))) =
        f.1 (fun i ↦ A.pairTwist (A.pairTwist (p (j₁.succAbove (k₂.succAbove i)))))
          (-(A.pairAct (A.pairBracket (p j₁) (p (j₁.succAbove k₂))) (A.twist z)) +
           -(A.pairAct (A.pairTwist (p (j₁.succAbove k₂))) (A.pairAct (p j₁) z) -
             A.pairAct (A.pairTwist (p j₁)) (A.pairAct (p (j₁.succAbove k₂)) z))) by
        simp only [map_add, map_neg, map_sub],
      harg, map_zero, smul_zero]
  · simp [h]

private lemma groupB_eq_zero (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I2 M f p z + tO2I1 M f p z + tO2I2 M f p z = 0 := by
  have hsplit : tO1I2 M f p z = tO1I2OffSum A f.1 p z + tO1I2DiagSum A f.1 p z := by
    rw [tO1I2_eq]
    dsimp only [tO1I2OffSum, tO1I2DiagSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    by_cases hjk₁ : j₁ < k₁
    · simp only [hjk₁, ↓reduceDIte]
      have hsingle :
          tO1I2Term A f.1 p z j₁ k₁ hjk₁ (k₁.pred (Fin.ne_zero_of_lt hjk₁)) =
          ∑ j₂ : Fin (n + 1),
            if j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) then
              tO1I2Term A f.1 p z j₁ k₁ hjk₁ j₂
            else 0 := by
        have hs := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin (n + 1))))
          (f := fun j₂ : Fin (n + 1) ↦
            if j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) then
              tO1I2Term A f.1 p z j₁ k₁ hjk₁ j₂
            else 0)
          (k₁.pred (Fin.ne_zero_of_lt hjk₁))
          (fun j₂ _ hj₂ ↦ ite_eq_right hj₂)
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
        simp only [↓reduceIte] at hs
        exact hs.symm
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      dsimp only [tO1I2Term]
      by_cases hj₂ : j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) <;> simp [hj₂]
    · simp [hjk₁]
  have h1 := tO1I2_off_add_tO2I1 M f p z
  have h2 := tO1I2_diag_add_tO2I2 M f p z
  rw [hsplit, show ∀ a b c d : V, (a + b) + c + d = (a + c) + (b + d) by intros; abel,
    h1, h2, add_zero]

/-! #### Group C: `(O1, I3) + (O3, I1) + (O2, I3) + (O3, I2) + (O3, I3) = 0` -/

private noncomputable def tO1I3Term (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L)
    (j₁ k₁ : Fin (n + 2)) (hjk₁ : j₁ < k₁) (j₂ : Fin (n + 1)) : V :=
  (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
    M.pairL ((A.pairTwist ^ n) (q1 A j₁ k₁ hjk₁ p j₂))
      (f.1 (j₂.removeNth (q1 A j₁ k₁ hjk₁ p)) (A.twist z))

private noncomputable def tO1I3OffSum (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      ∑ j₂ : Fin (n + 1),
        if _hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
          tO1I3Term M f p z j₁ k₁ hjk₁ j₂
        else 0
    else 0

private noncomputable def tO1I3DiagSum (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₁ : Fin (n + 2), ∑ k₁ : Fin (n + 2),
    if hjk₁ : j₁ < k₁ then
      tO1I3Term M f p z j₁ k₁ hjk₁ (k₁.pred (Fin.ne_zero_of_lt hjk₁))
    else 0

private noncomputable def tO1I3FTerm (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L)
    (j₁ : Fin (n + 2)) (j₂ : Fin (n + 1)) (k₁ : Fin (n + 2)) : V :=
  if hjk₁ : j₁ < k₁ ∧ k₁ ≠ j₁.succAbove j₂ then
    (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
      M.pairL ((A.pairTwist ^ (n + 1)) (p (j₁.succAbove j₂)))
        (f.1 (j₂.removeNth (Function.update
            (fun i ↦ A.pairTwist (p (j₁.succAbove i)))
            (k₁.pred (Fin.ne_zero_of_lt hjk₁.1))
            (A.pairBracket (p j₁) (p k₁))))
          (A.twist z))
  else 0

private lemma tO1I3_off_add_tO3I1 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I3OffSum M f p z + tO3I1 M f p z = 0 := by
  let F (j₁ : Fin (n + 2)) (j₂ : Fin (n + 1)) : V :=
    ∑ k₁ : Fin (n + 2), tO1I3FTerm M f p z j₁ j₂ k₁
  have hL : tO1I3OffSum M f p z = ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), F j₁ j₂ := by
    dsimp only [tO1I3OffSum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have hpush : (∑ k₁ : Fin (n + 2),
        if hjk₁ : j₁ < k₁ then
          ∑ j₂ : Fin (n + 1),
            if hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
              tO1I3Term M f p z j₁ k₁ hjk₁ j₂
            else 0
        else 0) =
        ∑ j₂ : Fin (n + 1), ∑ k₁ : Fin (n + 2),
          if hjk₁ : j₁ < k₁ then
            if hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
              tO1I3Term M f p z j₁ k₁ hjk₁ j₂
            else 0
          else 0 := by
      have hsplit_if : ∀ k₁ : Fin (n + 2),
          (if hjk₁ : j₁ < k₁ then
            ∑ j₂ : Fin (n + 1),
              if hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
                tO1I3Term M f p z j₁ k₁ hjk₁ j₂
              else 0
          else 0) =
          ∑ j₂ : Fin (n + 1),
            if hjk₁ : j₁ < k₁ then
              if hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) then
                tO1I3Term M f p z j₁ k₁ hjk₁ j₂
              else 0
            else 0 := fun k₁ ↦ by by_cases hjk₁ : j₁ < k₁ <;> simp [hjk₁]
      simp_rw [hsplit_if]
      exact Finset.sum_comm
    rw [hpush]
    dsimp only [F, tO1I3Term, tO1I3FTerm]
    refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
    by_cases hjk₁ : j₁ < k₁
    · have hiff : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁) ↔ k₁ ≠ j₁.succAbove j₂ := by
        constructor
        · intro h heq; apply h
          exact Fin.succAbove_right_injective (heq.symm.trans (succAbove_pred_of_lt hjk₁).symm)
        · intro h heq; apply h; rw [heq, succAbove_pred_of_lt hjk₁]
      by_cases hj₂ : j₂ ≠ k₁.pred (Fin.ne_zero_of_lt hjk₁)
      · have hcond : j₁ < k₁ ∧ k₁ ≠ j₁.succAbove j₂ := ⟨hjk₁, hiff.mp hj₂⟩
        rw [dite_eq_left hjk₁, dite_eq_left hj₂, dite_eq_left hcond]
        rw [q1_apply_ne hjk₁ p hj₂, pairTwist_pow_apply_succ, q1_eq]
      · have hcond : ¬ (j₁ < k₁ ∧ k₁ ≠ j₁.succAbove j₂) := fun hh ↦ hj₂ (hiff.mpr hh.2)
        rw [dite_eq_left hjk₁, dite_eq_right hj₂, dite_eq_right hcond]
    · have hcond : ¬ (j₁ < k₁ ∧ k₁ ≠ j₁.succAbove j₂) := fun hh ↦ hjk₁ hh.1
      rw [dite_eq_right hjk₁, dite_eq_right hcond]
  have hR : tO3I1 M f p z = ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1), (-F j₁ j₂) := by
    rw [tO3I1_eq]
    refine sum_fin_swap_succAbove
      (fun m j₁' ↦
        ∑ k₂ : Fin (n + 1),
          if hjk₂ : j₁' < k₂ then
            (-((-1 : ℤ) ^ (m.1 + j₁'.1))) •
              M.pairL ((A.pairTwist ^ (n + 1)) (p m))
                (f.1 (Function.update
                    (fun i ↦ A.pairTwist (p (m.succAbove (j₁'.succAbove i))))
                    (k₂.pred (Fin.ne_zero_of_lt hjk₂))
                    (A.pairBracket (p (m.succAbove j₁')) (p (m.succAbove k₂)))) (A.twist z))
          else 0)
      (fun j₁ j₂ ↦ -F j₁ j₂) ?_
    intro j₁ j₂
    dsimp only [F]
    have hneg : -(∑ k₁ : Fin (n + 2), tO1I3FTerm M f p z j₁ j₂ k₁) =
        ∑ k₁ : Fin (n + 2), -tO1I3FTerm M f p z j₁ j₂ k₁ := by
      rw [← Finset.sum_neg_distrib]
    rw [hneg]
    refine (sum_fin_succAbove_eq (j₁.succAbove j₂)
      (fun k₁ ↦ -tO1I3FTerm M f p z j₁ j₂ k₁) (by
        dsimp only [tO1I3FTerm]
        have hne : ¬ (j₁ < j₁.succAbove j₂ ∧ j₁.succAbove j₂ ≠ j₁.succAbove j₂) :=
          fun hh ↦ hh.2 rfl
        rw [dite_eq_right hne, neg_zero])).symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hback : (j₁.succAbove j₂).succAbove (j₂.predAbove j₁) = j₁ :=
      predAbove_of_succAbove_eq j₁ j₂
    have hk_iff : j₂.predAbove j₁ < k₂ ↔ j₁ < (j₁.succAbove j₂).succAbove k₂ ∧
        (j₁.succAbove j₂).succAbove k₂ ≠ j₁.succAbove j₂ := by
      constructor
      · intro h
        refine ⟨?_, Fin.succAbove_ne _ _⟩
        conv_lhs => rw [← hback]
        exact Fin.succAbove_lt_succAbove_iff.mpr h
      · rintro ⟨h1, _⟩
        conv_lhs at h1 => rw [← hback]
        exact Fin.succAbove_lt_succAbove_iff.mp h1
    dsimp only [tO1I3FTerm]
    by_cases hjk₂ : j₂.predAbove j₁ < k₂
    · have hcond := hk_iff.mp hjk₂
      rw [dite_eq_left hjk₂, dite_eq_left hcond]
      rw [neg_one_pow_succAbove_predAbove j₁ j₂, hback]
      simp_rw [neg_smul, neg_neg]
      congr 1; congr 1; congr 1
      refine congrArg f.1 (funext fun i ↦ ?_)
      simp only [Fin.removeNth_apply]
      by_cases hi : i = k₂.pred (Fin.ne_zero_of_lt hjk₂)
      · subst hi
        rw [Function.update_self]
        have heq : j₂.succAbove (k₂.pred (Fin.ne_zero_of_lt hjk₂)) =
            ((j₁.succAbove j₂).succAbove k₂).pred (Fin.ne_zero_of_lt hcond.1) := by
          apply Fin.succAbove_right_injective (p := j₁)
          rw [succAbove_pred_of_lt hcond.1]
          have hs := succAbove_succAbove_eq j₁ j₂ (k₂.pred (Fin.ne_zero_of_lt hjk₂))
          rw [succAbove_pred_of_lt hjk₂] at hs
          exact hs
        rw [heq, Function.update_self]
      · rw [Function.update_of_ne hi]
        have hne : j₂.succAbove i ≠
            ((j₁.succAbove j₂).succAbove k₂).pred (Fin.ne_zero_of_lt hcond.1) := by
          intro hh; apply hi
          apply Fin.succAbove_right_injective (p := j₂.predAbove j₁)
          rw [succAbove_pred_of_lt hjk₂]
          apply Fin.succAbove_right_injective (p := j₁.succAbove j₂)
          rw [← succAbove_succAbove_eq j₁ j₂ i, hh, succAbove_pred_of_lt hcond.1]
        rw [Function.update_of_ne hne, ← succAbove_succAbove_eq j₁ j₂ i]
    · have hcond : ¬ (j₁ < (j₁.succAbove j₂).succAbove k₂ ∧
          (j₁.succAbove j₂).succAbove k₂ ≠ j₁.succAbove j₂) := fun hh ↦ hjk₂ (hk_iff.mpr hh)
      rw [dite_eq_right hjk₂, dite_eq_right hcond, neg_zero]
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  simp

private lemma tO1I3_diag_add_tO3I3 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I3DiagSum M f p z + tO3I3 M f p z = 0 := by
  have h1 :
      tO1I3DiagSum M f p z =
      ∑ j₁ : Fin (n + 2), ∑ k₂ : Fin (n + 1),
        if h : j₁ < j₁.succAbove k₂ then
          ((-1 : ℤ) ^ (j₁.1 + (j₁.succAbove k₂).1)) •
            M.pairL (A.pairBracket ((A.pairTwist ^ n) (p j₁))
                ((A.pairTwist ^ n) (p (j₁.succAbove k₂))))
              (M.twist (f.1 (k₂.removeNth (j₁.removeNth p)) z))
        else 0 := by
    dsimp only [tO1I3DiagSum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    refine (sum_fin_succAbove_eq j₁ (fun k₁ ↦
      if hjk₁ : j₁ < k₁ then
        tO1I3Term M f p z j₁ k₁ hjk₁ (k₁.pred (Fin.ne_zero_of_lt hjk₁))
      else 0) (by simp)).symm.trans ?_
    dsimp only [tO1I3Term]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    by_cases h : j₁ < j₁.succAbove k₂
    · simp only [h, ↓reduceDIte]
      have hpred : (j₁.succAbove k₂).pred (Fin.ne_zero_of_lt h) = k₂ :=
        Fin.succAbove_right_injective (succAbove_pred_of_lt h)
      rw [neg_one_pow_pred_of_lt h, neg_neg, q1_apply_self, hpred, pairTwist_pow_pairBracket]
      have hrem : k₂.removeNth (q1 A j₁ (j₁.succAbove k₂) h p) =
          fun i ↦ A.pairTwist (k₂.removeNth (j₁.removeNth p) i) := by
        ext i
        simp only [Fin.removeNth_apply]
        have hne : k₂.succAbove i ≠ (j₁.succAbove k₂).pred (Fin.ne_zero_of_lt h) := by
          rw [hpred]
          exact Fin.succAbove_ne k₂ i
        rw [q1_apply_ne h p hne]
      rw [hrem, ← (M.mem_tensorCochainN_iff n f.1).mp f.2 (k₂.removeNth (j₁.removeNth p)) z]
    · simp [h]
  have h2 :
      tO3I3 M f p z =
      ∑ j₁ : Fin (n + 2), ∑ k₂ : Fin (n + 1),
        if h : j₁ < j₁.succAbove k₂ then
          ((-1 : ℤ) ^ (j₁.1 + k₂.1)) •
            (M.pairL (A.pairTwist ((A.pairTwist ^ n) (p j₁)))
                (M.pairL ((A.pairTwist ^ n) (p (j₁.succAbove k₂)))
                  (f.1 (k₂.removeNth (j₁.removeNth p)) z)) -
             M.pairL (A.pairTwist ((A.pairTwist ^ n) (p (j₁.succAbove k₂))))
                (M.pairL ((A.pairTwist ^ n) (p j₁))
                  (f.1 (k₂.removeNth (j₁.removeNth p)) z)))
        else 0 := by
    rw [tO3I3_eq, sum_fin_pair_eq_sum_lt, Fintype.sum_prod_type]
    dsimp only
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    by_cases h : j₁ < j₁.succAbove k₂
    · rw [ite_eq_left h, dite_eq_left h]
      rw [neg_one_pow_succAbove_predAbove j₁ k₂, neg_smul, ← sub_eq_add_neg, ← smul_sub]
      have hback : (j₁.succAbove k₂).succAbove (k₂.predAbove j₁) = j₁ :=
        predAbove_of_succAbove_eq j₁ k₂
      rw [hback, ← pairTwist_pow_succ_apply, ← pairTwist_pow_succ_apply,
        removeNth_removeNth_swap j₁ k₂ p]
    · rw [ite_eq_right h, dite_eq_right h]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
  by_cases h : j₁ < j₁.succAbove k₂
  · simp only [h, ↓reduceDIte]
    have hpred : (j₁.succAbove k₂).pred (Fin.ne_zero_of_lt h) = k₂ :=
      Fin.succAbove_right_injective (succAbove_pred_of_lt h)
    have hsign : ((-1 : ℤ) ^ (j₁.1 + k₂.1)) = -((-1 : ℤ) ^ (j₁.1 + (j₁.succAbove k₂).1)) := by
      conv_lhs => rw [← hpred]
      exact neg_one_pow_pred_of_lt h
    rw [hsign, neg_smul, ← smul_neg, ← smul_add]
    have hid := M.pairL_homLeibniz ((A.pairTwist ^ n) (p j₁))
      ((A.pairTwist ^ n) (p (j₁.succAbove k₂))) (f.1 (k₂.removeNth (j₁.removeNth p)) z)
    have hz :
        M.pairL (A.pairBracket ((A.pairTwist ^ n) (p j₁))
            ((A.pairTwist ^ n) (p (j₁.succAbove k₂))))
          (M.twist (f.1 (k₂.removeNth (j₁.removeNth p)) z)) -
        (M.pairL (A.pairTwist ((A.pairTwist ^ n) (p j₁)))
            (M.pairL ((A.pairTwist ^ n) (p (j₁.succAbove k₂)))
              (f.1 (k₂.removeNth (j₁.removeNth p)) z)) -
         M.pairL (A.pairTwist ((A.pairTwist ^ n) (p (j₁.succAbove k₂))))
            (M.pairL ((A.pairTwist ^ n) (p j₁))
              (f.1 (k₂.removeNth (j₁.removeNth p)) z))) = 0 := by
      rw [hid]; abel
    rw [← sub_eq_add_neg, hz, smul_zero]
  · simp [h]

private lemma tO2I3_add_tO3I2 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO2I3 M f p z + tO3I2 M f p z = 0 := by
  have hR : tO3I2 M f p z = ∑ j₁ : Fin (n + 2), ∑ j₂ : Fin (n + 1),
      (-((-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
        M.pairL ((A.pairTwist ^ n) (A.pairTwist (p (j₁.succAbove j₂))))
          (f.1 (fun i ↦ A.pairTwist (p (j₁.succAbove (j₂.succAbove i))))
            (A.pairAct (p j₁) z)))) := by
    rw [tO3I2_eq]
    refine sum_fin_swap_succAbove
      (fun j₁ j₂ ↦ (-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
        M.pairL ((A.pairTwist ^ (n + 1)) (p j₁))
          (f.1 (fun i ↦ A.pairTwist (p (j₁.succAbove (j₂.succAbove i))))
            (A.pairAct (p (j₁.succAbove j₂)) z)))
      (fun j₁ j₂ ↦ -((-((-1 : ℤ) ^ (j₁.1 + j₂.1))) •
        M.pairL ((A.pairTwist ^ n) (A.pairTwist (p (j₁.succAbove j₂))))
          (f.1 (fun i ↦ A.pairTwist (p (j₁.succAbove (j₂.succAbove i))))
            (A.pairAct (p j₁) z)))) ?_
    intro j₁ j₂
    have hback : (j₁.succAbove j₂).succAbove (j₂.predAbove j₁) = j₁ :=
      predAbove_of_succAbove_eq j₁ j₂
    rw [neg_one_pow_succAbove_predAbove j₁ j₂, neg_neg, hback, ← pairTwist_pow_apply_succ,
      neg_smul, neg_neg]
    congr 2; congr 1
    refine congrArg f.1 (funext fun i ↦ ?_)
    rw [← succAbove_succAbove_eq j₁ j₂ i]
  rw [tO2I3_eq, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  simp

private lemma groupC_eq_zero (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I3 M f p z + tO3I1 M f p z + tO2I3 M f p z + tO3I2 M f p z + tO3I3 M f p z = 0 := by
  have hsplit : tO1I3 M f p z = tO1I3OffSum M f p z + tO1I3DiagSum M f p z := by
    rw [tO1I3_eq]
    dsimp only [tO1I3OffSum, tO1I3DiagSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    by_cases hjk₁ : j₁ < k₁
    · simp only [hjk₁, ↓reduceDIte]
      have hsingle :
          tO1I3Term M f p z j₁ k₁ hjk₁ (k₁.pred (Fin.ne_zero_of_lt hjk₁)) =
          ∑ j₂ : Fin (n + 1),
            if j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) then
              tO1I3Term M f p z j₁ k₁ hjk₁ j₂
            else 0 := by
        have hs := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin (n + 1))))
          (f := fun j₂ : Fin (n + 1) ↦
            if j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) then
              tO1I3Term M f p z j₁ k₁ hjk₁ j₂
            else 0)
          (k₁.pred (Fin.ne_zero_of_lt hjk₁))
          (fun j₂ _ hj₂ ↦ ite_eq_right hj₂)
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
        simp only [↓reduceIte] at hs
        exact hs.symm
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      dsimp only [tO1I3Term]
      by_cases hj₂ : j₂ = k₁.pred (Fin.ne_zero_of_lt hjk₁) <;> simp [hj₂]
    · simp [hjk₁]
  have h1 := tO1I3_off_add_tO3I1 M f p z
  have h2 := tO1I3_diag_add_tO3I3 M f p z
  have h3 := tO2I3_add_tO3I2 M f p z
  rw [hsplit, show ∀ a b c d e f : V, (a + b) + c + d + e + f = (a + c) + (b + f) + (d + e) by
    intros; abel, h1, h2, h3, add_zero, add_zero]

/-! #### Group D1, D2, and E: all terms involving `O4` or `I4` -/

private lemma pairMR_pairTwist_comp_twist (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (b : L ⊗[K] L) (g : L →ₗ[K] V) (z : L) :
    M.pairMR n (A.pairTwist b) g (A.twist z) = M.pairMR (n + 1) b (g.comp A.twist) z := by
  induction b using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [ThreeHomLeibnizAlgebra.pairTwist_tmul, pairMR_tmul, LinearMap.comp_apply]
    have hpow : ∀ w : L, (A.twist ^ n) (A.twist w) = (A.twist ^ (n + 1)) w := by
      intro w
      change ((A.twist ^ n) * A.twist) w = (A.twist ^ (n + 1)) w
      rw [← pow_succ]
    rw [hpow x, hpow y, hpow z]
  | add u v hu hv => simp [hu, hv]

private noncomputable def tO1I4LtSum (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₂ : Fin (n + 1), ∑ k₂ : Fin (n + 1),
    if hjk₂ : j₂ < k₂ then
      ((-1 : ℤ) ^ (j₂.1 + 1 + (n + 2))) •
        M.pairMR n (A.pairTwist (p (Fin.last (n + 1))))
          (f.1 (Function.update
              (fun i ↦ A.pairTwist (p (j₂.succAbove i).castSucc))
              (k₂.pred (Fin.ne_zero_of_lt hjk₂))
              (A.pairBracket (p j₂.castSucc) (p k₂.castSucc))))
          (A.twist z)
    else 0

private noncomputable def tO1I4DiagSum (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₂ : Fin (n + 1),
    ((-1 : ℤ) ^ (j₂.1 + 1 + (n + 2))) •
      M.pairMR n (A.pairBracket (p j₂.castSucc) (p (Fin.last (n + 1))))
        (f.1 (fun i : Fin n ↦ A.pairTwist (p (j₂.succAbove i).castSucc))) (A.twist z)

private noncomputable def tO2I4MainSum (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₂ : Fin (n + 1),
    ((-1 : ℤ) ^ (j₂.1 + 1 + (n + 2))) •
      M.pairMR n (A.pairTwist (p (Fin.last (n + 1))))
        (f.1 (fun i : Fin n ↦ A.pairTwist (p (j₂.succAbove i).castSucc)))
        (A.pairAct (p j₂.castSucc) z)

private noncomputable def tO2I4LastTerm (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  M.pairMR n (A.pairTwist (p ((Fin.last (n + 1)).succAbove (Fin.last n))))
    (f.1 (fun i : Fin n ↦ A.pairTwist (p ((Fin.last (n + 1)).succAbove i.castSucc))))
    (A.pairAct (p (Fin.last (n + 1))) z)

private noncomputable def tO3I4MainSum (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  ∑ j₂ : Fin (n + 1),
    ((-1 : ℤ) ^ (j₂.1 + 2 + (n + 2))) •
      M.pairL ((A.pairTwist ^ (n + 1)) (p j₂.castSucc))
        (M.pairMR n (p (Fin.last (n + 1)))
          (f.1 (fun i : Fin n ↦ p (j₂.succAbove i).castSucc)) z)

private noncomputable def tO3I4LastTerm (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) : V :=
  (-1 : ℤ) •
    M.pairL ((A.pairTwist ^ (n + 1)) (p (Fin.last (n + 1))))
      (M.pairMR n (p ((Fin.last (n + 1)).succAbove (Fin.last n)))
        (f.1 (fun i : Fin n ↦ p ((Fin.last (n + 1)).succAbove i.castSucc))) z)

private lemma tO1I4_split (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I4 M f p z = tO1I4LtSum M f p z + tO1I4DiagSum M f p z := by
  have h1 : tO1I4 M f p z =
      (∑ j₁ : Fin (n + 2), ∑ k₂ : Fin (n + 1),
        if hjk₁ : j₁ < k₂.castSucc then
          ((-1 : ℤ) ^ (j₁.1 + 1 + (n + 2))) •
            M.pairMR n (q1 A j₁ k₂.castSucc hjk₁ p (Fin.last n))
              (f.1 (fun i : Fin n ↦ q1 A j₁ k₂.castSucc hjk₁ p i.castSucc)) (A.twist z)
        else 0) +
      (∑ j₁ : Fin (n + 2),
        if hjk₁ : j₁ < Fin.last (n + 1) then
          ((-1 : ℤ) ^ (j₁.1 + 1 + (n + 2))) •
            M.pairMR n (q1 A j₁ (Fin.last (n + 1)) hjk₁ p (Fin.last n))
              (f.1 (fun i : Fin n ↦ q1 A j₁ (Fin.last (n + 1)) hjk₁ p i.castSucc)) (A.twist z)
        else 0) := by
    rw [tO1I4_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Fin.sum_univ_castSucc _
  rw [h1]
  dsimp only [tO1I4LtSum, tO1I4DiagSum]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    have hlast : (∑ k₂ : Fin (n + 1),
        if hjk₁ : Fin.last (n + 1) < k₂.castSucc then
          ((-1 : ℤ) ^ ((Fin.last (n + 1)).1 + 1 + (n + 2))) •
            M.pairMR n (q1 A (Fin.last (n + 1)) k₂.castSucc hjk₁ p (Fin.last n))
              (f.1 (fun i : Fin n ↦
                q1 A (Fin.last (n + 1)) k₂.castSucc hjk₁ p i.castSucc)) (A.twist z)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
      have hnot : ¬ Fin.last (n + 1) < k₂.castSucc := Fin.not_lt.mpr (Fin.le_last _)
      simp [hnot]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hiff : j₂.castSucc < k₂.castSucc ↔ j₂ < k₂ := Fin.castSucc_lt_castSucc_iff
    by_cases hjk₂ : j₂ < k₂
    · have hjk₁ : j₂.castSucc < k₂.castSucc := hiff.mpr hjk₂
      simp only [hjk₂, hjk₁, ↓reduceDIte]
      have hne_last : Fin.last n ≠ (k₂.castSucc).pred (Fin.ne_zero_of_lt hjk₁) := by
        intro h
        have hlt : ((k₂.castSucc).pred (Fin.ne_zero_of_lt hjk₁)).1 < n := by
          simp only [Fin.val_pred, Fin.val_castSucc]
          omega
        rw [← h] at hlt
        exact (lt_irrefl n) hlt
      have hj_last : (j₂.castSucc).succAbove (Fin.last n) = Fin.last (n + 1) := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (Fin.le_last j₂))]
        rfl
      rw [q1_apply_ne hjk₁ p hne_last, hj_last]
      congr 1; congr 1; congr 1
      refine congrArg f.1 (funext fun i ↦ ?_)
      by_cases hik₂ : i = k₂.pred (Fin.ne_zero_of_lt hjk₂)
      · subst hik₂
        have hi' : (k₂.pred (Fin.ne_zero_of_lt hjk₂)).castSucc =
            (k₂.castSucc).pred (Fin.ne_zero_of_lt hjk₁) := by
          apply Fin.ext; simp [Fin.val_pred, Fin.val_castSucc]
        rw [hi', q1_apply_self, Function.update_self]
      · have hi' : i.castSucc ≠ (k₂.castSucc).pred (Fin.ne_zero_of_lt hjk₁) := by
          intro h; apply hik₂
          apply Fin.ext
          have := congrArg Fin.val h
          simp [Fin.val_pred, Fin.val_castSucc] at this
          simpa [Fin.val_pred] using this
        rw [q1_apply_ne hjk₁ p hi', Function.update_of_ne hik₂, succAbove_castSucc_eq]
    · have hjk₁ : ¬ j₂.castSucc < k₂.castSucc := fun hh ↦ hjk₂ (hiff.mp hh)
      simp [hjk₂, hjk₁]
  · rw [Fin.sum_univ_castSucc]
    have hlast :
        (if hjk₁ : Fin.last (n + 1) < Fin.last (n + 1) then
          ((-1 : ℤ) ^ ((Fin.last (n + 1)).1 + 1 + (n + 2))) •
            M.pairMR n (q1 A (Fin.last (n + 1)) (Fin.last (n + 1)) hjk₁ p (Fin.last n))
              (f.1 (fun i : Fin n ↦
                q1 A (Fin.last (n + 1)) (Fin.last (n + 1)) hjk₁ p i.castSucc)) (A.twist z)
        else 0) = 0 := by
      simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hlt : j₂.castSucc < Fin.last (n + 1) := Fin.castSucc_lt_last j₂
    simp only [hlt, ↓reduceDIte]
    have hpred : (Fin.last (n + 1)).pred (Fin.ne_zero_of_lt hlt) = Fin.last n := by
      apply Fin.ext; simp [Fin.val_pred]
    have hself : q1 A j₂.castSucc (Fin.last (n + 1)) hlt p (Fin.last n) =
        A.pairBracket (p j₂.castSucc) (p (Fin.last (n + 1))) := by
      rw [← hpred, q1_apply_self]
    rw [hself]
    congr 1; congr 1; congr 1
    refine congrArg f.1 (funext fun i ↦ ?_)
    have hne : i.castSucc ≠ (Fin.last (n + 1)).pred (Fin.ne_zero_of_lt hlt) := by
      rw [hpred]
      exact Fin.ne_of_lt (Fin.castSucc_lt_last i)
    rw [q1_apply_ne hlt p hne, succAbove_castSucc_eq]

private lemma tO1I4_lt_add_tO4I1 (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I4LtSum M f p z + tO4I1 M f p z = 0 := by
  dsimp only [tO1I4LtSum]
  rw [tO4I1_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
  by_cases hjk₂ : j₂ < k₂
  · simp only [hjk₂, ↓reduceDIte]
    rw [pairMR_pairTwist_comp_twist]
    have hpow : ((-1 : ℤ) ^ (n + 3 + (j₂.1 + 1))) = -((-1 : ℤ) ^ (j₂.1 + 1 + (n + 2))) := by
      have : n + 3 + (j₂.1 + 1) = j₂.1 + 1 + (n + 2) + 1 := by omega
      rw [this, pow_add]; norm_num
    rw [hpow, neg_smul, add_neg_cancel]
  · simp [hjk₂]

private lemma groupD2_eq_zero (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I4DiagSum M f p z + tO2I4MainSum M f p z + tO4I2 M f p z +
      tO3I4MainSum M f p z + tO4I3 M f p z = 0 := by
  dsimp only [tO1I4DiagSum, tO2I4MainSum, tO3I4MainSum]
  simp only [tO4I2_eq, tO4I3_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
  have hg : ∀ w : L,
      M.twist (f.1 (fun i : Fin n ↦ p (j₂.succAbove i).castSucc) w) =
        f.1 (fun i : Fin n ↦ A.pairTwist (p (j₂.succAbove i).castSucc)) (A.twist w) :=
    fun w ↦ (M.mem_tensorCochainN_iff n f.1).mp f.2 _ w
  have hid := M.pairL_pairMR_eq n (p j₂.castSucc) (p (Fin.last (n + 1))) hg z
  have hs1 : ((-1 : ℤ) ^ (n + 3 + (j₂.1 + 1))) = -((-1 : ℤ) ^ (j₂.1 + 1 + (n + 2))) := by
    have : n + 3 + (j₂.1 + 1) = j₂.1 + 1 + (n + 2) + 1 := by omega
    rw [this, pow_add]; norm_num
  have hs2 : ((-1 : ℤ) ^ (j₂.1 + 2 + (n + 2))) = -((-1 : ℤ) ^ (j₂.1 + 1 + (n + 2))) := by
    have : j₂.1 + 2 + (n + 2) = j₂.1 + 1 + (n + 2) + 1 := by omega
    rw [this, pow_add]; norm_num
  have hs3 : ((-1 : ℤ) ^ (n + 3 + (j₂.1 + 2))) = ((-1 : ℤ) ^ (j₂.1 + 1 + (n + 2))) := by
    have : n + 3 + (j₂.1 + 2) = j₂.1 + 1 + (n + 2) + 2 := by omega
    rw [this, pow_add]; norm_num
  have hrem : j₂.removeNth (fun i : Fin (n + 1) ↦ p i.castSucc) =
      fun i : Fin n ↦ p (j₂.succAbove i).castSucc := by
    ext i; rfl
  rw [hrem, hs1, hs2, hs3, neg_smul, neg_smul, ← smul_neg, ← smul_neg,
    ← smul_add, ← smul_add, ← smul_add, ← smul_add]
  have hzero :
      M.pairMR n (A.pairBracket (p j₂.castSucc) (p (Fin.last (n + 1))))
          (f.1 (fun i : Fin n ↦ A.pairTwist (p (j₂.succAbove i).castSucc))) (A.twist z) +
        M.pairMR n (A.pairTwist (p (Fin.last (n + 1))))
          (f.1 (fun i : Fin n ↦ A.pairTwist (p (j₂.succAbove i).castSucc)))
          (A.pairAct (p j₂.castSucc) z) +
        -(M.pairMR (n + 1) (p (Fin.last (n + 1)))
          ((f.1 (fun i : Fin n ↦ A.pairTwist (p (j₂.succAbove i).castSucc))).comp
            (A.pairAct (p j₂.castSucc))) z) +
        -(M.pairL ((A.pairTwist ^ (n + 1)) (p j₂.castSucc))
          (M.pairMR n (p (Fin.last (n + 1)))
            (f.1 (fun i : Fin n ↦ p (j₂.succAbove i).castSucc)) z)) +
        M.pairMR (n + 1) (p (Fin.last (n + 1)))
          ((M.pairL ((A.pairTwist ^ n) (p j₂.castSucc))).comp
            (f.1 (fun i : Fin n ↦ p (j₂.succAbove i).castSucc))) z = 0 := by
    have hcalc :
        M.pairMR n (A.pairBracket (p j₂.castSucc) (p (Fin.last (n + 1))))
            (f.1 (fun i : Fin n ↦ A.pairTwist (p (j₂.succAbove i).castSucc))) (A.twist z) -
          M.pairMR (n + 1) (p (Fin.last (n + 1)))
            ((f.1 (fun i : Fin n ↦ A.pairTwist (p (j₂.succAbove i).castSucc))).comp
              (A.pairAct (p j₂.castSucc))) z +
          M.pairMR n (A.pairTwist (p (Fin.last (n + 1))))
            (f.1 (fun i : Fin n ↦ A.pairTwist (p (j₂.succAbove i).castSucc)))
            (A.pairAct (p j₂.castSucc) z) -
          (M.pairL ((A.pairTwist ^ (n + 1)) (p j₂.castSucc))
            (M.pairMR n (p (Fin.last (n + 1)))
              (f.1 (fun i : Fin n ↦ p (j₂.succAbove i).castSucc)) z) -
          M.pairMR (n + 1) (p (Fin.last (n + 1)))
            ((M.pairL ((A.pairTwist ^ n) (p j₂.castSucc))).comp
              (f.1 (fun i : Fin n ↦ p (j₂.succAbove i).castSucc))) z) = 0 :=
      sub_eq_zero.mpr hid.symm
    rw [← hcalc]
    abel
  rw [hzero, smul_zero]

private lemma groupE_eq_zero (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO2I4LastTerm M f p z + tO3I4LastTerm M f p z + tO4I4 M f p z = 0 := by
  dsimp only [tO2I4LastTerm, tO3I4LastTerm]
  rw [tO4I4_eq]
  have hlast : (Fin.last (n + 1)).succAbove (Fin.last n) = (Fin.last n).castSucc := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last (Fin.last n))]
  have hcast : ∀ i : Fin n, (Fin.last (n + 1)).succAbove i.castSucc = i.castSucc.castSucc := by
    intro i
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last i.castSucc)]
  simp only [hlast, hcast]
  have hh : ∀ w : L,
      M.twist (f.1 (fun i : Fin n ↦ p i.castSucc.castSucc) w) =
        f.1 (fun i : Fin n ↦ A.pairTwist (p i.castSucc.castSucc)) (A.twist w) :=
    fun w ↦ (M.mem_tensorCochainN_iff n f.1).mp f.2 _ w
  have hid := M.pairMR_pairMR_eq n (p (Fin.last n).castSucc) (p (Fin.last (n + 1))) hh z
  have hpow : ((-1 : ℤ) ^ (n + 3 + (n + 2))) = -1 := by
    have : n + 3 + (n + 2) = 2 * (n + 2) + 1 := by omega
    rw [this, pow_add, pow_mul]
    norm_num
  rw [hpow, neg_one_smul, neg_one_smul, ← hid]
  abel

private lemma groupDE_eq_zero (M : ThreeHomLeibnizRep A V) {n : ℕ}
    (f : M.TensorCochainN n) (p : Fin (n + 2) → L ⊗[K] L) (z : L) :
    tO1I4 M f p z + tO2I4 M f p z + tO3I4 M f p z +
      tO4I1 M f p z + tO4I2 M f p z + tO4I3 M f p z + tO4I4 M f p z = 0 := by
  have h24 : tO2I4 M f p z = tO2I4MainSum M f p z + tO2I4LastTerm M f p z := by
    rw [tO2I4_eq, Fin.sum_univ_castSucc]
    dsimp only [tO2I4MainSum, tO2I4LastTerm]
    congr 1
    · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      have hj_last : (j₂.castSucc).succAbove (Fin.last n) = Fin.last (n + 1) := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (Fin.le_last j₂))]; rfl
      rw [hj_last]
      congr 1; congr 1; congr 1
      refine congrArg f.1 (funext fun i ↦ ?_)
      rw [succAbove_castSucc_eq]
    · have hpow : ((-1 : ℤ) ^ ((Fin.last (n + 1)).1 + 1 + (n + 2))) = 1 := by
        have : (Fin.last (n + 1)).1 + 1 + (n + 2) = 2 * (n + 2) := by simp; omega
        rw [this, pow_mul]; norm_num
      simp only [hpow, one_smul]
  have h34 : tO3I4 M f p z = tO3I4MainSum M f p z + tO3I4LastTerm M f p z := by
    rw [tO3I4_eq, Fin.sum_univ_castSucc]
    dsimp only [tO3I4MainSum, tO3I4LastTerm]
    congr 1
    · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      have hj_last : (j₂.castSucc).succAbove (Fin.last n) = Fin.last (n + 1) := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (Fin.le_last j₂))]; rfl
      rw [hj_last]
      congr 1; congr 1; congr 1; congr 1
      refine congrArg f.1 (funext fun i ↦ ?_)
      rw [succAbove_castSucc_eq]
    · have hpow : ((-1 : ℤ) ^ ((Fin.last (n + 1)).1 + 2 + (n + 2))) = -1 := by
        have : (Fin.last (n + 1)).1 + 2 + (n + 2) = 2 * (n + 2) + 1 := by simp; omega
        rw [this, pow_add, pow_mul]; norm_num
      rw [hpow]
  have hd1 := tO1I4_lt_add_tO4I1 M f p z
  have hd2 := groupD2_eq_zero M f p z
  have he := groupE_eq_zero M f p z
  rw [tO1I4_split, h24, h34,
    show ∀ a b c d e f g h i j : V,
      (a + b) + (c + d) + (e + f) + g + h + i + j =
        (a + g) + (b + c + h + e + i) + (d + f + j) by intros; abel,
    hd1, hd2, he, add_zero, add_zero]

end DeltaSquaredZeroRest

/-! ### `δ² = 0` in all degrees and general cohomology groups `H^{n+1}_{3HLei}(L, V)` -/

section PublicCohomology

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLeibnizAlgebra K L}

/-- The composition `δ ∘ δ : C^{n+1}_{3HLei}(L, V) →ₗ[K] C^{n+3}_{3HLei}(L, V)` is zero for
every `n : ℕ` (`n + 1 ≥ 1`). -/
theorem tensorCoboundaryN_comp_tensorCoboundaryN (M : ThreeHomLeibnizRep A V) (n : ℕ) :
    (M.tensorCoboundaryN (n + 1)).comp (M.tensorCoboundaryN n) = 0 := by
  ext f p z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero, zero_apply]
  have hA := groupA_eq_zero M f p z
  have hB := groupB_eq_zero M f p z
  have hC := groupC_eq_zero M f p z
  have hDE := groupDE_eq_zero M f p z
  rw [tensorCoboundaryN_sq_expand,
    show ∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : V,
      (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4) + (c1 + c2 + c3 + c4) + (d1 + d2 + d3 + d4) =
        a1 + (a2 + b1 + b2) + (a3 + c1 + b3 + c2 + c3) + (a4 + b4 + c4 + d1 + d2 + d3 + d4) by
      intros; abel,
    hA, hB, hC, hDE, add_zero, add_zero, add_zero]

/-- The `K`-submodule `Z^{n+1}_{3HLei}(L, V) = ker δ` of `(n + 1)`-cocycles (`n + 1 ≥ 1`). -/
noncomputable def TensorCocyclesN (M : ThreeHomLeibnizRep A V) (n : ℕ) :
    Submodule K (M.TensorCochainN n) :=
  LinearMap.ker (M.tensorCoboundaryN n)

lemma mem_tensorCocyclesN_iff (M : ThreeHomLeibnizRep A V) (n : ℕ) (f : M.TensorCochainN n) :
    f ∈ M.TensorCocyclesN n ↔ M.tensorCoboundaryN n f = 0 := by rfl

/-- The `K`-submodule `B^{n+1}_{3HLei}(L, V)` of `(n + 1)`-coboundaries: `⊥` in degree `1` (`n = 0`)
and `range(δ : Cⁿ_{3HLei} → C^{n+1}_{3HLei})` in higher degrees (`n = k + 1`). -/
noncomputable def TensorCoboundariesN (M : ThreeHomLeibnizRep A V) :
    (n : ℕ) → Submodule K (M.TensorCochainN n)
  | 0 => ⊥
  | k + 1 => LinearMap.range (M.tensorCoboundaryN k)

/-- In degree `1` (`n = 0`), `B¹_{3HLei}(L, V) = ⊥`. -/
lemma tensorCoboundariesN_zero (M : ThreeHomLeibnizRep A V) :
    M.TensorCoboundariesN 0 = ⊥ := by rfl

/-- In degree `k + 2` (`n = k + 1`), `B^{k+2}_{3HLei}(L, V) = range(δ)`. -/
lemma tensorCoboundariesN_succ (M : ThreeHomLeibnizRep A V) (k : ℕ) :
    M.TensorCoboundariesN (k + 1) = LinearMap.range (M.tensorCoboundaryN k) := by rfl

lemma tensorCoboundariesN_le_cocyclesN (M : ThreeHomLeibnizRep A V) (n : ℕ) :
    M.TensorCoboundariesN n ≤ M.TensorCocyclesN n := by
  cases n with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨f, rfl⟩
    exact LinearMap.congr_fun (M.tensorCoboundaryN_comp_tensorCoboundaryN k) f

/-- `B^{n+1}_{3HLei}(L, V)` viewed as a `K`-submodule of `Z^{n+1}_{3HLei}(L, V)`. -/
noncomputable def tensorCoboundariesNInCocyclesN (M : ThreeHomLeibnizRep A V) (n : ℕ) :
    Submodule K (M.TensorCocyclesN n) :=
  (M.TensorCoboundariesN n).comap (M.TensorCocyclesN n).subtype

/-- The `(n + 1)`-th cohomology group `H^{n+1}_{3HLei}(L, V) = Z^{n+1} / B^{n+1}` for all
`n : ℕ` (`n + 1 ≥ 1`). -/
abbrev TensorCohomologyN (M : ThreeHomLeibnizRep A V) (n : ℕ) :=
  M.TensorCocyclesN n ⧸ M.tensorCoboundariesNInCocyclesN n

/-- The cohomology class `[f] ∈ H^{n+1}_{3HLei}(L, V)` of an `(n + 1)`-cocycle `f`. -/
noncomputable def tensorCohomologyClassN (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f : M.TensorCocyclesN n) : M.TensorCohomologyN n :=
  Submodule.Quotient.mk f

lemma tensorCohomologyClassN_eq_iff (M : ThreeHomLeibnizRep A V) (n : ℕ)
    (f₁ f₂ : M.TensorCocyclesN n) :
    M.tensorCohomologyClassN n f₁ = M.tensorCohomologyClassN n f₂ ↔
      f₁.1 - f₂.1 ∈ M.TensorCoboundariesN n := by
  rw [tensorCohomologyClassN, tensorCohomologyClassN, Submodule.Quotient.eq,
    tensorCoboundariesNInCocyclesN, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]

end PublicCohomology

end ThreeHomLeibnizRep

end Papers.arxiv_2307_00961
