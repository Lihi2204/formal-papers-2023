module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v2), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02715.ConstructionB

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iterative Construction B Trace, Completion, and AMDS Correspondence

This module formalizes Subsection 2.4 (`ConstructionBTrace`, `completionSet`) and the AMDS
code-correspondence criterion (Section 3.2) of Davydov, Marcugini, and Pambianco
(`arXiv:2310.02715v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_02715.ConstructionBTrace`: inductive `w`-step Construction B trace in
  `PG F R`, with `snoc`, cardinality/general-position invariants, and uncovered-point drop
  inequality.
* `Papers.arxiv_2310_02715.exists_stepPts_extending_leading`,
  `Papers.arxiv_2310_02715.exists_constructionBTrace`.
* `Papers.arxiv_2310_02715.completionSet`,
  `Papers.arxiv_2310_02715.completionSet_card_and_forall_isRhoCovered`,
  `Papers.arxiv_2310_02715.isSaturatingSet_completionSet_of_not_sub_two`,
  `Papers.arxiv_2310_02715.ConstructionBTrace.completionSet_last_card_and_covered`.
* `Papers.arxiv_2310_02715.not_inGeneralPosition_succ_of_hyperplane_subset`,
  `Papers.arxiv_2310_02715.constructionB_code_isCoveringCode_and_isAMDS`,
  `Papers.arxiv_2310_02715.nonempty_constructionBTrace_three_gf4`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v2`, Section 2.4 lines 512–539,
  Section 3.2 lines 830–832): `ConstructionBTrace`, `exists_constructionBTrace`, `completionSet`,
  `constructionB_code_isCoveringCode_and_isAMDS`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Set

private lemma two_le_card_field_tr (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

private lemma independent_of_subset_of_card_le_tr {F : Type*} [Field F] {N m : ℕ}
    {D U : Finset (PG F N)} (hsub : D ⊆ U) (hcard : D.card ≤ m)
    (hgp : Projectivization.InGeneralPosition m (fun x : U ↦ x.1)) :
    Projectivization.Independent (fun x : D ↦ x.1) :=
  (hgp.comp_injective (h := fun x : D ↦ (⟨x.1, hsub x.2⟩ : U))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → PG F N) h)) Finset.univ
    (by simp [hcard])).comp_injective
    (h := fun x : D ↦ ⟨x, Finset.mem_univ x⟩) (fun _ _ h ↦ Subtype.mk.inj h)

private lemma finrank_subspaceV_of_independent_tr {F : Type*} [Field F] {R : ℕ}
    {D : Finset (PG F R)} (hind : Projectivization.Independent (fun x : D ↦ x.1)) :
    Module.finrank F (subspaceV D).submodule = D.card := by
  rw [subspaceV_def, Projectivization.Subspace.submodule_span_eq_span_rep]
  have himg : Projectivization.rep '' (D : Set (PG F R)) = Set.range (fun x : D ↦ x.1.rep) := by
    ext v; simp
  rw [himg]
  exact (linearIndependent_iff_card_eq_finrank_span.mp
    (Projectivization.independent_iff.mp hind)).symm.trans (Fintype.card_coe D)

/-! ### 1. Iterative `ConstructionBTrace` and step-extension lemmas -/

/-- A `w`-step execution trace of Construction B in `PG F R`. -/
structure ConstructionBTrace (F : Type*) [Field F] (R w : ℕ) where
  /-- Cumulative point sets $\mathcal{K}_0, \dots, \mathcal{K}_w$ after each step. -/
  K : Fin (w + 1) → Finset (PG F R)
  /-- Skew projective hyperplanes $\Pi_1, \dots, \Pi_w$ chosen at each step. -/
  hyp : Fin w → PGSubspace F R
  /-- Sequentially chosen new points $A_{mR + 1}, \dots, A_{mR + R} \in \Pi_m$ at each step. -/
  stepPts : Fin w → Fin R → PG F R
  card_zero : (K 0).card = R
  gp_zero : Projectivization.InGeneralPosition R (fun x : K 0 ↦ x.1)
  hyp_isHyperplane : ∀ m : Fin w, IsProjectiveHyperplane (hyp m)
  hyp_disjoint : ∀ m : Fin w, Disjoint (hyp m : Set (PG F R)) (K m.castSucc : Set (PG F R))
  stepPts_mem : ∀ (m : Fin w) (k : Fin R),
    stepPts m k ∈ candidateSet (hyp m) (K m.castSucc) (stepPrefix (stepPts m) k.1)
  K_succ : ∀ m : Fin w,
    (K m.succ : Set (PG F R)) = (K m.castSucc : Set (PG F R)) ∪ Set.range (stepPts m)

section TraceProperties
variable {F : Type*} [Field F] {R w : ℕ}

theorem ConstructionBTrace.K_succ_eq_union [DecidableEq (PG F R)]
    (T : ConstructionBTrace F R w) (m : Fin w) :
    T.K m.succ = T.K m.castSucc ∪ Finset.univ.image (T.stepPts m) :=
  Finset.coe_inj.mp (by rw [T.K_succ m, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
    Set.image_univ])

/-- Inductive cardinality `(m + 1) * R` and `R`-general position along `ConstructionBTrace`. -/
theorem ConstructionBTrace.card_and_inGeneralPosition (T : ConstructionBTrace F R w) (hR : 2 ≤ R)
    (m : Fin (w + 1)) : (T.K m).card = (m.1 + 1) * R ∧
      Projectivization.InGeneralPosition R (fun x : T.K m ↦ x.1) := by
  classical
  induction m using Fin.induction with
  | zero => simp [T.card_zero, T.gp_zero]
  | succ m ih =>
    obtain ⟨hcard, hgp⟩ := ih
    have hK_ge : R - 1 ≤ (T.K m.castSucc).card := by
      rw [hcard, Fin.val_castSucc]; have := Nat.mul_le_mul_right R (by omega : 1 ≤ m.1 + 1); omega
    have hstepP := stepSet_properties hR hK_ge (T.hyp_disjoint m) hgp (T.stepPts_mem m)
    rw [T.K_succ_eq_union m]
    exact ⟨by rw [hstepP.2.2.1, hcard, Fin.val_succ, Fin.val_castSucc]; ring, hstepP.2.2.2⟩
theorem ConstructionBTrace.card_K (T : ConstructionBTrace F R w) (hR : 2 ≤ R)
    (m : Fin (w + 1)) : (T.K m).card = (m.1 + 1) * R := (T.card_and_inGeneralPosition hR m).1
theorem ConstructionBTrace.inGeneralPosition_K (T : ConstructionBTrace F R w) (hR : 2 ≤ R)
    (m : Fin (w + 1)) : Projectivization.InGeneralPosition R (fun x : T.K m ↦ x.1) :=
  (T.card_and_inGeneralPosition hR m).2
theorem ConstructionBTrace.K_zero_subset (T : ConstructionBTrace F R w) (m : Fin (w + 1)) :
    T.K 0 ⊆ T.K m := by
  induction m using Fin.induction with
  | zero => exact Finset.Subset.rfl
  | succ m ih => exact ih.trans (Finset.coe_subset.mp (T.K_succ m ▸ Set.subset_union_left))

/-- Stepwise uncovered-point drop along a `ConstructionBTrace`. -/
theorem ConstructionBTrace.ncard_uncoveredSet_succ_le [Finite F] (T : ConstructionBTrace F R w)
    (hR : 2 ≤ R) (m : Fin w) :
    (uncoveredSet (T.K m.succ : Set (PG F R))).ncard +
        deltaCount (T.hyp m) (T.K m.castSucc : Set (PG F R)) (T.stepPts m ⟨0, by omega⟩) +
        (uncoveredSet (T.K m.castSucc : Set (PG F R)) ∩ (T.hyp m : Set (PG F R))).ncard ≤
      (uncoveredSet (T.K m.castSucc : Set (PG F R))).ncard := by
  classical
  have hK_ge : R - 1 ≤ (T.K m.castSucc).card := by
    rw [T.card_K hR m.castSucc, Fin.val_castSucc]
    have := Nat.mul_le_mul_right R (by omega : 1 ≤ m.1 + 1); omega
  obtain ⟨hP_cand, hP_card, _, hgpU⟩ := stepSet_properties hR hK_ge (T.hyp_disjoint m)
    (T.inGeneralPosition_K hR m.castSucc) (T.stepPts_mem m)
  rw [T.K_succ_eq_union m]
  exact ncard_uncoveredSet_union_add_deltaCount_le (by omega) (T.hyp_isHyperplane m)
    (fun _ hx ↦ (mem_candidateSet_iff.mp (hP_cand hx)).1) hP_card hgpU
    (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
private lemma stepPrefix_update_eq {m : ℕ} (P₀ : Fin R → PG F R) (n : Fin R) (Q : PG F R)
    (hm : m ≤ n.1) : stepPrefix (Function.update P₀ n Q) m = stepPrefix P₀ m := by
  classical
  rw [stepPrefix_def, stepPrefix_def]; refine Finset.image_congr fun j hj ↦ ?_
  have hlt : j.1 < m := (Finset.mem_filter.mp hj).2
  simp [Function.update, show j ≠ n from fun heq ↦ absurd (congrArg Fin.val heq) (by omega)]

/-- Extending any chosen leading point `A₁ ∈ candidateSet H K_prev ∅` to a full `R`-step. -/
theorem exists_stepPts_extending_leading [Fintype F] (hR : 3 ≤ R) (hw : 1 ≤ w)
    {H : PGSubspace F R} {K_prev : Finset (PG F R)} {A₁ : PG F R}
    (hH : IsProjectiveHyperplane H) (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hK_card : K_prev.card = w * R)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hA₁ : A₁ ∈ candidateSet H K_prev ∅)
    (hsuff : (bCount R w R : ℝ) + (Fintype.card F : ℝ) <
      ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1)) :
    ∃ P_step : Fin R → PG F R, P_step ⟨0, by omega⟩ = A₁ ∧
      ∀ k : Fin R, P_step k ∈ candidateSet H K_prev (stepPrefix P_step k.1) := by
  classical
  have hK_ge : R - 1 ≤ K_prev.card := by have := Nat.mul_le_mul_right R hw; omega
  suffices h : ∀ n : ℕ, 1 ≤ n → n ≤ R → ∃ P_step : Fin R → PG F R, P_step ⟨0, by omega⟩ = A₁ ∧
      ∀ k : Fin R, k.1 < n → P_step k ∈ candidateSet H K_prev (stepPrefix P_step k.1) by
    obtain ⟨P_step, h0, hall⟩ := h R (by omega) le_rfl; exact ⟨P_step, h0, fun k ↦ hall k k.2⟩
  intro n hn₁ hn₂; induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; refine ⟨fun _ ↦ A₁, rfl, fun k hk ↦ ?_⟩
      have hk0 : k.1 = 0 := by omega
      rwa [hk0, stepPrefix_zero, show k = ⟨0, by omega⟩ from Fin.ext hk0]
    · obtain ⟨P₀, h0, hall⟩ := ih (by omega) (by omega)
      have hn_lt : n < R := by omega
      obtain ⟨hsub_cand, hcard_n, _, hgp_n⟩ :=
        stepPrefix_properties (by omega) hK_ge hdisj hgp hn_lt.le hall
      have hP_H : (stepPrefix P₀ n : Set (PG F R)) ⊆ (H : Set (PG F R)) := fun _ hx ↦
        (mem_candidateSet_iff.mp (hsub_cand hx)).1
      have hne_cand : (candidateSet H K_prev (stepPrefix P₀ n)).Nonempty := by
        by_cases htop : n + 1 = R
        · exact candidateSet_nonempty_top_of_lt hR hH hdisj hP_H hK_card
            (by rw [hcard_n]; omega) hgp_n hsuff
        · have hbR : (bCount R w (n + 1) : ℝ) ≤ (bCount R w R : ℝ) := by
            exact_mod_cast bCount_mono (by omega)
          exact candidateSet_nonempty_of_lt_of_le_sub_one hR hw (by omega) (by omega) hH hdisj
            hP_H hK_card (by rw [hcard_n]; omega) hgp_n (by
              have : (0 : ℝ) < Fintype.card F :=
                Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (two_le_card_field_tr F))
              linarith)
      obtain ⟨Q, hQ⟩ := hne_cand
      refine ⟨Function.update P₀ ⟨n, hn_lt⟩ Q, ?_, fun k hk ↦ ?_⟩
      · simp [Function.update, show (⟨0, by omega⟩ : Fin R) ≠ ⟨n, hn_lt⟩ from
          fun heq ↦ hn0 (Fin.mk.inj heq).symm, h0]
      · rw [stepPrefix_update_eq P₀ ⟨n, hn_lt⟩ Q (by omega : k.1 ≤ n)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hupd : Function.update P₀ ⟨n, hn_lt⟩ Q k = P₀ k := by
            simp [Function.update, show k ≠ ⟨n, hn_lt⟩ from fun hEq ↦ hlt.ne (congrArg Fin.val hEq)]
          rw [hupd]; exact hall k hlt
        · rw [show k = ⟨n, hn_lt⟩ from Fin.ext heq, Function.update_self]; exact hQ

/-- Extending a `ConstructionBTrace F R m` by one step `(H, P_step)`. -/
noncomputable def ConstructionBTrace.snoc {m : ℕ} (T : ConstructionBTrace F R m)
    (H : PGSubspace F R) (P_step : Fin R → PG F R) (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (T.K (Fin.last m) : Set (PG F R)))
    (hstep : ∀ k : Fin R, P_step k ∈ candidateSet H (T.K (Fin.last m)) (stepPrefix P_step k.1)) :
    ConstructionBTrace F R (m + 1) where
  K i := by
    classical exact if hi : i.1 ≤ m then T.K ⟨i.1, Nat.lt_succ_iff.mpr hi⟩
      else T.K (Fin.last m) ∪ Finset.univ.image P_step
  hyp j := if hj : j.1 < m then T.hyp ⟨j.1, hj⟩ else H
  stepPts j := if hj : j.1 < m then T.stepPts ⟨j.1, hj⟩ else P_step
  card_zero := by simp [T.card_zero]
  gp_zero := by simpa using T.gp_zero
  hyp_isHyperplane j := by split_ifs with hj <;> [exact T.hyp_isHyperplane ⟨j.1, hj⟩; exact hH]
  hyp_disjoint j := by
    have hj_le : j.castSucc.1 ≤ m := by rw [Fin.val_castSucc]; omega
    simp only [hj_le, ↓reduceDIte]; split_ifs with hj
    · exact T.hyp_disjoint ⟨j.1, hj⟩
    · rwa [show (⟨j.castSucc.1, Nat.lt_succ_iff.mpr hj_le⟩ : Fin (m + 1)) = Fin.last m from
        Fin.ext (by rw [Fin.val_castSucc, Fin.val_last]; omega)]
  stepPts_mem j k := by
    have hj_le : j.castSucc.1 ≤ m := by rw [Fin.val_castSucc]; omega
    simp only [hj_le, ↓reduceDIte]; split_ifs with hj
    · exact T.stepPts_mem ⟨j.1, hj⟩ k
    · rw [show (⟨j.castSucc.1, Nat.lt_succ_iff.mpr hj_le⟩ : Fin (m + 1)) = Fin.last m from
        Fin.ext (by rw [Fin.val_castSucc, Fin.val_last]; omega)]; exact hstep k
  K_succ j := by
    have hj_le : j.castSucc.1 ≤ m := by rw [Fin.val_castSucc]; omega
    simp only [hj_le, ↓reduceDIte]; split_ifs with hjs hj
    · exact T.K_succ ⟨j.1, hj⟩
    · exfalso; rw [Fin.val_succ] at hjs; omega
    · exfalso; rw [Fin.val_succ] at hjs; omega
    · rw [show (⟨j.castSucc.1, Nat.lt_succ_iff.mpr hj_le⟩ : Fin (m + 1)) = Fin.last m from
        Fin.ext (by rw [Fin.val_castSucc, Fin.val_last]; omega)]
      classical simp [Finset.coe_union, Set.image_univ]

@[simp] theorem ConstructionBTrace.snoc_K_zero {m : ℕ} (T : ConstructionBTrace F R m)
    (H : PGSubspace F R) (P_step : Fin R → PG F R) (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (T.K (Fin.last m) : Set (PG F R)))
    (hstep : ∀ k : Fin R, P_step k ∈ candidateSet H (T.K (Fin.last m)) (stepPrefix P_step k.1)) :
    (T.snoc H P_step hH hdisj hstep).K 0 = T.K 0 := by dsimp only [ConstructionBTrace.snoc]; simp
@[simp] theorem ConstructionBTrace.snoc_K_last {m : ℕ} (T : ConstructionBTrace F R m)
    [DecidableEq (PG F R)] (H : PGSubspace F R) (P_step : Fin R → PG F R)
    (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (T.K (Fin.last m) : Set (PG F R)))
    (hstep : ∀ k : Fin R, P_step k ∈ candidateSet H (T.K (Fin.last m)) (stepPrefix P_step k.1)) :
    (T.snoc H P_step hH hdisj hstep).K (Fin.last (m + 1)) =
      T.K (Fin.last m) ∪ Finset.univ.image P_step := by
  dsimp only [ConstructionBTrace.snoc]
  simp only [Fin.val_last, show ¬ (m + 1 ≤ m) by omega, ↓reduceDIte]; ext x; simp
@[simp] theorem ConstructionBTrace.snoc_K_castSucc_eq {m : ℕ} (T : ConstructionBTrace F R m)
    (H : PGSubspace F R) (P_step : Fin R → PG F R) (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (T.K (Fin.last m) : Set (PG F R)))
    (hstep : ∀ k : Fin R, P_step k ∈ candidateSet H (T.K (Fin.last m)) (stepPrefix P_step k.1))
    (j : Fin (m + 1)) : (T.snoc H P_step hH hdisj hstep).K j.castSucc = T.K j := by
  have hj : j.castSucc.1 ≤ m := by rw [Fin.val_castSucc]; omega
  dsimp only [ConstructionBTrace.snoc]; simp only [hj, ↓reduceDIte]; rfl
@[simp] theorem ConstructionBTrace.snoc_hyp_castSucc_of_lt {m : ℕ} (T : ConstructionBTrace F R m)
    (H : PGSubspace F R) (P_step : Fin R → PG F R) (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (T.K (Fin.last m) : Set (PG F R)))
    (hstep : ∀ k : Fin R, P_step k ∈ candidateSet H (T.K (Fin.last m)) (stepPrefix P_step k.1))
    {j : Fin (m + 1)} (hj : j.1 < m) :
    (T.snoc H P_step hH hdisj hstep).hyp j = T.hyp ⟨j.1, hj⟩ := by
  dsimp only [ConstructionBTrace.snoc]; simp [hj]
@[simp] theorem ConstructionBTrace.snoc_hyp_last {m : ℕ} (T : ConstructionBTrace F R m)
    (H : PGSubspace F R) (P_step : Fin R → PG F R) (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (T.K (Fin.last m) : Set (PG F R)))
    (hstep : ∀ k : Fin R, P_step k ∈ candidateSet H (T.K (Fin.last m)) (stepPrefix P_step k.1)) :
    (T.snoc H P_step hH hdisj hstep).hyp (Fin.last m) = H := by
  dsimp only [ConstructionBTrace.snoc]; simp
@[simp] theorem ConstructionBTrace.snoc_stepPts_castSucc_of_lt {m : ℕ}
    (T : ConstructionBTrace F R m)
    (H : PGSubspace F R) (P_step : Fin R → PG F R) (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (T.K (Fin.last m) : Set (PG F R)))
    (hstep : ∀ k : Fin R, P_step k ∈ candidateSet H (T.K (Fin.last m)) (stepPrefix P_step k.1))
    {j : Fin (m + 1)} (hj : j.1 < m) :
    (T.snoc H P_step hH hdisj hstep).stepPts j = T.stepPts ⟨j.1, hj⟩ := by
  dsimp only [ConstructionBTrace.snoc]; simp [hj]
@[simp] theorem ConstructionBTrace.snoc_stepPts_last {m : ℕ} (T : ConstructionBTrace F R m)
    (H : PGSubspace F R) (P_step : Fin R → PG F R) (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (T.K (Fin.last m) : Set (PG F R)))
    (hstep : ∀ k : Fin R, P_step k ∈ candidateSet H (T.K (Fin.last m)) (stepPrefix P_step k.1)) :
    (T.snoc H P_step hH hdisj hstep).stepPts (Fin.last m) = P_step := by
  dsimp only [ConstructionBTrace.snoc]; simp

/-- **Existence of a `w`-step greedy `ConstructionBTrace`**. -/
theorem exists_constructionBTrace [Fintype F] (hR : 3 ≤ R) {K₀ : Finset (PG F R)}
    (hK₀_card : K₀.card = R) (hK₀_gp : Projectivization.InGeneralPosition R (fun x : K₀ ↦ x.1))
    (hskew : w * R < Fintype.card F + 1)
    (hsuff : (bCount R w R : ℝ) + (Fintype.card F : ℝ) <
      ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1)) :
    ∃ T : ConstructionBTrace F R w, T.K 0 = K₀ ∧ ∀ m : Fin w,
      (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
          ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
        (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG F R))
          (T.stepPts m ⟨0, by omega⟩) : ℝ) := by
  induction w with
  | zero =>
    exact ⟨ConstructionBTrace.mk (fun _ ↦ K₀) (fun m ↦ m.elim0) (fun m ↦ m.elim0) hK₀_card
      hK₀_gp (fun m ↦ m.elim0) (fun m ↦ m.elim0) (fun m ↦ m.elim0) (fun m ↦ m.elim0),
      rfl, fun m ↦ m.elim0⟩
  | succ m ih =>
    have hm_skew : m * R < Fintype.card F + 1 :=
      lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) hskew.le
    have hb_le : (bCount R m R : ℝ) ≤ (bCount R (m + 1) R : ℝ) := by
      exact_mod_cast bCount_mono (R := R) (w₁ := m) (i₁ := R) (w₂ := m + 1) (i₂ := R)
        (by rw [Nat.succ_mul]; omega)
    obtain ⟨T, hT0, hTavg⟩ := ih hm_skew (by linarith)
    have hlast_card := T.card_K (by omega) (Fin.last m); rw [Fin.val_last] at hlast_card
    have hlast_gp := T.inGeneralPosition_K (by omega) (Fin.last m)
    obtain ⟨H, hH, hdisj⟩ := exists_hyperplane_disjoint (by omega) (hlast_card ▸ hskew)
    classical
    have hgpU : Projectivization.InGeneralPosition R
        (fun x : (T.K (Fin.last m) ∪ ∅ : Finset (PG F R)) ↦ x.1) := by
      rw [Finset.union_empty]; exact hlast_gp
    have hb1_le : (bCount R (m + 1) 1 : ℝ) <
        ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1) := by
      have hb1 : (bCount R (m + 1) 1 : ℝ) ≤ (bCount R (m + 1) R : ℝ) := by
        exact_mod_cast bCount_mono (by omega)
      have hq_pos : (0 : ℝ) < Fintype.card F :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (two_le_card_field_tr F))
      linarith
    obtain ⟨A₁, hA₁, _, hA₁_avg⟩ := exists_leading_point_ge_avg <|
      candidateSet_nonempty_of_lt_of_le_sub_one hR (w := m + 1) (i := 1)
        (by omega) le_rfl (by omega) hH hdisj (by simp) hlast_card (by simp) hgpU hb1_le
    obtain ⟨P_step, hP0, hP_mem⟩ := exists_stepPts_extending_leading hR (w := m + 1) (by omega)
      hH hdisj hlast_card hlast_gp hA₁ hsuff
    refine ⟨T.snoc H P_step hH hdisj hP_mem, by simpa using hT0, fun j ↦ ?_⟩
    rw [T.snoc_K_castSucc_eq H P_step hH hdisj hP_mem]
    by_cases hj : j.1 < m
    · rw [T.snoc_hyp_castSucc_of_lt H P_step hH hdisj hP_mem hj,
        T.snoc_stepPts_castSucc_of_lt H P_step hH hdisj hP_mem hj]
      exact hTavg ⟨j.1, hj⟩
    · have hj_last : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
      subst hj_last; rw [T.snoc_hyp_last, T.snoc_stepPts_last, hP0]; exact hA₁_avg

/-! ### 2. Completion, `(R - 1)`-saturation, AMDS correspondence, and non-vacuity -/

/-- Completion $K \cup \mathscr{U}(K)$ adjoining all `(R - 1)`-uncovered points to `K`. -/
noncomputable def completionSet [Finite F] (K : Finset (PG F R)) : Finset (PG F R) := by
  classical exact K ∪ (Set.toFinite (uncoveredSet (K : Set (PG F R)))).toFinset
theorem completionSet_def [Finite F] [DecidableEq (PG F R)] (K : Finset (PG F R)) :
    completionSet K = K ∪ (Set.toFinite (uncoveredSet (K : Set (PG F R)))).toFinset := by
  unfold completionSet; ext x; simp

/-- **Global `(R - 1)`-coverage of `completionSet`**. -/
theorem completionSet_card_and_forall_isRhoCovered [Finite F] (hR : 1 ≤ R)
    {K K₀ : Finset (PG F R)} (hK₀K : K₀ ⊆ K) (hcard : K₀.card = R)
    (hind : Projectivization.Independent (fun x : K₀ ↦ x.1)) :
    (completionSet K).card = K.card + (uncoveredSet (K : Set (PG F R))).ncard ∧
      ∀ P : PG F R, IsRhoCovered (completionSet K : Set (PG F R)) (R - 1) P := by
  classical
  let U := (Set.toFinite (uncoveredSet (K : Set (PG F R)))).toFinset
  have hdisj : Disjoint K U := Finset.disjoint_right.mpr fun P hPU hPK ↦
    (mem_uncoveredSet_iff.mp ((Set.Finite.mem_toFinset _).mp hPU)).1 hPK
  have hU_card : U.card = (uncoveredSet (K : Set (PG F R))).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcomp_coe : (completionSet K : Set (PG F R)) =
      (K : Set (PG F R)) ∪ uncoveredSet (K : Set (PG F R)) := by
    rw [completionSet_def, Finset.coe_union, Set.Finite.coe_toFinset]
  refine ⟨by rw [completionSet_def, Finset.card_union_of_disjoint hdisj, hU_card], fun P ↦ ?_⟩
  by_cases hcov : IsRhoCovered (K : Set (PG F R)) (R - 1) P
  · exact hcov.mono (by rw [hcomp_coe]; exact Set.subset_union_left)
  · have hP_mem : P ∈ (completionSet K : Set (PG F R)) := by
      rw [hcomp_coe]; exact Or.inr
        ((mem_uncoveredSet_iff_not_isRhoCovered hR (Finset.coe_subset.mpr hK₀K) hcard hind).mpr
          hcov)
    exact isRhoCovered_of_mem_of_exists_independent_subset hR
      ((Finset.coe_subset.mpr hK₀K).trans (by rw [hcomp_coe]; exact Set.subset_union_left))
      hcard hind hP_mem

/-- Exact `(R - 1)`-saturation of `completionSet` (`2 ≤ R`) when not `(R - 2)`-covering. -/
theorem isSaturatingSet_completionSet_of_not_sub_two [Finite F] (hR : 2 ≤ R)
    {K K₀ : Finset (PG F R)} (hK₀K : K₀ ⊆ K) (hcard : K₀.card = R)
    (hind : Projectivization.Independent (fun x : K₀ ↦ x.1))
    (hnot : ¬ ∀ P : PG F R, IsRhoCovered (completionSet K : Set (PG F R)) (R - 2) P) :
    IsSaturatingSet (completionSet K : Set (PG F R)) (R - 1) := by
  rw [isSaturatingSet_iff_of_one_le (by omega) (by rw [Module.finrank_fin_fun]; omega)]
  exact ⟨(completionSet_card_and_forall_isRhoCovered (by omega) hK₀K hcard hind).2, hnot⟩

/-- Completion of the final set `T.K (Fin.last w)` of a `ConstructionBTrace`. -/
theorem ConstructionBTrace.completionSet_last_card_and_covered [Finite F]
    (T : ConstructionBTrace F R w) (hR : 2 ≤ R) :
    (completionSet (T.K (Fin.last w))).card =
        (w + 1) * R + (uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard ∧
      ∀ P : PG F R, IsRhoCovered (completionSet (T.K (Fin.last w)) : Set (PG F R)) (R - 1) P := by
  have hind0 := independent_of_subset_of_card_le_tr Finset.Subset.rfl T.card_zero.le T.gp_zero
  obtain ⟨hc, hcov⟩ := completionSet_card_and_forall_isRhoCovered (by omega)
    (T.K_zero_subset (Fin.last w)) T.card_zero hind0
  rw [T.card_K hR (Fin.last w), Fin.val_last] at hc; exact ⟨hc, hcov⟩

/-- Any point set `S` containing `R + 1` points inside a projective hyperplane `H` fails to be in
`(R + 1)`-general position. -/
theorem not_inGeneralPosition_succ_of_hyperplane_subset {H : PGSubspace F R}
    {S E : Finset (PG F R)} (hH : IsProjectiveHyperplane H) (hES : E ⊆ S)
    (hEH : (E : Set (PG F R)) ⊆ (H : Set (PG F R))) (hE_card : E.card = R + 1) :
    ¬ Projectivization.InGeneralPosition (R + 1) (fun x : S ↦ x.1) := by
  intro hgp
  have hdimE := (finrank_subspaceV_of_independent_tr
    (independent_of_subset_of_card_le_tr hES hE_card.le hgp)).trans hE_card
  rw [subspaceV_def] at hdimE
  have hle := Submodule.finrank_mono <| Projectivization.Subspace.submodule.monotone
    (Projectivization.Subspace.span_le_subspace_iff.mpr hEH)
  rw [isProjectiveHyperplane_iff.mp hH, hdimE] at hle; omega

/-- **AMDS covering code from an `R`-general-position `(R - 1)`-saturating set**. -/
theorem constructionB_code_isCoveringCode_and_isAMDS [Fintype F] [DecidableEq F] {n : ℕ}
    {S : Finset (PG F R)} (e : Fin n ≃ S) (hR : 1 ≤ R)
    (hsat : IsSaturatingSet (S : Set (PG F R)) (R - 1))
    (hgp : Projectivization.InGeneralPosition R (fun x : S ↦ x.1))
    (hngp : ¬ Projectivization.InGeneralPosition (R + 1) (fun x : S ↦ x.1)) :
    IsCoveringCodeWithDist (codeOfPointSet e) (R + 1) (R + 1) R ∧
      TauCeti.IsAMDS (codeOfPointSet e) :=
  isCoveringCodeWithDist_codeOfPointSet_of_not_inGeneralPosition e hR hsat hgp hngp

/-- Concrete non-vacuity witness in $\mathrm{PG}(3, 4)$ (`R = 3`, `w = 1`):
`ConstructionBTrace (GaloisField 2 2) 3 1` is inhabited. -/
theorem nonempty_constructionBTrace_three_gf4 :
    Nonempty (ConstructionBTrace (GaloisField 2 2) 3 1) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; decide
  have hskew : 1 * 3 < Fintype.card (GaloisField 2 2) + 1 := by omega
  have hb : bCount 3 1 3 = 10 := by rw [bCount_def]; decide
  have hsuff : (bCount 3 1 3 : ℝ) + (Fintype.card (GaloisField 2 2) : ℝ) <
      ((Fintype.card (GaloisField 2 2) : ℝ) ^ 3 - 1) /
        ((Fintype.card (GaloisField 2 2) : ℝ) ^ (3 - 2) - 1) := by rw [hb, hcard]; norm_num
  obtain ⟨T, _, _⟩ := exists_constructionBTrace (F := GaloisField 2 2) (R := 3) (w := 1) le_rfl
    (card_stdStartingSet _ 3) (inGeneralPosition_stdStartingSet _ 3) hskew hsuff
  exact ⟨T⟩

end TraceProperties

end Papers.arxiv_2310_02715
