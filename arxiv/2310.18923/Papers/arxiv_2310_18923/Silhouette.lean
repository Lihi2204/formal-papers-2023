module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.Moves

import Mathlib.Order.Prod.Lex.Basic
import Papers.arxiv_2310_18923.LabeledStallings

/-!
# Silhouettes and Confluence of the Rewriting System

Formalization of Sections 3.2 and 3.3 of Bassino, Nicaud, and Weil, *Random Generation of
Subgroups of the Modular Group with a Fixed Isomorphism Type* (`arXiv:2310.18923`):
the one-step move relation `MoveStep`, termination and normal-form characterization via
silhouette graphs, local confluence for all pairs of moves, Proposition 3.4 (uniqueness of the
silhouette), the silhouette maps `silhRaw` and `silh`, and invariance of the rank linear form
`rankLinear` under moves.
-/

namespace Papers.arxiv_2310_18923

public section

open Finset WeakLabeledGraph

/-! ### 1. One-Step Rewriting Relation, Termination, and Normal Forms -/

/-- One-step rewriting relation on weakly labeled `PSL(2, ℤ)`-cyclically reduced graphs
(Section 3.2): a $\lambda_3$-, $\lambda_{2,1}$-, $\lambda_{2,2}$-, $\kappa_3$-, or exceptional
move. -/
def MoveStep (Γ Δ : WeakLabeledGraph) : Prop :=
  (∃ (v w : ℕ) (h : CanLambda3 Γ v w), Δ = applyLambda3 Γ v w h) ∨
  (∃ (v w w' : ℕ) (h : CanLambda21 Γ v w w'), Δ = applyLambda21 Γ v w w' h) ∨
  (∃ (v w w' : ℕ) (dir : Bool) (h : CanLambda22 Γ v w w' dir),
    Δ = applyLambda22 Γ v w w' dir h) ∨
  (∃ (v w v' w' : ℕ) (h : CanKappa3 Γ v w v' w'), Δ = applyKappa3 Γ v w v' w' h) ∨
  ExceptionalMove Γ Δ

theorem moveStep_iff (Γ Δ : WeakLabeledGraph) :
    MoveStep Γ Δ ↔
      (∃ (v w : ℕ) (h : CanLambda3 Γ v w), Δ = applyLambda3 Γ v w h) ∨
      (∃ (v w w' : ℕ) (h : CanLambda21 Γ v w w'), Δ = applyLambda21 Γ v w w' h) ∨
      (∃ (v w w' : ℕ) (dir : Bool) (h : CanLambda22 Γ v w w' dir),
        Δ = applyLambda22 Γ v w w' dir h) ∨
      (∃ (v w v' w' : ℕ) (h : CanKappa3 Γ v w v' w'), Δ = applyKappa3 Γ v w v' w' h) ∨
      ExceptionalMove Γ Δ := Iff.rfl

/-- A weakly labeled graph is a normal form if no move applies to it. -/
def IsNormalForm (Γ : WeakLabeledGraph) : Prop := ∀ Δ, ¬ MoveStep Γ Δ

theorem isNormalForm_iff (Γ : WeakLabeledGraph) :
    IsNormalForm Γ ↔ ∀ Δ, ¬ MoveStep Γ Δ := Iff.rfl

/-- Lexicographic termination measure for `MoveStep`: vertex count, then `0` for `delta1`/`delta2`
and `1` otherwise. -/
def moveMeasure (Γ : WeakLabeledGraph) : ℕ × ℕ :=
  (Γ.verts.card, if Γ = delta1 ∨ Γ = delta2 then 0 else 1)

theorem moveMeasure_def (Γ : WeakLabeledGraph) :
    moveMeasure Γ = (Γ.verts.card, if Γ = delta1 ∨ Γ = delta2 then 0 else 1) := by rfl

private lemma mem_l3 {Γ : WeakLabeledGraph} {v w u : ℕ} {h : CanLambda3 Γ v w}
    (hu : u ∈ Γ.verts) (hne : u ≠ v) : u ∈ (applyLambda3 Γ v w h).verts := by
  rw [applyLambda3_verts]; exact mem_erase.mpr ⟨hne, hu⟩
private lemma mem_l21 {Γ : WeakLabeledGraph} {v w w' u : ℕ} {h : CanLambda21 Γ v w w'}
    (hu : u ∈ Γ.verts) (hne : u ≠ v) : u ∈ (applyLambda21 Γ v w w' h).verts := by
  rw [applyLambda21_verts]; exact mem_erase.mpr ⟨hne, hu⟩
private lemma mem_l22 {Γ : WeakLabeledGraph} {v w w' u : ℕ} {dir : Bool}
    {h : CanLambda22 Γ v w w' dir} (hu : u ∈ Γ.verts) (h1 : u ≠ v) (h2 : u ≠ w) :
    u ∈ (applyLambda22 Γ v w w' dir h).verts := by
  rw [applyLambda22_verts]; exact mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hu⟩⟩
private lemma mem_k3 {Γ : WeakLabeledGraph} {v w v' w' u : ℕ} {h : CanKappa3 Γ v w v' w'}
    (hu : u ∈ Γ.verts) (h1 : u ≠ v) (h2 : u ≠ w) : u ∈ (applyKappa3 Γ v w v' w' h).verts := by
  rw [applyKappa3_verts]; exact mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hu⟩⟩

private lemma card2 {V : Finset ℕ} {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) :
    2 ≤ V.card := by
  have h := card_le_card (show ({a, b} : Finset ℕ) ⊆ V from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
  rwa [card_pair hab] at h
private lemma card3 {V : Finset ℕ} {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : 3 ≤ V.card := by
  have h := card_le_card (show ({a, b, c} : Finset ℕ) ⊆ V from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hbc] at h; exact h
private lemma card4 {V : Finset ℕ} {a b c d : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hd : d ∈ V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : 4 ≤ V.card := by
  have h := card_le_card (show ({a, b, c, d} : Finset ℕ) ⊆ V from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd] at h; exact h

private lemma canLambda3_card {Γ : WeakLabeledGraph} {v w : ℕ} (h : CanLambda3 Γ v w) :
    2 ≤ Γ.verts.card := by
  have ⟨hv, hw, hne, _, _⟩ := (canLambda3_def Γ v w).mp h; exact card2 hv hw hne
private lemma canLambda21_card {Γ : WeakLabeledGraph} {v w w' : ℕ} (h : CanLambda21 Γ v w w') :
    3 ≤ Γ.verts.card := by
  have ⟨hv, hw, hw', h1, h2, h3, _, _, _, _⟩ := (canLambda21_def Γ v w w').mp h
  exact card3 hv hw hw' h1 h2 h3
private lemma canLambda22_card {Γ : WeakLabeledGraph} {v w w' : ℕ} {dir : Bool}
    (h : CanLambda22 Γ v w w' dir) : 3 ≤ Γ.verts.card := by
  have ⟨hv, hw, hw', h1, h2, h3, _, _, _⟩ := (canLambda22_def Γ v w w' dir).mp h
  exact card3 hv hw hw' h1 h2 h3
private lemma canKappa3_card {Γ : WeakLabeledGraph} {v w v' w' : ℕ} (h : CanKappa3 Γ v w v' w') :
    4 ≤ Γ.verts.card := by
  have ⟨hv, hw, hv', hw', h1, h2, h3, h4, h5, h6, _, _, _, _⟩ := (canKappa3_def Γ v w v' w').mp h
  exact card4 hv hw hv' hw' h1 h2 h3 h4 h5 h6
private lemma l₃_pos {Γ : WeakLabeledGraph} {v : ℕ} (hv : v ∈ Γ.verts) (hb : Γ.bEdge v = some v) :
    0 < Γ.combType.l₃ := by rw [combType_l₃, card_pos]; exact ⟨v, mem_filter.mpr ⟨hv, hb⟩⟩
private lemma l₂_pos {Γ : WeakLabeledGraph} {v : ℕ} (hv : v ∈ Γ.verts) (ha : Γ.aEdge v = some v) :
    0 < Γ.combType.l₂ := by rw [combType_l₂, card_pos]; exact ⟨v, mem_filter.mpr ⟨hv, ha⟩⟩
private lemma k₃_pos {Γ : WeakLabeledGraph} {v w : ℕ} (hv : v ∈ Γ.verts) (hne : v ≠ w)
    (hbv : Γ.bEdge v = some w) (hbw : Γ.bEdge w = none) : 0 < Γ.combType.k₃ := by
  classical rw [combType_k₃, card_pos]; exact ⟨v, mem_filter.mpr ⟨hv, w, hne.symm, hbv, hbw⟩⟩

private lemma step_l3 {Γ : WeakLabeledGraph} {v w : ℕ} (h : CanLambda3 Γ v w) :
    MoveStep Γ (applyLambda3 Γ v w h) := Or.inl ⟨v, w, h, rfl⟩
private lemma step_l21 {Γ : WeakLabeledGraph} {v w w' : ℕ} (h : CanLambda21 Γ v w w') :
    MoveStep Γ (applyLambda21 Γ v w w' h) := Or.inr (Or.inl ⟨v, w, w', h, rfl⟩)
private lemma step_l22 {Γ : WeakLabeledGraph} {v w w' : ℕ} {dir : Bool}
    (h : CanLambda22 Γ v w w' dir) : MoveStep Γ (applyLambda22 Γ v w w' dir h) :=
  Or.inr (Or.inr (Or.inl ⟨v, w, w', dir, h, rfl⟩))
private lemma step_k3 {Γ : WeakLabeledGraph} {v w v' w' : ℕ} (h : CanKappa3 Γ v w v' w') :
    MoveStep Γ (applyKappa3 Γ v w v' w' h) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨v, w, v', w', h, rfl⟩)))
private lemma step_exc {Γ Δ : WeakLabeledGraph} (h : ExceptionalMove Γ Δ) : MoveStep Γ Δ :=
  Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Every `MoveStep` strictly decreases `moveMeasure` in the lexicographic order on `ℕ × ℕ`. -/
theorem moveMeasure_lt_of_moveStep {Γ Δ : WeakLabeledGraph} (h : MoveStep Γ Δ) :
    Prod.Lex (· < ·) (· < ·) (moveMeasure Δ) (moveMeasure Γ) := by
  rcases h with ⟨v, w, hc, rfl⟩ | ⟨v, w, w', hc, rfl⟩ | ⟨v, w, w', dir, hc, rfl⟩ |
    ⟨v, w, v', w', hc, rfl⟩ | hexc
  · have h2 := canLambda3_card hc; have ⟨hv, _⟩ := (canLambda3_def Γ v w).mp hc
    apply Prod.Lex.left; simp only [applyLambda3_verts, card_erase_of_mem hv]; omega
  · have h3 := canLambda21_card hc; have ⟨hv, _⟩ := (canLambda21_def Γ v w w').mp hc
    apply Prod.Lex.left; simp only [applyLambda21_verts, card_erase_of_mem hv]; omega
  · have h3 := canLambda22_card hc; have ⟨hv, hw, _, hvw, _⟩ := (canLambda22_def Γ v w w' dir).mp hc
    apply Prod.Lex.left
    simp only [applyLambda22_verts, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hw⟩),
      card_erase_of_mem hv]; omega
  · have h4 := canKappa3_card hc; have ⟨hv, hw, _, _, hvw, _⟩ := (canKappa3_def Γ v w v' w').mp hc
    apply Prod.Lex.left
    simp only [applyKappa3_verts, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hw⟩),
      card_erase_of_mem hv]; omega
  · cases hexc with
    | delta1 hτ hne =>
      have hc : Γ.verts.card = 1 := by simpa [combType_n] using congr_arg CombType.n hτ
      have h1 : Γ ≠ delta1 := fun h ↦ hne (h ▸ delta1_verts)
      have h2 : Γ ≠ delta2 := fun h ↦ by
        have := congr_arg (fun G : WeakLabeledGraph ↦ G.verts.card) h; simp [hc] at this
      rw [show moveMeasure delta1 = (1, 0) by simp [moveMeasure_def],
        show moveMeasure Γ = (1, 1) by simp [moveMeasure_def, hc, h1, h2]]
      exact Prod.Lex.right _ (by omega)
    | delta3 hτ =>
      have hc : Γ.verts.card = 2 := by simpa [combType_n] using congr_arg CombType.n hτ
      apply Prod.Lex.left; simp [hc]
    | delta2 hτ h2 =>
      have hc : Γ.verts.card = 2 := by simpa [combType_n] using congr_arg CombType.n hτ
      have h1 : Γ ≠ delta1 := fun h ↦ by
        have := congr_arg (fun G : WeakLabeledGraph ↦ G.verts.card) h; simp [hc] at this
      rw [show moveMeasure delta2 = (2, 0) by simp [moveMeasure_def],
        show moveMeasure Γ = (2, 1) by simp [moveMeasure_def, hc, h1, h2]]
      exact Prod.Lex.right _ (by omega)

/-- The reverse of `MoveStep` is well-founded (every sequence of moves terminates). -/
theorem wellFounded_moveStep : WellFounded (fun Δ Γ ↦ MoveStep Γ Δ) :=
  Subrelation.wf (fun h ↦ moveMeasure_lt_of_moveStep h)
    (InvImage.wf moveMeasure (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))

/-- Every weakly labeled graph reduces in finitely many moves to a normal form. -/
theorem exists_normalForm (Γ : WeakLabeledGraph) :
    ∃ Δ, Relation.ReflTransGen MoveStep Γ Δ ∧ IsNormalForm Δ := by
  induction Γ using wellFounded_moveStep.induction with
  | h Γ ih =>
    by_cases hex : ∃ Δ, MoveStep Γ Δ
    · rcases hex with ⟨Δ, hstep⟩; rcases ih Δ hstep with ⟨Δ₀, hrtg, hnf⟩
      exact ⟨Δ₀, Relation.ReflTransGen.head hstep hrtg, hnf⟩
    · push Not at hex; exact ⟨Γ, Relation.ReflTransGen.refl, hex⟩

/-- Characterization of normal forms of `MoveStep` (Section 3.2): a weakly labeled graph admits no
move iff it equals `delta1`, equals `delta2`, or is a silhouette graph of size at least $3$. -/
theorem isNormalForm_iff_silhouette (Γ : WeakLabeledGraph) :
    IsNormalForm Γ ↔ Γ = delta1 ∨ Γ = delta2 ∨ (IsSilhouette Γ ∧ 3 ≤ Γ.verts.card) := by
  classical
  constructor
  · intro hnf
    have hpos : 1 ≤ Γ.verts.card := card_pos.mpr Γ.verts_nonempty
    by_cases hc1 : Γ.verts.card = 1
    · left
      have hτ : Γ.combType = ⟨1, 0, 0, 1, 1⟩ := by
        rw [← Γ.norm_combType, norm_eq_delta1_of_card_one Γ hc1, delta1_combType]
      have hv1 : Γ.verts = {1} := by
        by_contra hne; exact hnf delta1 (step_exc (ExceptionalMove.delta1 hτ hne))
      have hprop : Γ.IsProperlyLabeled := by rw [isProperlyLabeled_iff, hv1]; decide
      rw [← norm_eq_self_of_isProperlyLabeled hprop, norm_eq_delta1_of_card_one Γ hc1]
    · by_cases hc2 : Γ.verts.card = 2
      · right; left
        rcases combType_of_card_two Γ hc2 with hτ | hτ | hτ
        · by_contra hne; exact hnf delta2 (step_exc (ExceptionalMove.delta2 hτ hne))
        · exact absurd (step_exc (ExceptionalMove.delta3 hτ)) (hnf delta1)
        · exfalso; have hl3 : 0 < Γ.combType.l₃ := by rw [hτ]; decide
          rw [combType_l₃, card_pos] at hl3; rcases hl3 with ⟨v, hv⟩; rw [mem_filter] at hv
          rcases canLambda3_of_bLoop (by omega) hv.1 hv.2 with ⟨w, hc⟩; exact hnf _ (step_l3 hc)
      · right; right; have h3 : 3 ≤ Γ.verts.card := by omega
        have hl2 : Γ.combType.l₂ = 0 := by
          rw [combType_l₂, card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; rw [mem_filter] at hv
          rcases (aLoop_partition_lambda2 h3 hv.1 hv.2).1 with ⟨w, w', hc⟩ | ⟨w, w', dir, hc⟩
          exacts [hnf _ (step_l21 hc), hnf _ (step_l22 hc)]
        have hl3 : Γ.combType.l₃ = 0 := by
          rw [combType_l₃, card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; rw [mem_filter] at hv
          rcases canLambda3_of_bLoop (by omega) hv.1 hv.2 with ⟨w, hc⟩; exact hnf _ (step_l3 hc)
        have hk3 : Γ.combType.k₃ = 0 := by
          have h4 : 4 ≤ Γ.verts.card := by have := Γ.two_mul_k₂_add_l₂; omega
          rw [combType_k₃, card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; rw [mem_filter] at hv; rcases hv.2 with ⟨w, hne, hbv, hbw⟩
          rcases canKappa3_of_isolatedB h4 hl2 hv.1 (Γ.bEdge_mem hbv).2 hne.symm hbv hbw with
            ⟨v', w', hc⟩
          exact hnf _ (step_k3 hc)
        exact ⟨(isSilhouette_def Γ).mpr (Or.inr (Or.inr ⟨hk3, hl2, hl3⟩)), h3⟩
  · rintro (rfl | rfl | ⟨hsil, h3⟩) Δ hstep
    · rcases hstep with ⟨_, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ |
        ⟨_, _, _, _, hc, _⟩ | hexc
      · exact absurd (canLambda3_card hc) (by simp)
      · exact absurd (canLambda21_card hc) (by simp)
      · exact absurd (canLambda22_card hc) (by simp)
      · exact absurd (canKappa3_card hc) (by simp)
      · cases hexc with
        | delta1 _ hne => exact hne delta1_verts
        | delta3 hτ => rw [delta1_combType] at hτ; cases hτ
        | delta2 hτ _ => rw [delta1_combType] at hτ; cases hτ
    · rcases hstep with ⟨v, w, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ |
        ⟨_, _, _, _, hc, _⟩ | hexc
      · have ⟨hv, _, _, hbv, _⟩ := (canLambda3_def delta2 v w).mp hc
        simp only [delta2_verts, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp at hbv
      · exact absurd (canLambda21_card hc) (by simp)
      · exact absurd (canLambda22_card hc) (by simp)
      · exact absurd (canKappa3_card hc) (by simp)
      · cases hexc with
        | delta1 hτ _ => rw [delta2_combType] at hτ; cases hτ
        | delta3 hτ => rw [delta2_combType] at hτ; cases hτ
        | delta2 _ hne => exact hne rfl
    · have hz : Γ.combType.k₃ = 0 ∧ Γ.combType.l₂ = 0 ∧ Γ.combType.l₃ = 0 := by
        rw [isSilhouette_def] at hsil; rcases hsil with hτ | hτ | h
        · have := congr_arg CombType.n hτ; simp [combType_n] at this; omega
        · have := congr_arg CombType.n hτ; simp [combType_n] at this; omega
        · exact h
      rcases hstep with ⟨v, w, hc, _⟩ | ⟨v, w, w', hc, _⟩ | ⟨v, w, w', dir, hc, _⟩ |
        ⟨v, w, v', w', hc, _⟩ | hexc
      · have ⟨hv, _, _, hbv, _⟩ := (canLambda3_def Γ v w).mp hc; have := l₃_pos hv hbv; omega
      · have ⟨hv, _, _, _, _, _, hav, _⟩ := (canLambda21_def Γ v w w').mp hc
        have := l₂_pos hv hav; omega
      · have ⟨hv, _, _, _, _, _, hav, _⟩ := (canLambda22_def Γ v w w' dir).mp hc
        have := l₂_pos hv hav; omega
      · have ⟨hv, _, _, _, hvw, _, _, _, _, _, hbv, hbw, _⟩ := (canKappa3_def Γ v w v' w').mp hc
        have := k₃_pos hv hvw hbv hbw; omega
      · cases hexc with
        | delta1 hτ _ => have := congr_arg CombType.n hτ; simp [combType_n] at this; omega
        | delta3 hτ => have := congr_arg CombType.n hτ; simp [combType_n] at this; omega
        | delta2 hτ _ => have := congr_arg CombType.n hτ; simp [combType_n] at this; omega
/-! ### 2. Local Confluence Helpers -/

private lemma aEdge_inj {Γ : WeakLabeledGraph} {u₁ u₂ v : ℕ}
    (h₁ : Γ.aEdge u₁ = some v) (h₂ : Γ.aEdge u₂ = some v) : u₁ = u₂ :=
  Option.some.inj ((Γ.aEdge_symm h₁).symm.trans (Γ.aEdge_symm h₂))
private lemma aEdge_cross {Γ : WeakLabeledGraph} {a b c d : ℕ}
    (h1 : Γ.aEdge a = some b) (h2 : Γ.aEdge c = some d) (h : b = c) : a = d := by
  subst h; exact Option.some.inj ((Γ.aEdge_symm h1).symm.trans h2)
private lemma aEdge_ne_of_loop {Γ : WeakLabeledGraph} {a b v : ℕ}
    (hab : Γ.aEdge a = some b) (hne : a ≠ b) (hv : Γ.aEdge v = some v) : b ≠ v := fun h ↦
  hne ((aEdge_cross hab hv h).trans h.symm)
private lemma isoB_no_in {Γ : WeakLabeledGraph} {u v : ℕ}
    (huv : Γ.bEdge u = some v) (hv : Γ.bEdge v = none) (x : ℕ) : Γ.bEdge x ≠ some u := fun hx ↦ by
  have := Γ.bEdge_tri hx huv; rw [hv] at this; simp at this
private lemma isoB_out {Γ : WeakLabeledGraph} {v w x y : ℕ} {dir : Bool}
    (hb : if dir then Γ.bEdge v = some w ∧ Γ.bEdge w = none
      else Γ.bEdge w = some v ∧ Γ.bEdge v = none)
    (hx : x = v ∨ x = w) (hy : Γ.bEdge x = some y) : y = v ∨ y = w := by
  cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hb <;>
    rcases hx with rfl | rfl <;> simp_all
private lemma isoB_in {Γ : WeakLabeledGraph} {v w x y : ℕ} {dir : Bool}
    (hb : if dir then Γ.bEdge v = some w ∧ Γ.bEdge w = none
      else Γ.bEdge w = some v ∧ Γ.bEdge v = none)
    (hx : x = v ∨ x = w) (hy : Γ.bEdge y = some x) : y = v ∨ y = w := by
  cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hb <;> rcases hx with rfl | rfl
  exacts [Or.inr (Γ.bEdge_inj hy hb.1), absurd hy (isoB_no_in hb.1 hb.2 y),
    absurd hy (isoB_no_in hb.1 hb.2 y), Or.inl (Γ.bEdge_inj hy hb.1)]
private lemma isoB_eq_or_disj {Γ : WeakLabeledGraph} {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : Γ.bEdge s₁ = some t₁) (ht₁ : Γ.bEdge t₁ = none)
    (hs₂ : Γ.bEdge s₂ = some t₂) (ht₂ : Γ.bEdge t₂ = none) :
    (s₁ = s₂ ∧ t₁ = t₂) ∨ (s₁ ≠ s₂ ∧ s₁ ≠ t₂ ∧ t₁ ≠ s₂ ∧ t₁ ≠ t₂) := by
  by_cases hs : s₁ = s₂
  · subst hs; exact Or.inl ⟨rfl, Option.some.inj (hs₁.symm.trans hs₂)⟩
  · exact Or.inr ⟨hs, fun h ↦ by subst h; rw [ht₂] at hs₁; simp at hs₁,
      fun h ↦ by subst h; rw [ht₁] at hs₂; simp at hs₂, fun h ↦ hs (Γ.bEdge_inj hs₁ (h ▸ hs₂))⟩
private lemma tri_disj_isoB {Γ : WeakLabeledGraph} {v w w' s t : ℕ}
    (hbw : Γ.bEdge w = some v) (hbv : Γ.bEdge v = some w') (hbw' : Γ.bEdge w' = some w)
    (hs : Γ.bEdge s = some t) (ht : Γ.bEdge t = none) :
    s ≠ v ∧ s ≠ w ∧ s ≠ w' ∧ t ≠ v ∧ t ≠ w ∧ t ≠ w' :=
  ⟨fun h ↦ by subst h; rw [(Option.some.inj (hbv.symm.trans hs)).symm, hbw'] at ht; simp at ht,
   fun h ↦ by subst h; rw [(Option.some.inj (hbw.symm.trans hs)).symm, hbv] at ht; simp at ht,
   fun h ↦ by subst h; rw [(Option.some.inj (hbw'.symm.trans hs)).symm, hbw] at ht; simp at ht,
   fun h ↦ by subst h; rw [hbv] at ht; simp at ht, fun h ↦ by subst h; rw [hbw] at ht; simp at ht,
   fun h ↦ by subst h; rw [hbw'] at ht; simp at ht⟩
private lemma tri_eq_or_disj {Γ : WeakLabeledGraph} {v₁ w₁ w₁' v₂ w₂ w₂' : ℕ}
    (hbw₁ : Γ.bEdge w₁ = some v₁) (hbv₁ : Γ.bEdge v₁ = some w₁') (hbw₁' : Γ.bEdge w₁' = some w₁)
    (hbw₂ : Γ.bEdge w₂ = some v₂) (hbv₂ : Γ.bEdge v₂ = some w₂') (hbw₂' : Γ.bEdge w₂' = some w₂) :
    (v₂ = v₁ ∧ w₂ = w₁ ∧ w₂' = w₁') ∨ (v₂ = w₁' ∧ w₂ = v₁ ∧ w₂' = w₁) ∨
    (v₂ = w₁ ∧ w₂ = w₁' ∧ w₂' = v₁) ∨ (v₂ ≠ v₁ ∧ v₂ ≠ w₁ ∧ v₂ ≠ w₁' ∧ w₂ ≠ v₁ ∧ w₂ ≠ w₁ ∧
      w₂ ≠ w₁' ∧ w₂' ≠ v₁ ∧ w₂' ≠ w₁ ∧ w₂' ≠ w₁') := by
  by_cases h1 : v₂ = v₁
  · subst h1; have h2 : w₂' = w₁' := Option.some.inj (hbv₂.symm.trans hbv₁); subst h2
    exact Or.inl ⟨rfl, Option.some.inj (hbw₂'.symm.trans hbw₁'), rfl⟩
  · by_cases h2 : v₂ = w₁'
    · subst h2; have h3 : w₂' = w₁ := Option.some.inj (hbv₂.symm.trans hbw₁'); subst h3
      exact Or.inr (Or.inl ⟨rfl, Option.some.inj (hbw₂'.symm.trans hbw₁), rfl⟩)
    · by_cases h3 : v₂ = w₁
      · subst h3; have h4 : w₂' = v₁ := Option.some.inj (hbv₂.symm.trans hbw₁); subst h4
        exact Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj (hbw₂'.symm.trans hbv₁), rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h3, h2,
          fun h ↦ h2 (Option.some.inj ((h ▸ hbw₂).symm.trans hbv₁)),
          fun h ↦ h1 (Option.some.inj ((h ▸ hbw₂).symm.trans hbw₁)),
          fun h ↦ h3 (Option.some.inj ((h ▸ hbw₂).symm.trans hbw₁')),
          fun h ↦ h3 (Γ.bEdge_inj (h ▸ hbv₂) hbw₁), fun h ↦ h2 (Γ.bEdge_inj (h ▸ hbv₂) hbw₁'),
          fun h ↦ h1 (Γ.bEdge_inj (h ▸ hbv₂) hbv₁)⟩))

private lemma verts_eq_of_closed (Γ : WeakLabeledGraph) {S : Finset ℕ} {x₀ : ℕ}
    (hx₀ : x₀ ∈ S) (hsub : S ⊆ Γ.verts)
    (ha : ∀ x ∈ S, ∀ y, Γ.aEdge x = some y → y ∈ S)
    (hb : ∀ x ∈ S, ∀ y, Γ.bEdge x = some y → y ∈ S)
    (hbi : ∀ x ∈ S, ∀ y, Γ.bEdge y = some x → y ∈ S) : Γ.verts = S := by
  refine Subset.antisymm (fun y hy ↦ ?_) hsub
  have h := Γ.connected x₀ (hsub hx₀) y hy; clear hy
  induction h with
  | refl => exact hx₀
  | @tail c d _ hcd ih =>
    rw [natAdj_iff] at hcd; rcases hcd with h | h | h
    exacts [ha c ih d h, hb c ih d h, hbi c ih d h]

private lemma rtg_delta1_of_card_one (Γ : WeakLabeledGraph) (hc : Γ.verts.card = 1) :
    Relation.ReflTransGen MoveStep Γ delta1 := by
  have hτ : Γ.combType = ⟨1, 0, 0, 1, 1⟩ := by
    rw [← Γ.norm_combType, norm_eq_delta1_of_card_one Γ hc, delta1_combType]
  by_cases hv : Γ.verts = {1}
  · have hprop : Γ.IsProperlyLabeled := by rw [isProperlyLabeled_iff, hv]; decide
    rw [(norm_eq_self_of_isProperlyLabeled hprop).symm.trans (norm_eq_delta1_of_card_one Γ hc)]
  · exact Relation.ReflTransGen.single (step_exc (ExceptionalMove.delta1 hτ hv))

private lemma rtg_delta1_of_card_two_aLoop (Γ : WeakLabeledGraph) (hc : Γ.verts.card = 2)
    {u : ℕ} (hu : u ∈ Γ.verts) (hau : Γ.aEdge u = some u) :
    Relation.ReflTransGen MoveStep Γ delta1 := by
  have hl2 := l₂_pos hu hau
  rcases combType_of_card_two Γ hc with hτ | hτ | hτ
  · rw [hτ] at hl2; simp at hl2
  · exact Relation.ReflTransGen.single (step_exc (ExceptionalMove.delta3 hτ))
  · rw [hτ] at hl2; simp at hl2

private lemma rtg_delta2_of_card_two_noLoop (Γ : WeakLabeledGraph) (hc : Γ.verts.card = 2)
    {u : ℕ} (hu : u ∈ Γ.verts) (ha : Γ.aEdge u ≠ some u) (hb : Γ.bEdge u ≠ some u) :
    Relation.ReflTransGen MoveStep Γ delta2 := by
  have hτ : Γ.combType = ⟨2, 1, 1, 0, 0⟩ := by
    rcases combType_of_card_two Γ hc with h | h | h
    · exact h
    · exfalso; have hsub := eq_of_subset_of_card_le (filter_subset (fun x ↦ Γ.aEdge x = some x) _)
        (le_of_eq (by rw [← combType_l₂, h, hc] : Γ.verts.card = _))
      have hm : u ∈ Γ.verts.filter (fun x ↦ Γ.aEdge x = some x) := hsub.symm ▸ hu
      exact ha (mem_filter.mp hm).2
    · exfalso; have hsub := eq_of_subset_of_card_le (filter_subset (fun x ↦ Γ.bEdge x = some x) _)
        (le_of_eq (by rw [← combType_l₃, h, hc] : Γ.verts.card = _))
      have hm : u ∈ Γ.verts.filter (fun x ↦ Γ.bEdge x = some x) := hsub.symm ▸ hu
      exact hb (mem_filter.mp hm).2
  by_cases hEq : Γ = delta2
  · rw [hEq]
  · exact Relation.ReflTransGen.single (step_exc (ExceptionalMove.delta2 hτ hEq))

private lemma eq_of_exceptionalMove {Γ Δ₁ Δ₂ : WeakLabeledGraph}
    (h₁ : ExceptionalMove Γ Δ₁) (h₂ : MoveStep Γ Δ₂) : Δ₁ = Δ₂ := by
  have hc2 : Γ.verts.card ≤ 2 ∧ Γ.combType.l₃ ≤ (if Γ.verts.card = 1 then 1 else 0) := by
    cases h₁ with
    | delta1 hτ _ =>
      have : Γ.verts.card = 1 := by simpa [combType_n] using congr_arg CombType.n hτ
      simp [this, hτ]
    | delta3 hτ =>
      have : Γ.verts.card = 2 := by simpa [combType_n] using congr_arg CombType.n hτ
      simp [this, hτ]
    | delta2 hτ _ =>
      have : Γ.verts.card = 2 := by simpa [combType_n] using congr_arg CombType.n hτ
      simp [this, hτ]
  rcases h₂ with ⟨v, w, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, _, hc, _⟩ |
    ⟨_, _, _, _, hc, _⟩ | hexc₂
  · exfalso; have h2 := canLambda3_card hc; have ⟨hv, _, _, hbv, _⟩ := (canLambda3_def Γ v w).mp hc
    have := l₃_pos hv hbv; split_ifs at hc2 with h1 <;> omega
  · exfalso; have := canLambda21_card hc; omega
  · exfalso; have := canLambda22_card hc; omega
  · exfalso; have := canKappa3_card hc; omega
  · cases h₁ <;> cases hexc₂
    all_goals first | rfl | (rename_i h1 _ h2 _; rw [h1] at h2; cases h2) |
      (rename_i h1 _ h2; rw [h1] at h2; cases h2) | (rename_i h1 h2 _; rw [h1] at h2; cases h2)

private lemma join_steps {Δ₁ Δ₂ Γ₁ Γ₂ : WeakLabeledGraph}
    (h₁ : MoveStep Δ₁ Γ₁) (h₂ : MoveStep Δ₂ Γ₂) (heq : Γ₁ = Γ₂) :
    ∃ Δ, Relation.ReflTransGen MoveStep Δ₁ Δ ∧ Relation.ReflTransGen MoveStep Δ₂ Δ :=
  ⟨Γ₁, Relation.ReflTransGen.single h₁, heq ▸ Relation.ReflTransGen.single h₂⟩

/-! ### 3. Local Confluence for All Ten Move Pairs -/

private lemma conf_l3_l3 {Γ : WeakLabeledGraph} {v₁ w₁ v₂ w₂ : ℕ}
    (h₁ : CanLambda3 Γ v₁ w₁) (h₂ : CanLambda3 Γ v₂ w₂) :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda3 Γ v₁ w₁ h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyLambda3 Γ v₂ w₂ h₂) Δ := by
  have ⟨hv₁, hw₁, hne₁, hbv₁, hav₁⟩ := (canLambda3_def Γ v₁ w₁).mp h₁
  have ⟨hv₂, hw₂, hne₂, hbv₂, hav₂⟩ := (canLambda3_def Γ v₂ w₂).mp h₂
  by_cases hv : v₁ = v₂
  · subst hv; have hw : w₁ = w₂ := Option.some.inj (hav₁.symm.trans hav₂); subst hw
    exact ⟨_, .refl, .refl⟩
  · by_cases hvw : v₁ = w₂
    · subst hvw; have hw12 : v₂ = w₁ := aEdge_cross hav₂ hav₁ rfl; subst hw12
      have hV : Γ.verts = {v₁, v₂} := verts_eq_of_closed Γ (mem_insert_self v₁ _)
        (fun _ hx ↦ by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
          assumption)
        (fun _ hx _ hy ↦ by simp only [mem_insert, mem_singleton] at hx ⊢
                            rcases hx with rfl | rfl <;> simp_all)
        (fun _ hx _ hy ↦ by simp only [mem_insert, mem_singleton] at hx ⊢
                            rcases hx with rfl | rfl <;> simp_all)
        (fun _ hx _ hy ↦ by
          simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl
          exacts [Or.inl (Γ.bEdge_inj hy hbv₁), Or.inr (Γ.bEdge_inj hy hbv₂)])
      have hc : Γ.verts.card = 2 := by rw [hV, card_pair hv]
      exact ⟨delta1,
        rtg_delta1_of_card_one _ (by rw [applyLambda3_verts, card_erase_of_mem hv₁, hc]),
        rtg_delta1_of_card_one _ (by rw [applyLambda3_verts, card_erase_of_mem hv₂, hc])⟩
    · have hw1v2 : w₁ ≠ v₂ := fun h ↦ hvw (aEdge_cross hav₁ hav₂ h)
      have hw12 : w₁ ≠ w₂ := fun h ↦ hv (aEdge_inj hav₁ (h ▸ hav₂))
      have hc₁ : CanLambda3 (applyLambda3 Γ v₁ w₁ h₁) v₂ w₂ :=
        (canLambda3_def _ _ _).mpr ⟨mem_l3 hv₂ (Ne.symm hv), mem_l3 hw₂ (Ne.symm hvw), hne₂,
          by simp [Ne.symm hv, hbv₂], by simp [Ne.symm hv, hw1v2.symm, hav₂]⟩
      have hc₂ : CanLambda3 (applyLambda3 Γ v₂ w₂ h₂) v₁ w₁ :=
        (canLambda3_def _ _ _).mpr ⟨mem_l3 hv₁ hv, mem_l3 hw₁ hw1v2, hne₁,
          by simp [hv, hbv₁], by simp [hv, hvw, hav₁]⟩
      refine join_steps (step_l3 hc₁) (step_l3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
      · ext u; simp only [applyLambda3_verts, mem_erase]; tauto
      · funext u; simp only [applyLambda3_aEdge]; split_ifs <;> simp_all
      · funext u; simp only [applyLambda3_bEdge]; split_ifs <;> simp_all

private lemma conf_l3_l21 {Γ : WeakLabeledGraph} {v₁ w₁ v₂ w₂ w₂' : ℕ}
    (h₁ : CanLambda3 Γ v₁ w₁) (h₂ : CanLambda21 Γ v₂ w₂ w₂') :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda3 Γ v₁ w₁ h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyLambda21 Γ v₂ w₂ w₂' h₂) Δ := by
  have ⟨hv₁, hw₁, hne₁, hbv₁, hav₁⟩ := (canLambda3_def Γ v₁ w₁).mp h₁
  have ⟨hv₂, hw₂, hw₂', hvw₂, hww₂', hw₂'v, hav₂, hbw₂, hbv₂, hbw₂'⟩ :=
    (canLambda21_def Γ v₂ w₂ w₂').mp h₂
  have hv₁v₂ : v₁ ≠ v₂ := fun h ↦ by subst h; exact hw₂'v (Option.some.inj (hbv₂.symm.trans hbv₁))
  have hv₁w₂ : v₁ ≠ w₂ := fun h ↦ by subst h; exact hvw₂ (Option.some.inj (hbw₂.symm.trans hbv₁))
  have hv₁w₂' : v₁ ≠ w₂' := fun h ↦ by
    subst h; exact hww₂' (Option.some.inj (hbw₂'.symm.trans hbv₁))
  have hw₁v₂ : w₁ ≠ v₂ := aEdge_ne_of_loop hav₁ hne₁ hav₂
  have hc₁ : CanLambda21 (applyLambda3 Γ v₁ w₁ h₁) v₂ w₂ w₂' :=
    (canLambda21_def _ _ _ _).mpr ⟨mem_l3 hv₂ hv₁v₂.symm, mem_l3 hw₂ hv₁w₂.symm,
      mem_l3 hw₂' hv₁w₂'.symm, hvw₂, hww₂', hw₂'v, by simp [hv₁v₂.symm, hw₁v₂.symm, hav₂],
      by simp [hv₁w₂.symm, hbw₂], by simp [hv₁v₂.symm, hbv₂], by simp [hv₁w₂'.symm, hbw₂']⟩
  have hc₂ : CanLambda3 (applyLambda21 Γ v₂ w₂ w₂' h₂) v₁ w₁ :=
    (canLambda3_def _ _ _).mpr ⟨mem_l21 hv₁ hv₁v₂, mem_l21 hw₁ hw₁v₂, hne₁,
      by simp [hv₁v₂, hv₁w₂, hbv₁], by simp [hv₁v₂, hav₁]⟩
  refine join_steps (step_l21 hc₁) (step_l3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
  · ext u; simp only [applyLambda3_verts, applyLambda21_verts, mem_erase]; tauto
  · funext u; simp only [applyLambda3_aEdge, applyLambda21_aEdge]; split_ifs <;> simp_all
  · funext u; simp only [applyLambda3_bEdge, applyLambda21_bEdge]; split_ifs <;> simp_all

private lemma conf_l3_l22 {Γ : WeakLabeledGraph} {v₁ w₁ v₂ w₂ w₂' : ℕ} {dir : Bool}
    (h₁ : CanLambda3 Γ v₁ w₁) (h₂ : CanLambda22 Γ v₂ w₂ w₂' dir) :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda3 Γ v₁ w₁ h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyLambda22 Γ v₂ w₂ w₂' dir h₂) Δ := by
  have ⟨hv₁, hw₁, hne₁, hbv₁, hav₁⟩ := (canLambda3_def Γ v₁ w₁).mp h₁
  have ⟨hv₂, hw₂, hw₂', hvw₂, hww₂', hw₂'v, hav₂, haw₂, hbdir⟩ :=
    (canLambda22_def Γ v₂ w₂ w₂' dir).mp h₂
  have hv₁v₂ : v₁ ≠ v₂ := fun h ↦ by
    subst h; cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hbdir
    · rw [hbdir.2] at hbv₁; simp at hbv₁
    · exact hvw₂ (Option.some.inj (hbv₁.symm.trans hbdir.1))
  have hv₁w₂ : v₁ ≠ w₂ := fun h ↦ by
    subst h; cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hbdir
    · exact hvw₂.symm (Option.some.inj (hbv₁.symm.trans hbdir.1))
    · rw [hbdir.2] at hbv₁; simp at hbv₁
  have hw₁v₂ : w₁ ≠ v₂ := aEdge_ne_of_loop hav₁ hne₁ hav₂
  by_cases hdeg : v₁ = w₂'
  · subst hdeg; have hw₁w₂ : w₂ = w₁ := aEdge_cross haw₂ hav₁ rfl; subst hw₁w₂
    have hV : Γ.verts = {v₂, w₂, v₁} := verts_eq_of_closed Γ (mem_insert_self v₂ _)
      (fun _ hx ↦ by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (fun _ hx _ hy ↦ by
        simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp_all)
      (fun _ hx _ hy ↦ by
        simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl
        · rcases isoB_out hbdir (Or.inl rfl) hy with rfl | rfl <;> simp
        · rcases isoB_out hbdir (Or.inr rfl) hy with rfl | rfl <;> simp
        · simp_all)
      (fun _ hx _ hy ↦ by
        simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl
        · rcases isoB_in hbdir (Or.inl rfl) hy with rfl | rfl <;> simp
        · rcases isoB_in hbdir (Or.inr rfl) hy with rfl | rfl <;> simp
        · exact Or.inr (Or.inr (Γ.bEdge_inj hy hbv₁)))
    have hc : Γ.verts.card = 3 := by
      rw [hV, card_insert_of_notMem (by simp [hvw₂, hv₁v₂.symm]), card_pair hv₁w₂.symm]
    exact ⟨delta1,
      rtg_delta1_of_card_two_aLoop _ (by rw [applyLambda3_verts, card_erase_of_mem hv₁, hc])
        (mem_l3 hv₂ hv₁v₂.symm) (by simp [hv₁v₂.symm, hvw₂, hav₂]),
      rtg_delta1_of_card_one _ (by
        rw [applyLambda22_verts, card_erase_of_mem (mem_erase.mpr ⟨hvw₂.symm, hw₂⟩),
          card_erase_of_mem hv₂, hc])⟩
  · have hw₁w₂ : w₁ ≠ w₂ := fun h ↦ hdeg (aEdge_cross hav₁ haw₂ h)
    have hw₁w₂' : w₁ ≠ w₂' := fun h ↦ hv₁w₂ (aEdge_inj hav₁ (h ▸ haw₂))
    have hc₁ : CanLambda22 (applyLambda3 Γ v₁ w₁ h₁) v₂ w₂ w₂' dir :=
      (canLambda22_def _ _ _ _ _).mpr ⟨mem_l3 hv₂ hv₁v₂.symm, mem_l3 hw₂ hv₁w₂.symm,
        mem_l3 hw₂' (Ne.symm hdeg), hvw₂, hww₂', hw₂'v,
        by simp [hv₁v₂.symm, hw₁v₂.symm, hav₂], by simp [hv₁w₂.symm, hw₁w₂.symm, haw₂],
        by cases dir <;> simp_all [hv₁v₂.symm, hv₁w₂.symm]⟩
    have hc₂ : CanLambda3 (applyLambda22 Γ v₂ w₂ w₂' dir h₂) v₁ w₁ :=
      (canLambda3_def _ _ _).mpr ⟨mem_l22 hv₁ hv₁v₂ hv₁w₂, mem_l22 hw₁ hw₁v₂ hw₁w₂, hne₁,
        by simp [hv₁v₂, hv₁w₂, hbv₁], by simp [hv₁v₂, hv₁w₂, hdeg, hav₁]⟩
    refine join_steps (step_l22 hc₁) (step_l3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
    · ext u; simp only [applyLambda3_verts, applyLambda22_verts, mem_erase]; tauto
    · funext u; simp only [applyLambda3_aEdge, applyLambda22_aEdge]; split_ifs <;> simp_all
    · funext u; simp only [applyLambda3_bEdge, applyLambda22_bEdge]; split_ifs <;> simp_all

private lemma conf_l3_k3 {Γ : WeakLabeledGraph} {v₁ w₁ x y x' y' : ℕ}
    (h₁ : CanLambda3 Γ v₁ w₁) (h₂ : CanKappa3 Γ x y x' y') :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda3 Γ v₁ w₁ h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyKappa3 Γ x y x' y' h₂) Δ := by
  have ⟨hv₁, hw₁, hne₁, hbv₁, hav₁⟩ := (canLambda3_def Γ v₁ w₁).mp h₁
  have ⟨hx, hy, hx', hy', hxy, hxx', hxy', hyx', hyy', hx'y', hbx, hby, hax, hay⟩ :=
    (canKappa3_def Γ x y x' y').mp h₂
  have hv₁x : v₁ ≠ x := fun h ↦ by subst h; exact hxy (Option.some.inj (hbv₁.symm.trans hbx))
  have hv₁y : v₁ ≠ y := fun h ↦ by subst h; rw [hby] at hbv₁; simp at hbv₁
  by_cases hv₁x' : v₁ = x'
  · subst hv₁x'; have hw₁x : x = w₁ := aEdge_cross hax hav₁ rfl; subst hw₁x
    have hc₁ : CanLambda22 (applyLambda3 Γ v₁ x h₁) x y y' true :=
      (canLambda22_def _ _ _ _ _).mpr ⟨mem_l3 hx hne₁.symm, mem_l3 hy hv₁y.symm,
        mem_l3 hy' hx'y'.symm, hxy, hyy', hxy'.symm, by simp [hne₁.symm],
        by simp [hv₁y.symm, hxy.symm, hay], by simp [hne₁.symm, hv₁y.symm, hbx, hby]⟩
    have hc₂ : CanLambda3 (applyKappa3 Γ x y v₁ y' h₂) v₁ y' :=
      (canLambda3_def _ _ _).mpr ⟨mem_k3 hv₁ hne₁ hv₁y, mem_k3 hy' hxy'.symm hyy'.symm, hx'y',
        by simp [hne₁, hv₁y, hbv₁], by simp [hne₁, hv₁y]⟩
    refine join_steps (step_l22 hc₁) (step_l3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
    · ext u; simp only [applyLambda3_verts, applyLambda22_verts, applyKappa3_verts, mem_erase]
      tauto
    · funext u; simp only [applyLambda3_aEdge, applyLambda22_aEdge, applyKappa3_aEdge]
      split_ifs <;> simp_all; omega
    · funext u; simp only [applyLambda3_bEdge, applyLambda22_bEdge, applyKappa3_bEdge]
      split_ifs <;> simp_all
  · by_cases hv₁y' : v₁ = y'
    · subst hv₁y'; have hw₁y : y = w₁ := aEdge_cross hay hav₁ rfl; subst hw₁y
      have hc₁ : CanLambda22 (applyLambda3 Γ v₁ y h₁) y x x' false :=
        (canLambda22_def _ _ _ _ _).mpr ⟨mem_l3 hy hne₁.symm, mem_l3 hx hv₁x.symm,
          mem_l3 hx' hx'y', hxy.symm, hxx', hyx'.symm, by simp [hne₁.symm],
          by simp [hv₁x.symm, hxy, hax], by simp [hne₁.symm, hv₁x.symm, hbx, hby]⟩
      have hc₂ : CanLambda3 (applyKappa3 Γ x y x' v₁ h₂) v₁ x' :=
        (canLambda3_def _ _ _).mpr ⟨mem_k3 hv₁ hv₁x hne₁, mem_k3 hx' hxx'.symm hyx'.symm,
          hx'y'.symm, by simp [hne₁, hv₁x, hbv₁], by simp [hne₁, hv₁x, hx'y'.symm]⟩
      refine join_steps (step_l22 hc₁) (step_l3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
      · ext u; simp only [applyLambda3_verts, applyLambda22_verts, applyKappa3_verts, mem_erase]
        tauto
      · funext u; simp only [applyLambda3_aEdge, applyLambda22_aEdge, applyKappa3_aEdge]
        split_ifs <;> simp_all; omega
      · funext u; simp only [applyLambda3_bEdge, applyLambda22_bEdge, applyKappa3_bEdge]
        split_ifs <;> simp_all
    · have hw₁x : w₁ ≠ x := fun h ↦ hv₁x' (aEdge_cross hav₁ hax h)
      have hw₁y : w₁ ≠ y := fun h ↦ hv₁y' (aEdge_cross hav₁ hay h)
      have hw₁x' : w₁ ≠ x' := fun h ↦ hv₁x (aEdge_inj hav₁ (h ▸ hax))
      have hw₁y' : w₁ ≠ y' := fun h ↦ hv₁y (aEdge_inj hav₁ (h ▸ hay))
      have hc₁ : CanKappa3 (applyLambda3 Γ v₁ w₁ h₁) x y x' y' :=
        (canKappa3_def _ _ _ _ _).mpr ⟨mem_l3 hx hv₁x.symm, mem_l3 hy hv₁y.symm,
          mem_l3 hx' (Ne.symm hv₁x'), mem_l3 hy' (Ne.symm hv₁y'),
          hxy, hxx', hxy', hyx', hyy', hx'y', by simp [hv₁x.symm, hbx], by simp [hv₁y.symm, hby],
          by simp [hv₁x.symm, hw₁x.symm, hax], by simp [hv₁y.symm, hw₁y.symm, hay]⟩
      have hc₂ : CanLambda3 (applyKappa3 Γ x y x' y' h₂) v₁ w₁ :=
        (canLambda3_def _ _ _).mpr ⟨mem_k3 hv₁ hv₁x hv₁y, mem_k3 hw₁ hw₁x hw₁y, hne₁,
          by simp [hv₁x, hv₁y, hbv₁], by simp [hv₁x, hv₁y, hv₁x', hv₁y', hav₁]⟩
      refine join_steps (step_k3 hc₁) (step_l3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
      · ext u; simp only [applyLambda3_verts, applyKappa3_verts, mem_erase]; tauto
      · funext u; simp only [applyLambda3_aEdge, applyKappa3_aEdge]; split_ifs <;> simp_all
      · funext u; simp only [applyLambda3_bEdge, applyKappa3_bEdge]; split_ifs <;> simp_all

private lemma conf_l21_l21_sameTri {Γ : WeakLabeledGraph} {v₁ v₂ w : ℕ}
    (h₁ : CanLambda21 Γ v₁ w v₂) (h₂ : CanLambda21 Γ v₂ v₁ w) :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda21 Γ v₁ w v₂ h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyLambda21 Γ v₂ v₁ w h₂) Δ := by
  have ⟨hv₁, hw, hv₂, hv₁w, hwv₂, hv₂v₁, hav₁, hbw, hbv₁, hbv₂⟩ := (canLambda21_def Γ v₁ w v₂).mp h₁
  have ⟨_, _, _, _, _, _, hav₂, _, _, _⟩ := (canLambda21_def Γ v₂ v₁ w).mp h₂
  rcases Option.isSome_iff_exists.mp (Γ.hasA w hw) with ⟨u, haw⟩
  have hu : u ∈ Γ.verts := (Γ.aEdge_mem haw).2
  have huv₁ : u ≠ v₁ := fun h ↦ hv₁w.symm (aEdge_cross haw hav₁ h)
  have huv₂ : u ≠ v₂ := fun h ↦ hwv₂ (aEdge_cross haw hav₂ h)
  by_cases huw : u = w
  · subst huw
    have hV : Γ.verts = {v₁, v₂, u} := verts_eq_of_closed Γ (mem_insert_self v₁ _)
      (fun _ hx ↦ by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (fun _ hx _ hy ↦ by
        simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp_all)
      (fun _ hx _ hy ↦ by
        simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp_all)
      (fun _ hx _ hy ↦ by
        simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl
        exacts [Or.inr (Or.inr (Γ.bEdge_inj hy hbw)), Or.inl (Γ.bEdge_inj hy hbv₁),
          Or.inr (Or.inl (Γ.bEdge_inj hy hbv₂))])
    have hc : Γ.verts.card = 3 := by
      rw [hV, card_insert_of_notMem (by simp [hv₂v₁.symm, hv₁w]), card_pair hwv₂.symm]
    exact ⟨delta1,
      rtg_delta1_of_card_two_aLoop _ (by rw [applyLambda21_verts, card_erase_of_mem hv₁, hc])
        (mem_l21 hv₂ hv₂v₁) (by simp [hv₂v₁, hav₂]),
      rtg_delta1_of_card_two_aLoop _ (by rw [applyLambda21_verts, card_erase_of_mem hv₂, hc])
        (mem_l21 hv₁ hv₂v₁.symm) (by simp [hv₂v₁.symm, hav₁])⟩
  · have hc₁ : CanLambda22 (applyLambda21 Γ v₁ w v₂ h₁) v₂ w u true :=
      (canLambda22_def _ _ _ _ _).mpr ⟨mem_l21 hv₂ hv₂v₁, mem_l21 hw hv₁w.symm, mem_l21 hu huv₁,
        hwv₂.symm, Ne.symm huw, huv₂, by simp [hv₂v₁, hav₂], by simp [hv₁w.symm, haw],
        by simp [hv₂v₁, hwv₂.symm, hbv₂]⟩
    have hc₂ : CanLambda22 (applyLambda21 Γ v₂ v₁ w h₂) v₁ w u false :=
      (canLambda22_def _ _ _ _ _).mpr ⟨mem_l21 hv₁ hv₂v₁.symm, mem_l21 hw hwv₂, mem_l21 hu huv₂,
        hv₁w, Ne.symm huw, huv₁, by simp [hv₂v₁.symm, hav₁], by simp [hwv₂, haw],
        by simp [hwv₂, hv₁w.symm, hbw]⟩
    refine join_steps (step_l22 hc₁) (step_l22 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
    · ext z; simp only [applyLambda21_verts, applyLambda22_verts, mem_erase]; tauto
    · funext z; simp only [applyLambda21_aEdge, applyLambda22_aEdge]; split_ifs <;> simp_all
    · funext z; simp only [applyLambda21_bEdge, applyLambda22_bEdge]; split_ifs <;> simp_all

private lemma conf_l21_l21 {Γ : WeakLabeledGraph} {v₁ w₁ w₁' v₂ w₂ w₂' : ℕ}
    (h₁ : CanLambda21 Γ v₁ w₁ w₁') (h₂ : CanLambda21 Γ v₂ w₂ w₂') :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda21 Γ v₁ w₁ w₁' h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyLambda21 Γ v₂ w₂ w₂' h₂) Δ := by
  have ⟨hv₁, hw₁, hw₁', hvw₁, hww₁', hw₁'v, hav₁, hbw₁, hbv₁, hbw₁'⟩ :=
    (canLambda21_def Γ v₁ w₁ w₁').mp h₁
  have ⟨hv₂, hw₂, hw₂', hvw₂, hww₂', hw₂'v, hav₂, hbw₂, hbv₂, hbw₂'⟩ :=
    (canLambda21_def Γ v₂ w₂ w₂').mp h₂
  rcases tri_eq_or_disj hbw₁ hbv₁ hbw₁' hbw₂ hbv₂ hbw₂' with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨hv21, hv2w1, hv2w1', hw21, hw2w1, hw2w1', hw2'1, hw2'w1, hw2'w1'⟩
  · exact ⟨_, .refl, .refl⟩
  · exact conf_l21_l21_sameTri h₁ h₂
  · rcases conf_l21_l21_sameTri h₂ h₁ with ⟨Δ, hA, hB⟩; exact ⟨Δ, hB, hA⟩
  · have hc₁ : CanLambda21 (applyLambda21 Γ v₁ w₁ w₁' h₁) v₂ w₂ w₂' :=
      (canLambda21_def _ _ _ _).mpr ⟨mem_l21 hv₂ hv21, mem_l21 hw₂ hw21, mem_l21 hw₂' hw2'1,
        hvw₂, hww₂', hw₂'v, by simp [hv21, hav₂], by simp [hw21, hw2w1, hbw₂],
        by simp [hv21, hv2w1, hbv₂], by simp [hw2'1, hw2'w1, hbw₂']⟩
    have hc₂ : CanLambda21 (applyLambda21 Γ v₂ w₂ w₂' h₂) v₁ w₁ w₁' :=
      (canLambda21_def _ _ _ _).mpr ⟨mem_l21 hv₁ hv21.symm, mem_l21 hw₁ hv2w1.symm,
        mem_l21 hw₁' hv2w1'.symm, hvw₁, hww₁', hw₁'v, by simp [hv21.symm, hav₁],
        by simp [hv2w1.symm, hw2w1.symm, hbw₁], by simp [hv21.symm, hw21.symm, hbv₁],
        by simp [hv2w1'.symm, hw2w1'.symm, hbw₁']⟩
    refine join_steps (step_l21 hc₁) (step_l21 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
    · ext u; simp only [applyLambda21_verts, mem_erase]; tauto
    · funext u; simp only [applyLambda21_aEdge]; split_ifs <;> simp_all
    · funext u; simp only [applyLambda21_bEdge]; split_ifs <;> simp_all

private lemma conf_l21_l22 {Γ : WeakLabeledGraph} {v₁ w₁ w₁' v₂ w₂ w₂' : ℕ} {dir : Bool}
    (h₁ : CanLambda21 Γ v₁ w₁ w₁') (h₂ : CanLambda22 Γ v₂ w₂ w₂' dir) :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda21 Γ v₁ w₁ w₁' h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyLambda22 Γ v₂ w₂ w₂' dir h₂) Δ := by
  have ⟨hv₁, hw₁, hw₁', hvw₁, hww₁', hw₁'v, hav₁, hbw₁, hbv₁, hbw₁'⟩ :=
    (canLambda21_def Γ v₁ w₁ w₁').mp h₁
  have ⟨hv₂, hw₂, hw₂', hvw₂, hww₂', hw₂'v, hav₂, haw₂, hbdir⟩ :=
    (canLambda22_def Γ v₂ w₂ w₂' dir).mp h₂
  have hdisj : v₂ ≠ v₁ ∧ v₂ ≠ w₁ ∧ v₂ ≠ w₁' ∧ w₂ ≠ v₁ ∧ w₂ ≠ w₁ ∧ w₂ ≠ w₁' := by
    cases dir with
    | true => simp only [↓reduceIte] at hbdir; exact tri_disj_isoB hbw₁ hbv₁ hbw₁' hbdir.1 hbdir.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbdir
      have h := tri_disj_isoB hbw₁ hbv₁ hbw₁' hbdir.1 hbdir.2; tauto
  rcases hdisj with ⟨hv21, hv2w1, hv2w1', hw21, hw2w1, hw2w1'⟩
  have hw2'v1 : w₂' ≠ v₁ := aEdge_ne_of_loop haw₂ hww₂' hav₁
  have hc₁ : CanLambda22 (applyLambda21 Γ v₁ w₁ w₁' h₁) v₂ w₂ w₂' dir :=
    (canLambda22_def _ _ _ _ _).mpr ⟨mem_l21 hv₂ hv21, mem_l21 hw₂ hw21, mem_l21 hw₂' hw2'v1,
      hvw₂, hww₂', hw₂'v, by simp [hv21, hav₂], by simp [hw21, haw₂], by cases dir <;> simp_all⟩
  have hc₂ : CanLambda21 (applyLambda22 Γ v₂ w₂ w₂' dir h₂) v₁ w₁ w₁' :=
    (canLambda21_def _ _ _ _).mpr ⟨mem_l22 hv₁ hv21.symm hw21.symm,
      mem_l22 hw₁ hv2w1.symm hw2w1.symm, mem_l22 hw₁' hv2w1'.symm hw2w1'.symm, hvw₁, hww₁', hw₁'v,
      by simp [hv21.symm, hw21.symm, hw2'v1.symm, hav₁], by simp [hv2w1.symm, hw2w1.symm, hbw₁],
      by simp [hv21.symm, hw21.symm, hbv₁], by simp [hv2w1'.symm, hw2w1'.symm, hbw₁']⟩
  refine join_steps (step_l22 hc₁) (step_l21 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
  · ext u; simp only [applyLambda21_verts, applyLambda22_verts, mem_erase]; tauto
  · funext u; simp only [applyLambda21_aEdge, applyLambda22_aEdge]; split_ifs <;> simp_all
  · funext u; simp only [applyLambda21_bEdge, applyLambda22_bEdge]; split_ifs <;> simp_all

private lemma conf_l21_k3 {Γ : WeakLabeledGraph} {v₁ w₁ w₁' x y x' y' : ℕ}
    (h₁ : CanLambda21 Γ v₁ w₁ w₁') (h₂ : CanKappa3 Γ x y x' y') :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda21 Γ v₁ w₁ w₁' h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyKappa3 Γ x y x' y' h₂) Δ := by
  have ⟨hv₁, hw₁, hw₁', hvw₁, hww₁', hw₁'v, hav₁, hbw₁, hbv₁, hbw₁'⟩ :=
    (canLambda21_def Γ v₁ w₁ w₁').mp h₁
  have ⟨hx, hy, hx', hy', hxy, hxx', hxy', hyx', hyy', hx'y', hbx, hby, hax, hay⟩ :=
    (canKappa3_def Γ x y x' y').mp h₂
  rcases tri_disj_isoB hbw₁ hbv₁ hbw₁' hbx hby with ⟨hxv1, hxw1, hxw1', hyv1, hyw1, hyw1'⟩
  have hx'v1 : x' ≠ v₁ := aEdge_ne_of_loop hax hxx' hav₁
  have hy'v1 : y' ≠ v₁ := aEdge_ne_of_loop hay hyy' hav₁
  have hc₁ : CanKappa3 (applyLambda21 Γ v₁ w₁ w₁' h₁) x y x' y' :=
    (canKappa3_def _ _ _ _ _).mpr ⟨mem_l21 hx hxv1, mem_l21 hy hyv1, mem_l21 hx' hx'v1,
      mem_l21 hy' hy'v1, hxy, hxx', hxy', hyx', hyy', hx'y', by simp [hxv1, hxw1, hbx],
      by simp [hyv1, hyw1, hby], by simp [hxv1, hax], by simp [hyv1, hay]⟩
  have hc₂ : CanLambda21 (applyKappa3 Γ x y x' y' h₂) v₁ w₁ w₁' :=
    (canLambda21_def _ _ _ _).mpr ⟨mem_k3 hv₁ hxv1.symm hyv1.symm, mem_k3 hw₁ hxw1.symm hyw1.symm,
      mem_k3 hw₁' hxw1'.symm hyw1'.symm, hvw₁, hww₁', hw₁'v,
      by simp [hxv1.symm, hyv1.symm, hx'v1.symm, hy'v1.symm, hav₁],
      by simp [hxw1.symm, hyw1.symm, hbw₁], by simp [hxv1.symm, hyv1.symm, hbv₁],
      by simp [hxw1'.symm, hyw1'.symm, hbw₁']⟩
  refine join_steps (step_k3 hc₁) (step_l21 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
  · ext u; simp only [applyLambda21_verts, applyKappa3_verts, mem_erase]; tauto
  · funext u; simp only [applyLambda21_aEdge, applyKappa3_aEdge]; split_ifs <;> simp_all
  · funext u; simp only [applyLambda21_bEdge, applyKappa3_bEdge]; split_ifs <;> simp_all

private lemma conf_l22_l22 {Γ : WeakLabeledGraph} {v₁ w₁ w₁' v₂ w₂ w₂' : ℕ} {dir₁ dir₂ : Bool}
    (h₁ : CanLambda22 Γ v₁ w₁ w₁' dir₁) (h₂ : CanLambda22 Γ v₂ w₂ w₂' dir₂) :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda22 Γ v₁ w₁ w₁' dir₁ h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyLambda22 Γ v₂ w₂ w₂' dir₂ h₂) Δ := by
  have ⟨hv₁, hw₁, hw₁', hvw₁, hww₁', hw₁'v, hav₁, haw₁, hbdir₁⟩ :=
    (canLambda22_def Γ v₁ w₁ w₁' dir₁).mp h₁
  have ⟨hv₂, hw₂, hw₂', hvw₂, hww₂', hw₂'v, hav₂, haw₂, hbdir₂⟩ :=
    (canLambda22_def Γ v₂ w₂ w₂' dir₂).mp h₂
  have hpair : (v₁ = v₂ ∧ w₁ = w₂ ∧ w₁' = w₂' ∧ dir₁ = dir₂) ∨
      (v₁ ≠ v₂ ∧ v₁ ≠ w₂ ∧ w₁ ≠ v₂ ∧ w₁ ≠ w₂) := by
    cases dir₁ <;> cases dir₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hbdir₁ hbdir₂
    · rcases isoB_eq_or_disj hbdir₁.1 hbdir₁.2 hbdir₂.1 hbdir₂.2 with ⟨rfl, rfl⟩ | h
      · exact Or.inl ⟨rfl, rfl, Option.some.inj (haw₁.symm.trans haw₂), rfl⟩
      · exact Or.inr ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩
    · rcases isoB_eq_or_disj hbdir₁.1 hbdir₁.2 hbdir₂.1 hbdir₂.2 with ⟨rfl, rfl⟩ | h
      · exact absurd (Option.some.inj (haw₁.symm.trans hav₂)) hww₁'.symm
      · exact Or.inr ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    · rcases isoB_eq_or_disj hbdir₁.1 hbdir₁.2 hbdir₂.1 hbdir₂.2 with ⟨rfl, rfl⟩ | h
      · exact absurd (Option.some.inj (hav₁.symm.trans haw₂)) hww₂'
      · exact Or.inr ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    · rcases isoB_eq_or_disj hbdir₁.1 hbdir₁.2 hbdir₂.1 hbdir₂.2 with ⟨rfl, rfl⟩ | h
      · exact Or.inl ⟨rfl, rfl, Option.some.inj (haw₁.symm.trans haw₂), rfl⟩
      · exact Or.inr h
  rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hv12, hv1w2, hw1v2, hw1w2⟩
  · exact ⟨_, .refl, .refl⟩
  · have hw₁'v₂ : w₁' ≠ v₂ := aEdge_ne_of_loop haw₁ hww₁' hav₂
    have hw₂'v₁ : w₂' ≠ v₁ := aEdge_ne_of_loop haw₂ hww₂' hav₁
    by_cases hdeg : w₁' = w₂
    · subst hdeg; have hw₂'w₁ : w₁ = w₂' := aEdge_cross haw₁ haw₂ rfl; subst hw₂'w₁
      have hV : Γ.verts = {v₁, w₁, w₁', v₂} := verts_eq_of_closed Γ (mem_insert_self v₁ _)
        (fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        (fun x hx y hy ↦ by
          simp only [mem_insert, mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl <;> simp_all)
        (fun x hx y hy ↦ by
          simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl
          · rcases isoB_out hbdir₁ (Or.inl rfl) hy with rfl | rfl <;> simp
          · rcases isoB_out hbdir₁ (Or.inr rfl) hy with rfl | rfl <;> simp
          · rcases isoB_out hbdir₂ (Or.inr rfl) hy with rfl | rfl <;> simp
          · rcases isoB_out hbdir₂ (Or.inl rfl) hy with rfl | rfl <;> simp)
        (fun x hx y hy ↦ by
          simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl
          · rcases isoB_in hbdir₁ (Or.inl rfl) hy with rfl | rfl <;> simp
          · rcases isoB_in hbdir₁ (Or.inr rfl) hy with rfl | rfl <;> simp
          · rcases isoB_in hbdir₂ (Or.inr rfl) hy with rfl | rfl <;> simp
          · rcases isoB_in hbdir₂ (Or.inl rfl) hy with rfl | rfl <;> simp)
      have hc : Γ.verts.card = 4 := by
        rw [hV, card_insert_of_notMem (by simp [hvw₁, hv1w2, hv12]),
          card_insert_of_notMem (by simp [hw1w2, hw1v2]), card_pair hvw₂.symm]
      exact ⟨delta1,
        rtg_delta1_of_card_two_aLoop _ (by rw [applyLambda22_verts,
            card_erase_of_mem (mem_erase.mpr ⟨hvw₁.symm, hw₁⟩), card_erase_of_mem hv₁, hc])
          (mem_l22 hv₂ hv12.symm hw1v2.symm) (by simp [hv12.symm, hw1v2.symm, hvw₂, hav₂]),
        rtg_delta1_of_card_two_aLoop _ (by rw [applyLambda22_verts,
            card_erase_of_mem (mem_erase.mpr ⟨hvw₂.symm, hw₂⟩), card_erase_of_mem hv₂, hc])
          (mem_l22 hv₁ hv12 hv1w2) (by simp [hv12, hv1w2, hvw₁, hav₁])⟩
    · have hw₂'w₁ : w₂' ≠ w₁ := fun h ↦ hdeg (aEdge_cross haw₂ haw₁ h).symm
      have hw₁'w₂' : w₁' ≠ w₂' := fun h ↦ hw1w2 (aEdge_inj haw₁ (h ▸ haw₂))
      have hc₁ : CanLambda22 (applyLambda22 Γ v₁ w₁ w₁' dir₁ h₁) v₂ w₂ w₂' dir₂ :=
        (canLambda22_def _ _ _ _ _).mpr ⟨mem_l22 hv₂ hv12.symm hw1v2.symm,
          mem_l22 hw₂ hv1w2.symm hw1w2.symm, mem_l22 hw₂' hw₂'v₁ hw₂'w₁, hvw₂, hww₂', hw₂'v,
          by simp [hv12.symm, hw1v2.symm, hw₁'v₂.symm, hav₂],
          by simp [hv1w2.symm, hw1w2.symm, Ne.symm hdeg, haw₂],
          by cases dir₂ <;> simp_all [hv12.symm, hv1w2.symm, hw1v2.symm, hw1w2.symm]⟩
      have hc₂ : CanLambda22 (applyLambda22 Γ v₂ w₂ w₂' dir₂ h₂) v₁ w₁ w₁' dir₁ :=
        (canLambda22_def _ _ _ _ _).mpr ⟨mem_l22 hv₁ hv12 hv1w2, mem_l22 hw₁ hw1v2 hw1w2,
          mem_l22 hw₁' hw₁'v₂ hdeg, hvw₁, hww₁', hw₁'v,
          by simp [hv12, hv1w2, hw₂'v₁.symm, hav₁], by simp [hw1v2, hw1w2, hw₂'w₁.symm, haw₁],
          by cases dir₁ <;> simp_all⟩
      refine join_steps (step_l22 hc₁) (step_l22 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
      · ext u; simp only [applyLambda22_verts, mem_erase]; tauto
      · funext u; simp only [applyLambda22_aEdge]; split_ifs <;> simp_all
      · funext u; simp only [applyLambda22_bEdge]; split_ifs <;> simp_all

private lemma conf_l22_k3 {Γ : WeakLabeledGraph} {v₁ w₁ w₁' x y x' y' : ℕ} {dir : Bool}
    (h₁ : CanLambda22 Γ v₁ w₁ w₁' dir) (h₂ : CanKappa3 Γ x y x' y') :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyLambda22 Γ v₁ w₁ w₁' dir h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyKappa3 Γ x y x' y' h₂) Δ := by
  have ⟨hv₁, hw₁, hw₁', hvw₁, hww₁', hw₁'v, hav₁, haw₁, hbdir⟩ :=
    (canLambda22_def Γ v₁ w₁ w₁' dir).mp h₁
  have ⟨hx, hy, hx', hy', hxy, hxx', hxy', hyx', hyy', hx'y', hbx, hby, hax, hay⟩ :=
    (canKappa3_def Γ x y x' y').mp h₂
  have hdisj : v₁ ≠ x ∧ v₁ ≠ y ∧ w₁ ≠ x ∧ w₁ ≠ y := by
    cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hbdir
    · rcases isoB_eq_or_disj hbdir.1 hbdir.2 hbx hby with ⟨rfl, rfl⟩ | h
      · exact absurd (Option.some.inj (hav₁.symm.trans hay)) hyy'
      · exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    · rcases isoB_eq_or_disj hbdir.1 hbdir.2 hbx hby with ⟨rfl, rfl⟩ | h
      · exact absurd (Option.some.inj (hav₁.symm.trans hax)) hxx'
      · exact h
  rcases hdisj with ⟨hv₁x, hv₁y, hw₁x, hw₁y⟩
  have hv₁x' : v₁ ≠ x' := (aEdge_ne_of_loop hax hxx' hav₁).symm
  have hv₁y' : v₁ ≠ y' := (aEdge_ne_of_loop hay hyy' hav₁).symm
  by_cases hw₁'x : w₁' = x
  · subst hw₁'x; have hx'w₁ : w₁ = x' := aEdge_cross haw₁ hax rfl; subst hx'w₁
    have hc₁ : CanLambda22 (applyLambda22 Γ v₁ w₁ w₁' dir h₁) w₁' y y' true :=
      (canLambda22_def _ _ _ _ _).mpr ⟨mem_l22 hx hv₁x.symm hw₁x.symm,
        mem_l22 hy hv₁y.symm hw₁y.symm, mem_l22 hy' hv₁y'.symm hx'y'.symm, hxy, hyy', hxy'.symm,
        by simp [hv₁x.symm, hw₁x.symm], by simp [hv₁y.symm, hw₁y.symm, hxy.symm, hay],
        by simp [hv₁x.symm, hw₁x.symm, hv₁y.symm, hw₁y.symm, hbx, hby]⟩
    have hc₂ : CanLambda22 (applyKappa3 Γ w₁' y w₁ y' h₂) v₁ w₁ y' dir :=
      (canLambda22_def _ _ _ _ _).mpr ⟨mem_k3 hv₁ hv₁x hv₁y, mem_k3 hw₁ hw₁x hw₁y,
        mem_k3 hy' hxy'.symm hyy'.symm, hvw₁, hx'y', hv₁y'.symm,
        by simp [hv₁x, hv₁y, hvw₁, hv₁y', hav₁], by simp [hw₁x, hw₁y], by cases dir <;> simp_all⟩
    refine join_steps (step_l22 hc₁) (step_l22 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
    · ext u; simp only [applyLambda22_verts, applyKappa3_verts, mem_erase]; tauto
    · funext u; simp only [applyLambda22_aEdge, applyKappa3_aEdge]; split_ifs <;> simp_all <;> omega
    · funext u; simp only [applyLambda22_bEdge, applyKappa3_bEdge]; split_ifs <;> simp_all
  · by_cases hw₁'y : w₁' = y
    · subst hw₁'y; have hy'w₁ : w₁ = y' := aEdge_cross haw₁ hay rfl; subst hy'w₁
      have hc₁ : CanLambda22 (applyLambda22 Γ v₁ w₁ w₁' dir h₁) w₁' x x' false :=
        (canLambda22_def _ _ _ _ _).mpr ⟨mem_l22 hy hv₁y.symm hw₁y.symm,
          mem_l22 hx hv₁x.symm hw₁x.symm, mem_l22 hx' hv₁x'.symm hx'y', hxy.symm, hxx', hyx'.symm,
          by simp [hv₁y.symm, hw₁y.symm], by simp [hv₁x.symm, hw₁x.symm, hxy, hax],
          by simp [hv₁x.symm, hw₁x.symm, hv₁y.symm, hw₁y.symm, hbx, hby]⟩
      have hc₂ : CanLambda22 (applyKappa3 Γ x w₁' x' w₁ h₂) v₁ w₁ x' dir :=
        (canLambda22_def _ _ _ _ _).mpr ⟨mem_k3 hv₁ hv₁x hv₁y, mem_k3 hw₁ hw₁x hw₁y,
          mem_k3 hx' hxx'.symm hyx'.symm, hvw₁, hx'y'.symm, hv₁x'.symm,
          by simp [hv₁x, hv₁y, hvw₁, hv₁x', hav₁], by simp [hw₁x, hw₁y, hx'y'.symm],
          by cases dir <;> simp_all⟩
      refine join_steps (step_l22 hc₁) (step_l22 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
      · ext u; simp only [applyLambda22_verts, applyKappa3_verts, mem_erase]; tauto
      · funext u; simp only [applyLambda22_aEdge, applyKappa3_aEdge]; split_ifs <;> simp_all; omega
      · funext u; simp only [applyLambda22_bEdge, applyKappa3_bEdge]; split_ifs <;> simp_all
    · have hw₁x' : w₁ ≠ x' := fun h ↦ hw₁'x (aEdge_cross hax haw₁ h.symm).symm
      have hw₁y' : w₁ ≠ y' := fun h ↦ hw₁'y (aEdge_cross hay haw₁ h.symm).symm
      have hw₁'x' : w₁' ≠ x' := fun h ↦ hw₁x (aEdge_inj haw₁ (h ▸ hax))
      have hw₁'y' : w₁' ≠ y' := fun h ↦ hw₁y (aEdge_inj haw₁ (h ▸ hay))
      have hc₁ : CanKappa3 (applyLambda22 Γ v₁ w₁ w₁' dir h₁) x y x' y' :=
        (canKappa3_def _ _ _ _ _).mpr ⟨mem_l22 hx hv₁x.symm hw₁x.symm,
          mem_l22 hy hv₁y.symm hw₁y.symm, mem_l22 hx' hv₁x'.symm hw₁x'.symm,
          mem_l22 hy' hv₁y'.symm hw₁y'.symm, hxy, hxx', hxy', hyx', hyy', hx'y',
          by simp [hv₁x.symm, hw₁x.symm, hbx], by simp [hv₁y.symm, hw₁y.symm, hby],
          by simp [hv₁x.symm, hw₁x.symm, Ne.symm hw₁'x, hax],
          by simp [hv₁y.symm, hw₁y.symm, Ne.symm hw₁'y, hay]⟩
      have hc₂ : CanLambda22 (applyKappa3 Γ x y x' y' h₂) v₁ w₁ w₁' dir :=
        (canLambda22_def _ _ _ _ _).mpr ⟨mem_k3 hv₁ hv₁x hv₁y, mem_k3 hw₁ hw₁x hw₁y,
          mem_k3 hw₁' hw₁'x hw₁'y, hvw₁, hww₁', hw₁'v,
          by simp [hv₁x, hv₁y, hv₁x', hv₁y', hav₁], by simp [hw₁x, hw₁y, hw₁x', hw₁y', haw₁],
          by cases dir <;> simp_all⟩
      refine join_steps (step_k3 hc₁) (step_l22 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
      · ext u; simp only [applyLambda22_verts, applyKappa3_verts, mem_erase]; tauto
      · funext u; simp only [applyLambda22_aEdge, applyKappa3_aEdge]
        split_ifs <;> simp_all <;> omega
      · funext u; simp only [applyLambda22_bEdge, applyKappa3_bEdge]; split_ifs <;> simp_all

private lemma conf_k3_k3_cycle {Γ : WeakLabeledGraph} {v w x y v' w' x' y' : ℕ}
    (h₁ : CanKappa3 Γ v w v' w') (h₂ : CanKappa3 Γ x y x' y')
    (hvx : v ≠ x) (hvy : v ≠ y) (hwx : w ≠ x) (hwy : w ≠ y)
    (hcycle : (v' = y ∧ w' = x) ∨ (v' = x ∧ w' = y)) :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyKappa3 Γ v w v' w' h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyKappa3 Γ x y x' y' h₂) Δ := by
  have ⟨hv, hw, hv', hw', hvw, hvv', hvw', hwv', hww', hv'w', hbv, hbw, hav, haw⟩ :=
    (canKappa3_def Γ v w v' w').mp h₁
  have ⟨hx, hy, hx', hy', hxy, hxx', hxy', hyx', hyy', hx'y', hbx, hby, hax, hay⟩ :=
    (canKappa3_def Γ x y x' y').mp h₂
  have hV : Γ.verts = {v, w, x, y} := verts_eq_of_closed Γ (mem_insert_self v _)
    (fun z hz ↦ by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption)
    (fun z hz u hu ↦ by
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hcycle with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := aEdge_cross haw hax rfl; have := aEdge_cross hav hay rfl; subst_vars
        rcases hz with rfl | rfl | rfl | rfl <;> simp_all
      · have := aEdge_cross hav hax rfl; have := aEdge_cross haw hay rfl; subst_vars
        rcases hz with rfl | rfl | rfl | rfl <;> simp_all)
    (fun z hz u hu ↦ by
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> simp_all)
    (fun z hz u hu ↦ by
      simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl
      · exact absurd hu (isoB_no_in hbv hbw u)
      · exact Or.inl (Γ.bEdge_inj hu hbv)
      · exact absurd hu (isoB_no_in hbx hby u)
      · exact Or.inr (Or.inr (Or.inl (Γ.bEdge_inj hu hbx))))
  have hc : Γ.verts.card = 4 := by
    rw [hV, card_insert_of_notMem (by simp [hvw, hvx, hvy]),
      card_insert_of_notMem (by simp [hwx, hwy]), card_pair hxy]
  refine ⟨delta2,
    rtg_delta2_of_card_two_noLoop _ (by rw [applyKappa3_verts,
        card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hw⟩), card_erase_of_mem hv, hc])
      (mem_k3 hx hvx.symm hwx.symm)
      (by rcases hcycle with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hvx.symm, hwx.symm, hxy, hxy.symm])
      (by simp [hvx.symm, hwx.symm, hbx, hxy.symm]),
    rtg_delta2_of_card_two_noLoop _ (by rw [applyKappa3_verts,
        card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hc])
      (mem_k3 hv hvx hvy)
      (by rcases hcycle with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := aEdge_cross haw hax rfl; have := aEdge_cross hav hay rfl; subst_vars
            simp [hvx, hvy, hvw, hvw.symm]
          · have := aEdge_cross hav hax rfl; have := aEdge_cross haw hay rfl; subst_vars
            simp [hvx, hvy, hvw.symm])
      (by simp [hvx, hvy, hbv, hvw.symm])⟩

private lemma conf_k3_k3_wx {Γ : WeakLabeledGraph} {v w v' x y y' : ℕ}
    (h₁ : CanKappa3 Γ v w v' x) (h₂ : CanKappa3 Γ x y w y')
    (hvx : v ≠ x) (hvy : v ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) (hv'y : v' ≠ y) :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyKappa3 Γ v w v' x h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyKappa3 Γ x y w y' h₂) Δ := by
  have ⟨hv, hw, hv', _, hvw, hvv', _, hwv', _, hv'x, hbv, hbw, hav, _⟩ :=
    (canKappa3_def Γ v w v' x).mp h₁
  have ⟨hx, hy, _, hy', hxy, _, hxy', _, hyy', hwy', hbx, hby, _, hay⟩ :=
    (canKappa3_def Γ x y w y').mp h₂
  have hy'v : y' ≠ v := fun h ↦ hv'y (aEdge_cross hay hav h).symm
  have hv'y' : v' ≠ y' := fun h ↦ hvy (aEdge_inj hav (h ▸ hay))
  have hc₁ : CanKappa3 (applyKappa3 Γ v w v' x h₁) x y v' y' :=
    (canKappa3_def _ _ _ _ _).mpr ⟨mem_k3 hx hvx.symm hwx.symm, mem_k3 hy hvy.symm hwy.symm,
      mem_k3 hv' hvv'.symm hwv'.symm, mem_k3 hy' hy'v hwy'.symm, hxy, hv'x.symm, hxy', Ne.symm hv'y,
      hyy', hv'y', by simp [hvx.symm, hwx.symm, hbx], by simp [hvy.symm, hwy.symm, hby],
      by simp [hvx.symm, hwx.symm, hv'x.symm],
      by simp [hvy.symm, hwy.symm, Ne.symm hv'y, hxy.symm, hay]⟩
  have hc₂ : CanKappa3 (applyKappa3 Γ x y w y' h₂) v w v' y' :=
    (canKappa3_def _ _ _ _ _).mpr ⟨mem_k3 hv hvx hvy, mem_k3 hw hwx hwy, mem_k3 hv' hv'x hv'y,
      mem_k3 hy' hxy'.symm hyy'.symm, hvw, hvv', hy'v.symm, hwv', hwy', hv'y',
      by simp [hvx, hvy, hbv], by simp [hwx, hwy, hbw],
      by simp [hvx, hvy, hvw, hy'v.symm, hav], by simp [hwx, hwy]⟩
  refine join_steps (step_k3 hc₁) (step_k3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
  · ext u; simp only [applyKappa3_verts, mem_erase]; tauto
  · funext u; simp only [applyKappa3_aEdge]; split_ifs <;> simp_all <;> omega
  · funext u; simp only [applyKappa3_bEdge]; split_ifs <;> simp_all

private lemma conf_k3_k3 {Γ : WeakLabeledGraph} {v w v' w' x y x' y' : ℕ}
    (h₁ : CanKappa3 Γ v w v' w') (h₂ : CanKappa3 Γ x y x' y') :
    ∃ Δ, Relation.ReflTransGen MoveStep (applyKappa3 Γ v w v' w' h₁) Δ ∧
      Relation.ReflTransGen MoveStep (applyKappa3 Γ x y x' y' h₂) Δ := by
  have ⟨hv, hw, hv', hw', hvw, hvv', hvw', hwv', hww', hv'w', hbv, hbw, hav, haw⟩ :=
    (canKappa3_def Γ v w v' w').mp h₁
  have ⟨hx, hy, hx', hy', hxy, hxx', hxy', hyx', hyy', hx'y', hbx, hby, hax, hay⟩ :=
    (canKappa3_def Γ x y x' y').mp h₂
  rcases isoB_eq_or_disj hbv hbw hbx hby with ⟨rfl, rfl⟩ | ⟨hvx, hvy, hwx, hwy⟩
  · have := Option.some.inj (hav.symm.trans hax); have := Option.some.inj (haw.symm.trans hay)
    subst_vars; exact ⟨_, .refl, .refl⟩
  · by_cases hw'x : w' = x
    · subst hw'x; have hx'w : w = x' := aEdge_cross haw hax rfl; subst hx'w
      by_cases hv'y : v' = y
      · exact conf_k3_k3_cycle h₁ h₂ hvx hvy hwx hwy (Or.inl ⟨hv'y, rfl⟩)
      · exact conf_k3_k3_wx h₁ h₂ hvx hvy hwx hwy hv'y
    · by_cases hw'y : w' = y
      · subst hw'y; have hy'w : w = y' := aEdge_cross haw hay rfl; subst hy'w
        by_cases hv'x : v' = x
        · exact conf_k3_k3_cycle h₁ h₂ hvx hvy hwx hwy (Or.inr ⟨hv'x, rfl⟩)
        · have hx'v : x' ≠ v := fun h ↦ hv'x (aEdge_cross hax hav h).symm
          have hv'x' : v' ≠ x' := fun h ↦ hvx (aEdge_inj hav (h ▸ hax))
          have hc₁ : CanKappa3 (applyKappa3 Γ v w v' w' h₁) x w' x' v' :=
            (canKappa3_def _ _ _ _ _).mpr ⟨mem_k3 hx hvx.symm hwx.symm, mem_k3 hy hvy.symm hwy.symm,
              mem_k3 hx' hx'v hx'y', mem_k3 hv' hvv'.symm hwv'.symm, hxy, hxx', Ne.symm hv'x, hyx',
              hv'w'.symm, hv'x'.symm, by simp [hvx.symm, hwx.symm, hbx],
              by simp [hvy.symm, hwy.symm, hby], by simp [hvx.symm, hwx.symm, Ne.symm hv'x, hxy,
              hax], by simp [hvy.symm, hwy.symm, hv'w'.symm]⟩
          have hc₂ : CanKappa3 (applyKappa3 Γ x w' x' w h₂) v w v' x' :=
            (canKappa3_def _ _ _ _ _).mpr ⟨mem_k3 hv hvx hvy, mem_k3 hw hwx hwy,
              mem_k3 hv' hv'x hv'w', mem_k3 hx' hxx'.symm hyx'.symm, hvw, hvv', hx'v.symm, hwv',
              hx'y'.symm, hv'x', by simp [hvx, hvy, hbv], by simp [hwx, hwy, hbw],
              by simp [hvx, hvy, hvw, hx'v.symm, hav], by simp [hwx, hwy, hx'y'.symm]⟩
          refine join_steps (step_k3 hc₁) (step_k3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
          · ext u; simp only [applyKappa3_verts, mem_erase]; tauto
          · funext u; simp only [applyKappa3_aEdge]; split_ifs <;> simp_all <;> omega
          · funext u; simp only [applyKappa3_bEdge]; split_ifs <;> simp_all
      · by_cases hv'x : v' = x
        · subst hv'x; have hx'v : v = x' := aEdge_cross hav hax rfl; subst hx'v
          have hy'w : y' ≠ w := fun h ↦ hw'y (aEdge_cross hay haw h).symm
          have hw'y' : w' ≠ y' := fun h ↦ hwy (aEdge_inj haw (h ▸ hay))
          have hc₁ : CanKappa3 (applyKappa3 Γ v w v' w' h₁) v' y w' y' :=
            (canKappa3_def _ _ _ _ _).mpr ⟨mem_k3 hx hvx.symm hwx.symm, mem_k3 hy hvy.symm hwy.symm,
              mem_k3 hw' hvw'.symm hww'.symm, mem_k3 hy' hx'y'.symm hy'w, hxy, hv'w', hxy',
              Ne.symm hw'y, hyy', hw'y', by simp [hvx.symm, hwx.symm, hbx],
              by simp [hvy.symm, hwy.symm, hby], by simp [hvx.symm, hwx.symm],
              by simp [hvy.symm, hwy.symm, hxy.symm, Ne.symm hw'y, hay]⟩
          have hc₂ : CanKappa3 (applyKappa3 Γ v' y v y' h₂) v w y' w' :=
            (canKappa3_def _ _ _ _ _).mpr ⟨mem_k3 hv hvx hvy, mem_k3 hw hwx hwy,
              mem_k3 hy' hxy'.symm hyy'.symm, mem_k3 hw' hw'x hw'y, hvw, hx'y', hvw', hy'w.symm,
              hww', hw'y'.symm, by simp [hvx, hvy, hbv], by simp [hwx, hwy, hbw],
              by simp [hvx, hvy], by simp [hwx, hwy, hvw.symm, hy'w.symm, haw]⟩
          refine join_steps (step_k3 hc₁) (step_k3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
          · ext u; simp only [applyKappa3_verts, mem_erase]; tauto
          · funext u; simp only [applyKappa3_aEdge]; split_ifs <;> simp_all <;> omega
          · funext u; simp only [applyKappa3_bEdge]; split_ifs <;> simp_all
        · by_cases hv'y : v' = y
          · subst hv'y; have hy'v : v = y' := aEdge_cross hav hay rfl; subst hy'v
            have hx'w : x' ≠ w := fun h ↦ hw'x (aEdge_cross hax haw h).symm
            rcases conf_k3_k3_wx h₂ h₁ hvx.symm hwx.symm hvy.symm hwy.symm hx'w with ⟨Δ, hA, hB⟩
            exact ⟨Δ, hB, hA⟩
          · have hx'v : x' ≠ v := fun h ↦ hv'x (aEdge_cross hax hav h).symm
            have hx'w : x' ≠ w := fun h ↦ hw'x (aEdge_cross hax haw h).symm
            have hy'v : y' ≠ v := fun h ↦ hv'y (aEdge_cross hay hav h).symm
            have hy'w : y' ≠ w := fun h ↦ hw'y (aEdge_cross hay haw h).symm
            have hv'x' : v' ≠ x' := fun h ↦ hvx (aEdge_inj hav (h ▸ hax))
            have hv'y' : v' ≠ y' := fun h ↦ hvy (aEdge_inj hav (h ▸ hay))
            have hw'x' : w' ≠ x' := fun h ↦ hwx (aEdge_inj haw (h ▸ hax))
            have hw'y' : w' ≠ y' := fun h ↦ hwy (aEdge_inj haw (h ▸ hay))
            have hc₁ : CanKappa3 (applyKappa3 Γ v w v' w' h₁) x y x' y' :=
              (canKappa3_def _ _ _ _ _).mpr ⟨mem_k3 hx hvx.symm hwx.symm,
                mem_k3 hy hvy.symm hwy.symm, mem_k3 hx' hx'v hx'w, mem_k3 hy' hy'v hy'w,
                hxy, hxx', hxy', hyx', hyy', hx'y', by simp [hvx.symm, hwx.symm, hbx],
                by simp [hvy.symm, hwy.symm, hby],
                by simp [hvx.symm, hwx.symm, Ne.symm hv'x, Ne.symm hw'x, hax],
                by simp [hvy.symm, hwy.symm, Ne.symm hv'y, Ne.symm hw'y, hay]⟩
            have hc₂ : CanKappa3 (applyKappa3 Γ x y x' y' h₂) v w v' w' :=
              (canKappa3_def _ _ _ _ _).mpr ⟨mem_k3 hv hvx hvy, mem_k3 hw hwx hwy,
                mem_k3 hv' hv'x hv'y, mem_k3 hw' hw'x hw'y, hvw, hvv', hvw', hwv', hww', hv'w',
                by simp [hvx, hvy, hbv], by simp [hwx, hwy, hbw],
                by simp [hvx, hvy, hx'v.symm, hy'v.symm, hav],
                by simp [hwx, hwy, hx'w.symm, hy'w.symm, haw]⟩
            refine join_steps (step_k3 hc₁) (step_k3 hc₂) (WeakLabeledGraph.ext ?_ ?_ ?_)
            · ext u; simp only [applyKappa3_verts, mem_erase]; tauto
            · funext u; simp only [applyKappa3_aEdge]; split_ifs <;> simp_all
            · funext u; simp only [applyKappa3_bEdge]; split_ifs <;> simp_all

private lemma local_confluence {Γ Δ₁ Δ₂ : WeakLabeledGraph}
    (h₁ : MoveStep Γ Δ₁) (h₂ : MoveStep Γ Δ₂) :
    ∃ Δ, Relation.ReflTransGen MoveStep Δ₁ Δ ∧ Relation.ReflTransGen MoveStep Δ₂ Δ := by
  have sw : ∀ {A B : WeakLabeledGraph},
      (∃ Δ, Relation.ReflTransGen MoveStep B Δ ∧ Relation.ReflTransGen MoveStep A Δ) →
      (∃ Δ, Relation.ReflTransGen MoveStep A Δ ∧ Relation.ReflTransGen MoveStep B Δ) :=
    fun ⟨Δ, hB, hA⟩ ↦ ⟨Δ, hA, hB⟩
  rcases h₁ with ⟨_, _, hc₁, rfl⟩ | ⟨_, _, _, hc₁, rfl⟩ | ⟨_, _, _, _, hc₁, rfl⟩ |
    ⟨_, _, _, _, hc₁, rfl⟩ | hexc₁
  · rcases h₂ with ⟨_, _, hc₂, rfl⟩ | ⟨_, _, _, hc₂, rfl⟩ | ⟨_, _, _, _, hc₂, rfl⟩ |
      ⟨_, _, _, _, hc₂, rfl⟩ | hexc₂
    exacts [conf_l3_l3 hc₁ hc₂, conf_l3_l21 hc₁ hc₂, conf_l3_l22 hc₁ hc₂, conf_l3_k3 hc₁ hc₂,
      by rw [eq_of_exceptionalMove hexc₂ (step_l3 hc₁)]; exact ⟨_, .refl, .refl⟩]
  · rcases h₂ with ⟨_, _, hc₂, rfl⟩ | ⟨_, _, _, hc₂, rfl⟩ | ⟨_, _, _, _, hc₂, rfl⟩ |
      ⟨_, _, _, _, hc₂, rfl⟩ | hexc₂
    exacts [sw (conf_l3_l21 hc₂ hc₁), conf_l21_l21 hc₁ hc₂, conf_l21_l22 hc₁ hc₂,
      conf_l21_k3 hc₁ hc₂,
      by rw [eq_of_exceptionalMove hexc₂ (step_l21 hc₁)]; exact ⟨_, .refl, .refl⟩]
  · rcases h₂ with ⟨_, _, hc₂, rfl⟩ | ⟨_, _, _, hc₂, rfl⟩ | ⟨_, _, _, _, hc₂, rfl⟩ |
      ⟨_, _, _, _, hc₂, rfl⟩ | hexc₂
    exacts [sw (conf_l3_l22 hc₂ hc₁), sw (conf_l21_l22 hc₂ hc₁), conf_l22_l22 hc₁ hc₂,
      conf_l22_k3 hc₁ hc₂,
      by rw [eq_of_exceptionalMove hexc₂ (step_l22 hc₁)]; exact ⟨_, .refl, .refl⟩]
  · rcases h₂ with ⟨_, _, hc₂, rfl⟩ | ⟨_, _, _, hc₂, rfl⟩ | ⟨_, _, _, _, hc₂, rfl⟩ |
      ⟨_, _, _, _, hc₂, rfl⟩ | hexc₂
    exacts [sw (conf_l3_k3 hc₂ hc₁), sw (conf_l21_k3 hc₂ hc₁), sw (conf_l22_k3 hc₂ hc₁),
      conf_k3_k3 hc₁ hc₂,
      by rw [eq_of_exceptionalMove hexc₂ (step_k3 hc₁)]; exact ⟨_, .refl, .refl⟩]
  · rw [eq_of_exceptionalMove hexc₁ h₂]; exact ⟨_, .refl, .refl⟩

/-! ### 4. Proposition 3.4, Silhouette Maps, and Rank Invariant -/

/-- **Proposition 3.4** (`prop: uniqueness silhouette`): any two maximal sequences of moves from a
weakly labeled `PSL(2, ℤ)`-cyclically reduced graph `Γ` reach the exact same normal form. -/
theorem prop_uniqueness_silhouette {Γ Δ Δ' : WeakLabeledGraph}
    (h₁ : Relation.ReflTransGen MoveStep Γ Δ) (hn₁ : IsNormalForm Δ)
    (h₂ : Relation.ReflTransGen MoveStep Γ Δ') (hn₂ : IsNormalForm Δ') : Δ = Δ' := by
  revert Δ Δ'
  induction Γ using wellFounded_moveStep.induction with
  | h Γ ih =>
    intro Δ Δ' h₁ hn₁ h₂ hn₂
    rcases Relation.ReflTransGen.cases_head h₁ with rfl | ⟨Γ₁, hs₁, hr₁⟩
    · rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨Γ₂, hs, _⟩
      exacts [rfl, absurd hs (hn₁ Γ₂)]
    · rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨Γ₂, hs₂, hr₂⟩
      · exact absurd hs₁ (hn₂ Γ₁)
      · rcases local_confluence hs₁ hs₂ with ⟨Γ₃, h₁₃, h₂₃⟩
        rcases exists_normalForm Γ₃ with ⟨Δ₀, h₃₀, hn₀⟩
        exact (ih Γ₁ hs₁ hr₁ hn₁ (h₁₃.trans h₃₀) hn₀).trans
          (ih Γ₂ hs₂ (h₂₃.trans h₃₀) hn₀ hr₂ hn₂)

/-- The unique un-normalized normal form obtained from `Γ` by a maximal sequence of moves. -/
noncomputable def silhRaw (Γ : WeakLabeledGraph) : WeakLabeledGraph := (exists_normalForm Γ).choose

theorem silhRaw_spec (Γ : WeakLabeledGraph) :
    Relation.ReflTransGen MoveStep Γ (silhRaw Γ) ∧ IsNormalForm (silhRaw Γ) :=
  (exists_normalForm Γ).choose_spec
theorem silhRaw_eq_of_normalForm {Γ Δ : WeakLabeledGraph}
    (h : Relation.ReflTransGen MoveStep Γ Δ) (hn : IsNormalForm Δ) : silhRaw Γ = Δ :=
  prop_uniqueness_silhouette (silhRaw_spec Γ).1 (silhRaw_spec Γ).2 h hn
theorem silhRaw_eq_self_of_isNormalForm {Γ : WeakLabeledGraph} (hn : IsNormalForm Γ) :
    silhRaw Γ = Γ := silhRaw_eq_of_normalForm Relation.ReflTransGen.refl hn
theorem silhRaw_of_moveStep {Γ Δ : WeakLabeledGraph} (h : MoveStep Γ Δ) :
    silhRaw Γ = silhRaw Δ :=
  silhRaw_eq_of_normalForm (Relation.ReflTransGen.head h (silhRaw_spec Δ).1) (silhRaw_spec Δ).2
theorem silhRaw_of_reflTransGen {Γ Δ : WeakLabeledGraph}
    (h : Relation.ReflTransGen MoveStep Γ Δ) : silhRaw Γ = silhRaw Δ :=
  silhRaw_eq_of_normalForm (h.trans (silhRaw_spec Δ).1) (silhRaw_spec Δ).2

/-- The normalized silhouette $\mathsf{silh}(\Gamma)$ of a weakly labeled `PSL(2, ℤ)`-cyclically
reduced graph (Section 3.3). -/
noncomputable def silh (Γ : WeakLabeledGraph) : WeakLabeledGraph := (silhRaw Γ).norm

theorem silh_def (Γ : WeakLabeledGraph) : silh Γ = (silhRaw Γ).norm := by rfl
theorem silh_isProperlyLabeled (Γ : WeakLabeledGraph) : (silh Γ).IsProperlyLabeled :=
  norm_isProperlyLabeled (silhRaw Γ)
theorem silh_isSilhouette (Γ : WeakLabeledGraph) : IsSilhouette (silh Γ) := by
  rw [silh_def, isSilhouette_def, norm_combType]
  rcases (isNormalForm_iff_silhouette (silhRaw Γ)).mp (silhRaw_spec Γ).2 with h | h | ⟨h, _⟩
  · exact Or.inl (by rw [h, delta1_combType])
  · exact Or.inr (Or.inl (by rw [h, delta2_combType]))
  · exact (isSilhouette_def _).mp h
theorem silh_of_moveStep {Γ Δ : WeakLabeledGraph} (h : MoveStep Γ Δ) : silh Γ = silh Δ := by
  rw [silh_def, silh_def, silhRaw_of_moveStep h]
theorem silh_of_reflTransGen {Γ Δ : WeakLabeledGraph}
    (h : Relation.ReflTransGen MoveStep Γ Δ) : silh Γ = silh Δ := by
  rw [silh_def, silh_def, silhRaw_of_reflTransGen h]
theorem silh_eq_delta1_iff (Γ : WeakLabeledGraph) : silh Γ = delta1 ↔ silhRaw Γ = delta1 := by
  constructor
  · intro h
    have hct : (silhRaw Γ).combType = delta1.combType := by rw [← norm_combType, ← silh_def, h]
    have hc : (silhRaw Γ).verts.card = 1 := by simpa [combType_n] using congr_arg CombType.n hct
    rcases (isNormalForm_iff_silhouette (silhRaw Γ)).mp (silhRaw_spec Γ).2 with h1 | h2 | ⟨_, h3⟩
    · exact h1
    · rw [h2] at hc; simp at hc
    · omega
  · intro h; rw [silh_def, h]
    exact norm_eq_self_of_isProperlyLabeled (by rw [isProperlyLabeled_iff, delta1_verts]; decide)
theorem silh_eq_delta2_iff (Γ : WeakLabeledGraph) : silh Γ = delta2 ↔ silhRaw Γ = delta2 := by
  constructor
  · intro h
    have hct : (silhRaw Γ).combType = delta2.combType := by rw [← norm_combType, ← silh_def, h]
    have hc : (silhRaw Γ).verts.card = 2 := by simpa [combType_n] using congr_arg CombType.n hct
    rcases (isNormalForm_iff_silhouette (silhRaw Γ)).mp (silhRaw_spec Γ).2 with h1 | h2 | ⟨_, h3⟩
    · rw [h1] at hc; simp at hc
    · exact h2
    · omega
  · intro h; rw [silh_def, h]
    exact norm_eq_self_of_isProperlyLabeled (by rw [isProperlyLabeled_iff, delta2_verts]; decide)

/-- The linear invariant $n - 2k_3 - 3\ell_2 - 4\ell_3$ preserved by every move (used in
Proposition 3.6 to show that silhouetting preserves the free rank $r$). -/
def rankLinear (τ : CombType) : ℤ := (τ.n : ℤ) - 2 * τ.k₃ - 3 * τ.l₂ - 4 * τ.l₃

theorem rankLinear_def (τ : CombType) :
    rankLinear τ = (τ.n : ℤ) - 2 * τ.k₃ - 3 * τ.l₂ - 4 * τ.l₃ := by rfl

theorem moveStep_rankLinear {Γ Δ : WeakLabeledGraph} (h : MoveStep Γ Δ) :
    rankLinear Δ.combType = rankLinear Γ.combType := by
  classical
  rcases h with ⟨v, w, hc, rfl⟩ | ⟨v, w, w', hc, rfl⟩ | ⟨v, w, w', dir, hc, rfl⟩ |
    ⟨v, w, v', w', hc, rfl⟩ | hexc
  · have hn : 2 ≤ Γ.combType.n := by rw [combType_n]; exact canLambda3_card hc
    have ⟨hv, _, _, hbv, _⟩ := (canLambda3_def Γ v w).mp hc; have hl3 := l₃_pos hv hbv
    rw [applyLambda3_combType]; simp only [rankLinear_def, tauAddLambda3_n, tauAddLambda3_k₃,
      tauAddLambda3_l₂, tauAddLambda3_l₃]; omega
  · have hn : 3 ≤ Γ.combType.n := by rw [combType_n]; exact canLambda21_card hc
    have ⟨hv, _, _, _, _, _, hav, _⟩ := (canLambda21_def Γ v w w').mp hc; have hl2 := l₂_pos hv hav
    rw [applyLambda21_combType]; simp only [rankLinear_def, tauAddLambda21_n, tauAddLambda21_k₃,
      tauAddLambda21_l₂, tauAddLambda21_l₃]; omega
  · have hn : 3 ≤ Γ.combType.n := by rw [combType_n]; exact canLambda22_card hc
    have ⟨hv, hw, _, hvw, _, _, _, _, hbdir⟩ := (canLambda22_def Γ v w w' dir).mp hc
    have hk3 : 0 < Γ.combType.k₃ := by
      cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hbdir
      exacts [k₃_pos hw hvw.symm hbdir.1 hbdir.2, k₃_pos hv hvw hbdir.1 hbdir.2]
    rw [applyLambda22_combType]; simp only [rankLinear_def, tauAddLambda22_n, tauAddLambda22_k₃,
      tauAddLambda22_l₂, tauAddLambda22_l₃]; omega
  · have hn : 4 ≤ Γ.combType.n := by rw [combType_n]; exact canKappa3_card hc
    have ⟨hv, _, _, _, hvw, _, _, _, _, _, hbv, hbw, _⟩ := (canKappa3_def Γ v w v' w').mp hc
    have hk3 := k₃_pos hv hvw hbv hbw
    rw [applyKappa3_combType]; simp only [rankLinear_def, tauAddKappa3_n, tauAddKappa3_k₃,
      tauAddKappa3_l₂, tauAddKappa3_l₃]; omega
  · cases hexc with
    | delta1 hτ _ => rw [hτ, delta1_combType]
    | delta3 hτ => rw [hτ, delta1_combType]; decide
    | delta2 hτ _ => rw [hτ, delta2_combType]

theorem reflTransGen_rankLinear {Γ Δ : WeakLabeledGraph}
    (h : Relation.ReflTransGen MoveStep Γ Δ) :
    rankLinear Δ.combType = rankLinear Γ.combType := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (moveStep_rankLinear hstep).trans ih

theorem silh_rankLinear (Γ : WeakLabeledGraph) :
    rankLinear (silh Γ).combType = rankLinear Γ.combType := by
  rw [silh_def, norm_combType]; exact reflTransGen_rankLinear (silhRaw_spec Γ).1

end

end Papers.arxiv_2310_18923
