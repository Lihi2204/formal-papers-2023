module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v1, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.LabeledStallings
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Pointwise

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Combinatorial Type and Isomorphism Type of Subgroups of `PSL(2, ℤ)`

Vertex-count identities for finite `PSL(2, ℤ)`-reduced graphs, characterization of finite-index,
free, and conjugate subgroups (Proposition 2.4), and the Kurosh isomorphism type formula in terms
of the combinatorial type (Proposition 2.5) of Bassino, Nicaud, and Weil (`arXiv:2310.18923`,
Section 2.2).
-/

namespace Papers.arxiv_2310_18923

public section

open scoped MatrixGroups Pointwise

/-! ### 1. Component Decompositions and Vertex-Count Identities -/

namespace PSLGraph

variable {V : Type*}

/-- Number of $b$-triangles in a finite `PSLGraph`. -/
noncomputable def bTriCount [Fintype V] (Γ : PSLGraph V) : ℕ := by
  classical exact (Finset.univ.filter fun v ↦ Γ.IsOnBTriangle v).card / 3

theorem bTriCount_def [Fintype V] (Γ : PSLGraph V) [DecidablePred fun v : V ↦ Γ.IsOnBTriangle v] :
    Γ.bTriCount = (Finset.univ.filter fun v ↦ Γ.IsOnBTriangle v).card / 3 := by
  classical dsimp only [bTriCount]; congr 2; apply Finset.filter_congr_decidable

private def setoidA (Γ : PSLGraph V) : Setoid V :=
  ⟨fun u v ↦ u = v ∨ Γ.aEdge u = some v, ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (Γ.aEdge_symm h)), fun h₁ h₂ ↦ by
      rcases h₁ with rfl | h₁; · exact h₂
      rcases h₂ with rfl | h₂; · exact Or.inr h₁
      exact Or.inl (Option.some.inj ((Γ.aEdge_symm h₁).symm.trans h₂))⟩⟩

private def setoidB (Γ : PSLGraph V) : Setoid V :=
  ⟨fun u v ↦ u = v ∨ Γ.bEdge u = some v ∨ Γ.bEdge v = some u, ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm), fun h₁ h₂ ↦ by
      rcases h₁ with rfl | h₁ | h₁
      · exact h₂
      · rcases h₂ with rfl | h₂ | h₂
        · exact Or.inr (Or.inl h₁)
        · exact Or.inr (Or.inr (Γ.bEdge_tri h₁ h₂))
        · exact Or.inl (Γ.bEdge_inj h₁ h₂)
      · rcases h₂ with rfl | h₂ | h₂
        · exact Or.inr (Or.inr h₁)
        · exact Or.inl (Option.some.inj (h₁.symm.trans h₂))
        · exact Or.inr (Or.inl (Γ.bEdge_tri h₂ h₁))⟩⟩

private abbrev CompA (Γ : PSLGraph V) := Quotient (setoidA Γ)
private abbrev CompB (Γ : PSLGraph V) := Quotient (setoidB Γ)
private abbrev compA (Γ : PSLGraph V) (v : V) : CompA Γ := Quotient.mk (setoidA Γ) v
private abbrev compB (Γ : PSLGraph V) (v : V) : CompB Γ := Quotient.mk (setoidB Γ) v

private lemma compA_eq_iff (Γ : PSLGraph V) (u v : V) :
    compA Γ u = compA Γ v ↔ u = v ∨ Γ.aEdge u = some v := Quotient.eq (r := setoidA Γ)

private lemma compB_eq_iff (Γ : PSLGraph V) (u v : V) :
    compB Γ u = compB Γ v ↔ u = v ∨ Γ.bEdge u = some v ∨ Γ.bEdge v = some u :=
  Quotient.eq (r := setoidB Γ)

private lemma a_comp_counts [Fintype V] (Γ : PSLGraph V) (root : V) (hΓ : Γ.IsReduced root)
    [Decidable (Γ.HasA root)] :
    2 * Γ.combType.k₂ + Γ.combType.l₂ + (if Γ.HasA root then 0 else 1) = Γ.combType.n ∧
    Nat.card (CompA Γ) = Γ.combType.k₂ + Γ.combType.l₂ + (if Γ.HasA root then 0 else 1) := by
  classical
  let _instFA : Fintype (CompA Γ) := Quotient.fintype (setoidA Γ)
  let wt (v : V) : ℕ := if Γ.aEdge v = some v ∨ ¬ Γ.HasA v then 2 else 1
  have hfib : ∀ c : CompA Γ, ∑ v ∈ Finset.univ.filter (fun u ↦ compA Γ u = c), wt v = 2 := by
    intro c; rcases Quotient.exists_rep c with ⟨v, rfl⟩
    change ∑ u ∈ Finset.univ.filter (fun u ↦ compA Γ u = compA Γ v), wt u = 2
    have hmem : ∀ u, compA Γ u = compA Γ v ↔ u = v ∨ Γ.aEdge v = some u := fun u ↦ by
      rw [compA_eq_iff]; exact or_congr_right ⟨Γ.aEdge_symm, Γ.aEdge_symm⟩
    cases ha : Γ.aEdge v with
    | none =>
      rw [show Finset.univ.filter (fun u ↦ compA Γ u = compA Γ v) = {v} by ext u; simp [hmem, ha],
        Finset.sum_singleton]; simp [wt, hasA_iff, ha]
    | some w =>
      by_cases hvw : w = v
      · subst hvw
        rw [show Finset.univ.filter (fun u ↦ compA Γ u = compA Γ w) = {w} by
          ext u; simp [hmem, ha, eq_comm (a := w)], Finset.sum_singleton]; simp [wt, ha]
      · rw [show Finset.univ.filter (fun u ↦ compA Γ u = compA Γ v) = {v, w} by
          ext u; simp [hmem, ha, eq_comm (a := w)], Finset.sum_pair (Ne.symm hvw)]
        simp [wt, ha, Γ.aEdge_symm ha, hvw, Ne.symm hvw, hasA_iff]
  have hsum : 2 * Fintype.card (CompA Γ) = ∑ v : V, wt v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := compA Γ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.sum_congr rfl (fun c _ ↦ hfib c), Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  have hno : (Finset.univ.filter fun v : V ↦ ¬ Γ.HasA v).card = if Γ.HasA root then 0 else 1 := by
    have hred := (isReduced_iff Γ root).mp hΓ; by_cases hA : Γ.HasA root
    · simp only [hA, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v _ hno ↦ hno (if h : v = root then h ▸ hA else (hred.2 v h).1)
    · simp only [hA, ↓reduceIte]
      rw [show Finset.univ.filter (fun v : V ↦ ¬ Γ.HasA v) = {root} by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hv ↦ by_contra fun hne ↦ hv (hred.2 v hne).1, fun h ↦ h ▸ hA⟩,
        Finset.card_singleton]
  have s1 := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ ↦ (by
    cases ha : Γ.aEdge v with
    | none => simp [hasA_iff, ha] | some w => by_cases h : w = v <;> simp [hasA_iff, ha, h] :
    (1 : ℕ) = (if ∃ w, w ≠ v ∧ Γ.aEdge v = some w then 1 else 0) +
      (if Γ.aEdge v = some v then 1 else 0) + (if ¬ Γ.HasA v then 1 else 0))
  have s2 := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ ↦ (by
    cases ha : Γ.aEdge v with
    | none => simp [wt, hasA_iff, ha]
    | some w => by_cases h : w = v <;> simp [wt, hasA_iff, ha, h] :
    wt v = (if ∃ w, w ≠ v ∧ Γ.aEdge v = some w then 1 else 0) +
      (if Γ.aEdge v = some v then 2 else 0) + (if ¬ Γ.HasA v then 2 else 0))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_ite, hno] at s1 s2
  rw [← hsum] at s2; rw [combType_n, combType_k₂, combType_l₂, Nat.card_eq_fintype_card]; omega

private lemma b_comp_counts [Fintype V] (Γ : PSLGraph V) (root : V) (hΓ : Γ.IsReduced root)
    [Decidable (Γ.HasB root)] :
    3 * Γ.bTriCount + 2 * Γ.combType.k₃ + Γ.combType.l₃ + (if Γ.HasB root then 0 else 1) =
      Γ.combType.n ∧
    Nat.card (CompB Γ) =
      Γ.bTriCount + Γ.combType.k₃ + Γ.combType.l₃ + (if Γ.HasB root then 0 else 1) := by
  classical
  let _instFB : Fintype (CompB Γ) := Quotient.fintype (setoidB Γ)
  let isIsoV (v : V) : Prop := ∃ a b, Γ.IsIsolatedB a b ∧ (v = a ∨ v = b)
  let wt (v : V) : ℕ :=
    if Γ.IsOnBTriangle v then 2 else if Γ.bEdge v = some v ∨ ¬ Γ.HasB v then 6 else 3
  have hnot_tri_iso : ∀ {v}, Γ.IsOnBTriangle v → ¬ isIsoV v := by
    rintro v ht ⟨a, b, hi, hvab⟩; rw [isIsolatedB_iff] at hi
    rcases (isOnBTriangle_iff Γ v).mp ht with ⟨_, _, _, _, _, h1, h2, _⟩
    rcases hvab with rfl | rfl
    · rw [hi.2.1] at h1; cases Option.some.inj h1; rw [hi.2.2] at h2; simp at h2
    · rw [hi.2.2] at h1; simp at h1
  have hnot_lp_iso : ∀ {v}, Γ.bEdge v = some v → ¬ isIsoV v := by
    rintro v hlp ⟨a, b, hi, hvab⟩; rw [isIsolatedB_iff] at hi
    rcases hvab with rfl | rfl
    · exact hi.1 (Option.some.inj (hlp.symm.trans hi.2.1))
    · rw [hlp] at hi; simp at hi
  have hnot_lp_tri : ∀ {v}, Γ.bEdge v = some v → ¬ Γ.IsOnBTriangle v := fun hlp ht ↦ by
    rcases (isOnBTriangle_iff Γ _).mp ht with ⟨_, _, hne, _, _, h1, _, _⟩
    rw [hlp] at h1; exact hne (Option.some.inj h1)
  have hfib : ∀ c : CompB Γ, ∑ v ∈ Finset.univ.filter (fun u ↦ compB Γ u = c), wt v = 6 := by
    intro c; rcases Quotient.exists_rep c with ⟨v, rfl⟩
    change ∑ u ∈ Finset.univ.filter (fun u ↦ compB Γ u = compB Γ v), wt u = 6
    by_cases htri : Γ.IsOnBTriangle v
    · rcases (isOnBTriangle_iff Γ v).mp htri with ⟨w, w', hvw, hww', hw'v, h1, h2, h3⟩
      have hs : Finset.univ.filter (fun u ↦ compB Γ u = compB Γ v) = {v, w, w'} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, compB_eq_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with rfl | hb | hb
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Γ.bEdge_inj hb h3))
          · rw [h1] at hb; exact Or.inr (Or.inl (Option.some.inj hb).symm)
        · rcases h with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inl h3)
      have htw : Γ.IsOnBTriangle w :=
        (isOnBTriangle_iff Γ w).mpr ⟨w', v, hww', hw'v, hvw, h2, h3, h1⟩
      have htw' : Γ.IsOnBTriangle w' :=
        (isOnBTriangle_iff Γ w').mpr ⟨v, w, hw'v, hvw, hww', h3, h1, h2⟩
      rw [hs, Finset.sum_insert (by simp [hvw, hw'v.symm]), Finset.sum_pair hww']
      simp [wt, htri, htw, htw']
    · by_cases his : isIsoV v
      · rcases his with ⟨a, b, hi0, hvab⟩
        rcases (isIsolatedB_iff Γ a b).mp hi0 with ⟨hab, hba, hbb⟩
        have hcab : compB Γ v = compB Γ a :=
          hvab.elim (· ▸ rfl) fun h ↦ (compB_eq_iff Γ v a).mpr (Or.inr (Or.inr (h ▸ hba)))
        have hs : Finset.univ.filter (fun u ↦ compB Γ u = compB Γ v) = {a, b} := by
          rw [hcab]; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, compB_eq_iff]
          refine ⟨fun h ↦ ?_, fun h ↦ h.elim Or.inl fun h ↦ Or.inr (Or.inr (h ▸ hba))⟩
          rcases h with rfl | hb | hb
          · exact Or.inl rfl
          · exfalso; have := Γ.bEdge_tri hb hba; rw [hbb] at this; simp at this
          · rw [hba] at hb; exact Or.inr (Option.some.inj hb).symm
        have hntA : ¬ Γ.IsOnBTriangle a := fun h ↦ hnot_tri_iso h ⟨a, b, hi0, Or.inl rfl⟩
        have hntB : ¬ Γ.IsOnBTriangle b := fun h ↦ hnot_tri_iso h ⟨a, b, hi0, Or.inr rfl⟩
        have hBa : Γ.HasB a := (hasB_iff Γ a).mpr (Or.inl (by simp [hba]))
        have hBb : Γ.HasB b := (hasB_iff Γ b).mpr (Or.inr ⟨a, hba⟩)
        rw [hs, Finset.sum_pair hab]; simp [wt, hntA, hntB, hba, hbb, hab.symm, hBa, hBb]
      · have hs : Finset.univ.filter (fun u ↦ compB Γ u = compB Γ v) = {v} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            compB_eq_iff]
          refine ⟨fun h ↦ ?_, Or.inl⟩
          rcases h with rfl | hb | hb
          · rfl
          · rcases Γ.bEdge_trichotomy hb with ⟨rfl, _⟩ | hi | ⟨w, h1, h2, h3, h4, h5⟩
            · rfl
            · exact absurd ⟨u, v, hi, Or.inr rfl⟩ his
            · exact absurd ((isOnBTriangle_iff Γ v).mpr ⟨w, u, h2, h3, h1, h4, h5, hb⟩) htri
          · rcases Γ.bEdge_trichotomy hb with ⟨rfl, _⟩ | hi | ⟨w, h1, h2, h3, h4, h5⟩
            · rfl
            · exact absurd ⟨v, u, hi, Or.inl rfl⟩ his
            · exact absurd ((isOnBTriangle_iff Γ v).mpr ⟨u, w, h1, h2, h3, hb, h4, h5⟩) htri
        have hsub : ∀ u, compB Γ u = compB Γ v → u = v := fun u hu ↦ by
          simpa using (hs ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩ : u ∈ ({v} : Finset V))
        have hlp_or : Γ.bEdge v = some v ∨ ¬ Γ.HasB v := by
          by_cases hlp : Γ.bEdge v = some v; · exact Or.inl hlp
          right; intro hB; rcases (hasB_iff Γ v).mp hB with hb | ⟨u, hbu⟩
          · rcases Option.isSome_iff_exists.mp hb with ⟨w, hbv⟩
            exact hlp (hsub w ((compB_eq_iff Γ w v).mpr (Or.inr (Or.inr hbv))) ▸ hbv)
          · exact hlp (hsub u ((compB_eq_iff Γ u v).mpr (Or.inr (Or.inl hbu))) ▸ hbu)
        rw [hs, Finset.sum_singleton]; simp [wt, htri, hlp_or]
  have hsum : 6 * Fintype.card (CompB Γ) = ∑ v : V, wt v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := compB Γ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.sum_congr rfl (fun c _ ↦ hfib c), Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  have hno : (Finset.univ.filter fun v : V ↦ ¬ Γ.HasB v).card = if Γ.HasB root then 0 else 1 := by
    have hred := (isReduced_iff Γ root).mp hΓ; by_cases hB : Γ.HasB root
    · simp only [hB, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v _ hno ↦ hno (if h : v = root then h ▸ hB else (hred.2 v h).2)
    · simp only [hB, ↓reduceIte]
      rw [show Finset.univ.filter (fun v : V ↦ ¬ Γ.HasB v) = {root} by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hv ↦ by_contra fun hne ↦ hv (hred.2 v hne).2, fun h ↦ h ▸ hB⟩,
        Finset.card_singleton]
  have hiso_card : (Finset.univ.filter isIsoV).card = 2 * Γ.combType.k₃ := by
    let S₁ := Finset.univ.filter fun v : V ↦ ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none
    let S₂ := Finset.univ.filter fun v : V ↦ ∃ u, u ≠ v ∧ Γ.bEdge u = some v ∧ Γ.bEdge v = none
    have hU : Finset.univ.filter isIsoV = S₁ ∪ S₂ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂,
        isIsoV, isIsolatedB_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, ⟨hab, hba, hbb⟩, rfl | rfl⟩
        · exact Or.inl ⟨b, hab.symm, hba, hbb⟩
        · exact Or.inr ⟨a, hab, hba, hbb⟩
      · rintro (⟨w, hne, hbv, hbw⟩ | ⟨u, hne, hbu, hbv⟩)
        · exact ⟨v, w, ⟨hne.symm, hbv, hbw⟩, Or.inl rfl⟩
        · exact ⟨u, v, ⟨hne, hbu, hbv⟩, Or.inr rfl⟩
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, hbv, _⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, _, _, hvn⟩; rw [hvn] at hbv; simp at hbv
    have h12 : S₁.card = S₂.card :=
      Finset.card_bij (fun v hv ↦ ((Finset.mem_filter.mp hv).2).choose)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v,
          ((Finset.mem_filter.mp hv).2).choose_spec.1.symm,
          ((Finset.mem_filter.mp hv).2).choose_spec.2.1,
          ((Finset.mem_filter.mp hv).2).choose_spec.2.2⟩)
        (fun v₁ hv₁ v₂ hv₂ h ↦ Γ.bEdge_inj ((Finset.mem_filter.mp hv₁).2).choose_spec.2.1
          (h ▸ ((Finset.mem_filter.mp hv₂).2).choose_spec.2.1))
        (fun w hw ↦ by
          rcases (Finset.mem_filter.mp hw).2 with ⟨u, hne, hbu, hbw⟩
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hne.symm, hbu, hbw⟩, ?_⟩
          have hs := ((Finset.mem_filter.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hne.symm,
            hbu, hbw⟩ : u ∈ S₁)).2).choose_spec.2.1
          exact Option.some.inj (hs.symm.trans hbu))
    have hk3 : Γ.combType.k₃ = S₁.card := by rw [combType_k₃]
    rw [hU, Finset.card_union_of_disjoint hdisj, ← h12, hk3]; omega
  have hptwt : ∀ v : V,
      ((1 : ℕ) = (if Γ.IsOnBTriangle v then 1 else 0) + (if isIsoV v then 1 else 0) +
        (if Γ.bEdge v = some v then 1 else 0) + (if ¬ Γ.HasB v then 1 else 0)) ∧
      (wt v = (if Γ.IsOnBTriangle v then 2 else 0) + (if isIsoV v then 3 else 0) +
        (if Γ.bEdge v = some v then 6 else 0) + (if ¬ Γ.HasB v then 6 else 0)) := fun v ↦ by
    have hclass : Γ.IsOnBTriangle v ∨ isIsoV v ∨ Γ.bEdge v = some v ∨ ¬ Γ.HasB v := by
      by_cases hB : Γ.HasB v
      · rcases (hasB_iff Γ v).mp hB with hb | ⟨u, hbu⟩
        · rcases Option.isSome_iff_exists.mp hb with ⟨w, hbv⟩
          rcases Γ.bEdge_trichotomy hbv with ⟨rfl, _⟩ | hi | ⟨w', h1, h2, h3, h4, h5⟩
          · exact Or.inr (Or.inr (Or.inl hbv))
          · exact Or.inr (Or.inl ⟨v, w, hi, Or.inl rfl⟩)
          · exact Or.inl ((isOnBTriangle_iff Γ v).mpr ⟨w, w', h1, h2, h3, hbv, h4, h5⟩)
        · rcases Γ.bEdge_trichotomy hbu with ⟨rfl, _⟩ | hi | ⟨w', h1, h2, h3, h4, h5⟩
          · exact Or.inr (Or.inr (Or.inl hbu))
          · exact Or.inr (Or.inl ⟨u, v, hi, Or.inr rfl⟩)
          · exact Or.inl ((isOnBTriangle_iff Γ v).mpr ⟨w', u, h2, h3, h1, h4, h5, hbu⟩)
      · exact Or.inr (Or.inr (Or.inr hB))
    have hB_t : Γ.IsOnBTriangle v → Γ.HasB v := fun ht ↦ by
      rcases (isOnBTriangle_iff Γ _).mp ht with ⟨_, _, _, _, _, hb1, _, _⟩
      exact (hasB_iff Γ _).mpr (Or.inl (by simp [hb1]))
    have hB_i : isIsoV v → Γ.HasB v := by
      rintro ⟨a, b, hi, rfl | rfl⟩ <;> rw [isIsolatedB_iff] at hi
      · exact (hasB_iff Γ v).mpr (Or.inl (by simp [hi.2.1]))
      · exact (hasB_iff Γ v).mpr (Or.inr ⟨a, hi.2.1⟩)
    have hB_l : Γ.bEdge v = some v → Γ.HasB v := fun h ↦ (hasB_iff Γ _).mpr (Or.inl (by simp [h]))
    rcases hclass with h | h | h | h
    · have h1 : ¬ isIsoV v := hnot_tri_iso h
      have h2 : Γ.bEdge v ≠ some v := fun hlp ↦ hnot_lp_tri hlp h
      simp [wt, h, h1, h2, hB_t h]
    · have h1 : ¬ Γ.IsOnBTriangle v := fun ht ↦ hnot_tri_iso ht h
      have h2 : Γ.bEdge v ≠ some v := fun hlp ↦ hnot_lp_iso hlp h
      simp [wt, h, h1, h2, hB_i h]
    · simp [wt, h, hnot_lp_tri h, hnot_lp_iso h, hB_l h]
    · have h1 : ¬ Γ.IsOnBTriangle v := fun ht ↦ h (hB_t ht)
      have h2 : ¬ isIsoV v := fun hi ↦ h (hB_i hi)
      have h3 : Γ.bEdge v ≠ some v := fun hl ↦ h (hB_l hl)
      simp [wt, h, h1, h2, h3]
  have s1 := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ ↦ (hptwt v).1
  have s2 := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ ↦ (hptwt v).2
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_ite, hiso_card, hno] at s1 s2
  rw [← hsum] at s2; rw [combType_n, bTriCount_def, combType_l₃, Nat.card_eq_fintype_card]; omega

/-- Vertex-count identity for $a$-edges in a finite `PSL`-reduced graph. -/
theorem combType_a_count [Fintype V] (Γ : PSLGraph V) (root : V) (hΓ : Γ.IsReduced root)
    [Decidable (Γ.HasA root)] :
    2 * Γ.combType.k₂ + Γ.combType.l₂ + (if Γ.HasA root then 0 else 1) = Γ.combType.n :=
  (a_comp_counts Γ root hΓ).1

/-- Vertex-count identity for $b$-edges in a finite `PSL`-reduced graph. -/
theorem combType_b_count [Fintype V] (Γ : PSLGraph V) (root : V) (hΓ : Γ.IsReduced root)
    [Decidable (Γ.HasB root)] :
    3 * Γ.bTriCount + 2 * Γ.combType.k₃ + Γ.combType.l₃ + (if Γ.HasB root then 0 else 1) =
      Γ.combType.n :=
  (b_comp_counts Γ root hΓ).1

/-- A finite `PSL`-reduced graph with $n \ge 2$ that is not `PSL`-cyclically reduced has root
incident to either an $a$-edge or a $b$-edge, but not both. -/
theorem hasA_xor_hasB_of_not_cr [Fintype V] (Γ : PSLGraph V) (root : V) (hΓ : Γ.IsReduced root)
    (h2 : 2 ≤ Γ.combType.n) (hncr : ¬ Γ.IsCyclicallyReduced) :
    (Γ.HasA root ∧ ¬ Γ.HasB root) ∨ (¬ Γ.HasA root ∧ Γ.HasB root) := by
  classical
  have hred := (isReduced_iff Γ root).mp hΓ
  have hnot_both : ¬ (Γ.HasA root ∧ Γ.HasB root) := fun hAB ↦ hncr <|
    (isCyclicallyReduced_iff Γ).mpr ⟨hred.1, fun v ↦ if h : v = root then h ▸ hAB else hred.2 v h⟩
  have hsome : Γ.HasA root ∨ Γ.HasB root := by
    obtain ⟨v, hne⟩ : ∃ v : V, v ≠ root := by
      rw [combType_n] at h2
      rcases Fintype.exists_ne_of_one_lt_card h2 root with ⟨v, hv⟩; exact ⟨v, hv⟩
    rcases Relation.ReflTransGen.cases_head (((isConnected_iff Γ).mp hred.1).2 root v) with
      rfl | ⟨w, hgw, _⟩
    · exact absurd rfl hne
    · rw [adj_def] at hgw; rcases hgw with ha | hb | hbi
      · exact Or.inl ((hasA_iff Γ root).mpr (by simp [ha]))
      · exact Or.inr ((hasB_iff Γ root).mpr (Or.inl (by simp [hb])))
      · exact Or.inr ((hasB_iff Γ root).mpr (Or.inr ⟨w, hbi⟩))
  rcases hsome with hA | hB
  · exact Or.inl ⟨hA, fun hB ↦ hnot_both ⟨hA, hB⟩⟩
  · exact Or.inr ⟨fun hA ↦ hnot_both ⟨hA, hB⟩, hB⟩

/-- A loopless `PSL`-cyclically reduced finite graph has even size $n = 2 k_2$. -/
theorem even_size_of_free_cr [Fintype V] (Γ : PSLGraph V) (root : V) (hΓ : Γ.IsReduced root)
    (hcr : Γ.IsCyclicallyReduced) (hl₂ : Γ.combType.l₂ = 0) (_hl₃ : Γ.combType.l₃ = 0) :
    2 ∣ Γ.combType.n ∧ Γ.combType.n = 2 * Γ.combType.k₂ := by
  classical
  have hA := combType_a_count Γ root hΓ
  simp only [(((isCyclicallyReduced_iff Γ).mp hcr).2 root).1, ↓reduceIte, hl₂, add_zero] at hA
  exact ⟨⟨Γ.combType.k₂, hA.symm⟩, hA.symm⟩

/-- A loopless `PSL`-cyclically reduced finite graph with $k_3 = 0$ has $6 \mid n$ and
combinatorial type $(n, n/2, 0, 0, 0)$. -/
theorem free_finiteIndex_combType [Fintype V] (Γ : PSLGraph V) (root : V) (hΓ : Γ.IsReduced root)
    (hcr : Γ.IsCyclicallyReduced) (hk₃ : Γ.combType.k₃ = 0) (hl₂ : Γ.combType.l₂ = 0)
    (hl₃ : Γ.combType.l₃ = 0) :
    6 ∣ Γ.combType.n ∧ Γ.combType = ⟨Γ.combType.n, Γ.combType.n / 2, 0, 0, 0⟩ := by
  classical
  have hA := combType_a_count Γ root hΓ; have hB := combType_b_count Γ root hΓ
  have hr := ((isCyclicallyReduced_iff Γ).mp hcr).2 root
  simp only [hr.1, hr.2, ↓reduceIte, hk₃, hl₂, hl₃, mul_zero, add_zero] at hA hB
  exact ⟨⟨Γ.combType.n / 6, by omega⟩, by ext <;> simp [hk₃, hl₂, hl₃]; omega⟩

/-! ### 2. Spanning Tree of the Bipartite Component Graph & Kurosh Decomposition -/

private abbrev BNode (Γ : PSLGraph V) := CompA Γ ⊕ CompB Γ
private def bNodeIsA {Γ : PSLGraph V} : BNode Γ → Bool | .inl _ => true | .inr _ => false
private def bEndA (Γ : PSLGraph V) (v : V) : BNode Γ := .inl (compA Γ v)
private def bEndB (Γ : PSLGraph V) (v : V) : BNode Γ := .inr (compB Γ v)
private def bInc (Γ : PSLGraph V) (w : BNode Γ) (v : V) : Prop :=
  w = bEndA Γ v ∨ w = bEndB Γ v

private noncomputable def stepIn (Γ : PSLGraph V) (w : BNode Γ) (u v : V) : List Letter := by
  classical exact if u = v then [] else match w with
    | .inl _ => [.a]
    | .inr _ => if Γ.bEdge u = some v then [.b] else [.bInv]

private lemma stepIn_self (Γ : PSLGraph V) (w : BNode Γ) (u : V) : stepIn Γ w u u = [] := by
  classical simp [stepIn]

private lemma stepIn_ne {Γ : PSLGraph V} {w : BNode Γ} {u v : V}
    (hu : bInc Γ w u) (hv : bInc Γ w v) (hne : u ≠ v) :
    ∃ l : Letter, stepIn Γ w u v = [l] ∧ l.isA = bNodeIsA w ∧ Γ.step u l = some v := by
  classical cases w with
  | inl c =>
    have ha : Γ.aEdge u = some v := by
      rcases hu with h1 | h1 <;> rcases hv with h2 | h2
      · exact ((compA_eq_iff Γ u v).mp (Sum.inl.inj (h1.symm.trans h2))).resolve_left hne
      all_goals simp [bEndA, bEndB] at h1 h2
    exact ⟨.a, by simp [stepIn, hne], Letter.isA_a, by rwa [step_a]⟩
  | inr c =>
    have hb : Γ.bEdge u = some v ∨ Γ.bEdge v = some u := by
      rcases hu with h1 | h1 <;> rcases hv with h2 | h2
      · simp [bEndA] at h1
      · simp [bEndA] at h1
      · simp [bEndA] at h2
      · exact ((compB_eq_iff Γ u v).mp (Sum.inr.inj (h1.symm.trans h2))).resolve_left hne
    by_cases h1 : Γ.bEdge u = some v
    · exact ⟨.b, by simp [stepIn, hne, h1], Letter.isA_b, by rwa [step_b]⟩
    · exact ⟨.bInv, by simp [stepIn, hne, h1], Letter.isA_bInv,
        (Γ.step_bInv_eq_some_iff u v).mpr (hb.resolve_left h1)⟩

private lemma stepIn_walk {Γ : PSLGraph V} {w : BNode Γ} {u v : V}
    (hu : bInc Γ w u) (hv : bInc Γ w v) : Γ.walk u (stepIn Γ w u v) = some v := by
  by_cases h : u = v; · subst h; rw [stepIn_self, walk_nil]
  · rcases stepIn_ne hu hv h with ⟨l, hs, _, hst⟩
    rw [hs, walk_cons, hst, Option.bind_some, walk_nil]

private lemma evalWord_stepIn_a {Γ : PSLGraph V} {x u v : V}
    (hx : bInc Γ (bEndA Γ u) x) (ha : Γ.aEdge u = some v) (hne : u ≠ v) :
    evalWord (stepIn Γ (bEndA Γ u) x u) * genA = evalWord (stepIn Γ (bEndA Γ u) x v) := by
  classical
  have h1 : x = u ∨ Γ.aEdge x = some u := by
    rcases hx with h | h
    · exact (compA_eq_iff Γ x u).mp (Sum.inl.inj h.symm)
    · simp [bEndA, bEndB] at h
  rcases h1 with rfl | hxu
  · simp [stepIn, hne, bEndA]
  · have hxv : x = v := Option.some.inj ((Γ.aEdge_symm hxu).symm.trans ha)
    subst hxv; simp [stepIn, Ne.symm hne, bEndA, genA_mul_self]

private lemma evalWord_stepIn_b {Γ : PSLGraph V} {x u v : V}
    (hx : bInc Γ (bEndB Γ u) x) (hb : Γ.bEdge u = some v) (hne : u ≠ v) :
    evalWord (stepIn Γ (bEndB Γ u) x u) * genB = evalWord (stepIn Γ (bEndB Γ u) x v) := by
  classical
  have h1 : x = u ∨ Γ.bEdge x = some u ∨ Γ.bEdge u = some x := by
    rcases hx with h | h
    · simp [bEndA, bEndB] at h
    · exact (compB_eq_iff Γ x u).mp (Sum.inr.inj h.symm)
  rcases h1 with rfl | hxu | hux
  · simp [stepIn, hne, hb, bEndB]
  · have hxv : x ≠ v := fun h ↦ by
      subst h; exact hne (Option.some.inj ((Γ.bEdge_tri hxu hb).symm.trans hxu)).symm
    have hnb : Γ.bEdge x ≠ some v := fun h ↦ hne (Option.some.inj (hxu.symm.trans h))
    have hne' : x ≠ u := fun h ↦ by subst h; exact hne (Option.some.inj (hxu.symm.trans hb))
    simp only [stepIn, bEndB, hne', hxu, hxv, hne, Option.some.injEq, ↓reduceIte,
      evalWord_cons, evalWord_nil, evalLetter_bInv, evalLetter_b, mul_one, genB_inv, sq]
  · have hxv : x = v := Option.some.inj (hux.symm.trans hb); subst hxv
    have hnb : Γ.bEdge x ≠ some u := fun h ↦
      hne (Option.some.inj ((Γ.bEdge_tri hb h).symm.trans hb))
    simp only [stepIn, bEndB, Ne.symm hne, hnb, ↓reduceIte, evalWord_cons, evalWord_nil,
      evalLetter_bInv, mul_one, inv_mul_cancel]

private structure BTree (Γ : PSLGraph V) (root : V) where
  edges : Finset V
  depth : BNode Γ → ℕ
  parent : BNode Γ → BNode Γ
  parEdge : BNode Γ → V
  root_mem : root ∈ edges
  card_edges : edges.card + 1 = Nat.card (BNode Γ)
  depth_root : depth (bEndA Γ root) = 0
  parent_depth : ∀ w, w ≠ bEndA Γ root → depth (parent w) < depth w
  parEdge_mem : ∀ w, w ≠ bEndA Γ root → parEdge w ∈ edges
  parEdge_inc : ∀ w, w ≠ bEndA Γ root →
    bInc Γ w (parEdge w) ∧ bInc Γ (parent w) (parEdge w) ∧ w ≠ parent w
  edge_eq_parEdge : ∀ v ∈ edges,
    (bEndA Γ v = parent (bEndB Γ v) ∧ parEdge (bEndB Γ v) = v) ∨
    (bEndA Γ v ≠ bEndA Γ root ∧ bEndB Γ v = parent (bEndA Γ v) ∧ parEdge (bEndA Γ v) = v)

private lemma exists_bTree [Finite V] (Γ : PSLGraph V) (root : V) (hΓ : Γ.IsReduced root) :
    Nonempty (BTree Γ root) := by
  classical
  let _instFV : Fintype V := Fintype.ofFinite V
  let _instFA : Fintype (CompA Γ) := Quotient.fintype (setoidA Γ)
  let _instFB : Fintype (CompB Γ) := Quotient.fintype (setoidB Γ)
  let w₀ := bEndA Γ root; let w₁ := bEndB Γ root
  have h01 : w₀ ≠ w₁ := by simp [w₀, w₁, bEndA, bEndB]
  let Inv (R : Finset (BNode Γ)) (E : Finset V) (d : BNode Γ → ℕ)
      (p : BNode Γ → BNode Γ) (pe : BNode Γ → V) : Prop :=
    w₀ ∈ R ∧ root ∈ E ∧ E.card + 1 = R.card ∧ d w₀ = 0 ∧
    (∀ w ∈ R, w ≠ w₀ → p w ∈ R ∧ d (p w) < d w ∧ pe w ∈ E ∧
      bInc Γ w (pe w) ∧ bInc Γ (p w) (pe w) ∧ w ≠ p w) ∧
    (∀ v ∈ E, bEndA Γ v ∈ R ∧ bEndB Γ v ∈ R ∧
      ((bEndA Γ v = p (bEndB Γ v) ∧ pe (bEndB Γ v) = v) ∨
       (bEndA Γ v ≠ w₀ ∧ bEndB Γ v = p (bEndA Γ v) ∧ pe (bEndA Γ v) = v)))
  suffices h : ∀ k (R : Finset (BNode Γ)) (E : Finset V) (d p pe),
      Fintype.card (BNode Γ) - R.card = k → Inv R E d p pe → Nonempty (BTree Γ root) from
    h (Fintype.card (BNode Γ) - 2) {w₀, w₁} {root} (fun w ↦ if w = w₁ then 1 else 0)
      (fun _ ↦ w₀) (fun _ ↦ root) (by rw [Finset.card_pair h01])
      ⟨by simp, by simp, by rw [Finset.card_singleton, Finset.card_pair h01], by simp [h01],
       fun w hw hne ↦ by
         have hww : w = w₁ := (Finset.mem_insert.mp hw).resolve_left hne |> Finset.mem_singleton.mp
         subst hww; exact ⟨by simp, by simp [h01], by simp, Or.inr rfl, Or.inl rfl, h01.symm⟩,
       fun v hv ↦ by
         have hvr : v = root := Finset.mem_singleton.mp hv; subst hvr
         exact ⟨by simp [w₀], by simp [w₁], Or.inl ⟨rfl, rfl⟩⟩⟩
  intro k; induction k with
  | zero =>
    intro R E d p pe hk hI
    have hRu : R = Finset.univ := Finset.eq_univ_of_card R (by have := Finset.card_le_univ R; omega)
    refine ⟨⟨E, d, p, pe, hI.2.1,
      by rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hRu]; exact hI.2.2.1,
      hI.2.2.2.1, fun w hne ↦ (hI.2.2.2.2.1 w (hRu ▸ Finset.mem_univ w) hne).2.1,
      fun w hne ↦ (hI.2.2.2.2.1 w (hRu ▸ Finset.mem_univ w) hne).2.2.1,
      fun w hne ↦ (hI.2.2.2.2.1 w (hRu ▸ Finset.mem_univ w) hne).2.2.2,
      fun v hv ↦ (hI.2.2.2.2.2 v hv).2.2⟩⟩
  | succ k ih =>
    intro R E d p pe hk hI
    obtain ⟨x, hxR⟩ : ∃ x : BNode Γ, x ∉ R := by
      by_contra hall; push Not at hall
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hk; omega
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V, bInc Γ x v₁ := by
      cases x with
      | inl c => rcases Quotient.exists_rep c with ⟨v, rfl⟩; exact ⟨v, Or.inl rfl⟩
      | inr c => rcases Quotient.exists_rep c with ⟨v, rfl⟩; exact ⟨v, Or.inr rfl⟩
    have hstep : ∃ (v : V) (u w : BNode Γ), u ∈ R ∧ w ∉ R ∧ bInc Γ u v ∧ bInc Γ w v := by
      have hfind : ∀ {a b : V}, Relation.ReflTransGen Γ.Adj a b →
          (bEndA Γ a ∈ R ∧ bEndB Γ a ∈ R) → ¬ (bEndA Γ b ∈ R ∧ bEndB Γ b ∈ R) →
          ∃ (v : V) (u w : BNode Γ), u ∈ R ∧ w ∉ R ∧ bInc Γ u v ∧ bInc Γ w v := by
        intro a b hr; induction hr with
        | refl => exact fun h1 h2 ↦ absurd h1 h2
        | @tail y z _ hyz ih' =>
          intro ha hz; by_cases hy : bEndA Γ y ∈ R ∧ bEndB Γ y ∈ R
          · rw [adj_def] at hyz; rcases hyz with hA | hB | hB
            · have heq : bEndA Γ z = bEndA Γ y :=
                congr_arg Sum.inl ((compA_eq_iff Γ z y).mpr (Or.inr (Γ.aEdge_symm hA)))
              exact ⟨z, bEndA Γ z, bEndB Γ z, heq ▸ hy.1, fun h ↦ hz ⟨heq ▸ hy.1, h⟩,
                Or.inl rfl, Or.inr rfl⟩
            · have heq : bEndB Γ z = bEndB Γ y :=
                congr_arg Sum.inr ((compB_eq_iff Γ z y).mpr (Or.inr (Or.inr hB)))
              exact ⟨z, bEndB Γ z, bEndA Γ z, heq ▸ hy.2, fun h ↦ hz ⟨h, heq ▸ hy.2⟩,
                Or.inr rfl, Or.inl rfl⟩
            · have heq : bEndB Γ z = bEndB Γ y :=
                congr_arg Sum.inr ((compB_eq_iff Γ z y).mpr (Or.inr (Or.inl hB)))
              exact ⟨z, bEndB Γ z, bEndA Γ z, heq ▸ hy.2, fun h ↦ hz ⟨h, heq ▸ hy.2⟩,
                Or.inr rfl, Or.inl rfl⟩
          · exact ih' ha hy
      exact hfind (((isConnected_iff Γ).mp ((isReduced_iff Γ root).mp hΓ).1).2 root v₁)
        ⟨hI.1, (hI.2.2.2.2.2 root hI.2.1).2.1⟩ (fun h ↦ hxR (hv₁.elim (· ▸ h.1) (· ▸ h.2)))
    rcases hstep with ⟨v, u, w, huR, hwR, huv, hwv⟩
    have hvE : v ∉ E :=
      fun hv ↦ hwR (hwv.elim (· ▸ (hI.2.2.2.2.2 v hv).1) (· ▸ (hI.2.2.2.2.2 v hv).2.1))
    have hww0 : w ≠ w₀ := fun h ↦ hwR (h ▸ hI.1)
    have huw : w ≠ u := fun h ↦ hwR (h ▸ huR)
    refine ih (insert w R) (insert v E) (Function.update d w (d u + 1)) (Function.update p w u)
      (Function.update pe w v) (by rw [Finset.card_insert_of_notMem hwR]; omega)
      ⟨Finset.mem_insert_of_mem hI.1, Finset.mem_insert_of_mem hI.2.1,
       by rw [Finset.card_insert_of_notMem hvE, Finset.card_insert_of_notMem hwR, hI.2.2.1],
       by simp [hww0.symm, hI.2.2.2.1], ?_, ?_⟩
    · intro z hzR hzne; rcases Finset.mem_insert.mp hzR with rfl | hz
      · exact ⟨Finset.mem_insert_of_mem (by simp [huR]), by simp [huw.symm],
          by simp, by simp [hwv], by simp [huv], by simp [huw]⟩
      · have hzw : z ≠ w := fun h ↦ hwR (h ▸ hz); have h1 := hI.2.2.2.2.1 z hz hzne
        have hpw : p z ≠ w := fun h ↦ hwR (h ▸ h1.1)
        exact ⟨Finset.mem_insert_of_mem (by simp [hzw, h1.1]), by simp [hzw, hpw, h1.2.1],
          Finset.mem_insert_of_mem (by simp [hzw, h1.2.2.1]), by simp [hzw, h1.2.2.2.1],
          by simp [hzw, h1.2.2.2.2.1], by simp [hzw, h1.2.2.2.2.2]⟩
    · intro z hzE; rcases Finset.mem_insert.mp hzE with rfl | hz
      · rcases huv with rfl | rfl <;> rcases hwv with rfl | rfl
        · exact absurd rfl huw
        · exact ⟨Finset.mem_insert_of_mem huR, Finset.mem_insert_self _ R,
            Or.inl ⟨by simp, by simp⟩⟩
        · exact ⟨Finset.mem_insert_self _ R, Finset.mem_insert_of_mem huR,
            Or.inr ⟨hww0, by simp, by simp⟩⟩
        · exact absurd rfl huw
      · have h1 := hI.2.2.2.2.2 z hz
        have hAw : bEndA Γ z ≠ w := fun h ↦ hwR (h ▸ h1.1)
        have hBw : bEndB Γ z ≠ w := fun h ↦ hwR (h ▸ h1.2.1)
        refine ⟨Finset.mem_insert_of_mem h1.1, Finset.mem_insert_of_mem h1.2.1, ?_⟩
        rcases h1.2.2 with ⟨hp, hpe⟩ | ⟨hne0, hp, hpe⟩
        · exact Or.inl ⟨by simp [hBw, hp], by simp [hBw, hpe]⟩
        · exact Or.inr ⟨hne0, by simp [hAw, hp], by simp [hAw, hpe]⟩

private noncomputable def BTree.base {Γ : PSLGraph V} {root : V} (T : BTree Γ root)
    (w : BNode Γ) : V := by classical exact if w = bEndA Γ root then root else T.parEdge w

private lemma BTree.base_inc {Γ : PSLGraph V} {root : V} (T : BTree Γ root) (w : BNode Γ) :
    bInc Γ w (T.base w) := by
  classical dsimp only [BTree.base]; split_ifs with h
  · exact Or.inl h
  · exact (T.parEdge_inc w h).1

private lemma BTree.base_mem_edges {Γ : PSLGraph V} {root : V} (T : BTree Γ root) (w : BNode Γ) :
    T.base w ∈ T.edges := by
  classical dsimp only [BTree.base]; split_ifs with h
  · exact T.root_mem
  · exact T.parEdge_mem w h

private lemma BTree.bLoop_mem_edges {Γ : PSLGraph V} {root : V} (T : BTree Γ root)
    {v : V} (hv : Γ.bEdge v = some v) : v ∈ T.edges := by
  have hne : bEndB Γ v ≠ bEndA Γ root := by simp [bEndA, bEndB]
  have hu : T.parEdge (bEndB Γ v) = v := by
    rcases (T.parEdge_inc (bEndB Γ v) hne).1 with h | h
    · simp [bEndA, bEndB] at h
    · rcases (compB_eq_iff Γ v _).mp (Sum.inr.inj h) with h | hb | hb
      · exact h.symm
      · rw [hv] at hb; exact (Option.some.inj hb).symm
      · exact Γ.bEdge_inj hb hv
  rw [← hu]; exact T.parEdge_mem (bEndB Γ v) hne

private noncomputable def BTree.path {Γ : PSLGraph V} {root : V} (T : BTree Γ root)
    (w : BNode Γ) : List Letter := by
  classical exact if h : w = bEndA Γ root then []
    else T.path (T.parent w) ++ stepIn Γ (T.parent w) (T.base (T.parent w)) (T.parEdge w)
termination_by T.depth w
decreasing_by exact T.parent_depth w h

private lemma BTree.path_root {Γ : PSLGraph V} {root : V} (T : BTree Γ root) :
    T.path (bEndA Γ root) = [] := by classical rw [BTree.path]; simp

private lemma BTree.path_ne {Γ : PSLGraph V} {root : V} (T : BTree Γ root) {w : BNode Γ}
    (h : w ≠ bEndA Γ root) : T.path w =
      T.path (T.parent w) ++ stepIn Γ (T.parent w) (T.base (T.parent w)) (T.parEdge w) := by
  classical rw [BTree.path]; simp [h]

private lemma BTree.path_walk {Γ : PSLGraph V} {root : V} (T : BTree Γ root) (w : BNode Γ) :
    Γ.walk root (T.path w) = some (T.base w) := by
  suffices ∀ d (w : BNode Γ), T.depth w = d → Γ.walk root (T.path w) = some (T.base w) from
    this (T.depth w) w rfl
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hd; by_cases h0 : w = bEndA Γ root
    · subst h0; rw [T.path_root]; classical simp [BTree.base]
    · have ihp := ih (T.depth (T.parent w)) (hd ▸ T.parent_depth w h0) (T.parent w) rfl
      have hbase_w : T.base w = T.parEdge w := by classical simp [BTree.base, h0]
      rw [T.path_ne h0, walk_append, ihp, Option.bind_some, hbase_w]
      exact stepIn_walk (T.base_inc _) (T.parEdge_inc w h0).2.1

private noncomputable def BTree.fullPath {Γ : PSLGraph V} {root : V} (T : BTree Γ root)
    (w : BNode Γ) (v : V) : List Letter := T.path w ++ stepIn Γ w (T.base w) v

private lemma BTree.fullPath_eq_of_mem_edges {Γ : PSLGraph V} {root : V} (T : BTree Γ root)
    {v : V} (hv : v ∈ T.edges) : T.fullPath (bEndA Γ v) v = T.fullPath (bEndB Γ v) v := by
  rcases T.edge_eq_parEdge v hv with ⟨hp, hpe⟩ | ⟨hne, hp, hpe⟩
  · have hne : bEndB Γ v ≠ bEndA Γ root := by simp [bEndA, bEndB]
    have hbase : T.base (bEndB Γ v) = v := by classical simp [BTree.base, hne, hpe]
    rw [BTree.fullPath, BTree.fullPath, hbase, stepIn_self, List.append_nil, T.path_ne hne,
      ← hp, hpe]
  · have hbase : T.base (bEndA Γ v) = v := by classical simp [BTree.base, hne, hpe]
    rw [BTree.fullPath, BTree.fullPath, hbase, stepIn_self, List.append_nil, T.path_ne hne,
      ← hp, hpe]

private lemma BTree.fullPath_walk {Γ : PSLGraph V} {root : V} (T : BTree Γ root)
    {w : BNode Γ} {v : V} (hinc : bInc Γ w v) : Γ.walk root (T.fullPath w v) = some v := by
  rw [BTree.fullPath, walk_append, T.path_walk w, Option.bind_some]
  exact stepIn_walk (T.base_inc w) hinc

private noncomputable def walkEval {G : Type*} [Group G] (Γ : PSLGraph V)
    (sg : V → Letter → V → G) : V → List Letter → G
  | _, [] => 1
  | u, l :: t => match Γ.step u l with | some v => sg u l v * walkEval Γ sg v t | none => 1

private lemma walkEval_append {G : Type*} [Group G] (Γ : PSLGraph V) (sg : V → Letter → V → G)
    {u x : V} {w₁ w₂ : List Letter} (h : Γ.walk u w₁ = some x) :
    walkEval Γ sg u (w₁ ++ w₂) = walkEval Γ sg u w₁ * walkEval Γ sg x w₂ := by
  induction w₁ generalizing u with
  | nil => rw [walk_nil, Option.some.injEq] at h; subst h; simp [walkEval]
  | cons l t ih =>
    rw [walk_cons] at h; rcases Option.bind_eq_some_iff.mp h with ⟨v, hs, ht⟩
    simp only [List.cons_append, walkEval, hs, ih ht, mul_assoc]

private lemma walkEval_invWord {G : Type*} [Group G] (Γ : PSLGraph V) (sg : V → Letter → V → G)
    (hinv : ∀ {u v : V} {l : Letter}, Γ.step u l = some v → sg u l v * sg v l.inv u = 1)
    {u v : V} {w : List Letter} (h : Γ.walk u w = some v) :
    walkEval Γ sg v (invWord w) = (walkEval Γ sg u w)⁻¹ := by
  induction w generalizing u v with
  | nil => rw [walk_nil, Option.some.injEq] at h; subst h; simp [walkEval]
  | cons l t ih =>
    rw [walk_cons] at h; rcases Option.bind_eq_some_iff.mp h with ⟨x, hs, ht⟩
    rw [invWord_cons, walkEval_append Γ sg (Γ.walk_invWord ht), ih ht]
    simp only [walkEval, hs, Γ.step_eq_some_inv hs, mul_one, mul_inv_rev]
    congr 1; exact eq_inv_of_mul_eq_one_right (hinv hs)

private lemma exists_adj_same_isA : ∀ (w : List Letter), ¬ IsGeodesic w →
    ∃ p l₁ l₂ q, w = p ++ l₁ :: l₂ :: q ∧ l₁.isA = l₂.isA
  | [], h => absurd isGeodesic_nil h
  | [l], h => absurd ((isGeodesic_def [l]).mpr (List.isChain_singleton l)) h
  | l₁ :: l₂ :: q, h => by
    rw [isGeodesic_def, List.isChain_cons_cons] at h
    by_cases h12 : l₁.isA = l₂.isA
    · exact ⟨[], l₁, l₂, q, rfl, h12⟩
    · rcases exists_adj_same_isA (l₂ :: q) (fun ht ↦ h ⟨h12, (isGeodesic_def _).mp ht⟩) with
        ⟨p, x₁, x₂, r, hp, hx⟩
      exact ⟨l₁ :: p, x₁, x₂, r, by rw [List.cons_append, ← hp], hx⟩

private lemma walkEval_eq_geod {G : Type*} [Group G] (Γ : PSLGraph V) (sg : V → Letter → V → G)
    (hinv : ∀ {u v : V} {l : Letter}, Γ.step u l = some v → sg u l v * sg v l.inv u = 1)
    (hmerge : ∀ {u v z : V} {l : Letter}, (l = .b ∨ l = .bInv) →
      Γ.step u l = some v → Γ.step v l = some z →
      Γ.step u l.inv = some z ∧ sg u l v * sg v l z = sg u l.inv z)
    {u v : V} {w : List Letter} (hw : Γ.walk u w = some v) :
    walkEval Γ sg u w = walkEval Γ sg u (geodesicEquiv (evalWord w)).1 := by
  suffices ∀ n (w : List Letter) (u v : V), w.length = n → Γ.walk u w = some v →
      walkEval Γ sg u w = walkEval Γ sg u (geodesicEquiv (evalWord w)).1 from
    this w.length w u v rfl hw
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w u v hn hw
    by_cases hgeod : IsGeodesic w
    · rw [geodesicEquiv_evalWord w hgeod]
    · rcases exists_adj_same_isA w hgeod with ⟨p, l₁, l₂, q, rfl, h12⟩
      rw [walk_append] at hw; rcases Option.bind_eq_some_iff.mp hw with ⟨x₁, hp, hrest⟩
      rw [walk_cons] at hrest; rcases Option.bind_eq_some_iff.mp hrest with ⟨x₂, hs1, hrest2⟩
      rw [walk_cons] at hrest2; rcases Option.bind_eq_some_iff.mp hrest2 with ⟨x₃, hs2, hq⟩
      by_cases hi : l₂ = l₁.inv
      · subst hi; have hx13 : x₁ = x₃ := Option.some.inj ((Γ.step_eq_some_inv hs1).symm.trans hs2)
        subst hx13
        have hw' : Γ.walk u (p ++ q) = some v := by rw [walk_append, hp, Option.bind_some, hq]
        have hev : evalWord (p ++ l₁ :: l₁.inv :: q) = evalWord (p ++ q) := by
          simp only [evalWord_append, evalWord_cons, evalLetter_inv, ← mul_assoc,
            mul_inv_cancel_right]
        rw [hev, ← ih (p ++ q).length (by simp at hn ⊢; omega) (p ++ q) u v rfl hw',
          walkEval_append Γ sg hp, walkEval_append Γ sg hp]
        simp only [walkEval, hs1, hs2, ← mul_assoc]
        rw [mul_assoc (walkEval Γ sg u p), hinv hs1, mul_one]
      · have hl : l₁ = l₂ ∧ (l₂ = .b ∨ l₂ = .bInv) := by cases l₁ <;> cases l₂ <;> simp_all
        rcases hl with ⟨rfl, hlb⟩; rcases hmerge hlb hs1 hs2 with ⟨hsm, hsgm⟩
        have hw' : Γ.walk u (p ++ l₁.inv :: q) = some v := by
          rw [walk_append, hp, Option.bind_some, walk_cons, hsm, Option.bind_some, hq]
        have hmul : evalLetter l₁ * evalLetter l₁ = evalLetter l₁.inv := by
          rcases hlb with rfl | rfl
          · rw [evalLetter_b, Letter.inv_b, evalLetter_bInv, genB_inv, sq]
          · rw [evalLetter_bInv, Letter.inv_bInv, evalLetter_b, genB_inv]
            calc (genB ^ 2) * (genB ^ 2) = genB ^ 3 * genB := by group
              _ = genB := by rw [genB_cube, one_mul]
        have hev : evalWord (p ++ l₁ :: l₁ :: q) = evalWord (p ++ l₁.inv :: q) := by
          rw [evalWord_append, evalWord_append, evalWord_cons, evalWord_cons, evalWord_cons,
            ← mul_assoc (evalLetter l₁), hmul]
        rw [hev, ← ih (p ++ l₁.inv :: q).length (by simp at hn ⊢; omega) (p ++ l₁.inv :: q)
          u v rfl hw', walkEval_append Γ sg hp, walkEval_append Γ sg hp]
        simp only [walkEval, hs1, hs2, hsm, ← mul_assoc]; rw [mul_assoc (walkEval Γ sg u p), hsgm]

private abbrev ofA_hom (σ : IsomType) (i : Fin σ.l₂) :
    Multiplicative (ZMod 2) →* ModelGroup σ :=
  Monoid.CoprodI.of (M := ModelFactor σ) (i := .inl i)

private abbrev ofB_hom (σ : IsomType) (j : Fin σ.l₃) :
    Multiplicative (ZMod 3) →* ModelGroup σ :=
  Monoid.CoprodI.of (M := ModelFactor σ) (i := .inr (.inl j))

private abbrev ofF_hom (σ : IsomType) : FreeGroup (Fin σ.r) →* ModelGroup σ :=
  Monoid.CoprodI.of (M := ModelFactor σ) (i := .inr (.inr ()))

private lemma acceptedSubgroup_hasIsomType [Fintype V] (Γ : PSLGraph V) (root : V)
    (hΓ : Γ.IsReduced root) [Decidable (Γ.HasA root)] [Decidable (Γ.HasB root)] :
    ∃ r : ℕ, HasIsomType (acceptedSubgroup Γ root hΓ) ⟨Γ.combType.l₂, Γ.combType.l₃, r⟩ ∧
      6 * r + 2 * Γ.combType.k₃ + 3 * Γ.combType.l₂ + 4 * Γ.combType.l₃ +
        (if Γ.HasA root then 0 else 3) + (if Γ.HasB root then 0 else 4) = Γ.combType.n + 6 := by
  classical
  let _instFA : Fintype (CompA Γ) := Quotient.fintype (setoidA Γ)
  let _instFB : Fintype (CompB Γ) := Quotient.fintype (setoidB Γ)
  obtain ⟨T⟩ := exists_bTree Γ root hΓ
  let r : ℕ := (Finset.univ \ T.edges).card
  let σ : IsomType := ⟨Γ.combType.l₂, Γ.combType.l₃, r⟩
  let eA : Fin σ.l₂ ≃ { v : V // Γ.aEdge v = some v } :=
    (Fintype.equivFinOfCardEq (by dsimp only [σ]; rw [Fintype.card_subtype, combType_l₂])).symm
  let eB : Fin σ.l₃ ≃ { v : V // Γ.bEdge v = some v } :=
    (Fintype.equivFinOfCardEq (by dsimp only [σ]; rw [Fintype.card_subtype, combType_l₃])).symm
  let eF : Fin r ≃ { v : V // v ∉ T.edges } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; congr 1; ext v; simp)).symm
  let pA (v : V) : PSL(2, ℤ) := evalWord (T.fullPath (bEndA Γ v) v)
  let pB (v : V) : PSL(2, ℤ) := evalWord (T.fullPath (bEndB Γ v) v)
  have hmem_conj : ∀ {v : V} {p : List Letter} {l : Letter}, Γ.walk root p = some v →
      Γ.step v l = some v →
      evalWord p * evalLetter l * (evalWord p)⁻¹ ∈ acceptedSubgroup Γ root hΓ := by
    intro v p l hp hl
    have h := evalWord_mem_acceptedSubgroup_of_walk Γ root hΓ (w := p ++ [l] ++ invWord p) (by
      rw [walk_append, walk_append, hp, Option.bind_some, walk_cons, hl, Option.bind_some,
        walk_nil, Option.bind_some, Γ.walk_invWord hp])
    rwa [evalWord_append, evalWord_append, evalWord_cons, evalWord_nil, mul_one,
      evalWord_invWord] at h
  have hmemF : ∀ v : V, pA v * (pB v)⁻¹ ∈ acceptedSubgroup Γ root hΓ := fun v ↦ by
    have h := evalWord_mem_acceptedSubgroup_of_walk Γ root hΓ
      (w := T.fullPath (bEndA Γ v) v ++ invWord (T.fullPath (bEndB Γ v) v))
      (by rw [walk_append, T.fullPath_walk (Or.inl rfl), Option.bind_some,
        Γ.walk_invWord (T.fullPath_walk (Or.inr rfl))])
    rwa [evalWord_append, evalWord_invWord] at h
  let homF : ∀ i, ModelFactor σ i →* acceptedSubgroup Γ root hΓ
    | .inl i => ModularGroup.cyclicZModHom 2 ⟨pA (eA i).1 * genA * (pA (eA i).1)⁻¹, by
        dsimp only [pA]; rw [← evalLetter_a]
        exact hmem_conj (T.fullPath_walk (Or.inl rfl)) (by rw [step_a]; exact (eA i).2)⟩
        (Subtype.ext <| by simp [conj_pow])
    | .inr (.inl j) => ModularGroup.cyclicZModHom 3 ⟨pB (eB j).1 * genB * (pB (eB j).1)⁻¹, by
        dsimp only [pB]; rw [← evalLetter_b]
        exact hmem_conj (T.fullPath_walk (Or.inr rfl)) (by rw [step_b]; exact (eB j).2)⟩
        (Subtype.ext <| by simp [conj_pow])
    | .inr (.inr _) => FreeGroup.lift fun k ↦ ⟨pA (eF k).1 * (pB (eF k).1)⁻¹, hmemF _⟩
  let φ : ModelGroup σ →* acceptedSubgroup Γ root hΓ := Monoid.CoprodI.lift homF
  let ofA (i : Fin σ.l₂) : ModelGroup σ := ofA_hom σ i (Multiplicative.ofAdd (1 : ZMod 2))
  let ofB (j : Fin σ.l₃) (k : ZMod 3) : ModelGroup σ := ofB_hom σ j (Multiplicative.ofAdd k)
  let cV (v : V) : ModelGroup σ :=
    if hv : v ∈ T.edges then 1 else ofF_hom σ (FreeGroup.of (eF.symm ⟨v, hv⟩))
  have hofA_sq : ∀ i, ofA i * ofA i = 1 := fun i ↦ by
    dsimp only [ofA]; rw [← map_mul (ofA_hom σ i), ← ofAdd_add,
      show (1 : ZMod 2) + 1 = 0 by decide]; exact map_one (ofA_hom σ i)
  have hofB_mul : ∀ j k₁ k₂, ofB j k₁ * ofB j k₂ = ofB j (k₁ + k₂) := fun j k₁ k₂ ↦ by
    dsimp only [ofB]; rw [← map_mul (ofB_hom σ j), ← ofAdd_add]
  have hofB_zero : ∀ j, ofB j 0 = 1 := fun j ↦ map_one (ofB_hom σ j)
  let sg (u : V) (l : Letter) (v : V) : ModelGroup σ := match l with
    | .a => if ha : u = v ∧ Γ.aEdge u = some u then ofA (eA.symm ⟨u, ha.2⟩) else 1
    | .b => if hb : u = v ∧ Γ.bEdge u = some u then ofB (eB.symm ⟨u, hb.2⟩) 1 else cV u * (cV v)⁻¹
    | .bInv =>
      if hb : u = v ∧ Γ.bEdge u = some u then ofB (eB.symm ⟨u, hb.2⟩) 2 else cV u * (cV v)⁻¹
  have hsg_inv : ∀ {u v : V} {l : Letter}, Γ.step u l = some v → sg u l v * sg v l.inv u = 1 := by
    intro u v l hs; cases l with
    | a => by_cases h : u = v
           · subst h; rw [step_a] at hs; simp [sg, hs, hofA_sq]
           · simp [sg, h, Ne.symm h]
    | b => by_cases h : u = v
           · subst h; rw [step_b] at hs
             simp only [sg, Letter.inv_b, hs, and_self, ↓reduceDIte, hofB_mul]
             rw [show (1 : ZMod 3) + 2 = 0 by decide, hofB_zero]
           · simp [sg, h, Ne.symm h]
    | bInv => by_cases h : u = v
              · subst h; have hbu := (Γ.step_bInv_eq_some_iff u u).mp hs
                simp only [sg, Letter.inv_bInv, hbu, and_self, ↓reduceDIte, hofB_mul]
                rw [show (2 : ZMod 3) + 1 = 0 by decide, hofB_zero]
              · simp [sg, h, Ne.symm h]
  have hsg_merge : ∀ {u v z : V} {l : Letter}, (l = .b ∨ l = .bInv) →
      Γ.step u l = some v → Γ.step v l = some z →
      Γ.step u l.inv = some z ∧ sg u l v * sg v l z = sg u l.inv z := by
    intro u v z l hl h1 h2; rcases hl with rfl | rfl
    · rw [step_b] at h1 h2; have h3 : Γ.bEdge z = some u := Γ.bEdge_tri h1 h2
      refine ⟨by rw [Letter.inv_b]; exact (Γ.step_bInv_eq_some_iff u z).mpr h3, ?_⟩
      by_cases huv : u = v
      · subst huv; have huz : u = z := Option.some.inj (h1.symm.trans h2); subst huz
        simp only [sg, Letter.inv_b, h1, and_self, ↓reduceDIte, hofB_mul]; rfl
      · have hvz : v ≠ z := fun h ↦ by subst h; exact huv (Γ.bEdge_inj h1 h2)
        have huz : u ≠ z := fun h ↦ by subst h; exact huv (Option.some.inj (h3.symm.trans h1))
        simp only [sg, Letter.inv_b, huv, hvz, huz, false_and, ↓reduceDIte]; group
    · have h1' := (Γ.step_bInv_eq_some_iff u v).mp h1
      have h2' := (Γ.step_bInv_eq_some_iff v z).mp h2
      have h3 : Γ.bEdge u = some z := Γ.bEdge_tri h2' h1'
      refine ⟨by rw [Letter.inv_bInv, step_b]; exact h3, ?_⟩
      by_cases huv : u = v
      · subst huv; have huz : u = z := Γ.bEdge_inj h1' h2'; subst huz
        simp only [sg, Letter.inv_bInv, h1', and_self, ↓reduceDIte, hofB_mul]
        rw [show (2 : ZMod 3) + 2 = 1 by decide]
      · have hvz : v ≠ z := fun h ↦ by subst h; exact huv (Option.some.inj (h1'.symm.trans h2'))
        have huz : u ≠ z := fun h ↦ by subst h; exact huv (Option.some.inj (h3.symm.trans h2'))
        simp only [sg, Letter.inv_bInv, huv, hvz, huz, false_and, ↓reduceDIte]; group
  let ψ : acceptedSubgroup Γ root hΓ →* ModelGroup σ :=
    { toFun := fun g ↦ walkEval Γ sg root (geodesicEquiv g.1).1
      map_one' := by
        have h1 : (geodesicEquiv (1 : PSL(2, ℤ))).1 = [] := by
          rw [← evalWord_nil]
          exact congr_arg Subtype.val (geodesicEquiv_evalWord [] isGeodesic_nil)
        change walkEval Γ sg root (geodesicEquiv (1 : PSL(2, ℤ))).1 = 1; rw [h1]; rfl
      map_mul' := fun g₁ g₂ ↦ by
        have hw₁ := (mem_acceptedSubgroup_iff Γ root hΓ g₁.1).mp g₁.2
        have hw₂ := (mem_acceptedSubgroup_iff Γ root hΓ g₂.1).mp g₂.2
        have hw : Γ.walk root ((geodesicEquiv g₁.1).1 ++ (geodesicEquiv g₂.1).1) = some root := by
          rw [walk_append, hw₁, Option.bind_some, hw₂]
        have hev : evalWord ((geodesicEquiv g₁.1).1 ++ (geodesicEquiv g₂.1).1) = (g₁ * g₂).1 := by
          rw [evalWord_append, evalWord_geodesicEquiv, evalWord_geodesicEquiv]; rfl
        rw [← hev, ← walkEval_eq_geod Γ sg hsg_inv hsg_merge hw, walkEval_append Γ sg hw₁] }
  have hphi_cV : ∀ v : V, (φ (cV v)).1 = pA v * (pB v)⁻¹ := fun v ↦ by
    dsimp only [cV]; split_ifs with hv
    · rw [map_one]; change 1 = pA v * (pB v)⁻¹
      dsimp only [pA, pB]; rw [T.fullPath_eq_of_mem_edges hv, mul_inv_cancel]
    · have hl := congr_arg Subtype.val (Monoid.CoprodI.lift_of (M := ModelFactor σ) homF
        (i := .inr (.inr ())) (FreeGroup.of (eF.symm ⟨v, hv⟩)))
      change (φ (ofF_hom σ (FreeGroup.of (eF.symm ⟨v, hv⟩)))).1 = _
      rw [show (φ (ofF_hom σ (FreeGroup.of (eF.symm ⟨v, hv⟩)))).1 =
        (Monoid.CoprodI.lift homF (Monoid.CoprodI.of (M := ModelFactor σ) (i := .inr (.inr ()))
          (FreeGroup.of (eF.symm ⟨v, hv⟩)))).1 from rfl, hl]
      dsimp only [homF]; erw [FreeGroup.lift_apply_of]; simp
  have hphi_sg : ∀ {u v : V} {l : Letter}, Γ.step u l = some v →
      (φ (sg u l v)).1 = pA u * evalLetter l * (pA v)⁻¹ := by
    intro u v l hs; cases l with
    | a =>
      rw [step_a] at hs; rw [evalLetter_a]; by_cases huv : u = v
      · subst huv; simp only [sg, hs, and_self, ↓reduceDIte]
        have hl := congr_arg Subtype.val (Monoid.CoprodI.lift_of (M := ModelFactor σ) homF
          (i := .inl (eA.symm ⟨u, hs⟩)) (Multiplicative.ofAdd (1 : ZMod 2)))
        dsimp only [homF] at hl; change (φ (ofA (eA.symm ⟨u, hs⟩))).1 = _
        rw [show (φ (ofA (eA.symm ⟨u, hs⟩))).1 = ((Monoid.CoprodI.lift homF)
          (Monoid.CoprodI.of (M := ModelFactor σ) (i := .inl (eA.symm ⟨u, hs⟩))
            (Multiplicative.ofAdd (1 : ZMod 2)))).1 from rfl, hl]
        erw [ModularGroup.cyclicZModHom_apply,
          show (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = 1 from by
            erw [toAdd_ofAdd]; decide]
        simp
      · simp only [sg, huv, false_and, ↓reduceDIte, map_one]
        have heq : bEndA Γ u = bEndA Γ v :=
          congr_arg Sum.inl ((compA_eq_iff Γ u v).mpr (Or.inr hs))
        have hp : pA u * genA = pA v := by
          dsimp only [pA]; rw [BTree.fullPath, BTree.fullPath, ← heq, evalWord_append,
            evalWord_append, mul_assoc, evalWord_stepIn_a (T.base_inc _) hs huv]
        rw [hp, mul_inv_cancel]; rfl
    | b =>
      rw [step_b] at hs; rw [evalLetter_b]; by_cases huv : u = v
      · subst huv; simp only [sg, hs, and_self, ↓reduceDIte]
        have hl := congr_arg Subtype.val (Monoid.CoprodI.lift_of (M := ModelFactor σ) homF
          (i := .inr (.inl (eB.symm ⟨u, hs⟩))) (Multiplicative.ofAdd (1 : ZMod 3)))
        dsimp only [homF] at hl; change (φ (ofB (eB.symm ⟨u, hs⟩) 1)).1 = _
        rw [show (φ (ofB (eB.symm ⟨u, hs⟩) 1)).1 = ((Monoid.CoprodI.lift homF)
          (Monoid.CoprodI.of (M := ModelFactor σ) (i := .inr (.inl (eB.symm ⟨u, hs⟩)))
            (Multiplicative.ofAdd (1 : ZMod 3)))).1 from rfl, hl]
        erw [ModularGroup.cyclicZModHom_apply,
          show (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))).val = 1 from by
            erw [toAdd_ofAdd]; decide]
        have hpeq : pA u = pB u :=
          congr_arg evalWord (T.fullPath_eq_of_mem_edges (T.bLoop_mem_edges hs))
        simp [hpeq]
      · simp only [sg, huv, false_and, ↓reduceDIte, map_mul, map_inv, Subgroup.coe_mul,
          Subgroup.coe_inv, hphi_cV]
        have heq : bEndB Γ u = bEndB Γ v :=
          congr_arg Sum.inr ((compB_eq_iff Γ u v).mpr (Or.inr (Or.inl hs)))
        have hp : pB u * genB = pB v := by
          dsimp only [pB]; rw [BTree.fullPath, BTree.fullPath, ← heq, evalWord_append,
            evalWord_append, mul_assoc, evalWord_stepIn_b (T.base_inc _) hs huv]
        rw [← hp]; group
    | bInv =>
      have hbu := (Γ.step_bInv_eq_some_iff u v).mp hs; rw [evalLetter_bInv]; by_cases huv : u = v
      · subst huv; simp only [sg, hbu, and_self, ↓reduceDIte]
        have hl := congr_arg Subtype.val (Monoid.CoprodI.lift_of (M := ModelFactor σ) homF
          (i := .inr (.inl (eB.symm ⟨u, hbu⟩))) (Multiplicative.ofAdd (2 : ZMod 3)))
        dsimp only [homF] at hl; change (φ (ofB (eB.symm ⟨u, hbu⟩) 2)).1 = _
        rw [show (φ (ofB (eB.symm ⟨u, hbu⟩) 2)).1 = ((Monoid.CoprodI.lift homF)
          (Monoid.CoprodI.of (M := ModelFactor σ) (i := .inr (.inl (eB.symm ⟨u, hbu⟩)))
            (Multiplicative.ofAdd (2 : ZMod 3)))).1 from rfl, hl]
        erw [ModularGroup.cyclicZModHom_apply,
          show (Multiplicative.toAdd (Multiplicative.ofAdd (2 : ZMod 3))).val = 2 from by
            erw [toAdd_ofAdd]; decide]
        have hpeq : pA u = pB u :=
          congr_arg evalWord (T.fullPath_eq_of_mem_edges (T.bLoop_mem_edges hbu))
        simp [conj_pow, genB_inv, hpeq]
      · simp only [sg, huv, false_and, ↓reduceDIte, map_mul, map_inv, Subgroup.coe_mul,
          Subgroup.coe_inv, hphi_cV]
        have heq : bEndB Γ v = bEndB Γ u :=
          congr_arg Sum.inr ((compB_eq_iff Γ v u).mpr (Or.inr (Or.inl hbu)))
        have hp : pB v * genB = pB u := by
          dsimp only [pB]; rw [BTree.fullPath, BTree.fullPath, ← heq, evalWord_append,
            evalWord_append, mul_assoc, evalWord_stepIn_b (T.base_inc _) hbu (Ne.symm huv)]
        rw [← hp]; group
  have hright : Function.RightInverse ψ φ := by
    have hwalk_phi : ∀ (w : List Letter) (u v : V), Γ.walk u w = some v →
        (φ (walkEval Γ sg u w)).1 = pA u * evalWord w * (pA v)⁻¹ := by
      intro w; induction w with
      | nil => intro u v h; rw [walk_nil, Option.some.injEq] at h; subst h; simp [walkEval]
      | cons l t ih =>
        intro u v h; rw [walk_cons] at h; rcases Option.bind_eq_some_iff.mp h with ⟨x, hs, ht⟩
        simp only [walkEval, hs, map_mul, Subgroup.coe_mul, hphi_sg hs, ih x v ht, evalWord_cons]
        group
    rintro ⟨g, hg⟩; apply Subtype.ext
    have hroot : pA root = 1 := by
      simp [pA, BTree.fullPath, BTree.path_root, BTree.base, stepIn_self]
    simpa [ψ, hroot, evalWord_geodesicEquiv] using
      hwalk_phi (geodesicEquiv g).1 root root ((mem_acceptedSubgroup_iff Γ root hΓ g).mp hg)
  have hpath_eval : ∀ w : BNode Γ, walkEval Γ sg root (T.path w) = 1 := by
    suffices ∀ d (w : BNode Γ), T.depth w = d → walkEval Γ sg root (T.path w) = 1 from
      fun w ↦ this (T.depth w) w rfl
    intro d; induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w hd; by_cases h0 : w = bEndA Γ root
      · subst h0; rw [T.path_root]; rfl
      · have ihp := ih (T.depth (T.parent w)) (hd ▸ T.parent_depth w h0) (T.parent w) rfl
        rw [T.path_ne h0, walkEval_append Γ sg (T.path_walk (T.parent w)), ihp, one_mul]
        by_cases he : T.base (T.parent w) = T.parEdge w
        · rw [he, stepIn_self]; rfl
        · rcases stepIn_ne (T.base_inc _) (T.parEdge_inc w h0).2.1 he with ⟨l, hs, _, hst⟩
          rw [hs]; simp only [walkEval, hst, mul_one]
          cases l <;> simp [sg, he, cV, T.base_mem_edges, T.parEdge_mem w h0]
  have hfpA_eval : ∀ v : V, walkEval Γ sg root (T.fullPath (bEndA Γ v) v) = 1 := fun v ↦ by
    rw [BTree.fullPath, walkEval_append Γ sg (T.path_walk _), hpath_eval, one_mul]
    by_cases he : T.base (bEndA Γ v) = v
    · rw [he, stepIn_self]; rfl
    · rcases stepIn_ne (T.base_inc _) (Or.inl rfl : bInc Γ (bEndA Γ v) v) he with ⟨l, hs, hlA, hst⟩
      cases l <;> simp only [Letter.isA_a, Letter.isA_b, Letter.isA_bInv, bNodeIsA, bEndA,
        Bool.false_eq_true] at hlA
      rw [hs]; simp [walkEval, hst, sg, he]
  have hfpB_eval : ∀ v : V, walkEval Γ sg root (T.fullPath (bEndB Γ v) v) = (cV v)⁻¹ := fun v ↦ by
    rw [BTree.fullPath, walkEval_append Γ sg (T.path_walk _), hpath_eval, one_mul]
    by_cases he : T.base (bEndB Γ v) = v
    · rw [he, stepIn_self]; simp [walkEval, cV, he ▸ T.base_mem_edges (bEndB Γ v)]
    · rcases stepIn_ne (T.base_inc _) (Or.inr rfl : bInc Γ (bEndB Γ v) v) he with ⟨l, hs, hlA, hst⟩
      cases l <;> simp only [Letter.isA_a, Letter.isA_b, Letter.isA_bInv, bNodeIsA, bEndB,
        Bool.true_eq_false] at hlA
      all_goals rw [hs]; simp [walkEval, hst, sg, he, cV, T.base_mem_edges]
  have hpsi_conj : ∀ {v : V} {p : List Letter} {l : Letter} (hp : Γ.walk root p = some v)
      (hl : Γ.step v l = some v) (g : acceptedSubgroup Γ root hΓ),
      g.1 = evalWord p * evalLetter l * (evalWord p)⁻¹ →
      ψ g = walkEval Γ sg root p * sg v l v * (walkEval Γ sg root p)⁻¹ := by
    intro v p l hp hl g hg
    have hw : Γ.walk root (p ++ [l] ++ invWord p) = some root := by
      rw [walk_append, walk_append, hp, Option.bind_some, walk_cons, hl, Option.bind_some,
        walk_nil, Option.bind_some, Γ.walk_invWord hp]
    have hval : g.1 = evalWord (p ++ [l] ++ invWord p) := by
      rw [hg, evalWord_append, evalWord_append, evalWord_cons, evalWord_nil, mul_one,
        evalWord_invWord]
    change walkEval Γ sg root (geodesicEquiv g.1).1 = _
    rw [hval, ← walkEval_eq_geod Γ sg hsg_inv hsg_merge hw,
      walkEval_append Γ sg (by rw [walk_append, hp, Option.bind_some, walk_cons, hl,
        Option.bind_some, walk_nil]), walkEval_append Γ sg hp, walkEval_invWord Γ sg hsg_inv hp]
    simp [walkEval, hl]
  have hcomp : ψ.comp φ = MonoidHom.id _ := by
    apply Monoid.CoprodI.ext_hom; rintro (i | j | u)
    · have h1 : ψ (homF (.inl i) (Multiplicative.ofAdd (1 : ZMod 2))) = ofA i := by
        have hpA_w : Γ.walk root (T.fullPath (bEndA Γ (eA i).1) (eA i).1) = some (eA i).1 :=
          T.fullPath_walk (Or.inl rfl)
        set v := (eA i).1; have hv : Γ.aEdge v = some v := (eA i).2
        have hgval : (homF (.inl i) (Multiplicative.ofAdd (1 : ZMod 2))).1 =
            evalWord (T.fullPath (bEndA Γ v) v) * evalLetter .a *
              (evalWord (T.fullPath (bEndA Γ v) v))⁻¹ := by
          dsimp only [homF]; erw [ModularGroup.cyclicZModHom_apply]
          erw [show (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = 1 from by
            erw [toAdd_ofAdd]; decide]
          simp [pA, v]
        rw [hpsi_conj hpA_w (by rwa [step_a]) _ hgval, hfpA_eval v]
        simp [sg, hv, v]
      change (ψ.comp φ).comp (ofA_hom σ i) = (MonoidHom.id _).comp (ofA_hom σ i)
      apply MonoidHom.ext; intro z; dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hza : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
        generalize Multiplicative.toAdd z = x; fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hza with h | h
      · have hz1 : z = 1 := by rw [← ofAdd_toAdd z, h]; rfl
        rw [hz1, map_one, map_one, map_one]
      · rw [← ofAdd_toAdd z, h, show φ (ofA_hom σ i (Multiplicative.ofAdd (1 : ZMod 2))) =
          homF (.inl i) (Multiplicative.ofAdd (1 : ZMod 2)) from
            Monoid.CoprodI.lift_of (M := ModelFactor σ) homF (i := .inl i) _]
        exact h1
    · have h1 : ψ (homF (.inr (.inl j)) (Multiplicative.ofAdd (1 : ZMod 3))) = ofB j 1 := by
        have hpB_w : Γ.walk root (T.fullPath (bEndB Γ (eB j).1) (eB j).1) = some (eB j).1 :=
          T.fullPath_walk (Or.inr rfl)
        set v := (eB j).1; have hv : Γ.bEdge v = some v := (eB j).2
        have hgval : (homF (.inr (.inl j)) (Multiplicative.ofAdd (1 : ZMod 3))).1 =
            evalWord (T.fullPath (bEndB Γ v) v) * evalLetter .b *
              (evalWord (T.fullPath (bEndB Γ v) v))⁻¹ := by
          dsimp only [homF]; erw [ModularGroup.cyclicZModHom_apply]
          erw [show (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))).val = 1 from by
            erw [toAdd_ofAdd]; decide]
          simp [pB, v]
        rw [hpsi_conj hpB_w (by rwa [step_b]) _ hgval, hfpB_eval v]
        simp [sg, hv, cV, T.bLoop_mem_edges hv, v]
      change (ψ.comp φ).comp (ofB_hom σ j) = (MonoidHom.id _).comp (ofB_hom σ j)
      apply MonoidHom.ext; intro z; dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hza : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 ∨
          Multiplicative.toAdd z = 2 := by
        generalize Multiplicative.toAdd z = x; fin_cases x
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hza with h | h | h
      · have hz1 : z = 1 := by rw [← ofAdd_toAdd z, h]; rfl
        rw [hz1, map_one, map_one, map_one]
      · rw [← ofAdd_toAdd z, h, show φ (ofB_hom σ j (Multiplicative.ofAdd (1 : ZMod 3))) =
          homF (.inr (.inl j)) (Multiplicative.ofAdd (1 : ZMod 3)) from
            Monoid.CoprodI.lift_of (M := ModelFactor σ) homF (i := .inr (.inl j)) _]
        exact h1
      · have hz2 : z = Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) := by
          rw [← ofAdd_toAdd z, h, ← ofAdd_add]; rfl
        rw [hz2, map_mul, map_mul, map_mul,
          show φ (ofB_hom σ j (Multiplicative.ofAdd (1 : ZMod 3))) =
          homF (.inr (.inl j)) (Multiplicative.ofAdd (1 : ZMod 3)) from
            Monoid.CoprodI.lift_of (M := ModelFactor σ) homF (i := .inr (.inl j)) _, h1]
    · cases u; change (ψ.comp φ).comp (ofF_hom σ) = (MonoidHom.id _).comp (ofF_hom σ)
      apply FreeGroup.ext_hom; intro k; dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [show φ (ofF_hom σ (FreeGroup.of k)) = homF (.inr (.inr ())) (FreeGroup.of k) from
        Monoid.CoprodI.lift_of (M := ModelFactor σ) homF (i := .inr (.inr ())) (FreeGroup.of k)]
      set v := (eF k).1; have hv : v ∉ T.edges := (eF k).2
      have hpA := T.fullPath_walk (Or.inl rfl : bInc Γ (bEndA Γ v) v)
      have hpB := T.fullPath_walk (Or.inr rfl : bInc Γ (bEndB Γ v) v)
      have hw : Γ.walk root (T.fullPath (bEndA Γ v) v ++
          invWord (T.fullPath (bEndB Γ v) v)) = some root := by
        rw [walk_append, hpA, Option.bind_some, Γ.walk_invWord hpB]
      have hval : (homF (.inr (.inr ())) (FreeGroup.of k)).1 =
          evalWord (T.fullPath (bEndA Γ v) v ++ invWord (T.fullPath (bEndB Γ v) v)) := by
        dsimp only [homF]; erw [FreeGroup.lift_apply_of]
        simp [pA, pB, evalWord_append, evalWord_invWord, v]
      change walkEval Γ sg root (geodesicEquiv _).1 = _
      rw [hval, ← walkEval_eq_geod Γ sg hsg_inv hsg_merge hw,
        walkEval_append Γ sg hpA, walkEval_invWord Γ sg hsg_inv hpB, hfpA_eval v, hfpB_eval v]
      simp [cV, hv, v]
  let eIso : acceptedSubgroup Γ root hΓ ≃* ModelGroup σ :=
    { toFun := ψ, invFun := φ, left_inv := hright
      right_inv := fun x ↦ congr_fun (congr_arg DFunLike.coe hcomp) x, map_mul' := map_mul ψ }
  refine ⟨r, (hasIsomType_def _ _).mpr ⟨eIso⟩, ?_⟩
  have hA := a_comp_counts Γ root hΓ; have hB := b_comp_counts Γ root hΓ
  have hTe : r + T.edges.card = Γ.combType.n := by
    rw [combType_n, ← Finset.card_univ]
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T.edges); omega
  have hBn : Nat.card (BNode Γ) = Nat.card (CompA Γ) + Nat.card (CompB Γ) := Nat.card_sum
  have hTc := T.card_edges
  by_cases ha : Γ.HasA root <;> by_cases hb : Γ.HasB root <;>
    simp only [ha, hb, ↓reduceIte] at hA hB ⊢ <;> omega

end PSLGraph

/-! ### 2. Isomorphism Type Formula (Proposition 2.5) -/

private lemma stallings_hasIsomType (H : Subgroup PSL(2, ℤ)) (hfg : Group.FG H)
    [Decidable ((stallingsGraph H).HasA (stallingsRoot H))]
    [Decidable ((stallingsGraph H).HasB (stallingsRoot H))] :
    let τ := subgroupCombType H hfg
    ∃ r : ℕ, HasIsomType H ⟨τ.l₂, τ.l₃, r⟩ ∧
      6 * r + 2 * τ.k₃ + 3 * τ.l₂ + 4 * τ.l₃ +
        (if (stallingsGraph H).HasA (stallingsRoot H) then 0 else 3) +
        (if (stallingsGraph H).HasB (stallingsRoot H) then 0 else 4) = τ.n + 6 := by
  classical
  have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  rcases PSLGraph.acceptedSubgroup_hasIsomType (stallingsGraph H) (stallingsRoot H)
      (stallingsGraph_isReduced H) with ⟨r, hiso, hrank⟩
  rw [acceptedSubgroup_stallingsGraph H] at hiso
  rw [← subgroupCombType_eq H hfg] at hiso hrank; exact ⟨r, hiso, hrank⟩

/-- Proposition 2.5 (cyclically reduced case): if $\Gamma(H)$ is `PSL`-cyclically reduced with
combinatorial type $\tau = (n, k_2, k_3, \ell_2, \ell_3)$, then $H$ has isomorphism type
$(\ell_2, \ell_3, r)$ where $6r + 2k_3 + 3\ell_2 + 4\ell_3 = n + 6$. -/
theorem hasIsomType_of_isCyclicallyReduced (H : Subgroup PSL(2, ℤ)) (hfg : Group.FG H)
    (hcr : (stallingsGraph H).IsCyclicallyReduced) :
    let τ := subgroupCombType H hfg
    ∃ r : ℕ, HasIsomType H ⟨τ.l₂, τ.l₃, r⟩ ∧
      6 * r + 2 * τ.k₃ + 3 * τ.l₂ + 4 * τ.l₃ = τ.n + 6 ∧
      6 * (r : ℤ) = 6 + (τ.n : ℤ) - 2 * τ.k₃ - 3 * τ.l₂ - 4 * τ.l₃ := by
  classical
  rcases stallings_hasIsomType H hfg with ⟨r, hiso, hrank⟩
  have hAB := ((PSLGraph.isCyclicallyReduced_iff _).mp hcr).2 (stallingsRoot H)
  simp only [hAB.1, hAB.2, ↓reduceIte, add_zero] at hrank; exact ⟨r, hiso, hrank, by omega⟩

/-- Proposition 2.5 (non-cyclically reduced, $a$-edge at root): if $\Gamma(H)$ has size $\ge 2$,
is not `PSL`-cyclically reduced, and its root is incident to an $a$-edge, then $H$ has isomorphism
type $(\ell_2, \ell_3, r)$ where $6r + 2k_3 + 3\ell_2 + 4\ell_3 = n + 2$. -/
theorem hasIsomType_of_not_cr_hasA (H : Subgroup PSL(2, ℤ)) (hfg : Group.FG H)
    (h2 : 2 ≤ (subgroupCombType H hfg).n) (hncr : ¬ (stallingsGraph H).IsCyclicallyReduced)
    (hA : (stallingsGraph H).HasA (stallingsRoot H)) :
    let τ := subgroupCombType H hfg
    ∃ r : ℕ, HasIsomType H ⟨τ.l₂, τ.l₃, r⟩ ∧
      6 * r + 2 * τ.k₃ + 3 * τ.l₂ + 4 * τ.l₃ = τ.n + 2 ∧
      6 * (r : ℤ) = 2 + (τ.n : ℤ) - 2 * τ.k₃ - 3 * τ.l₂ - 4 * τ.l₃ := by
  classical
  have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  rcases stallings_hasIsomType H hfg with ⟨r, hiso, hrank⟩
  have hnB : ¬ (stallingsGraph H).HasB (stallingsRoot H) :=
    (PSLGraph.hasA_xor_hasB_of_not_cr (stallingsGraph H) (stallingsRoot H)
      (stallingsGraph_isReduced H) (by rwa [← subgroupCombType_eq H hfg]) hncr).elim
      And.right fun h ↦ absurd hA h.1
  simp only [hA, hnB, ↓reduceIte, add_zero] at hrank; exact ⟨r, hiso, by omega, by omega⟩

/-- Proposition 2.5 (non-cyclically reduced, $b$-edge at root): if $\Gamma(H)$ has size $\ge 2$,
is not `PSL`-cyclically reduced, and its root is incident to a $b$-edge, then $H$ has isomorphism
type $(\ell_2, \ell_3, r)$ where $6r + 2k_3 + 3\ell_2 + 4\ell_3 = n + 3$. -/
theorem hasIsomType_of_not_cr_hasB (H : Subgroup PSL(2, ℤ)) (hfg : Group.FG H)
    (h2 : 2 ≤ (subgroupCombType H hfg).n) (hncr : ¬ (stallingsGraph H).IsCyclicallyReduced)
    (hB : (stallingsGraph H).HasB (stallingsRoot H)) :
    let τ := subgroupCombType H hfg
    ∃ r : ℕ, HasIsomType H ⟨τ.l₂, τ.l₃, r⟩ ∧
      6 * r + 2 * τ.k₃ + 3 * τ.l₂ + 4 * τ.l₃ = τ.n + 3 ∧
      6 * (r : ℤ) = 3 + (τ.n : ℤ) - 2 * τ.k₃ - 3 * τ.l₂ - 4 * τ.l₃ := by
  classical
  have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  rcases stallings_hasIsomType H hfg with ⟨r, hiso, hrank⟩
  have hnA : ¬ (stallingsGraph H).HasA (stallingsRoot H) :=
    (PSLGraph.hasA_xor_hasB_of_not_cr (stallingsGraph H) (stallingsRoot H)
      (stallingsGraph_isReduced H) (by rwa [← subgroupCombType_eq H hfg]) hncr).elim
      (fun h ↦ absurd hB h.2) And.left
  simp only [hnA, hB, ↓reduceIte, add_zero] at hrank; exact ⟨r, hiso, by omega, by omega⟩

/-- Classification of the four size-$1$ subgroups of `PSL(2, ℤ)`: their combinatorial types are
`(1, 0, 0, 0, 0)`, `(1, 0, 0, 1, 0)`, `(1, 0, 0, 0, 1)`, and `(1, 0, 0, 1, 1)`, with isomorphism
types `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, and `(1, 1, 0)` respectively. -/
theorem hasIsomType_of_size_one (H : Subgroup PSL(2, ℤ)) (hfg : Group.FG H)
    (h1 : (subgroupCombType H hfg).n = 1) :
    let τ := subgroupCombType H hfg
    HasIsomType H ⟨τ.l₂, τ.l₃, 0⟩ ∧
      (τ = ⟨1, 0, 0, 0, 0⟩ ∨ τ = ⟨1, 0, 0, 1, 0⟩ ∨
       τ = ⟨1, 0, 0, 0, 1⟩ ∨ τ = ⟨1, 0, 0, 1, 1⟩) := by
  classical
  have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  rcases stallings_hasIsomType H hfg with ⟨r, hiso, hrank⟩
  have hA := PSLGraph.combType_a_count (stallingsGraph H) (stallingsRoot H)
    (stallingsGraph_isReduced H)
  have hB := PSLGraph.combType_b_count (stallingsGraph H) (stallingsRoot H)
    (stallingsGraph_isReduced H)
  rw [← subgroupCombType_eq H hfg] at hA hB; set τ := subgroupCombType H hfg
  have hk₂ : τ.k₂ = 0 := by split_ifs at hA <;> omega
  have hk₃ : τ.k₃ = 0 := by split_ifs at hB <;> omega
  have hr : r = 0 := by
    by_cases ha : (stallingsGraph H).HasA (stallingsRoot H) <;>
    by_cases hb : (stallingsGraph H).HasB (stallingsRoot H) <;>
    simp only [ha, hb, ↓reduceIte] at hA hB hrank <;> omega
  refine ⟨hr ▸ hiso, ?_⟩
  have hl₂ : τ.l₂ = 0 ∨ τ.l₂ = 1 := by split_ifs at hA <;> omega
  have hl₃ : τ.l₃ = 0 ∨ τ.l₃ = 1 := by split_ifs at hB <;> omega
  rcases hl₂ with hl₂ | hl₂ <;> rcases hl₃ with hl₃ | hl₃
  · left; ext <;> simp [h1, hk₂, hk₃, hl₂, hl₃]
  · right; right; left; ext <;> simp [h1, hk₂, hk₃, hl₂, hl₃]
  · right; left; ext <;> simp [h1, hk₂, hk₃, hl₂, hl₃]
  · right; right; right; ext <;> simp [h1, hk₂, hk₃, hl₂, hl₃]

/-- Relating the combinatorial type `τ` and isomorphism type `σ` of a finitely generated subgroup
$H \le \mathrm{PSL}_2(\mathbb{Z})$ via uniqueness of isomorphism types. -/
theorem freeRank_eq_of_hasCombType_hasIsomType {H : Subgroup PSL(2, ℤ)} {τ : CombType}
    {σ : IsomType} (hτ : HasCombType H τ) (hσ : HasIsomType H σ) :
    σ.l₂ = τ.l₂ ∧ σ.l₃ = τ.l₃ ∧
      ((stallingsGraph H).IsCyclicallyReduced →
        6 * σ.r + 2 * τ.k₃ + 3 * τ.l₂ + 4 * τ.l₃ = τ.n + 6) ∧
      (2 ≤ τ.n → ¬ (stallingsGraph H).IsCyclicallyReduced →
        (stallingsGraph H).HasA (stallingsRoot H) →
        6 * σ.r + 2 * τ.k₃ + 3 * τ.l₂ + 4 * τ.l₃ = τ.n + 2) ∧
      (2 ≤ τ.n → ¬ (stallingsGraph H).IsCyclicallyReduced →
        (stallingsGraph H).HasB (stallingsRoot H) →
        6 * σ.r + 2 * τ.k₃ + 3 * τ.l₂ + 4 * τ.l₃ = τ.n + 3) ∧
      (τ.n = 1 → σ.r = 0) := by
  classical
  rcases (hasCombType_iff H τ).mp hτ with ⟨hfg, rfl⟩
  rcases stallings_hasIsomType H hfg with ⟨r, hiso, hrank⟩
  have heq := HasIsomType.unique hσ hiso; subst heq
  refine ⟨rfl, rfl, fun hcr ↦ ?_, fun h2 hncr hA ↦ ?_, fun h2 hncr hB ↦ ?_, fun h1 ↦ ?_⟩
  · have hAB := ((PSLGraph.isCyclicallyReduced_iff _).mp hcr).2 (stallingsRoot H)
    simp only [hAB.1, hAB.2, ↓reduceIte, add_zero] at hrank; exact hrank
  · rcases hasIsomType_of_not_cr_hasA H hfg h2 hncr hA with ⟨r', hiso', hr', _⟩
    have := congr_arg IsomType.r (HasIsomType.unique hiso hiso'); rwa [this]
  · rcases hasIsomType_of_not_cr_hasB H hfg h2 hncr hB with ⟨r', hiso', hr', _⟩
    have := congr_arg IsomType.r (HasIsomType.unique hiso hiso'); rwa [this]
  · exact congr_arg IsomType.r (HasIsomType.unique hiso (hasIsomType_of_size_one H hfg h1).1)


end

end Papers.arxiv_2310_18923
