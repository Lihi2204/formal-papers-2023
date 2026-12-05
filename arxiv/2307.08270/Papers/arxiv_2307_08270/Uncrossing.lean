module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Extending the primal-dual
   2-approximation algorithm beyond uncrossable set families", arXiv:2307.08270,
   https://arxiv.org/abs/2307.08270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2307_08270.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Residual Families, Cores, and Laminar Witness Families

Formalizes Corollary `\label{c:res}`, Lemma `\label{l:CX}`, and Lemma `\label{l:witness}` of
Zeev Nutov, "Extending the primal-dual 2-approximation algorithm beyond uncrossable set families"
(`arXiv:2307.08270`).

## Main results

- `isSemiUncrossable_residual` and `isPliable_residual` (Corollary `\label{c:res}`): residual
  families `ℱ^I` preserve semi-uncrossability and pliability.
- `core_subset_or_disjoint_of_isSemiUncrossable` and
  `cores_pairwise_disjoint_of_isSemiUncrossable` (Lemma `\label{l:CX}`): for semi-uncrossable
  `ℱ`, every core is nested in or disjoint from every `S ∈ ℱ`, and cores are pairwise disjoint.
- `cores_pairwise_disjoint_of_isPliable` and `pliable_core_not_subset_or_disjoint_example`:
  remark following Lemma `\label{l:CX}` on pliable families.
- `exists_laminar_witnessFamily` (Lemma `\label{l:witness}`): every inclusion-minimal cover of
  a semi-uncrossable family admits a laminar witness family.
- `witnessFamily_minCardSum_not_laminar`: concrete witness illustrating that minimizing
  `∑ S ∈ ℒ, S.card` need not produce a laminar witness family for semi-uncrossable families.
-/

public section

namespace Papers.arxiv_2307_08270

section ResidualAndCores

variable {V : Type*}

private lemma cutDegree_eq_zero_of_covers_imp [DecidableEq V] {I : Finset (Sym2 V)}
    {A B X : Finset V} (hA : cutDegree I A = 0) (hB : cutDegree I B = 0)
    (hX : ∀ e, coversEdge e X → coversEdge e A ∨ coversEdge e B) : cutDegree I X = 0 := by
  rw [cutDegree_eq_zero_iff] at hA hB ⊢
  intro e he hc
  rcases hX e hc with hcA | hcB
  · exact hA e he hcA
  · exact hB e he hcB

/-- **Corollary `\label{c:res}` (semi-uncrossable case)** (`arXiv:2307.08270`, Section 3):
if `ℱ` is semi-uncrossable then so is its residual family `ℱ^I`, for any edge set `I`. -/
theorem isSemiUncrossable_residual [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsSemiUncrossable ℱ) (I : Finset (Sym2 V)) : IsSemiUncrossable (residual ℱ I) := by
  rw [isSemiUncrossable_iff] at hℱ ⊢
  intro A hA B hB
  obtain ⟨hAℱ, hA0⟩ := mem_residual.mp hA
  obtain ⟨hBℱ, hB0⟩ := mem_residual.mp hB
  have h0_inter : cutDegree I (A ∩ B) = 0 :=
    cutDegree_eq_zero_of_covers_imp hA0 hB0 fun _ ↦ coversEdge_inter_or
  have h0_union : cutDegree I (A ∪ B) = 0 :=
    cutDegree_eq_zero_of_covers_imp hA0 hB0 fun _ ↦ coversEdge_union_or
  have h0_AB : cutDegree I (A \ B) = 0 :=
    cutDegree_eq_zero_of_covers_imp hA0 hB0 fun _ ↦ coversEdge_sdiff_or
  have h0_BA : cutDegree I (B \ A) = 0 :=
    cutDegree_eq_zero_of_covers_imp hB0 hA0 fun _ ↦ coversEdge_sdiff_or
  rcases hℱ A hAℱ B hBℱ with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨mem_residual.mpr ⟨h1, h0_inter⟩, Or.inl (mem_residual.mpr ⟨h2, h0_union⟩)⟩
  · exact Or.inl ⟨mem_residual.mpr ⟨h1, h0_inter⟩,
      Or.inr (Or.inl (mem_residual.mpr ⟨h2, h0_AB⟩))⟩
  · exact Or.inl ⟨mem_residual.mpr ⟨h1, h0_inter⟩,
      Or.inr (Or.inr (mem_residual.mpr ⟨h2, h0_BA⟩))⟩
  · exact Or.inr ⟨mem_residual.mpr ⟨h1, h0_AB⟩, mem_residual.mpr ⟨h2, h0_BA⟩⟩

/-- **Corollary `\label{c:res}` (pliable case)** (`arXiv:2307.08270`, Section 3):
if `ℱ` is pliable then so is its residual family `ℱ^I`, for any edge set `I`. -/
theorem isPliable_residual [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (I : Finset (Sym2 V)) : IsPliable (residual ℱ I) := by
  rw [isPliable_iff] at hℱ ⊢
  intro A hA B hB
  obtain ⟨hAℱ, hA0⟩ := mem_residual.mp hA
  obtain ⟨hBℱ, hB0⟩ := mem_residual.mp hB
  have h0_inter : cutDegree I (A ∩ B) = 0 :=
    cutDegree_eq_zero_of_covers_imp hA0 hB0 fun _ ↦ coversEdge_inter_or
  have h0_union : cutDegree I (A ∪ B) = 0 :=
    cutDegree_eq_zero_of_covers_imp hA0 hB0 fun _ ↦ coversEdge_union_or
  have h0_AB : cutDegree I (A \ B) = 0 :=
    cutDegree_eq_zero_of_covers_imp hA0 hB0 fun _ ↦ coversEdge_sdiff_or
  have h0_BA : cutDegree I (B \ A) = 0 :=
    cutDegree_eq_zero_of_covers_imp hB0 hA0 fun _ ↦ coversEdge_sdiff_or
  rcases hℱ A hAℱ B hBℱ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨mem_residual.mpr ⟨h1, h0_inter⟩, mem_residual.mpr ⟨h2, h0_union⟩⟩
  · exact Or.inr (Or.inl ⟨mem_residual.mpr ⟨h1, h0_inter⟩, mem_residual.mpr ⟨h2, h0_AB⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mem_residual.mpr ⟨h1, h0_inter⟩, mem_residual.mpr ⟨h2, h0_BA⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mem_residual.mpr ⟨h1, h0_union⟩, mem_residual.mpr ⟨h2, h0_AB⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mem_residual.mpr ⟨h1, h0_union⟩, mem_residual.mpr ⟨h2, h0_BA⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨mem_residual.mpr ⟨h1, h0_AB⟩, mem_residual.mpr ⟨h2, h0_BA⟩⟩))))

/-- **Lemma `\label{l:CX}` (first part)** (`arXiv:2307.08270`, Section 3): if `ℱ` is
semi-uncrossable, then for any `C ∈ 𝒞(ℱ)` and `S ∈ ℱ`, either `C ⊆ S` or `C` and `S` are
disjoint. -/
theorem core_subset_or_disjoint_of_isSemiUncrossable [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsSemiUncrossable ℱ) {C S : Finset V} (hC : C ∈ cores ℱ) (hS : S ∈ ℱ) :
    C ⊆ S ∨ Disjoint C S := by
  by_contra h
  push Not at h
  obtain ⟨hnot_sub, hnot_disj⟩ := h
  obtain ⟨hCℱ, hCmin⟩ := mem_cores.mp hC
  have hinter_not : C ∩ S ∉ ℱ := by
    intro hmem
    have heq : C ∩ S = C := hCmin (C ∩ S) hmem Finset.inter_subset_left
    exact hnot_sub (heq ▸ Finset.inter_subset_right)
  have hsdiff_not : C \ S ∉ ℱ := by
    intro hmem
    have heq : C \ S = C := hCmin (C \ S) hmem Finset.sdiff_subset
    have hdisj : Disjoint C S := by
      rw [← heq]
      exact Finset.sdiff_disjoint
    exact hnot_disj hdisj
  rcases isSemiUncrossable_iff.mp hℱ C hCℱ S hS with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hinter_not h1
  · exact hsdiff_not h1

/-- **Lemma `\label{l:CX}` (second part)** (`arXiv:2307.08270`, Section 3): the cores of a
semi-uncrossable family are pairwise disjoint. -/
theorem cores_pairwise_disjoint_of_isSemiUncrossable [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsSemiUncrossable ℱ) : (cores ℱ : Set (Finset V)).Pairwise Disjoint := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases core_subset_or_disjoint_of_isSemiUncrossable hℱ hC₁ (cores_subset ℱ hC₂) with hsub | hdisj
  · exact absurd ((mem_cores.mp hC₂).2 C₁ (cores_subset ℱ hC₁) hsub) hne
  · exact hdisj

/-- Remark following Lemma `\label{l:CX}` (`arXiv:2307.08270`, Section 3): the cores of any
pliable family are also pairwise disjoint. -/
theorem cores_pairwise_disjoint_of_isPliable [DecidableEq V] {ℱ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) : (cores ℱ : Set (Finset V)).Pairwise Disjoint := by
  intro C₁ hC₁ C₂ hC₂ hne
  by_contra hnot_disj
  obtain ⟨hC₁ℱ, hC₁min⟩ := mem_cores.mp hC₁
  obtain ⟨hC₂ℱ, hC₂min⟩ := mem_cores.mp hC₂
  have h12 : ¬ C₁ ⊆ C₂ := fun h ↦ hne (hC₂min C₁ hC₁ℱ h)
  have h21 : ¬ C₂ ⊆ C₁ := fun h ↦ hne.symm (hC₁min C₂ hC₂ℱ h)
  have hinter : C₁ ∩ C₂ ∉ ℱ := fun hm ↦
    h12 ((hC₁min _ hm Finset.inter_subset_left) ▸ Finset.inter_subset_right)
  have hs1 : C₁ \ C₂ ∉ ℱ := fun hm ↦
    hnot_disj ((hC₁min _ hm Finset.sdiff_subset) ▸ Finset.sdiff_disjoint)
  have hs2 : C₂ \ C₁ ∉ ℱ := fun hm ↦
    hnot_disj (((hC₂min _ hm Finset.sdiff_subset) ▸ Finset.sdiff_disjoint).symm)
  rcases isPliable_iff.mp hℱ C₁ hC₁ℱ C₂ hC₂ℱ with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · exact hinter h
  · exact hinter h
  · exact hinter h
  · exact hs1 h
  · exact hs2 h
  · exact hs1 h

/-- Remark following Lemma `\label{l:CX}` (`arXiv:2307.08270`, Section 3): the first property of
Lemma `\label{l:CX}` does not hold for general pliable families. -/
theorem pliable_core_not_subset_or_disjoint_example :
    let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 1, 2}, {2}}
    IsPliable ℱ ∧ ∃ C ∈ cores ℱ, ∃ S ∈ ℱ, ¬ C ⊆ S ∧ ¬ Disjoint C S := by
  decide

end ResidualAndCores

section LaminarWitnessFamily

variable {V : Type*}

private def edgeInside (e : Sym2 V) (S : Finset V) : Prop :=
  ∀ x ∈ e, x ∈ S

private def edgeOutside (e : Sym2 V) (S : Finset V) : Prop :=
  ∀ x ∈ e, x ∉ S

private lemma edgeInside_or_edgeOutside_of_not_covers {e : Sym2 V} {S : Finset V}
    (h : ¬ coversEdge e S) : edgeInside e S ∨ edgeOutside e S := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [coversEdge_mk, not_or, not_and, not_not] at h
    by_cases hu : u ∈ S
    · left
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu
      · exact h.1 hu
    · right
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu
      · intro hv; exact absurd (h.2 hv) hu

private lemma not_edgeInside_and_edgeOutside {e : Sym2 V} {S : Finset V}
    (hin : edgeInside e S) (hout : edgeOutside e S) : False := by
  induction e using Sym2.ind with
  | _ u v => exact hout u (Sym2.mem_mk_left u v) (hin u (Sym2.mem_mk_left u v))

private lemma edgeCut_subset_pair [DecidableEq V] {I : Finset (Sym2 V)} {A B : Finset V}
    {e f : Sym2 V} (hA : edgeCut I A = {e}) (hB : edgeCut I B = {f}) {X : Finset V}
    (hX : ∀ g, coversEdge g X → coversEdge g A ∨ coversEdge g B) :
    edgeCut I X ⊆ {e, f} := by
  intro g hg
  obtain ⟨hgI, hgX⟩ := mem_edgeCut.mp hg
  rcases hX g hgX with hgA | hgB
  · have : g ∈ edgeCut I A := mem_edgeCut.mpr ⟨hgI, hgA⟩
    rw [hA, Finset.mem_singleton] at this
    exact Finset.mem_insert.mpr (Or.inl this)
  · have : g ∈ edgeCut I B := mem_edgeCut.mpr ⟨hgI, hgB⟩
    rw [hB, Finset.mem_singleton] at this
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr this))

private lemma edgeCut_eq_singleton_of_subset_pair [DecidableEq V] {I : Finset (Sym2 V)}
    {X : Finset V} {e f : Sym2 V} (hsub : edgeCut I X ⊆ {e, f})
    (heI : e ∈ I) (heX : coversEdge e X) (hfX : ¬ coversEdge f X) :
    edgeCut I X = {e} := by
  ext g
  simp only [Finset.mem_singleton]
  constructor
  · intro hg
    rcases Finset.mem_insert.mp (hsub hg) with rfl | hgf
    · rfl
    · rw [Finset.mem_singleton] at hgf
      subst hgf
      exact absurd (mem_edgeCut.mp hg).2 hfX
  · rintro rfl
    exact mem_edgeCut.mpr ⟨heI, heX⟩

private lemma edgeCut_eq_empty_of_subset_pair [DecidableEq V] {I : Finset (Sym2 V)}
    {X : Finset V} {e f : Sym2 V} (hsub : edgeCut I X ⊆ {e, f})
    (heX : ¬ coversEdge e X) (hfX : ¬ coversEdge f X) :
    edgeCut I X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  rcases Finset.mem_insert.mp (hsub hg) with rfl | hgf
  · exact heX (mem_edgeCut.mp hg).2
  · rw [Finset.mem_singleton] at hgf
    subst hgf
    exact hfX (mem_edgeCut.mp hg).2

private lemma covers_four_of_inside [DecidableEq V] {e : Sym2 V} {A B : Finset V}
    (hcA : coversEdge e A) (hinB : edgeInside e B) :
    coversEdge e (A ∩ B) ∧ ¬ coversEdge e (A ∪ B) ∧
      ¬ coversEdge e (A \ B) ∧ coversEdge e (B \ A) := by
  obtain ⟨u, huA, v, hvA, rfl⟩ := coversEdge_iff.mp hcA
  have huB : u ∈ B := hinB u (Sym2.mem_mk_left u v)
  have hvB : v ∈ B := hinB v (Sym2.mem_mk_right u v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact coversEdge_mk u v (A ∩ B) |>.mpr (Or.inl ⟨Finset.mem_inter.mpr ⟨huA, huB⟩,
      fun h ↦ hvA (Finset.mem_inter.mp h).1⟩)
  · simp [coversEdge_mk, huA, huB, hvB]
  · simp [coversEdge_mk, huB, hvB]
  · exact coversEdge_mk u v (B \ A) |>.mpr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hvB, hvA⟩,
      fun h ↦ (Finset.mem_sdiff.mp h).2 huA⟩)

private lemma covers_four_of_outside [DecidableEq V] {e : Sym2 V} {A B : Finset V}
    (hcA : coversEdge e A) (houtB : edgeOutside e B) :
    ¬ coversEdge e (A ∩ B) ∧ coversEdge e (A ∪ B) ∧
      coversEdge e (A \ B) ∧ ¬ coversEdge e (B \ A) := by
  obtain ⟨u, huA, v, hvA, rfl⟩ := coversEdge_iff.mp hcA
  have huB : u ∉ B := houtB u (Sym2.mem_mk_left u v)
  have hvB : v ∉ B := houtB v (Sym2.mem_mk_right u v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [coversEdge_mk, huB, hvB]
  · exact coversEdge_mk u v (A ∪ B) |>.mpr (Or.inl ⟨Finset.mem_union_left B huA,
      fun h ↦ (Finset.mem_union.mp h).elim hvA hvB⟩)
  · exact coversEdge_mk u v (A \ B) |>.mpr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨huA, huB⟩,
      fun h ↦ hvA (Finset.mem_sdiff.mp h).1⟩)
  · simp [coversEdge_mk, huB, hvB]

/-- Four-case uncrossing analysis for two witness sets `A, B ∈ ℱ` of distinct edges `e, f ∈ I`
under a semi-uncrossable family `ℱ`. -/
private lemma uncross_witness_pair [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} (hℱ : IsSemiUncrossable ℱ) (hcov : IsCover I ℱ)
    {e f : Sym2 V} (heI : e ∈ I) (hfI : f ∈ I)
    {A B : Finset V} (hA : IsWitnessSet I ℱ e A) (hB : IsWitnessSet I ℱ f B) :
    (edgeInside e B ∧ edgeOutside f A → IsWitnessSet I ℱ e (A ∩ B)) ∧
    (edgeOutside e B ∧ edgeInside f A → IsWitnessSet I ℱ f (A ∩ B)) ∧
    (edgeInside e B ∧ edgeInside f A →
      IsWitnessSet I ℱ f (A \ B) ∨ IsWitnessSet I ℱ e (B \ A)) ∧
    (edgeOutside e B ∧ edgeOutside f A →
      IsWitnessSet I ℱ e (A \ B) ∧ IsWitnessSet I ℱ f (B \ A)) := by
  rw [isWitnessSet_iff] at hA hB
  have hℱ' := isSemiUncrossable_iff.mp hℱ
  have hcov' := isCover_iff.mp hcov
  have heA : coversEdge e A := (mem_edgeCut.mp (hA.2 ▸ Finset.mem_singleton_self e)).2
  have hfB : coversEdge f B := (mem_edgeCut.mp (hB.2 ▸ Finset.mem_singleton_self f)).2
  have hsub_inter : edgeCut I (A ∩ B) ⊆ {e, f} :=
    edgeCut_subset_pair hA.2 hB.2 fun _ ↦ coversEdge_inter_or
  have hsub_union : edgeCut I (A ∪ B) ⊆ {e, f} :=
    edgeCut_subset_pair hA.2 hB.2 fun _ ↦ coversEdge_union_or
  have hsub_AB : edgeCut I (A \ B) ⊆ {e, f} :=
    edgeCut_subset_pair hA.2 hB.2 fun _ ↦ coversEdge_sdiff_or
  have hsub_BA : edgeCut I (B \ A) ⊆ {e, f} :=
    edgeCut_subset_pair hA.2 hB.2 fun _ h ↦ (coversEdge_sdiff_or h).symm
  have hnot_in_of_empty : ∀ X, edgeCut I X = ∅ → X ∉ ℱ := by
    intro X hX hmem
    have h1 := hcov' X hmem
    simp [cutDegree_eq_card, hX] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case (a): e ⊆ B, f ⊆ V \ A
    rintro ⟨heB, hfA⟩
    have he4 := covers_four_of_inside heA heB
    have hf4 := covers_four_of_outside hfB hfA
    rw [Finset.inter_comm] at hf4
    rw [Finset.union_comm] at hf4
    have hAB_empty : edgeCut I (A \ B) = ∅ :=
      edgeCut_eq_empty_of_subset_pair hsub_AB he4.2.2.1 hf4.2.2.2
    have hAB_not : A \ B ∉ ℱ := hnot_in_of_empty _ hAB_empty
    have hinter_mem : A ∩ B ∈ ℱ := by
      rcases hℱ' A hA.1 B hB.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 hAB_not
    exact isWitnessSet_iff.mpr
      ⟨hinter_mem, edgeCut_eq_singleton_of_subset_pair hsub_inter heI he4.1 hf4.1⟩
  · -- Case (b): e ⊆ V \ B, f ⊆ A
    rintro ⟨heB, hfA⟩
    have he4 := covers_four_of_outside heA heB
    have hf4 := covers_four_of_inside hfB hfA
    rw [Finset.inter_comm] at hf4
    rw [Finset.union_comm] at hf4
    have hBA_empty : edgeCut I (B \ A) = ∅ :=
      edgeCut_eq_empty_of_subset_pair hsub_BA he4.2.2.2 hf4.2.2.1
    have hBA_not : B \ A ∉ ℱ := hnot_in_of_empty _ hBA_empty
    have hinter_mem : A ∩ B ∈ ℱ := by
      rcases hℱ' A hA.1 B hB.1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 hBA_not
    have hsub_inter' : edgeCut I (A ∩ B) ⊆ {f, e} := by
      simpa [Finset.pair_comm] using hsub_inter
    exact isWitnessSet_iff.mpr
      ⟨hinter_mem, edgeCut_eq_singleton_of_subset_pair hsub_inter' hfI hf4.1 he4.1⟩
  · -- Case (c): e ⊆ B, f ⊆ A
    rintro ⟨heB, hfA⟩
    have he4 := covers_four_of_inside heA heB
    have hf4 := covers_four_of_inside hfB hfA
    rw [Finset.inter_comm] at hf4
    rw [Finset.union_comm] at hf4
    have hunion_empty : edgeCut I (A ∪ B) = ∅ :=
      edgeCut_eq_empty_of_subset_pair hsub_union he4.2.1 hf4.2.1
    have hunion_not : A ∪ B ∉ ℱ := hnot_in_of_empty _ hunion_empty
    have hor : A \ B ∈ ℱ ∨ B \ A ∈ ℱ := by
      rcases hℱ' A hA.1 B hB.1 with ⟨_, h1 | h2 | h3⟩ | ⟨h1, _⟩
      · exact absurd h1 hunion_not
      · exact Or.inl h2
      · exact Or.inr h3
      · exact Or.inl h1
    have hsub_AB' : edgeCut I (A \ B) ⊆ {f, e} := by
      simpa [Finset.pair_comm] using hsub_AB
    rcases hor with hAB_mem | hBA_mem
    · exact Or.inl (isWitnessSet_iff.mpr
        ⟨hAB_mem, edgeCut_eq_singleton_of_subset_pair hsub_AB' hfI hf4.2.2.2 he4.2.2.1⟩)
    · exact Or.inr (isWitnessSet_iff.mpr
        ⟨hBA_mem, edgeCut_eq_singleton_of_subset_pair hsub_BA heI he4.2.2.2 hf4.2.2.1⟩)
  · -- Case (d): e ⊆ V \ B, f ⊆ V \ A
    rintro ⟨heB, hfA⟩
    have he4 := covers_four_of_outside heA heB
    have hf4 := covers_four_of_outside hfB hfA
    rw [Finset.inter_comm] at hf4
    rw [Finset.union_comm] at hf4
    have hinter_empty : edgeCut I (A ∩ B) = ∅ :=
      edgeCut_eq_empty_of_subset_pair hsub_inter he4.1 hf4.1
    have hinter_not : A ∩ B ∉ ℱ := hnot_in_of_empty _ hinter_empty
    have hboth : A \ B ∈ ℱ ∧ B \ A ∈ ℱ := by
      rcases hℱ' A hA.1 B hB.1 with ⟨h1, _⟩ | h2
      · exact absurd h1 hinter_not
      · exact h2
    have hsub_BA' : edgeCut I (B \ A) ⊆ {f, e} := by
      simpa [Finset.pair_comm] using hsub_BA
    exact ⟨isWitnessSet_iff.mpr
        ⟨hboth.1, edgeCut_eq_singleton_of_subset_pair hsub_AB heI he4.2.2.1 hf4.2.2.2⟩,
      isWitnessSet_iff.mpr
        ⟨hboth.2, edgeCut_eq_singleton_of_subset_pair hsub_BA' hfI hf4.2.2.1 he4.2.2.2⟩⟩

private abbrev isLaminarPair (A B : Finset V) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

private lemma isLaminarPair_iff {A B : Finset V} :
    isLaminarPair A B ↔ Finset.NestedOrDisjoint A B :=
  Finset.nestedOrDisjoint_def.symm

/-- Helper for Lemma `\label{l:witness}`: given a laminar family `ℒ₀` of witness sets for
`I.erase e` inside `ℱ` (with respect to `I`) and a witness set `A` for `e`, we can replace `ℒ₀`
and `A` to make `A` laminar with `ℒ₀` while preserving the witness-family property for `I.erase e`.
-/
private lemma add_laminar_witness [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} (hℱ : IsSemiUncrossable ℱ) (hcov : IsCover I ℱ)
    {e : Sym2 V} (heI : e ∈ I) :
    ∀ n : ℕ, ∀ (ℒ₀ : Finset (Finset V)) (A : Finset V),
      ℒ₀ ⊆ ℱ → ℒ₀.card = (I.erase e).card →
      (∀ f ∈ I.erase e, ∃ S ∈ ℒ₀, edgeCut I S = {f}) →
      IsLaminar ℒ₀ → IsWitnessSet I ℱ e A →
      (ℒ₀.filter fun B ↦ ¬ isLaminarPair A B).card ≤ n →
      ∃ ℒ : Finset (Finset V), IsWitnessFamily I ℱ ℒ ∧ IsLaminar ℒ := by
  intro n
  induction n with
  | zero =>
    intro ℒ₀ A hℒ₀sub hℒ₀card hℒ₀wit hℒ₀lam hA hcr
    have hA' := isWitnessSet_iff.mp hA
    have hcr0 : (ℒ₀.filter fun B ↦ ¬ isLaminarPair A B) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcr)
    have hA_lam : ∀ B ∈ ℒ₀, Finset.NestedOrDisjoint A B := by
      intro B hB
      rw [← isLaminarPair_iff]
      by_contra hnot
      have : B ∈ ℒ₀.filter fun B ↦ ¬ isLaminarPair A B :=
        Finset.mem_filter.mpr ⟨hB, hnot⟩
      rw [hcr0] at this
      exact Finset.notMem_empty B this
    have hA_notMem : A ∉ ℒ₀ := by
      intro hAℒ
      have hwf0 : IsWitnessFamily (I.erase e) (residual ℱ {e}) ℒ₀ := by
        rw [isWitnessFamily_iff]
        refine ⟨?_, hℒ₀card, ?_⟩
        · intro S hS
          have : ∃ f ∈ I.erase e, edgeCut I S = {f} := by
            choose g hgℒ hge using fun f (hf : f ∈ I.erase e) ↦ hℒ₀wit f hf
            have hinj : Function.Injective (fun f : {f // f ∈ I.erase e} ↦ g f.1 f.2) := by
              intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
              dsimp only at heq
              have h1 := hge f₁ hf₁
              have h2 := hge f₂ hf₂
              rw [heq] at h1
              exact Subtype.ext (Finset.singleton_injective (h1.symm.trans h2))
            have himg : ((I.erase e).attach.image fun f ↦ g f.1 f.2) = ℒ₀ :=
              Finset.eq_of_subset_of_card_le
                (fun T hT ↦ by
                  obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hT
                  exact hgℒ f hf)
                (by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hℒ₀card])
            rw [← himg] at hS
            obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hS
            exact ⟨f, hf, hge f hf⟩
          obtain ⟨f, hf, hcutS⟩ := this
          have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
          refine mem_residual.mpr ⟨hℒ₀sub hS, cutDegree_eq_zero_iff.mpr fun x hx hxcov ↦ ?_⟩
          rw [Finset.mem_singleton] at hx
          subst hx
          have : x ∈ edgeCut I S := mem_edgeCut.mpr ⟨heI, hxcov⟩
          rw [hcutS, Finset.mem_singleton] at this
          exact hfe this.symm
        · intro f hf
          obtain ⟨S, hS, hcutS⟩ := hℒ₀wit f hf
          refine ⟨S, hS, ?_⟩
          ext x
          simp only [mem_edgeCut, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hxcov⟩
            have : x ∈ edgeCut I S := mem_edgeCut.mpr ⟨Finset.mem_of_mem_erase hx, hxcov⟩
            rwa [hcutS, Finset.mem_singleton] at this
          · rintro rfl
            exact ⟨hf, (mem_edgeCut.mp (hcutS ▸ Finset.mem_singleton_self x)).2⟩
      obtain ⟨f, ⟨hf, hcutA⟩, _⟩ := hwf0.forall_mem_existsUnique_edge A hAℒ
      have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
      have : f ∈ edgeCut I A := by
        have := (mem_edgeCut.mp (hcutA ▸ Finset.mem_singleton_self f))
        exact mem_edgeCut.mpr ⟨Finset.mem_of_mem_erase this.1, this.2⟩
      rw [hA'.2, Finset.mem_singleton] at this
      exact hfe this
    refine ⟨insert A ℒ₀, isWitnessFamily_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Finset.insert_subset hA'.1 hℒ₀sub
    · rw [Finset.card_insert_of_notMem hA_notMem, hℒ₀card, Finset.card_erase_add_one heI]
    · intro f hfI
      by_cases hfe : f = e
      · subst hfe
        exact ⟨A, Finset.mem_insert_self A ℒ₀, hA'.2⟩
      · obtain ⟨S, hS, hcutS⟩ := hℒ₀wit f (Finset.mem_erase.mpr ⟨hfe, hfI⟩)
        exact ⟨S, Finset.mem_insert_of_mem hS, hcutS⟩
    · rw [isLaminar_iff]
      intro X hX Y hY
      rcases Finset.mem_insert.mp hX with rfl | hX' <;>
        rcases Finset.mem_insert.mp hY with rfl | hY'
      · exact Finset.NestedOrDisjoint.of_subset Finset.Subset.rfl
      · exact hA_lam Y hY'
      · exact (hA_lam X hX').symm
      · exact isLaminar_iff.mp hℒ₀lam X hX' Y hY'
  | succ n ih =>
    intro ℒ₀ A hℒ₀sub hℒ₀card hℒ₀wit hℒ₀lam hA hcr
    have hA' := isWitnessSet_iff.mp hA
    let cross := ℒ₀.filter fun B ↦ ¬ isLaminarPair A B
    have hcr' : cross.card ≤ n + 1 := hcr
    by_cases hcross_empty : cross = ∅
    · exact ih ℒ₀ A hℒ₀sub hℒ₀card hℒ₀wit hℒ₀lam hA (by
        change cross.card ≤ n; rw [hcross_empty, Finset.card_empty]; exact Nat.zero_le n)
    have hcross_ne : cross.Nonempty := Finset.nonempty_iff_ne_empty.mpr hcross_empty
    -- Helper: every B ∈ ℒ₀ witnesses a unique f ∈ I.erase e
    have hℒ₀_edge : ∀ B ∈ ℒ₀, ∃ f ∈ I.erase e, edgeCut I B = {f} := by
      choose g hgℒ hge using fun f (hf : f ∈ I.erase e) ↦ hℒ₀wit f hf
      have hinj : Function.Injective (fun f : {f // f ∈ I.erase e} ↦ g f.1 f.2) := by
        intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
        dsimp only at heq
        have h1 := hge f₁ hf₁
        have h2 := hge f₂ hf₂
        rw [heq] at h1
        exact Subtype.ext (Finset.singleton_injective (h1.symm.trans h2))
      have himg : ((I.erase e).attach.image fun f ↦ g f.1 f.2) = ℒ₀ :=
        Finset.eq_of_subset_of_card_le
          (fun T hT ↦ by
            obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hT
            exact hgℒ f hf)
          (by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hℒ₀card])
      intro B hB
      rw [← himg] at hB
      obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨f, hf, hge f hf⟩
    -- Step 1: check if some B ∈ cross yields a new witness A' ∈ {A∩B, A\B, B\A} for e
    by_cases hex_e : ∃ B ∈ cross,
        IsWitnessSet I ℱ e (A ∩ B) ∨ IsWitnessSet I ℱ e (A \ B) ∨ IsWitnessSet I ℱ e (B \ A)
    · obtain ⟨B, hBcross, hA''⟩ := hex_e
      obtain ⟨hBℒ, hBnotlam⟩ := Finset.mem_filter.mp hBcross
      rw [isLaminarPair_iff] at hBnotlam
      have hAB_not_sub : ¬ A ⊆ B := fun h ↦ hBnotlam (Finset.NestedOrDisjoint.of_subset h)
      have hBA_not_sub : ¬ B ⊆ A := fun h ↦ hBnotlam (Finset.NestedOrDisjoint.of_superset h)
      have hstep : ∀ A' : Finset V, IsWitnessSet I ℱ e A' →
          Finset.NestedOrDisjoint A' B →
          (∀ D ∈ ℒ₀, Finset.NestedOrDisjoint A D → Finset.NestedOrDisjoint A' D) →
          ∃ ℒ : Finset (Finset V), IsWitnessFamily I ℱ ℒ ∧ IsLaminar ℒ := by
        intro A' hA'wit hA'B hpres
        have hssub : (ℒ₀.filter fun D ↦ ¬ isLaminarPair A' D) ⊂ cross := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨B, hBcross, fun h ↦ (Finset.mem_filter.mp h).2 (isLaminarPair_iff.mpr hA'B)⟩
          · intro D hD
            obtain ⟨hDℒ, hDnot⟩ := Finset.mem_filter.mp hD
            exact Finset.mem_filter.mpr ⟨hDℒ, fun hAD ↦
              hDnot (isLaminarPair_iff.mpr (hpres D hDℒ (isLaminarPair_iff.mp hAD)))⟩
        have hlt : (ℒ₀.filter fun D ↦ ¬ isLaminarPair A' D).card < cross.card :=
          Finset.card_lt_card hssub
        exact ih ℒ₀ A' hℒ₀sub hℒ₀card hℒ₀wit hℒ₀lam hA'wit (by omega)
      rcases hA'' with h1 | h2 | h3
      · exact hstep (A ∩ B) h1 (Finset.NestedOrDisjoint.of_subset Finset.inter_subset_right)
          (fun D hD hAD ↦ hAD.inter (isLaminar_iff.mp hℒ₀lam B hBℒ D hD))
      · exact hstep (A \ B) h2
          (Finset.NestedOrDisjoint.of_disjoint Finset.sdiff_disjoint)
          (fun D hD hAD ↦
            nestedOrDisjoint_sdiff_left hBA_not_sub hAD (isLaminar_iff.mp hℒ₀lam B hBℒ D hD))
      · exact hstep (B \ A) h3 (Finset.NestedOrDisjoint.of_subset Finset.sdiff_subset)
          (fun D hD hAD ↦
            nestedOrDisjoint_sdiff_left hAB_not_sub (isLaminar_iff.mp hℒ₀lam B hBℒ D hD) hAD)
    -- Step 2: no B ∈ cross yields a witness for e, so every B ∈ cross is in Case (b) or (c)
    push Not at hex_e
    have hcase_bc : ∀ B ∈ cross, ∀ f ∈ I.erase e, edgeCut I B = {f} →
        (edgeOutside e B → IsWitnessSet I ℱ f (A ∩ B)) ∧
        (edgeInside e B → IsWitnessSet I ℱ f (A \ B)) := by
      intro B hBcross f hf hcutB
      have hBℒ : B ∈ ℒ₀ := (Finset.mem_filter.mp hBcross).1
      have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
      have hfI : f ∈ I := Finset.mem_of_mem_erase hf
      have hnot_fA : ¬ coversEdge f A := by
        intro hc
        have : f ∈ edgeCut I A := mem_edgeCut.mpr ⟨hfI, hc⟩
        rw [hA'.2, Finset.mem_singleton] at this
        exact hfe this
      have hunc := uncross_witness_pair hℱ hcov heI hfI hA
        (isWitnessSet_iff.mpr ⟨hℒ₀sub hBℒ, hcutB⟩)
      have hno := hex_e B hBcross
      rcases edgeInside_or_edgeOutside_of_not_covers hnot_fA with hf_in | hf_out
      · refine ⟨fun he_out ↦ hunc.2.1 ⟨he_out, hf_in⟩, fun he_in ↦ ?_⟩
        rcases hunc.2.2.1 ⟨he_in, hf_in⟩ with hAB | hBA
        · exact hAB
        · exact absurd hBA hno.2.2
      · refine ⟨fun he_out ↦ absurd (hunc.2.2.2 ⟨he_out, hf_out⟩).1 hno.2.1,
          fun he_in ↦ absurd (hunc.1 ⟨he_in, hf_out⟩) hno.1⟩
    -- Helper: replace a single B ∈ cross (witnessing f) by B' (witnessing f) that is laminar
    -- with A and with every E ∈ ℒ₀.erase B.
    have hreplace : ∀ B ∈ cross, ∀ f ∈ I.erase e, edgeCut I B = {f} → ∀ B' : Finset V,
        IsWitnessSet I ℱ f B' → Finset.NestedOrDisjoint A B' →
        (∀ E ∈ ℒ₀.erase B, Finset.NestedOrDisjoint B' E) →
        ∃ ℒ : Finset (Finset V), IsWitnessFamily I ℱ ℒ ∧ IsLaminar ℒ := by
      intro B hBcross f hf hcutB B' hB'wit hAB' hB'lam
      have hB'wit' := isWitnessSet_iff.mp hB'wit
      have hBℒ : B ∈ ℒ₀ := (Finset.mem_filter.mp hBcross).1
      have hB'_notMem : B' ∉ ℒ₀.erase B := by
        intro hmem
        have hB'ℒ : B' ∈ ℒ₀ := Finset.mem_of_mem_erase hmem
        have hB'ne : B' ≠ B := (Finset.mem_erase.mp hmem).1
        choose g hgℒ hge using fun x (hx : x ∈ I.erase e) ↦ hℒ₀wit x hx
        have hinj : Function.Injective (fun x : {x // x ∈ I.erase e} ↦ g x.1 x.2) := by
          intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
          dsimp only at heq
          have h1 := hge x₁ hx₁
          have h2 := hge x₂ hx₂
          rw [heq] at h1
          exact Subtype.ext (Finset.singleton_injective (h1.symm.trans h2))
        have himg : ((I.erase e).attach.image fun x ↦ g x.1 x.2) = ℒ₀ :=
          Finset.eq_of_subset_of_card_le
            (fun T hT ↦ by
              obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hT
              exact hgℒ x hx)
            (by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hℒ₀card])
        rw [← himg] at hBℒ hB'ℒ
        obtain ⟨⟨x₁, hx₁⟩, _, h1⟩ := Finset.mem_image.mp hBℒ
        obtain ⟨⟨x₂, hx₂⟩, _, h2⟩ := Finset.mem_image.mp hB'ℒ
        have hx1f : x₁ = f := Finset.singleton_injective ((hge x₁ hx₁).symm.trans (h1 ▸ hcutB))
        have hx2f : x₂ = f := Finset.singleton_injective ((hge x₂ hx₂).symm.trans (h2 ▸ hB'wit'.2))
        subst hx1f
        subst hx2f
        exact hB'ne (h2.symm.trans h1)
      let ℒ₀' := insert B' (ℒ₀.erase B)
      have hℒ₀'sub : ℒ₀' ⊆ ℱ :=
        Finset.insert_subset hB'wit'.1 ((Finset.erase_subset B ℒ₀).trans hℒ₀sub)
      have hℒ₀'card : ℒ₀'.card = (I.erase e).card := by
        rw [Finset.card_insert_of_notMem hB'_notMem, Finset.card_erase_add_one hBℒ, hℒ₀card]
      have hℒ₀'wit : ∀ g ∈ I.erase e, ∃ S ∈ ℒ₀', edgeCut I S = {g} := by
        intro g hg
        by_cases hgf : g = f
        · subst hgf
          exact ⟨B', Finset.mem_insert_self B' _, hB'wit'.2⟩
        · obtain ⟨S, hSℒ, hcutS⟩ := hℒ₀wit g hg
          have hSB : S ≠ B := by
            rintro rfl
            exact hgf (Finset.singleton_injective (hcutS.symm.trans hcutB))
          exact ⟨S, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hSB, hSℒ⟩), hcutS⟩
      have hℒ₀'lam : IsLaminar ℒ₀' := by
        rw [isLaminar_iff]
        intro X hX Y hY
        rcases Finset.mem_insert.mp hX with rfl | hX' <;>
          rcases Finset.mem_insert.mp hY with rfl | hY'
        · exact Finset.NestedOrDisjoint.of_subset Finset.Subset.rfl
        · exact hB'lam Y hY'
        · exact (hB'lam X hX').symm
        · exact isLaminar_iff.mp hℒ₀lam X (Finset.mem_of_mem_erase hX')
            Y (Finset.mem_of_mem_erase hY')
      have hssub : (ℒ₀'.filter fun D ↦ ¬ isLaminarPair A D) ⊂ cross := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨B, hBcross, fun h ↦ by
            have hBℒ' := (Finset.mem_filter.mp h).1
            rcases Finset.mem_insert.mp hBℒ' with rfl | hBer
            · exact (Finset.mem_filter.mp h).2 (isLaminarPair_iff.mpr hAB')
            · exact (Finset.mem_erase.mp hBer).1 rfl⟩
        · intro D hD
          obtain ⟨hDℒ', hDnot⟩ := Finset.mem_filter.mp hD
          rcases Finset.mem_insert.mp hDℒ' with rfl | hDer
          · exact absurd (isLaminarPair_iff.mpr hAB') hDnot
          · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hDer, hDnot⟩
      have hlt : (ℒ₀'.filter fun D ↦ ¬ isLaminarPair A D).card < cross.card :=
        Finset.card_lt_card hssub
      exact ih ℒ₀' A hℒ₀'sub hℒ₀'card hℒ₀'wit hℒ₀'lam hA (by omega)
    -- Step 3: Partition cross into Case (b) (edgeOutside e B) and Case (c) (edgeInside e B)
    classical
    let 𝒞b := cross.filter fun B ↦ edgeOutside e B
    by_cases h𝒞b_ne : 𝒞b.Nonempty
    · -- Subcase 3.1: pick D ∈ 𝒞b of minimum cardinality
      obtain ⟨D, hD𝒞b, hDmin⟩ := Finset.exists_min_image 𝒞b Finset.card h𝒞b_ne
      obtain ⟨hDcross, hDout⟩ := Finset.mem_filter.mp hD𝒞b
      obtain ⟨hDℒ, _⟩ := Finset.mem_filter.mp hDcross
      obtain ⟨f, hf, hcutD⟩ := hℒ₀_edge D hDℒ
      have hD'wit : IsWitnessSet I ℱ f (A ∩ D) := (hcase_bc D hDcross f hf hcutD).1 hDout
      refine hreplace D hDcross f hf hcutD (A ∩ D) hD'wit
        (Finset.NestedOrDisjoint.of_superset Finset.inter_subset_left) ?_
      intro E hEer
      obtain ⟨hED, hEℒ⟩ := Finset.mem_erase.mp hEer
      have hDE_lam := isLaminar_iff.mp hℒ₀lam D hDℒ E hEℒ
      rw [Finset.nestedOrDisjoint_def] at hDE_lam
      rcases hDE_lam with hDE | hED_sub | hdisj
      · exact Finset.NestedOrDisjoint.of_subset (Finset.inter_subset_right.trans hDE)
      · have hEout : edgeOutside e E := fun x hx hmem ↦ hDout x hx (hED_sub hmem)
        have hE_not_cross : E ∉ cross := by
          intro hEc
          have hE𝒞b : E ∈ 𝒞b := Finset.mem_filter.mpr ⟨hEc, hEout⟩
          have hcard_le : D.card ≤ E.card := hDmin E hE𝒞b
          exact hED (Finset.eq_of_subset_of_card_le hED_sub hcard_le)
        have hAE_lam : Finset.NestedOrDisjoint A E := by
          rw [← isLaminarPair_iff]
          by_contra hnot
          exact hE_not_cross (Finset.mem_filter.mpr ⟨hEℒ, hnot⟩)
        exact hAE_lam.inter (Finset.NestedOrDisjoint.of_superset hED_sub)
      · exact Finset.NestedOrDisjoint.of_disjoint (hdisj.mono_left Finset.inter_subset_right)
    · -- Subcase 3.2: 𝒞b = ∅, so every B ∈ cross has edgeInside e B; pick B ∈ cross of max card
      have hall_in : ∀ B ∈ cross, edgeInside e B := by
        intro B hBcross
        have hBℒ : B ∈ ℒ₀ := (Finset.mem_filter.mp hBcross).1
        obtain ⟨f, hf, hcutB⟩ := hℒ₀_edge B hBℒ
        have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
        have hnot_eB : ¬ coversEdge e B := by
          intro hc
          have : e ∈ edgeCut I B := mem_edgeCut.mpr ⟨heI, hc⟩
          rw [hcutB, Finset.mem_singleton] at this
          exact hfe this.symm
        rcases edgeInside_or_edgeOutside_of_not_covers hnot_eB with hin | hout
        · exact hin
        · exact absurd ⟨B, Finset.mem_filter.mpr ⟨hBcross, hout⟩⟩ h𝒞b_ne
      obtain ⟨B, hBcross, hBmax⟩ := Finset.exists_max_image cross Finset.card hcross_ne
      obtain ⟨hBℒ, hBnotlam⟩ := Finset.mem_filter.mp hBcross
      rw [isLaminarPair_iff] at hBnotlam
      obtain ⟨f, hf, hcutB⟩ := hℒ₀_edge B hBℒ
      have hBin : edgeInside e B := hall_in B hBcross
      have hB'wit : IsWitnessSet I ℱ f (A \ B) := (hcase_bc B hBcross f hf hcutB).2 hBin
      have hBA_not_sub : ¬ B ⊆ A := fun h ↦ hBnotlam (Finset.NestedOrDisjoint.of_superset h)
      refine hreplace B hBcross f hf hcutB (A \ B) hB'wit
        (Finset.NestedOrDisjoint.of_superset Finset.sdiff_subset) ?_
      intro E hEer
      obtain ⟨hEB, hEℒ⟩ := Finset.mem_erase.mp hEer
      by_cases hEcross : E ∈ cross
      · have hEin : edgeInside e E := hall_in E hEcross
        have hEB_not_disj : ¬ Disjoint E B := by
          intro hdisj
          induction e using Sym2.ind with
          | _ u v =>
            exact Finset.disjoint_left.mp hdisj
              (hEin u (Sym2.mem_mk_left u v)) (hBin u (Sym2.mem_mk_left u v))
        have hlamEB := isLaminar_iff.mp hℒ₀lam E hEℒ B hBℒ
        rw [Finset.nestedOrDisjoint_def] at hlamEB
        rcases hlamEB with hsub | hsup | hdisj
        · exact Finset.NestedOrDisjoint.of_disjoint
            (Finset.disjoint_left.mpr fun x hxA hxE ↦ (Finset.mem_sdiff.mp hxA).2 (hsub hxE))
        · have hcard_le : E.card ≤ B.card := hBmax E hEcross
          exact absurd (Finset.eq_of_subset_of_card_le hsup hcard_le).symm hEB
        · exact absurd hdisj hEB_not_disj
      · have hAE_lam : Finset.NestedOrDisjoint A E := by
          rw [← isLaminarPair_iff]
          by_contra hnot
          exact hEcross (Finset.mem_filter.mpr ⟨hEℒ, hnot⟩)
        exact nestedOrDisjoint_sdiff_left hBA_not_sub hAE_lam
          (isLaminar_iff.mp hℒ₀lam B hBℒ E hEℒ)

/-- **Lemma `\label{l:witness}`** (`arXiv:2307.08270`, Section 3): let `I` be an inclusion-minimal
cover of a semi-uncrossable set family `ℱ`. Then there exists a laminar witness family
`ℒ ⊆ ℱ` for `I`. -/
theorem exists_laminar_witnessFamily [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} (hℱ : IsSemiUncrossable ℱ) (hmin : IsMinimalCover I ℱ) :
    ∃ ℒ : Finset (Finset V), IsWitnessFamily I ℱ ℒ ∧ IsLaminar ℒ := by
  induction hn : I.card generalizing I ℱ with
  | zero =>
    have hI : I = ∅ := Finset.card_eq_zero.mp hn
    subst hI
    exact ⟨∅, isWitnessFamily_iff.mpr
      ⟨Finset.empty_subset _, rfl, fun e he ↦ absurd he (Finset.notMem_empty _)⟩, isLaminar_empty⟩
  | succ k ih =>
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, heI⟩ := hIne
    let I₀ := I.erase e
    let ℱ₀ := residual ℱ {e}
    have hℱ₀_semi : IsSemiUncrossable ℱ₀ := isSemiUncrossable_residual hℱ {e}
    have hI₀_min : IsMinimalCover I₀ ℱ₀ := by
      rw [isMinimalCover_iff]
      refine ⟨isCover_iff.mpr ?_, ?_⟩
      · intro S hS
        obtain ⟨hSℱ, hSe0⟩ := mem_residual.mp hS
        obtain ⟨f, hfI, hfcov⟩ := one_le_cutDegree_iff.mp (isCover_iff.mp hmin.isCover S hSℱ)
        have hfe : f ≠ e := by
          intro hfeq
          exact cutDegree_eq_zero_iff.mp hSe0 e (Finset.mem_singleton_self e) (hfeq ▸ hfcov)
        exact one_le_cutDegree_iff.mpr ⟨f, Finset.mem_erase.mpr ⟨hfe, hfI⟩, hfcov⟩
      · intro f hfI₀ hcov_er
        have hfe : f ≠ e := (Finset.mem_erase.mp hfI₀).1
        have hfI : f ∈ I := Finset.mem_of_mem_erase hfI₀
        obtain ⟨S, hSℱ, hcutS⟩ := hmin.exists_witness hfI
        have hSe0 : cutDegree ({e} : Finset (Sym2 V)) S = 0 := by
          rw [cutDegree_eq_zero_iff]
          intro x hx hxcov
          rw [Finset.mem_singleton] at hx
          subst hx
          have : x ∈ edgeCut I S := mem_edgeCut.mpr ⟨heI, hxcov⟩
          rw [hcutS, Finset.mem_singleton] at this
          exact hfe this.symm
        have hSℱ₀ : S ∈ ℱ₀ := mem_residual.mpr ⟨hSℱ, hSe0⟩
        obtain ⟨g, hg, hgcov⟩ := one_le_cutDegree_iff.mp (isCover_iff.mp hcov_er S hSℱ₀)
        have hgf : g ≠ f := (Finset.mem_erase.mp hg).1
        have hgI : g ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)
        have : g ∈ edgeCut I S := mem_edgeCut.mpr ⟨hgI, hgcov⟩
        rw [hcutS, Finset.mem_singleton] at this
        exact hgf this
    have hI₀_card : I₀.card = k := by
      have := Finset.card_erase_add_one heI
      dsimp [I₀]
      omega
    obtain ⟨ℒ₀, hℒ₀wf, hℒ₀lam⟩ := ih hℱ₀_semi hI₀_min hI₀_card
    obtain ⟨hℒ₀sub0, hℒ₀card0, hℒ₀wit0⟩ := isWitnessFamily_iff.mp hℒ₀wf
    obtain ⟨A, hAℱ, hcutA⟩ := hmin.exists_witness heI
    have hℒ₀sub : ℒ₀ ⊆ ℱ := hℒ₀sub0.trans (residual_subset ℱ {e})
    have hℒ₀wit_I : ∀ f ∈ I₀, ∃ S ∈ ℒ₀, edgeCut I S = {f} := by
      intro f hf
      obtain ⟨S, hSℒ₀, hcutS⟩ := hℒ₀wit0 f hf
      have hSe0 : cutDegree ({e} : Finset (Sym2 V)) S = 0 :=
        (mem_residual.mp (hℒ₀sub0 hSℒ₀)).2
      refine ⟨S, hSℒ₀, ?_⟩
      ext g
      simp only [mem_edgeCut, Finset.mem_singleton]
      constructor
      · rintro ⟨hgI, hgcov⟩
        have hge : g ≠ e := by
          intro hgeq
          exact cutDegree_eq_zero_iff.mp hSe0 e (Finset.mem_singleton_self e) (hgeq ▸ hgcov)
        have : g ∈ edgeCut I₀ S := mem_edgeCut.mpr ⟨Finset.mem_erase.mpr ⟨hge, hgI⟩, hgcov⟩
        rwa [hcutS, Finset.mem_singleton] at this
      · rintro rfl
        have : g ∈ edgeCut I₀ S := hcutS ▸ Finset.mem_singleton_self g
        exact ⟨Finset.mem_of_mem_erase (mem_edgeCut.mp this).1, (mem_edgeCut.mp this).2⟩
    exact add_laminar_witness hℱ hmin.isCover heI
      (ℒ₀.filter fun B ↦ ¬ isLaminarPair A B).card
      ℒ₀ A hℒ₀sub hℒ₀card0 hℒ₀wit_I hℒ₀lam (isWitnessSet_iff.mpr ⟨hAℱ, hcutA⟩) le_rfl

/-- Concrete `Fin 5` counterexample to the intermediate claim in the proof of Lemma
`\label{l:witness}` (`arXiv:2307.08270`, lines 777–778 and 799–804) that a witness family
minimizing `∑ S ∈ ℒ, S.card` must be laminar: here `ℱ = {{0, 2, 3, 4}, {0, 1}, {0}, {2, 3, 4}}`
is semi-uncrossable, `I = {s(0, 1), s(0, 2)}` is an inclusion-minimal cover, and the unique
minimum-size-sum witness family `ℒ_min = {{0, 2, 3, 4}, {0, 1}}` (size sum `6`) is not laminar
(the unique laminar witness family `{{0, 2, 3, 4}, {2, 3, 4}}` has size sum `7`). -/
theorem witnessFamily_minCardSum_not_laminar :
    let A : Finset (Fin 5) := {0, 2, 3, 4}
    let B : Finset (Fin 5) := {0, 1}
    let ℱ : Finset (Finset (Fin 5)) := {A, B, {0}, {2, 3, 4}}
    let I : Finset (Sym2 (Fin 5)) := {s(0, 1), s(0, 2)}
    let ℒ_min : Finset (Finset (Fin 5)) := {A, B}
    IsSemiUncrossable ℱ ∧ IsMinimalCover I ℱ ∧
      IsWitnessFamily I ℱ ℒ_min ∧ ¬ IsLaminar ℒ_min ∧
      (∀ ℒ ∈ ℱ.powerset, IsWitnessFamily I ℱ ℒ → ℒ ≠ ℒ_min →
        ∑ S ∈ ℒ_min, S.card < ∑ S ∈ ℒ, S.card) := by
  decide

end LaminarWitnessFamily


end Papers.arxiv_2307_08270
