module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16651.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Variational Cost Formula and Feedback-Vertex-Set Bound for $\kappa(D)$

This module proves the exact variational characterization of the kernel-subdivision number
$\kappa(D)$ and its consequences under standard Lean axioms:

1. **Kernel characterization in $D_\Lambda$** (`hasKernel_subdivideArcs_iff_exists_set`).
2. **Variational cost formula** (`kernelSubdivisionCost`, `kernelSubdivisionNumber_le_cost`,
   `exists_sinkSet_subset_cost_le_card`, `exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber`,
   `kernelSubdivisionNumber_eq_min_cost`): for every finite digraph `D`,
   $\kappa(D) = \min_{S \supseteq \mathrm{sinks}(D)} (|A(D[S])| + |V \setminus N^-_D[S]|)$.
3. **Isomorphism invariance and feedback-vertex-set bound** (`kernelSubdivisionNumber_congr`,
   `kernelSubdivisionNumber_le_card_of_isAcyclic_compl`).

## Main declarations

- `Papers.arxiv_2312_16651.hasKernel_subdivideArcs_iff_exists_set`
- `Papers.arxiv_2312_16651.kernelSubdivisionCost`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_le_cost`
- `Papers.arxiv_2312_16651.exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_eq_min_cost`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_congr`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_le_card_of_isAcyclic_compl`

## Source correspondence

- Foundational variational machinery supporting Sections 1.1–1.3 and Section 3 of
  `arXiv:2312.16651v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

section VariationalFormula
variable {V : Type*}

/-- **Exact characterization of kernels in $D_\Lambda$**: for any digraph `D` and arc subset
$\Lambda \subseteq V \times V$, $D_\Lambda$ has a kernel if and only if there exists $S \subseteq V$
such that:
1. Every arc of `D` with both endpoints in $S$ belongs to $\Lambda$;
2. No arc of `D` from $S$ to $V \setminus S$ belongs to $\Lambda$;
3. Every vertex $u \notin S$ either has an unsubdivided arc `(u, s) ∉ Λ` to some $s \in S$, or has
   a subdivided arc `(u, v) ∈ Λ` of `D` whose head satisfies $v \notin S$. -/
theorem hasKernel_subdivideArcs_iff_exists_set (D : Digraph V) (Λ : Set (V × V)) :
    HasKernel (subdivideArcs D Λ) ↔
      ∃ S : Set V,
        (∀ u ∈ S, ∀ v ∈ S, D.Adj u v → (u, v) ∈ Λ) ∧
        (∀ u ∈ S, ∀ v, v ∉ S → D.Adj u v → (u, v) ∉ Λ) ∧
        (∀ u : V, u ∉ S →
          (∃ s ∈ S, D.Adj u s ∧ (u, s) ∉ Λ) ∨
          (∃ v : V, v ∉ S ∧ D.Adj u v ∧ (u, v) ∈ Λ)) := by
  simp only [hasKernel_iff, Digraph.isKernelSet_iff_sdiff, Digraph.isIndepSet_iff]
  constructor
  · rintro ⟨K, hind, habs⟩
    let S : Set V := {u : V | Sum.inl u ∈ K}
    refine ⟨S, fun u hu v hv huv ↦ ?_, fun u hu v hv huv hΛ ↦ ?_, fun u hu ↦ ?_⟩
    · by_contra hnot
      exact hind hu hv (subdivideArcs_adj_inl_inl D Λ u v |>.mpr ⟨huv, hnot⟩)
    · let e : ↥(Λ ∩ D.arcSet) := ⟨(u, v), ⟨hΛ, huv⟩⟩
      by_cases he : Sum.inr e ∈ K
      · exact hind hu he (subdivideArcs_adj_inl_inr D Λ u e |>.mpr rfl)
      · obtain ⟨w, hwK, hadj⟩ := habs (.inr e) he
        rcases w with z | f
        · have hzv : z = v := subdivideArcs_adj_inr_inl D Λ e z |>.mp hadj
          exact hv (hzv ▸ hwK)
        · exact subdivideArcs_adj_inr_inr D Λ e f hadj
    · obtain ⟨w, hwK, hadj⟩ := habs (.inl u) hu
      rcases w with s | e
      · obtain ⟨h1, h2⟩ := subdivideArcs_adj_inl_inl D Λ u s |>.mp hadj
        exact Or.inl ⟨s, hwK, h1, h2⟩
      · have hue : u = e.1.1 := subdivideArcs_adj_inl_inr D Λ u e |>.mp hadj
        subst hue
        have hv : e.1.2 ∉ S :=
          fun hvS ↦ hind hwK hvS (subdivideArcs_adj_inr_inl D Λ e e.1.2 |>.mpr rfl)
        exact Or.inr ⟨e.1.2, hv, e.2.2, e.2.1⟩
  · rintro ⟨S, hindS, hnoOut, habsS⟩
    refine ⟨{x | match x with | .inl u => u ∈ S | .inr e => e.1.2 ∉ S},
      (subdivideArcs D Λ).isIndepSet_iff.mp
        (isIndepSet_of_forall fun x y h₁ h₂ hadj ↦ ?_), fun x hx ↦ ?_⟩
    · rcases x with u | e₁ <;> rcases y with v | e₂
      · obtain ⟨huv, hnot⟩ := subdivideArcs_adj_inl_inl D Λ u v |>.mp hadj
        exact hnot (hindS u h₁ v h₂ huv)
      · have hue : u = e₂.1.1 := subdivideArcs_adj_inl_inr D Λ u e₂ |>.mp hadj
        subst hue
        exact hnoOut e₂.1.1 h₁ e₂.1.2 h₂ e₂.2.2 e₂.2.1
      · have hve : v = e₁.1.2 := subdivideArcs_adj_inr_inl D Λ e₁ v |>.mp hadj
        subst hve
        exact h₁ h₂
      · exact subdivideArcs_adj_inr_inr D Λ e₁ e₂ hadj
    · rcases x with u | e
      · rcases habsS u hx with ⟨s, hs, huv, hnot⟩ | ⟨v, hv, huv, hΛ⟩
        · exact ⟨.inl s, hs, subdivideArcs_adj_inl_inl D Λ u s |>.mpr ⟨huv, hnot⟩⟩
        · exact ⟨.inr ⟨(u, v), ⟨hΛ, huv⟩⟩, hv,
            subdivideArcs_adj_inl_inr D Λ u ⟨(u, v), ⟨hΛ, huv⟩⟩ |>.mpr rfl⟩
      · have hv : e.1.2 ∈ S := by simpa using hx
        exact ⟨.inl e.1.2, hv, subdivideArcs_adj_inr_inl D Λ e e.1.2 |>.mpr rfl⟩

/-- The variational cost of a vertex subset $S \subseteq V$ in a finite digraph `D`:
$\mathrm{cost}_D(S) = |A(D[S])| + |V \setminus N^-_D[S]|$. -/
noncomputable def kernelSubdivisionCost (D : Digraph V) (S : Set V) : ℕ :=
  {e : V × V | e.1 ∈ S ∧ e.2 ∈ S ∧ D.Adj e.1 e.2}.ncard +
    (D.closedInNeighborSet S)ᶜ.ncard

theorem kernelSubdivisionCost_def (D : Digraph V) (S : Set V) :
    kernelSubdivisionCost D S =
      {e : V × V | e.1 ∈ S ∧ e.2 ∈ S ∧ D.Adj e.1 e.2}.ncard +
        (D.closedInNeighborSet S)ᶜ.ncard := by rfl

/-- **Universal variational upper bound**: for any finite digraph `D` and any `S : Set V`
containing all sinks of `D`, $\kappa(D) \le \mathrm{cost}_D(S)$. -/
theorem kernelSubdivisionNumber_le_cost [Finite V] {D : Digraph V} {S : Set V}
    (hsink : {v : V | D.IsSink v} ⊆ S) :
    kernelSubdivisionNumber D ≤ kernelSubdivisionCost D S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let U : Finset V := Finset.univ.filter fun u : V ↦ u ∉ D.closedInNeighborSet S
  have hU_out : ∀ u ∈ U, ∃ v : V, v ∉ S ∧ D.Adj u v := by
    intro u hu
    have hu_not : u ∉ D.closedInNeighborSet S := (Finset.mem_filter.mp hu).2
    have hu_not_sink : ¬ D.IsSink u :=
      fun hs ↦ hu_not (D.mem_closedInNeighborSet_iff.mpr (Or.inl (hsink hs)))
    rw [D.isSink_iff, not_forall] at hu_not_sink
    obtain ⟨v, huv⟩ := hu_not_sink
    have huv' : D.Adj u v := of_not_not huv
    have hvS : v ∉ S :=
      fun hv ↦ hu_not (D.mem_closedInNeighborSet_iff.mpr (Or.inr ⟨v, hv, huv'⟩))
    exact ⟨v, hvS, huv'⟩
  choose f hf_notS hf_adj using hU_out
  let Λ₁ : Finset (V × V) :=
    Finset.univ.filter fun e : V × V ↦ e.1 ∈ S ∧ e.2 ∈ S ∧ D.Adj e.1 e.2
  let Λ₂ : Finset (V × V) := U.attach.image fun u ↦ (u.1, f u.1 u.2)
  let Λ : Finset (V × V) := Λ₁ ∪ Λ₂
  have hΛ_arcs : ∀ e ∈ Λ, D.Adj e.1 e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact (Finset.mem_filter.mp h1).2.2.2
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
      exact hf_adj u.1 u.2
  have hK : HasKernel (subdivideArcs D (Λ : Set (V × V))) := by
    rw [hasKernel_subdivideArcs_iff_exists_set]
    refine ⟨S, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), hu, hv, huv⟩))
    · intro u hu v hv _ hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hv (Finset.mem_filter.mp h1).2.2.1
      · obtain ⟨w, _, heq⟩ := Finset.mem_image.mp h2
        have hwu : w.1 = u := congrArg Prod.fst heq
        have hw_not : w.1 ∉ D.closedInNeighborSet S := (Finset.mem_filter.mp w.2).2
        exact hw_not (D.mem_closedInNeighborSet_iff.mpr (Or.inl (hwu ▸ hu)))
    · intro u huS
      by_cases huN : u ∈ D.closedInNeighborSet S
      · rcases D.mem_closedInNeighborSet_iff.mp huN with huS' | ⟨s, hs, hadj⟩
        · exact (huS huS').elim
        · refine Or.inl ⟨s, hs, hadj, fun hmem ↦ ?_⟩
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact huS (Finset.mem_filter.mp h1).2.1
          · obtain ⟨w, _, heq⟩ := Finset.mem_image.mp h2
            have hfs : f w.1 w.2 = s := congrArg Prod.snd heq
            exact hf_notS w.1 w.2 (hfs ▸ hs)
      · have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huN⟩
        refine Or.inr ⟨f u huU, hf_notS u huU, hf_adj u huU,
          Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨u, huU⟩, Finset.mem_attach _ _, rfl⟩))⟩
  have hcard₁ : Λ₁.card = {e : V × V | e.1 ∈ S ∧ e.2 ∈ S ∧ D.Adj e.1 e.2}.ncard := by
    rw [← Set.ncard_coe_finset Λ₁]
    congr 1
    ext ⟨u, v⟩
    simp [Λ₁]
  have hcard₂ : U.card = (D.closedInNeighborSet S)ᶜ.ncard := by
    rw [← Set.ncard_coe_finset U]
    congr 1
    ext u
    simp [U]
  calc
    kernelSubdivisionNumber D ≤ Λ.card := kernelSubdivisionNumber_le_card hΛ_arcs hK
    _ ≤ Λ₁.card + Λ₂.card := Finset.card_union_le Λ₁ Λ₂
    _ ≤ Λ₁.card + U.attach.card := Nat.add_le_add_left Finset.card_image_le _
    _ = kernelSubdivisionCost D S := by
      rw [Finset.card_attach, hcard₁, hcard₂, kernelSubdivisionCost_def]

/-- **Universal variational lower bound**: for any finite digraph `D` and arc subset $\Lambda$ such
that $D_\Lambda$ has a kernel, there exists `S : Set V` containing all sinks of `D` such that
$\mathrm{cost}_D(S) \le |\Lambda|$. -/
theorem exists_sinkSet_subset_cost_le_card [Finite V] {D : Digraph V} {Λ : Finset (V × V)}
    (hK : HasKernel (subdivideArcs D (Λ : Set (V × V)))) :
    ∃ S : Set V, {v : V | D.IsSink v} ⊆ S ∧ kernelSubdivisionCost D S ≤ Λ.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hindS, _, habsS⟩ := (hasKernel_subdivideArcs_iff_exists_set D (Λ : Set (V × V))).mp hK
  have hsink : {v : V | D.IsSink v} ⊆ S := by
    intro u hu
    by_contra huS
    rcases habsS u huS with ⟨s, _, hadj, _⟩ | ⟨v, _, hadj, _⟩
    · exact (D.isSink_iff.mp hu) s hadj
    · exact (D.isSink_iff.mp hu) v hadj
  refine ⟨S, hsink, ?_⟩
  let A_S : Finset (V × V) :=
    Finset.univ.filter fun e : V × V ↦ e.1 ∈ S ∧ e.2 ∈ S ∧ D.Adj e.1 e.2
  let U : Finset V := Finset.univ.filter fun u : V ↦ u ∉ D.closedInNeighborSet S
  have hA_sub : A_S ⊆ Λ := by
    intro ⟨u, v⟩ he
    obtain ⟨_, hu, hv, huv⟩ := Finset.mem_filter.mp he
    exact hindS u hu v hv huv
  have hU_arc : ∀ u ∈ U, ∃ v : V, v ∉ S ∧ (u, v) ∈ Λ := by
    intro u hu
    have huN : u ∉ D.closedInNeighborSet S := (Finset.mem_filter.mp hu).2
    have huS : u ∉ S := fun h ↦ huN (D.mem_closedInNeighborSet_iff.mpr (Or.inl h))
    rcases habsS u huS with ⟨s, hs, hadj, _⟩ | ⟨v, hv, _, hΛ⟩
    · exact (huN (D.mem_closedInNeighborSet_iff.mpr (Or.inr ⟨s, hs, hadj⟩))).elim
    · exact ⟨v, hv, hΛ⟩
  choose g hg_notS hg_mem using hU_arc
  let B_U : Finset (V × V) := U.attach.image fun u ↦ (u.1, g u.1 u.2)
  have hB_sub : B_U ⊆ Λ := by
    intro e he
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    exact hg_mem u.1 u.2
  have hdisj : Disjoint A_S B_U := by
    rw [Finset.disjoint_left]
    intro e hA hB
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
    exact hg_notS u.1 u.2 (Finset.mem_filter.mp hA).2.2.1
  have hB_card : B_U.card = U.card := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Prod.fst h)),
      Finset.card_attach]
  have hunion_le : (A_S ∪ B_U).card ≤ Λ.card :=
    Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  rw [Finset.card_union_of_disjoint hdisj, hB_card] at hunion_le
  have hcard₁ : A_S.card = {e : V × V | e.1 ∈ S ∧ e.2 ∈ S ∧ D.Adj e.1 e.2}.ncard := by
    rw [← Set.ncard_coe_finset A_S]
    congr 1
    ext ⟨u, v⟩
    simp [A_S]
  have hcard₂ : U.card = (D.closedInNeighborSet S)ᶜ.ncard := by
    rw [← Set.ncard_coe_finset U]
    congr 1
    ext u
    simp [U]
  rw [kernelSubdivisionCost_def, ← hcard₁, ← hcard₂]
  exact hunion_le

/-- **Attainment of the variational minimum**: for every finite digraph `D`, there exists
`S : Set V` containing all sinks of `D` such that $\kappa(D) = \mathrm{cost}_D(S)$. -/
theorem exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber [Finite V] (D : Digraph V) :
    ∃ S : Set V, {v : V | D.IsSink v} ⊆ S ∧
      kernelSubdivisionCost D S = kernelSubdivisionNumber D := by
  obtain ⟨Λ, _, hK, hcard⟩ := exists_subdivideArcs_hasKernel_card_eq D
  obtain ⟨S, hsink, hle⟩ := exists_sinkSet_subset_cost_le_card hK
  exact ⟨S, hsink, le_antisymm (hle.trans_eq hcard) (kernelSubdivisionNumber_le_cost hsink)⟩

/-- **Exact variational characterization of $\kappa(D)$**:
$\kappa(D) = \min_{S \supseteq \mathrm{sinks}(D)} (|A(D[S])| + |V \setminus N^-_D[S]|)$. -/
theorem kernelSubdivisionNumber_eq_min_cost [Finite V] (D : Digraph V) :
    (∀ S : Set V, {v : V | D.IsSink v} ⊆ S →
      kernelSubdivisionNumber D ≤ kernelSubdivisionCost D S) ∧
    ∃ S : Set V, {v : V | D.IsSink v} ⊆ S ∧
      kernelSubdivisionCost D S = kernelSubdivisionNumber D :=
  ⟨fun _ hS ↦ kernelSubdivisionNumber_le_cost hS,
   exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber D⟩

private lemma kernelSubdivisionNumber_le_of_iso {A B : Type*}
    [Finite A] [Finite B] {G₁ : Digraph A} {G₂ : Digraph B} (φ : G₁.Iso G₂) :
    kernelSubdivisionNumber G₂ ≤ kernelSubdivisionNumber G₁ := by
  obtain ⟨S₁, hsink₁, hcost₁⟩ := exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber G₁
  let S₂ : Set B := φ '' S₁
  have hsink₂ : {v : B | G₂.IsSink v} ⊆ S₂ := by
    intro b hb
    refine ⟨φ.symm b, hsink₁ (G₁.isSink_iff.mpr fun a hadj ↦ (G₂.isSink_iff.mp hb) (φ a) ?_),
      φ.apply_symm_apply b⟩
    have hadj' := φ.map_rel_iff.mpr hadj
    simpa using hadj'
  have hcost_eq : kernelSubdivisionCost G₂ S₂ = kernelSubdivisionCost G₁ S₁ := by
    rw [kernelSubdivisionCost_def, kernelSubdivisionCost_def]
    congr 1
    · symm
      refine Set.ncard_congr (fun p _ ↦ (φ p.1, φ p.2)) ?_ ?_ ?_
      · rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
        exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, φ.map_rel_iff.mpr huv⟩
      · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ _ _ h
        exact Prod.ext (φ.injective (congrArg Prod.fst h)) (φ.injective (congrArg Prod.snd h))
      · rintro ⟨x, y⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hadj⟩
        exact ⟨(u, v), ⟨hu, hv, φ.map_rel_iff.mp hadj⟩, rfl⟩
    · symm
      refine Set.ncard_congr (fun u _ ↦ φ u) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_
      · intro u hu hmem
        rcases G₂.mem_closedInNeighborSet_iff.mp hmem with
          ⟨x, hx, hxe⟩ | ⟨y, ⟨x, hx, rfl⟩, hadj⟩
        · exact hu (G₁.mem_closedInNeighborSet_iff.mpr (Or.inl (φ.injective hxe ▸ hx)))
        · exact hu (G₁.mem_closedInNeighborSet_iff.mpr (Or.inr ⟨x, hx, φ.map_rel_iff.mp hadj⟩))
      · intro b hb
        refine ⟨φ.symm b, fun hmem ↦ hb ?_, φ.apply_symm_apply b⟩
        rcases G₁.mem_closedInNeighborSet_iff.mp hmem with hs | ⟨s, hs, hadj⟩
        · exact G₂.mem_closedInNeighborSet_iff.mpr (Or.inl ⟨φ.symm b, hs, φ.apply_symm_apply b⟩)
        · refine G₂.mem_closedInNeighborSet_iff.mpr (Or.inr ⟨φ s, ⟨s, hs, rfl⟩, ?_⟩)
          have hadj' := φ.map_rel_iff.mpr hadj
          simpa using hadj'
  exact (kernelSubdivisionNumber_le_cost hsink₂).trans_eq (hcost_eq.trans hcost₁)

/-- Digraph isomorphism invariance of $\kappa(D)$. -/
theorem kernelSubdivisionNumber_congr {W : Type*}
    [Finite V] [Finite W] {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) :
    kernelSubdivisionNumber D₁ = kernelSubdivisionNumber D₂ :=
  le_antisymm (kernelSubdivisionNumber_le_of_iso e.symm) (kernelSubdivisionNumber_le_of_iso e)

/-- **Feedback-vertex-set upper bound on $\kappa(D)$**: if $U \subseteq V$ is a finset of vertices
whose complement induces an acyclic subdigraph $D[V \setminus U]$, then $\kappa(D) \le |U|$. -/
theorem kernelSubdivisionNumber_le_card_of_isAcyclic_compl
    {V : Type*} [Finite V] {D : Digraph V} {U : Finset V}
    (hacyc : (D.induce (U : Set V)ᶜ).IsAcyclic) :
    kernelSubdivisionNumber D ≤ U.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let B : Finset V := (Finset.univ.filter fun u : V ↦ ∀ v : V, ¬ D.Adj u v) ∩ U
  let R : Set V := {w : V | w ∉ (U : Set V) ∧ ∀ b ∈ B, ¬ D.Adj w b}
  have hR_acyc : (D.induce R).IsAcyclic := by
    intro w hww
    have hmap : ∀ {x y : ↥R}, TransGen (D.induce R).Adj x y →
        TransGen (D.induce (U : Set V)ᶜ).Adj ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := by
      intro x y htr
      induction htr with
      | @single y' hadj =>
        have h' : D.Adj x.1 y'.1 := (@Digraph.induce_adj V D R x y').mp hadj
        exact .single (Digraph.induce_adj.mpr h')
      | @tail b' c' _ hadj ihtr =>
        have h' : D.Adj b'.1 c'.1 := (@Digraph.induce_adj V D R b' c').mp hadj
        exact ihtr.tail (Digraph.induce_adj.mpr h')
    exact hacyc ⟨w.1, w.2.1⟩ (hmap hww)
  obtain ⟨K₀, hK₀⟩ := hasKernel_iff.mp (HasKernel.of_isAcyclic hR_acyc)
  obtain ⟨hind₀, habs₀⟩ := (D.induce R).isKernelSet_iff_sdiff.mp hK₀
  let S : Set V := (B : Set V) ∪ Subtype.val '' K₀
  have hS_ind : ∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v := by
    rintro u (huB | ⟨u', hu', rfl⟩) v (hvB | ⟨v', hv', rfl⟩) hadj
    · exact (Finset.mem_filter.mp (Finset.mem_inter.mp huB).1).2 v hadj
    · exact (Finset.mem_filter.mp (Finset.mem_inter.mp huB).1).2 v'.1 hadj
    · exact u'.2.2 v hvB hadj
    · exact (D.induce R).isIndepSet_iff.mp hind₀ hu' hv' (Digraph.induce_adj.mpr hadj)
  have hsink_sub : {v : V | D.IsSink v} ⊆ S := by
    intro u hu
    have hu' := D.isSink_iff.mp hu
    by_cases huU : u ∈ U
    · exact Or.inl (Finset.mem_coe.mpr
        (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu'⟩, huU⟩))
    · have huR : u ∈ R := ⟨huU, fun b _ hadj ↦ hu' b hadj⟩
      refine Or.inr ⟨⟨u, huR⟩, ?_, rfl⟩
      by_contra hnotK
      obtain ⟨v', _, hadj⟩ := habs₀ ⟨u, huR⟩ hnotK
      exact hu' v'.1 (Digraph.induce_adj.mp hadj)
  have hunabs_sub : (D.closedInNeighborSet S)ᶜ ⊆ (U : Set V) := by
    intro u huN
    by_contra huU
    by_cases hNB : ∃ b ∈ B, D.Adj u b
    · obtain ⟨b, hb, hadj⟩ := hNB
      exact huN (D.mem_closedInNeighborSet_iff.mpr (Or.inr ⟨b, Or.inl hb, hadj⟩))
    · push Not at hNB
      have huR : u ∈ R := ⟨huU, hNB⟩
      by_cases huK : (⟨u, huR⟩ : ↥R) ∈ K₀
      · exact huN (D.mem_closedInNeighborSet_iff.mpr (Or.inl (Or.inr ⟨⟨u, huR⟩, huK, rfl⟩)))
      · obtain ⟨v', hv', hadj⟩ := habs₀ ⟨u, huR⟩ huK
        exact huN (D.mem_closedInNeighborSet_iff.mpr
          (Or.inr ⟨v'.1, Or.inr ⟨v', hv', rfl⟩, Digraph.induce_adj.mp hadj⟩))
  have hzero : {e : V × V | e.1 ∈ S ∧ e.2 ∈ S ∧ D.Adj e.1 e.2} = ∅ := by
    ext ⟨u, v⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hu, hv, hadj⟩
    exact hS_ind u hu v hv hadj
  calc
    kernelSubdivisionNumber D ≤ kernelSubdivisionCost D S :=
      kernelSubdivisionNumber_le_cost hsink_sub
    _ = (D.closedInNeighborSet S)ᶜ.ncard := by
      rw [kernelSubdivisionCost_def, hzero, Set.ncard_empty, zero_add]
    _ ≤ (U : Set V).ncard := Set.ncard_le_ncard hunabs_sub (Set.toFinite _)
    _ = U.card := Set.ncard_coe_finset U

end VariationalFormula

end Papers.arxiv_2312_16651
