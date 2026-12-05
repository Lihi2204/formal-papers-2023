module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Papers.arxiv_2309_06944.Basic

import Mathlib.Tactic.FinCases

/-!
# Base Cases: $K_{3,3}$ and the Petersen Graph

Circuit-hitting base cases for Section 3 of `arXiv:2309.06944` (*Three-cuts are a charm: acyclicity
in 3-connected cubic graphs*): $K_{3,3}$, characterization of triangle-free cubic graphs on 6
vertices as $K_{3,3}$, and the Petersen graph.

## Main declarations
- `hasCircuitHitting_completeBipartiteGraph_fin3`
- `exists_iso_completeBipartiteGraph_fin3_of_isCubic_card_six_triangleFree`
- `hasCircuitHitting_petersenGraph`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (6-vertex base case, line 197): `hasCircuitHitting_completeBipartiteGraph_fin3`,
  `exists_iso_completeBipartiteGraph_fin3_of_isCubic_card_six_triangleFree`.
- Section 3 (Claim 4 Petersen case, line 444): `hasCircuitHitting_petersenGraph`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 6. Base Cases: $K_{3,3}$ and the Petersen Graph -/

section BaseCases

variable {V : Type*}

private lemma simpleCycle_length_ne_three_of_triangleFree {G : SimpleGraph V}
    (h : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) (C : SimpleCycle G) :
    C.length ≠ 3 := fun hlen ↦ by
  obtain ⟨u, c, _, rfl⟩ := C.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk] at hlen
  match c with
  | .cons hab (.cons hbc (.cons hcd .nil)) => exact h _ _ _ hab hbc hcd.symm
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    simp at hlen

private lemma simpleCycle_length_ne_four_of_c4Free {G : SimpleGraph V}
    (h : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (C : SimpleCycle G) : C.length ≠ 4 := fun hlen ↦ by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk] at hlen
  match c with
  | .cons hab (.cons hbc (.cons hcd (.cons hde .nil))) =>
    have hnodup := hc.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    exact (h _ _ _ _ hab hbc hcd hde).elim
      (fun heq ↦ hnodup.2.1.2 heq.symm) (fun heq ↦ hnodup.1.2.1 heq)
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hlen

private lemma IsCubic.exists_hit_of_two_pms_inter_singleton [Finite V] {G : SimpleGraph V}
    (hG : IsCubic G) {M₁ M₂ : Set (Sym2 V)} (hM₁ : IsPerfectMatchingSet G M₁)
    (hM₂ : IsPerfectMatchingSet G M₂) {e : Sym2 V} (hinter : M₁ ∩ M₂ = {e})
    (C : SimpleCycle G) : ∃ f ∈ M₁ ∪ M₂, f ∈ C.edges := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra! hmiss
  have hcardC := card_verts_eq_length C; have h3 := C.three_le_length
  have hex_v : ∃ v ∈ cycleVerts C, v ∉ e := by
    induction e using Sym2.inductionOn with
    | _ u₁ u₂ =>
      by_contra! hsub
      have hle := Set.ncard_le_ncard (s := (cycleVerts C)) (t := ({u₁, u₂} : Set V))
        (fun v hv ↦ by simpa [Sym2.mem_iff] using hsub v hv)
      have h2 : ({u₁, u₂} : Set V).ncard ≤ 2 := by
        rw [show ({u₁, u₂} : Set V) = (({u₁, u₂} : Finset _) : Set _) by simp, Set.ncard_coe_finset]
        exact Finset.card_le_two
      omega
  obtain ⟨v, hvC, hve⟩ := hex_v
  obtain ⟨w₁, hw₁⟩ := (hM₁.2 v).exists; obtain ⟨w₂, hw₂⟩ := (hM₂.2 v).exists
  have hw_ne : w₁ ≠ w₂ := fun h ↦ by
    subst h
    have hmem : s(v, w₁) ∈ ({e} : Set (Sym2 V)) := hinter ▸ ⟨hw₁, hw₂⟩
    exact hve ((Set.mem_singleton_iff.mp hmem) ▸ Sym2.mem_mk_left v w₁)
  let NC := (G.neighborFinset v).filter fun w ↦ s(v, w) ∈ C.edges
  have hNC2 : NC.card = 2 := card_neighborFinset_filter_cycle C hvC
  have hw₁_not : w₁ ∉ NC := fun h ↦ hmiss _ (Or.inl hw₁) (Finset.mem_filter.mp h).2
  have hw₂_not : w₂ ∉ NC := fun h ↦ hmiss _ (Or.inr hw₂) (Finset.mem_filter.mp h).2
  have hsub : insert w₁ (insert w₂ NC) ⊆ G.neighborFinset v := fun w hw ↦ by
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | rfl | h
    · exact (mem_neighborFinset _ _ _).mpr (hM₁.1 hw₁)
    · exact (mem_neighborFinset _ _ _).mpr (hM₂.1 hw₂)
    · exact (Finset.mem_filter.mp h).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hw_ne, hw₁_not]), Finset.card_insert_of_notMem hw₂_not,
    hNC2, card_neighborFinset_eq_degree, hG.degree_eq v] at hle; omega

/-- $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) satisfies `HasCircuitHitting`. -/
theorem hasCircuitHitting_completeBipartiteGraph_fin3 :
    HasCircuitHitting (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  have hcub : IsCubic G := fun v ↦ by
    rcases v with i | j
    · have h : G.neighborSet (Sum.inl i) = Sum.inr '' Set.univ := by
        ext x; rcases x with a | b <;> simp [G]
      rw [h, Sum.inr_injective.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]; rfl
    · have h : G.neighborSet (Sum.inr j) = Sum.inl '' Set.univ := by
        ext x; rcases x with a | b <;> simp [G]
      rw [h, Sum.inl_injective.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]; rfl
  let pm : Equiv.Perm (Fin 3) → Set (Sym2 (Fin 3 ⊕ Fin 3)) := fun σ ↦
    {e | ∃ i : Fin 3, e = s(Sum.inl i, Sum.inr (σ i))}
  have hpm : ∀ σ : Equiv.Perm (Fin 3), IsPerfectMatchingSet G (pm σ) := fun σ ↦
    ⟨fun _ ⟨_, hi⟩ ↦ by subst hi; simp [G], fun v ↦ v.casesOn
      (fun i ↦ ⟨Sum.inr (σ i), ⟨i, rfl⟩, fun _ ⟨_, hi'⟩ ↦
        (Sym2.eq_iff.mp hi').elim (fun ⟨h1, h2⟩ ↦ by cases h1; exact h2)
          (fun ⟨h1, _⟩ ↦ by cases h1)⟩)
      (fun j ↦ ⟨Sum.inl (σ.symm j), ⟨σ.symm j, by simp [Sym2.eq_swap]⟩, fun _ ⟨_, hi'⟩ ↦
        (Sym2.eq_iff.mp hi').elim (fun ⟨h1, _⟩ ↦ by cases h1)
          (fun ⟨h1, h2⟩ ↦ by cases h1; rw [h2, Equiv.symm_apply_apply])⟩)⟩
  have hpm_mem : ∀ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3),
      s(Sum.inl i, Sum.inr j) ∈ pm σ ↔ σ i = j := fun σ i j ↦
    ⟨fun ⟨_, hi'⟩ ↦ (Sym2.eq_iff.mp hi').elim
        (fun ⟨h1, h2⟩ ↦ by cases h1; cases h2; rfl) (fun ⟨h1, _⟩ ↦ by cases h1),
      fun h ↦ ⟨i, by rw [h]⟩⟩
  intro e he 𝒞 h𝒞
  have hpair : ∀ f ∈ G.edgeSet, ∃ i j : Fin 3, f = s(Sum.inl i, Sum.inr j) := fun f hf ↦ by
    induction f using Sym2.inductionOn with
    | _ u v =>
      rcases u with i | j <;> rcases v with i' | j'
      · simp [G] at hf
      · exact ⟨i, j', rfl⟩
      · exact ⟨i', j, Sym2.eq_swap⟩
      · simp [G] at hf
  obtain ⟨i₀, j₀, rfl⟩ := hpair e he
  let p : Equiv.Perm (Fin 3) := Equiv.swap i₀ 0; let q : Equiv.Perm (Fin 3) := Equiv.swap j₀ 0
  let σ₁ : Equiv.Perm (Fin 3) := p.trans q
  let σ₂ : Equiv.Perm (Fin 3) := (p.trans (Equiv.swap 1 2)).trans q
  have hσ₁ : σ₁ i₀ = j₀ := by simp [σ₁, p, q]
  have hσ₂ : σ₂ i₀ = j₀ := by simp [σ₂, p, q, Equiv.swap_apply_of_ne_of_ne]
  have hinter : pm σ₁ ∩ pm σ₂ = {s(Sum.inl i₀, Sum.inr j₀)} := by
    ext f; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_,
      fun h ↦ h ▸ ⟨(hpm_mem σ₁ i₀ j₀).mpr hσ₁, (hpm_mem σ₂ i₀ j₀).mpr hσ₂⟩⟩
    obtain ⟨i, j, rfl⟩ := hpair f ((hpm σ₁).1 h1)
    have heq : σ₁ i = σ₂ i := ((hpm_mem σ₁ i j).mp h1).trans ((hpm_mem σ₂ i j).mp h2).symm
    have hi : i = i₀ := by
      by_contra hne
      have hsw : Equiv.swap (1 : Fin 3) 2 (p i) = p i := (q.injective heq).symm
      have hpi : p i ≠ 0 := fun h ↦ hne (p.injective (by simpa [p] using h))
      have : p i = 0 ∨ p i = 1 ∨ p i = 2 := by omega
      rcases this with h0 | h1' | h2'
      · exact hpi h0
      · rw [h1'] at hsw; exact absurd hsw (by decide)
      · rw [h2'] at hsw; exact absurd hsw (by decide)
    subst hi; rw [← (hpm_mem σ₁ i j).mp h1, hσ₁]
  have hlen4 : ∀ C : SimpleCycle G, 4 ≤ C.length := fun C ↦ by
    have := C.three_le_length
    have := simpleCycle_length_ne_three_of_triangleFree
      (fun a b c hab hbc hac ↦ by rcases a with _ | _ <;> rcases b with _ | _ <;>
        rcases c with _ | _ <;> simp [G] at hab hbc hac) C
    omega
  by_cases h𝒞empty : 𝒞 = ∅
  · subst h𝒞empty; exact ⟨pm σ₁, hpm σ₁, (hpm_mem σ₁ i₀ j₀).mpr hσ₁, fun _ h ↦ h.elim⟩
  · obtain ⟨C, hC⟩ := Set.nonempty_iff_ne_empty.mpr h𝒞empty
    have h𝒞_sing : ∀ C' ∈ 𝒞, C' = C := fun C' hC' ↦ by
      by_contra hne
      have hsum := Set.ncard_union_eq (h𝒞 hC' hC hne)
      have hle : ((cycleVerts C') ∪ (cycleVerts C)).ncard ≤ 6 := by
        have h1 := Set.ncard_le_ncard (Set.subset_univ ((cycleVerts C') ∪ (cycleVerts C)))
        rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h1; simpa using h1
      rw [card_verts_eq_length, card_verts_eq_length] at hsum
      have := hlen4 C'; have := hlen4 C; omega
    rcases hcub.exists_hit_of_two_pms_inter_singleton (hpm σ₁) (hpm σ₂) hinter C with
      ⟨f, hf₁ | hf₂, hfC⟩
    · exact ⟨pm σ₁, hpm σ₁, (hpm_mem σ₁ i₀ j₀).mpr hσ₁, fun C' hC' ↦ ⟨f, hf₁, h𝒞_sing C' hC' ▸ hfC⟩⟩
    · exact ⟨pm σ₂, hpm σ₂, (hpm_mem σ₂ i₀ j₀).mpr hσ₂, fun C' hC' ↦ ⟨f, hf₂, h𝒞_sing C' hC' ▸ hfC⟩⟩

/-- Every triangle-free cubic graph on 6 vertices is isomorphic to $K_{3,3}$. -/
theorem exists_iso_completeBipartiteGraph_fin3_of_isCubic_card_six_triangleFree [Fintype V]
    {G : SimpleGraph V} (hG : IsCubic G) (hcard : Fintype.card V = 6)
    (htri : ∀ C : SimpleCycle G, C.length ≠ 3) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  have hno_tri : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w := fun u v w huv hvw huw ↦ by
    have hwalk : (Walk.cons huv (Walk.cons hvw (Walk.cons huw.symm Walk.nil))).IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, by simp, by simp [huv.ne.symm, hvw.ne, huw.ne.symm]⟩
      rw [Walk.isTrail_def]
      simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨fun h ↦ (Sym2.eq_iff.mp h).elim (fun h1 ↦ huv.ne h1.1) (fun h1 ↦ huw.ne h1.1),
        fun h ↦ (Sym2.eq_iff.mp h).elim (fun h1 ↦ huw.ne h1.1) (fun h2 ↦ hvw.ne h2.2)⟩,
        fun h ↦ (Sym2.eq_iff.mp h).elim (fun h1 ↦ hvw.ne h1.1) (fun h1 ↦ huv.ne h1.1.symm)⟩
    exact htri (SimpleCycle.ofWalk _ hwalk) (by simp [SimpleCycle.length_ofWalk])
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let B : Finset V := G.neighborFinset v₀; let A : Finset V := Bᶜ
  have hB_card : B.card = 3 := by rw [card_neighborFinset_eq_degree, hG.degree_eq v₀]
  have hA_card : A.card = 3 := by
    have hsum : B.card + A.card = Fintype.card V := Finset.card_add_card_compl B; omega
  have hB_nbr : ∀ b ∈ B, G.neighborFinset b = A := fun b hb ↦
    Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_compl.mpr fun hxB ↦
        hno_tri v₀ b x ((mem_neighborFinset G v₀ b).mp hb) ((mem_neighborFinset G b x).mp hx)
          ((mem_neighborFinset G v₀ x).mp hxB))
      (by rw [hA_card, card_neighborFinset_eq_degree, hG.degree_eq b])
  have hA_nbr : ∀ a ∈ A, G.neighborFinset a = B := fun a ha ↦
    (Finset.eq_of_subset_of_card_le
      (fun b hb ↦ (mem_neighborFinset G a b).mpr
        (((mem_neighborFinset G b a).mp (by rw [hB_nbr b hb]; exact ha)).symm))
      (by rw [card_neighborFinset_eq_degree, hG.degree_eq a, hB_card])).symm
  let eAB : V ≃ {v : V // v ∈ A} ⊕ {v : V // v ∈ B} :=
    { toFun := fun v ↦ if hv : v ∈ A then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, by simpa [A] using hv⟩,
      invFun := fun s ↦ s.elim Subtype.val Subtype.val,
      left_inv := fun v ↦ by dsimp; split_ifs <;> rfl,
      right_inv := fun s ↦ s.casesOn (fun ⟨_, hv⟩ ↦ by simp [hv])
        (fun ⟨v, hv⟩ ↦ by have hvA : v ∉ A := by simp [A, hv];
                          simp [hvA]) }
  let e : V ≃ Fin 3 ⊕ Fin 3 := eAB.trans (Equiv.sumCongr
    (Fintype.equivFinOfCardEq (by simp [hA_card])) (Fintype.equivFinOfCardEq (by simp [hB_card])))
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  have hadj_iff : G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
    by_cases hu : u ∈ A
    · have huB : u ∉ B := by simpa [A] using hu
      simp only [hu, huB, true_and, false_and, or_false]; rw [← mem_neighborFinset, hA_nbr u hu]
    · have huB : u ∈ B := by simpa [A] using hu
      simp only [hu, huB, false_and, true_and, false_or]; rw [← mem_neighborFinset, hB_nbr u huB]
  rw [hadj_iff]; dsimp [e, eAB]
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;>
    simp [hu, hv, show u ∈ B ↔ u ∉ A by simp [A], show v ∈ B ↔ v ∉ A by simp [A]]

private def petersenPM (idx : Fin 6) : Finset (Sym2 (Fin 5 × Bool)) :=
  match idx with
  | ⟨0, _⟩ => {s((0, false), (0, true)), s((1, false), (1, true)), s((2, false), (2, true)),
      s((3, false), (3, true)), s((4, false), (4, true))}
  | ⟨k + 1, hk⟩ => let r : Fin 5 := ⟨k, by omega⟩
    {s((r, false), (r, true)), s((r + 1, false), (r + 2, false)), s((r + 3, false), (r + 4, false)),
      s((r + 1, true), (r + 3, true)), s((r + 2, true), (r + 4, true))}

private lemma isPerfectMatchingSet_petersenPM (idx : Fin 6) :
    IsPerfectMatchingSet petersenGraph (petersenPM idx : Set (Sym2 (Fin 5 × Bool))) := by
  have hsub : ∀ e ∈ petersenPM idx, e ∈ petersenGraph.edgeSet := by fin_cases idx <;> decide
  have hdeg : ∀ v : Fin 5 × Bool,
      ((Finset.univ : Finset (Fin 5 × Bool)).filter fun w ↦ s(v, w) ∈ petersenPM idx).card = 1 := by
    fin_cases idx <;> decide
  refine ⟨fun e he ↦ hsub e he, fun v ↦ ?_⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdeg v)
  have hw_m : w ∈ (Finset.univ : Finset (Fin 5 × Bool)).filter
      fun w' ↦ s(v, w') ∈ petersenPM idx := by rw [hw]; simp
  exact ⟨w, (Finset.mem_filter.mp hw_m).2, fun w' hw' ↦ by
    have : w' ∈ (Finset.univ : Finset (Fin 5 × Bool)).filter fun w' ↦ s(v, w') ∈ petersenPM idx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩
    simpa [hw] using this⟩

private lemma petersenGraph_no_triangle :
    ∀ a b c : Fin 5 × Bool,
      petersenGraph.Adj a b → petersenGraph.Adj b c → ¬ petersenGraph.Adj a c := by
  have h : ∀ a : Fin 5 × Bool, ∀ b ∈ petersenGraph.neighborFinset a,
      ∀ c ∈ petersenGraph.neighborFinset a, ¬ petersenGraph.Adj b c := by decide
  exact fun a b c hab hbc hac ↦
    h a b ((mem_neighborFinset _ _ _).mpr hab) c ((mem_neighborFinset _ _ _).mpr hac) hbc

private lemma petersenGraph_five_le_length (C : SimpleCycle petersenGraph) : 5 ≤ C.length := by
  have h3 := C.three_le_length
  have hne3 := simpleCycle_length_ne_three_of_triangleFree petersenGraph_no_triangle C
  have hne4 := simpleCycle_length_ne_four_of_c4Free (fun a b c d hab hbc hcd hda ↦ by
    have h : ∀ x y : Fin 5 × Bool, x ≠ y →
        (petersenGraph.neighborFinset x ∩ petersenGraph.neighborFinset y).card ≤ 1 := by decide
    by_contra hne; push Not at hne
    have h2 : 2 ≤ (petersenGraph.neighborFinset a ∩ petersenGraph.neighborFinset c).card :=
      Finset.one_lt_card.mpr ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hab,
        (mem_neighborFinset _ _ _).mpr hbc.symm⟩, d, Finset.mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr hda.symm, (mem_neighborFinset _ _ _).mpr hcd⟩, hne.2⟩
    have := h a c hne.1; omega) C
  omega

private lemma petersenGraph_exists_two_pms (e : Sym2 (Fin 5 × Bool))
    (he : e ∈ petersenGraph.edgeSet) :
    ∃ i j : Fin 6, i ≠ j ∧ e ∈ petersenPM i ∧ e ∈ petersenPM j ∧
      (petersenPM i : Set _) ∩ (petersenPM j : Set _) = {e} := by
  have hpair : ∀ i j : Fin 6, i ≠ j → (petersenPM i ∩ petersenPM j).card = 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hall : ∀ u v : Fin 5 × Bool, petersenGraph.Adj u v →
      ∃ i j : Fin 6, i ≠ j ∧ s(u, v) ∈ petersenPM i ∧ s(u, v) ∈ petersenPM j := by decide
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨i, j, hij, hei, hej⟩ := hall u v he
    refine ⟨i, j, hij, hei, hej, ?_⟩
    rw [← Finset.coe_inter, ← Finset.coe_singleton]; congr 1
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨hei, hej⟩, fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hpair i j hij)
    have h1 : x = y := by simpa [hy] using hx
    have h2 : s(u, v) = y := by simpa [hy] using Finset.mem_inter.mpr ⟨hei, hej⟩
    exact h1.trans h2.symm

private lemma petersenGraph_five_cycle_induced (C : SimpleCycle petersenGraph) (hC5 : C.length = 5)
    {u v : Fin 5 × Bool} (hu : u ∈ cycleVerts C) (hv : v ∈ cycleVerts C)
    (huv : petersenGraph.Adj u v) :
    s(u, v) ∈ C.edges := by
  classical
  by_contra hnot
  let Nu := (petersenGraph.neighborFinset u).filter fun w ↦ s(u, w) ∈ C.edges
  let Nv := (petersenGraph.neighborFinset v).filter fun w ↦ s(v, w) ∈ C.edges
  have hNu2 : Nu.card = 2 := card_neighborFinset_filter_cycle C hu
  have hNv2 : Nv.card = 2 := card_neighborFinset_filter_cycle C hv
  have hsub_u : Nu ⊆ (cycleVerts C).toFinset \ {u, v} := fun w hw ↦ by
    simp only [Nu, Finset.mem_filter, mem_neighborFinset] at hw
    simp only [Finset.mem_sdiff, Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨s(u, w), hw.2, Sym2.mem_mk_right u w⟩, hw.1.ne.symm, fun h ↦ hnot (h ▸ hw.2)⟩
  have hsub_v : Nv ⊆ (cycleVerts C).toFinset \ {u, v} := fun w hw ↦ by
    simp only [Nv, Finset.mem_filter, mem_neighborFinset] at hw
    simp only [Finset.mem_sdiff, Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨s(v, w), hw.2, Sym2.mem_mk_right v w⟩,
      fun h ↦ hnot (Sym2.eq_swap ▸ (h ▸ hw.2)), hw.1.ne.symm⟩
  have hrem3 : ((cycleVerts C).toFinset \ {u, v}).card = 3 := by
    have hsub2 : ({u, v} : Finset (Fin 5 × Bool)) ⊆ (cycleVerts C).toFinset := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [hu, hv]
    rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair huv.ne,
      ← Set.ncard_eq_toFinset_card', card_verts_eq_length, hC5]
  have hne : (Nu ∩ Nv).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle := Finset.card_le_card (Finset.union_subset hsub_u hsub_v)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hempty),
      hNu2, hNv2, hrem3] at hle; omega
  obtain ⟨z, hz⟩ := hne; rw [Finset.mem_inter] at hz
  exact petersenGraph_no_triangle u z v
    ((mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hz.1).1)
    ((mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hz.2).1).symm huv

private lemma petersenGraph_pm_eq_edgeCut_of_miss_five_cycle (C : SimpleCycle petersenGraph)
    (hC5 : C.length = 5) {M : Set (Sym2 (Fin 5 × Bool))}
    (hM : IsPerfectMatchingSet petersenGraph M) (hCmiss : ∀ f ∈ M, f ∉ C.edges) :
    M = edgeCut petersenGraph (cycleVerts C) := by
  classical
  have hcub : IsCubic petersenGraph :=
    isCubic_iff_isRegularOfDegree.mpr isRegularOfDegree_petersenGraph
  have hcardV : Fintype.card (Fin 5 × Bool) = 10 := by decide
  have hsub : M ⊆ edgeCut petersenGraph (cycleVerts C) := fun f hf ↦ by
    induction f using Sym2.inductionOn with
    | _ u v =>
      have huv : petersenGraph.Adj u v := hM.1 hf
      refine ⟨huv, Sym2.crosses_mk_iff.mpr ?_⟩
      by_cases hu : u ∈ cycleVerts C <;> by_cases hv : v ∈ cycleVerts C
      · exact (hCmiss _ hf (petersenGraph_five_cycle_induced C hC5 hu hv huv)).elim
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hv, hu⟩
      · exfalso
        have hout : ∀ x ∈ cycleVerts C, ∃ y ∈ (cycleVerts C)ᶜ \ {u, v}, s(x, y) ∈ M :=
          fun x hx ↦ by
          obtain ⟨y, hxy⟩ := (hM.2 x).exists
          refine ⟨y, ⟨fun hy ↦ hCmiss _ hxy (petersenGraph_five_cycle_induced C hC5 hx hy
              (hM.1 hxy)), fun h ↦ h.elim
              (fun hyu ↦ hv ((hM.eq_of_mem_left (Sym2.eq_swap ▸ hyu ▸ hxy) hf) ▸ hx))
              (fun hyv ↦ hu ((hM.eq_of_mem_left (Sym2.eq_swap ▸ hyv ▸ hxy)
                (Sym2.eq_swap ▸ hf)) ▸ hx))⟩, hxy⟩
        choose g hg_mem hg_M using hout
        let φ : Fin 5 × Bool → Fin 5 × Bool := fun x ↦ if hx : x ∈ cycleVerts C then g x hx else u
        have hginj : Set.InjOn φ (cycleVerts C) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
          simp only [φ, dite_eq_left hx₁, dite_eq_left hx₂] at heq
          exact hM.eq_of_mem_left (Sym2.eq_swap ▸ hg_M x₁ hx₁) (heq ▸ Sym2.eq_swap ▸ hg_M x₂ hx₂)
        have hle := Set.ncard_le_ncard (s := φ '' (cycleVerts C)) (t := (cycleVerts C)ᶜ \ {u, v})
          (by rintro _ ⟨x, hx, rfl⟩; simp only [φ, dite_eq_left hx]; exact hg_mem x hx)
        rw [Set.InjOn.ncard_image hginj, card_verts_eq_length, hC5] at hle
        have hc5 : (cycleVerts C)ᶜ.ncard = 5 := by
          have := ncard_add_ncard_compl (cycleVerts C)
          rw [card_verts_eq_length, hC5, hcardV] at this
          omega
        have hlt : ((cycleVerts C)ᶜ \ {u, v}).ncard < (cycleVerts C)ᶜ.ncard :=
          Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hs ↦ (hs hu).2 (Set.mem_insert u {v})⟩
        omega
  have hM_ge5 : 5 ≤ M.ncard := by
    choose g hg using fun x : Fin 5 × Bool ↦ (hM.2 x).exists
    have hinj : Set.InjOn (fun x ↦ s(x, g x)) (cycleVerts C) := fun x₁ hx₁ x₂ hx₂ heq ↦
      (Sym2.eq_iff.mp heq).elim And.left fun ⟨_, h2⟩ ↦
        (((Sym2.crosses_mk_iff.mp (hsub (hg x₁)).2).elim And.right fun ⟨_, h'⟩ ↦
          (h' hx₁).elim) (h2 ▸ hx₂)).elim
    have hle := Set.ncard_le_ncard (s := (fun x ↦ s(x, g x)) '' (cycleVerts C)) (t := M)
      (by rintro _ ⟨x, _, rfl⟩; exact hg x)
    rwa [Set.InjOn.ncard_image hinj, card_verts_eq_length, hC5] at hle
  have hcutC5 : (edgeCut petersenGraph (cycleVerts C)).ncard = 5 := by
    have hdeg := hcub.sum_degree_induce_add_edgeCut (cycleVerts C)
    have hV5 : (cycleVerts C).ncard = 5 := by rw [card_verts_eq_length, hC5]
    have hE5 : (petersenGraph.induce (cycleVerts C)).edgeSet.ncard = 5 := by
      have hge := length_le_ncard_edgeSet_induce_verts C
      have hle := Set.ncard_le_ncard
        (s := Sym2.map Subtype.val '' (petersenGraph.induce (cycleVerts C)).edgeSet)
        (t := (C.edges : Set (Sym2 (Fin 5 × Bool)))) (by
          rintro _ ⟨x, hx, rfl⟩; induction x using Sym2.inductionOn with
          | _ a b => exact petersenGraph_five_cycle_induced C hC5 a.2 b.2 hx)
      rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        Set.ncard_coe_finset] at hle
      have : C.edges.card = 5 := hC5; omega
    omega
  exact Set.eq_of_subset_of_ncard_le hsub (by omega)

/-- The Petersen graph satisfies `HasCircuitHitting`. -/
theorem hasCircuitHitting_petersenGraph : HasCircuitHitting petersenGraph := by
  classical
  have hcub : IsCubic petersenGraph :=
    isCubic_iff_isRegularOfDegree.mpr isRegularOfDegree_petersenGraph
  intro e he 𝒞 h𝒞
  obtain ⟨i, j, _, hei, hej, hinter⟩ := petersenGraph_exists_two_pms e he
  let M₁ : Set (Sym2 (Fin 5 × Bool)) := (petersenPM i : Set _)
  let M₂ : Set (Sym2 (Fin 5 × Bool)) := (petersenPM j : Set _)
  have hM₁ := isPerfectMatchingSet_petersenPM i; have hM₂ := isPerfectMatchingSet_petersenPM j
  have hneM : M₁ ≠ M₂ := fun heq ↦ by
    have h1 : (M₁ ∩ M₂).ncard = 1 := by rw [hinter, Set.ncard_singleton]
    have h5 : (petersenPM i).card = 5 := by fin_cases i <;> decide
    rw [← heq, Set.inter_self, Set.ncard_coe_finset] at h1; omega
  by_cases h𝒞empty : 𝒞 = ∅
  · subst h𝒞empty; exact ⟨M₁, hM₁, hei, fun _ h ↦ h.elim⟩
  · obtain ⟨C₁, hC₁⟩ := Set.nonempty_iff_ne_empty.mpr h𝒞empty
    by_cases hsing : ∀ C ∈ 𝒞, C = C₁
    · rcases hcub.exists_hit_of_two_pms_inter_singleton hM₁ hM₂ hinter C₁ with ⟨f, hf₁ | hf₂, hfC⟩
      · exact ⟨M₁, hM₁, hei, fun C hC ↦ ⟨f, hf₁, hsing C hC ▸ hfC⟩⟩
      · exact ⟨M₂, hM₂, hej, fun C hC ↦ ⟨f, hf₂, hsing C hC ▸ hfC⟩⟩
    · push Not at hsing; obtain ⟨C₂, hC₂, hne12⟩ := hsing
      have hdisj12 : Disjoint (cycleVerts C₁) (cycleVerts C₂) := h𝒞 hC₁ hC₂ (Ne.symm hne12)
      have h51 := petersenGraph_five_le_length C₁; have h52 := petersenGraph_five_le_length C₂
      have hcardV : Fintype.card (Fin 5 × Bool) = 10 := by decide
      have hsum := Set.ncard_union_eq hdisj12
      have hle10 : ((cycleVerts C₁) ∪ (cycleVerts C₂)).ncard ≤ 10 := by
        have hle := Set.ncard_le_ncard (Set.subset_univ ((cycleVerts C₁) ∪ (cycleVerts C₂)))
        rwa [Set.ncard_univ, Nat.card_eq_fintype_card, hcardV] at hle
      rw [card_verts_eq_length, card_verts_eq_length] at hsum
      have hlen1 : C₁.length = 5 := by omega
      have hlen2 : C₂.length = 5 := by omega
      have huniv : (cycleVerts C₁) ∪ (cycleVerts C₂) = Set.univ := Set.eq_of_subset_of_ncard_le
        (Set.subset_univ _) (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hsum, hlen1, hlen2,
          hcardV])
      have hcompl12 : (cycleVerts C₂) = (cycleVerts C₁)ᶜ := Set.ext fun v ↦
        ⟨fun hv2 hv1 ↦ Set.disjoint_left.mp hdisj12 hv1 hv2,
          (by rw [← Set.mem_union, huniv]; trivial :
            v ∈ cycleVerts C₁ ∨ v ∈ cycleVerts C₂).resolve_left⟩
      have h𝒞_pair : ∀ C ∈ 𝒞, C = C₁ ∨ C = C₂ := fun C hC ↦ by
        by_contra hnot; push Not at hnot
        have hC3 : 3 ≤ C.edges.card := C.three_le_length
        obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < C.edges.card)
        induction f using Sym2.inductionOn with
        | _ a b =>
          have haU : a ∈ cycleVerts C₁ ∨ a ∈ cycleVerts C₂ := by
            rw [← Set.mem_union, huniv]; trivial
          exact haU.elim
            (Set.disjoint_left.mp (h𝒞 hC hC₁ hnot.1) ⟨s(a, b), hf, Sym2.mem_mk_left a b⟩)
            (Set.disjoint_left.mp (h𝒞 hC hC₂ hnot.2) ⟨s(a, b), hf, Sym2.mem_mk_left a b⟩)
      have hhit_both : ∀ M : Set (Sym2 (Fin 5 × Bool)),
          IsPerfectMatchingSet petersenGraph M → M ≠ edgeCut petersenGraph (cycleVerts C₁) →
          (∃ f ∈ M, f ∈ C₁.edges) ∧ (∃ f ∈ M, f ∈ C₂.edges) := fun M hM hne ↦ by
        by_contra hnot; rw [not_and_or] at hnot; push Not at hnot
        exact hne (hnot.elim (petersenGraph_pm_eq_edgeCut_of_miss_five_cycle C₁ hlen1 hM)
          fun hm2 ↦ by rw [petersenGraph_pm_eq_edgeCut_of_miss_five_cycle C₂ hlen2 hM hm2,
            hcompl12, edgeCut_compl])
      by_cases h1 : M₁ = edgeCut petersenGraph (cycleVerts C₁)
      · have hb := hhit_both M₂ hM₂ (fun h ↦ hneM (h1.trans h.symm))
        exact ⟨M₂, hM₂, hej, fun C hC ↦ (h𝒞_pair C hC).elim (· ▸ hb.1) (· ▸ hb.2)⟩
      · have hb := hhit_both M₁ hM₁ h1
        exact ⟨M₁, hM₁, hei, fun C hC ↦ (h𝒞_pair C hC).elim (· ▸ hb.1) (· ▸ hb.2)⟩
end BaseCases
end Papers.arxiv_2309_06944
