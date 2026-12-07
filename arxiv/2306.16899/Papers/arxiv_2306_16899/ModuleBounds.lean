module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.Rule4
public import Papers.arxiv_2306_16899.Teeth
public import Papers.arxiv_2306_16899.Nodam

import Mathlib.Tactic.Linarith

/-!
# Module and Comb Size Bounds (Lemmas 6 and 8)

This module formalizes the `O(k)` size bounds for trivially perfect modules and combs from
Sections 3.2–3.3 of Dumas and Perez (2023),
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`):

* **Lemma 6** (`lem_reducedmodule`): Every trivially perfect module `M` of a graph reduced under
  Rules 2–4 has `|M| ≤ 11k + 2`.
* **Lemma 8** (`lem_combs`): Every comb `(C, R)` of a graph reduced under Rules 2–5 has
  `|C ∪ R| ≤ 45k + 8`.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph

universe u

/-! ### Lemma 6 (`lem:reducedmodule`) and Lemma 8 (`lem:combs`) -/

/-- Helper: connected trivially perfect module bound `|M| ≤ 10k + 2` under Rules 2–4 when `M`
contains no `(k + 1)`-sized anti-matching. -/
private theorem card_connected_tp_module_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hR2 : ReducedRule2 G k) (hR4 : ReducedRule4 G k)
    {M : Set V} (hM_mod : G.IsModule M) (hM_tp : IsTriviallyPerfect (G.induce M))
    (hM_conn : (G.induce M).Connected)
    (hno : ∀ D : Finset (Sym2 V), IsAntiMatching G D → (∀ e ∈ D, ∀ v ∈ e, v ∈ M) → D.card ≤ k) :
    M.ncard ≤ 10 * k + 2 := by
  classical
  have hno_M : ∀ D : Finset (Sym2 M), IsAntiMatching (G.induce M) D → D.card ≤ k := by
    intro D hD
    let D' : Finset (Sym2 V) :=
      D.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hD'_am : IsAntiMatching G D' := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
      · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
        rcases e' with ⟨a, b⟩
        have h1 : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using (hD.1 s(a, b) he').1
        exact ⟨show ¬ (s(a.1, b.1) : Sym2 V).IsDiag by
          rw [Sym2.mk_isDiag_iff]; exact Subtype.val_injective.ne h1, (hD.1 s(a, b) he').2⟩
      · rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
        have hne' : a₁ ≠ a₂ := fun h ↦ hne (congrArg _ h)
        rcases Sym2.mem_map.mp hv₁ with ⟨x₁, hx₁, hx₁v⟩
        rcases Sym2.mem_map.mp hv₂ with ⟨x₂, hx₂, hx₂v⟩
        exact hD.2 ha₁ ha₂ hne' x₁ hx₁ (Subtype.ext (hx₁v.trans hx₂v.symm) ▸ hx₂)
    have hD'_sub : ∀ e ∈ D', ∀ v ∈ e, v ∈ M := by
      intro e he v hv
      rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
      rcases Sym2.mem_map.mp hv with ⟨x, _, rfl⟩
      exact x.2
    have := hno D' hD'_am hD'_sub
    simpa [D'] using this
  -- Helper: any clique module of G[M] is contained in a critical clique of G (hence size ≤ k + 1).
  have hclique_mod_le : ∀ S : Set M, (G.induce M).IsClique S → (G.induce M).IsModule S →
      S.ncard ≤ k + 1 := by
    intro S hScl hSmod
    by_cases hSne : S.Nonempty
    · obtain ⟨u, hu⟩ := hSne
      have hsub : Subtype.val '' S ⊆ criticalCliqueOf G u.1 := by
        rintro _ ⟨v, hv, rfl⟩
        change TrueTwinEq G u.1 v.1
        ext w
        simp only [mem_closedNeighborSet]
        by_cases hwM : w ∈ M
        · by_cases hwS : (⟨w, hwM⟩ : M) ∈ S
          · constructor <;> intro _
            · by_cases h : w = v.1
              · exact Or.inl h
              · exact Or.inr (hScl hv hwS fun heq ↦ h (congrArg Subtype.val heq).symm)
            · by_cases h : w = u.1
              · exact Or.inl h
              · exact Or.inr (hScl hu hwS fun heq ↦ h (congrArg Subtype.val heq).symm)
          · have h1 : w ≠ u.1 := fun h ↦ hwS ((show (⟨w, hwM⟩ : M) = u from Subtype.ext h) ▸ hu)
            have h2 : w ≠ v.1 := fun h ↦ hwS ((show (⟨w, hwM⟩ : M) = v from Subtype.ext h) ▸ hv)
            simp only [h1, h2, false_or]
            exact hSmod.adj_iff_left hwS hu hv
        · have h1 : w ≠ u.1 := fun h ↦ hwM (h ▸ u.2)
          have h2 : w ≠ v.1 := fun h ↦ hwM (h ▸ v.2)
          simp only [h1, h2, false_or]
          exact hM_mod.adj_iff_left hwM u.2 v.2
      have hcrit : IsCriticalClique G (criticalCliqueOf G u.1) :=
        isCriticalClique_iff_exists_eq.mpr ⟨u.1, rfl⟩
      have h1 := (Set.ncard_le_ncard hsub).trans (hR2 _ hcrit)
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at h1
    · rw [Set.not_nonempty_iff_eq_empty] at hSne; rw [hSne, Set.ncard_empty]; omega
  rcases lem_nodam_repaired hM_conn hM_tp hno_M with
    hM_top | ⟨C_M, R_M, U_last, D_M, huniv, hdisj, hVp_M, hVf_M, hR_emp, hR_ne⟩
  · -- G[M] = ⊤: M itself is a clique module of G!
    have hcl : (G.induce M).IsClique (Set.univ : Set M) := fun _ _ _ _ hne ↦ by
      rw [hM_top]; exact hne
    have hmod : (G.induce M).IsModule (Set.univ : Set M) := fun _ hx ↦ (hx trivial).elim
    have h1 := hclique_mod_le Set.univ hcl hmod
    rw [Set.ncard_univ, Nat.card_coe_set_eq] at h1
    omega
  · -- Lift D_M to a genuine comb D of G by expanding Cpart 0 to its full critical clique K₀ in G!
    let zero : Fin D_M.l := ⟨0, D_M.hl⟩
    obtain ⟨u₀, hu₀⟩ := (D_M.Cpart_crit zero).1
    let K₀ : Set V := criticalCliqueOf G u₀.1
    have hC0_sub_K0 : Subtype.val '' D_M.Cpart zero ⊆ K₀ := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu⟩ := isCriticalClique_iff_exists_eq.mp (D_M.Cpart_crit zero)
      have htwin_M : TrueTwinEq (G.induce M) u₀ v := by
        have h1 : TrueTwinEq (G.induce M) u u₀ := by rw [hu] at hu₀; exact hu₀
        have h2 : TrueTwinEq (G.induce M) u v := by rw [hu] at hv; exact hv
        exact h1.symm.trans h2
      change TrueTwinEq G u₀.1 v.1
      ext w
      simp only [mem_closedNeighborSet]
      by_cases hwM : w ∈ M
      · have hmem : (⟨w, hwM⟩ : M) ∈ closedNeighborSet (G.induce M) u₀ ↔
            (⟨w, hwM⟩ : M) ∈ closedNeighborSet (G.induce M) v := by rw [htwin_M]
        simpa [mem_closedNeighborSet, Subtype.ext_iff] using hmem
      · have h1 : w ≠ u₀.1 := fun h ↦ hwM (h ▸ u₀.2)
        have h2 : w ≠ v.1 := fun h ↦ hwM (h ▸ v.2)
        simp only [h1, h2, false_or]
        exact hM_mod.adj_iff_left hwM u₀.2 v.2
    have hK0_inter_M : ∀ x : M, x.1 ∈ K₀ ↔ x ∈ D_M.Cpart zero := by
      intro x
      constructor
      · intro hxK0
        obtain ⟨u, hu⟩ := isCriticalClique_iff_exists_eq.mp (D_M.Cpart_crit zero)
        have huu0 : TrueTwinEq (G.induce M) u u₀ := by rw [hu] at hu₀; exact hu₀
        have hu0x : TrueTwinEq (G.induce M) u₀ x := by
          ext w
          have hmem : w.1 ∈ closedNeighborSet G u₀.1 ↔ w.1 ∈ closedNeighborSet G x.1 := by
            rw [hxK0]
          simpa [mem_closedNeighborSet, Subtype.ext_iff] using hmem
        rw [hu]; exact huu0.trans hu0x
      · intro hx; exact hC0_sub_K0 ⟨x, hx, rfl⟩
    have hK0_out_adj_M : ∀ w ∈ K₀, w ∉ M → ∀ m ∈ M, G.Adj w m := by
      intro w hwK0 hwM m hm
      have hwu0 : G.Adj u₀.1 w := by
        have h1 : w ∈ closedNeighborSet G w := Or.inl rfl
        rw [← hwK0] at h1
        exact h1.resolve_left (fun h ↦ hwM (h ▸ u₀.2))
      exact (hM_mod.adj_iff hwM u₀.2 hm).mp hwu0.symm
    have hCi_crit :
        ∀ i : Fin D_M.l, i ≠ zero → IsCriticalClique G (Subtype.val '' D_M.Cpart i) := by
      intro i hne
      obtain ⟨u, hu⟩ := isCriticalClique_iff_exists_eq.mp (D_M.Cpart_crit i)
      rw [isCriticalClique_iff_exists_eq]
      refine ⟨u.1, ?_⟩
      ext v
      constructor
      · rintro ⟨v', hv', rfl⟩
        have htwin_M : TrueTwinEq (G.induce M) u v' := by rw [hu] at hv'; exact hv'
        ext w
        simp only [mem_closedNeighborSet]
        by_cases hwM : w ∈ M
        · have hmem : (⟨w, hwM⟩ : M) ∈ closedNeighborSet (G.induce M) u ↔
              (⟨w, hwM⟩ : M) ∈ closedNeighborSet (G.induce M) v' := by rw [htwin_M]
          simpa [mem_closedNeighborSet, Subtype.ext_iff] using hmem
        · have h1 : w ≠ u.1 := fun h ↦ hwM (h ▸ u.2)
          have h2 : w ≠ v'.1 := fun h ↦ hwM (h ▸ v'.2)
          simp only [h1, h2, false_or]
          exact hM_mod.adj_iff_left hwM u.2 v'.2
      · intro htwin
        have hvM : v ∈ M := by
          by_contra hvnot
          have hvu : G.Adj u.1 v := by
            have h1 : v ∈ closedNeighborSet G v := Or.inl rfl
            rw [← htwin] at h1
            exact h1.resolve_left (fun h ↦ hvnot (h ▸ u.2))
          -- Since v ∉ M is adjacent to u ∈ M, v is adjacent to all of M, in particular Rpart zero!
          obtain ⟨r, hr⟩ := D_M.Rpart_nonempty zero
          have hvr : G.Adj v r.1 := (hM_mod.adj_iff hvnot u.2 r.2).mp hvu.symm
          have hur : r.1 ∈ closedNeighborSet G u.1 := by
            rw [htwin]; exact Or.inr hvr
          rcases hur with heq | hadj
          · exact Set.disjoint_left.mp D_M.disj_CR
              (D_M.Cpart_subset i (by rw [hu]; exact rfl))
              (D_M.Rpart_subset zero (Subtype.ext heq ▸ hr))
          · have hle : i ≤ zero := (D_M.adj_C_R i u (by rw [hu]; exact rfl) zero r hr).mp hadj
            exact hne (le_antisymm hle (Nat.zero_le i.val))
        refine ⟨⟨v, hvM⟩, ?_, rfl⟩
        rw [hu]
        ext w
        have hmem : w.1 ∈ closedNeighborSet G u.1 ↔ w.1 ∈ closedNeighborSet G v := by rw [htwin]
        simpa [mem_closedNeighborSet, Subtype.ext_iff] using hmem
    let CpartG : Fin D_M.l → Set V := fun i ↦ if i = zero then K₀ else Subtype.val '' D_M.Cpart i
    let RpartG : Fin D_M.l → Set V := fun i ↦ Subtype.val '' D_M.Rpart i
    let CG : Set V := ⋃ i, CpartG i
    let RG : Set V := ⋃ i, RpartG i
    let VpG : Set V := setNeighborSet G M \ K₀
    let VfG : Set V := Subtype.val '' U_last
    have hRG_eq : RG = Subtype.val '' R_M := by
      ext v; simp only [RG, RpartG, Set.mem_iUnion, Set.mem_image, D_M.R_eq]
      exact ⟨fun ⟨i, x, hx, hxv⟩ ↦ ⟨x, ⟨i, hx⟩, hxv⟩, fun ⟨x, ⟨i, hx⟩, hxv⟩ ↦ ⟨i, x, hx, hxv⟩⟩
    have hCG_eq : CG = K₀ ∪ Subtype.val '' C_M := by
      ext v; simp only [CG, CpartG, Set.mem_iUnion, Set.mem_union, Set.mem_image, D_M.C_eq]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : i = zero
        · simp only [h, ↓reduceIte] at hi; exact Or.inl hi
        · simp only [h, ↓reduceIte] at hi
          rcases hi with ⟨x, hx, rfl⟩; exact Or.inr ⟨x, ⟨i, hx⟩, rfl⟩
      · rintro (hK0 | ⟨x, ⟨i, hx⟩, rfl⟩)
        · exact ⟨zero, by simp [hK0]⟩
        · by_cases h : i = zero
          · exact ⟨zero, by simp [hC0_sub_K0 ⟨x, h ▸ hx, rfl⟩]⟩
          · exact ⟨i, by simp [h, hx]⟩
    have hdisj_CRG : Disjoint CG RG := by
      rw [hCG_eq, hRG_eq, Set.disjoint_left]
      rintro v (hvK0 | ⟨x, hxC, rfl⟩) ⟨y, hyR, hyx⟩
      · have hyC0 : y ∈ D_M.Cpart zero := (hK0_inter_M y).mp (hyx ▸ hvK0)
        exact Set.disjoint_left.mp D_M.disj_CR (D_M.Cpart_subset zero hyC0) hyR
      · exact Set.disjoint_left.mp D_M.disj_CR hxC (Subtype.ext hyx ▸ hyR)
    have hVp_disj_CR : Disjoint VpG (CG ∪ RG) := by
      rw [hCG_eq, hRG_eq, Set.disjoint_left]
      rintro v ⟨hvN, hvK0⟩ ((hK | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩)
      · exact hvK0 hK
      · exact hvN.1 x.2
      · exact hvN.1 x.2
    have hVf_disj_CR : Disjoint VfG (CG ∪ RG) := by
      rw [hCG_eq, hRG_eq, Set.disjoint_left]
      rintro v ⟨y, hyU, rfl⟩ ((hK | ⟨x, hxC, hxy⟩) | ⟨x, hxR, hxy⟩)
      · have hyC0 : y ∈ D_M.Cpart zero := (hK0_inter_M y).mp hK
        exact Set.disjoint_left.mp hdisj (Or.inl (D_M.Cpart_subset zero hyC0)) hyU
      · exact Set.disjoint_left.mp hdisj (Or.inl (Subtype.ext hxy ▸ hxC)) hyU
      · exact Set.disjoint_left.mp hdisj (Or.inr (Subtype.ext hxy ▸ hxR)) hyU
    have hCG_sub_M_or_K0 : ∀ x ∈ CG, x ∈ K₀ ∨ x ∈ Subtype.val '' C_M := by
      rw [hCG_eq]; exact fun _ h ↦ h
    let DG : CombDecomp G CG RG := {
      l := D_M.l
      hl := D_M.hl
      Cpart := CpartG
      Rpart := RpartG
      Vp := VpG
      Vf := VfG
      disj_CR := hdisj_CRG
      C_clique := by
        intro x hx y hy hne
        rcases hCG_sub_M_or_K0 x hx with hxK | ⟨x', hx', rfl⟩ <;>
          rcases hCG_sub_M_or_K0 y hy with hyK | ⟨y', hy', rfl⟩
        · exact (isCriticalClique_iff_exists_eq.mpr ⟨u₀.1, rfl⟩).isClique hxK hyK hne
        · by_cases hxM : x ∈ M
          · exact D_M.C_clique (D_M.Cpart_subset zero ((hK0_inter_M ⟨x, hxM⟩).mp hxK)) hy'
              (fun h ↦ hne (congrArg Subtype.val h))
          · exact hK0_out_adj_M x hxK hxM y'.1 y'.2
        · by_cases hyM : y ∈ M
          · exact D_M.C_clique hx' (D_M.Cpart_subset zero ((hK0_inter_M ⟨y, hyM⟩).mp hyK))
              (fun h ↦ hne (congrArg Subtype.val h))
          · exact (hK0_out_adj_M y hyK hyM x'.1 x'.2).symm
        · exact D_M.C_clique hx' hy' (fun h ↦ hne (congrArg Subtype.val h))
      Cpart_crit := fun i ↦ by
        by_cases h : i = zero
        · simp only [CpartG, h, ↓reduceIte]
          exact isCriticalClique_iff_exists_eq.mpr ⟨u₀.1, rfl⟩
        · simp only [CpartG, h, ↓reduceIte]; exact hCi_crit i h
      Cpart_disj := by
        intro i j hne
        by_cases hi : i = zero <;> by_cases hj : j = zero
        · exact (hne (hi.trans hj.symm)).elim
        · simp only [CpartG, hi, hj, ↓reduceIte]
          rw [Set.disjoint_left]
          rintro _ hxK ⟨y, hy, rfl⟩
          exact Set.disjoint_left.mp (D_M.Cpart_disj (hi ▸ hne)) ((hK0_inter_M y).mp hxK) hy
        · simp only [CpartG, hi, hj, ↓reduceIte]
          rw [Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ hxK
          exact Set.disjoint_left.mp (D_M.Cpart_disj (hj ▸ hne)) hx ((hK0_inter_M x).mp hxK)
        · simp only [CpartG, hi, hj, ↓reduceIte]
          exact Set.disjoint_image_of_injective Subtype.val_injective (D_M.Cpart_disj hne)
      C_eq := rfl
      Rpart_nonempty := fun i ↦ (D_M.Rpart_nonempty i).image _
      Rpart_disj := fun _ _ hne ↦
        Set.disjoint_image_of_injective Subtype.val_injective (D_M.Rpart_disj hne)
      Rpart_nonadj := by
        rintro i j hne _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hadj
        exact D_M.Rpart_nonadj hne u hu v hv hadj
      Rpart_tp := fun i ↦ by
        let emb : G.induce (RpartG i) ↪g (G.induce M).induce (D_M.Rpart i) :=
          { toFun := fun ⟨v, hv⟩ ↦
              have hM : v ∈ M := by rcases hv with ⟨x, _, rfl⟩; exact x.2
              ⟨⟨v, hM⟩, by
                rcases hv with ⟨x, hx, hxv⟩
                have : (⟨v, hM⟩ : M) = x := Subtype.ext hxv.symm
                exact this ▸ hx⟩
            inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
              Subtype.ext (congrArg (fun z : D_M.Rpart i ↦ z.1.1) h)
            map_rel_iff' := Iff.rfl }
        exact (D_M.Rpart_tp i).of_embedding emb
      Rpart_mod := by
        rintro i x hx _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        by_cases hxM : x ∈ M
        · exact (D_M.Rpart_mod i).adj_iff (fun h ↦ hx ⟨⟨x, hxM⟩, h, rfl⟩) hu hv
        · exact hM_mod.adj_iff hxM u.2 v.2
      R_eq := rfl
      adj_C_R := by
        rintro i x hx j _ ⟨y, hy, rfl⟩
        by_cases hi : i = zero
        · simp only [CpartG, hi, ↓reduceIte] at hx
          rw [hi]
          refine iff_of_true ?_ (Nat.zero_le j.val)
          by_cases hxM : x ∈ M
          · exact (D_M.adj_C_R zero ⟨x, hxM⟩ ((hK0_inter_M ⟨x, hxM⟩).mp hx) j y hy).mpr
              (Nat.zero_le j.val)
          · exact hK0_out_adj_M x hx hxM y.1 y.2
        · simp only [CpartG, hi, ↓reduceIte] at hx
          rcases hx with ⟨x', hx', rfl⟩
          exact D_M.adj_C_R i x' hx' j y hy
      disj_Vp_Vf := Set.disjoint_left.mpr fun _ hv ⟨x, _, hxv⟩ ↦ hv.1.1 (hxv ▸ x.2)
      disj_Vp_CR := hVp_disj_CR
      disj_Vf_CR := hVf_disj_CR
      ext_C := fun x hx ↦ by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨hwCR, hxw⟩
          by_cases hwM : w ∈ M
          · right
            have h1 : (⟨w, hwM⟩ : M) ∈ C_M ∪ R_M ∪ U_last := huniv ▸ Set.mem_univ _
            have hnotC : (⟨w, hwM⟩ : M) ∉ C_M := fun h ↦
              hwCR (Or.inl (hCG_eq ▸ Or.inr ⟨⟨w, hwM⟩, h, rfl⟩))
            have hnotR : (⟨w, hwM⟩ : M) ∉ R_M := fun h ↦
              hwCR (Or.inr (hRG_eq ▸ ⟨⟨w, hwM⟩, h, rfl⟩))
            exact ⟨⟨w, hwM⟩, h1.resolve_left (fun h ↦ h.elim hnotC hnotR), rfl⟩
          · left
            have hwNotK0 : w ∉ K₀ := fun h ↦ hwCR (Or.inl (hCG_eq ▸ Or.inl h))
            have hwN : w ∈ setNeighborSet G M := by
              rcases hCG_sub_M_or_K0 x hx with hxK | ⟨x', _, rfl⟩
              · have hx_eq : closedNeighborSet G u₀.1 = closedNeighborSet G x := hxK
                have h1 : w ∈ closedNeighborSet G u₀.1 := by rw [hx_eq]; exact Or.inr hxw
                exact ⟨hwM, u₀.1, u₀.2, h1.resolve_left (fun h ↦ hwM (h ▸ u₀.2))⟩
              · exact ⟨hwM, x'.1, x'.2, hxw⟩
            exact ⟨hwN, hwNotK0⟩
        · rintro (⟨hwN, hwNotK0⟩ | ⟨w', hw', rfl⟩)
          · refine ⟨fun h ↦ Set.disjoint_left.mp hVp_disj_CR ⟨hwN, hwNotK0⟩ h, ?_⟩
            rcases hCG_sub_M_or_K0 x hx with hxK | ⟨x', _, rfl⟩
            · obtain ⟨hwM, m, hm, hmw⟩ := hwN
              have hu0w : G.Adj u₀.1 w := (hM_mod.adj_iff_left hwM u₀.2 hm).mpr hmw
              have hx_eq : closedNeighborSet G u₀.1 = closedNeighborSet G x := hxK
              have h1 : w ∈ closedNeighborSet G x := by rw [← hx_eq]; exact Or.inr hu0w
              exact h1.resolve_left (fun h ↦ hwNotK0 (h ▸ hxK))
            · obtain ⟨hwM, m, hm, hmw⟩ := hwN
              exact (hM_mod.adj_iff_left hwM x'.2 hm).mpr hmw
          · refine ⟨fun h ↦ Set.disjoint_left.mp hVf_disj_CR ⟨w', hw', rfl⟩ h, ?_⟩
            rcases hCG_sub_M_or_K0 x hx with hxK | ⟨x', hx', rfl⟩
            · by_cases hxM : x ∈ M
              · have hxC : (⟨x, hxM⟩ : M) ∈ C_M :=
                  D_M.Cpart_subset zero ((hK0_inter_M ⟨x, hxM⟩).mp hxK)
                have hmem : w' ∈ {z : M | z ∉ C_M ∪ R_M ∧ (G.induce M).Adj ⟨x, hxM⟩ z} := by
                  rw [D_M.ext_C ⟨x, hxM⟩ hxC, hVp_M, hVf_M, Set.empty_union]; exact hw'
                exact hmem.2
              · exact hK0_out_adj_M x hxK hxM w'.1 w'.2
            · have hmem : w' ∈ {z : M | z ∉ C_M ∪ R_M ∧ (G.induce M).Adj x' z} := by
                rw [D_M.ext_C x' hx', hVp_M, hVf_M, Set.empty_union]; exact hw'
              exact hmem.2
      ext_R := fun y hy ↦ by
        rw [hRG_eq] at hy
        rcases hy with ⟨y', hy', rfl⟩
        ext w
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hwCR, hyw⟩
          have hwM : w ∉ M := by
            intro hwM
            have h1 : (⟨w, hwM⟩ : M) ∈ C_M ∪ R_M ∪ U_last := huniv ▸ Set.mem_univ _
            have hnotC : (⟨w, hwM⟩ : M) ∉ C_M := fun h ↦
              hwCR (Or.inl (hCG_eq ▸ Or.inr ⟨⟨w, hwM⟩, h, rfl⟩))
            have hnotR : (⟨w, hwM⟩ : M) ∉ R_M := fun h ↦
              hwCR (Or.inr (hRG_eq ▸ ⟨⟨w, hwM⟩, h, rfl⟩))
            have hmem : (⟨w, hwM⟩ : M) ∈ {z : M | z ∉ C_M ∪ R_M ∧ (G.induce M).Adj y' z} :=
              ⟨fun h ↦ h.elim hnotC hnotR, hyw⟩
            rw [D_M.ext_R y' hy', hVp_M] at hmem
            exact hmem
          exact ⟨⟨hwM, y'.1, y'.2, hyw⟩, fun h ↦ hwCR (Or.inl (hCG_eq ▸ Or.inl h))⟩
        · rintro ⟨⟨hwM, m, hm, hmw⟩, hwNotK0⟩
          exact ⟨fun h ↦ Set.disjoint_left.mp hVp_disj_CR ⟨⟨hwM, m, hm, hmw⟩, hwNotK0⟩ h,
            (hM_mod.adj_iff_left hwM y'.2 hm).mpr hmw⟩ }
    have hCG_le : CG.ncard ≤ 6 * k + 2 := obs_shaft hR2 hR4 DG
    have hCM_le : C_M.ncard ≤ 6 * k + 2 := by
      have hsub : Subtype.val '' C_M ⊆ CG := hCG_eq ▸ Set.subset_union_right
      have h1 := (Set.ncard_le_ncard hsub).trans hCG_le
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at h1
    have hM_eq : M.ncard = C_M.ncard + R_M.ncard + U_last.ncard := by
      have h1 : (C_M ∪ R_M ∪ U_last).ncard = (C_M ∪ R_M).ncard + U_last.ncard :=
        Set.ncard_union_eq hdisj
      have h2 : (C_M ∪ R_M).ncard = C_M.ncard + R_M.ncard := Set.ncard_union_eq D_M.disj_CR
      rw [huniv, Set.ncard_univ, Nat.card_coe_set_eq, h2] at h1
      exact h1
    by_cases hU : U_last = ∅
    · have hR_le : R_M.ncard ≤ 4 * k := hR_emp hU
      have hU0 : U_last.ncard = 0 := by rw [hU, Set.ncard_empty]
      omega
    · have hUne : U_last.Nonempty := Set.nonempty_iff_ne_empty.mpr hU
      obtain ⟨hUcrit, hR_le⟩ := hR_ne hUne
      have hU_le : U_last.ncard ≤ k + 1 := hclique_mod_le U_last hUcrit.isClique hUcrit.isModule
      -- Note k ≥ 1 because R_M and U_last are nonempty, disjoint, and non-adjacent!
      have hk_pos : 1 ≤ k := by
        obtain ⟨r, hr⟩ := D_M.Rpart_nonempty zero
        obtain ⟨u, hu⟩ := hUne
        have hrR : r ∈ R_M := D_M.Rpart_subset zero hr
        have hru_ne : r ≠ u := fun h ↦ Set.disjoint_left.mp hdisj (Or.inr hrR) (h ▸ hu)
        have hru_nadj : ¬ (G.induce M).Adj r u := by
          intro hadj
          have hmem : u ∈ {z : M | z ∉ C_M ∪ R_M ∧ (G.induce M).Adj r z} :=
            ⟨fun h ↦ Set.disjoint_left.mp hdisj h hu, hadj⟩
          rw [D_M.ext_R r hrR, hVp_M] at hmem
          exact hmem
        have hD1 : IsAntiMatching (G.induce M) {s(r, u)} := by
          refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
          · rw [Finset.mem_singleton.mp he]
            exact ⟨by simp [Sym2.mk_isDiag_iff, hru_ne], hru_nadj⟩
          · rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne
            exact (hne rfl).elim
        have := hno_M {s(r, u)} hD1
        simpa using this
      omega

/-- **Lemma 6** (`lem:reducedmodule`): If `(G, k)` is reduced under Rules 2, 3, and 4, then every
trivially perfect module `M` of `G` has `|M| ≤ 11k + 2`. -/
theorem lem_reducedmodule {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (hR2 : ReducedRule2 G k) (hR3 : ReducedRule3 G k) (hR4 : ReducedRule4 G k)
    {M : Set V} (hM_mod : G.IsModule M) (hM_tp : IsTriviallyPerfect (G.induce M)) :
    M.ncard ≤ 11 * k + 2 := by
  classical
  by_cases hex : ∃ D : Finset (Sym2 V), IsAntiMatching G D ∧
      (∀ e ∈ D, ∀ v ∈ e, v ∈ M) ∧ k + 1 ≤ D.card
  · obtain ⟨D, hD, hDM, hDcard⟩ := hex
    obtain ⟨D₀, hD₀sub, hD₀card⟩ := Finset.exists_subset_card_eq hDcard
    have hD₀am : IsAntiMatching G D₀ :=
      ⟨fun e he ↦ hD.1 e (hD₀sub he), fun _ he₁ _ he₂ hne ↦ hD.2 (hD₀sub he₁) (hD₀sub he₂) hne⟩
    have hD₀M : ∀ e ∈ D₀, ∀ v ∈ e, v ∈ M := fun e he ↦ hDM e (hD₀sub he)
    have hsub := hR3 M hM_mod hM_tp D₀ hD₀am hD₀M (le_of_eq hD₀card.symm)
    have hcard := (Set.ncard_le_ncard hsub).trans (by
      rw [Set.ncard_coe_finset, card_antiMatchingVerts hD₀am, hD₀card])
    omega
  · push Not at hex
    have hno : ∀ D : Finset (Sym2 V), IsAntiMatching G D →
        (∀ e ∈ D, ∀ v ∈ e, v ∈ M) → D.card ≤ k := fun D hD hDM ↦ by
      have := hex D hD hDM; omega
    -- Each connected component K of G[M] is a connected TP module of G, hence |K| ≤ 10k + 2!
    have hcomp_bound : ∀ K : (G.induce M).ConnectedComponent, K.supp.ncard ≤ 10 * k + 2 := by
      intro K
      let KV : Set V := Subtype.val '' K.supp
      have hKV_sub : KV ⊆ M := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hKV_mod : G.IsModule KV := by
        intro x hx u v hu hv
        rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
        by_cases hxM : x ∈ M
        · have hxnotK : (⟨x, hxM⟩ : M) ∉ K.supp := fun h ↦ hx ⟨_, h, rfl⟩
          exact iff_of_false
            (fun hadj ↦ hxnotK ((ConnectedComponent.eq.mpr
              (Adj.reachable (show (G.induce M).Adj ⟨x, hxM⟩ u' from hadj))).trans hu'))
            (fun hadj ↦ hxnotK ((ConnectedComponent.eq.mpr
              (Adj.reachable (show (G.induce M).Adj ⟨x, hxM⟩ v' from hadj))).trans hv'))
        · exact hM_mod.adj_iff hxM u'.2 v'.2
      have hKV_tp : IsTriviallyPerfect (G.induce KV) :=
        hM_tp.of_embedding {
          toFun := fun ⟨v, hv⟩ ↦ ⟨v, hKV_sub hv⟩
          inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
          map_rel_iff' := Iff.rfl }
      have hKV_conn : (G.induce KV).Connected := by
        obtain ⟨x₀, hx₀⟩ := K.nonempty_supp
        have : Nonempty KV := ⟨⟨x₀.1, ⟨x₀, hx₀, rfl⟩⟩⟩
        refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
        rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
        obtain ⟨p⟩ := ConnectedComponent.exact (ha'.trans hb'.symm)
        have hwalk : ∀ {x y : M} (q : (G.induce M).Walk x y) (hx : x ∈ K.supp),
            (G.induce KV).Reachable ⟨x.1, ⟨x, hx, rfl⟩⟩
              ⟨y.1, ⟨y, (ConnectedComponent.eq.mpr ⟨q.reverse⟩).trans hx, rfl⟩⟩ := by
          intro x y q
          induction q with
          | nil => intro _; exact Reachable.refl _
          | @cons x y z hxy q ih =>
            intro hx
            have hy : y ∈ K.supp := (ConnectedComponent.eq.mpr (Adj.reachable hxy.symm)).trans hx
            have hstep : (G.induce KV).Adj ⟨x.1, ⟨x, hx, rfl⟩⟩ ⟨y.1, ⟨y, hy, rfl⟩⟩ := hxy
            exact (Adj.reachable hstep).trans (ih hy)
        exact hwalk p ha'
      have hKV_no : ∀ D : Finset (Sym2 V), IsAntiMatching G D →
          (∀ e ∈ D, ∀ v ∈ e, v ∈ KV) → D.card ≤ k := fun D hD hDK ↦
        hno D hD (fun e he v hv ↦ hKV_sub (hDK e he v hv))
      have h1 := card_connected_tp_module_le hR2 hR4 hKV_mod hKV_tp hKV_conn hKV_no
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at h1
    by_cases hex_big : ∃ K : (G.induce M).ConnectedComponent, k < K.supp.ncard
    · -- At most one component K₁ has size > k, and all other components total ≤ k!
      obtain ⟨K₁, hK₁_big⟩ := hex_big
      let A : Set V := Subtype.val '' K₁.supp
      let B : Set V := M \ A
      have hA_le : A.ncard ≤ 10 * k + 2 := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact hcomp_bound K₁
      have hA_big : k + 1 ≤ A.ncard := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]; omega
      have hB_le : B.ncard ≤ k := by
        by_contra hgt; push Not at hgt
        have hdisj : Disjoint A B := disjoint_sdiff_self_right
        have hnonadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
          rintro a ⟨a', ha', rfl⟩ b ⟨hbM, hbA⟩ hab
          exact hbA ⟨⟨b, hbM⟩, (ConnectedComponent.eq.mpr
            (Adj.reachable (show (G.induce M).Adj ⟨b, hbM⟩ a' from hab.symm))).trans ha', rfl⟩
        obtain ⟨D, hDam, hDAB, hDcard⟩ :=
          exists_antiMatching_of_disjoint_nonadj hdisj hnonadj hA_big hgt
        have hDM : ∀ e ∈ D, ∀ v ∈ e, v ∈ M := fun e he v hv ↦ by
          rcases hDAB e he v hv with ⟨x, _, rfl⟩ | ⟨hvM, _⟩
          · exact x.2
          · exact hvM
        have := hno D hDam hDM; omega
      have hM_eq : M = A ∪ B := by
        ext v; simp only [B, Set.mem_union, Set.mem_sdiff]
        exact ⟨fun hv ↦ if h : v ∈ A then Or.inl h else Or.inr ⟨hv, h⟩,
          fun h ↦ h.elim (fun ⟨x, _, hxv⟩ ↦ hxv ▸ x.2) And.left⟩
      have hcard := Set.ncard_union_le A B
      rw [← hM_eq] at hcard
      omega
    · -- Every component of G[M] has size ≤ k, so |M| ≤ 3k ≤ 11k + 2!
      push Not at hex_big
      have hno_M : ∀ D : Finset (Sym2 M), IsAntiMatching (G.induce M) D → D.card ≤ k := by
        intro D hD
        let D' : Finset (Sym2 V) :=
          D.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
        have hD'_am : IsAntiMatching G D' := by
          refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
          · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
            rcases e' with ⟨a, b⟩
            have h1 : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using (hD.1 s(a, b) he').1
            exact ⟨show ¬ (s(a.1, b.1) : Sym2 V).IsDiag by
              rw [Sym2.mk_isDiag_iff]; exact Subtype.val_injective.ne h1, (hD.1 s(a, b) he').2⟩
          · rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
            rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
            have hne' : a₁ ≠ a₂ := fun h ↦ hne (congrArg _ h)
            rcases Sym2.mem_map.mp hv₁ with ⟨x₁, hx₁, hx₁v⟩
            rcases Sym2.mem_map.mp hv₂ with ⟨x₂, hx₂, hx₂v⟩
            exact hD.2 ha₁ ha₂ hne' x₁ hx₁ (Subtype.ext (hx₁v.trans hx₂v.symm) ▸ hx₂)
        have hD'_sub : ∀ e ∈ D', ∀ v ∈ e, v ∈ M := fun e he v hv ↦ by
          rcases Finset.mem_map.mp he with ⟨_, _, rfl⟩
          rcases Sym2.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2
        have := hno D' hD'_am hD'_sub
        simpa [D'] using this
      have h1 := card_le_three_mul_of_components_le hno_M hex_big
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
      omega

/-- **Lemma 8** (`lem:combs`): If `(G, k)` is reduced under Rules 2–5, then every comb `(C, R)` of
`G` satisfies `|C ∪ R| ≤ 45k + 8`. -/
theorem lem_combs {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (hR2 : ReducedRule2 G k) (hR3 : ReducedRule3 G k)
    (hR4 : ReducedRule4 G k) (hR5 : ReducedRule5 G k)
    {C R : Set V} (D : CombDecomp G C R) :
    (C ∪ R).ncard ≤ 45 * k + 8 := by
  classical
  have hC_le : C.ncard ≤ 6 * k + 2 := obs_shaft hR2 hR4 D
  have hR_le : R.ncard ≤ 39 * k + 6 := by
    have hRlist_len : D.Rlist.length = D.l := D.length_Rlist
    have hR_sum : (D.Rlist.map Finset.card).sum = R.ncard := by
      have h1 := D.sum_map_card_Rlist_take D.l le_rfl
      have htake : D.Rlist.take D.l = D.Rlist := List.take_of_length_le (by rw [hRlist_len])
      rw [htake] at h1; rw [h1]
      congr 1; ext v
      simp only [D.R_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, i.isLt, hi⟩⟩
    have hR_bound : ∀ X ∈ D.Rlist, X.card ≤ 11 * k + 2 := by
      intro X hX
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
      rw [D.card_getElem_Rlist i hi]
      exact lem_reducedmodule hR2 hR3 hR4
        (D.Rpart_mod ⟨i, D.length_Rlist ▸ hi⟩) (D.Rpart_tp ⟨i, D.length_Rlist ▸ hi⟩)
    by_contra hgt
    push Not at hgt
    have htot : 2 * k + 1 ≤ (D.Rlist.map Finset.card).sum := by omega
    obtain ⟨pa, hpa⟩ := exists_isRPacking (by omega : 1 ≤ 2 * k + 1) htot
    have hpa_sum : ((D.Rlist.take pa).map Finset.card).sum ≤ 13 * k + 2 := by
      have := obs_packing (by omega : 1 ≤ 2 * k + 1) (by omega : 1 ≤ 11 * k + 2) hR_bound hpa
      omega
    have htot_rev : 2 * k + 1 ≤ (D.Rlist.reverse.map Finset.card).sum := by
      rw [List.map_reverse, List.sum_reverse]; exact htot
    obtain ⟨pc, hpc⟩ := exists_isRPacking (by omega : 1 ≤ 2 * k + 1) htot_rev
    have hpc_bound : ∀ X ∈ D.Rlist.reverse, X.card ≤ 11 * k + 2 := fun X hX ↦
      hR_bound X (List.mem_reverse.mp hX)
    have hpc_sum : ((D.Rlist.reverse.take pc).map Finset.card).sum ≤ 13 * k + 2 := by
      have := obs_packing (by omega : 1 ≤ 2 * k + 1) (by omega : 1 ≤ 11 * k + 2) hpc_bound hpc
      omega
    have hpa_le : pa ≤ D.l := hRlist_len ▸ hpa.2.1
    have hpc_le : pc ≤ D.l := by simpa [hRlist_len] using hpc.2.1
    -- Sum of remaining prefix `D.Rlist.take (D.l - pc)` is at least `26k + 5 ≥ 2k + 1`!
    have hsplit_c : ((D.Rlist.take (D.l - pc)).map Finset.card).sum +
        ((D.Rlist.reverse.take pc).map Finset.card).sum = R.ncard := by
      rw [D.sum_map_card_Rlist_take (D.l - pc) (Nat.sub_le _ _),
        D.sum_map_card_Rlist_reverse_take pc hpc_le, ← Set.ncard_union_eq]
      · congr 1; ext v
        simp only [D.R_eq, Set.mem_union, Set.mem_iUnion, exists_prop]
        constructor
        · rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩) <;> exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩
          by_cases h : i.val < D.l - pc
          · exact Or.inl ⟨i, h, hi⟩
          · exact Or.inr ⟨i, by omega, hi⟩
      · rw [Set.disjoint_left]
        intro v hv1 hv2
        simp only [Set.mem_iUnion, exists_prop] at hv1 hv2
        rcases hv1 with ⟨i, hi, hvi⟩; rcases hv2 with ⟨j, hj, hvj⟩
        exact Set.disjoint_left.mp (D.Rpart_disj (fun h ↦ by subst h; omega)) hvi hvj
    have htot_mid : 2 * k + 1 ≤ (((D.Rlist.take (D.l - pc)).reverse).map Finset.card).sum := by
      rw [List.map_reverse, List.sum_reverse]; omega
    obtain ⟨pb, hpb⟩ := exists_isRPacking (by omega : 1 ≤ 2 * k + 1) htot_mid
    have hpb_bound : ∀ X ∈ (D.Rlist.take (D.l - pc)).reverse, X.card ≤ 11 * k + 2 := fun X hX ↦
      hR_bound X (List.mem_of_mem_take (List.mem_reverse.mp hX))
    have hpb_sum : ((((D.Rlist.take (D.l - pc)).reverse).take pb).map Finset.card).sum ≤
        13 * k + 2 := by
      have := obs_packing (by omega : 1 ≤ 2 * k + 1) (by omega : 1 ≤ 11 * k + 2) hpb_bound hpb
      omega
    have hpb_le : pb ≤ D.l - pc := by
      have hlen : ((D.Rlist.take (D.l - pc)).reverse).length = D.l - pc := by
        rw [List.length_reverse, List.length_take, hRlist_len]; omega
      exact hlen ▸ hpb.2.1
    have hbc_le : pb + pc ≤ D.l := by omega
    have hlt_sum : pa + pb + pc < D.l := by
      by_contra hge
      push Not at hge
      have hcov : R.ncard ≤
          (⋃ (i : Fin D.l) (_ : i.val < pa), D.Rpart i).ncard +
          (⋃ (i : Fin D.l) (_ : D.l - pc - pb ≤ i.val ∧ i.val < D.l - pc), D.Rpart i).ncard +
          (⋃ (i : Fin D.l) (_ : D.l - pc ≤ i.val), D.Rpart i).ncard := by
        calc R.ncard ≤
              (((⋃ (i : Fin D.l) (_ : i.val < pa), D.Rpart i) ∪
                (⋃ (i : Fin D.l) (_ : D.l - pc - pb ≤ i.val ∧ i.val < D.l - pc), D.Rpart i)) ∪
               (⋃ (i : Fin D.l) (_ : D.l - pc ≤ i.val), D.Rpart i)).ncard := by
              refine Set.ncard_le_ncard fun v hv ↦ ?_
              rw [D.R_eq] at hv
              rcases Set.mem_iUnion.mp hv with ⟨i, hi⟩
              by_cases h1 : i.val < pa
              · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨h1, hi⟩⟩))
              · by_cases h2 : i.val < D.l - pc
                · exact Or.inl (Or.inr
                    (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨by omega, h2⟩, hi⟩⟩))
                · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hi⟩⟩)
          _ ≤ ((⋃ (i : Fin D.l) (_ : i.val < pa), D.Rpart i) ∪
               (⋃ (i : Fin D.l) (_ : D.l - pc - pb ≤ i.val ∧ i.val < D.l - pc), D.Rpart i)).ncard +
              (⋃ (i : Fin D.l) (_ : D.l - pc ≤ i.val), D.Rpart i).ncard := Set.ncard_union_le _ _
          _ ≤ _ := Nat.add_le_add_right (Set.ncard_union_le _ _) _
      rw [← D.sum_map_card_Rlist_take pa hpa_le, ← D.sum_map_card_Rlist_mid_take hbc_le,
        ← D.sum_map_card_Rlist_reverse_take pc hpc_le] at hcov
      omega
    have heq := hR5 D pa pb pc hpa hpc hpb (le_of_lt hlt_sum)
    omega
  have h1 := Set.ncard_union_le C R
  omega

end Papers.arxiv_2306_16899

end
