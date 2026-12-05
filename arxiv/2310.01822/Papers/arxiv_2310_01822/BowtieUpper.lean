module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Simón Piga, Bjarne Schülke,
   "Simplicial Tur\'an problems", arXiv:2310.01822, https://arxiv.org/abs/2310.01822. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01822.Defs
public import Papers.arxiv_2310_01822.BowtieLink

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper Bound for the Bowtie Simplicial Turán Problem

`V₁`-symmetrization, link-walk (`←`) hierarchy, elimination of outside vertices `V₃`, and
inductive proof of the upper bound `\mathrm{ex}(n, B) ≤ (9/8)\binom{n}{2} + (21/16)n + C` for
Conlon, Piga, and Schülke's *Simplicial Turán problems* (`arXiv:2310.01822`), under standard Lean
axioms.

## Main declarations

- `edgeCount_le_symmetrizeV1`, `v1Set_subset_symmetrizeV1`, `IsV1Symmetrized`,
  `exists_symmetrized_of_not_embeds`, `matchingOfV1`.
- `Backtrack`, `BacktrackSet`, `claim_nolongbacktrack`, `mem_V2_iff`, `claim_posstowlkdwn`,
  `lem_V2_only_one_star`.
- `claim_no3edge_in_V3`, `claim_V2_large_of_V3_nonempty`, `v3_eq_empty`.
- `edgeCount_le_of_v3_empty`, `theorem_bowtie`.

## Source correspondence

`main.tex`: Section 1 & Section 2, Claim 2.6, Lemma 2.7, Lemma 2.8, Claim 2.9, Claims 2.11–2.12.
Note: `exists_symmetrized_of_not_embeds`
maximizes external face count `extCount H V₁ v` and iterates to stabilize `V₁`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2310_01822

/-! ### 1. `V₁`-Symmetrization -/

section V1Symmetrization

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `symmetrizeV1` does not decrease `edgeCount` when `v₀` maximizes `extCount` over `S` and no
`3`-edge meets `S` in `≥ 2` vertices. -/
theorem edgeCount_le_symmetrizeV1 {H : SimplicialComplex V} {S : Finset V}
    (h3 : ∀ e ∈ H.faces, #e ≤ 3) (hS3 : ∀ e ∈ H.faces, #e = 3 → #(e ∩ S) ≤ 1)
    {v₀ : V} (hv₀S : v₀ ∈ S) (hmax : ∀ x ∈ S, extCount H S x ≤ extCount H S v₀) :
    H.edgeCount ≤ (symmetrizeV1 H S v₀).edgeCount := by
  classical
  let H' := symmetrizeV1 H S v₀
  have hsplit : ∀ F : SimplicialComplex V,
      (∀ e ∈ F.faces, #e ≤ 3) → (∀ e ∈ F.faces, #e = 3 → #(e ∩ S) ≤ 1) →
      F.edgeCount = #(F.faces.filter (fun e ↦ Disjoint e S)) +
        #(F.faces.filter (fun e ↦ e ⊆ S ∧ #e = 2)) + ∑ x ∈ S, extCount F S x := by
    intro F hF3 hFS3
    rw [SimplicialComplex.edgeCount_def]
    have hU : F.faces = F.faces.filter (fun e ↦ Disjoint e S) ∪
        F.faces.filter (fun e ↦ e ⊆ S ∧ #e = 2) ∪
        S.biUnion (fun x ↦ F.faces.filter (fun e ↦ x ∈ e ∧ ∀ y ∈ e, y ∈ S → y = x)) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
      refine ⟨fun he ↦ ?_, by rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨_, _, he, _⟩) <;> exact he⟩
      by_cases hdisj : Disjoint e S
      · exact Or.inl (Or.inl ⟨he, hdisj⟩)
      · obtain ⟨x, hxe, hxS⟩ := Finset.not_disjoint_iff.mp hdisj
        by_cases hext : ∀ y ∈ e, y ∈ S → y = x
        · exact Or.inr ⟨x, hxS, he, hxe, hext⟩
        · push Not at hext
          rcases hext with ⟨y, hye, hyS, hyx⟩
          have h2e : 2 ≤ #(e ∩ S) := Finset.one_lt_card.mpr
            ⟨x, Finset.mem_inter.mpr ⟨hxe, hxS⟩, y, Finset.mem_inter.mpr ⟨hye, hyS⟩, hyx.symm⟩
          have hle3 := hF3 e he
          have hne3 : #e ≠ 3 := fun h3e ↦ by have := hFS3 e he h3e; omega
          have hle_inter := Finset.card_le_card (Finset.inter_subset_left (s₁ := e) (s₂ := S))
          have h2card : #e = 2 := by omega
          have heq := Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_left (s₁ := e) (s₂ := S)) (by omega)
          exact Or.inl (Or.inr ⟨he, fun z hz ↦ (Finset.mem_inter.mp (heq ▸ hz)).2, h2card⟩)
    have hd1 : Disjoint (F.faces.filter (fun e ↦ Disjoint e S))
        (F.faces.filter (fun e ↦ e ⊆ S ∧ #e = 2)) :=
      Finset.disjoint_filter.mpr fun e _ hdisj ⟨hes, hc⟩ ↦ by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #e)
        exact Finset.disjoint_left.mp hdisj hx (hes hx)
    have hd2 : Disjoint (F.faces.filter (fun e ↦ Disjoint e S) ∪
        F.faces.filter (fun e ↦ e ⊆ S ∧ #e = 2))
        (S.biUnion (fun x ↦ F.faces.filter (fun e ↦ x ∈ e ∧ ∀ y ∈ e, y ∈ S → y = x))) := by
      rw [Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_, Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_⟩
      · rcases Finset.mem_biUnion.mp h2 with ⟨x, hxS, he2⟩
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp h1).2
          (Finset.mem_filter.mp he2).2.1 hxS
      · rcases Finset.mem_filter.mp h1 with ⟨_, hes, hc⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨x, _, he2⟩
        obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < #e) x
        exact hyx ((Finset.mem_filter.mp he2).2.2 y hy (hes hy))
    have hdisj_bi : (S : Set V).PairwiseDisjoint
        (fun x ↦ F.faces.filter (fun e ↦ x ∈ e ∧ ∀ y ∈ e, y ∈ S → y = x)) :=
      fun x hx y _ hxy ↦ Finset.disjoint_filter.mpr fun e _ hx1 hy1 ↦ hxy (hy1.2 x hx1.1 hx)
    rw [congrArg Finset.card hU, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_biUnion hdisj_bi]
    rfl
  have hH'3 : ∀ e ∈ H'.faces, #e ≤ 3 := fun e he ↦ by
    rcases mem_symmetrizeV1_faces_iff.mp he with ⟨_, hH⟩ | ⟨_, hc⟩ | ⟨x, _, f, hfS, rfl, hvf⟩
    · exact h3 e hH
    · omega
    · have hle3 := h3 _ hvf
      rw [Finset.card_insert_of_notMem fun h ↦ (Finset.mem_sdiff.mp (hfS h)).2 hv₀S] at hle3
      exact (Finset.card_insert_le _ _).trans hle3
  have hH'S3 : ∀ e ∈ H'.faces, #e = 3 → #(e ∩ S) ≤ 1 := fun e he hc ↦ by
    rcases mem_symmetrizeV1_three he hc with ⟨hdisj, _⟩ | ⟨x, _, _, hrest, _⟩
    · rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]; omega
    · refine (Finset.card_le_card (show e ∩ S ⊆ {x} from fun y hy ↦ ?_)).trans_eq
        (Finset.card_singleton x)
      rcases Finset.mem_inter.mp hy with ⟨hye, hyS⟩
      by_contra hyx
      exact hrest y hye (Finset.mem_singleton.not.mp hyx) hyS
  rw [hsplit H h3 hS3, hsplit H' hH'3 hH'S3]
  have hpart1 : #(H.faces.filter (fun e ↦ Disjoint e S)) ≤
      #(H'.faces.filter (fun e ↦ Disjoint e S)) := Finset.card_le_card fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨heH, hdisj⟩
    exact Finset.mem_filter.mpr ⟨mem_symmetrizeV1_faces_iff.mpr (Or.inl ⟨hdisj, heH⟩), hdisj⟩
  have hpart2 : #(H.faces.filter (fun e ↦ e ⊆ S ∧ #e = 2)) ≤
      #(H'.faces.filter (fun e ↦ e ⊆ S ∧ #e = 2)) := Finset.card_le_card fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨_, hes, hc⟩
    exact Finset.mem_filter.mpr
      ⟨mem_symmetrizeV1_faces_iff.mpr (Or.inr (Or.inl ⟨hes, by omega⟩)), hes, hc⟩
  have hpart3 : ∑ x ∈ S, extCount H S x ≤ ∑ x ∈ S, extCount H' S x := by
    refine Finset.sum_le_sum fun x hxS ↦ (hmax x hxS).trans ?_
    rw [extCount_def, extCount_def]
    refine Finset.card_le_card_of_injOn (fun e ↦ insert x (e.erase v₀)) (fun e he ↦ by
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heH, hv0e, hext⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_symmetrizeV1_faces_iff.mpr
        (Or.inr (Or.inr ⟨x, hxS, e.erase v₀, fun y hy ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hyS ↦ (Finset.ne_of_mem_erase hy)
            (hext y (Finset.mem_of_mem_erase hy) hyS)⟩, rfl, by rwa [Finset.insert_erase hv0e]⟩)),
        Finset.mem_insert_self _ _, fun y hy hyS ↦ ?_⟩)
      rcases Finset.mem_insert.mp hy with rfl | hye
      · rfl
      · exact absurd hyS fun h ↦ (Finset.ne_of_mem_erase hye)
          (hext y (Finset.mem_of_mem_erase hye) h)) (fun e₁ he₁ e₂ he₂ hEq ↦ by
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
      have hx1 : x ∉ e₁.erase v₀ := fun h ↦
        (Finset.ne_of_mem_erase h) (h1.2.2 x (Finset.mem_of_mem_erase h) hxS)
      have hx2 : x ∉ e₂.erase v₀ := fun h ↦
        (Finset.ne_of_mem_erase h) (h2.2.2 x (Finset.mem_of_mem_erase h) hxS)
      have her := congrArg (Finset.erase · x) hEq
      rw [Finset.erase_insert hx1, Finset.erase_insert hx2] at her
      rw [← Finset.insert_erase h1.2.1, ← Finset.insert_erase h2.2.1, her])
  omega

/-- Every vertex of `S` belongs to `V₁` in `symmetrizeV1 H S v₀`. -/
lemma v1Set_subset_symmetrizeV1 {H : SimplicialComplex V}
    {S : Finset V} {v₀ : V} (hv₀S : v₀ ∈ S) (hv₁ : IsV1Vert H v₀) :
    S ⊆ V1Set (symmetrizeV1 H S v₀) := by
  intro x hxS
  rw [mem_V1Set_iff]
  intro a b c hab hbc
  have hadj_v0 : ∀ {p q : {u : V // u ≠ x}},
      ((symmetrizeV1 H S v₀).linkGraph x).Adj p q →
      p.1 ∉ S ∧ q.1 ∉ S ∧ ({v₀, p.1, q.1} : Finset V) ∈ H.faces := by
    intro p q hpq
    rw [SimplicialComplex.linkGraph_adj] at hpq
    have hcard3 : #({x, p.1, q.1} : Finset V) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h ↦ hpq.1 (Subtype.ext h))]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> [exact p.2 h.symm; exact q.2 h.symm]
    rcases mem_symmetrizeV1_three hpq.2 hcard3 with ⟨hdisj, _⟩ | ⟨z, _, _, hrest, hvf⟩
    · exact absurd hxS (Finset.disjoint_left.mp hdisj (by simp))
    · have hzx : z = x := by by_contra hne; exact hrest x (by simp) (Ne.symm hne) hxS
      subst hzx; rw [Finset.erase_insert (by simp [p.2.symm, q.2.symm])] at hvf
      exact ⟨hrest p.1 (by simp) p.2, hrest q.1 (by simp) q.2, hvf⟩
  have hA := hadj_v0 hab; have hB := hadj_v0 hbc
  have hane : a.1 ≠ v₀ := fun h ↦ hA.1 (h ▸ hv₀S)
  have hbne : b.1 ≠ v₀ := fun h ↦ hA.2.1 (h ▸ hv₀S)
  have hcne : c.1 ≠ v₀ := fun h ↦ hB.2.1 (h ▸ hv₀S)
  have h1 : (H.linkGraph v₀).Adj ⟨a.1, hane⟩ ⟨b.1, hbne⟩ :=
    SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ ((symmetrizeV1 H S v₀).linkGraph x).ne_of_adj hab
      (Subtype.ext (Subtype.mk.inj h)), hA.2.2⟩
  have h2 : (H.linkGraph v₀).Adj ⟨b.1, hbne⟩ ⟨c.1, hcne⟩ :=
    SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ ((symmetrizeV1 H S v₀).linkGraph x).ne_of_adj hbc
      (Subtype.ext (Subtype.mk.inj h)), hB.2.2⟩
  exact Subtype.ext (Subtype.mk.inj (hv₁ _ _ _ h1 h2))

/-- Predicate asserting that `V₁` is nonempty and symmetrized and `H` has no `4`-edges. -/
def IsV1Symmetrized (H : SimplicialComplex V) : Prop :=
  (V1Set H).Nonempty ∧
  (∀ x ∈ V1Set H, ∀ y ∈ V1Set H, x ≠ y → ({x, y} : Finset V) ∈ H.faces) ∧
  (∀ x ∈ V1Set H, ∀ y ∈ V1Set H, ∀ f ⊆ Finset.univ \ V1Set H,
    insert x f ∈ H.faces ↔ insert y f ∈ H.faces) ∧
  (∀ e ∈ H.faces, #e ≤ 3)

/-- Existence of a `V₁`-symmetrized `B`-free complex with at least as many edges as `H₀`. -/
theorem exists_symmetrized_of_not_embeds (hn : 115 ≤ Fintype.card V)
    (H₀ : SimplicialComplex V) (hfree₀ : ¬ bowtieComplex.Embeds H₀)
    (hmin : ∀ H' : SimplicialComplex V,
      ¬ bowtieComplex.Embeds H' → H₀.edgeCount ≤ H'.edgeCount → MinDegCond H') :
    ∃ H : SimplicialComplex V,
      ¬ bowtieComplex.Embeds H ∧ H₀.edgeCount ≤ H.edgeCount ∧
        MinDegCond H ∧ IsV1Symmetrized H := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have haux : ∀ k : ℕ, ∀ H : SimplicialComplex V,
      Fintype.card V - #(V1Set H) ≤ k →
      ¬ bowtieComplex.Embeds H → H₀.edgeCount ≤ H.edgeCount →
      ∃ H' : SimplicialComplex V,
        ¬ bowtieComplex.Embeds H' ∧ H₀.edgeCount ≤ H'.edgeCount ∧
          MinDegCond H' ∧ IsV1Symmetrized H' := by
    intro k
    induction k with
    | zero =>
      intro H hk hfree hcnt
      have hdeg := hmin H hfree hcnt
      have hcard_le : #(V1Set H) ≤ Fintype.card V := Finset.card_le_univ _
      have hall : V1Set H = Finset.univ := Finset.eq_univ_of_card _ (by omega)
      obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ (rho H) Finset.univ_nonempty
      have h3e := (cor_min_rho hfree hdeg (by omega) fun w ↦ hv w (Finset.mem_univ _)).2.1
      have h0 : H.vertUniformDegree 3 v = 0 := by
        rw [SimplicialComplex.vertUniformDegree_def, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro e he; rcases Finset.mem_filter.mp he with ⟨heH, _, hc⟩
        have hinter := no_three_edge_two_in_V1 hfree hdeg (by omega) heH hc
        rw [hall, Finset.inter_univ] at hinter; omega
      rw [h0] at h3e
      have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      exfalso; linarith
    | succ k ih =>
      intro H hk hfree hcnt
      have hdeg := hmin H hfree hcnt
      have h3 := card_le_three_of_not_embeds_bowtie hfree hdeg (by omega)
      have hS3 : ∀ e ∈ H.faces, #e = 3 → #(e ∩ V1Set H) ≤ 1 :=
        fun e he hc ↦ no_three_edge_two_in_V1 hfree hdeg (by omega) he hc
      obtain ⟨v₀', _, hv₀'⟩ := Finset.exists_min_image Finset.univ (rho H) Finset.univ_nonempty
      have hv₁' : IsV1Vert H v₀' :=
        (cor_min_rho hfree hdeg (by omega) fun w ↦ hv₀' w (Finset.mem_univ _)).1
      have hV1ne : (V1Set H).Nonempty := ⟨v₀', mem_V1Set_iff.mpr hv₁'⟩
      obtain ⟨v₀, hv₀S, hv₀max⟩ := Finset.exists_max_image (V1Set H) (extCount H (V1Set H)) hV1ne
      let H' := symmetrizeV1 H (V1Set H) v₀
      have hfree' : ¬ bowtieComplex.Embeds H' :=
        symmetrizeV1_not_embeds_bowtie hfree hv₀S (mem_V1Set_iff.mp hv₀S)
      have hcnt0' : H₀.edgeCount ≤ H'.edgeCount :=
        hcnt.trans (edgeCount_le_symmetrizeV1 h3 hS3 hv₀S fun x hx ↦ hv₀max x hx)
      have hdeg' := hmin H' hfree' hcnt0'
      have hsub := v1Set_subset_symmetrizeV1 hv₀S (mem_V1Set_iff.mp hv₀S)
      by_cases heq : V1Set H' = V1Set H
      · refine ⟨H', hfree', hcnt0', hdeg', heq ▸ hV1ne, fun x hx y hy hxy ↦ ?_,
          fun x hx y hy f hfS ↦ ?_, card_le_three_of_not_embeds_bowtie hfree' hdeg' (by omega)⟩
        · rw [heq] at hx hy
          exact mem_symmetrizeV1_faces_iff.mpr (Or.inr (Or.inl
            ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩,
              by simp [Finset.card_pair hxy]⟩))
        · rw [heq] at hx hy
          have hfS' : f ⊆ Finset.univ \ V1Set H := fun z hz ↦ by
            have := hfS hz; rwa [heq] at this
          have hmem : ∀ z ∈ V1Set H, insert z f ∈ H'.faces ↔ (f = ∅ ∨ insert v₀ f ∈ H.faces) := by
            intro z hz
            constructor
            · intro hzf
              rcases mem_symmetrizeV1_faces_iff.mp hzf with ⟨hdisj, _⟩ | ⟨hsubz, _⟩ |
                ⟨w, hwS, g, hgS, hEq, hvg⟩
              · exact absurd hz (Finset.disjoint_left.mp hdisj (by simp))
              · left; ext u; constructor
                · intro huf
                  exact absurd (hsubz (Finset.mem_insert_of_mem huf))
                    (Finset.mem_sdiff.mp (hfS' huf)).2
                · simp
              · right
                have hwz : w = z :=
                  (Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_self _ _)).resolve_right
                    fun h ↦ (Finset.mem_sdiff.mp (hfS' h)).2 hwS
                subst hwz
                have her := congrArg (Finset.erase · w) hEq
                rw [Finset.erase_insert fun h ↦ (Finset.mem_sdiff.mp (hfS' h)).2 hwS,
                  Finset.erase_insert fun h ↦ (Finset.mem_sdiff.mp (hgS h)).2 hwS] at her
                rwa [← her] at hvg
            · rintro (rfl | hvf)
              · exact mem_symmetrizeV1_faces_iff.mpr
                  (Or.inr (Or.inl ⟨Finset.singleton_subset_iff.mpr hz, by simp⟩))
              · exact mem_symmetrizeV1_faces_iff.mpr (Or.inr (Or.inr ⟨z, hz, f, hfS', rfl, hvf⟩))
          rw [hmem x hx, hmem y hy]
      · have hlt : #(V1Set H) < #(V1Set H') :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ heq h.symm⟩)
        exact ih H' (by omega) hfree' hcnt0'
  exact haux (Fintype.card V) H₀ (Nat.sub_le _ _) hfree₀ (le_refl _)

/-- The matching `M` formed by the `2`-edges in the common link `L_{v₀}` of `V₁`. -/
def matchingOfV1 (H : SimplicialComplex V) (v₀ : V) : Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter (fun e ↦ v₀ ∉ e ∧ insert v₀ e ∈ H.faces)

lemma mem_matchingOfV1_iff {H : SimplicialComplex V} {v₀ : V} {e : Finset V} :
    e ∈ matchingOfV1 H v₀ ↔ #e = 2 ∧ v₀ ∉ e ∧ insert v₀ e ∈ H.faces := by
  simp [matchingOfV1, Finset.mem_powersetCard]

lemma matchingOfV1_props {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 31 ≤ Fintype.card V) (hsym : IsV1Symmetrized H)
    {v₀ : V} (hv₀ : v₀ ∈ V1Set H) :
    (∀ e ∈ matchingOfV1 H v₀, e ⊆ Finset.univ \ V1Set H ∧ #e = 2) ∧
    (∀ e₁ ∈ matchingOfV1 H v₀, ∀ e₂ ∈ matchingOfV1 H v₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ v ∈ V1Set H, ∀ a b : {w : V // w ≠ v},
      (H.linkGraph v).Adj a b ↔ ({a.1, b.1} : Finset V) ∈ matchingOfV1 H v₀) ∧
    ((#(matchingOfV1 H v₀) : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 + 5 / 16) ∧
    (∀ v ∈ V1Set H, (rho H v : ℝ) > ((Fintype.card V : ℝ) - 1) / 4 - 11 / 8) := by
  have hv1_vert : ∀ v ∈ V1Set H, IsV1Vert H v := fun _ hv ↦ mem_V1Set_iff.mp hv
  have hsub_compl : ∀ e ∈ matchingOfV1 H v₀, e ⊆ Finset.univ \ V1Set H ∧ #e = 2 := by
    intro e he; rcases mem_matchingOfV1_iff.mp he with ⟨hc2, hv0n, hmem⟩
    have hinter := no_three_edge_two_in_V1 hfree hdeg hn hmem
      (by rw [Finset.card_insert_of_notMem hv0n, hc2])
    refine ⟨fun y hy ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hy1 ↦ ?_⟩, hc2⟩
    have h2 : 2 ≤ #(insert v₀ e ∩ V1Set H) := Finset.one_lt_card.mpr
      ⟨v₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hv₀⟩,
       y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hy, hy1⟩, fun h ↦ hv0n (h ▸ hy)⟩
    omega
  have hdisj : ∀ e₁ ∈ matchingOfV1 H v₀, ∀ e₂ ∈ matchingOfV1 H v₀, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases mem_matchingOfV1_iff.mp he₁ with ⟨hc1, hv1n, hm1⟩
    rcases mem_matchingOfV1_iff.mp he₂ with ⟨hc2, hv2n, hm2⟩
    obtain ⟨y₁, hy₁, hy₁x⟩ := Finset.exists_mem_ne (by omega : 1 < #e₁) x
    obtain ⟨y₂, hy₂, hy₂x⟩ := Finset.exists_mem_ne (by omega : 1 < #e₂) x
    have hvx : x ≠ v₀ := fun h ↦ hv1n (h ▸ hx₁)
    have hvy1 : y₁ ≠ v₀ := fun h ↦ hv1n (h ▸ hy₁)
    have hvy2 : y₂ ≠ v₀ := fun h ↦ hv2n (h ▸ hy₂)
    have ha1 : (H.linkGraph v₀).Adj ⟨y₁, hvy1⟩ ⟨x, hvx⟩ :=
      SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hy₁x (Subtype.mk.inj h), H.subset_mem
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.insert_subset_iff.mpr
          ⟨Finset.mem_insert_of_mem hy₁,
            Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hx₁)⟩⟩) hm1⟩
    have ha2 : (H.linkGraph v₀).Adj ⟨x, hvx⟩ ⟨y₂, hvy2⟩ :=
      SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hy₂x.symm (Subtype.mk.inj h), H.subset_mem
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.insert_subset_iff.mpr
          ⟨Finset.mem_insert_of_mem hx₂,
            Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hy₂)⟩⟩) hm2⟩
    have hy12 : y₁ = y₂ := Subtype.mk.inj (hv1_vert v₀ hv₀ _ _ _ ha1 ha2)
    have he1eq := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨hx₁, Finset.singleton_subset_iff.mpr hy₁⟩) (by rw [hc1, Finset.card_pair hy₁x.symm])
    have he2eq := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨hx₂, Finset.singleton_subset_iff.mpr hy₂⟩) (by rw [hc2, Finset.card_pair hy₂x.symm])
    exact hne (he1eq.symm.trans (hy12 ▸ he2eq))
  have hadj_iff : ∀ v ∈ V1Set H, ∀ a b : {w : V // w ≠ v},
      (H.linkGraph v).Adj a b ↔ ({a.1, b.1} : Finset V) ∈ matchingOfV1 H v₀ := by
    intro v hv a b; rw [SimplicialComplex.linkGraph_adj, mem_matchingOfV1_iff]
    constructor
    · rintro ⟨hab, hvab⟩
      have hc3 : #({v, a.1, b.1} : Finset V) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h ↦ hab (Subtype.ext h))]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> [exact a.2 h.symm; exact b.2 h.symm]
      have hinter := no_three_edge_two_in_V1 hfree hdeg hn hvab hc3
      have ha1 : a.1 ∉ V1Set H := fun haS ↦ by
        have h2 : 2 ≤ #({v, a.1, b.1} ∩ V1Set H) := Finset.one_lt_card.mpr
          ⟨v, Finset.mem_inter.mpr ⟨by simp, hv⟩, a.1, Finset.mem_inter.mpr ⟨by simp, haS⟩,
            a.2.symm⟩
        omega
      have hb1 : b.1 ∉ V1Set H := fun hbS ↦ by
        have h2 : 2 ≤ #({v, a.1, b.1} ∩ V1Set H) := Finset.one_lt_card.mpr
          ⟨v, Finset.mem_inter.mpr ⟨by simp, hv⟩, b.1, Finset.mem_inter.mpr ⟨by simp, hbS⟩,
            b.2.symm⟩
        omega
      refine ⟨Finset.card_pair (fun h ↦ hab (Subtype.ext h)),
        fun hv0m ↦ (Finset.mem_insert.mp hv0m).elim (fun h ↦ ha1 (h ▸ hv₀))
          (fun h ↦ hb1 (Finset.mem_singleton.mp h ▸ hv₀)), ?_⟩
      exact (hsym.2.2.1 v hv v₀ hv₀ {a.1, b.1} fun z hz ↦
        (Finset.mem_insert.mp hz).elim (fun h ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h ▸ ha1⟩)
          (fun h ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_singleton.mp h) ▸ hb1⟩)).mp
        hvab
    · rintro ⟨hc2, hv0n, hv0ab⟩
      have hab : a ≠ b := fun h ↦ by subst h; simp at hc2
      exact ⟨hab, (hsym.2.2.1 v hv v₀ hv₀ {a.1, b.1}
        (hsub_compl {a.1, b.1} (mem_matchingOfV1_iff.mpr ⟨hc2, hv0n, hv0ab⟩)).1).mpr hv0ab⟩
  have hcard_eq : ∀ v ∈ V1Set H, #(matchingOfV1 H v₀) = H.vertUniformDegree 3 v := fun v hv ↦ by
    rw [← H.card_linkGraph_edgeFinset]
    refine (Finset.card_bij (fun e _ ↦ e.toFinset.image Subtype.val) ?_ ?_ ?_).symm
    · intro e he; induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [show (s(a, b) : Sym2 {w : V // w ≠ v}).toFinset = {a, b} by ext z; simp,
        Finset.image_insert, Finset.image_singleton]
      exact (hadj_iff v hv a b).mp he
    · intro e₁ he₁ e₂ _ hEq
      induction e₁ using Sym2.ind with | _ a₁ b₁ => induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have h1 : a₁ ≠ b₁ := (H.linkGraph v).ne_of_adj (SimpleGraph.mem_edgeFinset.mp he₁)
      have hset : ({a₁.1, b₁.1} : Finset V) = {a₂.1, b₂.1} := by
        simpa [show s(a₁, b₁).toFinset = {a₁, b₁} by ext z; simp,
          show s(a₂, b₂).toFinset = {a₂, b₂} by ext z; simp] using hEq
      have ha1 : a₁.1 ∈ ({a₂.1, b₂.1} : Finset V) := hset ▸ by simp
      have hb1 : b₁.1 ∈ ({a₂.1, b₂.1} : Finset V) := hset ▸ by simp
      rcases Finset.mem_insert.mp ha1 with h1a | h1b <;>
        rcases Finset.mem_insert.mp hb1 with h2a | h2b
      · exact absurd (Subtype.ext (h1a.trans h2a.symm)) h1
      · rw [Subtype.ext h1a, Subtype.ext (Finset.mem_singleton.mp h2b)]
      · rw [Subtype.ext (Finset.mem_singleton.mp h1b), Subtype.ext h2a, Sym2.eq_swap]
      · exact absurd (Subtype.ext ((Finset.mem_singleton.mp h1b).trans
          (Finset.mem_singleton.mp h2b).symm)) h1
    · intro f hf; rcases mem_matchingOfV1_iff.mp hf with ⟨hc2, _, _⟩
      rcases Finset.card_eq_two.mp hc2 with ⟨x, y, hxy, rfl⟩
      have hsub := (hsub_compl {x, y} hf).1
      have hxv : x ≠ v := fun h ↦ (Finset.mem_sdiff.mp (hsub (by simp))).2 (h ▸ hv)
      have hyv : y ≠ v := fun h ↦ (Finset.mem_sdiff.mp (hsub (by simp))).2 (h ▸ hv)
      refine ⟨s(⟨x, hxv⟩, ⟨y, hyv⟩), SimpleGraph.mem_edgeFinset.mpr
        ((hadj_iff v hv ⟨x, hxv⟩ ⟨y, hyv⟩).mpr hf), ?_⟩
      ext z; simp only [Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨by rintro ⟨a, rfl | rfl, rfl⟩ <;> simp,
        by rintro (rfl | rfl) <;> [exact ⟨_, Or.inl rfl, rfl⟩; exact ⟨_, Or.inr rfl, rfl⟩]⟩
  have hd3_v0 : (H.vertUniformDegree 3 v₀ : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 + 5 / 16 := by
    have hdegR := degree_real_of_le_three hfree hdeg hn v₀
    have hd2_le : H.vertUniformDegree 2 v₀ ≤ Fintype.card V - 1 := by
      have := Finset.card_le_card (show H.vertNeighbors v₀ ⊆ Finset.univ.erase v₀ from
        fun z hz ↦ Finset.mem_erase.mpr
          ⟨(SimplicialComplex.mem_vertNeighbors_iff.mp hz).1, Finset.mem_univ _⟩)
      rwa [H.card_vertNeighbors_eq_vertUniformDegree, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ] at this
    have hd2R : (H.vertUniformDegree 2 v₀ : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have hR : (H.vertUniformDegree 2 v₀ : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : H.vertUniformDegree 2 v₀ + 1 ≤ Fintype.card V)
      linarith
    linarith
  have hMR : (#(matchingOfV1 H v₀) : ℝ) > ((Fintype.card V : ℝ) - 1) / 8 + 5 / 16 := by
    have : (#(matchingOfV1 H v₀) : ℝ) = (H.vertUniformDegree 3 v₀ : ℝ) := by
      exact_mod_cast hcard_eq v₀ hv₀
    linarith
  refine ⟨hsub_compl, hdisj, hadj_iff, hMR, fun v hv ↦ ?_⟩
  have hrho : (rho H v : ℝ) = 2 * (H.vertUniformDegree 3 v : ℝ) - 2 := by
    exact_mod_cast rho_of_isV1Vert (hv1_vert v hv)
  have hMev : (#(matchingOfV1 H v₀) : ℝ) = (H.vertUniformDegree 3 v : ℝ) := by
    exact_mod_cast hcard_eq v hv
  linarith

end V1Symmetrization

/-! ### 2. Link Walks (`←`), `V(M)` Characterization, and Single-Star Property -/

section WalkAndV2

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Directed link-tip walk `v ←ⁱ w` of length `i` (`IsStarTip` steps). -/
def Backtrack (H : SimplicialComplex V) : ℕ → V → V → Prop
  | 0, v, w => v = w
  | i + 1, v, w => ∃ u, Backtrack H i v u ∧ IsStarTip H u w

/-- Existential set-to-vertex walk `S ←ⁱ w`. -/
def BacktrackSet (H : SimplicialComplex V) (S : Finset V) (i : ℕ) (w : V) : Prop :=
  ∃ v ∈ S, Backtrack H i v w

omit [Fintype V] in
lemma backtrack_add (H : SimplicialComplex V) (i j : ℕ) (v w : V) :
    Backtrack H (i + j) v w ↔ ∃ u, Backtrack H i v u ∧ Backtrack H j u w := by
  induction j generalizing w with
  | zero => exact ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ heq ▸ hu⟩
  | succ j ih =>
    exact ⟨fun ⟨x, hx, hxw⟩ ↦ let ⟨u, hiu, hjx⟩ := (ih x).mp hx; ⟨u, hiu, x, hjx, hxw⟩,
      fun ⟨u, hiu, x, hjx, hxw⟩ ↦ ⟨x, (ih x).mpr ⟨u, hiu, hjx⟩, hxw⟩⟩

omit [Fintype V] in
lemma backtrackSet_add (H : SimplicialComplex V) (S : Finset V) (i j : ℕ) (w : V) :
    BacktrackSet H S (i + j) w ↔ ∃ u, BacktrackSet H S i u ∧ Backtrack H j u w :=
  ⟨fun ⟨v, hvS, hvw⟩ ↦ let ⟨u, hvu, huw⟩ := (backtrack_add H i j v w).mp hvw;
      ⟨u, ⟨v, hvS, hvu⟩, huw⟩,
    fun ⟨u, ⟨v, hvS, hvu⟩, huw⟩ ↦ ⟨v, hvS, (backtrack_add H i j v w).mpr ⟨u, hvu, huw⟩⟩⟩

/-- There is no vertex `v` and `i ≥ 3` with `V₁ ←ⁱ v`. -/
theorem claim_nolongbacktrack {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 115 ≤ Fintype.card V)
    (hminV1 : ∀ v ∈ V1Set H, (rho H v : ℝ) > ((Fintype.card V : ℝ) - 1) / 4 - 11 / 8)
    {i : ℕ} (hi : 3 ≤ i) (v : V) : ¬ BacktrackSet H (V1Set H) i v := by
  intro hback
  rw [show i = 3 + (i - 3) by omega, backtrackSet_add] at hback
  rcases hback with ⟨v₃, ⟨v₀, hv₀S, hv₀₃⟩, _⟩
  rcases hv₀₃ with ⟨v₂, ⟨v₁, ⟨u, heq0, huv1⟩, hv12⟩, hv23⟩
  have heq : v₀ = u := heq0
  subst heq
  have hr0 := hminV1 v₀ hv₀S
  have hr1 := (claim_rhodown hfree hdeg (by omega) huv1).2
  have hr2 := (claim_rhodown hfree hdeg (by omega) hv12).2
  have hd2_le : (H.vertUniformDegree 2 v₃ : ℝ) ≤ (Fintype.card V : ℝ) - (rho H v₂ : ℝ) := by
    exact_mod_cast (claim_rhodown hfree hdeg (by omega) hv23).1
  have hd3_gt := vertUniformDegree_three_gt_of_isStarTip hfree hdeg (by omega) hv23
  have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hd3_pos : 0 < H.vertUniformDegree 3 v₃ := by
    by_contra h0
    have hz : H.vertUniformDegree 3 v₃ = 0 := by omega
    have h0R : (H.vertUniformDegree 3 v₃ : ℝ) = 0 := by exact_mod_cast hz
    linarith
  have hneE : (H.linkGraph v₃).edgeFinset.Nonempty := by
    rw [← Finset.card_pos, H.card_linkGraph_edgeFinset]
    exact hd3_pos
  have hk3_bound := card_edgeFinset_add_one_le_card_activeVerts_of_isK3Free
    (linkGraph_isP4Free hfree v₃) (linkGraph_isK3Free hfree hdeg (by omega) v₃) hneE
  have hact_le : #(activeVerts (H.linkGraph v₃)) ≤ H.vertUniformDegree 2 v₃ := by
    rw [← H.card_vertNeighbors_eq_vertUniformDegree]
    have hinj : #((activeVerts (H.linkGraph v₃)).image Subtype.val) =
        #(activeVerts (H.linkGraph v₃)) := Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hinj]
    refine Finset.card_le_card fun z hz ↦ ?_
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [mem_activeVerts_iff, ← (H.linkGraph v₃).card_neighborFinset_eq_degree] at ha
    obtain ⟨b, hb⟩ := Finset.card_pos.mp ha
    have hab := ((H.linkGraph v₃).mem_neighborFinset a b).mp hb
    exact SimplicialComplex.mem_vertNeighbors_iff.mpr
      ⟨a.2, H.subset_mem (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hab).2⟩
  rw [H.card_linkGraph_edgeFinset] at hk3_bound
  have hltR : (H.vertUniformDegree 3 v₃ : ℝ) + 1 ≤ (H.vertUniformDegree 2 v₃ : ℝ) := by
    exact_mod_cast hk3_bound.trans hact_le
  linarith

/-- No `2`-edge joins vertices from distinct edges of `M`. -/
lemma no_edge_between_distinct_M {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    {v₀ : V} (M : Finset (Finset V))
    (hMsub : ∀ e ∈ M, e ⊆ Finset.univ \ V1Set H ∧ #e = 2)
    (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMadj : ∀ v ∈ V1Set H, ∀ a b : {w : V // w ≠ v},
      (H.linkGraph v).Adj a b ↔ ({a.1, b.1} : Finset V) ∈ M)
    (hv₀ : v₀ ∈ V1Set H)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂)
    {a b : V} (ha : a ∈ e₁) (hb : b ∈ e₂) : ({a, b} : Finset V) ∉ H.faces := by
  intro habH
  have h1 := hMsub e₁ he₁
  have h2 := hMsub e₂ he₂
  have hd := hMdisj e₁ he₁ e₂ he₂ hne
  obtain ⟨a', ha', haa'⟩ := Finset.exists_mem_ne (by omega : 1 < #e₁) a
  obtain ⟨b', hb', hbb'⟩ := Finset.exists_mem_ne (by omega : 1 < #e₂) b
  have hav0 : a ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp (h1.1 ha)).2 (h ▸ hv₀)
  have ha'v0 : a' ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp (h1.1 ha')).2 (h ▸ hv₀)
  have hbv0 : b ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp (h2.1 hb)).2 (h ▸ hv₀)
  have hb'v0 : b' ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp (h2.1 hb')).2 (h ▸ hv₀)
  have he1_eq : ({a', a} : Finset V) = e₁ := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨ha', Finset.singleton_subset_iff.mpr ha⟩)
    (by rw [Finset.card_pair haa', h1.2])
  have he2_eq : ({b, b'} : Finset V) = e₂ := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hb'⟩)
    (by rw [Finset.card_pair hbb'.symm, h2.2])
  have hv0a : ({v₀, a', a} : Finset V) ∈ H.faces :=
    ((H.linkGraph_adj).mp ((hMadj v₀ hv₀ ⟨a', ha'v0⟩ ⟨a, hav0⟩).mpr (he1_eq ▸ he₁))).2
  have hv0b : ({v₀, b, b'} : Finset V) ∈ H.faces :=
    ((H.linkGraph_adj).mp ((hMadj v₀ hv₀ ⟨b, hbv0⟩ ⟨b', hb'v0⟩).mpr (he2_eq ▸ he₂))).2
  have hdisj_elem : ∀ x ∈ e₁, ∀ y ∈ e₂, x ≠ y := fun x hx y hy h ↦
    Finset.disjoint_left.mp hd hx (h ▸ hy)
  have hnodup : [v₀, a', a, b, b'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨ha'v0.symm, hav0.symm, hbv0.symm, hb'v0.symm⟩,
      ⟨haa', hdisj_elem a' ha' b hb, hdisj_elem a' ha' b' hb'⟩,
      ⟨hdisj_elem a ha b hb, hdisj_elem a ha b' hb'⟩, hbb'.symm⟩
  exact hfree (embeds_bowtieComplex_of_mem hnodup habH hv0a hv0b)

private lemma mem_V2_of_backtrack1 {H : SimplicialComplex V} (M : Finset (Finset V))
    (hMadj : ∀ v ∈ V1Set H, ∀ a b : {w : V // w ≠ v},
      (H.linkGraph v).Adj a b ↔ ({a.1, b.1} : Finset V) ∈ M)
    {v : V} (hb1 : BacktrackSet H (V1Set H) 1 v) : v ∈ M.biUnion id := by
  rcases hb1 with ⟨x, hx1, u, rfl, hxne, p, _, _, hxp, _⟩
  have hpv : p.1 ≠ x := fun h ↦ (H.linkGraph v).ne_of_adj hxp (Subtype.ext h.symm)
  have hxp_adj : (H.linkGraph x).Adj ⟨v, hxne.symm⟩ ⟨p.1, hpv⟩ :=
    SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ p.2 (Subtype.mk.inj h).symm,
      H.subset_mem (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hxp).2⟩
  exact Finset.mem_biUnion.mpr
    ⟨{v, p.1}, (hMadj x hx1 ⟨v, hxne.symm⟩ ⟨p.1, hpv⟩).mp hxp_adj, by simp⟩

/-- Characterization of `V(M)`: `v ∈ V(M)` iff `V₁ ←¹ v` and `¬(V₁ ←ⁱ v)` for all `i ≥ 2`. -/
theorem mem_V2_iff {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 115 ≤ Fintype.card V)
    {v₀ : V} (hv₀ : v₀ ∈ V1Set H) (M : Finset (Finset V))
    (hMsub : ∀ e ∈ M, e ⊆ Finset.univ \ V1Set H ∧ #e = 2)
    (hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMadj : ∀ v ∈ V1Set H, ∀ a b : {w : V // w ≠ v},
      (H.linkGraph v).Adj a b ↔ ({a.1, b.1} : Finset V) ∈ M)
    (hminV1 : ∀ v ∈ V1Set H, (rho H v : ℝ) > ((Fintype.card V : ℝ) - 1) / 4 - 11 / 8)
    (v : V) :
    v ∈ M.biUnion id ↔ BacktrackSet H (V1Set H) 1 v ∧ ∀ i ≥ 2, ¬ BacktrackSet H (V1Set H) i v := by
  have hback1 : ∀ x, BacktrackSet H (V1Set H) 1 x ↔ ∃ a ∈ V1Set H, IsStarTip H a x := fun x ↦ by
    constructor
    · rintro ⟨a, ha, u, h0, hux⟩; exact ⟨a, ha, (show a = u from h0) ▸ hux⟩
    · rintro ⟨a, ha, hax⟩; exact ⟨a, ha, a, rfl, hax⟩
  constructor
  · intro hvM
    rcases Finset.mem_biUnion.mp hvM with ⟨e, heM, hve⟩
    have he2 := (hMsub e heM).2
    obtain ⟨w, hwe, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < #e) v
    have he_eq : ({v, w} : Finset V) = e := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hve, Finset.singleton_subset_iff.mpr hwe⟩)
      (by rw [Finset.card_pair hwv.symm, he2])
    have hv1n : v ∉ V1Set H := (Finset.mem_sdiff.mp ((hMsub e heM).1 hve)).2
    have hw1n : w ∉ V1Set H := (Finset.mem_sdiff.mp ((hMsub e heM).1 hwe)).2
    have hxv : v₀ ≠ v := fun h ↦ hv1n (h ▸ hv₀)
    have hxw : v₀ ≠ w := fun h ↦ hw1n (h ▸ hv₀)
    have hiso_v0 : H.IsIsolatedTwoEdge v₀ ⟨v, hxv.symm⟩ ⟨w, hxw.symm⟩ := by
      rw [H.isIsolatedTwoEdge_iff_linkGraph]
      have hadj : (H.linkGraph v₀).Adj ⟨v, hxv.symm⟩ ⟨w, hxw.symm⟩ :=
        (hMadj v₀ hv₀ ⟨v, hxv.symm⟩ ⟨w, hxw.symm⟩).mpr (he_eq ▸ heM)
      refine ⟨hadj, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · exact Subtype.ext (congrArg Subtype.val
          ((mem_V1Set_iff.mp hv₀) z ⟨v, hxv.symm⟩ ⟨w, hxw.symm⟩ hz.symm hadj))
      · exact Subtype.ext (congrArg Subtype.val
          ((mem_V1Set_iff.mp hv₀) z ⟨w, hxw.symm⟩ ⟨v, hxv.symm⟩ hz.symm hadj.symm))
    have hvw_v0 : ({v₀, v, w} : Finset V) ∈ H.faces :=
      (H.linkGraph_adj.mp ((H.isIsolatedTwoEdge_iff_linkGraph.mp hiso_v0).1)).2
    have hnot_iso_v : ¬ H.IsIsolatedTwoEdge v ⟨v₀, hxv⟩ ⟨w, hwv⟩ := by
      intro hiso_v
      have h1 := (claim_rhoup hfree hdeg (by omega) hiso_v0).2
      have h2 := (claim_rhoup hfree hdeg (by omega) hiso_v).2
      have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      linarith
    have hadj_wx : (H.linkGraph v).Adj ⟨w, hwv⟩ ⟨v₀, hxv⟩ := by
      rw [SimplicialComplex.linkGraph_adj]
      exact ⟨fun h ↦ hxw (Subtype.mk.inj h).symm,
        H.subset_mem (by simp [Finset.insert_subset_iff]) hvw_v0⟩
    have hiso0_adj := (H.isIsolatedTwoEdge_iff_linkGraph.mp hiso_v0).2
    have htip_x : IsStarTip H v₀ v := by
      by_contra hnot
      apply hnot_iso_v
      rw [H.isIsolatedTwoEdge_iff_linkGraph]
      refine ⟨hadj_wx.symm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · by_contra hzw
        have hzw_val : z.1 ≠ w := fun h ↦ hzw (Subtype.ext h)
        have hzv0 : z.1 ≠ v₀ := fun h ↦ (H.linkGraph v).ne_of_adj hz (Subtype.ext h.symm)
        have hv0zv : ({v₀, v, z.1} : Finset V) ∈ H.faces :=
          H.subset_mem (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hz).2
        have hzadj : (H.linkGraph v₀).Adj ⟨v, hxv.symm⟩ ⟨z.1, hzv0⟩ := by
          rw [SimplicialComplex.linkGraph_adj]
          exact ⟨fun h ↦ z.2 (Subtype.mk.inj h).symm, hv0zv⟩
        exact hzw_val (congrArg Subtype.val (hiso0_adj.1 ⟨z.1, hzv0⟩ hzadj))
      · by_contra hzx
        exact hnot ⟨hxv, ⟨w, hwv⟩, z, Ne.symm hzx, hadj_wx.symm, hz⟩
    refine ⟨(hback1 v).mpr ⟨v₀, hv₀, htip_x⟩, fun i hi hbi ↦ ?_⟩
    have hi23 : i = 2 := by
      by_contra hne
      exact claim_nolongbacktrack hfree hdeg hn hminV1 (show 3 ≤ i by omega) v hbi
    subst hi23
    rcases hbi with ⟨y, hy1, r, hr1, hrv⟩
    have htip_yr : IsStarTip H y r := by
      rcases hr1 with ⟨u, heqy, hyu⟩; exact (show y = u from heqy) ▸ hyu
    have hrM : r ∈ M.biUnion id := by
      rcases htip_yr with ⟨hyne, p, _, _, hyp, _⟩
      have hpne : p.1 ≠ y := fun h ↦ (H.linkGraph r).ne_of_adj hyp (Subtype.ext h.symm)
      have hadjp := (hMadj y hy1 ⟨r, hyne.symm⟩ ⟨p.1, hpne⟩).mp (by
        rw [SimplicialComplex.linkGraph_adj]
        exact ⟨fun h ↦ p.2 (Subtype.mk.inj h).symm,
          H.subset_mem (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hyp).2⟩)
      exact Finset.mem_biUnion.mpr ⟨{r, p.1}, hadjp, by simp⟩
    rcases hrv with ⟨hwr, y₁, y₂, hny2, hry1, hy12⟩
    rcases Finset.mem_biUnion.mp hrM with ⟨er, herM, hrer⟩
    have hrw_adj : ({r, v} : Finset V) ∈ H.faces :=
      H.subset_mem (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hry1).2
    have he_eq' : er = e := by
      by_contra hne
      exact no_edge_between_distinct_M hfree M hMsub hMdisj hMadj hv₀ herM heM hne hrer hve hrw_adj
    subst he_eq'
    have hre : r = w := Finset.mem_singleton.mp
      ((Finset.mem_insert.mp (he_eq ▸ hrer)).resolve_left hwr)
    subst r
    have hne_v0 : ∀ z : {u : V // u ≠ v},
        ((H.linkGraph v).Adj ⟨v₀, hxv⟩ z) → z ≠ ⟨w, hwv⟩ → False := by
      intro z hadj hz_ne
      have hv0z : ({v₀, v, z.1} : Finset V) ∈ H.faces :=
        H.subset_mem (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hadj).2
      have hzv0 : z.1 ≠ v₀ := fun h ↦ ((H.linkGraph v).ne_of_adj hadj).symm (Subtype.ext h)
      have hz_adj : (H.linkGraph v₀).Adj ⟨v, hxv.symm⟩ ⟨z.1, hzv0⟩ := by
        rw [SimplicialComplex.linkGraph_adj]
        exact ⟨fun h ↦ z.2 (Subtype.mk.inj h).symm, hv0z⟩
      exact hz_ne (Subtype.ext (Subtype.mk.inj (hiso0_adj.1 ⟨z.1, hzv0⟩ hz_adj)))
    have hv0_ne_y1 : ⟨v₀, hxv⟩ ≠ y₁ := fun h ↦ hne_v0 y₂ (h ▸ hy12) hny2.symm
    have hv0_ne_y2 : ⟨v₀, hxv⟩ ≠ y₂ := fun h ↦ hne_v0 y₁ (h ▸ hy12.symm)
      ((H.linkGraph v).ne_of_adj hry1).symm
    have hnodup : [⟨v₀, hxv⟩, ⟨w, hwv⟩, y₁, y₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hadj_wx.ne.symm, hv0_ne_y1, hv0_ne_y2⟩,
        ⟨(H.linkGraph v).ne_of_adj hry1, hny2⟩, (H.linkGraph v).ne_of_adj hy12⟩
    exact linkGraph_isP4Free hfree v ⟨v₀, hxv⟩ ⟨w, hwv⟩ y₁ y₂ hnodup ⟨hadj_wx.symm, hry1, hy12⟩
  · exact fun ⟨hb1, _⟩ ↦ mem_V2_of_backtrack1 M hMadj hb1

/-- If `w ∉ V₁` and `w ← v`, then `V₁ ←ⁱ v` for some `i ≥ 2`. -/
theorem claim_posstowlkdwn {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 115 ≤ Fintype.card V)
    {w v : V} (hw : w ∉ V1Set H) (htip : IsStarTip H w v) :
    ∃ i ≥ 2, BacktrackSet H (V1Set H) i v := by
  have hrho_ge : ∀ u : V, (-2 : ℤ) ≤ rho H u := fun u ↦ by rw [rho_def]; omega
  have haux : ∀ k : ℕ, ∀ w v : V, (rho H w + 2).toNat ≤ k → w ∉ V1Set H →
      IsStarTip H w v → ∃ i ≥ 2, BacktrackSet H (V1Set H) i v := by
    intro k
    induction k with
    | zero =>
      intro w v hk hw htip
      have hnot : ¬ IsV1Vert H w := fun h ↦ hw (mem_V1Set_iff.mpr h)
      rw [isV1Vert_iff_not_isStarTip] at hnot
      push Not at hnot
      rcases hnot with ⟨w', hw'⟩
      have hdown := (claim_rhodown hfree hdeg (by omega) hw').2
      have hge := hrho_ge w'
      have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      have hlt : rho H w' < rho H w := by
        by_contra hle
        have hleR : (rho H w : ℝ) ≤ (rho H w' : ℝ) := by
          exact_mod_cast (by omega : rho H w ≤ rho H w')
        linarith
      exfalso; omega
    | succ k ih =>
      intro w v hk hw htip
      have hnot : ¬ IsV1Vert H w := fun h ↦ hw (mem_V1Set_iff.mpr h)
      rw [isV1Vert_iff_not_isStarTip] at hnot
      push Not at hnot
      rcases hnot with ⟨w', hw'⟩
      by_cases hw'1 : w' ∈ V1Set H
      · exact ⟨2, le_refl 2, w', hw'1, w, ⟨w', rfl, hw'⟩, htip⟩
      · have hdown := (claim_rhodown hfree hdeg (by omega) hw').2
        have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
        have hlt : rho H w' < rho H w := by
          by_contra hle
          have hleR : (rho H w : ℝ) ≤ (rho H w' : ℝ) := by
            exact_mod_cast (by omega : rho H w ≤ rho H w')
          linarith
        have hge := hrho_ge w'
        rcases ih w' w (by omega) hw'1 hw' with ⟨i, hi, u, hu, hback⟩
        exact ⟨i + 1, by omega, u, hu, w, hback, htip⟩
  exact haux (rho H w + 2).toNat w v (le_refl _) hw htip

/-- Under `V₁`-symmetrization, `|V₁| ≥ 2` and every `vw ∈ M` has `w` as the unique star center
in `L_v`, with all leaves in `V₁`. -/
theorem lem_V2_only_one_star {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 115 ≤ Fintype.card V) (hsym : IsV1Symmetrized H)
    {v₀ : V} (hv₀ : v₀ ∈ V1Set H) :
    let M := matchingOfV1 H v₀
    (2 ≤ #(V1Set H)) ∧
    (∀ e ∈ M, ∀ v w : V, v ∈ e → w ∈ e → v ≠ w → ∃ hwv : w ≠ v,
      (∀ x : {u : V // u ≠ v}, x.1 ∈ V1Set H → (H.linkGraph v).Adj ⟨w, hwv⟩ x) ∧
      (∀ a b c : {u : V // u ≠ v},
        (H.linkGraph v).Adj a b → (H.linkGraph v).Adj b c → a ≠ c →
        b.1 = w ∧ a.1 ∈ V1Set H ∧ c.1 ∈ V1Set H)) := by
  intro M
  obtain ⟨hMsub, hMdisj, hMadj, hMR, hminV1⟩ := matchingOfV1_props hfree hdeg (by omega) hsym hv₀
  have hMne : M.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hz : #M = 0 := by omega
    have h0R : (#M : ℝ) = 0 := by exact_mod_cast hz
    have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hv2_has_leaves : ∀ v ∈ M.biUnion id, ∀ a b c : {u : V // u ≠ v},
      (H.linkGraph v).Adj a b → (H.linkGraph v).Adj b c → a ≠ c →
      a.1 ∈ V1Set H ∧ c.1 ∈ V1Set H := by
    intro v hv a b c hab hbc hac
    have hmem : ∀ z : {u : V // u ≠ v}, IsStarTip H z.1 v → z.1 ∈ V1Set H := by
      intro z htip
      by_contra hz1
      rcases claim_posstowlkdwn hfree hdeg hn hz1 htip with ⟨i, hi, hback⟩
      exact ((mem_V2_iff hfree hdeg hn hv₀ M hMsub hMdisj hMadj hminV1 v).mp hv).2 i hi hback
    exact ⟨hmem a ⟨a.2, b, c, hac, hab, hbc⟩, hmem c ⟨c.2, b, a, hac.symm, hbc.symm, hab.symm⟩⟩
  have h2V1 : 2 ≤ #(V1Set H) := by
    obtain ⟨e, heM⟩ := hMne
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hMsub e heM).2]; omega : 0 < #e)
    have hv2 : v ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨e, heM, hv⟩
    have hv1n : ¬ IsV1Vert H v := fun h ↦
      (Finset.mem_sdiff.mp ((hMsub e heM).1 hv)).2 (mem_V1Set_iff.mpr h)
    rw [isV1Vert_def] at hv1n
    push Not at hv1n
    rcases hv1n with ⟨a, b, c, hab, hbc, hac⟩
    have hle := hv2_has_leaves v hv2 a b c hab hbc hac
    exact Finset.one_lt_card.mpr ⟨a.1, hle.1, c.1, hle.2, fun h ↦ hac (Subtype.ext h)⟩
  refine ⟨h2V1, fun e heM v w hv hw hvw ↦ ⟨hvw.symm, fun x hx1 ↦ ?_, fun a b c hab hbc hac ↦ ?_⟩⟩
  · have he_eq : ({v, w} : Finset V) = e := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hw⟩)
      (by rw [Finset.card_pair hvw, (hMsub e heM).2])
    have hxv : v ≠ x.1 := x.2.symm
    have hxw : w ≠ x.1 := fun h ↦ (Finset.mem_sdiff.mp ((hMsub e heM).1 hw)).2 (h ▸ hx1)
    have hx_adj := (hMadj x.1 hx1 ⟨v, hxv⟩ ⟨w, hxw⟩).mpr (he_eq ▸ heM)
    rw [SimplicialComplex.linkGraph_adj]
    exact ⟨fun h ↦ hxw (Subtype.mk.inj h), H.subset_mem (by simp [Finset.insert_subset_iff])
      (H.linkGraph_adj.mp hx_adj).2⟩
  · have hv2 : v ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨e, heM, hv⟩
    have hle := hv2_has_leaves v hv2 a b c hab hbc hac
    have hb_ne_a : b.1 ≠ a.1 := fun h ↦ ((H.linkGraph v).ne_of_adj hab).symm (Subtype.ext h)
    have hav : v ≠ a.1 := a.2.symm
    have hadj_a : (H.linkGraph a.1).Adj ⟨v, hav⟩ ⟨b.1, hb_ne_a⟩ := by
      rw [SimplicialComplex.linkGraph_adj]
      exact ⟨fun h ↦ b.2 (Subtype.mk.inj h).symm,
        H.subset_mem (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hab).2⟩
    have hvbM : ({v, b.1} : Finset V) ∈ M := (hMadj a.1 hle.1 ⟨v, hav⟩ ⟨b.1, hb_ne_a⟩).mp hadj_a
    have heqM : ({v, b.1} : Finset V) = e := by
      by_contra hne
      exact Finset.disjoint_left.mp (hMdisj _ hvbM _ heM hne) (by simp) hv
    have hbw : b.1 = w := by
      have hbm : b.1 ∈ e := heqM ▸ by simp
      have he_eq : ({v, w} : Finset V) = e := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hw⟩)
        (by rw [Finset.card_pair hvw, (hMsub e heM).2])
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp (he_eq ▸ hbm)).resolve_left b.2)
    exact ⟨hbw, hle.1, hle.2⟩

end WalkAndV2

/-! ### 3. Elimination of Outside Vertices `V₃` -/

section OutsideVertices

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Every vertex `v ∈ V \ (V₁ ∪ V(M))` satisfies `V₁ ←² v`. -/
lemma v3_backtrack_two {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 115 ≤ Fintype.card V) (hsym : IsV1Symmetrized H)
    {v₀ : V} (hv₀ : v₀ ∈ V1Set H) {v : V}
    (hv3 : v ∈ Finset.univ \ (V1Set H ∪ (matchingOfV1 H v₀).biUnion id)) :
    BacktrackSet H (V1Set H) 2 v := by
  let M := matchingOfV1 H v₀
  obtain ⟨hMsub, hMdisj, hMadj, _, hminV1⟩ := matchingOfV1_props hfree hdeg (by omega) hsym hv₀
  rcases Finset.mem_sdiff.mp hv3 with ⟨_, hv12⟩
  simp only [Finset.mem_union, not_or] at hv12
  have hnot1 : ¬ IsV1Vert H v := fun h ↦ hv12.1 (mem_V1Set_iff.mpr h)
  rw [isV1Vert_iff_not_isStarTip] at hnot1
  push Not at hnot1
  rcases hnot1 with ⟨w, htip⟩
  obtain ⟨i, hi, hback⟩ : ∃ i ≥ 1, BacktrackSet H (V1Set H) i v := by
    by_cases hw1 : w ∈ V1Set H
    · exact ⟨1, le_refl 1, w, hw1, w, rfl, htip⟩
    · rcases claim_posstowlkdwn hfree hdeg hn hw1 htip with ⟨i, hi, hback⟩
      exact ⟨i, by omega, hback⟩
  have hne1 : i ≠ 1 := fun h ↦ hv12.2 (mem_V2_of_backtrack1 M hMadj (h ▸ hback))
  have hlt3 : i < 3 := by
    by_contra hge
    exact claim_nolongbacktrack hfree hdeg hn hminV1 (by omega) v hback
  exact (show i = 2 by omega) ▸ hback

/-- There are no `3`-edges contained in `V₃ = V \ (V₁ ∪ V(M))`. -/
theorem claim_no3edge_in_V3 {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 115 ≤ Fintype.card V) (hsym : IsV1Symmetrized H)
    {v₀ : V} (hv₀ : v₀ ∈ V1Set H) {e : Finset V} (he : e ∈ H.faces) (hc : #e = 3) :
    ¬ e ⊆ Finset.univ \ (V1Set H ∪ (matchingOfV1 H v₀).biUnion id) := by
  intro he3
  let M := matchingOfV1 H v₀
  obtain ⟨hMsub, hMdisj, hMadj, _, hminV1⟩ := matchingOfV1_props hfree hdeg (by omega) hsym hv₀
  rcases Finset.card_eq_three.mp hc with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hno_tip : ∀ x y : V, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
      ¬ IsStarTip H x y := by
    intro x y hx _ htip
    rcases v3_backtrack_two hfree hdeg hn hsym hv₀ (he3 hx) with ⟨u, hu1, hback⟩
    exact claim_nolongbacktrack hfree hdeg hn hminV1 (le_refl 3) y ⟨u, hu1, x, hback, htip⟩
  have hiso_of : ∀ {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
      ({x, y, z} : Finset V) = {a, b, c} →
      H.IsIsolatedTwoEdge z ⟨x, hxz⟩ ⟨y, hyz⟩ := by
    intro x y z hxy hxz hyz heq
    rw [H.isIsolatedTwoEdge_iff_linkGraph]
    have hmem : ({z, x, y} : Finset V) ∈ H.faces := by
      have : ({z, x, y} : Finset V) = {a, b, c} := by
        rw [← heq]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact this ▸ he
    have hadj : (H.linkGraph z).Adj ⟨x, hxz⟩ ⟨y, hyz⟩ := by
      rw [SimplicialComplex.linkGraph_adj]
      exact ⟨fun h ↦ hxy (Subtype.mk.inj h), hmem⟩
    refine ⟨hadj, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · by_contra hwy
      exact hno_tip y z (heq ▸ by simp) (heq ▸ by simp)
        ⟨hyz, ⟨x, hxz⟩, w, fun h ↦ hwy h.symm, hadj.symm, hw⟩
    · by_contra hwx
      exact hno_tip x z (heq ▸ by simp) (heq ▸ by simp)
        ⟨hxz, ⟨y, hyz⟩, w, fun h ↦ hwx h.symm, hadj, hw⟩
  have hiso_c := hiso_of hab hac hbc rfl
  have hiso_a := hiso_of hbc.symm hac.symm hab.symm
    (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have h1 := (claim_rhoup hfree hdeg (by omega) hiso_c).2
  have h2 := (claim_rhoup hfree hdeg (by omega) hiso_a).2
  have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  linarith

/-- If `V₃ ≠ ∅`, then `|V(M)| > n - 21/2`. -/
theorem claim_V2_large_of_V3_nonempty {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 115 ≤ Fintype.card V) (hsym : IsV1Symmetrized H)
    {v₀ : V} (hv₀ : v₀ ∈ V1Set H)
    (hne3 : (Finset.univ \ (V1Set H ∪ (matchingOfV1 H v₀).biUnion id)).Nonempty) :
    (Fintype.card V : ℝ) - 21 / 2 < (#((matchingOfV1 H v₀).biUnion id) : ℝ) := by
  classical
  let M := matchingOfV1 H v₀
  let V₂ := M.biUnion id
  obtain ⟨hMsub, hMdisj, hMadj, _, hminV1⟩ := matchingOfV1_props hfree hdeg (by omega) hsym hv₀
  obtain ⟨_, hstar⟩ := lem_V2_only_one_star hfree hdeg hn hsym hv₀
  obtain ⟨v, hv3⟩ := hne3
  have hv12 : v ∉ V1Set H ∧ v ∉ V₂ := by
    have hs := (Finset.mem_sdiff.mp hv3).2
    exact ⟨fun h ↦ hs (Finset.mem_union_left _ h), fun h ↦ hs (Finset.mem_union_right _ h)⟩
  have hback2 := v3_backtrack_two hfree hdeg hn hsym hv₀ hv3
  rcases hback2 with ⟨a, ha1, w, ⟨u, heq, hau⟩, hwu⟩
  have heq' : a = u := heq; subst heq'
  have hd3_low : (H.vertUniformDegree 3 v : ℝ) > ((Fintype.card V : ℝ) - 1) / 2 - 19 / 4 := by
    have hr_a := hminV1 a ha1
    have hr_w := (claim_rhodown hfree hdeg (by omega) hau).2
    have hd3_v := vertUniformDegree_three_gt_of_isStarTip hfree hdeg (by omega) hwu
    linarith
  let F3 := H.faces.filter (fun f ↦ v ∈ f ∧ #f = 3)
  have hf_unique : ∀ f ∈ F3, ∃ e ∈ M, (f ∩ V₂) ⊆ e ∧ (f ∩ V₂).Nonempty := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfH, hvf, hfc⟩
    have hf_noV1 : ∀ z ∈ f, z ∉ V1Set H := fun z hzf hz1 ↦ by
      have hzv : z ≠ v := fun h ↦ hv12.1 (h ▸ hz1)
      have h2f : #(f.erase z) = 2 := by rw [Finset.card_erase_of_mem hzf, hfc]
      rcases Finset.card_eq_two.mp h2f with ⟨p, q, hpq, her⟩
      have hpz : p ≠ z := (Finset.mem_erase.mp (her ▸ Finset.mem_insert_self p {q})).1
      have hqz : q ≠ z :=
        (Finset.mem_erase.mp (her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
      have hadj : (H.linkGraph z).Adj ⟨p, hpz⟩ ⟨q, hqz⟩ := by
        rw [SimplicialComplex.linkGraph_adj]
        exact ⟨fun h ↦ hpq (Subtype.mk.inj h), H.subset_mem (fun t ht ↦ by
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hzf
          · exact Finset.mem_of_mem_erase (her ▸ ht')) hfH⟩
      have hM : ({p, q} : Finset V) ∈ M := (hMadj z hz1 ⟨p, hpz⟩ ⟨q, hqz⟩).mp hadj
      have hv_er : v ∈ f.erase z := Finset.mem_erase.mpr ⟨hzv.symm, hvf⟩
      rw [her] at hv_er
      exact hv12.2 (Finset.mem_biUnion.mpr ⟨{p, q}, hM, hv_er⟩)
    have hnot_V3 : ¬ f ⊆ Finset.univ \ (V1Set H ∪ V₂) :=
      claim_no3edge_in_V3 hfree hdeg hn hsym hv₀ hfH hfc
    obtain ⟨x, hxf, hxnot⟩ := Finset.not_subset.mp hnot_V3
    have hxV2 : x ∈ V₂ := by
      by_contra hx2
      exact hxnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        Finset.mem_union.not.mpr (not_or.mpr ⟨hf_noV1 x hxf, hx2⟩)⟩)
    rcases Finset.mem_biUnion.mp hxV2 with ⟨e, heM, hxe⟩
    refine ⟨e, heM, fun y hy ↦ ?_, ⟨x, Finset.mem_inter.mpr ⟨hxf, hxV2⟩⟩⟩
    rcases Finset.mem_inter.mp hy with ⟨hyf, hyV2⟩
    by_contra hye
    rcases Finset.mem_biUnion.mp hyV2 with ⟨e', he'M, hye'⟩
    have hne_ee : e ≠ e' := fun h ↦ hye (h ▸ hye')
    exact no_edge_between_distinct_M hfree M hMsub hMdisj hMadj hv₀ heM he'M hne_ee hxe hye'
      (H.subset_mem (Finset.insert_subset_iff.mpr ⟨hxf, Finset.singleton_subset_iff.mpr hyf⟩) hfH)
  have hf_card1 : ∀ f ∈ F3, #(f ∩ V₂) = 1 := by
    intro f hf
    rcases hf_unique f hf with ⟨e, heM, hsub, hne⟩
    by_contra hne1
    have hge2 : 2 ≤ #(f ∩ V₂) := by have := Finset.card_pos.mpr hne; omega
    have hle2 : #(f ∩ V₂) ≤ 2 := (Finset.card_le_card hsub).trans_eq (hMsub e heM).2
    have h2 : #(f ∩ V₂) = 2 := by omega
    have heq : f ∩ V₂ = e := Finset.eq_of_subset_of_card_le hsub (by rw [(hMsub e heM).2, h2])
    rcases Finset.card_eq_two.mp (hMsub e heM).2 with ⟨x, y, hxy, rfl⟩
    have hxf : x ∈ f := (Finset.mem_inter.mp (heq.symm ▸ by simp : x ∈ f ∩ V₂)).1
    have hyf : y ∈ f := (Finset.mem_inter.mp (heq.symm ▸ by simp : y ∈ f ∩ V₂)).1
    have hfH := (Finset.mem_filter.mp hf).1
    have hvf := (Finset.mem_filter.mp hf).2.1
    have hxv : v ≠ x := fun h ↦ hv12.2 (h ▸ Finset.mem_biUnion.mpr ⟨{x, y}, heM, by simp⟩)
    have hyv : v ≠ y := fun h ↦ hv12.2 (h ▸ Finset.mem_biUnion.mpr ⟨{x, y}, heM, by simp⟩)
    obtain ⟨hyx, hy1, hstar_x⟩ := hstar {x, y} heM x y (by simp) (by simp) hxy
    have hvy_adj : (H.linkGraph x).Adj ⟨v, hxv⟩ ⟨y, hyx⟩ := by
      rw [SimplicialComplex.linkGraph_adj]
      exact ⟨fun h ↦ hyv (Subtype.mk.inj h), H.subset_mem
        (Finset.insert_subset_iff.mpr ⟨hxf, Finset.insert_subset_iff.mpr
          ⟨hvf, Finset.singleton_subset_iff.mpr hyf⟩⟩) hfH⟩
    have hv0x : v₀ ≠ x := fun h ↦
      (Finset.mem_sdiff.mp ((hMsub _ heM).1 (by simp))).2 (h ▸ hv₀)
    have hy0_adj := hy1 ⟨v₀, hv0x⟩ hv₀
    have hv0v : (⟨v₀, hv0x⟩ : {u : V // u ≠ x}) ≠ ⟨v, hxv⟩ := fun h ↦ by
      have : v₀ = v := Subtype.mk.inj h; subst this; exact hv12.1 hv₀
    exact hv12.1 (hstar_x ⟨v, hxv⟩ ⟨y, hyx⟩ ⟨v₀, hv0x⟩ hvy_adj hy0_adj hv0v.symm).2.1
  have hF3_le_M : #F3 ≤ #M := by
    let φ : Finset V → Finset V := fun f ↦
      if h : ∃ e ∈ M, (f ∩ V₂) ⊆ e ∧ (f ∩ V₂).Nonempty then Classical.choose h else ∅
    have hφ : ∀ f ∈ F3, φ f ∈ M ∧ (f ∩ V₂) ⊆ φ f ∧ (f ∩ V₂).Nonempty := fun f hf ↦ by
      have hex := hf_unique f hf; dsimp only [φ]
      split_ifs
      exact Classical.choose_spec ‹_›
    refine Finset.card_le_card_of_injOn φ (fun f hf ↦ (hφ f (Finset.mem_coe.mp hf)).1) ?_
    intro f₁ hf₁ f₂ hf₂ hEq
    have h1 := Finset.mem_coe.mp hf₁; have h2 := Finset.mem_coe.mp hf₂
    rcases hφ f₁ h1 with ⟨heM, hsub1, _⟩; rcases hφ f₂ h2 with ⟨_, hsub2, _⟩
    rw [← hEq] at hsub2
    rcases Finset.card_eq_one.mp (hf_card1 f₁ h1) with ⟨x₁, hx1⟩
    rcases Finset.card_eq_one.mp (hf_card1 f₂ h2) with ⟨x₂, hx2⟩
    have hx1_e : x₁ ∈ φ f₁ := hsub1 (hx1 ▸ Finset.mem_singleton_self x₁)
    have hx2_e : x₂ ∈ φ f₁ := hsub2 (hx2 ▸ Finset.mem_singleton_self x₂)
    have hx1_f1 : x₁ ∈ f₁ := (Finset.mem_inter.mp (hx1 ▸ Finset.mem_singleton_self x₁)).1
    have hx2_f2 : x₂ ∈ f₂ := (Finset.mem_inter.mp (hx2 ▸ Finset.mem_singleton_self x₂)).1
    have hf1_H := (Finset.mem_filter.mp h1).1; have hv_f1 := (Finset.mem_filter.mp h1).2.1
    have hc1 := (Finset.mem_filter.mp h1).2.2
    have hf2_H := (Finset.mem_filter.mp h2).1; have hv_f2 := (Finset.mem_filter.mp h2).2.1
    have hc2 := (Finset.mem_filter.mp h2).2.2
    have hvx1 : v ≠ x₁ := fun h ↦ hv12.2 (h ▸ Finset.mem_biUnion.mpr ⟨φ f₁, heM, hx1_e⟩)
    have hvx2 : v ≠ x₂ := fun h ↦ hv12.2 (h ▸ Finset.mem_biUnion.mpr ⟨φ f₁, heM, hx2_e⟩)
    by_contra hne_f
    by_cases hx12 : x₁ = x₂
    · subst hx12
      have hcard_er1 : #(f₁.erase v) = 2 := by rw [Finset.card_erase_of_mem hv_f1, hc1]
      have hcard_er2 : #(f₂.erase v) = 2 := by rw [Finset.card_erase_of_mem hv_f2, hc2]
      obtain ⟨u, hu1, hux1⟩ := Finset.exists_mem_ne
        (by rw [hcard_er1]; omega : 1 < #(f₁.erase v)) x₁
      obtain ⟨w', hw2, hwx1⟩ := Finset.exists_mem_ne
        (by rw [hcard_er2]; omega : 1 < #(f₂.erase v)) x₁
      have hu_f1 := Finset.mem_of_mem_erase hu1; have hw'_f2 := Finset.mem_of_mem_erase hw2
      have huv : u ≠ v := (Finset.mem_erase.mp hu1).1
      have hwv : w' ≠ v := (Finset.mem_erase.mp hw2).1
      have huw : u ≠ w' := fun h ↦ hne_f (by
        have he1 := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hv_f1,
          Finset.insert_subset_iff.mpr ⟨hx1_f1, Finset.singleton_subset_iff.mpr hu_f1⟩⟩)
          (by rw [hc1, Finset.card_insert_of_notMem (by simp [hvx1, huv.symm]),
            Finset.card_pair hux1.symm])
        have he2 := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hv_f2,
          Finset.insert_subset_iff.mpr ⟨hx2_f2, Finset.singleton_subset_iff.mpr hw'_f2⟩⟩)
          (by rw [hc2, Finset.card_insert_of_notMem (by simp [hvx1, hwv.symm]),
            Finset.card_pair hwx1.symm])
        rw [← he1, ← he2, h])
      obtain ⟨y, hy_e, hyx1⟩ := Finset.exists_mem_ne
        (by rw [(hMsub _ heM).2]; omega : 1 < #(φ f₁)) x₁
      obtain ⟨_, _, hstar_x⟩ := hstar (φ f₁) heM x₁ y hx1_e hy_e hyx1.symm
      have hadj1 : (H.linkGraph x₁).Adj ⟨u, hux1⟩ ⟨v, hvx1⟩ :=
        SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ huv (Subtype.mk.inj h), H.subset_mem
          (Finset.insert_subset_iff.mpr ⟨hx1_f1, Finset.insert_subset_iff.mpr
            ⟨hu_f1, Finset.singleton_subset_iff.mpr hv_f1⟩⟩) hf1_H⟩
      have hadj2 : (H.linkGraph x₁).Adj ⟨v, hvx1⟩ ⟨w', hwx1⟩ :=
        SimplicialComplex.linkGraph_adj.mpr ⟨fun h ↦ hwv.symm (Subtype.mk.inj h), H.subset_mem
          (Finset.insert_subset_iff.mpr ⟨hx2_f2, Finset.insert_subset_iff.mpr
            ⟨hv_f2, Finset.singleton_subset_iff.mpr hw'_f2⟩⟩) hf2_H⟩
      have hvy : v = y := (hstar_x ⟨u, hux1⟩ ⟨v, hvx1⟩ ⟨w', hwx1⟩ hadj1 hadj2
        (fun h ↦ huw (Subtype.mk.inj h))).1
      exact hv12.2 (hvy ▸ Finset.mem_biUnion.mpr ⟨φ f₁, heM, hy_e⟩)
    · have hc_er1 : #(f₁ \ {v, x₁}) = 1 := by
        have := Finset.card_sdiff_add_card_eq_card
          (Finset.insert_subset_iff.mpr ⟨hv_f1, Finset.singleton_subset_iff.mpr hx1_f1⟩)
        rw [Finset.card_pair hvx1, hc1] at this; omega
      have hc_er2 : #(f₂ \ {v, x₂}) = 1 := by
        have := Finset.card_sdiff_add_card_eq_card
          (Finset.insert_subset_iff.mpr ⟨hv_f2, Finset.singleton_subset_iff.mpr hx2_f2⟩)
        rw [Finset.card_pair hvx2, hc2] at this; omega
      rcases Finset.card_eq_one.mp hc_er1 with ⟨u, hu⟩
      rcases Finset.card_eq_one.mp hc_er2 with ⟨w', hw'⟩
      have hus := Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)
      have hw's := Finset.mem_sdiff.mp (hw' ▸ Finset.mem_singleton_self w')
      have hu_ne : u ≠ v ∧ u ≠ x₁ := by simpa [not_or] using hus.2
      have hw'_ne : w' ≠ v ∧ w' ≠ x₂ := by simpa [not_or] using hw's.2
      have hu_notV2 : u ∉ V₂ := fun hu2 ↦
        hu_ne.2 (Finset.mem_singleton.mp (hx1 ▸ Finset.mem_inter.mpr ⟨hus.1, hu2⟩))
      have hw'_notV2 : w' ∉ V₂ := fun hw2 ↦
        hw'_ne.2 (Finset.mem_singleton.mp (hx2 ▸ Finset.mem_inter.mpr ⟨hw's.1, hw2⟩))
      have he_eq : ({x₁, x₂} : Finset V) = φ f₁ := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hx1_e, Finset.singleton_subset_iff.mpr hx2_e⟩)
        (by rw [Finset.card_pair hx12, (hMsub _ heM).2])
      have hv0_e : ({v₀, x₁, x₂} : Finset V) ∈ H.faces :=
        H.subset_mem (by simp) ((mem_matchingOfV1_iff.mp (he_eq ▸ heM)).2.2)
      have hx12H : ({x₁, x₂} : Finset V) ∈ H.faces := H.subset_mem (by simp) hv0_e
      have hvux1 : ({v, u, x₁} : Finset V) ∈ H.faces := H.subset_mem
        (Finset.insert_subset_iff.mpr ⟨hv_f1, Finset.insert_subset_iff.mpr
          ⟨hus.1, Finset.singleton_subset_iff.mpr hx1_f1⟩⟩) hf1_H
      have hvx2w : ({v, x₂, w'} : Finset V) ∈ H.faces := H.subset_mem
        (Finset.insert_subset_iff.mpr ⟨hv_f2, Finset.insert_subset_iff.mpr
          ⟨hx2_f2, Finset.singleton_subset_iff.mpr hw's.1⟩⟩) hf2_H
      by_cases huw : u = w'
      · subst huw
        have hv0_ne : v₀ ≠ x₁ ∧ v₀ ≠ x₂ ∧ v₀ ≠ v :=
          ⟨fun h ↦ (Finset.mem_sdiff.mp ((hMsub _ heM).1 hx1_e)).2 (h ▸ hv₀),
           fun h ↦ (Finset.mem_sdiff.mp ((hMsub _ heM).1 hx2_e)).2 (h ▸ hv₀),
           fun h ↦ hv12.1 (h.symm ▸ hv₀)⟩
        have hv0u : v₀ ≠ u := fun h ↦ by
          have hadj : (H.linkGraph v₀).Adj ⟨v, fun h2 ↦ hv12.1 (h2 ▸ hv₀)⟩
              ⟨x₁, fun h2 ↦ (Finset.mem_sdiff.mp ((hMsub _ heM).1 hx1_e)).2 (h2 ▸ hv₀)⟩ :=
            SimplicialComplex.linkGraph_adj.mpr ⟨fun h2 ↦ hvx1 (Subtype.mk.inj h2),
              H.subset_mem (by simp [Finset.insert_subset_iff]) (h ▸ hvux1)⟩
          exact hv12.2 (Finset.mem_biUnion.mpr ⟨{v, x₁}, (hMadj v₀ hv₀ _ _).mp hadj, by simp⟩)
        have hnodup : [x₁, u, v, x₂, v₀].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hu_ne.2.symm, hvx1.symm, hx12, hv0_ne.1.symm⟩,
            ⟨hu_ne.1, fun h ↦ hu_notV2 (h ▸ Finset.mem_biUnion.mpr ⟨φ f₁, heM, hx2_e⟩),
              hv0u.symm⟩, ⟨hvx2, hv0_ne.2.2.symm⟩, hv0_ne.2.1.symm⟩
        exact hfree (embeds_bowtieComplex_of_mem hnodup
          (H.subset_mem (by simp [Finset.insert_subset_iff]) hvx2w)
          (H.subset_mem (by simp [Finset.insert_subset_iff]) hvux1)
          (H.subset_mem (by simp [Finset.insert_subset_iff]) hv0_e))
      · have hnodup : [v, u, x₁, x₂, w'].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hu_ne.1.symm, hvx1, hvx2, hw'_ne.1.symm⟩,
            ⟨hu_ne.2, fun h ↦ hu_notV2 (h ▸ Finset.mem_biUnion.mpr ⟨φ f₁, heM, hx2_e⟩), huw⟩,
            ⟨hx12, fun h ↦ hw'_notV2 (h.symm ▸ Finset.mem_biUnion.mpr ⟨φ f₁, heM, hx1_e⟩)⟩,
            hw'_ne.2.symm⟩
        exact hfree (embeds_bowtieComplex_of_mem hnodup hx12H hvux1 hvx2w)
  have h2M : 2 * #M = #V₂ := by
    change 2 * #M = #(M.biUnion id)
    rw [Finset.card_biUnion (s := M) (t := id)
      (fun e₁ he₁ e₂ he₂ hne ↦ hMdisj e₁ he₁ e₂ he₂ hne),
      Finset.sum_congr rfl (fun e he ↦ by simpa using (hMsub e he).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hd3_eq : #F3 = H.vertUniformDegree 3 v := by rw [H.vertUniformDegree_def]
  have hle_V2 : 2 * (H.vertUniformDegree 3 v : ℝ) ≤ (#V₂ : ℝ) := by
    exact_mod_cast (by omega : 2 * H.vertUniformDegree 3 v ≤ #V₂)
  linarith

/-- After `V₁`-symmetrization on `n ≥ 115` vertices, `V₃ = V \ (V₁ ∪ V(M))` is empty. -/
theorem v3_eq_empty {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 115 ≤ Fintype.card V) (hsym : IsV1Symmetrized H)
    {v₀ : V} (hv₀ : v₀ ∈ V1Set H) :
    Finset.univ \ (V1Set H ∪ (matchingOfV1 H v₀).biUnion id) = ∅ := by
  classical
  by_contra hne
  have hne3 : (Finset.univ \ (V1Set H ∪ (matchingOfV1 H v₀).biUnion id)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hne
  let M := matchingOfV1 H v₀
  let V₂ := M.biUnion id
  let V₃ := Finset.univ \ (V1Set H ∪ V₂)
  obtain ⟨hMsub, hMdisj, hMadj, hMR, hminV1⟩ := matchingOfV1_props hfree hdeg (by omega) hsym hv₀
  obtain ⟨_, hstar⟩ := lem_V2_only_one_star hfree hdeg hn hsym hv₀
  have hMne : M.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have h0R : (#M : ℝ) = 0 := by exact_mod_cast (by omega : #M = 0)
    have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨e, heM⟩ := hMne
  rcases Finset.card_eq_two.mp (hMsub e heM).2 with ⟨v, w, hvw, rfl⟩
  have hv1n : v ∉ V1Set H := (Finset.mem_sdiff.mp ((hMsub _ heM).1 (by simp))).2
  have hw1n : w ∉ V1Set H := (Finset.mem_sdiff.mp ((hMsub _ heM).1 (by simp))).2
  have hv0v : v ≠ v₀ := fun h ↦ hv1n (h ▸ hv₀)
  have hv0w : w ≠ v₀ := fun h ↦ hw1n (h ▸ hv₀)
  have hiso_v0 : H.IsIsolatedTwoEdge v₀ ⟨v, hv0v⟩ ⟨w, hv0w⟩ := by
    rw [H.isIsolatedTwoEdge_iff_linkGraph]
    have hadj := (hMadj v₀ hv₀ ⟨v, hv0v⟩ ⟨w, hv0w⟩).mpr heM
    exact ⟨hadj, fun z hz ↦ Subtype.ext (congrArg Subtype.val
        ((mem_V1Set_iff.mp hv₀) z ⟨v, hv0v⟩ ⟨w, hv0w⟩ hz.symm hadj)),
      fun z hz ↦ Subtype.ext (congrArg Subtype.val
        ((mem_V1Set_iff.mp hv₀) z ⟨w, hv0w⟩ ⟨v, hv0v⟩ hz.symm hadj.symm))⟩
  have hd3_low : (H.vertUniformDegree 3 v : ℝ) > 3 * ((Fintype.card V : ℝ) - 1) / 8 - 17 / 16 := by
    have hlow := vertUniformDegree_three_gt_of_isIsolatedTwoEdge hfree hdeg (by omega) hiso_v0
    have hr := hminV1 v₀ hv₀
    linarith
  obtain ⟨hwv, hstar_w, hstar_uniq⟩ := hstar {v, w} heM v w (by simp) (by simp) hvw
  let E_w := (H.linkGraph v).edgeFinset.filter (fun s ↦ ⟨w, hwv⟩ ∈ s)
  let E_rest := (H.linkGraph v).edgeFinset.filter (fun s ↦ ⟨w, hwv⟩ ∉ s)
  have hpart : H.vertUniformDegree 3 v = #E_w + #E_rest := by
    rw [← H.card_linkGraph_edgeFinset, ← Finset.card_filter_add_card_filter_not
      (s := (H.linkGraph v).edgeFinset) (p := (⟨w, hwv⟩ ∈ ·))]
  have hEw_le : #E_w ≤ #(V1Set H) := by
    have hinj : ∀ s ∈ E_w, ∃ a : {u : V // u ≠ v}, s = s(⟨w, hwv⟩, a) ∧ a.1 ∈ V1Set H := by
      intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsE, hws⟩
      induction s using Sym2.ind with | _ p q =>
      rw [SimpleGraph.mem_edgeFinset] at hsE
      rcases Sym2.mem_iff.mp hws with rfl | rfl
      · refine ⟨q, rfl, ?_⟩
        by_contra hq1
        have hcne : q ≠ (⟨v₀, hv0v.symm⟩ : {u : V // u ≠ v}) := fun h ↦
          hq1 (congrArg Subtype.val h.symm ▸ hv₀)
        rw [SimpleGraph.mem_edgeSet] at hsE
        exact hq1 (hstar_uniq q ⟨w, hwv⟩ ⟨v₀, hv0v.symm⟩ hsE.symm (hstar_w _ hv₀) hcne).2.1
      · refine ⟨p, Sym2.eq_swap, ?_⟩
        by_contra hp1
        have hcne : p ≠ (⟨v₀, hv0v.symm⟩ : {u : V // u ≠ v}) := fun h ↦
          hp1 (congrArg Subtype.val h.symm ▸ hv₀)
        rw [SimpleGraph.mem_edgeSet] at hsE
        exact hp1 (hstar_uniq p ⟨w, hwv⟩ ⟨v₀, hv0v.symm⟩ hsE (hstar_w _ hv₀) hcne).2.1
    refine Finset.card_le_card_of_injOn (fun s ↦
      if h : ∃ a : {u : V // u ≠ v}, s = s(⟨w, hwv⟩, a) ∧ a.1 ∈ V1Set H
      then (Classical.choose h).1 else v) (fun s hs ↦ by
        have hex := hinj s (Finset.mem_coe.mp hs)
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact Finset.mem_coe.mpr (Classical.choose_spec hex).2)
      (fun s₁ hs₁ s₂ hs₂ hEq ↦ by
        have hex1 := hinj s₁ (Finset.mem_coe.mp hs₁)
        have hex2 := hinj s₂ (Finset.mem_coe.mp hs₂)
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true hex1),
          dite_eq_left_of_eq_true (eq_true hex2)] at hEq
        rw [(Classical.choose_spec hex1).1, (Classical.choose_spec hex2).1, Subtype.ext hEq])
  have hErest_in_V3 : ∀ s ∈ E_rest,
      (s.toFinset.image Subtype.val) ⊆ V₃ ∧ #(s.toFinset.image Subtype.val) = 2 := by
    intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsE, hwn⟩
    induction s using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hsE
    have hab : a ≠ b := (H.linkGraph v).ne_of_adj hsE
    have hset : (s(a, b) : Sym2 {u : V // u ≠ v}).toFinset.image Subtype.val = {a.1, b.1} := by
      ext z; simp only [Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨p, hp, hpv⟩ ↦ hp.elim (fun h ↦ Or.inl (h ▸ hpv).symm)
          (fun h ↦ Or.inr (h ▸ hpv).symm),
        fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha.symm⟩) (fun hb ↦ ⟨b, Or.inr rfl, hb.symm⟩)⟩
    rw [hset]
    have hV3_mem : ∀ z : {u : V // u ≠ v}, (H.linkGraph v).Adj z (if z = a then b else a) →
        z ≠ ⟨w, hwv⟩ → z.1 ∈ V₃ := fun z hadj hzw ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h12 ↦ by
        rcases Finset.mem_union.mp h12 with hz1 | hz2
        · have hother_ne : (if z = a then b else a) ≠ ⟨w, hwv⟩ := by
            split_ifs <;> intro h <;> exact hwn (h ▸ by simp)
          exact hw1n ((hstar_uniq (if z = a then b else a) z ⟨w, hwv⟩
            hadj.symm (hstar_w z hz1).symm hother_ne).1 ▸ hz1)
        · rcases Finset.mem_biUnion.mp hz2 with ⟨ez, hezM, hzez⟩
          have hne_ez : ez ≠ {v, w} := fun h ↦ by
            rcases Finset.mem_insert.mp (h ▸ hzez) with h1 | h2
            · exact z.2 h1
            · exact hzw (Subtype.ext (Finset.mem_singleton.mp h2))
          exact no_edge_between_distinct_M hfree M hMsub hMdisj hMadj hv₀ heM hezM hne_ez.symm
            (by simp : v ∈ ({v, w} : Finset V)) hzez (H.subset_mem
              (by simp [Finset.insert_subset_iff]) (H.linkGraph_adj.mp hadj).2)⟩
    exact ⟨Finset.insert_subset_iff.mpr
        ⟨hV3_mem a (by simpa using hsE) fun h ↦ hwn (h ▸ by simp),
        Finset.singleton_subset_iff.mpr
          (hV3_mem b (by simpa [hab.symm] using hsE.symm) fun h ↦ hwn (h ▸ by simp))⟩,
      Finset.card_pair (fun h ↦ hab (Subtype.ext h))⟩
  have hErest_disj : ∀ s₁ ∈ E_rest, ∀ s₂ ∈ E_rest, s₁ ≠ s₂ →
      Disjoint (s₁.toFinset.image Subtype.val) (s₂.toFinset.image Subtype.val) := by
    intro s₁ hs₁ s₂ hs₂ hne; rw [Finset.disjoint_left]; intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, hpEq⟩
    obtain rfl : p₁ = p₂ := Subtype.ext hpEq.symm
    rcases Finset.mem_filter.mp hs₁ with ⟨hs₁E, hwn₁⟩
    rcases Finset.mem_filter.mp hs₂ with ⟨hs₂E, hwn₂⟩
    induction s₁ using Sym2.ind with | _ a₁ b₁ => induction s₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [SimpleGraph.mem_edgeFinset] at hs₁E hs₂E
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hp₁ hp₂
    obtain ⟨q₁, hq₁, hs₁_eq⟩ : ∃ q₁, (H.linkGraph v).Adj p₁ q₁ ∧ s(a₁, b₁) = s(p₁, q₁) :=
      hp₁.elim (fun h ↦ ⟨b₁, h ▸ hs₁E, h ▸ rfl⟩) (fun h ↦ ⟨a₁, h ▸ hs₁E.symm, h ▸ Sym2.eq_swap⟩)
    obtain ⟨q₂, hq₂, hs₂_eq⟩ : ∃ q₂, (H.linkGraph v).Adj p₁ q₂ ∧ s(a₂, b₂) = s(p₁, q₂) :=
      hp₂.elim (fun h ↦ ⟨b₂, h ▸ hs₂E, h ▸ rfl⟩) (fun h ↦ ⟨a₂, h ▸ hs₂E.symm, h ▸ Sym2.eq_swap⟩)
    have hpw : p₁ = ⟨w, hwv⟩ := Subtype.ext (hstar_uniq q₁ p₁ q₂ hq₁.symm hq₂
      (fun h ↦ hne (hs₁_eq.trans (h ▸ hs₂_eq.symm)))).1
    exact hwn₁ (hs₁_eq ▸ hpw ▸ by simp)
  have hErest_le : 2 * #E_rest ≤ #V₃ := by
    have hcard := Finset.card_le_card
      (Finset.biUnion_subset.mpr fun s hs ↦ (hErest_in_V3 s hs).1)
    rwa [Finset.card_biUnion (fun s₁ hs₁ s₂ hs₂ hne ↦ hErest_disj s₁ hs₁ s₂ hs₂ hne),
      Finset.sum_congr rfl (fun s hs ↦ (hErest_in_V3 s hs).2),
      Finset.sum_const, smul_eq_mul, mul_comm] at hcard
  have hdisj12 : Disjoint (V1Set H) V₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases Finset.mem_biUnion.mp hx2 with ⟨ex, hexM, hxex⟩
    exact (Finset.mem_sdiff.mp ((hMsub ex hexM).1 hxex)).2 hx1
  have hcard_univ : #(V1Set H) + #V₂ + #V₃ = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (V1Set H ∪ V₂))
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_univ] at h1
    change #V₃ + (#(V1Set H) + #V₂) = Fintype.card V at h1; omega
  have hd3_up : (H.vertUniformDegree 3 v : ℝ) ≤ (Fintype.card V : ℝ) - (#V₂ : ℝ) := by
    have hR : (H.vertUniformDegree 3 v : ℝ) + (#V₂ : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : H.vertUniformDegree 3 v + #V₂ ≤ Fintype.card V)
    linarith
  have hV2_low := claim_V2_large_of_V3_nonempty hfree hdeg hn hsym hv₀ hne3
  have hnR : (115 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  linarith

end OutsideVertices

/-! ### 4. Final Edge Bound and Theorem 1.2 (`thm:bowtie`) -/

section BowtieTheorem

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- When `V₃ = ∅` on a `V₁`-symmetrized `B`-free complex, the face count satisfies the
quadratic upper bound from the extremal bowtie configuration. -/
theorem edgeCount_le_of_v3_empty {V : Type*} [DecidableEq V] [Fintype V]
    {H : SimplicialComplex V} (hfree : ¬ bowtieComplex.Embeds H)
    (hdeg : MinDegCond H) (hn : 115 ≤ Fintype.card V) (hsym : IsV1Symmetrized H)
    {v₀ : V} (hv₀ : v₀ ∈ V1Set H)
    (hV3 : Finset.univ \ (V1Set H ∪ (matchingOfV1 H v₀).biUnion id) = ∅) :
    (H.edgeCount : ℝ) ≤
      (9 / 8 : ℝ) * (((Fintype.card V).choose 2 : ℕ) : ℝ) +
        (21 / 16 : ℝ) * (Fintype.card V : ℝ) + (5 / 4 : ℝ) := by
  classical
  let M := matchingOfV1 H v₀
  let V₁ := V1Set H
  let V₂ := M.biUnion id
  obtain ⟨hMsub, hMdisj, hMadj, _, _⟩ := matchingOfV1_props hfree hdeg (by omega) hsym hv₀
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases Finset.mem_biUnion.mp hx2 with ⟨e, heM, hxe⟩
    exact (Finset.mem_sdiff.mp ((hMsub e heM).1 hxe)).2 hx1
  have huniv : V₁ ∪ V₂ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_contra hx
    exact Finset.notMem_empty x
      (hV3 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [V₁, V₂, M] using hx⟩)
  have hcard12 : #V₁ + #V₂ = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have h2M : 2 * #M = #V₂ := by
    change 2 * #M = #(M.biUnion id)
    rw [Finset.card_biUnion (s := M) (t := id)
      (fun e₁ he₁ e₂ he₂ hne ↦ hMdisj e₁ he₁ e₂ he₂ hne),
      Finset.sum_congr rfl (fun e he ↦ by simpa using (hMsub e he).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum4 : H.edgeCount =
      H.layerCount 0 + H.layerCount 1 + H.layerCount 2 + H.layerCount 3 := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter H.faces (Finset.range 4) Finset.card
    rw [Finset.filter_eq_self.mpr fun s hs ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hsym.2.2.2 s hs))] at hfib
    rw [SimplicialComplex.edgeCount_def, ← hfib]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      SimplicialComplex.layerCount_def]
  have h0 : H.layerCount 0 ≤ 1 := by
    rw [SimplicialComplex.layerCount_def]
    exact (Finset.card_le_card (show H.faces.filter (fun s ↦ #s = 0) ⊆ {∅} from fun s hs ↦
      Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Finset.mem_filter.mp hs).2))).trans_eq
      (Finset.card_singleton ∅)
  have h1 : H.layerCount 1 ≤ Fintype.card V := by
    rw [SimplicialComplex.layerCount_def]
    exact (Finset.card_le_card (show H.faces.filter (fun s ↦ #s = 1) ⊆
      Finset.univ.image (fun x ↦ ({x} : Finset V)) from fun s hs ↦ by
        rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2 with ⟨x, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)).trans
      (Finset.card_image_le.trans_eq Finset.card_univ)
  have hV2_pair : ∀ s ∈ H.faces, #s = 2 → s ⊆ V₂ → s ∈ M := fun s hsH hsc hsV2 ↦ by
    rcases Finset.card_eq_two.mp hsc with ⟨a, b, hab, rfl⟩
    rcases Finset.mem_biUnion.mp (hsV2 (by simp : a ∈ ({a, b} : Finset V))) with ⟨e₁, he₁M, hae₁⟩
    rcases Finset.mem_biUnion.mp (hsV2 (by simp : b ∈ ({a, b} : Finset V))) with ⟨e₂, he₂M, hbe₂⟩
    change a ∈ e₁ at hae₁; change b ∈ e₂ at hbe₂
    have he12 : e₁ = e₂ := by
      by_contra hne
      exact no_edge_between_distinct_M hfree M hMsub hMdisj hMadj hv₀ he₁M he₂M hne
        hae₁ hbe₂ hsH
    subst he12
    exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨hae₁, Finset.singleton_subset_iff.mpr hbe₂⟩)
      (by rw [Finset.card_pair hab, (hMsub e₁ he₁M).2])).symm ▸ he₁M
  have h2 : H.layerCount 2 ≤ (#V₁).choose 2 + #V₁ * #V₂ + #M := by
    rw [SimplicialComplex.layerCount_def]
    have hsub : H.faces.filter (fun s ↦ #s = 2) ⊆
        V₁.powersetCard 2 ∪ (V₁ ×ˢ V₂).image (fun p : V × V ↦ ({p.1, p.2} : Finset V)) ∪ M := by
      intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsH, hsc⟩
      rcases Finset.card_eq_two.mp hsc with ⟨a, b, hab, rfl⟩
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ a) with ha1 | ha2 <;>
        rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ b) with hb1 | hb2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
            ⟨ha1, Finset.singleton_subset_iff.mpr hb1⟩, hsc⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha1, hb2⟩, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb1, ha2⟩, Finset.pair_comm b a⟩))
      · exact Finset.mem_union_right _ (hV2_pair {a, b} hsH hsc
          (Finset.insert_subset_iff.mpr ⟨ha2, Finset.singleton_subset_iff.mpr hb2⟩))
    have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    rw [Finset.card_powersetCard] at hc
    have hprod : #((V₁ ×ˢ V₂).image (fun p : V × V ↦ ({p.1, p.2} : Finset V))) ≤ #V₁ * #V₂ :=
      Finset.card_image_le.trans_eq (Finset.card_product _ _)
    omega
  have h3 : H.layerCount 3 ≤ #V₁ * #M := by
    rw [SimplicialComplex.layerCount_def]
    have hsub : H.faces.filter (fun s ↦ #s = 3) ⊆
        (V₁ ×ˢ M).image (fun p : V × Finset V ↦ insert p.1 p.2) := by
      intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsH, hsc⟩
      have hnot_V2 : ¬ s ⊆ V₂ := fun hsV2 ↦ by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #s)
        rcases Finset.mem_biUnion.mp (hsV2 ha) with ⟨e₁, he₁M, hae₁⟩
        obtain ⟨b, hbs, hbe1⟩ := Finset.not_subset.mp (show ¬ s ⊆ e₁ from fun hse ↦ by
          have := (Finset.card_le_card hse).trans_eq (hMsub e₁ he₁M).2; omega)
        rcases Finset.mem_biUnion.mp (hsV2 hbs) with ⟨e₂, he₂M, hbe₂⟩
        exact no_edge_between_distinct_M hfree M hMsub hMdisj hMadj hv₀ he₁M he₂M
          (fun h ↦ hbe1 (h ▸ hbe₂)) hae₁ hbe₂ (H.subset_mem
            (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hbs⟩) hsH)
      obtain ⟨c, hcs, hcV2⟩ := Finset.not_subset.mp hnot_V2
      have hc1 : c ∈ V₁ := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ c)).resolve_right hcV2
      have h2er : #(s.erase c) = 2 := by rw [Finset.card_erase_of_mem hcs, hsc]
      rcases Finset.card_eq_two.mp h2er with ⟨a, b, hab, her⟩
      have hac : a ≠ c := (Finset.mem_erase.mp (her ▸ Finset.mem_insert_self a {b})).1
      have hbc : b ≠ c :=
        (Finset.mem_erase.mp (her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
      have hadj : (H.linkGraph c).Adj ⟨a, hac⟩ ⟨b, hbc⟩ := by
        rw [SimplicialComplex.linkGraph_adj]
        exact ⟨fun h ↦ hab (Subtype.mk.inj h), H.subset_mem (fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hcs
          · exact Finset.mem_of_mem_erase (her ▸ hz')) hsH⟩
      exact Finset.mem_image.mpr ⟨(c, s.erase c), Finset.mem_product.mpr
        ⟨hc1, her ▸ (hMadj c hc1 ⟨a, hac⟩ ⟨b, hbc⟩).mp hadj⟩, Finset.insert_erase hcs⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))
  have hR : (H.edgeCount : ℝ) ≤ 1 + (Fintype.card V : ℝ) + ((#V₁).choose 2 : ℝ) +
      (#V₁ : ℝ) * (#V₂ : ℝ) + (#M : ℝ) + (#V₁ : ℝ) * (#M : ℝ) := by
    exact_mod_cast (by omega :
      H.edgeCount ≤ 1 + Fintype.card V + (#V₁).choose 2 + #V₁ * #V₂ + #M + #V₁ * #M)
  have hch_v1 : 2 * ((#V₁).choose 2 : ℝ) = (#V₁ : ℝ) * ((#V₁ : ℝ) - 1) := by
    by_cases h01 : #V₁ = 0
    · simp [h01]
    · have hz : (2 : ℝ) * ((#V₁).choose 2 : ℝ) = (#V₁ : ℝ) * ((#V₁ - 1 : ℕ) : ℝ) := by
        exact_mod_cast two_mul_choose_two_nat (#V₁)
      rwa [Nat.cast_sub (Nat.pos_of_ne_zero h01), Nat.cast_one] at hz
  have hch_n : 2 * (((Fintype.card V).choose 2 : ℕ) : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hz : (2 : ℝ) * (((Fintype.card V).choose 2 : ℕ) : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two_nat (Fintype.card V)
    rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hz
  have hV2R : (#V₂ : ℝ) = (Fintype.card V : ℝ) - (#V₁ : ℝ) := by
    have : (#V₁ : ℝ) + (#V₂ : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcard12
    linarith
  have hMR : (#M : ℝ) = ((Fintype.card V : ℝ) - (#V₁ : ℝ)) / 2 := by
    have : 2 * (#M : ℝ) = (#V₂ : ℝ) := by exact_mod_cast h2M
    linarith
  have hopt : ((Fintype.card V : ℝ) - (#V₁ : ℝ)) / 2 * (#V₁ : ℝ) +
      ((Fintype.card V : ℝ) - (#V₁ : ℝ)) * (#V₁ : ℝ) + (#V₁ : ℝ) * ((#V₁ : ℝ) - 1) / 2 +
      ((Fintype.card V : ℝ) - (#V₁ : ℝ)) / 2 + (Fintype.card V : ℝ) + 1 ≤
      (9 / 8 : ℝ) * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) +
        (21 / 16 : ℝ) * (Fintype.card V : ℝ) + (5 / 4 : ℝ) := by
    nlinarith [sq_nonneg ((#V₁ : ℝ) - (3 * (Fintype.card V : ℝ) - 2) / 4)]
  rw [hV2R, hMR] at hR
  linarith [show (#V₁ : ℝ) * ((Fintype.card V : ℝ) - (#V₁ : ℝ)) +
      (#V₁ : ℝ) * (((Fintype.card V : ℝ) - (#V₁ : ℝ)) / 2) =
      ((Fintype.card V : ℝ) - (#V₁ : ℝ)) / 2 * (#V₁ : ℝ) +
        ((Fintype.card V : ℝ) - (#V₁ : ℝ)) * (#V₁ : ℝ) by ring]

private theorem bowtie_upper_aux (n : ℕ) :
    ∀ H : SimplicialComplex (Fin n), ¬ bowtieComplex.Embeds H →
      (H.edgeCount : ℝ) ≤
        (9 / 8 : ℝ) * ((n.choose 2 : ℕ) : ℝ) + (21 / 16 : ℝ) * (n : ℝ) + ((2 ^ 115 : ℕ) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hfree
    by_cases hn : n < 115
    · have h2pow : H.edgeCount ≤ 2 ^ n := by
        simpa [SimplicialComplex.edgeCount_def, Fintype.card_fin] using H.edgeCount_le_two_pow
      have hR : (H.edgeCount : ℝ) ≤ ((2 ^ 115 : ℕ) : ℝ) := by
        exact_mod_cast h2pow.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hnonneg : (0 : ℝ) ≤ (9 / 8 : ℝ) * ((n.choose 2 : ℕ) : ℝ) + (21 / 16 : ℝ) * (n : ℝ) := by
        positivity
      exact hR.trans (le_add_of_nonneg_left hnonneg)
    · have hn115 : 115 ≤ n := by omega
      by_contra hbig; push Not at hbig
      have hmin : ∀ H' : SimplicialComplex (Fin n), ¬ bowtieComplex.Embeds H' →
          H.edgeCount ≤ H'.edgeCount → MinDegCond H' := by
        intro H' hfree' hcnt' v
        by_contra hdv; push Not at hdv
        have hdel := H'.edgeCount_le_deleteVert_add_vertDegree_add_one v
        let eqv : {x : Fin n // x ∈ Finset.univ.erase v} ≃ Fin (n - 1) :=
          @Fintype.equivFinOfCardEq _ (Finset.Subtype.fintype _) _ (by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin])
        have hfree_del : ¬ bowtieComplex.Embeds ((H'.deleteVert v).mapEquiv eqv) := fun h ↦ by
          rw [SimplicialComplex.embeds_mapEquiv_right_iff] at h
          exact hfree' (SimplicialComplex.Embeds.of_induce h)
        have hIH := ih (n - 1) (by omega) ((H'.deleteVert v).mapEquiv eqv) hfree_del
        rw [SimplicialComplex.edgeCount_mapEquiv] at hIH
        have hdelR : (H'.edgeCount : ℝ) ≤
            ((H'.deleteVert v).edgeCount : ℝ) + (H'.vertDegree v : ℝ) + 1 := by exact_mod_cast hdel
        have hc_n : 2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          have hz : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
            exact_mod_cast two_mul_choose_two_nat n
          rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hz
        have hc_n1 : 2 * (((n - 1).choose 2 : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
          have hz : (2 : ℝ) * (((n - 1).choose 2 : ℕ) : ℝ) =
              ((n - 1 : ℕ) : ℝ) * ((n - 1 - 1 : ℕ) : ℝ) := by
            exact_mod_cast two_mul_choose_two_nat (n - 1)
          rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
            Nat.cast_one] at hz
          linarith
        have hcntR : (H.edgeCount : ℝ) ≤ (H'.edgeCount : ℝ) := by exact_mod_cast hcnt'
        have hcard_fin : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
        rw [hcard_fin] at hdv
        have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hn1R] at hIH
        linarith
      obtain ⟨H', hfree', hcnt', hdeg', hsym'⟩ := exists_symmetrized_of_not_embeds
        (by simpa using hn115) H hfree hmin
      obtain ⟨v₀, hv₀⟩ := hsym'.1
      have hV3 := v3_eq_empty hfree' hdeg' (by simpa using hn115) hsym' hv₀
      have hbound := edgeCount_le_of_v3_empty hfree' hdeg' (by simpa using hn115) hsym' hv₀ hV3
      simp only [Fintype.card_fin] at hbound
      have hcntR : (H.edgeCount : ℝ) ≤ (H'.edgeCount : ℝ) := by exact_mod_cast hcnt'
      have hc2115 : (5 / 4 : ℝ) ≤ ((2 ^ 115 : ℕ) : ℝ) := by norm_num
      linarith

/-- For the bowtie simplicial complex `B`, there exists a constant `C ∈ ℕ` such that
`\mathrm{ex}(n, B) ≤ (9/8)\binom{n}{2} + (21/16)n + C` for every `n ≥ 5`. -/
theorem theorem_bowtie :
    ∃ C : ℕ, ∀ n : ℕ, 5 ≤ n →
      (SimplicialComplex.extremalNumber n bowtieComplex : ℝ) ≤
        (9 / 8 : ℝ) * ((n.choose 2 : ℕ) : ℝ) + (21 / 16 : ℝ) * (n : ℝ) + (C : ℝ) := by
  refine ⟨2 ^ 115, fun n _ ↦ ?_⟩
  have hne : bowtieComplex.faces.Nonempty :=
    ⟨{0, 1, 2}, SimplicialComplex.mem_ofGenerators_of_mem (by simp)⟩
  obtain ⟨H, hfree, hcnt⟩ := SimplicialComplex.exists_not_embeds_edgeCount_eq_extremalNumber hne
  exact hcnt ▸ bowtie_upper_aux n H hfree

end BowtieTheorem

end Papers.arxiv_2310_01822
