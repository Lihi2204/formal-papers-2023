module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Brosse, Oscar Defrain, Kazuhiro
   Kurita, Vincent Limouzy, Takeaki Uno, Kunihiro Wasa, "On the hardness of inclusion-wise
   minimal separators enumeration", arXiv:2308.15444 (v2), https://arxiv.org/abs/2308.15444v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MinimalSeparator

import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Preliminaries: Separators, Inclusion-wise Minimal Separators, and Exponential Gaps

This module formalizes the preliminary definitions, characterizations, and benchmark graph families
from Section 2 of Brosse, Defrain, Kurita, Limouzy, Uno, and Wasa, *On the hardness of
inclusion-wise minimal separators enumeration* (`arXiv:2308.15444v2`).

## Main declarations

- `Papers.arxiv_2308_15444.IsSeparator`,
  `Papers.arxiv_2308_15444.isSeparator_iff_exists_not_reachable`,
  `Papers.arxiv_2308_15444.not_isSeparator_of_connected_induce_compl`,
  `Papers.arxiv_2308_15444.not_isSeparator_iff_connected_induce_compl`,
  `Papers.arxiv_2308_15444.not_isSeparator_empty`,
  `Papers.arxiv_2308_15444.IsSeparator.nonempty_of_connected`
- `Papers.arxiv_2308_15444.IsInclMinimalSeparator`,
  `Papers.arxiv_2308_15444.IsInclMinimalSeparator.isMinimalSeparator`,
  `Papers.arxiv_2308_15444.isVertexSep_neighborSet_of_ne_of_not_adj`,
  `Papers.arxiv_2308_15444.isSeparator_neighborSet_of_exists_not_adj`,
  `Papers.arxiv_2308_15444.IsInclMinimalSeparator.not_subset_of_isSeparator_of_ncard_lt`,
  `Papers.arxiv_2308_15444.IsInclMinimalSeparator.not_neighborSet_subset_of_ncard_lt`,
  `Papers.arxiv_2308_15444.IsMinimalSeparator.not_mem_of_neighborSet_subsingleton`,
  `Papers.arxiv_2308_15444.IsInclMinimalSeparator.not_mem_of_neighborSet_subsingleton`
- `Papers.arxiv_2308_15444.p5Graph`, `Papers.arxiv_2308_15444.isSeparator_p5SepS`,
  `Papers.arxiv_2308_15444.not_isSeparator_p5SetS'`,
  `Papers.arxiv_2308_15444.isSeparator_p5SepS''`,
  `Papers.arxiv_2308_15444.isInclMinimalSeparator_iff_forall_sdiff_singleton`,
  `Papers.arxiv_2308_15444.isInclMinimalSeparator_of_two_full_components_partition`
- `Papers.arxiv_2308_15444.BannerVert`, `Papers.arxiv_2308_15444.bannerGraph`,
  `Papers.arxiv_2308_15444.bannerGraph_connected`,
  `Papers.arxiv_2308_15444.bannerGraph_isMinVertexSep_bd`,
  `Papers.arxiv_2308_15444.bannerGraph_isMinimalSeparator_bd`,
  `Papers.arxiv_2308_15444.bannerGraph_isInclMinimalSeparator_d`,
  `Papers.arxiv_2308_15444.bannerGraph_not_isInclMinimalSeparator_bd`,
  `Papers.arxiv_2308_15444.exists_isMinimalSeparator_not_isInclMinimalSeparator`
- `Papers.arxiv_2308_15444.MelonVert`, `Papers.arxiv_2308_15444.melonGraph`,
  `Papers.arxiv_2308_15444.card_melonVert`, `Papers.arxiv_2308_15444.melonGraph_connected`,
  `Papers.arxiv_2308_15444.melonSep`, `Papers.arxiv_2308_15444.isMinVertexSep_melonSep`,
  `Papers.arxiv_2308_15444.isInclMinimalSeparator_melonSep`,
  `Papers.arxiv_2308_15444.three_pow_le_card_inclMinimalSeparators_melonGraph`
- `Papers.arxiv_2308_15444.pendantExtend`, `Papers.arxiv_2308_15444.pendantExtend_connected`,
  `Papers.arxiv_2308_15444.isInclMinimalSeparator_pendantExtend_iff`,
  `Papers.arxiv_2308_15444.card_inclMinimalSeparators_pendantExtend`,
  `Papers.arxiv_2308_15444.IsMinimalSeparator.inl_image_pendantExtend`,
  `Papers.arxiv_2308_15444.melonGraph_pendantExtend_exponential_gap`

## Source correspondence

- Section 2 (`content.tex`, lines 55–65): definitions of separators (`IsSeparator`), minimal
  separators (`SimpleGraph.IsMinimalSeparator`), inclusion-wise minimal separators
  (`IsInclMinimalSeparator`), the implication `IsInclMinimalSeparator.isMinimalSeparator`, and the
  banner graph counterexample (`bannerGraph`, Figure 1).
- Section 2, Footnote 1 (`content.tex`, line 67): non-monotonicity of separators on the 5-vertex
  path (`p5Graph`, `p5SepS ⊂ p5SetS' ⊂ p5SepS''`).
- Section 2 (`content.tex`, lines 67–73): single-vertex-removal characterization of inclusion-wise
  minimal separators (`isInclMinimalSeparator_iff_forall_sdiff_singleton`).
- Section 2 (`content.tex`, lines 89–94, Figure 2): the melon graph on `3n + 2` vertices with at
  least `3^n` inclusion-wise minimal separators (`melonGraph`,
  `three_pow_le_card_inclMinimalSeparators_melonGraph`).
- Section 2 (`content.tex`, lines 95–98): pendant-extended graphs with `|V|` inclusion-wise minimal
  separators and exponentially many minimal separators (`pendantExtend`,
  `melonGraph_pendantExtend_exponential_gap`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_15444

open SimpleGraph

private lemma connected_of_forall_reachable {V : Type*} {G : SimpleGraph V} (v₀ : V)
    (h : ∀ v : V, G.Reachable v₀ v) : G.Connected :=
  G.connected_iff.mpr ⟨fun u v ↦ (h u).symm.trans (h v), ⟨v₀⟩⟩

/-! ### 1. Separators and Inclusion-wise Minimal Separators -/

section Separators

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex subset `S ⊆ V` is a **separator** of `G` if there exist two vertices `a, b : V` such
that `S` is an `a`–`b` vertex separator in `G`. -/
def IsSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ a b : V, G.IsVertexSep a b S

lemma isSeparator_def (G : SimpleGraph V) (S : Set V) :
    IsSeparator G S = ∃ a b : V, G.IsVertexSep a b S := rfl

@[simp, grind =]
theorem isSeparator_iff {S : Set V} :
    IsSeparator G S ↔ ∃ a b : V, G.IsVertexSep a b S := Iff.rfl

/-- A vertex subset `S ⊆ V` is a separator of `G` if and only if there exist two vertices outside
`S` that lie in distinct connected components of `G.induce Sᶜ`. -/
theorem isSeparator_iff_exists_not_reachable {S : Set V} :
    IsSeparator G S ↔
      ∃ (a b : V) (ha : a ∉ S) (hb : b ∉ S), ¬ (G.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [isSeparator_iff, isVertexSep_iff_not_reachable_induce_compl]

/-- The complement `Sᶜ` of any separator `S` contains at least two distinct vertices. -/
theorem IsSeparator.compl_nontrivial {S : Set V} (h : IsSeparator G S) : (Sᶜ : Set V).Nontrivial :=
  let ⟨a, b, hab⟩ := h; ⟨a, hab.1, b, hab.2.1, hab.ne⟩

/-- The complement `Sᶜ` of any separator `S` is nonempty. -/
theorem IsSeparator.compl_nonempty {S : Set V} (h : IsSeparator G S) : (Sᶜ : Set V).Nonempty :=
  h.compl_nontrivial.nonempty

/-- If the induced subgraph `G.induce Sᶜ` is connected, then `S` is not a separator of `G`. -/
theorem not_isSeparator_of_connected_induce_compl {S : Set V}
    (h : (G.induce Sᶜ).Connected) : ¬ IsSeparator G S := by
  rw [isSeparator_iff_exists_not_reachable]
  rintro ⟨a, b, ha, hb, hnr⟩
  exact hnr (h.preconnected ⟨a, ha⟩ ⟨b, hb⟩)

/-- For a subset `S ⊆ V` with nonempty complement `Sᶜ`, `S` is not a separator of `G` if and only
if `G.induce Sᶜ` is connected. -/
theorem not_isSeparator_iff_connected_induce_compl {S : Set V} (hne : (Sᶜ : Set V).Nonempty) :
    ¬ IsSeparator G S ↔ (G.induce Sᶜ).Connected := by
  refine ⟨fun hn ↦ ?_, not_isSeparator_of_connected_induce_compl⟩
  rw [connected_iff]
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, hne.to_subtype⟩
  by_contra hnr
  exact hn (isSeparator_iff_exists_not_reachable.mpr ⟨a, b, ha, hb, hnr⟩)

/-- In a connected simple graph, the empty set is not a separator. -/
theorem not_isSeparator_empty (hG : G.Connected) : ¬ IsSeparator G ∅ := by
  rintro ⟨a, b, -, -, hsep⟩
  obtain ⟨w, -, hw⟩ := hsep (hG.preconnected a b).some
  exact hw

/-- Every separator of a connected simple graph is nonempty. -/
theorem IsSeparator.nonempty_of_connected (hG : G.Connected) {S : Set V}
    (hS : IsSeparator G S) : S.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact not_isSeparator_empty hG (h ▸ hS)

/-- Every minimal separator of `G` is a separator of `G`. -/
theorem IsMinimalSeparator.isSeparator {S : Set V} (h : G.IsMinimalSeparator S) :
    IsSeparator G S :=
  let ⟨a, b, hab⟩ := h; ⟨a, b, hab.1⟩

/-- A vertex subset `S ⊆ V` is an **inclusion-wise minimal separator** of `G` if `S` is a separator
of `G` and no proper subset of `S` is a separator of `G`. -/
def IsInclMinimalSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  IsSeparator G S ∧ ∀ ⦃T : Set V⦄, T ⊆ S → IsSeparator G T → T = S

lemma isInclMinimalSeparator_def (G : SimpleGraph V) (S : Set V) :
    IsInclMinimalSeparator G S =
      (IsSeparator G S ∧ ∀ ⦃T : Set V⦄, T ⊆ S → IsSeparator G T → T = S) := rfl

@[simp, grind =]
theorem isInclMinimalSeparator_iff {S : Set V} :
    IsInclMinimalSeparator G S ↔
      IsSeparator G S ∧ ∀ ⦃T : Set V⦄, T ⊆ S → IsSeparator G T → T = S := Iff.rfl

/-- Every inclusion-wise minimal separator is a separator. -/
theorem IsInclMinimalSeparator.isSeparator {S : Set V} (h : IsInclMinimalSeparator G S) :
    IsSeparator G S := h.1

/-- No proper subset of an inclusion-wise minimal separator is a separator. -/
theorem IsInclMinimalSeparator.not_isSeparator_of_ssubset {S T : Set V}
    (h : IsInclMinimalSeparator G S) (hTS : T ⊂ S) : ¬ IsSeparator G T :=
  fun hT ↦ hTS.ne (h.2 hTS.subset hT)

/-- Characterization of inclusion-wise minimal separators via proper subsets. -/
theorem isInclMinimalSeparator_iff_forall_ssubset {S : Set V} :
    IsInclMinimalSeparator G S ↔
      IsSeparator G S ∧ ∀ ⦃T : Set V⦄, T ⊂ S → ¬ IsSeparator G T := by
  refine ⟨fun h ↦ ⟨h.1, fun _ hTS ↦ h.not_isSeparator_of_ssubset hTS⟩,
    fun ⟨hS, hmin⟩ ↦ ⟨hS, fun T hTS hT ↦ ?_⟩⟩
  by_contra hne
  exact hmin (Set.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩) hT

/-- Every singleton separator in a connected simple graph is an inclusion-wise minimal separator. -/
theorem IsSeparator.isInclMinimalSeparator_singleton (hG : G.Connected) {v : V}
    (hsep : IsSeparator G {v}) : IsInclMinimalSeparator G {v} := by
  refine ⟨hsep, fun T hT hTsep ↦ ?_⟩
  rcases Set.subset_singleton_iff_eq.mp hT with rfl | rfl
  · exact (not_isSeparator_empty hG hTsep).elim
  · rfl

/-- Every inclusion-wise minimal separator of `G` is a minimal separator of `G`. -/
theorem IsInclMinimalSeparator.isMinimalSeparator {S : Set V}
    (h : IsInclMinimalSeparator G S) : G.IsMinimalSeparator S :=
  let ⟨a, b, hab⟩ := h.1; ⟨a, b, hab, fun _ hTS hTab ↦ h.2 hTS ⟨a, b, hTab⟩⟩

/-- For any distinct non-adjacent vertices `x` and `w`, the open neighborhood `G.neighborSet x`
separates `x` from `w`. -/
theorem isVertexSep_neighborSet_of_ne_of_not_adj {x w : V} (hne : w ≠ x) (hnadj : ¬ G.Adj x w) :
    G.IsVertexSep x w (G.neighborSet x) := by
  refine ⟨by simp, hnadj, fun p ↦ ?_⟩
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ u _ hadj _ => exact ⟨u, by simp, hadj⟩

/-- If `G.neighborSet a ⊆ S` with `a ∉ S`, `b ∉ S`, and `b ≠ a`, then `S` separates `a` and `b`. -/
theorem isVertexSep_of_neighborSet_subset {a b : V} {S : Set V}
    (hsub : G.neighborSet a ⊆ S) (ha : a ∉ S) (hb : b ∉ S) (hne : b ≠ a) :
    G.IsVertexSep a b S :=
  (isVertexSep_neighborSet_of_ne_of_not_adj hne fun hadj ↦ hb (hsub hadj)).mono hsub ha hb

/-- If there exists a vertex `w ≠ x` non-adjacent to `x`, then `G.neighborSet x` is a separator
of `G`. -/
theorem isSeparator_neighborSet_of_exists_not_adj {x : V}
    (hw : ∃ w : V, w ≠ x ∧ ¬ G.Adj x w) : IsSeparator G (G.neighborSet x) :=
  let ⟨_, hne, hnadj⟩ := hw; ⟨x, _, isVertexSep_neighborSet_of_ne_of_not_adj hne hnadj⟩

/-- An inclusion-wise minimal separator `S` cannot contain any separator `T` of strictly smaller
cardinality. -/
theorem IsInclMinimalSeparator.not_subset_of_isSeparator_of_ncard_lt {S T : Set V}
    (hS : IsInclMinimalSeparator G S) (hT : IsSeparator G T) (hlt : T.ncard < S.ncard) :
    ¬ T ⊆ S := fun hsub ↦ Nat.lt_irrefl _ (hS.2 hsub hT ▸ hlt)

/-- An inclusion-wise minimal separator `S` cannot contain the open neighborhood `G.neighborSet x`
of any vertex `x` that has a non-neighbor `w ≠ x` and satisfies
`(G.neighborSet x).ncard < S.ncard`. -/
theorem IsInclMinimalSeparator.not_neighborSet_subset_of_ncard_lt {S : Set V}
    (hS : IsInclMinimalSeparator G S) {x : V} (hw : ∃ w : V, w ≠ x ∧ ¬ G.Adj x w)
    (hlt : (G.neighborSet x).ncard < S.ncard) : ¬ G.neighborSet x ⊆ S :=
  hS.not_subset_of_isSeparator_of_ncard_lt (isSeparator_neighborSet_of_exists_not_adj hw) hlt

/-- No vertex `z` of degree at most `1` (i.e. with `(G.neighborSet z).Subsingleton`) can belong to
a minimal separator of `G`. -/
theorem IsMinimalSeparator.not_mem_of_neighborSet_subsingleton {S : Set V}
    (hS : G.IsMinimalSeparator S) {z : V} (hz : (G.neighborSet z).Subsingleton) : z ∉ S := by
  intro hzS
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ := isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hS
  obtain ⟨_, x₁, hx₁C₁, hx₁z⟩ := hC₁.2.2.2 hzS
  obtain ⟨_, x₂, hx₂C₂, hx₂z⟩ := hC₂.2.2.2 hzS
  exact Set.disjoint_left.mp hdisj hx₁C₁ (hz hx₁z.symm hx₂z.symm ▸ hx₂C₂)

/-- No vertex `z` of degree at most `1` can belong to an inclusion-wise minimal separator of `G`. -/
theorem IsInclMinimalSeparator.not_mem_of_neighborSet_subsingleton {S : Set V}
    (hS : IsInclMinimalSeparator G S) {z : V} (hz : (G.neighborSet z).Subsingleton) : z ∉ S :=
  IsMinimalSeparator.not_mem_of_neighborSet_subsingleton hS.isMinimalSeparator hz

end Separators

/-! ### 2. Footnote 1 and the Single-Vertex-Removal Characterization -/

section SingleVertexRemoval

/-- The 5-vertex path graph on `Fin 5` (`0 — 1 — 2 — 3 — 4`), illustrating that the separator
property is not closed under intermediate inclusions `S ⊂ S' ⊂ S''`. -/
def p5Graph : SimpleGraph (Fin 5) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance : DecidableRel p5Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

/-- The separator `S = {1}` (0-indexed `{2}`) of `p5Graph`. -/
def p5SepS : Set (Fin 5) := {1}

/-- The intermediate non-separator `S' = {0, 1}` (0-indexed `{1, 2}`) of `p5Graph`. -/
def p5SetS' : Set (Fin 5) := {0, 1}

/-- The larger separator `S'' = {0, 1, 3}` (0-indexed `{1, 2, 4}`) of `p5Graph`. -/
def p5SepS'' : Set (Fin 5) := {0, 1, 3}

private lemma p5Graph_reachable_zero (i : Fin 5) : p5Graph.Reachable 0 i := by
  have h01 : p5Graph.Reachable 0 1 := Adj.reachable (Or.inl rfl)
  have h12 : p5Graph.Reachable 1 2 := Adj.reachable (Or.inl rfl)
  have h23 : p5Graph.Reachable 2 3 := Adj.reachable (Or.inl rfl)
  have h34 : p5Graph.Reachable 3 4 := Adj.reachable (Or.inl rfl)
  fin_cases i
  · exact .refl 0
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact ((h01.trans h12).trans h23).trans h34

/-- The 5-vertex path graph `p5Graph` is connected. -/
theorem p5Graph_connected : p5Graph.Connected :=
  connected_of_forall_reachable 0 p5Graph_reachable_zero

/-- Proper inclusion `p5SepS ⊂ p5SetS'`. -/
theorem p5SepS_ssubset_p5SetS' : p5SepS ⊂ p5SetS' := by
  refine ⟨fun x hx ↦ Or.inr hx, fun h ↦ ?_⟩
  have h0 : (0 : Fin 5) ∈ p5SepS := h (Or.inl rfl)
  simp [p5SepS] at h0

/-- Proper inclusion `p5SetS' ⊂ p5SepS''`. -/
theorem p5SetS'_ssubset_p5SepS'' : p5SetS' ⊂ p5SepS'' := by
  refine ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
  · rcases hx with rfl | rfl <;> simp [p5SepS'']
  · have h3 : (3 : Fin 5) ∈ p5SetS' := h (by simp [p5SepS''])
    simp [p5SetS'] at h3

/-- The subset `p5SepS = {1}` is a separator of `p5Graph`. -/
theorem isSeparator_p5SepS : IsSeparator p5Graph p5SepS := by
  refine ⟨0, 2, isVertexSep_of_neighborSet_subset (fun x hx ↦ ?_)
    (by simp [p5SepS]) (by simp [p5SepS]) (by decide)⟩
  rcases hx with h | h
  · exact Fin.ext (by omega)
  · omega

/-- The intermediate subset `p5SetS' = {0, 1}` is not a separator of `p5Graph`. -/
theorem not_isSeparator_p5SetS' : ¬ IsSeparator p5Graph p5SetS' := by
  apply not_isSeparator_of_connected_induce_compl
  have h2 : (2 : Fin 5) ∈ p5SetS'ᶜ := by simp [p5SetS']
  have h3 : (3 : Fin 5) ∈ p5SetS'ᶜ := by simp [p5SetS']
  have h4 : (4 : Fin 5) ∈ p5SetS'ᶜ := by simp [p5SetS']
  have h23 : (p5Graph.induce p5SetS'ᶜ).Reachable ⟨2, h2⟩ ⟨3, h3⟩ :=
    Adj.reachable (G := p5Graph.induce p5SetS'ᶜ) (Or.inl rfl)
  have h34 : (p5Graph.induce p5SetS'ᶜ).Reachable ⟨3, h3⟩ ⟨4, h4⟩ :=
    Adj.reachable (G := p5Graph.induce p5SetS'ᶜ) (Or.inl rfl)
  refine connected_of_forall_reachable ⟨2, h2⟩ fun ⟨x, hx⟩ ↦ ?_
  fin_cases x
  · exact (hx (Or.inl rfl)).elim
  · exact (hx (Or.inr rfl)).elim
  · exact .refl _
  · exact h23
  · exact h23.trans h34

/-- The larger subset `p5SepS'' = {0, 1, 3}` is a separator of `p5Graph`. -/
theorem isSeparator_p5SepS'' : IsSeparator p5Graph p5SepS'' := by
  refine ⟨2, 4, isVertexSep_of_neighborSet_subset (fun x hx ↦ ?_)
    (by simp [p5SepS'']) (by simp [p5SepS'']) (by decide)⟩
  rcases hx with h | h
  · exact Or.inr (Or.inr (Fin.ext (by omega)))
  · exact Or.inr (Or.inl (Fin.ext (by omega)))

variable {V : Type*} {G : SimpleGraph V}

private lemma neighborSet_subset_of_isSeparator_of_not_isSeparator_insert {T : Set V} {v : V}
    (hT : IsSeparator G T) (hins : ¬ IsSeparator G (insert v T)) :
    G.neighborSet v ⊆ T := by
  obtain ⟨a, b, ha, hb, hnotReach⟩ := isSeparator_iff_exists_not_reachable.mp hT
  have hne : a ≠ b := fun h ↦ by
    subst h
    exact hnotReach (.refl _)
  have hcompl_ne : ((insert v T)ᶜ : Set V).Nonempty := by
    by_cases hav : a = v
    · exact ⟨b, fun h ↦ h.elim (fun hbv ↦ hne (hav.trans hbv.symm)) hb⟩
    · exact ⟨a, fun h ↦ h.elim hav ha⟩
  have hconn : (G.induce (insert v T)ᶜ).Connected :=
    (not_isSeparator_iff_connected_induce_compl hcompl_ne).mp hins
  intro u huv
  by_contra huT
  have huv_ne : u ≠ v := huv.ne'
  have hu_ins : u ∉ insert v T := fun h ↦ h.elim huv_ne huT
  have hreach_u : ∀ (z : V) (hz : z ∉ T), (G.induce Tᶜ).Reachable ⟨u, huT⟩ ⟨z, hz⟩ := by
    intro z hz
    by_cases hzv : z = v
    · subst hzv
      exact Adj.reachable (G := G.induce Tᶜ) huv.symm
    · have hz_ins : z ∉ insert v T := fun h ↦ h.elim hzv hz
      obtain ⟨p, hp⟩ :=
        (reachable_induce_iff (G := G)).mp (hconn.preconnected ⟨u, hu_ins⟩ ⟨z, hz_ins⟩)
      exact (reachable_induce_iff (G := G)).mpr ⟨p, fun w hw hwT ↦ hp w hw (Or.inr hwT)⟩
  exact hnotReach ((hreach_u a ha).symm.trans (hreach_u b hb))

/-- Single-vertex-removal characterization of inclusion-wise minimal separators: on a finite vertex
type, a subset `S ⊆ V` is an inclusion-wise minimal separator of `G` if and only if `S` is a
separator and `S \ {u}` is not a separator for every `u ∈ S`. -/
theorem isInclMinimalSeparator_iff_forall_sdiff_singleton [Finite V] {S : Set V} :
    IsInclMinimalSeparator G S ↔ IsSeparator G S ∧ ∀ u ∈ S, ¬ IsSeparator G (S \ {u}) := by
  refine ⟨fun h ↦ ⟨h.1, fun u hu ↦ h.not_isSeparator_of_ssubset
    (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun hEq ↦ ?_⟩)⟩, ?_⟩
  · have hu' : u ∈ S \ {u} := hEq.symm ▸ hu
    exact hu'.2 rfl
  · rintro ⟨hS, hrem⟩
    classical
    have hno_diff : ∀ D : Finset V, (D : Set V) ⊆ S → D.Nonempty →
        ¬ IsSeparator G (S \ (D : Set V)) := by
      intro D
      induction D using Finset.strongInduction with
      | H D ih =>
        intro hDS ⟨v, hvD⟩ hT
        have hvS : v ∈ S := hDS hvD
        have hinsert_eq : insert v (S \ (D : Set V)) = S \ ((D.erase v : Finset V) : Set V) := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Finset.coe_erase, not_and, not_not,
            Set.mem_singleton_iff]
          refine ⟨?_, ?_⟩
          · rintro (rfl | ⟨hxS, hxD⟩)
            · exact ⟨hvS, fun _ ↦ rfl⟩
            · exact ⟨hxS, fun h ↦ (hxD h).elim⟩
          · rintro ⟨hxS, hxD⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxS, fun h ↦ hxv (hxD h)⟩
        have hnot_ins : ¬ IsSeparator G (insert v (S \ (D : Set V))) := by
          by_cases hne : (D.erase v).Nonempty
          · rw [hinsert_eq]
            exact ih (D.erase v) (Finset.erase_ssubset hvD)
              ((Finset.coe_subset.mpr (Finset.erase_subset v D)).trans hDS) hne
          · rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hne
            rcases hne with hempty | rfl
            · exact (Finset.notMem_empty v (hempty ▸ hvD)).elim
            · exact (hrem v hvS (by simpa using hT)).elim
        have hsub_T : G.neighborSet v ⊆ S \ (D : Set V) :=
          neighborSet_subset_of_isSeparator_of_not_isSeparator_insert hT hnot_ins
        have hsub_sdiff : G.neighborSet v ⊆ S \ {v} :=
          hsub_T.trans (Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr hvD))
        obtain ⟨a, _, haS, -, -⟩ := hS
        have hav : a ≠ v := fun h ↦ haS (h ▸ hvS)
        have ha_sdiff : a ∉ S \ {v} := fun h ↦ haS h.1
        have hv_sdiff : v ∉ S \ {v} := fun h ↦ h.2 rfl
        exact hrem v hvS ⟨v, a, isVertexSep_of_neighborSet_subset hsub_sdiff hv_sdiff ha_sdiff hav⟩
    refine isInclMinimalSeparator_iff_forall_ssubset.mpr ⟨hS, fun T hTS hT ↦ ?_⟩
    let D : Finset V := (Set.toFinite (S \ T)).toFinset
    have hD_coe : (D : Set V) = S \ T := Set.Finite.coe_toFinset _
    have hDS : (D : Set V) ⊆ S := hD_coe ▸ Set.sdiff_subset
    obtain ⟨v, hvS, hvT⟩ := Set.exists_of_ssubset hTS
    have hDne : D.Nonempty := ⟨v, (Set.Finite.mem_toFinset _).mpr ⟨hvS, hvT⟩⟩
    have hST_eq : S \ (D : Set V) = T := by
      rw [hD_coe, Set.sdiff_sdiff_right_self, Set.inter_eq_right.mpr hTS.subset]
    exact hno_diff D hDS hDne (hST_eq ▸ hT)

/-- If `A` and `B` are disjoint `S`-full components of `G` whose union is `Sᶜ`, then for every
`u ∈ S`, the induced subgraph `G.induce (S \ {u})ᶜ` is connected. -/
theorem connected_induce_compl_sdiff_singleton_of_two_full_components_partition
    {S A B : Set V} (hA : G.IsFullComponentOf S A) (hB : G.IsFullComponentOf S B)
    (hunion : A ∪ B = Sᶜ) {u : V} (hu : u ∈ S) :
    (G.induce (S \ {u})ᶜ).Connected := by
  have hu_mem : u ∈ (S \ {u})ᶜ := fun h ↦ h.2 rfl
  obtain ⟨_, a₀, ha₀A, ha₀u⟩ := hA.2.2.2 hu
  obtain ⟨_, b₀, hb₀B, hb₀u⟩ := hB.2.2.2 hu
  have hA_sub : A ⊆ (S \ {u})ᶜ := fun x hx h ↦ hA.1 hx h.1
  have hB_sub : B ⊆ (S \ {u})ᶜ := fun x hx h ↦ hB.1 hx h.1
  refine connected_of_forall_reachable ⟨u, hu_mem⟩ fun ⟨x, hx⟩ ↦ ?_
  by_cases hxu : x = u
  · subst hxu
    exact .refl _
  · have hxS : x ∈ Sᶜ := fun hxS ↦ hx ⟨hxS, hxu⟩
    rw [← hunion] at hxS
    rcases hxS with hxA | hxB
    · obtain ⟨p, hp⟩ :=
        (reachable_induce_iff (G := G)).mp (hA.2.1.preconnected ⟨a₀, ha₀A⟩ ⟨x, hxA⟩)
      have h1 : (G.induce (S \ {u})ᶜ).Reachable ⟨u, hu_mem⟩ ⟨a₀, hA_sub ha₀A⟩ :=
        Adj.reachable (G := G.induce (S \ {u})ᶜ) ha₀u.symm
      have h2 : (G.induce (S \ {u})ᶜ).Reachable ⟨a₀, hA_sub ha₀A⟩ ⟨x, hx⟩ :=
        (reachable_induce_iff (G := G)).mpr ⟨p, fun w hw ↦ hA_sub (hp w hw)⟩
      exact h1.trans h2
    · obtain ⟨p, hp⟩ :=
        (reachable_induce_iff (G := G)).mp (hB.2.1.preconnected ⟨b₀, hb₀B⟩ ⟨x, hxB⟩)
      have h1 : (G.induce (S \ {u})ᶜ).Reachable ⟨u, hu_mem⟩ ⟨b₀, hB_sub hb₀B⟩ :=
        Adj.reachable (G := G.induce (S \ {u})ᶜ) hb₀u.symm
      have h2 : (G.induce (S \ {u})ᶜ).Reachable ⟨b₀, hB_sub hb₀B⟩ ⟨x, hx⟩ :=
        (reachable_induce_iff (G := G)).mpr ⟨p, fun w hw ↦ hB_sub (hp w hw)⟩
      exact h1.trans h2

/-- If `A` and `B` are disjoint `S`-full components of `G` on a finite vertex type whose union is
`Sᶜ`, then `S` is an inclusion-wise minimal separator of `G`. -/
theorem isInclMinimalSeparator_of_two_full_components_partition [Finite V]
    {S A B : Set V} (hA : G.IsFullComponentOf S A) (hB : G.IsFullComponentOf S B)
    (hdisj : Disjoint A B) (hunion : A ∪ B = Sᶜ) :
    IsInclMinimalSeparator G S := by
  have hmin : G.IsMinimalSeparator S :=
    isMinimalSeparator_iff_exists_two_isFullComponentOf.mpr ⟨A, B, hA, hB, hdisj⟩
  refine isInclMinimalSeparator_iff_forall_sdiff_singleton.mpr
    ⟨IsMinimalSeparator.isSeparator hmin, fun u hu ↦ not_isSeparator_of_connected_induce_compl
      (connected_induce_compl_sdiff_singleton_of_two_full_components_partition hA hB hunion hu)⟩

end SingleVertexRemoval

/-! ### 3. Figure 1: The Banner Graph -/

section BannerGraph

/-- The five vertices `a, b, c, d, e` of the banner graph. -/
inductive BannerVert : Type
  | a | b | c | d | e
  deriving DecidableEq

instance : Fintype BannerVert where
  elems := {.a, .b, .c, .d, .e}
  complete x := by cases x <;> decide

/-- Explicit adjacency relation of the banner graph on `{a, b, c, d, e}`. -/
def bannerAdj (u v : BannerVert) : Prop :=
  match u, v with
  | .a, .b | .b, .a => True
  | .b, .c | .c, .b => True
  | .c, .d | .d, .c => True
  | .d, .a | .a, .d => True
  | .d, .e | .e, .d => True
  | _, _ => False

instance : DecidableRel bannerAdj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [bannerAdj] <;> exact inferInstance

/-- The **banner graph** on `{a, b, c, d, e}`, consisting of the 4-cycle `a — b — c — d — a`
together with a pendant vertex `e` adjacent to `d`. -/
def bannerGraph : SimpleGraph BannerVert where
  Adj := bannerAdj
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

instance : DecidableRel bannerGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (bannerAdj u v))

/-- The banner graph is connected. -/
theorem bannerGraph_connected : bannerGraph.Connected := by
  have hab : bannerGraph.Reachable .a .b := Adj.reachable (G := bannerGraph) trivial
  have hbc : bannerGraph.Reachable .b .c := Adj.reachable (G := bannerGraph) trivial
  have had : bannerGraph.Reachable .a .d := Adj.reachable (G := bannerGraph) trivial
  have hde : bannerGraph.Reachable .d .e := Adj.reachable (G := bannerGraph) trivial
  refine connected_of_forall_reachable BannerVert.a fun v ↦ ?_
  cases v
  · exact .refl BannerVert.a
  · exact hab
  · exact hab.trans hbc
  · exact had
  · exact had.trans hde

private lemma isMinVertexSep_of_isVertexSep_of_forall_adj {V : Type*} {G : SimpleGraph V}
    {a b : V} {S : Set V} (hsep : G.IsVertexSep a b S)
    (hadj : ∀ u ∈ S, G.Adj a u ∧ G.Adj u b) : G.IsMinVertexSep a b S := by
  refine ⟨hsep, fun T hTS hT ↦ Set.Subset.antisymm hTS fun u huS ↦ ?_⟩
  obtain ⟨hau, hub⟩ := hadj u huS
  obtain ⟨w, hw, hwT⟩ := hT.2.2 (.cons hau (.cons hub .nil))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hT.1 hwT).elim
  · exact hwT
  · exact (hT.2.1 hwT).elim

/-- In the banner graph, `{b, d}` is a minimal `a`–`c` vertex separator. -/
theorem bannerGraph_isMinVertexSep_bd :
    bannerGraph.IsMinVertexSep .a .c {.b, .d} := by
  refine isMinVertexSep_of_isVertexSep_of_forall_adj ?_ ?_
  · refine isVertexSep_of_neighborSet_subset (fun x hx ↦ ?_)
      (by simp) (by simp) (by decide)
    cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim hx
  · rintro u (rfl | rfl) <;> exact ⟨trivial, trivial⟩

/-- In the banner graph, `{b, d}` is a minimal separator. -/
theorem bannerGraph_isMinimalSeparator_bd :
    bannerGraph.IsMinimalSeparator {.b, .d} :=
  ⟨.a, .c, bannerGraph_isMinVertexSep_bd⟩

/-- In the banner graph, `{d}` is an inclusion-wise minimal separator (separating `e` from `a`). -/
theorem bannerGraph_isInclMinimalSeparator_d :
    IsInclMinimalSeparator bannerGraph {.d} := by
  refine IsSeparator.isInclMinimalSeparator_singleton bannerGraph_connected ⟨.e, .a, ?_⟩
  refine isVertexSep_of_neighborSet_subset (fun x hx ↦ ?_) (by simp) (by simp) (by decide)
  cases x <;> first | rfl | exact False.elim hx

/-- In the banner graph, `{b, d}` is not an inclusion-wise minimal separator because it properly
contains the separator `{d}`. -/
theorem bannerGraph_not_isInclMinimalSeparator_bd :
    ¬ IsInclMinimalSeparator bannerGraph {.b, .d} := by
  intro h
  have hEq : ({.d} : Set BannerVert) = {.b, .d} :=
    h.2 (fun _ hx ↦ Or.inr hx) bannerGraph_isInclMinimalSeparator_d.isSeparator
  have hb : BannerVert.b ∈ ({.d} : Set BannerVert) := hEq.symm ▸ Or.inl rfl
  simp at hb

/-- The converse of `IsInclMinimalSeparator.isMinimalSeparator` fails: there exist a simple graph
and a minimal separator that is not an inclusion-wise minimal separator. -/
theorem exists_isMinimalSeparator_not_isInclMinimalSeparator :
    ∃ (G : SimpleGraph BannerVert) (S : Set BannerVert),
      G.IsMinimalSeparator S ∧ ¬ IsInclMinimalSeparator G S :=
  ⟨bannerGraph, {.b, .d}, bannerGraph_isMinimalSeparator_bd,
    bannerGraph_not_isInclMinimalSeparator_bd⟩

end BannerGraph

/-! ### 4. Figure 2: The Melon Graph and Exponentially Many Inclusion-wise Minimal Separators -/

section MelonGraph

/-- The vertex type `Bool ⊕ (Fin n × Fin 3)` of the `n`-branch melon graph on `3n + 2` vertices:
`.inl false` represents `a`, `.inl true` represents `b`, and `.inr (i, 0)`, `.inr (i, 1)`,
`.inr (i, 2)` represent `u_i, v_i, w_i` on the `i`-th path. -/
abbrev MelonVert (n : ℕ) : Type := Bool ⊕ (Fin n × Fin 3)

/-- Explicit adjacency relation of the `n`-branch melon graph. -/
def melonAdj {n : ℕ} (x y : MelonVert n) : Prop :=
  match x, y with
  | .inl false, .inr (_, r) => r = 0
  | .inr (_, r), .inl false => r = 0
  | .inl true, .inr (_, r) => r = 2
  | .inr (_, r), .inl true => r = 2
  | .inr (i, r), .inr (j, s) => i = j ∧ (r.1 + 1 = s.1 ∨ s.1 + 1 = r.1)
  | .inl _, .inl _ => False

instance (n : ℕ) : DecidableRel (@melonAdj n) := fun x y ↦ by
  rcases x with (_ | _) | ⟨i, r⟩ <;> rcases y with (_ | _) | ⟨j, s⟩ <;>
    dsimp [melonAdj] <;> exact inferInstance

/-- The `n`-branch **melon graph** on `3n + 2` vertices, formed by `n` induced 3-vertex paths
`u_i — v_i — w_i` with `a` adjacent to every `u_i` and `b` adjacent to every `w_i`. -/
def melonGraph (n : ℕ) : SimpleGraph (MelonVert n) where
  Adj := melonAdj
  symm := ⟨fun x y h ↦ by
    rcases x with (_ | _) | ⟨i, r⟩ <;> rcases y with (_ | _) | ⟨j, s⟩ <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro ((_ | _) | ⟨i, r⟩) h
    · exact h
    · exact h
    · change i = i ∧ (r.1 + 1 = r.1 ∨ r.1 + 1 = r.1) at h; omega⟩

instance (n : ℕ) : DecidableRel (melonGraph n).Adj := fun x y ↦
  inferInstanceAs (Decidable (melonAdj x y))

/-- The `n`-branch melon graph has `3n + 2` vertices. -/
theorem card_melonVert (n : ℕ) : Fintype.card (MelonVert n) = 3 * n + 2 := by
  simp [MelonVert]; omega

private lemma melonGraph_reachable_inl_false {n : ℕ} (i : Fin n) (r : Fin 3) :
    (melonGraph n).Reachable (.inl false) (.inr (i, r)) := by
  have h0 : (melonGraph n).Reachable (.inl false) (.inr (i, 0)) :=
    Adj.reachable (G := melonGraph n) rfl
  have h01 : (melonGraph n).Reachable (.inr (i, 0)) (.inr (i, 1)) :=
    Adj.reachable (G := melonGraph n) ⟨rfl, Or.inl rfl⟩
  have h12 : (melonGraph n).Reachable (.inr (i, 1)) (.inr (i, 2)) :=
    Adj.reachable (G := melonGraph n) ⟨rfl, Or.inl rfl⟩
  fin_cases r <;> first | exact h0 | exact h0.trans h01 | exact (h0.trans h01).trans h12

/-- For `n > 0`, the `n`-branch melon graph `melonGraph n` is connected. -/
theorem melonGraph_connected {n : ℕ} (hn : 0 < n) : (melonGraph n).Connected := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine connected_of_forall_reachable (.inl false) ?_
  rintro ((_ | _) | ⟨i, r⟩)
  · exact .refl _
  · exact (melonGraph_reachable_inl_false i₀ 2).trans (Adj.reachable (G := melonGraph n) rfl)
  · exact melonGraph_reachable_inl_false i r

/-- The transversely chosen vertex subset `S_x = {x_1, …, x_n}` of `melonGraph n` associated to a
choice `x : Fin n → Fin 3` selecting one vertex `Sum.inr (i, x i)` from each 3-vertex branch. -/
def melonSep {n : ℕ} (x : Fin n → Fin 3) : Set (MelonVert n) :=
  Set.range (fun i : Fin n ↦ Sum.inr (i, x i))

/-- The finite set version of `melonSep x`. -/
def melonSepFinset {n : ℕ} (x : Fin n → Fin 3) : Finset (MelonVert n) :=
  Finset.univ.image (fun i : Fin n ↦ Sum.inr (i, x i))

@[simp]
theorem coe_melonSepFinset {n : ℕ} (x : Fin n → Fin 3) :
    (melonSepFinset x : Set (MelonVert n)) = melonSep x := by
  simp [melonSepFinset, melonSep]

@[simp]
theorem inl_not_mem_melonSep {n : ℕ} (x : Fin n → Fin 3) (b : Bool) :
    Sum.inl b ∉ melonSep x := by rintro ⟨i, ⟨⟩⟩

@[simp]
theorem inr_mem_melonSep_iff {n : ℕ} (x : Fin n → Fin 3) (i : Fin n) (r : Fin 3) :
    Sum.inr (i, r) ∈ melonSep x ↔ r = x i := by
  simp only [melonSep, Set.mem_range, Sum.inr.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨j, hj, hr⟩ ↦ hj ▸ hr.symm, fun hr ↦ ⟨i, rfl, hr.symm⟩⟩

/-- Distinct branch choice functions `x : Fin n → Fin 3` yield distinct subsets `melonSep x`. -/
theorem melonSep_injective (n : ℕ) : Function.Injective (@melonSep n) := by
  intro x y hxy
  funext i
  have hmem : (Sum.inr (i, x i) : MelonVert n) ∈ melonSep y :=
    hxy ▸ (inr_mem_melonSep_iff x i (x i)).mpr rfl
  exact (inr_mem_melonSep_iff y i (x i)).mp hmem

/-- Distinct branch choice functions `x : Fin n → Fin 3` yield distinct finite sets
`melonSepFinset x`. -/
theorem melonSepFinset_injective (n : ℕ) : Function.Injective (@melonSepFinset n) := fun x y hxy ↦
  melonSep_injective n (by simpa using Finset.coe_inj.mpr hxy)

/-- Every separator `melonSep x` in `melonGraph n` has cardinality `n`. -/
theorem ncard_melonSep {n : ℕ} (x : Fin n → Fin 3) : (melonSep x).ncard = n := by
  have hinj : Function.Injective (fun i : Fin n ↦ (Sum.inr (i, x i) : MelonVert n)) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1
  rw [melonSep, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private def melonCompA {n : ℕ} (x : Fin n → Fin 3) : Set (MelonVert n) :=
  {v | match v with | .inl false => True | .inl true => False | .inr (i, r) => r < x i}

private def melonCompB {n : ℕ} (x : Fin n → Fin 3) : Set (MelonVert n) :=
  {v | match v with | .inl false => False | .inl true => True | .inr (i, r) => x i < r}

private lemma melonCompA_subset_compl {n : ℕ} (x : Fin n → Fin 3) :
    melonCompA x ⊆ (melonSep x)ᶜ := by
  rintro ((_ | _) | ⟨i, r⟩) h
  · exact inl_not_mem_melonSep x false
  · exact False.elim h
  · rw [Set.mem_compl_iff, inr_mem_melonSep_iff]; exact ne_of_lt h

private lemma melonCompB_subset_compl {n : ℕ} (x : Fin n → Fin 3) :
    melonCompB x ⊆ (melonSep x)ᶜ := by
  rintro ((_ | _) | ⟨i, r⟩) h
  · exact False.elim h
  · exact inl_not_mem_melonSep x true
  · rw [Set.mem_compl_iff, inr_mem_melonSep_iff]; exact ne_of_gt h

private lemma disjoint_melonCompA_melonCompB {n : ℕ} (x : Fin n → Fin 3) :
    Disjoint (melonCompA x) (melonCompB x) := by
  rw [Set.disjoint_left]
  rintro ((_ | _) | ⟨i, r⟩) hA hB
  · exact hB
  · exact hA
  · exact Nat.lt_asymm hA hB

private lemma melonCompA_union_melonCompB {n : ℕ} (x : Fin n → Fin 3) :
    melonCompA x ∪ melonCompB x = (melonSep x)ᶜ := by
  ext v
  rcases v with (_ | _) | ⟨i, r⟩
  · exact ⟨fun _ ↦ inl_not_mem_melonSep x false, fun _ ↦ Or.inl trivial⟩
  · exact ⟨fun _ ↦ inl_not_mem_melonSep x true, fun _ ↦ Or.inr trivial⟩
  · simp only [Set.mem_union, Set.mem_compl_iff, inr_mem_melonSep_iff, melonCompA, melonCompB,
      Set.mem_ofPred_eq]
    exact ne_iff_lt_or_gt.symm

private lemma isAntiCompleteBetween_melonCompA_melonCompB {n : ℕ} (x : Fin n → Fin 3) :
    (melonGraph n).IsAntiCompleteBetween (melonCompA x) (melonCompB x) := by
  rintro ((_ | _) | ⟨i, r⟩) hA ((_ | _) | ⟨j, s⟩) hB hadj
  · exact hadj
  · exact hadj
  · change s = 0 at hadj; change x j < s at hB; subst hadj; exact Nat.not_lt_zero _ hB
  · exact hA
  · exact hA
  · exact hA
  · exact hB
  · change r = 2 at hadj; change r < x i at hA; have := (x i).isLt; subst hadj; omega
  · change i = j ∧ (r.1 + 1 = s.1 ∨ s.1 + 1 = r.1) at hadj
    rcases hadj with ⟨rfl, hstep⟩
    change r < x i at hA; change x i < s at hB; omega

private lemma connected_induce_melonCompA {n : ℕ} (x : Fin n → Fin 3) :
    ((melonGraph n).induce (melonCompA x)).Connected := by
  have ha : Sum.inl false ∈ melonCompA x := trivial
  refine connected_of_forall_reachable ⟨.inl false, ha⟩ ?_
  rintro ⟨(_ | _) | ⟨i, r⟩, hv⟩
  · exact .refl _
  · exact False.elim hv
  · change r < x i at hv
    have h0_mem : Sum.inr (i, 0) ∈ melonCompA x := Nat.zero_lt_of_lt hv
    have hreach0 : ((melonGraph n).induce (melonCompA x)).Reachable
        ⟨.inl false, ha⟩ ⟨.inr (i, 0), h0_mem⟩ :=
      Adj.reachable (G := (melonGraph n).induce (melonCompA x)) rfl
    fin_cases r
    · exact hreach0
    · exact hreach0.trans
        (Adj.reachable (G := (melonGraph n).induce (melonCompA x)) ⟨rfl, Or.inl rfl⟩)
    · have : ¬ (2 : Fin 3) < x i := by have := (x i).isLt; omega
      exact (this hv).elim

private lemma connected_induce_melonCompB {n : ℕ} (x : Fin n → Fin 3) :
    ((melonGraph n).induce (melonCompB x)).Connected := by
  have hb : Sum.inl true ∈ melonCompB x := trivial
  refine connected_of_forall_reachable ⟨.inl true, hb⟩ ?_
  rintro ⟨(_ | _) | ⟨i, r⟩, hv⟩
  · exact False.elim hv
  · exact .refl _
  · change x i < r at hv
    have h2_mem : Sum.inr (i, 2) ∈ melonCompB x := Fin.lt_def.mpr (by have := r.isLt; omega)
    have hreach2 : ((melonGraph n).induce (melonCompB x)).Reachable
        ⟨.inl true, hb⟩ ⟨.inr (i, 2), h2_mem⟩ :=
      Adj.reachable (G := (melonGraph n).induce (melonCompB x)) rfl
    fin_cases r
    · exact (Nat.not_lt_zero _ hv).elim
    · exact hreach2.trans
        (Adj.reachable (G := (melonGraph n).induce (melonCompB x)) ⟨rfl, Or.inr rfl⟩)
    · exact hreach2

private lemma isFullComponentOf_melonCompA {n : ℕ} (x : Fin n → Fin 3) :
    (melonGraph n).IsFullComponentOf (melonSep x) (melonCompA x) := by
  refine ⟨melonCompA_subset_compl x, connected_induce_melonCompA x, fun u hu v hv ↦ ?_, ?_⟩
  · have hv_union : v ∈ melonCompA x ∪ melonCompB x := melonCompA_union_melonCompB x ▸ hv.1
    exact isAntiCompleteBetween_melonCompA_melonCompB x hu (hv_union.resolve_left hv.2)
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun h ↦ melonCompA_subset_compl x h ⟨i, rfl⟩, ?_⟩
    rcases hxi : x i with ⟨_ | _ | _ | k, hk⟩
    · exact ⟨.inl false, trivial, hxi⟩
    · refine ⟨.inr (i, 0), ?_, ⟨rfl, Or.inl (by simp [hxi])⟩⟩
      change (0 : Fin 3) < x i; simp [hxi]
    · refine ⟨.inr (i, 1), ?_, ⟨rfl, Or.inl (by simp [hxi])⟩⟩
      change (1 : Fin 3) < x i; simp [hxi]
    · omega

private lemma isFullComponentOf_melonCompB {n : ℕ} (x : Fin n → Fin 3) :
    (melonGraph n).IsFullComponentOf (melonSep x) (melonCompB x) := by
  refine ⟨melonCompB_subset_compl x, connected_induce_melonCompB x, fun u hu v hv hadj ↦ ?_, ?_⟩
  · have hv_union : v ∈ melonCompA x ∪ melonCompB x := melonCompA_union_melonCompB x ▸ hv.1
    exact isAntiCompleteBetween_melonCompA_melonCompB x (hv_union.resolve_right hv.2) hu hadj.symm
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun h ↦ melonCompB_subset_compl x h ⟨i, rfl⟩, ?_⟩
    rcases hxi : x i with ⟨_ | _ | _ | k, hk⟩
    · refine ⟨.inr (i, 1), ?_, ⟨rfl, Or.inr (by simp [hxi])⟩⟩
      change x i < (1 : Fin 3); simp [hxi]
    · refine ⟨.inr (i, 2), ?_, ⟨rfl, Or.inr (by simp [hxi])⟩⟩
      change x i < (2 : Fin 3); simp [hxi]
    · exact ⟨.inl true, trivial, hxi⟩
    · omega

/-- For every choice function `x : Fin n → Fin 3`, `melonSep x` is a minimal `a`–`b` vertex
separator in `melonGraph n`. -/
theorem isMinVertexSep_melonSep {n : ℕ} (x : Fin n → Fin 3) :
    (melonGraph n).IsMinVertexSep (.inl false) (.inl true) (melonSep x) :=
  isMinVertexSep_iff_exists_isFullComponentOf.mpr
    ⟨melonCompA x, melonCompB x, isFullComponentOf_melonCompA x, isFullComponentOf_melonCompB x,
      disjoint_melonCompA_melonCompB x, trivial, trivial⟩

/-- For every choice function `x : Fin n → Fin 3`, `melonSep x` is an inclusion-wise minimal
separator of `melonGraph n`. -/
theorem isInclMinimalSeparator_melonSep {n : ℕ} (x : Fin n → Fin 3) :
    IsInclMinimalSeparator (melonGraph n) (melonSep x) :=
  isInclMinimalSeparator_of_two_full_components_partition
    (isFullComponentOf_melonCompA x) (isFullComponentOf_melonCompB x)
    (disjoint_melonCompA_melonCompB x) (melonCompA_union_melonCompB x)

/-- The finite set of all inclusion-wise minimal separators of a simple graph `G` on a finite
vertex type `V`. -/
noncomputable def inclMinimalSeparatorsFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  have := Classical.decPred fun S : Finset V ↦ IsInclMinimalSeparator G (S : Set V)
  Finset.univ.filter fun S : Finset V ↦ IsInclMinimalSeparator G (S : Set V)

@[simp]
theorem mem_inclMinimalSeparatorsFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} :
    S ∈ inclMinimalSeparatorsFinset G ↔ IsInclMinimalSeparator G (S : Set V) := by
  simp [inclMinimalSeparatorsFinset]

/-- The finite set of all minimal separators of a simple graph `G` on a finite vertex type `V`. -/
noncomputable def minimalSeparatorsFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  have := Classical.decPred fun S : Finset V ↦ G.IsMinimalSeparator (S : Set V)
  Finset.univ.filter fun S : Finset V ↦ G.IsMinimalSeparator (S : Set V)

@[simp]
theorem mem_minimalSeparatorsFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} :
    S ∈ minimalSeparatorsFinset G ↔ G.IsMinimalSeparator (S : Set V) := by
  simp [minimalSeparatorsFinset]

/-- The set of inclusion-wise minimal separators of `G` is contained in the set of minimal
separators of `G`. -/
theorem inclMinimalSeparatorsFinset_subset_minimalSeparatorsFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    inclMinimalSeparatorsFinset G ⊆ minimalSeparatorsFinset G := fun _ hS ↦
  mem_minimalSeparatorsFinset_iff.mpr
    (mem_inclMinimalSeparatorsFinset_iff.mp hS).isMinimalSeparator

/-- The `n`-branch melon graph `melonGraph n` on `3n + 2` vertices has at least `3^n`
inclusion-wise minimal separators. -/
theorem three_pow_le_card_inclMinimalSeparators_melonGraph (n : ℕ) :
    3 ^ n ≤ (inclMinimalSeparatorsFinset (melonGraph n)).card := by
  classical
  have hsub : Finset.univ.image (@melonSepFinset n) ⊆
      inclMinimalSeparatorsFinset (melonGraph n) := by
    rintro S hS
    rcases Finset.mem_image.mp hS with ⟨x, -, rfl⟩
    rw [mem_inclMinimalSeparatorsFinset_iff, coe_melonSepFinset]
    exact isInclMinimalSeparator_melonSep x
  calc
    3 ^ n = Fintype.card (Fin n → Fin 3) := by simp
    _ = (Finset.univ.image (@melonSepFinset n)).card := by
      rw [Finset.card_image_of_injective _ (melonSepFinset_injective n), Finset.card_univ]
    _ ≤ (inclMinimalSeparatorsFinset (melonGraph n)).card := Finset.card_le_card hsub

/-- The `n`-branch melon graph `melonGraph n` has at least `3^n` minimal separators. -/
theorem three_pow_le_card_minimalSeparators_melonGraph (n : ℕ) :
    3 ^ n ≤ (minimalSeparatorsFinset (melonGraph n)).card :=
  (three_pow_le_card_inclMinimalSeparators_melonGraph n).trans
    (Finset.card_le_card (inclMinimalSeparatorsFinset_subset_minimalSeparatorsFinset _))

end MelonGraph

/-! ### 5. Pendant-Extended Graphs and the Exponential Gap -/

section PendantExtend

variable {V : Type*} {G : SimpleGraph V}

/-- Explicit adjacency relation of the pendant extension of `G`. -/
def pendantExtendAdj (G : SimpleGraph V) (x y : V ⊕ V) : Prop :=
  match x, y with
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr v => u = v
  | .inr u, .inl v => u = v
  | .inr _, .inr _ => False

/-- The **pendant extension** of a simple graph `G` on `V`, obtained on `V ⊕ V` by adjoining to
each original vertex `Sum.inl v` a dedicated pendant neighbor `Sum.inr v`. -/
def pendantExtend (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj := pendantExtendAdj G
  symm := ⟨fun x y h ↦ by
    rcases x with u | u <;> rcases y with v | v
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.loopless.irrefl u h
    · exact h⟩

/-- The canonical induced embedding `v ↦ Sum.inl v` of `G` into `pendantExtend G`. -/
abbrev inlEmbedding (G : SimpleGraph V) : G ↪g pendantExtend G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- If `G` is connected, then its pendant extension `pendantExtend G` is connected. -/
theorem pendantExtend_connected (hG : G.Connected) : (pendantExtend G).Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  refine connected_of_forall_reachable (.inl v₀) ?_
  rintro (v | v)
  · exact (hG.preconnected v₀ v).map (inlEmbedding G).toHom
  · exact ((hG.preconnected v₀ v).map (inlEmbedding G).toHom).trans
      (Adj.reachable (G := pendantExtend G) rfl)

/-- In the pendant extension of a connected simple graph on at least two vertices, every singleton
`{Sum.inl v}` is an inclusion-wise minimal separator (separating `Sum.inr v` from the rest of the
graph). -/
theorem isInclMinimalSeparator_pendantExtend_singleton (hG : G.Connected) [Nontrivial V]
    (v : V) : IsInclMinimalSeparator (pendantExtend G) {Sum.inl v} := by
  obtain ⟨w, hwv⟩ := exists_ne v
  refine IsSeparator.isInclMinimalSeparator_singleton (pendantExtend_connected hG)
    ⟨.inr v, .inl w, ?_⟩
  refine isVertexSep_of_neighborSet_subset ?_ (by simp) (by simp [hwv]) Sum.inl_ne_inr
  rintro (u | u) hadj
  · change v = u at hadj
    exact Set.mem_singleton_iff.mpr (congrArg Sum.inl hadj.symm)
  · exact False.elim hadj

/-- Every separator of `pendantExtend G` for a connected graph `G` contains at least one original
vertex `Sum.inl v`. -/
theorem IsSeparator.exists_inl_mem_of_pendantExtend (hG : G.Connected) {S : Set (V ⊕ V)}
    (hS : IsSeparator (pendantExtend G) S) : ∃ v : V, Sum.inl v ∈ S := by
  by_contra! hno
  obtain ⟨v₀⟩ := hG.nonempty
  refine not_isSeparator_of_connected_induce_compl ?_ hS
  refine connected_of_forall_reachable ⟨.inl v₀, hno v₀⟩ ?_
  rintro ⟨v | v, hvS⟩
  · obtain ⟨p⟩ := hG.preconnected v₀ v
    exact (reachable_induce_iff (G := pendantExtend G)).mpr
      ⟨p.map (inlEmbedding G).toHom, fun w hw ↦ by
        rw [Walk.support_map, List.mem_map] at hw
        obtain ⟨u, -, rfl⟩ := hw
        exact hno u⟩
  · obtain ⟨p⟩ := hG.preconnected v₀ v
    have h1 : ((pendantExtend G).induce Sᶜ).Reachable ⟨.inl v₀, hno v₀⟩ ⟨.inl v, hno v⟩ :=
      (reachable_induce_iff (G := pendantExtend G)).mpr ⟨p.map (inlEmbedding G).toHom, fun w hw ↦ by
        rw [Walk.support_map, List.mem_map] at hw
        obtain ⟨u, -, rfl⟩ := hw
        exact hno u⟩
    exact h1.trans (Adj.reachable (G := (pendantExtend G).induce Sᶜ) rfl)

/-- For a connected simple graph `G` on at least two vertices, the inclusion-wise minimal
separators of `pendantExtend G` are precisely the singletons `{Sum.inl v}` for `v : V`. -/
theorem isInclMinimalSeparator_pendantExtend_iff (hG : G.Connected) [Nontrivial V]
    {S : Set (V ⊕ V)} :
    IsInclMinimalSeparator (pendantExtend G) S ↔ ∃ v : V, S = {Sum.inl v} := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨v, hvS⟩ := hS.isSeparator.exists_inl_mem_of_pendantExtend hG
    exact ⟨v, (hS.2 (Set.singleton_subset_iff.mpr hvS)
      (isInclMinimalSeparator_pendantExtend_singleton hG v).isSeparator).symm⟩
  · rintro ⟨v, rfl⟩
    exact isInclMinimalSeparator_pendantExtend_singleton hG v

/-- On a finite vertex type `V` with at least two vertices, the pendant extension of any connected
graph `G` has exactly `|V|` inclusion-wise minimal separators. -/
theorem card_inclMinimalSeparators_pendantExtend [Fintype V] (hG : G.Connected) [Nontrivial V] :
    (inclMinimalSeparatorsFinset (pendantExtend G)).card = Fintype.card V := by
  classical
  let f : V → Finset (V ⊕ V) := fun v ↦ {Sum.inl v}
  have hfinj : Function.Injective f := fun u v h ↦
    Sum.inl_injective (Finset.singleton_injective h)
  have heq : inclMinimalSeparatorsFinset (pendantExtend G) = Finset.univ.image f := by
    ext S
    simp only [mem_inclMinimalSeparatorsFinset_iff, isInclMinimalSeparator_pendantExtend_iff hG,
      Finset.mem_image, Finset.mem_univ, true_and, f]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, ?_⟩⟩
    · rw [← Finset.coe_inj, Finset.coe_singleton]
      exact hv.symm
    · rw [← hv, Finset.coe_singleton]
  rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ]

private abbrev unPendant : V ⊕ V → V
  | .inl v => v
  | .inr v => v

private lemma exists_walk_of_pendantExtend_walk {z₁ z₂ : V ⊕ V}
    (p : (pendantExtend G).Walk z₁ z₂) :
    ∀ {y : V}, z₂ = .inl y →
      ∃ q : G.Walk (unPendant z₁) y, ∀ w ∈ q.support, Sum.inl w ∈ p.support := by
  induction p with
  | nil =>
    rintro y rfl
    refine ⟨.nil, fun w hw ↦ ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    simp
  | @cons a b c hadj p ih =>
    intro y hc
    obtain ⟨q, hq⟩ := ih hc
    rcases a with u | u <;> rcases b with v | v
    · refine ⟨.cons hadj q, fun w hw ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hq w hw')
    · change u = v at hadj
      subst hadj
      exact ⟨q, fun w hw ↦ List.mem_cons_of_mem _ (hq w hw)⟩
    · change u = v at hadj
      subst hadj
      exact ⟨q, fun w hw ↦ List.mem_cons_of_mem _ (hq w hw)⟩
    · exact False.elim hadj

private lemma isVertexSep_pendantExtend_inl_iff {a b : V} {T : Set (V ⊕ V)} :
    (pendantExtend G).IsVertexSep (.inl a) (.inl b) T ↔
      G.IsVertexSep a b (Sum.inl ⁻¹' T) := by
  refine ⟨fun ⟨ha, hb, hsep⟩ ↦ ⟨ha, hb, fun p ↦ ?_⟩,
    fun ⟨ha, hb, hsep⟩ ↦ ⟨ha, hb, fun p ↦ ?_⟩⟩
  · obtain ⟨w, hw, hwT⟩ := hsep (p.map (inlEmbedding G).toHom)
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u, hu, hwT⟩
  · obtain ⟨q, hq⟩ := exists_walk_of_pendantExtend_walk p rfl
    obtain ⟨w, hw, hwT⟩ := hsep q
    exact ⟨.inl w, hq w hw, hwT⟩

/-- Every minimal `a`–`b` vertex separator `S` of `G` embeds via `Sum.inl` as a minimal
`(Sum.inl a)`–`(Sum.inl b)` vertex separator of `pendantExtend G`. -/
theorem IsMinVertexSep.inl_image_pendantExtend {a b : V} {S : Set V}
    (hS : G.IsMinVertexSep a b S) :
    (pendantExtend G).IsMinVertexSep (.inl a) (.inl b) (Sum.inl '' S) := by
  have hpre : (Sum.inl : V → V ⊕ V) ⁻¹' ((Sum.inl : V → V ⊕ V) '' S) = S :=
    Set.preimage_image_eq S Sum.inl_injective
  refine ⟨isVertexSep_pendantExtend_inl_iff.mpr (hpre.symm ▸ hS.1),
    fun T hTS hTsep ↦ Set.Subset.antisymm hTS ?_⟩
  have hpre_sub : (Sum.inl : V → V ⊕ V) ⁻¹' T ⊆ S :=
    hpre ▸ Set.preimage_mono hTS
  have hEq : (Sum.inl : V → V ⊕ V) ⁻¹' T = S :=
    hS.2 hpre_sub (isVertexSep_pendantExtend_inl_iff.mp hTsep)
  rintro _ ⟨v, hvS, rfl⟩
  rw [← hEq] at hvS
  exact hvS

/-- Every minimal separator `S` of `G` embeds via `Sum.inl` as a minimal separator of
`pendantExtend G`. -/
theorem IsMinimalSeparator.inl_image_pendantExtend {S : Set V}
    (hS : G.IsMinimalSeparator S) :
    (pendantExtend G).IsMinimalSeparator (Sum.inl '' S) :=
  let ⟨a, b, hab⟩ := hS
  ⟨.inl a, .inl b, IsMinVertexSep.inl_image_pendantExtend hab⟩

/-- Adding pendant neighbors to every vertex of `G` does not decrease the number of minimal
separators. -/
theorem card_minimalSeparators_le_pendantExtend [Fintype V] (G : SimpleGraph V) :
    (minimalSeparatorsFinset G).card ≤ (minimalSeparatorsFinset (pendantExtend G)).card := by
  classical
  let f : Finset V → Finset (V ⊕ V) := fun S ↦ S.image Sum.inl
  have hfinj : Function.Injective f := fun S₁ S₂ h ↦
    Finset.image_injective Sum.inl_injective h
  have hsub : (minimalSeparatorsFinset G).image f ⊆ minimalSeparatorsFinset (pendantExtend G) := by
    rintro T hT
    rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    rw [mem_minimalSeparatorsFinset_iff] at hS ⊢
    simpa [f] using IsMinimalSeparator.inl_image_pendantExtend hS
  calc
    (minimalSeparatorsFinset G).card = ((minimalSeparatorsFinset G).image f).card :=
      (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ (minimalSeparatorsFinset (pendantExtend G)).card := Finset.card_le_card hsub

/-- Exponential gap between minimal separators and inclusion-wise minimal separators: for `n > 0`,
the pendant extension of the `n`-branch melon graph `melonGraph n` (a connected graph on `6n + 4`
vertices) has only `3n + 2` inclusion-wise minimal separators, while possessing at least `3^n`
minimal separators. -/
theorem melonGraph_pendantExtend_exponential_gap {n : ℕ} (hn : 0 < n) :
    (inclMinimalSeparatorsFinset (pendantExtend (melonGraph n))).card = 3 * n + 2 ∧
      3 ^ n ≤ (minimalSeparatorsFinset (pendantExtend (melonGraph n))).card := by
  have : Nontrivial (MelonVert n) :=
    ⟨⟨.inl false, .inl true, fun h ↦ Bool.noConfusion (Sum.inl.inj h)⟩⟩
  refine ⟨?_, (three_pow_le_card_minimalSeparators_melonGraph n).trans
    (card_minimalSeparators_le_pendantExtend (melonGraph n))⟩
  rw [card_inclMinimalSeparators_pendantExtend (melonGraph_connected hn), card_melonVert]

end PendantExtend

end Papers.arxiv_2308_15444
