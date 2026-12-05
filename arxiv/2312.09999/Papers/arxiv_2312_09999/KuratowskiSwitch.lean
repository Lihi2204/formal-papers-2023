module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2312_09999.Prelim

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Kuratowski Planarity and Two-Cut Switching for $(0 \bmod 4)$-Cycle-Free Graphs

Proves that every simple graph containing no cycle of length divisible by $4$ is Kuratowski-planar
(`\label{LePlanar}` via edge-$2$-coloring claims `\label{ClColoredK5}` and `\label{ClColoredK33}`),
and develops two-cut switching (`\label{LeSwitching}`, `twoCutSwitch`) preserving edge counts,
vertex degrees outside $\{x, y\}$, cycle lengths, and the $(0 \bmod 4)$-cycle property.

## Main declarations

* `exists_monochromatic_cycle_K5`, `exists_monochromatic_or_bicolored_cycle_K33`: edge-$2$-coloring
  claims on $K_5$ and $K_{3,3}$.
* `hasCycleDivFour_of_isTopologicalMinor_completeGraph_fin5`,
  `hasCycleDivFour_of_isTopologicalMinor_completeBipartiteGraph_fin3`,
  `isKuratowskiPlanar_of_not_hasCycleDivFour`: topological $K_5$ and $K_{3,3}$ minors yield a
  $(0 \bmod 4)$-cycle, so $(0 \bmod 4)$-cycle-free graphs are Kuratowski-planar.
* `twoCutSwitch` (`_def`, `_adj`, `twoCutSwitch_twoCutSwitch`, `card_edgeFinset_twoCutSwitch`,
  `degree_twoCutSwitch_of_mem`, `degree_twoCutSwitch_of_notMem`,
  `exists_isCycle_length_eq_twoCutSwitch`, `hasCycleDivFour_twoCutSwitch_iff`).

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), `\label{ClColoredK5}` (lines 146–152),
  `\label{ClColoredK33}` (lines 165–171), `\label{LePlanar}` (lines 138–181):
  `exists_monochromatic_cycle_K5`, `exists_monochromatic_or_bicolored_cycle_K33`,
  `hasCycleDivFour_of_isTopologicalMinor_completeGraph_fin5`,
  `hasCycleDivFour_of_isTopologicalMinor_completeBipartiteGraph_fin3`,
  `isKuratowskiPlanar_of_not_hasCycleDivFour`.
* `arXiv:2312.09999v1` (`main.tex`), `\label{LeSwitching}` (lines 325–334): `twoCutSwitch`,
  `twoCutSwitch_twoCutSwitch`, `card_edgeFinset_twoCutSwitch`, `degree_twoCutSwitch_of_mem`,
  `degree_twoCutSwitch_of_notMem`, `exists_isCycle_length_eq_twoCutSwitch`,
  `hasCycleDivFour_twoCutSwitch_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Planarity of $(0 \bmod 4)$-Cycle-Free Graphs -/

section KuratowskiPlanarity
variable {V : Type*}

/-- Every symmetric $2$-coloring of the edges of $K_5$ contains a monochromatic cycle of length
$3$, $4$, or $5$. -/
theorem exists_monochromatic_cycle_K5 (col : Fin 5 → Fin 5 → Bool)
    (hsym : ∀ u v, col u v = col v u) :
    ∃ b : Bool,
      (∃ a₁ a₂ a₃ : Fin 5, [a₁, a₂, a₃].Nodup ∧ col a₁ a₂ = b ∧ col a₂ a₃ = b ∧ col a₃ a₁ = b) ∨
      (∃ a₁ a₂ a₃ a₄ : Fin 5, [a₁, a₂, a₃, a₄].Nodup ∧
        col a₁ a₂ = b ∧ col a₂ a₃ = b ∧ col a₃ a₄ = b ∧ col a₄ a₁ = b) ∨
      (∃ a₁ a₂ a₃ a₄ a₅ : Fin 5, [a₁, a₂, a₃, a₄, a₅].Nodup ∧
        col a₁ a₂ = b ∧ col a₂ a₃ = b ∧ col a₃ a₄ = b ∧ col a₄ a₅ = b ∧ col a₅ a₁ = b) := by
  classical
  let Gc : Bool → SimpleGraph (Fin 5) := fun b ↦
    { Adj := fun u v ↦ u ≠ v ∧ col u v = b
      symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, (hsym u v).symm.trans h⟩⟩
      loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hsum : (Gc true).edgeSet.ncard + (Gc false).edgeSet.ncard = 10 := by
    have hunion : (Gc true).edgeSet ∪ (Gc false).edgeSet = (completeGraph (Fin 5)).edgeSet := by
      ext e; refine Sym2.ind (fun u v ↦ ?_) e
      simp only [Set.mem_union, mem_edgeSet, Gc, completeGraph_eq_top, top_adj]
      cases h : col u v <;> simp
    have hdisj : Disjoint (Gc true).edgeSet (Gc false).edgeSet := Set.disjoint_left.mpr fun e ↦
      Sym2.ind (fun _ _ h1 h2 ↦ Bool.noConfusion (h1.2.symm.trans h2.2)) e
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion,
      ← coe_edgeFinset, Set.ncard_coe_finset]; decide
  obtain ⟨b, hb5⟩ : ∃ b : Bool, Nat.card (Fin 5) ≤ (Gc b).edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (em (5 ≤ (Gc true).edgeSet.ncard)).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, by omega⟩)
  obtain ⟨v, c, hc⟩ := exists_isCycle_of_card_le hb5
  have h3 := hc.three_le_length
  have h5 : c.length ≤ 5 := by
    have hlt := hc.isPath_tail.length_lt; have hlen := c.length_tail_add_one hc.not_nil
    simp only [Fintype.card_fin] at hlt; omega
  refine ⟨b, ?_⟩
  rcases c with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3', _ | ⟨h4, _ | ⟨h5', _ | _⟩⟩⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  · rename_i v₂ v₃
    obtain ⟨⟨a, b'⟩, c'⟩ := nodup_three_iff.mp (by simpa using hc.support_nodup : [v₂, v₃, v].Nodup)
    exact Or.inl ⟨v, v₂, v₃, nodup_three_iff.mpr ⟨⟨b'.symm, c'.symm⟩, a⟩, h1.2, h2.2, h3'.2⟩
  · rename_i v₂ v₃ v₄
    obtain ⟨⟨a, b', c'⟩, ⟨d, e⟩, f'⟩ :=
      nodup_four_iff.mp (by simpa using hc.support_nodup : [v₂, v₃, v₄, v].Nodup)
    exact Or.inr (Or.inl ⟨v, v₂, v₃, v₄,
      nodup_four_iff.mpr ⟨⟨c'.symm, e.symm, f'.symm⟩, ⟨a, b'⟩, d⟩, h1.2, h2.2, h3'.2, h4.2⟩)
  · rename_i v₂ v₃ v₄ v₅
    obtain ⟨⟨a, b', c', d⟩, ⟨e, f', g⟩, ⟨i, j⟩, k⟩ :=
      nodup_five_iff.mp (by simpa using hc.support_nodup : [v₂, v₃, v₄, v₅, v].Nodup)
    exact Or.inr (Or.inr ⟨v, v₂, v₃, v₄, v₅, nodup_five_iff.mpr
      ⟨⟨d.symm, g.symm, j.symm, k.symm⟩, ⟨a, b', c'⟩, ⟨e, f'⟩, i⟩, h1.2, h2.2, h3'.2, h4.2, h5'.2⟩)
  · simp only [Walk.length_cons] at h5; omega

/-- Every $2$-coloring of the edges of $K_{3,3}$ contains either a monochromatic $4$-cycle, a
monochromatic $6$-cycle, or a $4$-cycle partitioned into two monochromatic length-$2$ paths of
opposite colors (centered either in the left part or in the right part). -/
theorem exists_monochromatic_or_bicolored_cycle_K33 (c : Fin 3 → Fin 3 → Bool) :
    (∃ b : Bool,
      (∃ x₁ x₂ y₁ y₂ : Fin 3, x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
        c x₁ y₁ = b ∧ c x₁ y₂ = b ∧ c x₂ y₁ = b ∧ c x₂ y₂ = b) ∨
      (∃ x₁ x₂ x₃ y₁ y₂ y₃ : Fin 3, [x₁, x₂, x₃].Nodup ∧ [y₁, y₂, y₃].Nodup ∧
        c x₁ y₁ = b ∧ c x₂ y₁ = b ∧ c x₂ y₂ = b ∧
        c x₃ y₂ = b ∧ c x₃ y₃ = b ∧ c x₁ y₃ = b)) ∨
    (∃ x₁ x₂ y₁ y₂ : Fin 3, x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
      c x₁ y₁ = c x₁ y₂ ∧ c x₂ y₁ = c x₂ y₂ ∧ c x₁ y₁ ≠ c x₂ y₁) ∨
    (∃ x₁ x₂ y₁ y₂ : Fin 3, x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
      c x₁ y₁ = c x₂ y₁ ∧ c x₁ y₂ = c x₂ y₂ ∧ c x₁ y₁ ≠ c x₁ y₂) := by
  by_contra hnone; push Not at hnone; rcases hnone with ⟨hmono, hbiX, hbiY⟩
  have huniq : ∀ {x₁ x₂ y₁ y₂ : Fin 3}, x₁ ≠ x₂ → y₁ ≠ y₂ →
      c x₁ y₁ = c x₁ y₂ → c x₂ y₁ ≠ c x₂ y₂ := fun {x₁ x₂ y₁ y₂} hx hy h1 h2 ↦
    (em (c x₁ y₁ = c x₂ y₁)).elim
      (fun hcol ↦ (hmono (c x₁ y₁)).1 x₁ x₂ y₁ y₂ hx hy rfl h1.symm hcol.symm
        (h2.symm.trans hcol.symm)) (fun hcol ↦ hcol (hbiX x₁ x₂ y₁ y₂ hx hy h1 h2))
  have hex_min : ∀ x : Fin 3, ∃ m : Fin 3, ∀ y : Fin 3, y ≠ m → c x y = !(c x m) := fun x ↦ by
    have hnotconst : ¬ (c x 0 = c x 1 ∧ c x 1 = c x 2) := fun ⟨h01, h12⟩ ↦ by
      obtain ⟨x', hxx'⟩ : ∃ x' : Fin 3, x ≠ x' := by
        fin_cases x <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      have d01 := huniq hxx' (by decide) h01; have d12 := huniq hxx' (by decide) h12
      have d02 := huniq hxx' (by decide) (h01.trans h12)
      revert d01 d12 d02; cases c x' 0 <;> cases c x' 1 <;> cases c x' 2 <;> decide
    cases h0 : c x 0 <;> cases h1 : c x 1 <;> cases h2 : c x 2
    · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ hnotconst
    · exact ⟨2, fun y hy ↦ by fin_cases y <;> first | exact absurd rfl hy | simp [h0, h1, h2]⟩
    · exact ⟨1, fun y hy ↦ by fin_cases y <;> first | exact absurd rfl hy | simp [h0, h1, h2]⟩
    · exact ⟨0, fun y hy ↦ by fin_cases y <;> first | exact absurd rfl hy | simp [h0, h1, h2]⟩
    · exact ⟨0, fun y hy ↦ by fin_cases y <;> first | exact absurd rfl hy | simp [h0, h1, h2]⟩
    · exact ⟨1, fun y hy ↦ by fin_cases y <;> first | exact absurd rfl hy | simp [h0, h1, h2]⟩
    · exact ⟨2, fun y hy ↦ by fin_cases y <;> first | exact absurd rfl hy | simp [h0, h1, h2]⟩
    · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ hnotconst
  choose m hm using hex_min
  have hminj : Function.Injective m := fun x₁ x₂ heq ↦ by
    by_contra hne
    obtain ⟨y₁, y₂, hy12, hy1m, hy2m⟩ : ∃ y₁ y₂ : Fin 3, y₁ ≠ y₂ ∧ y₁ ≠ m x₁ ∧ y₂ ≠ m x₁ := by
      generalize m x₁ = k; fin_cases k <;>
        [exact ⟨1, 2, by decide, by decide, by decide⟩;
         exact ⟨0, 2, by decide, by decide, by decide⟩;
         exact ⟨0, 1, by decide, by decide, by decide⟩]
    exact huniq hne hy12 ((hm x₁ y₁ hy1m).trans (hm x₁ y₂ hy2m).symm)
      ((hm x₂ y₁ (heq ▸ hy1m)).trans (hm x₂ y₂ (heq ▸ hy2m)).symm)
  let maj : Fin 3 → Bool := fun x ↦ !(c x (m x))
  by_cases hall : maj 0 = maj 1 ∧ maj 1 = maj 2
  · exact (hmono (maj 0)).2 0 1 2 (m 2) (m 0) (m 1) (by decide)
      (nodup_three_iff.mpr ⟨⟨hminj.ne (by decide), hminj.ne (by decide)⟩, hminj.ne (by decide)⟩)
      (hm 0 (m 2) (hminj.ne (by decide))) ((hm 1 (m 2) (hminj.ne (by decide))).trans hall.1.symm)
      ((hm 1 (m 0) (hminj.ne (by decide))).trans hall.1.symm)
      ((hm 2 (m 0) (hminj.ne (by decide))).trans (hall.1.trans hall.2).symm)
      ((hm 2 (m 1) (hminj.ne (by decide))).trans (hall.1.trans hall.2).symm)
      (hm 0 (m 1) (hminj.ne (by decide)))
  · obtain ⟨i, j, hij, hmaj_ne⟩ : ∃ i j : Fin 3, i ≠ j ∧ maj i ≠ maj j :=
      (em (maj 0 = maj 1)).elim (fun h ↦ ⟨1, 2, by decide, fun h12 ↦ hall ⟨h, h12⟩⟩)
        (fun h ↦ ⟨0, 1, by decide, h⟩)
    have ⟨hnb, hb⟩ : ((!maj j) = maj i) ∧ (maj j = !maj i) := by
      revert hmaj_ne; cases maj i <;> cases maj j <;> decide
    have hci_mj : c i (m j) = maj i := hm i (m j) (hminj.ne hij.symm)
    have hcj_mj : c j (m j) = maj i := (Bool.not_not (c j (m j))).symm.trans hnb
    have hci_mi : c i (m i) = !maj i := by simp [maj]
    exact absurd (hbiY i j (m j) (m i) hij (hminj.ne hij.symm) (hci_mj.trans hcj_mj.symm)
      (hci_mi.trans ((hm j (m i) (hminj.ne hij)).trans hb).symm))
      (by rw [hci_mj, hci_mi]; cases maj i <;> decide)

private lemma exists_other_fin5_of_three {a₁ a₂ a₃ : Fin 5} (hnod : [a₁, a₂, a₃].Nodup) :
    ∃ a₄ a₅ : Fin 5, [a₁, a₂, a₃, a₄, a₅].Nodup := by
  obtain ⟨⟨h12, h13⟩, h23⟩ := nodup_three_iff.mp hnod
  have hsub : ({a₁, a₂, a₃} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  obtain ⟨a₄, a₅, h45, heq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_compl, Fintype.card_fin, hsub] : ({a₁, a₂, a₃} : Finset (Fin 5))ᶜ.card = 2)
  have h4 : a₄ ∉ ({a₁, a₂, a₃} : Finset (Fin 5)) := by
    simpa using (show a₄ ∈ ({a₁, a₂, a₃} : Finset (Fin 5))ᶜ by rw [heq]; simp)
  have h5 : a₅ ∉ ({a₁, a₂, a₃} : Finset (Fin 5)) := by
    simpa using (show a₅ ∈ ({a₁, a₂, a₃} : Finset (Fin 5))ᶜ by rw [heq]; simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at h4 h5
  exact ⟨a₄, a₅, nodup_five_iff.mpr ⟨⟨h12, h13, h4.1.symm, h5.1.symm⟩,
    ⟨h23, h4.2.1.symm, h5.2.1.symm⟩, ⟨h4.2.2.symm, h5.2.2.symm⟩, h45⟩⟩

private lemma exists_third_fin3 {a b : Fin 3} (hab : a ≠ b) : ∃ c : Fin 3, [a, b, c].Nodup := by
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

/-- Every simple graph containing $K_5$ as a topological minor contains a cycle of length
divisible by $4$. -/
theorem hasCycleDivFour_of_isTopologicalMinor_completeGraph_fin5 {G : SimpleGraph V}
    (h5 : IsTopologicalMinor (completeGraph (Fin 5)) G) : HasCycleDivFour G := by
  rcases h5 with ⟨f, hf, P, hsymm, hpath, havoid, hdisj⟩
  let l : Fin 5 → Fin 5 → ℕ := fun u v ↦ if h : u ≠ v then (P h).length else 0
  let col : Fin 5 → Fin 5 → Bool := fun u v ↦ decide (l u v % 2 = 0)
  have hl_sym : ∀ u v, l u v = l v u := fun u v ↦ by
    dsimp [l]; by_cases h : u ≠ v
    · rw [dite_eq_left h, dite_eq_left h.symm, hsymm h, Walk.length_reverse]
    · rw [dite_eq_right h, dite_eq_right (fun h' ↦ h (Ne.symm h'))]
  have hcol_sym : ∀ u v, col u v = col v u := fun u v ↦ by simp [col, hl_sym u v]
  have hct : ∀ u v, col u v = true → l u v % 2 = 0 := fun u v h ↦ by simpa [col] using h
  have hcf : ∀ u v, col u v = false → l u v % 2 = 1 := fun u v h ↦ by
    have : l u v % 2 ≠ 0 := by simpa [col] using h
    omega
  have hquad : ∀ {b : Bool} {a₁ a₂ a₃ a₄ : Fin 5}, [a₁, a₂, a₃, a₄].Nodup →
      col a₁ a₂ = b → col a₂ a₃ = b → col a₃ a₄ = b → col a₄ a₁ = b → HasCycleDivFour G := by
    intro b a₁ a₂ a₃ a₄ hnod c12 c23 c34 c41
    refine hasCycleDivFour_complete_four hf P hsymm hpath havoid hdisj hnod ?_
    cases b
    · exact four_dvd_k4_h4 (hcf _ _ c12) (hcf _ _ c23) (hcf _ _ c34) (hcf _ _ c41)
    · exact four_dvd_k4_h4 (hct _ _ c12) (hct _ _ c23) (hct _ _ c34) (hct _ _ c41)
  have heven5 : ∀ {a₁ a₂ a₃ a₄ a₅ : Fin 5}, [a₁, a₂, a₃, a₄, a₅].Nodup →
      col a₁ a₂ = true → col a₂ a₃ = true → col a₃ a₄ = true →
      col a₄ a₅ = true → col a₅ a₁ = true → HasCycleDivFour G := by
    intro a₁ a₂ a₃ a₄ a₅ hnod c12 c23 c34 c45 c51
    obtain ⟨⟨e12, e13, e14, e15⟩, ⟨e23, e24, e25⟩, ⟨e34, e35⟩, e45⟩ := nodup_five_iff.mp hnod
    have h45 := hct _ _ c45; have h51 := hct _ _ c51
    exact hasCycleDivFour_complete_via_fifth hf P hsymm hpath havoid hdisj
      (nodup_five_iff.mpr ⟨⟨e14.symm, e24.symm, e34.symm, e45⟩, ⟨e12, e13, e15⟩, ⟨e23, e25⟩, e35⟩)
      (four_dvd_k4_h4 (show (l a₄ a₅ + l a₅ a₁) % 2 = 0 by omega)
        (hct _ _ c12) (hct _ _ c23) (hct _ _ c34))
  have hodd3_two_even : ∀ {u v w x y : Fin 5}, [u, v, w, x, y].Nodup →
      col u w = false → col w v = false → col v x = true → col x u = true →
      HasCycleDivFour G := by
    intro u v w x y hnod cuw cwv cvx cxu
    obtain ⟨⟨e12, e13, e14, e15⟩, ⟨e23, e24, e25⟩, ⟨e34, e35⟩, e45⟩ := nodup_five_iff.mp hnod
    have huw := hcf _ _ cuw; have hwv := hcf _ _ cwv
    have hux : l u x % 2 = 0 := by rw [hl_sym u x]; exact hct _ _ cxu
    exact hasCycleDivFour_complete_via_fifth hf P hsymm hpath havoid hdisj
      (nodup_five_iff.mpr ⟨⟨e12, e14, e15, e13⟩, ⟨e24, e25, e23⟩, ⟨e45, e34.symm⟩, e35.symm⟩)
      (four_dvd_k4_h3 (show (l u w + l w v) % 2 = 0 by omega) (hct _ _ cvx) hux)
  obtain ⟨b, htri | h4 | h5c⟩ := exists_monochromatic_cycle_K5 col hcol_sym
  · rcases htri with ⟨a₁, a₂, a₃, hnod, c12, c23, c31⟩
    obtain ⟨a₄, a₅, hnod5⟩ := exists_other_fin5_of_three hnod
    obtain ⟨⟨e12, e13, e14, e15⟩, ⟨e23, e24, e25⟩, ⟨e34, e35⟩, e45⟩ := nodup_five_iff.mp hnod5
    have hnod4 : [a₁, a₂, a₃, a₄].Nodup := nodup_four_iff.mpr ⟨⟨e12, e13, e14⟩, ⟨e23, e24⟩, e34⟩
    cases b
    · cases h14 : col a₁ a₄ <;> cases h34 : col a₃ a₄
      · exact hquad hnod4 c12 c23 h34 (hcol_sym a₁ a₄ ▸ h14)
      · cases h24 : col a₂ a₄
        · exact hquad (nodup_four_iff.mpr ⟨⟨e13, e12, e14⟩, ⟨e23.symm, e34⟩, e24⟩)
            (hcol_sym a₃ a₁ ▸ c31) (hcol_sym a₂ a₃ ▸ c23) h24 (hcol_sym a₁ a₄ ▸ h14)
        · exact hodd3_two_even
            (nodup_five_iff.mpr ⟨⟨e23, e12.symm, e24, e25⟩, ⟨e13.symm, e34, e35⟩, ⟨e14, e15⟩, e45⟩)
            (hcol_sym a₁ a₂ ▸ c12) (hcol_sym a₃ a₁ ▸ c31) h34 (hcol_sym a₂ a₄ ▸ h24)
      · cases h24 : col a₂ a₄
        · exact hquad (nodup_four_iff.mpr ⟨⟨e12.symm, e23, e24⟩, ⟨e13, e14⟩, e34⟩)
            (hcol_sym a₁ a₂ ▸ c12) (hcol_sym a₃ a₁ ▸ c31) h34 (hcol_sym a₂ a₄ ▸ h24)
        · exact hodd3_two_even hnod5 (hcol_sym a₃ a₁ ▸ c31) (hcol_sym a₂ a₃ ▸ c23) h24
            (hcol_sym a₁ a₄ ▸ h14)
      · exact hodd3_two_even
          (nodup_five_iff.mpr ⟨⟨e13, e12, e14, e15⟩, ⟨e23.symm, e34, e35⟩, ⟨e24, e25⟩, e45⟩)
          c12 c23 h34 (hcol_sym a₁ a₄ ▸ h14)
    · have h13 : l a₁ a₃ % 2 = 0 := by rw [hl_sym a₁ a₃]; exact hct _ _ c31
      exact hasCycleDivFour_complete_four hf P hsymm hpath havoid hdisj hnod4
        (four_dvd_k4_h3 (hct _ _ c12) (hct _ _ c23) h13)
  · rcases h4 with ⟨a₁, a₂, a₃, a₄, hnod, c12, c23, c34, c41⟩; exact hquad hnod c12 c23 c34 c41
  · rcases h5c with ⟨a₁, a₂, a₃, a₄, a₅, hnod, c12, c23, c34, c45, c51⟩
    obtain ⟨⟨e12, e13, e14, e15⟩, ⟨e23, e24, e25⟩, ⟨e34, e35⟩, e45⟩ := nodup_five_iff.mp hnod
    cases b
    · cases h13 : col a₁ a₃
      · exact hquad (nodup_four_iff.mpr ⟨⟨e13, e14, e15⟩, ⟨e34, e35⟩, e45⟩) h13 c34 c45 c51
      cases h24 : col a₂ a₄
      · exact hquad (nodup_four_iff.mpr ⟨⟨e24, e25, e12.symm⟩, ⟨e45, e14.symm⟩, e15.symm⟩)
          h24 c45 c51 c12
      cases h35 : col a₃ a₅
      · exact hquad (nodup_four_iff.mpr ⟨⟨e35, e13.symm, e23.symm⟩, ⟨e15.symm, e25.symm⟩, e12⟩)
          h35 c51 c12 c23
      cases h41 : col a₄ a₁
      · exact hquad (nodup_four_iff.mpr ⟨⟨e14.symm, e24.symm, e34.symm⟩, ⟨e12, e13⟩, e23⟩)
          h41 c12 c23 c34
      cases h52 : col a₅ a₂
      · exact hquad (nodup_four_iff.mpr ⟨⟨e25.symm, e35.symm, e45.symm⟩, ⟨e23, e24⟩, e34⟩)
          h52 c23 c34 c45
      exact heven5 (nodup_five_iff.mpr ⟨⟨e13, e15, e12, e14⟩, ⟨e35, e23.symm, e34⟩,
        ⟨e25.symm, e45.symm⟩, e24⟩) h13 h35 h52 h24 h41
    · exact heven5 hnod c12 c23 c34 c45 c51

/-- Every simple graph containing $K_{3,3}$ as a topological minor contains a cycle of length
divisible by $4$. -/
theorem hasCycleDivFour_of_isTopologicalMinor_completeBipartiteGraph_fin3 {G : SimpleGraph V}
    (h33 : IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) : HasCycleDivFour G := by
  rcases h33 with ⟨f, hf, P, hsymm, hpath, havoid, hdisj⟩
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hLR : ∀ a b : Fin 3, K.Adj (Sum.inl a) (Sum.inr b) := fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
  have hRL : ∀ b a : Fin 3, K.Adj (Sum.inr b) (Sum.inl a) := fun _ _ ↦ Or.inr ⟨rfl, rfl⟩
  have hsym : ∀ a b : Fin 3, (P (hRL b a)).length = (P (hLR a b)).length := fun a b ↦ by
    rw [show P (hRL b a) = (P (hLR a b)).reverse from hsymm (hLR a b), Walk.length_reverse]
  let l : Fin 3 → Fin 3 → ℕ := fun x y ↦ (P (hLR x y)).length
  let col : Fin 3 → Fin 3 → Bool := fun x y ↦ decide (l x y % 2 = 0)
  have hct : ∀ x y, col x y = true → l x y % 2 = 0 := fun x y h ↦ by simpa [col] using h
  have hcf : ∀ x y, col x y = false → l x y % 2 = 1 := fun x y h ↦ by
    have : l x y % 2 ≠ 0 := by simpa [col] using h
    omega
  have hseven : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : Fin 3}, [a₁, a₂, a₃].Nodup → [b₁, b₂, b₃].Nodup →
      (let u := l a₁ b₃ + l a₂ b₃; let v := l a₃ b₁ + l a₃ b₂
       let w := l a₁ b₁; let x := l a₁ b₂; let y := l a₂ b₁; let z := l a₂ b₂
       (4 ∣ w + y + z + x → HasCycleDivFour G) → (4 ∣ w + v + z + u → HasCycleDivFour G) →
       (4 ∣ u + y + v + x → HasCycleDivFour G) → (4 ∣ w + y + u → HasCycleDivFour G) →
       (4 ∣ u + z + x → HasCycleDivFour G) → (4 ∣ w + v + x → HasCycleDivFour G) →
       (4 ∣ y + z + v → HasCycleDivFour G) → HasCycleDivFour G) → HasCycleDivFour G := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ ha hb h7
    obtain ⟨⟨ha12, ha13⟩, ha23⟩ := nodup_three_iff.mp ha
    obtain ⟨⟨hb12, hb13⟩, hb23⟩ := nodup_three_iff.mp hb
    let lq := @lift_quad V _ K G f hf P hpath havoid hdisj
    let l6 := @lift_six V _ K G f hf P hpath havoid hdisj
    dsimp only [l] at h7
    exact h7
      (fun h ↦ lq (hLR a₁ b₁) (hRL b₁ a₂) (hLR a₂ b₂) (hRL b₂ a₁) (by simp [ha12]) (by simp [hb12])
        (by simp only [hsym]; omega))
      (fun h ↦ l6 (hLR a₁ b₃) (hRL b₃ a₂) (hLR a₂ b₂) (hRL b₂ a₃) (hLR a₃ b₁) (hRL b₁ a₁)
        (by simp [ha12.symm, ha13.symm, ha23, hb13.symm, hb23.symm, hb12.symm])
        (by simp only [hsym]; omega))
      (fun h ↦ l6 (hLR a₁ b₃) (hRL b₃ a₂) (hLR a₂ b₁) (hRL b₁ a₃) (hLR a₃ b₂) (hRL b₂ a₁)
        (by simp [ha12.symm, ha13.symm, ha23, hb12, hb13.symm, hb23.symm])
        (by simp only [hsym]; omega))
      (fun h ↦ lq (hLR a₁ b₃) (hRL b₃ a₂) (hLR a₂ b₁) (hRL b₁ a₁) (by simp [ha12])
        (by simp [hb13.symm]) (by simp only [hsym]; omega))
      (fun h ↦ lq (hLR a₁ b₃) (hRL b₃ a₂) (hLR a₂ b₂) (hRL b₂ a₁) (by simp [ha12])
        (by simp [hb23.symm]) (by simp only [hsym]; omega))
      (fun h ↦ lq (hLR a₁ b₁) (hRL b₁ a₃) (hLR a₃ b₂) (hRL b₂ a₁) (by simp [ha13]) (by simp [hb12])
        (by simp only [hsym]; omega))
      (fun h ↦ lq (hLR a₂ b₁) (hRL b₁ a₃) (hLR a₃ b₂) (hRL b₂ a₂) (by simp [ha23]) (by simp [hb12])
        (by simp only [hsym]; omega))
  have hmono4 : ∀ {b : Bool} {x₁ x₂ y₁ y₂ : Fin 3}, x₁ ≠ x₂ → y₁ ≠ y₂ →
      col x₁ y₁ = b → col x₁ y₂ = b → col x₂ y₁ = b → col x₂ y₂ = b → HasCycleDivFour G := by
    intro b x₁ x₂ y₁ y₂ hx hy c11 c12 c21 c22
    obtain ⟨x₃, hax⟩ := exists_third_fin3 hx; obtain ⟨y₃, hby⟩ := exists_third_fin3 hy
    cases b
    · exact hseven hax hby (four_dvd_k4_h4 (hcf _ _ c11) (hcf _ _ c21) (hcf _ _ c22) (hcf _ _ c12))
    · exact hseven hax hby (four_dvd_k4_h4 (hct _ _ c11) (hct _ _ c21) (hct _ _ c22) (hct _ _ c12))
  have hbiX : ∀ {x₁ x₂ y₁ y₂ : Fin 3}, x₁ ≠ x₂ → y₁ ≠ y₂ → col x₁ y₁ = true → col x₁ y₂ = true →
      col x₂ y₁ = false → col x₂ y₂ = false → HasCycleDivFour G :=
    fun {x₁ x₂ y₁ y₂} hx hy c11 c12 c21 c22 ↦ by
    obtain ⟨x₃, hax⟩ := exists_third_fin3 hx; obtain ⟨y₃, hby⟩ := exists_third_fin3 hy
    obtain ⟨⟨e12, e13⟩, e23⟩ := nodup_three_iff.mp hax
    have h21 := hcf _ _ c21; have h22 := hcf _ _ c22
    exact hseven (nodup_three_iff.mpr ⟨⟨e13, e12⟩, e23.symm⟩) hby fun h1 h2 h3 h4 h5 h6 h7 ↦
      four_dvd_k4_h3 (a := l x₁ y₁) (b := l x₁ y₂) (c := l x₃ y₂) (d := l x₃ y₁)
        (e := l x₂ y₁ + l x₂ y₂) (g := l x₁ y₃ + l x₃ y₃) (hct _ _ c11) (hct _ _ c12) (by omega)
        (fun h ↦ h1 (by omega)) (fun h ↦ h2 (by omega)) (fun h ↦ h3 (by omega))
        (fun h ↦ h6 (by omega)) (fun h ↦ h7 (by omega)) (fun h ↦ h4 (by omega))
        (fun h ↦ h5 (by omega))
  have hbiY : ∀ {x₁ x₂ y₁ y₂ : Fin 3}, x₁ ≠ x₂ → y₁ ≠ y₂ → col x₁ y₁ = true → col x₂ y₁ = true →
      col x₁ y₂ = false → col x₂ y₂ = false → HasCycleDivFour G := fun hx hy c11 c21 c12 c22 ↦ by
    obtain ⟨x₃, hax⟩ := exists_third_fin3 hx; obtain ⟨y₃, hby⟩ := exists_third_fin3 hy
    obtain ⟨⟨e12, e13⟩, e23⟩ := nodup_three_iff.mp hby
    have h12 := hcf _ _ c12; have h22 := hcf _ _ c22
    exact hseven hax (nodup_three_iff.mpr ⟨⟨e13, e12⟩, e23.symm⟩)
      (four_dvd_k4_h3 (hct _ _ c11) (hct _ _ c21) (show (l _ _ + l _ _) % 2 = 0 by omega))
  have h6even : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : Fin 3}, [a₁, a₂, a₃].Nodup → [b₁, b₂, b₃].Nodup →
      (l a₁ b₃ + l a₂ b₃) % 2 = 0 → l a₂ b₁ % 2 = 0 → (l a₃ b₁ + l a₃ b₂) % 2 = 0 →
      l a₁ b₂ % 2 = 0 → HasCycleDivFour G := fun {a₁ a₂ a₃ b₁ b₂ b₃} ha hb hu hy hv hx ↦
    hseven ha hb fun h1 h2 h3 h4 h5 h6 h7 ↦
      four_dvd_k4_h4 (a := l a₁ b₃ + l a₂ b₃) (b := l a₂ b₁) (c := l a₃ b₁ + l a₃ b₂)
        (d := l a₁ b₂) (e := l a₁ b₁) (g := l a₂ b₂) hu hy hv hx
        (fun h ↦ h3 (by omega)) (fun h ↦ h2 (by omega)) (fun h ↦ h1 (by omega))
        (fun h ↦ h4 (by omega)) (fun h ↦ h6 (by omega)) (fun h ↦ h5 (by omega))
        (fun h ↦ h7 (by omega))
  rcases exists_monochromatic_or_bicolored_cycle_K33 col with
    ⟨b, ⟨x₁, x₂, y₁, y₂, hx, hy, c11, c12, c21, c22⟩ |
        ⟨x₁, x₂, x₃, y₁, y₂, y₃, hax, hby, c11, c21, c22, c32, c33, c13⟩⟩ |
    ⟨x₁, x₂, y₁, y₂, hx, hy, h1, h2, hne⟩ | ⟨x₁, x₂, y₁, y₂, hx, hy, h1, h2, hne⟩
  · exact hmono4 hx hy c11 c12 c21 c22
  · obtain ⟨⟨hx12, hx13⟩, hx23⟩ := nodup_three_iff.mp hax
    obtain ⟨⟨hy12, hy13⟩, hy23⟩ := nodup_three_iff.mp hby
    cases b
    · cases h12 : col x₁ y₂
      · exact hmono4 hx12 hy12 c11 h12 c21 c22
      cases h23 : col x₂ y₃
      · exact hmono4 hx23 hy23 c22 h23 c32 c33
      cases h31 : col x₃ y₁
      · exact hmono4 hx13.symm hy13 h31 c33 c11 c13
      have := hcf _ _ c11; have := hcf _ _ c21; have := hcf _ _ c32; have := hcf _ _ c33
      exact h6even hax (nodup_three_iff.mpr ⟨⟨hy23.symm, hy13.symm⟩, hy12.symm⟩) (by omega)
        (hct _ _ h23) (by omega) (hct _ _ h12)
    · have := hct _ _ c11; have := hct _ _ c21; have := hct _ _ c32; have := hct _ _ c33
      exact h6even hax (nodup_three_iff.mpr ⟨⟨hy23, hy12.symm⟩, hy13.symm⟩) (by omega)
        (hct _ _ c22) (by omega) (hct _ _ c13)
  · cases h : col x₁ y₁ <;> cases h' : col x₂ y₁ <;>
      first | exact absurd (h.trans h'.symm) hne
            | exact hbiX hx.symm hy h' (h2.symm.trans h') h (h1.symm.trans h)
            | exact hbiX hx hy h (h1.symm.trans h) h' (h2.symm.trans h')
  · cases h : col x₁ y₁ <;> cases h' : col x₁ y₂ <;>
      first | exact absurd (h.trans h'.symm) hne
            | exact hbiY hx hy.symm h' (h2.symm.trans h') h (h1.symm.trans h)
            | exact hbiY hx hy h (h1.symm.trans h) h' (h2.symm.trans h')

/-- Every simple graph containing no cycle of length divisible by $4$ is Kuratowski-planar. -/
theorem isKuratowskiPlanar_of_not_hasCycleDivFour {G : SimpleGraph V}
    (h : ¬ HasCycleDivFour G) : G.IsKuratowskiPlanar :=
  (isKuratowskiPlanar_iff G).mpr
    ⟨fun h5 ↦ h (hasCycleDivFour_of_isTopologicalMinor_completeGraph_fin5 h5),
     fun h33 ↦ h (hasCycleDivFour_of_isTopologicalMinor_completeBipartiteGraph_fin3 h33)⟩

end KuratowskiPlanarity

/-! ### 2. Two-Cut Switching -/

section TwoCutSwitch
variable {V : Type*}

/-- Switching of a simple graph $G$ at $\{x, y\}$ along a vertex subset $H$: edges between
$\{x, y\}$ and $H \setminus \{x, y\}$ swap their endpoint in $\{x, y\}$, while all other edges
remain unchanged. -/
def twoCutSwitch (G : SimpleGraph V) (x y : V) (H : Set V) : SimpleGraph V where
  Adj u v :=
    (u ∈ H \ {x, y} ∧ v = x ∧ G.Adj u y) ∨ (u ∈ H \ {x, y} ∧ v = y ∧ G.Adj u x) ∨
    (v ∈ H \ {x, y} ∧ u = x ∧ G.Adj y v) ∨ (v ∈ H \ {x, y} ∧ u = y ∧ G.Adj x v) ∨
    (¬ (u ∈ H \ {x, y} ∧ (v = x ∨ v = y)) ∧ ¬ (v ∈ H \ {x, y} ∧ (u = x ∨ u = y)) ∧ G.Adj u v)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, rfl, h⟩ | ⟨hu, rfl, h⟩ | ⟨hv, rfl, h⟩ | ⟨hv, rfl, h⟩ | ⟨h1, h2, h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hu, rfl, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, rfl, h.symm⟩)))
    · exact Or.inl ⟨hv, rfl, h.symm⟩
    · exact Or.inr (Or.inl ⟨hv, rfl, h.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h.symm⟩)))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ | ⟨_, _, h⟩ <;>
      first | exact h.2 (Or.inl rfl) | exact h.2 (Or.inr rfl) | exact h.ne rfl⟩

lemma twoCutSwitch_def (G : SimpleGraph V) (x y : V) (H : Set V) (u v : V) :
    (twoCutSwitch G x y H).Adj u v =
      ((u ∈ H \ {x, y} ∧ v = x ∧ G.Adj u y) ∨ (u ∈ H \ {x, y} ∧ v = y ∧ G.Adj u x) ∨
       (v ∈ H \ {x, y} ∧ u = x ∧ G.Adj y v) ∨ (v ∈ H \ {x, y} ∧ u = y ∧ G.Adj x v) ∨
       (¬ (u ∈ H \ {x, y} ∧ (v = x ∨ v = y)) ∧
         ¬ (v ∈ H \ {x, y} ∧ (u = x ∨ u = y)) ∧ G.Adj u v)) := rfl

@[simp, grind =]
lemma twoCutSwitch_adj (G : SimpleGraph V) (x y : V) (H : Set V) (u v : V) :
    (twoCutSwitch G x y H).Adj u v ↔
      (u ∈ H \ {x, y} ∧ v = x ∧ G.Adj u y) ∨ (u ∈ H \ {x, y} ∧ v = y ∧ G.Adj u x) ∨
      (v ∈ H \ {x, y} ∧ u = x ∧ G.Adj y v) ∨ (v ∈ H \ {x, y} ∧ u = y ∧ G.Adj x v) ∨
      (¬ (u ∈ H \ {x, y} ∧ (v = x ∨ v = y)) ∧
        ¬ (v ∈ H \ {x, y} ∧ (u = x ∨ u = y)) ∧ G.Adj u v) := Iff.rfl

private lemma mem_sdiff_pair_swap_iff [DecidableEq V] {x y : V} {H : Set V} (z : V) :
    Equiv.swap x y z ∈ H \ {x, y} ↔ z ∈ H \ {x, y} := by
  by_cases hzx : z = x
  · rw [hzx, Equiv.swap_apply_left]; simp
  · by_cases hzy : z = y
    · rw [hzy, Equiv.swap_apply_right]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma twoCutSwitch_adj_of_mem [DecidableEq V] {G : SimpleGraph V} {x y : V} {H : Set V}
    {u : V} (hu : u ∈ H \ {x, y}) (v : V) :
    (twoCutSwitch G x y H).Adj u v ↔ G.Adj u (Equiv.swap x y v) := by
  have hx : x ∉ H \ {x, y} := fun h ↦ h.2 (Or.inl rfl)
  have hy : y ∉ H \ {x, y} := fun h ↦ h.2 (Or.inr rfl)
  have hux : u ≠ x := fun h ↦ hu.2 (Or.inl h); have huy : u ≠ y := fun h ↦ hu.2 (Or.inr h)
  rw [twoCutSwitch_adj]
  by_cases hvx : v = x
  · rw [hvx, Equiv.swap_apply_left]
    exact ⟨fun h ↦ by rcases h with ⟨_, _, h⟩ | ⟨_, hxy, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨hn, _, _⟩
                        <;> first | exact h | exact hxy ▸ h | exact absurd h hx
                                  | exact absurd ⟨hu, Or.inl rfl⟩ hn, fun h ↦ Or.inl ⟨hu, rfl, h⟩⟩
  · by_cases hvy : v = y
    · rw [hvy, Equiv.swap_apply_right]
      exact ⟨fun h ↦ by rcases h with ⟨_, hyx, h⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨hn, _, _⟩
                          <;> first | exact hyx.symm ▸ h | exact h | exact absurd h hy
                                    | exact absurd ⟨hu, Or.inr rfl⟩ hn,
             fun h ↦ Or.inr (Or.inl ⟨hu, rfl, h⟩)⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hvx hvy]
      exact ⟨by rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩) <;> tauto,
             fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨by tauto, by tauto, h⟩)))⟩

private lemma twoCutSwitch_adj_iff_swap [DecidableEq V] {x y : V} {H : Set V}
    [DecidablePred (· ∈ H \ {x, y})] (G : SimpleGraph V) (u v : V) :
    (twoCutSwitch G x y H).Adj u v ↔
      if u ∈ H \ {x, y} then G.Adj u (Equiv.swap x y v)
      else if v ∈ H \ {x, y} then G.Adj (Equiv.swap x y u) v else G.Adj u v := by
  split_ifs with hu hv
  · exact twoCutSwitch_adj_of_mem hu v
  · rw [adj_comm, adj_comm (G := G)]; exact twoCutSwitch_adj_of_mem hv u
  · rw [twoCutSwitch_adj]
    exact ⟨by rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩) <;> tauto,
           fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨by tauto, by tauto, h⟩)))⟩

/-- Switching twice at the same pair $\{x, y\}$ and subset $H$ recovers $G$. -/
theorem twoCutSwitch_twoCutSwitch (G : SimpleGraph V) (x y : V) (H : Set V) :
    twoCutSwitch (twoCutSwitch G x y H) x y H = G := by
  classical
  ext u v; rw [twoCutSwitch_adj_iff_swap]
  split_ifs with hu hv
  · rw [twoCutSwitch_adj_iff_swap, ite_eq_left hu, Equiv.swap_apply_self]
  · have hsw : Equiv.swap x y u ∉ H \ {x, y} := by rwa [mem_sdiff_pair_swap_iff]
    rw [twoCutSwitch_adj_iff_swap, ite_eq_right hsw, ite_eq_left hv, Equiv.swap_apply_self]
  · rw [twoCutSwitch_adj_iff_swap, ite_eq_right hu, ite_eq_right hv]

private lemma twoCutSwitch_same (G : SimpleGraph V) (x : V) (H : Set V) :
    twoCutSwitch G x x H = G := by
  classical
  ext u v; rw [twoCutSwitch_adj_iff_swap]; simp

/-- Two-cut switching preserves the total number of edges. -/
theorem card_edgeFinset_twoCutSwitch (G : SimpleGraph V) (x y : V) (H : Set V)
    [Fintype G.edgeSet] [Fintype (twoCutSwitch G x y H).edgeSet] :
    (twoCutSwitch G x y H).edgeFinset.card = G.edgeFinset.card := by
  classical
  let Psw : Sym2 V → Prop := fun e ↦ ∃ u ∈ H \ {x, y}, e = s(u, x) ∨ e = s(u, y)
  let φ : Sym2 V → Sym2 V := fun e ↦ if Psw e then Sym2.map (Equiv.swap x y) e else e
  have hPsw_map : ∀ {e : Sym2 V}, Psw e → Psw (Sym2.map (Equiv.swap x y) e) := by
    rintro e ⟨u, hu, heq⟩
    have hux : u ≠ x := fun h ↦ hu.2 (Or.inl h); have huy : u ≠ y := fun h ↦ hu.2 (Or.inr h)
    rcases heq with rfl | rfl
    · exact ⟨u, hu, Or.inr (by simp [Equiv.swap_apply_of_ne_of_ne hux huy])⟩
    · exact ⟨u, hu, Or.inl (by simp [Equiv.swap_apply_of_ne_of_ne hux huy])⟩
  have hφ_invol : ∀ e : Sym2 V, φ (φ e) = e := fun e ↦ by
    dsimp [φ]; by_cases h : Psw e
    · rw [ite_eq_left h, ite_eq_left (hPsw_map h), Sym2.map_map]; simp
    · rw [ite_eq_right h, ite_eq_right h]
  have hφ_mem : ∀ e : Sym2 V, e ∈ (twoCutSwitch G x y H).edgeFinset ↔ φ e ∈ G.edgeFinset := by
    refine Sym2.ind fun u v ↦ ?_
    simp only [mem_edgeFinset, mem_edgeSet]; rw [twoCutSwitch_adj_iff_swap]
    by_cases h : Psw s(u, v)
    · rw [show φ s(u, v) = s(Equiv.swap x y u, Equiv.swap x y v) from ite_eq_left h]
      simp only [mem_edgeSet]
      rcases h with ⟨w, hw, heq | heq⟩ <;>
        (have hwx : w ≠ x := fun h ↦ hw.2 (Or.inl h); have hwy : w ≠ y := fun h ↦ hw.2 (Or.inr h)
         rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
           simp [hw, Equiv.swap_apply_of_ne_of_ne hwx hwy])
    · rw [show φ s(u, v) = s(u, v) from ite_eq_right h]; simp only [mem_edgeSet]
      split_ifs with hu hv
      · rw [Equiv.swap_apply_of_ne_of_ne (fun hvx ↦ h ⟨u, hu, Or.inl (by rw [hvx])⟩)
          (fun hvy ↦ h ⟨u, hu, Or.inr (by rw [hvy])⟩)]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun hux ↦ h ⟨v, hv, Or.inl (by rw [hux, Sym2.eq_swap])⟩)
          (fun huy ↦ h ⟨v, hv, Or.inr (by rw [huy, Sym2.eq_swap])⟩)]
      · rfl
  exact Finset.card_bij (fun e _ ↦ φ e) (fun e he ↦ (hφ_mem e).mp he)
    (fun e₁ _ e₂ _ heq ↦ by simpa [hφ_invol] using congrArg φ heq)
    (fun e he ↦ ⟨φ e, (hφ_mem (φ e)).mpr (by rwa [hφ_invol]), hφ_invol e⟩)

/-- Two-cut switching preserves the degree of every vertex in $H \setminus \{x, y\}$. -/
theorem degree_twoCutSwitch_of_mem (G : SimpleGraph V) (x y : V) (H : Set V) {z : V}
    (hz : z ∈ H \ {x, y})
    [Fintype (G.neighborSet z)] [Fintype ((twoCutSwitch G x y H).neighborSet z)] :
    (twoCutSwitch G x y H).degree z = G.degree z := by
  classical
  simp only [← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun w _ ↦ Equiv.swap x y w)
    (fun w hw ↦ by rw [mem_neighborFinset] at hw ⊢; exact (twoCutSwitch_adj_of_mem hz w).mp hw)
    (fun _ _ _ _ h ↦ (Equiv.swap x y).injective h)
    (fun w hw ↦ ⟨Equiv.swap x y w, by
      rw [mem_neighborFinset] at hw ⊢
      exact (twoCutSwitch_adj_of_mem hz _).mpr (by simpa using hw), Equiv.swap_apply_self x y w⟩)

/-- Two-cut switching preserves the degree of every vertex outside $H \cup \{x, y\}$. -/
theorem degree_twoCutSwitch_of_notMem (G : SimpleGraph V) (x y : V) (H : Set V) {z : V}
    (hzH : z ∉ H) (hzx : z ≠ x) (hzy : z ≠ y)
    [Fintype (G.neighborSet z)] [Fintype ((twoCutSwitch G x y H).neighborSet z)] :
    (twoCutSwitch G x y H).degree z = G.degree z := by
  classical
  simp only [← card_neighborFinset_eq_degree]; congr 1; ext w
  rw [mem_neighborFinset, mem_neighborFinset, twoCutSwitch_adj_iff_swap,
    ite_eq_right (show z ∉ H \ {x, y} from fun h ↦ hzH h.1)]
  split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private def walkMapOn {G G' : SimpleGraph V} (g : V → V) : ∀ {u v : V} (w : G.Walk u v),
    (∀ a ∈ w.support, ∀ b ∈ w.support, G.Adj a b → G'.Adj (g a) (g b)) → G'.Walk (g u) (g v)
  | _, _, .nil, _ => .nil
  | u, _, .cons hadj w', h => .cons (h u (Walk.start_mem_support _) _ (by simp) hadj)
      (walkMapOn g w' fun a ha b hb hab ↦ h a (by simp [ha]) b (by simp [hb]) hab)

private lemma walkMapOn_length {G G' : SimpleGraph V} (g : V → V) {u v : V} (w : G.Walk u v)
    (h : ∀ a ∈ w.support, ∀ b ∈ w.support, G.Adj a b → G'.Adj (g a) (g b)) :
    (walkMapOn g w h).length = w.length := by induction w <;> simp [walkMapOn, *]

private lemma walkMapOn_support {G G' : SimpleGraph V} (g : V → V) {u v : V} (w : G.Walk u v)
    (h : ∀ a ∈ w.support, ∀ b ∈ w.support, G.Adj a b → G'.Adj (g a) (g b)) :
    (walkMapOn g w h).support = w.support.map g := by induction w <;> simp [walkMapOn, *]

private lemma walkMapOn_isPath {G G' : SimpleGraph V} {g : V → V} (hg : Function.Injective g)
    {u v : V} {w : G.Walk u v} (hw : w.IsPath)
    (h : ∀ a ∈ w.support, ∀ b ∈ w.support, G.Adj a b → G'.Adj (g a) (g b)) :
    (walkMapOn g w h).IsPath := by
  rw [Walk.isPath_def, walkMapOn_support]; exact hw.support_nodup.map hg

private lemma walkMapOn_isCycle {G G' : SimpleGraph V} {g : V → V} (hg : Function.Injective g)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (h : ∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b → G'.Adj (g a) (g b)) :
    (walkMapOn g c h).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, walkMapOn_length]
  refine ⟨?_, hc.three_le_length⟩
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | cons hadj w' =>
    simpa [walkMapOn] using walkMapOn_isPath hg ((Walk.cons_isCycle_iff w' hadj).mp hc).1
      fun a ha b hb hab ↦ h a (by simp [ha]) b (by simp [hb]) hab

private lemma sdiff_pair_eq_self {x y : V} {H : Set V} (hxH : x ∉ H) (hyH : y ∉ H) :
    H \ {x, y} = H := by
  ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
    and_iff_left_iff_imp]; rintro hz (rfl | rfl) <;> tauto

private lemma twoCutSwitch_adj_swap_in [DecidableEq V] {G : SimpleGraph V} {x y : V} {H : Set V}
    (hxH : x ∉ H) (hyH : y ∉ H) {a b : V}
    (ha : a ∈ H ∨ a = x ∨ a = y) (hb : b ∈ H ∨ b = x ∨ b = y) (hab : G.Adj a b) :
    (twoCutSwitch G x y H).Adj (Equiv.swap x y a) (Equiv.swap x y b) := by
  classical
  rw [twoCutSwitch_adj_iff_swap]; simp only [mem_sdiff_pair_swap_iff]
  simp only [sdiff_pair_eq_self hxH hyH]
  split_ifs with haH hbH
  · have hax : a ≠ x := fun h ↦ hxH (h ▸ haH); have hay : a ≠ y := fun h ↦ hyH (h ▸ haH)
    simpa [Equiv.swap_apply_of_ne_of_ne hax hay] using hab
  · have hbx : b ≠ x := fun h ↦ hxH (h ▸ hbH); have hby : b ≠ y := fun h ↦ hyH (h ▸ hbH)
    simpa [Equiv.swap_apply_of_ne_of_ne hbx hby] using hab
  · rcases ha with h | rfl | rfl
    · exact absurd h haH
    · rcases hb with h | h | rfl <;>
        first | exact absurd h hbH | exact absurd h.symm hab.ne | simpa using hab.symm
    · rcases hb with h | rfl | h <;>
        first | exact absurd h hbH | exact absurd h.symm hab.ne | simpa using hab.symm

private lemma mem_H_const_on_segment {G : SimpleGraph V} {x y : V} {H : Set V}
    (hcut : ∀ u ∈ H, ∀ v, G.Adj u v → v ∈ H ∨ v = x ∨ v = y)
    {u v : V} {w : G.Walk u v} {m : ℕ} (hm : m ≤ w.length)
    (havoid : ∀ i, 1 ≤ i → i ≤ m → w.getVert i ≠ x ∧ w.getVert i ≠ y) :
    ∀ i, 1 ≤ i → i ≤ m → (w.getVert i ∈ H ↔ w.getVert 1 ∈ H) := by
  intro i h1i him; induction i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; rfl
    · rw [← ih (by omega) (by omega)]
      have hadj := w.adj_getVert_succ (i := k) (by omega)
      have ⟨hkx, hky⟩ := havoid k (by omega) (by omega)
      have ⟨hk1x, hk1y⟩ := havoid (k + 1) (by omega) him
      exact ⟨fun hH ↦ by rcases hcut _ hH _ hadj.symm with h | h | h <;> tauto,
             fun hH ↦ by rcases hcut _ hH _ hadj with h | h | h <;> tauto⟩

private lemma cycle_mem_H_dichotomy_of_avoid_internal {G : SimpleGraph V} {x y : V} {H : Set V}
    (hcut : ∀ u ∈ H, ∀ v, G.Adj u v → v ∈ H ∨ v = x ∨ v = y)
    {u : V} {d : G.Walk u u} (hd : d.IsCycle)
    (havoid : ∀ i, 1 ≤ i → i ≤ d.length - 1 → d.getVert i ≠ x ∧ d.getVert i ≠ y) :
    (∀ z ∈ d.support, z ∉ H) ∨ (∀ z ∈ d.support, z ∈ H ∨ z = x ∨ z = y) := by
  have hd3 := hd.three_le_length
  have hseg := mem_H_const_on_segment hcut (m := d.length - 1) (by omega) havoid
  have hadj0 : G.Adj u (d.getVert 1) := by
    simpa [Walk.getVert_zero] using d.adj_getVert_succ (i := 0) (by omega)
  have hend : ∀ i, i = 0 ∨ i = d.length → d.getVert i = u :=
    fun _ h0l ↦ h0l.elim (fun h ↦ by subst h; simp) (fun h ↦ by rw [h]; simp)
  by_cases h1 : d.getVert 1 ∈ H
  · exact Or.inr fun z hz ↦ by
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      exact (em (i = 0 ∨ i = d.length)).elim
        (fun h0l ↦ by rw [hend i h0l]; exact hcut _ h1 _ hadj0.symm)
        (fun h0l ↦ Or.inl ((hseg i (by omega) (by omega)).mpr h1))
  · exact Or.inl fun z hz hH ↦ by
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      exact (em (i = 0 ∨ i = d.length)).elim (fun h0l ↦ by
        rw [hend i h0l] at hH; have ⟨h1x, h1y⟩ := havoid 1 le_rfl (by omega)
        rcases hcut _ hH _ hadj0 with h | h | h <;> tauto)
        (fun h0l ↦ h1 ((hseg i (by omega) (by omega)).mp hH))

private lemma path_mem_H_dichotomy {G : SimpleGraph V} {x y : V} {H : Set V}
    (hxH : x ∉ H) (hyH : y ∉ H)
    (hcut : ∀ u ∈ H, ∀ v, G.Adj u v → v ∈ H ∨ v = x ∨ v = y)
    {w : G.Walk x y} (hw : w.IsPath) :
    (∀ z ∈ w.support, z ≠ x → z ≠ y → z ∈ H) ∨ (∀ z ∈ w.support, z ∉ H) := by
  have hend : ∀ i, i = 0 ∨ i = w.length → w.getVert i ∉ H := fun i h0l hH ↦
    h0l.elim (fun h ↦ hxH (by subst h; simpa using hH))
      (fun h ↦ hyH (by rw [h, Walk.getVert_length] at hH; exact hH))
  by_cases hw2 : 2 ≤ w.length
  · have hav : ∀ i, 1 ≤ i → i ≤ w.length - 1 → w.getVert i ≠ x ∧ w.getVert i ≠ y := fun i h1i him ↦
      ⟨fun h ↦ by
        have := hw.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) (h.trans w.getVert_zero.symm); omega,
       fun h ↦ by
        have := hw.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) (h.trans w.getVert_length.symm); omega⟩
    have hseg := mem_H_const_on_segment hcut (m := w.length - 1) (by omega) hav
    by_cases h1 : w.getVert 1 ∈ H
    · exact Or.inl fun z hz hzx hzy ↦ by
        obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        have hi0 : i ≠ 0 := fun h ↦ hzx (by subst h; simp)
        have hil : i ≠ w.length := fun h ↦ hzy (by rw [h, Walk.getVert_length])
        exact (hseg i (by omega) (by omega)).mpr h1
    · exact Or.inr fun z hz hH ↦ by
        obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        exact (em (i = 0 ∨ i = w.length)).elim (fun h0l ↦ hend i h0l hH)
          (fun h0l ↦ h1 ((hseg i (by omega) (by omega)).mp hH))
  · exact Or.inr fun z hz hH ↦ by
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz; exact hend i (by omega) hH

/-- Under the two-cut separation hypothesis ($x, y \notin H$ and every neighbor of a vertex in $H$
lies in $H \cup \{x, y\}$), every cycle of length $k$ in $G$ yields a cycle of the same length $k$
in `twoCutSwitch G x y H`. -/
theorem exists_isCycle_length_eq_twoCutSwitch {G : SimpleGraph V} {x y : V} {H : Set V}
    (hxH : x ∉ H) (hyH : y ∉ H)
    (hcut : ∀ u ∈ H, ∀ v, G.Adj u v → v ∈ H ∨ v = x ∨ v = y)
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    ∃ (v' : V) (c' : (twoCutSwitch G x y H).Walk v' v'), c'.IsCycle ∧ c'.length = c.length := by
  classical
  by_cases hxy : x = y
  · subst hxy; rw [twoCutSwitch_same]; exact ⟨v, c, hc, rfl⟩
  let Goal := ∃ (v' : V) (c' : (twoCutSwitch G x y H).Walk v' v'), c'.IsCycle ∧ c'.length = c.length
  have hadj_out : ∀ a b : V, a ∉ H → b ∉ H → G.Adj a b → (twoCutSwitch G x y H).Adj a b :=
    fun a b ha hb hab ↦ by
      rw [twoCutSwitch_adj_iff_swap]; simp [sdiff_pair_eq_self hxH hyH, ha, hb, hab]
  have hcase_out : (∀ z ∈ c.support, z ∉ H) → Goal := fun hout ↦
    ⟨v, walkMapOn id c (fun a ha b hb hab ↦ hadj_out a b (hout a ha) (hout b hb) hab),
      walkMapOn_isCycle Function.injective_id hc _, walkMapOn_length _ _ _⟩
  have hcase_in : (∀ z ∈ c.support, z ∈ H ∨ z = x ∨ z = y) → Goal := fun hin ↦
    ⟨Equiv.swap x y v, walkMapOn (Equiv.swap x y) c
        (fun a ha b hb hab ↦ twoCutSwitch_adj_swap_in hxH hyH (hin a ha) (hin b hb) hab),
      walkMapOn_isCycle (Equiv.swap x y).injective hc _, walkMapOn_length _ _ _⟩
  have hrot : ∀ (u : V) (hu : u ∈ c.support),
      (∀ i, 1 ≤ i → i ≤ (c.rotate u hu).length - 1 →
        (c.rotate u hu).getVert i ≠ x ∧ (c.rotate u hu).getVert i ≠ y) → Goal :=
    fun u hu hav ↦ (cycle_mem_H_dichotomy_of_avoid_internal hcut (hc.rotate hu) hav).elim
      (fun hout ↦ hcase_out fun z hz ↦ hout z ((Walk.mem_support_rotate_iff c u hu).mpr hz))
      (fun hin ↦ hcase_in fun z hz ↦ hin z ((Walk.mem_support_rotate_iff c u hu).mpr hz))
  by_cases hx : x ∈ c.support
  · by_cases hy : y ∈ c.support
    · let c₁ : G.Walk x x := c.rotate x hx; have hc₁ : c₁.IsCycle := hc.rotate hx
      have hy₁ : y ∈ c₁.support := (Walk.mem_support_rotate_iff c x hx).mpr hy
      let p : G.Walk x y := c₁.takeUntil y hy₁; let q : G.Walk x y := (c₁.dropUntil y hy₁).reverse
      have hp : p.IsPath := hc₁.isPath_takeUntil hy₁
      have hq : q.IsPath := (((Walk.take_spec c₁ hy₁).symm ▸ hc₁).isPath_of_append_right
        (Walk.not_nil_of_ne hxy)).reverse
      have hpq_len : p.length + q.length = c.length := by
        have hspec := congrArg Walk.length (Walk.take_spec c₁ hy₁)
        rw [Walk.length_append] at hspec
        simpa [c₁, p, q, Walk.length_reverse, Walk.length_rotate] using hspec
      have hmixed : ∀ {w₁ w₂ : G.Walk x y}, w₁.IsPath → w₂.IsPath →
          w₁.length + w₂.length = c.length →
          (∀ z ∈ w₁.support, z ≠ x → z ≠ y → z ∈ H) → (∀ z ∈ w₂.support, z ∉ H) → Goal :=
        fun {w₁ w₂} hw₁ hw₂ hlen hw1in hw2out ↦ by
        have h1in' : ∀ z ∈ w₁.support, z ∈ H ∨ z = x ∨ z = y := fun z hz ↦
          (em (z = x)).elim (Or.inr ∘ Or.inl) fun hzx ↦
            (em (z = y)).elim (Or.inr ∘ Or.inr) fun hzy ↦ Or.inl (hw1in z hz hzx hzy)
        let w₁' : (twoCutSwitch G x y H).Walk y x := (walkMapOn (Equiv.swap x y) w₁ fun a ha b hb
            hab ↦ twoCutSwitch_adj_swap_in hxH hyH (h1in' a ha) (h1in' b hb) hab).copy
          (Equiv.swap_apply_left x y) (Equiv.swap_apply_right x y)
        let w₂' : (twoCutSwitch G x y H).Walk x y :=
          walkMapOn id w₂ (fun a ha b hb hab ↦ hadj_out a b (hw2out a ha) (hw2out b hb) hab)
        have hw₁'_path : w₁'.reverse.IsPath :=
          ((Walk.isPath_copy ..).mpr (walkMapOn_isPath (Equiv.swap x y).injective hw₁ _)).reverse
        have hw₂'_path : w₂'.IsPath := walkMapOn_isPath Function.injective_id hw₂ _
        have hdisj' : ∀ z ∈ w₁'.reverse.support, z ∈ w₂'.support → z = x ∨ z = y := by
          intro z hz1 hz2
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy, walkMapOn_support,
            List.mem_map] at hz1
          rw [walkMapOn_support, List.map_id] at hz2
          rcases hz1 with ⟨a, ha, rfl⟩
          exact (em (a = x)).elim (fun h ↦ Or.inr (by rw [h, Equiv.swap_apply_left])) fun hax ↦
            (em (a = y)).elim (fun h ↦ Or.inl (by rw [h, Equiv.swap_apply_right])) fun hay ↦
              absurd (hw1in a ha hax hay)
                (hw2out a (by rwa [Equiv.swap_apply_of_ne_of_ne hax hay] at hz2))
        have hlen_sum : w₁'.length + w₂'.length = c.length := by
          simp [w₁', w₂', Walk.length_copy, walkMapOn_length, hlen]
        have hne' : w₁'.reverse ≠ w₂' := fun heq ↦ by
          have h1l := congrArg Walk.length heq; have h3 := hc.three_le_length
          rw [Walk.length_reverse] at h1l
          exact ne_of_two_le_length_of_internallyDisjoint hw₁'_path
            (by rw [Walk.length_reverse]; omega) hdisj' heq
        exact ⟨x, w₁'.reverse.append w₂'.reverse,
          isCycle_append_reverse_of_internallyDisjoint hxy hw₁'_path hw₂'_path hne' hdisj',
          by rw [Walk.length_append, Walk.length_reverse, Walk.length_reverse, hlen_sum]⟩
      have hc₁_mem : ∀ z ∈ c.support, z ∈ p.support ∨ z ∈ q.support := fun z hz ↦ by
        have hz₁ : z ∈ c₁.support := (Walk.mem_support_rotate_iff c x hx).mpr hz
        rw [← (Walk.take_spec c₁ hy₁ : p.append (c₁.dropUntil y hy₁) = c₁),
          Walk.mem_support_append_iff] at hz₁
        exact hz₁.imp_right fun hzq ↦ by simpa [q, Walk.support_reverse] using hzq
      rcases path_mem_H_dichotomy hxH hyH hcut hp with hpin | hpout <;>
        rcases path_mem_H_dichotomy hxH hyH hcut hq with hqin | hqout
      · exact hcase_in fun z hz ↦ (em (z = x)).elim (Or.inr ∘ Or.inl) fun hzx ↦
          (em (z = y)).elim (Or.inr ∘ Or.inr) fun hzy ↦
            Or.inl ((hc₁_mem z hz).elim (fun h ↦ hpin z h hzx hzy) (fun h ↦ hqin z h hzx hzy))
      · exact hmixed hp hq hpq_len hpin hqout
      · exact hmixed hq hp (by omega) hqin hpout
      · exact hcase_out fun z hz ↦ (hc₁_mem z hz).elim (hpout z) (hqout z)
    · exact hrot x hx fun i h1i him ↦
        ⟨fun h ↦ by have := ((hc.rotate hx).getVert_endpoint_iff (by omega)).mp h; omega,
         fun h ↦ hy ((Walk.mem_support_rotate_iff c x hx).mp
           (h ▸ Walk.getVert_mem_support (c.rotate x hx) i))⟩
  · by_cases hy : y ∈ c.support
    · exact hrot y hy fun i h1i him ↦
        ⟨fun h ↦ hx ((Walk.mem_support_rotate_iff c y hy).mp
           (h ▸ Walk.getVert_mem_support (c.rotate y hy) i)),
         fun h ↦ by have := ((hc.rotate hy).getVert_endpoint_iff (by omega)).mp h; omega⟩
    · exact (cycle_mem_H_dichotomy_of_avoid_internal hcut hc fun i _ _ ↦
        ⟨fun h ↦ hx (h ▸ Walk.getVert_mem_support c i),
         fun h ↦ hy (h ▸ Walk.getVert_mem_support c i)⟩).elim hcase_out hcase_in

/-- Under the two-cut separation hypothesis, `twoCutSwitch G x y H` contains a cycle of length
divisible by $4$ if and only if $G$ does. -/
theorem hasCycleDivFour_twoCutSwitch_iff {G : SimpleGraph V} {x y : V} {H : Set V}
    (hxH : x ∉ H) (hyH : y ∉ H)
    (hcut : ∀ u ∈ H, ∀ v, G.Adj u v → v ∈ H ∨ v = x ∨ v = y) :
    HasCycleDivFour (twoCutSwitch G x y H) ↔ HasCycleDivFour G := by
  classical
  have hcut' : ∀ u ∈ H, ∀ v, (twoCutSwitch G x y H).Adj u v → v ∈ H ∨ v = x ∨ v = y := fun u hu
      v huv ↦ (em (v = x)).elim (Or.inr ∘ Or.inl) fun hvx ↦
    (em (v = y)).elim (Or.inr ∘ Or.inr) fun hvy ↦ by
      have hu' : u ∈ H \ {x, y} := ⟨hu, by rintro (rfl | rfl) <;> tauto⟩
      rw [twoCutSwitch_adj_iff_swap, ite_eq_left hu', Equiv.swap_apply_of_ne_of_ne hvx hvy] at huv
      exact hcut u hu v huv
  exact ⟨fun ⟨_, _, hc, hdvd⟩ ↦ by
      obtain ⟨v', c', hc', hlen⟩ := exists_isCycle_length_eq_twoCutSwitch hxH hyH hcut' hc
      exact twoCutSwitch_twoCutSwitch G x y H ▸ ⟨v', c', hc', hlen ▸ hdvd⟩,
    fun ⟨_, _, hc, hdvd⟩ ↦ by
      obtain ⟨v', c', hc', hlen⟩ := exists_isCycle_length_eq_twoCutSwitch hxH hyH hcut hc
      exact ⟨v', c', hc', hlen ▸ hdvd⟩⟩

end TwoCutSwitch

end Papers.arxiv_2312_09999
