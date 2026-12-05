module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad B. Ebrahimi, Alireza Tofighi
   Mohammadi, Fatemeh Kermani, "Differentially Private All-Pairs Shortest Distances for Low
   Tree-Width Graphs", arXiv:2306.05916, https://arxiv.org/abs/2306.05916. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05916.ShortcutPlan

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensitivity and Bounded-Hop Distance Preservation of the Shortcut Graph (Lemmas 3–5)

This module proves the core analytical properties of Algorithms 1–2 (`ComputeEdges` and
`ConstructGraph`) from Section 5 and the Appendix of Ebrahimi, Tofighi Mohammadi, and Kermani,
*Differentially Private All-Pairs Shortest Distances for Low Tree-Width Graphs*
(`arXiv:2306.05916`):

* `constructGraph_l1_sensitivity` (**Lemma 3**, `lemma:sensitiviy-of-algorithm-is-low`):
  `ℓ₁`-sensitivity bound `O((|V₀| + p) * p * log² |V| + p²)` (and `0` when `p = 0`).
* `distance_preservation_some_pair` (**Lemma 4**, `lemma:FewToAllShortcuts-Length-on-v0S`):
  exact `max(2, ⌊log_{1.5} |V|⌋)`-hop distance preservation from `V₀ ∪ S` to `V`.
* `distance_preservation_all_pairs` (**Lemma 5**, `lemma:Gprime-and-G-APSD-is-same`):
  exact `2 * max(2, ⌊log_{1.5} |V|⌋)`-hop all-pairs distance preservation.
-/

public section

namespace Papers.arxiv_2306_05916

open SimpleGraph
open scoped BigOperators

section FoldrHelpers

variable {V : Type*}

private lemma le_foldr_max {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) {x : α}, x ∈ l → f x ≤ (l.map f).foldr max 0
  | [], _, h => (List.not_mem_nil h).elim
  | a :: t, x, h => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_max f t hx).trans (le_max_right _ _)

private lemma foldr_union_mem {α : Type*} [DecidableEq V] (f : α → Finset (Sym2 V)) (e : Sym2 V) :
    ∀ l : List α, e ∈ l.foldr (fun ch acc => f ch ∪ acc) ∅ ↔ ∃ ch ∈ l, e ∈ f ch
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons]
    rw [foldr_union_mem f e t]
    constructor
    · rintro (h | ⟨ch, hmem, he⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨ch, Or.inr hmem, he⟩
    · rintro ⟨ch, rfl | hmem, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨ch, hmem, he⟩

private lemma foldr_min_ne_top (f : ShortcutPlan V → WithTop ℝ) :
    ∀ l : List (ShortcutPlan V),
      l.foldr (fun ch acc => min (f ch) acc) ⊤ ≠ ⊤ ↔ ∃ ch ∈ l, f ch ≠ ⊤
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, ne_eq, min_eq_top, not_and_or, List.mem_cons]
    rw [← ne_eq, ← ne_eq, foldr_min_ne_top f t]
    constructor
    · rintro (h | ⟨ch, hmem, hf⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨ch, Or.inr hmem, hf⟩
    · rintro ⟨ch, rfl | hmem, hf⟩
      · exact Or.inl hf
      · exact Or.inr ⟨ch, hmem, hf⟩

private lemma foldr_min_le (f : ShortcutPlan V → WithTop ℝ) :
    ∀ (l : List (ShortcutPlan V)) {ch : ShortcutPlan V}, ch ∈ l →
      l.foldr (fun c acc => min (f c) acc) ⊤ ≤ f ch
  | [], _, h => (List.not_mem_nil h).elim
  | a :: t, ch, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (foldr_min_le f t hmem)

private lemma le_foldr_min (f : ShortcutPlan V → WithTop ℝ) (b : WithTop ℝ) :
    ∀ (l : List (ShortcutPlan V)), (∀ ch ∈ l, b ≤ f ch) →
      b ≤ l.foldr (fun c acc => min (f c) acc) ⊤
  | [], _ => le_top
  | a :: t, h => by
    simp only [List.foldr_cons]
    exact le_min (h a List.mem_cons_self)
      (le_foldr_min f b t fun ch hmem => h ch (List.mem_cons_of_mem a hmem))

end FoldrHelpers

section Sensitivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Auxiliary difference on `WithTop ℝ` returning `|a - b|` when both are finite and `0`
otherwise. -/
private def withTopAbsDiff : WithTop ℝ → WithTop ℝ → ℝ
  | some a, some b => |a - b|
  | _, _ => 0

private lemma withTopAbsDiff_nonneg : ∀ x y : WithTop ℝ, 0 ≤ withTopAbsDiff x y
  | some _, some _ => abs_nonneg _
  | some _, none => le_rfl
  | none, some _ => le_rfl
  | none, none => le_rfl

private lemma withTopAbsDiff_min_le {a₁ a₂ b₁ b₂ : WithTop ℝ}
    (ha : a₁ = ⊤ ↔ a₂ = ⊤) (hb : b₁ = ⊤ ↔ b₂ = ⊤) :
    withTopAbsDiff (min a₁ b₁) (min a₂ b₂) ≤ withTopAbsDiff a₁ a₂ + withTopAbsDiff b₁ b₂ := by
  cases a₁ with
  | top =>
    have ha2 : a₂ = ⊤ := ha.mp rfl
    subst ha2
    simp only [min_eq_right le_top, withTopAbsDiff, zero_add]
    exact le_rfl
  | coe r₁ =>
    cases a₂ with
    | top => exact (WithTop.coe_ne_top (ha.mpr rfl)).elim
    | coe r₂ =>
      cases b₁ with
      | top =>
        have hb2 : b₂ = ⊤ := hb.mp rfl
        subst hb2
        simp only [min_eq_left le_top, withTopAbsDiff, add_zero]
        exact le_rfl
      | coe s₁ =>
        cases b₂ with
        | top => exact (WithTop.coe_ne_top (hb.mpr rfl)).elim
        | coe s₂ =>
          change |min r₁ s₁ - min r₂ s₂| ≤ |r₁ - r₂| + |s₁ - s₂|
          rw [abs_sub_le_iff]
          constructor
          · rcases min_cases r₂ s₂ with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]
              have h1 : min r₁ s₁ ≤ r₁ := min_le_left _ _
              have h2 : r₁ - r₂ ≤ |r₁ - r₂| := le_abs_self _
              have h3 : 0 ≤ |s₁ - s₂| := abs_nonneg _
              linarith
            · rw [hmin]
              have h1 : min r₁ s₁ ≤ s₁ := min_le_right _ _
              have h2 : s₁ - s₂ ≤ |s₁ - s₂| := le_abs_self _
              have h3 : 0 ≤ |r₁ - r₂| := abs_nonneg _
              linarith
          · rcases min_cases r₁ s₁ with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]
              have h1 : min r₂ s₂ ≤ r₂ := min_le_left _ _
              have h2 : r₂ - r₁ ≤ |r₁ - r₂| := by rw [abs_sub_comm]; exact le_abs_self _
              have h3 : 0 ≤ |s₁ - s₂| := abs_nonneg _
              linarith
            · rw [hmin]
              have h1 : min r₂ s₂ ≤ s₂ := min_le_right _ _
              have h2 : s₂ - s₁ ≤ |s₁ - s₂| := by rw [abs_sub_comm]; exact le_abs_self _
              have h3 : 0 ≤ |r₁ - r₂| := abs_nonneg _
              linarith

omit [Fintype V] [DecidableEq V] in
private lemma withTopAbsDiff_foldr_min_le (f₁ f₂ : ShortcutPlan V → WithTop ℝ) :
    ∀ (l : List (ShortcutPlan V)),
      (∀ ch ∈ l, f₁ ch = ⊤ ↔ f₂ ch = ⊤) →
      withTopAbsDiff (l.foldr (fun ch acc => min (f₁ ch) acc) ⊤)
        (l.foldr (fun ch acc => min (f₂ ch) acc) ⊤) ≤
      (l.map fun ch => withTopAbsDiff (f₁ ch) (f₂ ch)).sum
  | [], _ => by simp [withTopAbsDiff]
  | a :: t, h => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have ht : ∀ ch ∈ t, f₁ ch = ⊤ ↔ f₂ ch = ⊤ :=
      fun ch hmem => h ch (List.mem_cons_of_mem a hmem)
    have htop : t.foldr (fun ch acc => min (f₁ ch) acc) ⊤ = ⊤ ↔
        t.foldr (fun ch acc => min (f₂ ch) acc) ⊤ = ⊤ := by
      rw [← not_iff_not, ← ne_eq, ← ne_eq, foldr_min_ne_top, foldr_min_ne_top]
      exact ⟨fun ⟨ch, hmem, hne⟩ => ⟨ch, hmem, fun h2 => hne ((ht ch hmem).mpr h2)⟩,
             fun ⟨ch, hmem, hne⟩ => ⟨ch, hmem, fun h1 => hne ((ht ch hmem).mp h1)⟩⟩
    calc withTopAbsDiff (min (f₁ a) (t.foldr (fun ch acc => min (f₁ ch) acc) ⊤))
            (min (f₂ a) (t.foldr (fun ch acc => min (f₂ ch) acc) ⊤))
        ≤ withTopAbsDiff (f₁ a) (f₂ a) +
            withTopAbsDiff (t.foldr (fun ch acc => min (f₁ ch) acc) ⊤)
              (t.foldr (fun ch acc => min (f₂ ch) acc) ⊤) :=
          withTopAbsDiff_min_le (h a List.mem_cons_self) htop
      _ ≤ withTopAbsDiff (f₁ a) (f₂ a) +
            (t.map fun ch => withTopAbsDiff (f₁ ch) (f₂ ch)).sum :=
          add_le_add le_rfl (withTopAbsDiff_foldr_min_le f₁ f₂ t ht)

private lemma sum_list_map_sum {α β : Type*} (s : Finset α) (l : List β) (f : β → α → ℝ) :
    ∑ x ∈ s, (l.map fun b => f b x).sum = (l.map fun b => ∑ x ∈ s, f b x).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

omit [DecidableEq V] in
private lemma l1_sum_edgeDisjoint_children {H : SimpleGraph V}
    (w₁ w₂ : Sym2 V → ℝ) :
    ∀ (l : List (ShortcutPlan V)),
      (∀ ch ∈ l, ch.graph ≤ H) →
      l.Pairwise (fun ch₁ ch₂ => ∀ u v : V, ¬ (ch₁.graph.Adj u v ∧ ch₂.graph.Adj u v)) →
      (l.map fun ch => ∑ e ∈ graphEdgeFinset ch.graph, |w₁ e - w₂ e|).sum ≤
        ∑ e ∈ graphEdgeFinset H, |w₁ e - w₂ e| := by
  classical
  intro l hle hpw
  simp only [graphEdgeFinset_eq_edgeFinset]
  suffices h : ∀ (l : List (ShortcutPlan V)),
      (∀ ch ∈ l, ch.graph ≤ H) →
      l.Pairwise (fun ch₁ ch₂ => ∀ u v : V, ¬ (ch₁.graph.Adj u v ∧ ch₂.graph.Adj u v)) →
      (l.map fun ch => ∑ e ∈ ch.graph.edgeFinset, |w₁ e - w₂ e|).sum =
        ∑ e ∈ l.foldr (fun ch acc => ch.graph.edgeFinset ∪ acc) ∅, |w₁ e - w₂ e| ∧
      l.foldr (fun ch acc => ch.graph.edgeFinset ∪ acc) ∅ ⊆ H.edgeFinset by
    obtain ⟨heq, hsub⟩ := h l hle hpw
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
    intro hle hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨ht_eq, ht_sub⟩ := ih (fun ch hmem => hle ch (List.mem_cons_of_mem a hmem)) hpw.2
    have hdisj : Disjoint a.graph.edgeFinset
        (t.foldr (fun ch acc => ch.graph.edgeFinset ∪ acc) ∅) := by
      rw [Finset.disjoint_left]
      intro e hea het
      rw [foldr_union_mem] at het
      obtain ⟨ch, hch, hech⟩ := het
      induction e using Sym2.ind with
      | _ u v =>
        exact hpw.1 ch hch u v ⟨mem_edgeFinset.mp hea, mem_edgeFinset.mp hech⟩
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.sum_union hdisj, ht_eq]
    · simp only [List.foldr_cons]
      refine Finset.union_subset ?_ ht_sub
      intro e he
      induction e using Sym2.ind with
      | _ u v => exact mem_edgeFinset.mpr (hle a List.mem_cons_self (mem_edgeFinset.mp he))

private lemma shortcutWeightTop_l1_bound {p : ℕ} :
    ∀ {plan : ShortcutPlan V}, plan.Valid p →
      ∀ {w₁ w₂ : Sym2 V → ℝ},
        (∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w₁ s(a, b)) →
        (∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w₂ s(a, b)) →
        ∑ e ∈ plan.shortcutEdges,
          withTopAbsDiff (plan.shortcutWeightTop w₁ e) (plan.shortcutWeightTop w₂ e) ≤
        ((36 * (p + 1) ^ 2 +
            (plan.depth - 1) * (plan.startSet.card + plan.depth * (p + 1)) * (p + 1) : ℕ) : ℝ) *
          ∑ e ∈ graphEdgeFinset plan.graph, |w₁ e - w₂ e|
  | .leaf A H V₀, hval, w₁, w₂, hw₁, hw₂ => by
    classical
    rw [graphEdgeFinset_eq_edgeFinset]
    rw [ShortcutPlan.valid_leaf_iff] at hval
    obtain ⟨hAcard, _, _⟩ := hval
    simp only [ShortcutPlan.graph_leaf] at hw₁ hw₂ ⊢
    have hsum_le : ∑ e ∈ leafShortcutPairs A H,
        withTopAbsDiff (ShortcutPlan.shortcutWeightTop w₁ e (.leaf A H V₀))
          (ShortcutPlan.shortcutWeightTop w₂ e (.leaf A H V₀)) ≤
        ((leafShortcutPairs A H).card : ℝ) * ∑ e ∈ H.edgeFinset, |w₁ e - w₂ e| := by
      calc ∑ e ∈ leafShortcutPairs A H,
            withTopAbsDiff (ShortcutPlan.shortcutWeightTop w₁ e (.leaf A H V₀))
              (ShortcutPlan.shortcutWeightTop w₂ e (.leaf A H V₀))
          ≤ ∑ _e ∈ leafShortcutPairs A H, ∑ e' ∈ H.edgeFinset, |w₁ e' - w₂ e'| := by
            refine Finset.sum_le_sum fun e he => ?_
            simp only [ShortcutPlan.shortcutWeightTop_leaf, he, ↓reduceIte, withTopAbsDiff]
            exact abs_vertexDist_sub_le hw₁ hw₂ (mem_leafShortcutPairs_reachable he)
        _ = ((leafShortcutPairs A H).card : ℝ) * ∑ e' ∈ H.edgeFinset, |w₁ e' - w₂ e'| := by
            simp [Finset.sum_const]
    have hcard_le : (leafShortcutPairs A H).card ≤ 36 * (p + 1) ^ 2 := by
      have h1 := card_leafShortcutPairs_le A H
      have h2 : A.card * A.card ≤ (6 * (p + 1)) * (6 * (p + 1)) := Nat.mul_le_mul hAcard hAcard
      have h3 : (6 * (p + 1)) * (6 * (p + 1)) = 36 * (p + 1) ^ 2 := by ring
      omega
    have hnn : 0 ≤ ∑ e ∈ H.edgeFinset, |w₁ e - w₂ e| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hG_edges : (ShortcutPlan.leaf A H V₀).graph.edgeFinset = H.edgeFinset := by
      ext e; simp
    have hcard_le_real : ((leafShortcutPairs A H).card : ℝ) ≤ ((36 * (p + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    simp only [ShortcutPlan.shortcutEdges_leaf, ShortcutPlan.depth_leaf, Nat.sub_self, zero_mul,
      add_zero]
    rw [hG_edges]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le_real hnn)
  | .branch A H V₀ S children, hval, w₁, w₂, hw₁, hw₂ => by
    classical
    rw [graphEdgeFinset_eq_edgeFinset]
    rw [ShortcutPlan.valid_branch_iff] at hval
    obtain ⟨hbig, _, _, _, hScard, hch, hpw, hcomp, _⟩ := hval
    simp only [ShortcutPlan.graph_branch] at hw₁ hw₂ ⊢
    set d := (ShortcutPlan.branch A H V₀ S children).depth
    set ΔH : ℝ := ∑ e ∈ H.edgeFinset, |w₁ e - w₂ e|
    have hΔH_nn : 0 ≤ ΔH := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpt : ∀ e : Sym2 V,
        withTopAbsDiff (ShortcutPlan.shortcutWeightTop w₁ e (.branch A H V₀ S children))
          (ShortcutPlan.shortcutWeightTop w₂ e (.branch A H V₀ S children)) ≤
        (if e ∈ branchShortcutPairs H V₀ S then
            |H.vertexDist w₁ e.out.1 e.out.2 - H.vertexDist w₂ e.out.1 e.out.2| else 0) +
        (children.map fun ch =>
            withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e)).sum := by
      intro e
      simp only [ShortcutPlan.shortcutWeightTop_branch]
      have hloc_top : (if e ∈ branchShortcutPairs H V₀ S then
            (H.vertexDist w₁ e.out.1 e.out.2 : WithTop ℝ) else ⊤) = ⊤ ↔
          (if e ∈ branchShortcutPairs H V₀ S then
            (H.vertexDist w₂ e.out.1 e.out.2 : WithTop ℝ) else ⊤) = ⊤ := by
        by_cases he : e ∈ branchShortcutPairs H V₀ S <;> simp [he]
      have hch_top : ∀ ch ∈ children,
          ch.shortcutWeightTop w₁ e = ⊤ ↔ ch.shortcutWeightTop w₂ e = ⊤ := by
        intro ch _
        rw [← not_iff_not, ← ne_eq, ← ne_eq,
          ch.shortcutWeightTop_ne_top_iff w₁ e, ch.shortcutWeightTop_ne_top_iff w₂ e]
      have hfold_top :
          children.foldr (fun ch acc => min (ch.shortcutWeightTop w₁ e) acc) ⊤ = ⊤ ↔
          children.foldr (fun ch acc => min (ch.shortcutWeightTop w₂ e) acc) ⊤ = ⊤ := by
        rw [← not_iff_not, ← ne_eq, ← ne_eq, foldr_min_ne_top, foldr_min_ne_top]
        exact ⟨fun ⟨ch, hmem, hne⟩ => ⟨ch, hmem, fun h2 => hne ((hch_top ch hmem).mpr h2)⟩,
               fun ⟨ch, hmem, hne⟩ => ⟨ch, hmem, fun h1 => hne ((hch_top ch hmem).mp h1)⟩⟩
      calc withTopAbsDiff _ _
          ≤ withTopAbsDiff
              (if e ∈ branchShortcutPairs H V₀ S then
                (H.vertexDist w₁ e.out.1 e.out.2 : WithTop ℝ) else ⊤)
              (if e ∈ branchShortcutPairs H V₀ S then
                (H.vertexDist w₂ e.out.1 e.out.2 : WithTop ℝ) else ⊤) +
            withTopAbsDiff
              (children.foldr (fun ch acc => min (ch.shortcutWeightTop w₁ e) acc) ⊤)
              (children.foldr (fun ch acc => min (ch.shortcutWeightTop w₂ e) acc) ⊤) :=
            withTopAbsDiff_min_le hloc_top hfold_top
        _ ≤ _ := by
            have hloc_eq : withTopAbsDiff
                (if e ∈ branchShortcutPairs H V₀ S then
                  (H.vertexDist w₁ e.out.1 e.out.2 : WithTop ℝ) else ⊤)
                (if e ∈ branchShortcutPairs H V₀ S then
                  (H.vertexDist w₂ e.out.1 e.out.2 : WithTop ℝ) else ⊤) =
                if e ∈ branchShortcutPairs H V₀ S then
                  |H.vertexDist w₁ e.out.1 e.out.2 - H.vertexDist w₂ e.out.1 e.out.2| else 0 := by
              by_cases he : e ∈ branchShortcutPairs H V₀ S <;> simp [he, withTopAbsDiff]
            rw [hloc_eq]
            exact add_le_add le_rfl (withTopAbsDiff_foldr_min_le _ _ children hch_top)
    set E_all := (ShortcutPlan.branch A H V₀ S children).shortcutEdges
    have hsum_split : ∑ e ∈ E_all,
        withTopAbsDiff (ShortcutPlan.shortcutWeightTop w₁ e (.branch A H V₀ S children))
          (ShortcutPlan.shortcutWeightTop w₂ e (.branch A H V₀ S children)) ≤
        (∑ e ∈ branchShortcutPairs H V₀ S,
          |H.vertexDist w₁ e.out.1 e.out.2 - H.vertexDist w₂ e.out.1 e.out.2|) +
        (children.map fun ch =>
          ∑ e ∈ ch.shortcutEdges,
            withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e)).sum := by
      calc ∑ e ∈ E_all,
            withTopAbsDiff (ShortcutPlan.shortcutWeightTop w₁ e (.branch A H V₀ S children))
              (ShortcutPlan.shortcutWeightTop w₂ e (.branch A H V₀ S children))
          ≤ ∑ e ∈ E_all,
              ((if e ∈ branchShortcutPairs H V₀ S then
                  |H.vertexDist w₁ e.out.1 e.out.2 - H.vertexDist w₂ e.out.1 e.out.2| else 0) +
               (children.map fun ch =>
                  withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e)).sum) :=
            Finset.sum_le_sum fun e _ => hpt e
        _ = (∑ e ∈ E_all, if e ∈ branchShortcutPairs H V₀ S then
                |H.vertexDist w₁ e.out.1 e.out.2 - H.vertexDist w₂ e.out.1 e.out.2| else 0) +
            ∑ e ∈ E_all, (children.map fun ch =>
                withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e)).sum :=
            Finset.sum_add_distrib
        _ = (∑ e ∈ branchShortcutPairs H V₀ S,
                |H.vertexDist w₁ e.out.1 e.out.2 - H.vertexDist w₂ e.out.1 e.out.2|) +
            (children.map fun ch => ∑ e ∈ E_all,
                withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e)).sum := by
            congr 1
            · rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext e; simp [E_all]
            · exact sum_list_map_sum E_all children
                (fun ch e => withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e))
        _ = (∑ e ∈ branchShortcutPairs H V₀ S,
                |H.vertexDist w₁ e.out.1 e.out.2 - H.vertexDist w₂ e.out.1 e.out.2|) +
            (children.map fun ch => ∑ e ∈ ch.shortcutEdges,
                withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e)).sum := by
            congr 1
            refine congrArg List.sum (List.map_congr_left fun ch hmem => ?_)
            have hsub : ch.shortcutEdges ⊆ E_all := by
              intro e he
              simp only [E_all, ShortcutPlan.shortcutEdges_branch, Finset.mem_union]
              right; rw [foldr_union_mem]; exact ⟨ch, hmem, he⟩
            symm
            refine Finset.sum_subset hsub fun e _ henot => ?_
            have htop1 : ch.shortcutWeightTop w₁ e = ⊤ :=
              not_not.mp fun hne => henot ((ch.shortcutWeightTop_ne_top_iff w₁ e).mp hne)
            have htop2 : ch.shortcutWeightTop w₂ e = ⊤ :=
              not_not.mp fun hne => henot ((ch.shortcutWeightTop_ne_top_iff w₂ e).mp hne)
            simp [htop1, htop2, withTopAbsDiff]
    have hloc_bound : ∑ e ∈ branchShortcutPairs H V₀ S,
        |H.vertexDist w₁ e.out.1 e.out.2 - H.vertexDist w₂ e.out.1 e.out.2| ≤
        (((V₀.card + (p + 1)) * (p + 1) : ℕ) : ℝ) * ΔH := by
      have h1 : ∑ e ∈ branchShortcutPairs H V₀ S,
          |H.vertexDist w₁ e.out.1 e.out.2 - H.vertexDist w₂ e.out.1 e.out.2| ≤
          ((branchShortcutPairs H V₀ S).card : ℝ) * ΔH := by
        calc _ ≤ ∑ _e ∈ branchShortcutPairs H V₀ S, ΔH :=
              Finset.sum_le_sum fun e he =>
                abs_vertexDist_sub_le hw₁ hw₂ (mem_branchShortcutPairs_reachable he)
          _ = ((branchShortcutPairs H V₀ S).card : ℝ) * ΔH := by simp [Finset.sum_const]
      have hcard_le : (branchShortcutPairs H V₀ S).card ≤ (V₀.card + (p + 1)) * (p + 1) := by
        calc (branchShortcutPairs H V₀ S).card
            ≤ (V₀.card + S.card) * S.card := card_branchShortcutPairs_le H V₀ S
          _ ≤ (V₀.card + (p + 1)) * (p + 1) :=
              Nat.mul_le_mul (Nat.add_le_add_left hScard _) hScard
      exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hΔH_nn)
    let Bchild : ℕ :=
      36 * (p + 1) ^ 2 + (d - 2) * (V₀.card + (p + 1) + (d - 1) * (p + 1)) * (p + 1)
    have hch_bound : (children.map fun ch =>
        ∑ e ∈ ch.shortcutEdges,
          withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e)).sum ≤
        (Bchild : ℝ) * ΔH := by
      have hterm : ∀ ch ∈ children,
          ∑ e ∈ ch.shortcutEdges,
            withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e) ≤
          (Bchild : ℝ) * ∑ e ∈ ch.graph.edgeFinset, |w₁ e - w₂ e| := by
        intro ch hmem
        have hch_info := hch ch hmem
        have hw1_ch : ∀ ⦃a b : V⦄, ch.graph.Adj a b → 0 ≤ w₁ s(a, b) :=
          fun _ _ hab => hw₁ (hch_info.2.2.2.2.1 hab)
        have hw2_ch : ∀ ⦃a b : V⦄, ch.graph.Adj a b → 0 ≤ w₂ s(a, b) :=
          fun _ _ hab => hw₂ (hch_info.2.2.2.2.1 hab)
        have hih := shortcutWeightTop_l1_bound hch_info.1 hw1_ch hw2_ch
        rw [graphEdgeFinset_eq_edgeFinset] at hih
        have hch_d : ch.depth ≤ d - 1 := by
          have := le_foldr_max ShortcutPlan.depth children hmem
          simp only [d, ShortcutPlan.depth_branch]; omega
        have hch_s : ch.startSet.card ≤ V₀.card + (p + 1) := by
          rw [hch_info.2.2.2.2.2]
          calc (ch.activeVerts ∩ (V₀ ∪ S)).card
              ≤ (V₀ ∪ S).card := Finset.card_le_card Finset.inter_subset_right
            _ ≤ V₀.card + S.card := Finset.card_union_le _ _
            _ ≤ V₀.card + (p + 1) := Nat.add_le_add_left hScard _
        have hcoeff : 36 * (p + 1) ^ 2 +
            (ch.depth - 1) * (ch.startSet.card + ch.depth * (p + 1)) * (p + 1) ≤ Bchild := by
          dsimp only [Bchild]
          refine Nat.add_le_add_left ?_ _
          refine Nat.mul_le_mul_right _ ?_
          exact Nat.mul_le_mul (by omega)
            (Nat.add_le_add hch_s (Nat.mul_le_mul_right _ hch_d))
        have hnn_ch : 0 ≤ ∑ e ∈ ch.graph.edgeFinset, |w₁ e - w₂ e| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        exact hih.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcoeff) hnn_ch)
      have hlist_le : ∀ (l : List (ShortcutPlan V)) (f g : ShortcutPlan V → ℝ),
          (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg a List.mem_cons_self)
            (ih fun x hx => hfg x (List.mem_cons_of_mem a hx))
      have hmul_sum : ∀ (l : List (ShortcutPlan V)) (c : ℝ) (g : ShortcutPlan V → ℝ),
          (l.map fun x => c * g x).sum = c * (l.map g).sum := by
        intro l c g
        induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
      calc (children.map fun ch => ∑ e ∈ ch.shortcutEdges,
              withTopAbsDiff (ch.shortcutWeightTop w₁ e) (ch.shortcutWeightTop w₂ e)).sum
          ≤ (children.map fun ch =>
              (Bchild : ℝ) * ∑ e ∈ ch.graph.edgeFinset, |w₁ e - w₂ e|).sum :=
            hlist_le children _ _ hterm
        _ = (Bchild : ℝ) * (children.map fun ch =>
              ∑ e ∈ ch.graph.edgeFinset, |w₁ e - w₂ e|).sum := hmul_sum _ _ _
        _ ≤ (Bchild : ℝ) * ΔH := by
            have hdisj := l1_sum_edgeDisjoint_children w₁ w₂ children
              (fun ch hmem => (hch ch hmem).2.2.2.2.1) hpw
            simp only [graphEdgeFinset_eq_edgeFinset] at hdisj
            exact mul_le_mul_of_nonneg_left hdisj (by positivity)
    have hd_ge2 : 2 ≤ d ∨ children = [] := by
      cases children with
      | nil => exact Or.inr rfl
      | cons c tail =>
        left
        have h1 : 1 ≤ c.depth := c.depth_pos
        have h2 := le_foldr_max ShortcutPlan.depth (c :: tail) List.mem_cons_self
        simp only [d, ShortcutPlan.depth_branch]; omega
    rcases hd_ge2 with hd2 | hnil
    · have hcoeff_comb : (V₀.card + (p + 1)) * (p + 1) + Bchild ≤
          36 * (p + 1) ^ 2 + (d - 1) * (V₀.card + d * (p + 1)) * (p + 1) := by
        dsimp only [Bchild]
        have hd_eq : (d - 2) + 1 = d - 1 := by omega
        have hd_eq2 : 1 + (d - 1) = d := by omega
        have h1 : V₀.card + (p + 1) + (d - 1) * (p + 1) = V₀.card + d * (p + 1) := by
          calc V₀.card + (p + 1) + (d - 1) * (p + 1)
              = V₀.card + (1 + (d - 1)) * (p + 1) := by ring
            _ = V₀.card + d * (p + 1) := by rw [hd_eq2]
        rw [h1]
        have hle1 : (V₀.card + (p + 1)) * (p + 1) ≤ (V₀.card + d * (p + 1)) * (p + 1) := by
          refine Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _)
          have : 1 * (p + 1) ≤ d * (p + 1) := Nat.mul_le_mul_right _ (by omega)
          simpa using this
        have h2 : (V₀.card + d * (p + 1)) * (p + 1) +
            (d - 2) * (V₀.card + d * (p + 1)) * (p + 1) =
            (d - 1) * (V₀.card + d * (p + 1)) * (p + 1) := by
          calc (V₀.card + d * (p + 1)) * (p + 1) +
                (d - 2) * (V₀.card + d * (p + 1)) * (p + 1)
              = ((d - 2) + 1) * (V₀.card + d * (p + 1)) * (p + 1) := by ring
            _ = (d - 1) * (V₀.card + d * (p + 1)) * (p + 1) := by rw [hd_eq]
        omega
      have hG_edges : (ShortcutPlan.branch A H V₀ S children).graph.edgeFinset = H.edgeFinset := by
        ext e; simp
      simp only [ShortcutPlan.startSet_branch]
      rw [hG_edges]
      calc ∑ e ∈ E_all,
            withTopAbsDiff (ShortcutPlan.shortcutWeightTop w₁ e (.branch A H V₀ S children))
              (ShortcutPlan.shortcutWeightTop w₂ e (.branch A H V₀ S children))
          ≤ (((V₀.card + (p + 1)) * (p + 1) : ℕ) : ℝ) * ΔH + (Bchild : ℝ) * ΔH :=
            hsum_split.trans (add_le_add hloc_bound hch_bound)
        _ = ((((V₀.card + (p + 1)) * (p + 1) + Bchild : ℕ) : ℝ)) * ΔH := by
            push_cast; ring
        _ ≤ ((36 * (p + 1) ^ 2 + (d - 1) * (V₀.card + d * (p + 1)) * (p + 1) : ℕ) : ℝ) * ΔH :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcoeff_comb) hΔH_nn
    · exfalso
      have hne : (A \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : A ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨u, hu⟩ := hne
      obtain ⟨ch, hmem, _⟩ := hcomp u hu
      rw [hnil] at hmem
      exact List.not_mem_nil hmem

/-- **Lemma 3 (explicit form)** (`lemma:sensitiviy-of-algorithm-is-low`):
Exact `ℓ₁`-sensitivity bound of Algorithm 2 (`ConstructGraph`) for any valid `ShortcutPlan`. -/
theorem constructGraph_l1_sensitivity_explicit {p : ℕ} {plan : ShortcutPlan V}
    (hval : plan.Valid p) {w₁ w₂ : Sym2 V → ℝ}
    (hw₁ : ∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w₁ s(a, b))
    (hw₂ : ∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w₂ s(a, b)) :
    ∑ e ∈ graphEdgeFinset plan.graphTopology,
        |plan.constructGraphWeight w₁ e - plan.constructGraphWeight w₂ e| ≤
      ((1 + 36 * (p + 1) ^ 2 +
          (plan.depth - 1) * (plan.startSet.card + plan.depth * (p + 1)) * (p + 1) : ℕ) : ℝ) *
        ∑ e ∈ graphEdgeFinset plan.graph, |w₁ e - w₂ e| := by
  classical
  simp only [graphEdgeFinset_eq_edgeFinset]
  have hterm : ∀ e ∈ plan.graphTopology.edgeFinset,
      |plan.constructGraphWeight w₁ e - plan.constructGraphWeight w₂ e| ≤
      (if e ∈ plan.graph.edgeFinset then |w₁ e - w₂ e| else 0) +
      (if e ∈ plan.shortcutEdges then
        withTopAbsDiff (plan.shortcutWeightTop w₁ e) (plan.shortcutWeightTop w₂ e) else 0) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : plan.graphTopology.Adj u v := he
      have heq1 := plan.constructGraphWeightTop_eq_coe w₁ hadj
      have heq2 := plan.constructGraphWeightTop_eq_coe w₂ hadj
      have hdiff : |plan.constructGraphWeight w₁ s(u, v) - plan.constructGraphWeight w₂ s(u, v)| =
          withTopAbsDiff (plan.constructGraphWeightTop w₁ s(u, v))
            (plan.constructGraphWeightTop w₂ s(u, v)) := by
        rw [heq1, heq2]; rfl
      rw [hdiff, plan.constructGraphWeightTop_eq_min, plan.constructGraphWeightTop_eq_min]
      have htop1 : (if s(u, v) ∈ plan.graph.edgeSet then (w₁ s(u, v) : WithTop ℝ) else ⊤) = ⊤ ↔
          (if s(u, v) ∈ plan.graph.edgeSet then (w₂ s(u, v) : WithTop ℝ) else ⊤) = ⊤ := by
        by_cases h : s(u, v) ∈ plan.graph.edgeSet <;> simp [h]
      have htop2 : plan.shortcutWeightTop w₁ s(u, v) = ⊤ ↔
          plan.shortcutWeightTop w₂ s(u, v) = ⊤ := by
        rw [← not_iff_not, ← ne_eq, ← ne_eq,
          plan.shortcutWeightTop_ne_top_iff w₁, plan.shortcutWeightTop_ne_top_iff w₂]
      refine (withTopAbsDiff_min_le htop1 htop2).trans (add_le_add ?_ ?_)
      · by_cases h : s(u, v) ∈ plan.graph.edgeFinset
        · have hs : s(u, v) ∈ plan.graph.edgeSet := mem_edgeFinset.mp h
          simp [h, hs, withTopAbsDiff]
        · have hs : s(u, v) ∉ plan.graph.edgeSet := fun h' => h (mem_edgeFinset.mpr h')
          simp [h, hs, withTopAbsDiff]
      · by_cases h : s(u, v) ∈ plan.shortcutEdges
        · simp [h]
        · have ht1 : plan.shortcutWeightTop w₁ s(u, v) = ⊤ :=
            not_not.mp fun hne => h ((plan.shortcutWeightTop_ne_top_iff w₁ _).mp hne)
          have ht2 : plan.shortcutWeightTop w₂ s(u, v) = ⊤ :=
            not_not.mp fun hne => h ((plan.shortcutWeightTop_ne_top_iff w₂ _).mp hne)
          simp [h, ht1, ht2, withTopAbsDiff]
  have h1 : ∑ e ∈ plan.graphTopology.edgeFinset,
      |plan.constructGraphWeight w₁ e - plan.constructGraphWeight w₂ e| ≤
      (∑ e ∈ plan.graph.edgeFinset, |w₁ e - w₂ e|) +
      ∑ e ∈ plan.shortcutEdges,
        withTopAbsDiff (plan.shortcutWeightTop w₁ e) (plan.shortcutWeightTop w₂ e) := by
    calc ∑ e ∈ plan.graphTopology.edgeFinset,
          |plan.constructGraphWeight w₁ e - plan.constructGraphWeight w₂ e|
        ≤ ∑ e ∈ plan.graphTopology.edgeFinset,
            ((if e ∈ plan.graph.edgeFinset then |w₁ e - w₂ e| else 0) +
             (if e ∈ plan.shortcutEdges then
                withTopAbsDiff (plan.shortcutWeightTop w₁ e) (plan.shortcutWeightTop w₂ e)
              else 0)) :=
          Finset.sum_le_sum hterm
      _ = (∑ e ∈ plan.graphTopology.edgeFinset,
              if e ∈ plan.graph.edgeFinset then |w₁ e - w₂ e| else 0) +
          (∑ e ∈ plan.graphTopology.edgeFinset,
              if e ∈ plan.shortcutEdges then
                withTopAbsDiff (plan.shortcutWeightTop w₁ e) (plan.shortcutWeightTop w₂ e)
              else 0) :=
          Finset.sum_add_distrib
      _ ≤ (∑ e ∈ plan.graph.edgeFinset, |w₁ e - w₂ e|) +
          ∑ e ∈ plan.shortcutEdges,
            withTopAbsDiff (plan.shortcutWeightTop w₁ e) (plan.shortcutWeightTop w₂ e) := by
          refine add_le_add ?_ ?_
          · rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun e he => (Finset.mem_filter.mp he).2) (fun _ _ _ => abs_nonneg _)
          · rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun e he => (Finset.mem_filter.mp he).2) (fun _ _ _ => withTopAbsDiff_nonneg _ _)
  have h2 := shortcutWeightTop_l1_bound hval hw₁ hw₂
  rw [graphEdgeFinset_eq_edgeFinset] at h2
  calc _ ≤ (∑ e ∈ plan.graph.edgeFinset, |w₁ e - w₂ e|) +
        ((36 * (p + 1) ^ 2 +
          (plan.depth - 1) * (plan.startSet.card + plan.depth * (p + 1)) * (p + 1) : ℕ) : ℝ) *
        ∑ e ∈ plan.graph.edgeFinset, |w₁ e - w₂ e| := h1.trans (add_le_add le_rfl h2)
    _ = ((1 + 36 * (p + 1) ^ 2 +
          (plan.depth - 1) * (plan.startSet.card + plan.depth * (p + 1)) * (p + 1) : ℕ) : ℝ) *
        ∑ e ∈ plan.graph.edgeFinset, |w₁ e - w₂ e| := by
        push_cast; ring

/-- **Lemma 3** (`lemma:sensitiviy-of-algorithm-is-low`): For any graph `G` of tree-width at most
`p` with `|V| ≥ 2` and any starting set `V₀`, the `ℓ₁`-sensitivity of `ConstructGraph(G, ·, T, V₀)`
is `O((|V₀| + p) * p * log² |V| + p²)` (with explicit universal constant `145`, and exact `0`
when `p = 0`). -/
theorem constructGraph_l1_sensitivity {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (V₀ : Finset V) (hcard : 2 ≤ Fintype.card V) :
    let plan := buildShortcutPlan Finset.univ G D V₀
    HasL1Sensitivity (NeighboringWeights G)
      (fun w (e : graphEdgeFinset plan.graphTopology) => plan.constructGraphWeight w e.1)
      (145 * (((V₀.card : ℝ) + (p : ℝ)) * (p : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2 +
        (p : ℝ) ^ 2)) := by
  classical
  dsimp only
  set plan := buildShortcutPlan Finset.univ G D V₀
  have hval : plan.Valid p := buildShortcutPlan_valid Finset.univ G D V₀
    (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (Finset.subset_univ V₀)
  obtain ⟨hrootA, hrootG, hrootV₀⟩ := buildShortcutPlan_roots Finset.univ G D V₀
  change plan.activeVerts = Finset.univ at hrootA
  change plan.graph = G at hrootG
  change plan.startSet = V₀ at hrootV₀
  rw [hasL1Sensitivity_iff]
  intro w₁ w₂ hnbr
  have hw₁ : ∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w₁ s(a, b) := by
    rw [hrootG]; exact fun _ _ h => hnbr.nonneg_left h
  have hw₂ : ∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w₂ s(a, b) := by
    rw [hrootG]; exact fun _ _ h => hnbr.nonneg_right h
  have hexp := constructGraph_l1_sensitivity_explicit hval hw₁ hw₂
  simp only [graphEdgeFinset_eq_edgeFinset] at hexp
  have hsum_eq : ∑ e : graphEdgeFinset plan.graphTopology,
      |plan.constructGraphWeight w₁ e.1 - plan.constructGraphWeight w₂ e.1| =
      ∑ e ∈ plan.graphTopology.edgeFinset,
        |plan.constructGraphWeight w₁ e - plan.constructGraphWeight w₂ e| := by
    refine (Finset.sum_coe_sort (graphEdgeFinset plan.graphTopology)
      fun e => |plan.constructGraphWeight w₁ e - plan.constructGraphWeight w₂ e|).trans ?_
    rw [graphEdgeFinset_eq_edgeFinset]
  rw [hsum_eq]
  by_cases hp0 : p = 0
  · subst hp0
    have hE0 : G.edgeFinset.card = 0 := by
      have := D.card_edgeFinset_le (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      omega
    have hG_empty : plan.graph.edgeFinset = ∅ := by
      have hGeq : plan.graph.edgeFinset = G.edgeFinset := by
        ext e; simp [hrootG]
      rw [hGeq]
      exact Finset.card_eq_zero.mp (by convert hE0)
    rw [hG_empty, Finset.sum_empty, mul_zero] at hexp
    simpa using hexp
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    have hΔ1 : ∑ e ∈ plan.graph.edgeFinset, |w₁ e - w₂ e| ≤ 1 := by
      have hGeq : plan.graph.edgeFinset = G.edgeFinset := by
        ext e; simp [hrootG]
      rw [hGeq]
      exact hnbr.l1_le_one
    have hd_log : (plan.depth : ℝ) ≤ 3 * Real.log (Fintype.card V : ℝ) := by
      have h := recursion_depth_le_three_mul_log hval (by rw [hrootA]; simpa using hcard)
      simpa [hrootA] using h
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log (Fintype.card V : ℝ) := by
      have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h2 : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hcard)
      linarith
    have hcoeff_nn : (0 : ℝ) ≤ ((1 + 36 * (p + 1) ^ 2 +
        (plan.depth - 1) * (plan.startSet.card + plan.depth * (p + 1)) * (p + 1) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hbound1 : ∑ e ∈ plan.graphTopology.edgeFinset,
        |plan.constructGraphWeight w₁ e - plan.constructGraphWeight w₂ e| ≤
        ((1 + 36 * (p + 1) ^ 2 +
          (plan.depth - 1) * (plan.startSet.card + plan.depth * (p + 1)) * (p + 1) : ℕ) : ℝ) :=
      hexp.trans (by simpa using mul_le_mul_of_nonneg_left hΔ1 hcoeff_nn)
    refine hbound1.trans ?_
    have hd_sub : ((plan.depth - 1 : ℕ) : ℝ) ≤ (plan.depth : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    have hL : (1 : ℝ) / 2 ≤ Real.log (Fintype.card V : ℝ) := hlog2
    set L : ℝ := Real.log (Fintype.card V : ℝ)
    have hV0_eq : plan.startSet.card = V₀.card := congrArg Finset.card hrootV₀
    rw [hV0_eq]
    push_cast
    have hstep1 : ((plan.depth - 1 : ℕ) : ℝ) *
        ((V₀.card : ℝ) + (plan.depth : ℝ) * ((p : ℝ) + 1)) * ((p : ℝ) + 1) ≤
        (3 * L) * ((V₀.card : ℝ) + (3 * L) * (2 * (p : ℝ))) * (2 * (p : ℝ)) := by
      have h1 : ((plan.depth - 1 : ℕ) : ℝ) ≤ 3 * L := hd_sub.trans hd_log
      have h2 : (p : ℝ) + 1 ≤ 2 * (p : ℝ) := by linarith
      have h3 : (plan.depth : ℝ) * ((p : ℝ) + 1) ≤ (3 * L) * (2 * (p : ℝ)) :=
        mul_le_mul hd_log h2 (by positivity) (by positivity)
      have h4 : ((V₀.card : ℝ) + (plan.depth : ℝ) * ((p : ℝ) + 1)) ≤
          (V₀.card : ℝ) + (3 * L) * (2 * (p : ℝ)) := by linarith
      have h5 : ((plan.depth - 1 : ℕ) : ℝ) *
          ((V₀.card : ℝ) + (plan.depth : ℝ) * ((p : ℝ) + 1)) ≤
          (3 * L) * ((V₀.card : ℝ) + (3 * L) * (2 * (p : ℝ))) :=
        mul_le_mul h1 h4 (by positivity) (by positivity)
      exact mul_le_mul h5 h2 (by positivity) (by positivity)
    have hL_le_sq : L ≤ 2 * L ^ 2 := by nlinarith
    have hV0_nn : (0 : ℝ) ≤ V₀.card := Nat.cast_nonneg _
    have hV0pL : (V₀.card : ℝ) * (p : ℝ) * L ≤ 2 * (V₀.card : ℝ) * (p : ℝ) * L ^ 2 := by
      have := mul_le_mul_of_nonneg_left hL_le_sq (show 0 ≤ (V₀.card : ℝ) * (p : ℝ) by positivity)
      linarith
    have hp2_sq : 1 + 36 * ((p : ℝ) + 1) ^ 2 ≤ 145 * (p : ℝ) ^ 2 := by nlinarith
    have hmul_expand : (3 * L) * ((V₀.card : ℝ) + (3 * L) * (2 * (p : ℝ))) * (2 * (p : ℝ)) =
        6 * ((V₀.card : ℝ) * (p : ℝ) * L) + 36 * (p : ℝ) ^ 2 * L ^ 2 := by ring
    have hV0pL2_nn : 0 ≤ (V₀.card : ℝ) * (p : ℝ) * L ^ 2 := by positivity
    have hp2L2_nn : 0 ≤ (p : ℝ) ^ 2 * L ^ 2 := by positivity
    nlinarith

end Sensitivity

section DistancePreservation

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Every edge of `plan.graphTopology` connects vertices reachable in `plan.graph` and has weight
at least `plan.graph.vertexDist w a b`. -/
lemma shortcutEdge_reachable_and_ge [Finite V] {p : ℕ} :
    ∀ {plan : ShortcutPlan V}, plan.Valid p →
      ∀ {w : Sym2 V → ℝ}, (∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w s(a, b)) →
        (∀ ⦃a b : V⦄, plan.graphTopology.Adj a b → plan.graph.Reachable a b) ∧
        (∀ ⦃a b : V⦄, plan.graphTopology.Adj a b →
          plan.graph.vertexDist w a b ≤ plan.constructGraphWeight w s(a, b))
  | .leaf A H V₀, _, w, hw => by
    classical
    simp only [ShortcutPlan.graph_leaf] at hw ⊢
    have hreach : ∀ ⦃a b : V⦄, (ShortcutPlan.leaf A H V₀).graphTopology.Adj a b →
        H.Reachable a b := by
      intro a b hab
      rw [ShortcutPlan.graphTopology_adj_iff, ShortcutPlan.graph_leaf,
        ShortcutPlan.shortcutEdges_leaf] at hab
      rcases hab.2 with h1 | h2
      · exact h1.reachable
      · have hr := mem_leafShortcutPairs_reachable h2
        have hout : s((s(a, b) : Sym2 V).out.1, (s(a, b) : Sym2 V).out.2) = s(a, b) :=
          Quot.out_eq s(a, b)
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · rwa [h1, h2'] at hr
        · exact (by rwa [h1, h2'] at hr : H.Reachable b a).symm
    refine ⟨hreach, fun a b hab => ?_⟩
    have htop : (H.vertexDist w a b : WithTop ℝ) ≤
        (ShortcutPlan.leaf A H V₀).constructGraphWeightTop w s(a, b) := by
      rw [ShortcutPlan.constructGraphWeightTop_eq_min, ShortcutPlan.shortcutWeightTop_leaf,
        ShortcutPlan.graph_leaf]
      refine le_min ?_ ?_
      · by_cases he : s(a, b) ∈ H.edgeSet
        · simp only [he, ↓reduceIte, WithTop.coe_le_coe]
          exact SimpleGraph.vertexDist_adj_le hw he
        · simp [he]
      · by_cases he : s(a, b) ∈ leafShortcutPairs A H
        · simp only [he, ↓reduceIte, WithTop.coe_le_coe]
          have hout : s((s(a, b) : Sym2 V).out.1, (s(a, b) : Sym2 V).out.2) = s(a, b) :=
            Quot.out_eq s(a, b)
          rcases Sym2.eq_iff.mp hout with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · rw [h1, h2']
          · rw [h1, h2', SimpleGraph.vertexDist_comm]
        · simp [he]
    rw [ShortcutPlan.constructGraphWeightTop_eq_coe _ w hab, WithTop.coe_le_coe] at htop
    exact htop
  | .branch A H V₀ S children, hval, w, hw => by
    classical
    rw [ShortcutPlan.valid_branch_iff] at hval
    obtain ⟨_, _, _, _, _, hch, _, _, _⟩ := hval
    simp only [ShortcutPlan.graph_branch] at hw ⊢
    have hreach_shortcut : ∀ ⦃a b : V⦄,
        s(a, b) ∈ (ShortcutPlan.branch A H V₀ S children).shortcutEdges → H.Reachable a b := by
      intro a b hab
      simp only [ShortcutPlan.shortcutEdges_branch, Finset.mem_union] at hab
      rcases hab with hloc | hrest
      · have hr := mem_branchShortcutPairs_reachable hloc
        have hout : s((s(a, b) : Sym2 V).out.1, (s(a, b) : Sym2 V).out.2) = s(a, b) :=
          Quot.out_eq s(a, b)
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · rwa [h1, h2'] at hr
        · exact (by rwa [h1, h2'] at hr : H.Reachable b a).symm
      · rw [foldr_union_mem] at hrest
        obtain ⟨ch, hmem, hech⟩ := hrest
        have hch_info := hch ch hmem
        have hw_ch : ∀ ⦃x y : V⦄, ch.graph.Adj x y → 0 ≤ w s(x, y) :=
          fun _ _ h => hw (hch_info.2.2.2.2.1 h)
        by_cases heq : a = b
        · subst heq; exact Reachable.refl _
        · have hadj_ch : ch.graphTopology.Adj a b :=
            (ch.graphTopology_adj_iff).mpr ⟨heq, Or.inr hech⟩
          have hr_ch := (shortcutEdge_reachable_and_ge hch_info.1 hw_ch).1 hadj_ch
          exact hr_ch.mono hch_info.2.2.2.2.1
    have hreach : ∀ ⦃a b : V⦄, (ShortcutPlan.branch A H V₀ S children).graphTopology.Adj a b →
        H.Reachable a b := by
      intro a b hab
      rw [ShortcutPlan.graphTopology_adj_iff, ShortcutPlan.graph_branch] at hab
      rcases hab.2 with h1 | h2
      · exact h1.reachable
      · exact hreach_shortcut h2
    refine ⟨hreach, fun a b hab => ?_⟩
    have htop : (H.vertexDist w a b : WithTop ℝ) ≤
        (ShortcutPlan.branch A H V₀ S children).constructGraphWeightTop w s(a, b) := by
      rw [ShortcutPlan.constructGraphWeightTop_eq_min, ShortcutPlan.shortcutWeightTop_branch,
        ShortcutPlan.graph_branch]
      refine le_min ?_ (le_min ?_ (le_foldr_min _ _ children fun ch hmem => ?_))
      · by_cases he : s(a, b) ∈ H.edgeSet
        · simp only [he, ↓reduceIte, WithTop.coe_le_coe]
          exact SimpleGraph.vertexDist_adj_le hw he
        · simp [he]
      · by_cases he : s(a, b) ∈ branchShortcutPairs H V₀ S
        · simp only [he, ↓reduceIte, WithTop.coe_le_coe]
          have hout : s((s(a, b) : Sym2 V).out.1, (s(a, b) : Sym2 V).out.2) = s(a, b) :=
            Quot.out_eq s(a, b)
          rcases Sym2.eq_iff.mp hout with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · rw [h1, h2']
          · rw [h1, h2', SimpleGraph.vertexDist_comm]
        · simp [he]
      · by_cases hech : s(a, b) ∈ ch.shortcutEdges
        · have hch_info := hch ch hmem
          have hw_ch : ∀ ⦃x y : V⦄, ch.graph.Adj x y → 0 ≤ w s(x, y) :=
            fun _ _ h => hw (hch_info.2.2.2.2.1 h)
          have hih := shortcutEdge_reachable_and_ge hch_info.1 hw_ch
          have hadj_ch : ch.graphTopology.Adj a b :=
            (ch.graphTopology_adj_iff).mpr ⟨hab.ne, Or.inr hech⟩
          have hr_ch : ch.graph.Reachable a b := hih.1 hadj_ch
          have hle_dist : H.vertexDist w a b ≤ ch.graph.vertexDist w a b :=
            vertexDist_le_of_le hch_info.2.2.2.2.1 hw hr_ch
          have hle_w : ch.graph.vertexDist w a b ≤ ch.constructGraphWeight w s(a, b) :=
            hih.2 hadj_ch
          have htop_ch : (ch.constructGraphWeight w s(a, b) : WithTop ℝ) ≤
              ch.shortcutWeightTop w s(a, b) := by
            rw [← ch.constructGraphWeightTop_eq_coe w hadj_ch, ch.constructGraphWeightTop_eq_min]
            exact min_le_right _ _
          exact (WithTop.coe_le_coe.mpr (hle_dist.trans hle_w)).trans htop_ch
        · have htop_ch : ch.shortcutWeightTop w s(a, b) = ⊤ :=
            not_not.mp fun hne => hech ((ch.shortcutWeightTop_ne_top_iff w _).mp hne)
          rw [htop_ch]; exact le_top
    rw [ShortcutPlan.constructGraphWeightTop_eq_coe _ w hab, WithTop.coe_le_coe] at htop
    exact htop

omit [Fintype V] in
/-- Every child's shortcut graph is a subgraph of the parent's shortcut graph with pointwise larger
or equal edge weights. -/
private lemma child_le_branch_topology_and_weight (A V₀ S : Finset V) {H : SimpleGraph V}
    {children : List (ShortcutPlan V)} {ch : ShortcutPlan V} (hmem : ch ∈ children)
    (hch_le : ch.graph ≤ H) (w : Sym2 V → ℝ) :
    ch.graphTopology ≤ (ShortcutPlan.branch A H V₀ S children).graphTopology ∧
    ∀ ⦃a b : V⦄, ch.graphTopology.Adj a b →
      (ShortcutPlan.branch A H V₀ S children).constructGraphWeight w s(a, b) ≤
        ch.constructGraphWeight w s(a, b) := by
  classical
  have hsub : ch.graphTopology ≤ (ShortcutPlan.branch A H V₀ S children).graphTopology := by
    intro a b hab
    rw [ShortcutPlan.graphTopology_adj_iff] at hab ⊢
    rw [ShortcutPlan.graph_branch, ShortcutPlan.shortcutEdges_branch]
    refine ⟨hab.1, ?_⟩
    rcases hab.2 with h1 | h2
    · exact Or.inl (hch_le h1)
    · right
      simp only [Finset.mem_union]
      right; rw [foldr_union_mem]; exact ⟨ch, hmem, h2⟩
  refine ⟨hsub, fun a b hab => ?_⟩
  have htop : (ShortcutPlan.branch A H V₀ S children).constructGraphWeightTop w s(a, b) ≤
      ch.constructGraphWeightTop w s(a, b) := by
    rw [ShortcutPlan.constructGraphWeightTop_eq_min, ShortcutPlan.constructGraphWeightTop_eq_min,
      ShortcutPlan.graph_branch]
    refine le_min ?_ ?_
    · by_cases he : s(a, b) ∈ ch.graph.edgeSet
      · have heH : s(a, b) ∈ H.edgeSet := hch_le he
        exact (min_le_left _ _).trans (by simp [he, heH])
      · simp [he]
    · refine (min_le_right _ _).trans ?_
      rw [ShortcutPlan.shortcutWeightTop_branch]
      exact (min_le_right _ _).trans
        (foldr_min_le (fun c => c.shortcutWeightTop w s(a, b)) children hmem)
  rw [ShortcutPlan.constructGraphWeightTop_eq_coe _ w (hsub hab),
    ch.constructGraphWeightTop_eq_coe w hab, WithTop.coe_le_coe] at htop
  exact htop

omit [Fintype V] in
/-- Lifting a walk whose non-initial vertices avoid `S` into a child subgraph `H_ch` while
preserving `SimpleGraph.walkLength w`. -/
private lemma exists_walk_in_child_of_tail_avoid {H H_ch : SimpleGraph V} {C S : Finset V}
    (hclosed : ∀ x y : V, H.Adj x y → x ∈ C → y ∉ S → y ∈ C)
    (hstep : ∀ x y : V, H.Adj x y → x ∈ C → y ∈ C ∪ S → H_ch.Adj x y)
    (w : Sym2 V → ℝ) :
    ∀ {a u : V} (p : H.Walk a u), u ∈ C → (∀ z ∈ p.support.tail, z ∉ S) →
      (a ∈ S ∨ a ∉ S) →
      (a ∉ S → a ∈ C) ∧
      ((a ∈ S →
          ∃ p' : H_ch.Walk a u, SimpleGraph.walkLength w p' = SimpleGraph.walkLength w p) ∧
       (a ∉ S →
          ∃ p' : H_ch.Walk a u, SimpleGraph.walkLength w p' = SimpleGraph.walkLength w p)) := by
  intro a u p
  induction p with
  | nil =>
    intro hu _ _
    exact ⟨fun _ => hu, ⟨fun _ => ⟨Walk.nil, rfl⟩, fun _ => ⟨Walk.nil, rfl⟩⟩⟩
  | @cons a b u hab q ih =>
    intro hu havoid _
    have hbtail : b ∈ (Walk.cons hab q).support.tail := by
      simp [Walk.support_cons]
    have hb_notS : b ∉ S := havoid b hbtail
    have hq_avoid : ∀ z ∈ q.support.tail, z ∉ S := fun z hz => by
      apply havoid z
      simp only [Walk.support_cons, List.tail_cons]
      exact List.mem_of_mem_tail hz
    have hih := ih hu hq_avoid (Or.inr hb_notS)
    have hbC : b ∈ C := hih.1 hb_notS
    obtain ⟨q', hq'w⟩ := hih.2.2 hb_notS
    have haC_of_notS : a ∉ S → a ∈ C := fun ha_notS => hclosed b a hab.symm hbC ha_notS
    refine ⟨haC_of_notS, ⟨fun haS => ?_, fun ha_notS => ?_⟩⟩
    · have hadj' : H_ch.Adj a b := (hstep b a hab.symm hbC (Finset.mem_union_right _ haS)).symm
      exact ⟨Walk.cons hadj' q', by simp [SimpleGraph.walkLength_cons, hq'w]⟩
    · have hadj' : H_ch.Adj a b :=
        (hstep b a hab.symm hbC (Finset.mem_union_left _ (haC_of_notS ha_notS))).symm
      exact ⟨Walk.cons hadj' q', by simp [SimpleGraph.walkLength_cons, hq'w]⟩

omit [Fintype V] [DecidableEq V] in
/-- Splitting any walk `p : H.Walk v u` at its *last* vertex in `S` (if any vertex of `p` lies in
`S`). -/
private lemma walk_split_last_in_set {H : SimpleGraph V} (S : Finset V) :
    ∀ {v u : V} (p : H.Walk v u),
      (∀ z ∈ p.support, z ∉ S) ∨
      ∃ (s : V) (p₁ : H.Walk v s) (p₂ : H.Walk s u),
        s ∈ S ∧ (∀ z ∈ p₂.support.tail, z ∉ S) ∧ p = p₁.append p₂ := by
  intro v u p
  induction p with
  | @nil a =>
    by_cases ha : a ∈ S
    · exact Or.inr ⟨a, Walk.nil, Walk.nil, ha, by simp, rfl⟩
    · exact Or.inl fun z hz => by simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
  | @cons a b u hab q ih =>
    rcases ih with hno | ⟨s, q₁, q₂, hs, havoid, hqeq⟩
    · by_cases ha : a ∈ S
      · refine Or.inr ⟨a, Walk.nil, Walk.cons hab q, ha, ?_, rfl⟩
        intro z hz
        simp only [Walk.support_cons, List.tail_cons] at hz
        exact hno z hz
      · left
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzq
        · exact ha
        · exact hno z hzq
    · exact Or.inr ⟨s, Walk.cons hab q₁, q₂, hs, havoid, by rw [hqeq]; rfl⟩

/-- Core inductive upper bound for **Lemma 4**: `plan.depth` hops suffice for every pair
`v ∈ plan.startSet ∪ plan.topSep`, `u ∈ plan.activeVerts`. -/
theorem hopDist_le_vertexDist_some_pair {p : ℕ} :
    ∀ {plan : ShortcutPlan V}, plan.Valid p →
      ∀ {w : Sym2 V → ℝ}, (∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w s(a, b)) →
        ∀ ⦃v u : V⦄, v ∈ plan.startSet ∪ plan.topSep → u ∈ plan.activeVerts →
          plan.graph.Reachable v u →
          hopDist plan.graphTopology (plan.constructGraphWeight w) plan.depth v u ≤
            (plan.graph.vertexDist w v u : WithTop ℝ)
  | .leaf A H V₀, hval, w, hw, v, u, hv, hu, hr => by
    classical
    rw [ShortcutPlan.valid_leaf_iff] at hval
    simp only [ShortcutPlan.graph_leaf, ShortcutPlan.startSet_leaf, ShortcutPlan.topSep_leaf,
      ShortcutPlan.activeVerts_leaf, ShortcutPlan.depth_leaf, Finset.union_empty] at hw hv hu hr ⊢
    by_cases hvu : v = u
    · subst hvu
      rw [SimpleGraph.vertexDist_self hw]
      exact hopDist_self_le_zero _ _ _ _
    · have hvA : v ∈ A := hval.2.2 hv
      have he : s(v, u) ∈ leafShortcutPairs A H := mem_leafShortcutPairs_of_reachable hvA hu hvu hr
      have hadj : (ShortcutPlan.leaf A H V₀).graphTopology.Adj v u :=
        (ShortcutPlan.graphTopology_adj_iff _).mpr ⟨hvu, Or.inr (by simpa using he)⟩
      have hw_le : (ShortcutPlan.leaf A H V₀).constructGraphWeight w s(v, u) ≤
          H.vertexDist w v u := by
        have htop : (ShortcutPlan.leaf A H V₀).constructGraphWeightTop w s(v, u) ≤
            (H.vertexDist w v u : WithTop ℝ) := by
          rw [ShortcutPlan.constructGraphWeightTop_eq_min, ShortcutPlan.shortcutWeightTop_leaf]
          refine (min_le_right _ _).trans ?_
          simp only [he, ↓reduceIte, WithTop.coe_le_coe]
          have hout : s((s(v, u) : Sym2 V).out.1, (s(v, u) : Sym2 V).out.2) = s(v, u) :=
            Quot.out_eq s(v, u)
          rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, SimpleGraph.vertexDist_comm]
        rw [ShortcutPlan.constructGraphWeightTop_eq_coe _ w hadj, WithTop.coe_le_coe] at htop
        exact htop
      calc hopDist (ShortcutPlan.leaf A H V₀).graphTopology
              ((ShortcutPlan.leaf A H V₀).constructGraphWeight w) 1 v u
          ≤ (SimpleGraph.walkLength ((ShortcutPlan.leaf A H V₀).constructGraphWeight w)
              hadj.toWalk : WithTop ℝ) := hopDist_le_walkLength _ _ hadj.toWalk le_rfl
        _ = ((ShortcutPlan.leaf A H V₀).constructGraphWeight w s(v, u) : WithTop ℝ) := by
            rw [SimpleGraph.walkLength_toWalk]
        _ ≤ (H.vertexDist w v u : WithTop ℝ) := WithTop.coe_le_coe.mpr hw_le
  | .branch A H V₀ S children, hval, w, hw, v, u, hv, hu, hr => by
    classical
    rw [ShortcutPlan.valid_branch_iff] at hval
    obtain ⟨_, _, _, _, _, hch, _, hcomp, _⟩ := hval
    simp only [ShortcutPlan.graph_branch, ShortcutPlan.startSet_branch, ShortcutPlan.topSep_branch,
      ShortcutPlan.activeVerts_branch] at hw hv hu hr ⊢
    set plan := ShortcutPlan.branch A H V₀ S children
    have hv' : v ∈ V₀ ∪ S := hv
    have h1hop_to_S : ∀ s ∈ S, H.Reachable v s →
        hopDist plan.graphTopology (plan.constructGraphWeight w) 1 v s ≤
          (H.vertexDist w v s : WithTop ℝ) := by
      intro s hs hrs
      by_cases hvs : v = s
      · subst hvs
        rw [SimpleGraph.vertexDist_self hw]
        exact hopDist_self_le_zero _ _ _ _
      · have he : s(v, s) ∈ branchShortcutPairs H V₀ S :=
          mem_branchShortcutPairs_of_reachable hv' hs hvs hrs
        have hadj : plan.graphTopology.Adj v s :=
          (plan.graphTopology_adj_iff).mpr ⟨hvs, Or.inr (by simp [plan, he])⟩
        have hw_le : plan.constructGraphWeight w s(v, s) ≤ H.vertexDist w v s := by
          have htop : plan.constructGraphWeightTop w s(v, s) ≤
              (H.vertexDist w v s : WithTop ℝ) := by
            rw [plan.constructGraphWeightTop_eq_min, ShortcutPlan.shortcutWeightTop_branch]
            refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
            simp only [he, ↓reduceIte, WithTop.coe_le_coe]
            have hout : s((s(v, s) : Sym2 V).out.1, (s(v, s) : Sym2 V).out.2) = s(v, s) :=
              Quot.out_eq s(v, s)
            rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, SimpleGraph.vertexDist_comm]
          rw [plan.constructGraphWeightTop_eq_coe w hadj, WithTop.coe_le_coe] at htop
          exact htop
        calc hopDist plan.graphTopology (plan.constructGraphWeight w) 1 v s
            ≤ (SimpleGraph.walkLength (plan.constructGraphWeight w) hadj.toWalk : WithTop ℝ) :=
              hopDist_le_walkLength _ _ hadj.toWalk le_rfl
          _ = (plan.constructGraphWeight w s(v, s) : WithTop ℝ) := by
              rw [SimpleGraph.walkLength_toWalk]
          _ ≤ (H.vertexDist w v s : WithTop ℝ) := WithTop.coe_le_coe.mpr hw_le
    by_cases huS : u ∈ S
    · exact (hopDist_mono_hops _ _ plan.depth_pos v u).trans (h1hop_to_S u huS hr)
    · have hu_sdiff : u ∈ A \ S := Finset.mem_sdiff.mpr ⟨hu, huS⟩
      obtain ⟨ch, hch_mem, hu_ch, hclosed, hstep⟩ := hcomp u hu_sdiff
      have hch_info := hch ch hch_mem
      have hch_sub_w := child_le_branch_topology_and_weight A V₀ S hch_mem hch_info.2.2.2.2.1 w
      have hch_d : ch.depth ≤ (children.map ShortcutPlan.depth).foldr max 0 :=
        le_foldr_max ShortcutPlan.depth children hch_mem
      have hw_ch : ∀ ⦃a b : V⦄, ch.graph.Adj a b → 0 ≤ w s(a, b) :=
        fun _ _ h => hw (hch_info.2.2.2.2.1 h)
      have hstep' : ∀ x y : V, H.Adj x y → x ∈ ch.activeVerts \ S →
          y ∈ (ch.activeVerts \ S) ∪ S → ch.graph.Adj x y := fun x y hxy hx hy => by
        rw [Finset.sdiff_union_of_subset hch_info.2.2.2.1] at hy
        exact hstep x y hxy hx hy
      obtain ⟨P, _, hPw⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hr
      rcases walk_split_last_in_set S P with hno | ⟨s, P₁, P₂, hsS, hP2_avoid, hPeq⟩
      · have hv_notS : v ∉ S := hno v (Walk.start_mem_support P)
        have hlift := exists_walk_in_child_of_tail_avoid hclosed hstep' w P hu_ch
          (fun z hz => hno z (List.mem_of_mem_tail hz)) (Or.inr hv_notS)
        have hv_ch : v ∈ ch.activeVerts := (Finset.mem_sdiff.mp (hlift.1 hv_notS)).1
        obtain ⟨P', hP'w⟩ := hlift.2.2 hv_notS
        have hv_start : v ∈ ch.startSet ∪ ch.topSep := by
          refine Finset.mem_union_left _ ?_
          rw [hch_info.2.2.2.2.2]
          exact Finset.mem_inter.mpr ⟨hv_ch, hv'⟩
        have hih := hopDist_le_vertexDist_some_pair hch_info.1 hw_ch hv_start
          (Finset.mem_sdiff.mp hu_ch).1 P'.reachable
        have hch_le_P : (ch.graph.vertexDist w v u : WithTop ℝ) ≤
            (H.vertexDist w v u : WithTop ℝ) := by
          rw [WithTop.coe_le_coe, ← hPw, ← hP'w]
          exact SimpleGraph.vertexDist_le hw_ch P'
        have hd_le : ch.depth ≤ plan.depth := by
          simp only [plan, ShortcutPlan.depth_branch]; omega
        calc hopDist plan.graphTopology (plan.constructGraphWeight w) plan.depth v u
            ≤ hopDist plan.graphTopology (plan.constructGraphWeight w) ch.depth v u :=
              hopDist_mono_hops _ _ hd_le v u
          _ ≤ hopDist ch.graphTopology (ch.constructGraphWeight w) ch.depth v u :=
              hopDist_mono_graph_weight hch_sub_w.1 hch_sub_w.2 ch.depth v u
          _ ≤ (ch.graph.vertexDist w v u : WithTop ℝ) := hih
          _ ≤ (H.vertexDist w v u : WithTop ℝ) := hch_le_P
      · have hlift := exists_walk_in_child_of_tail_avoid hclosed hstep' w P₂ hu_ch hP2_avoid
          (Or.inl hsS)
        obtain ⟨P₂', hP₂'w⟩ := hlift.2.1 hsS
        have hs_start : s ∈ ch.startSet ∪ ch.topSep := by
          refine Finset.mem_union_left _ ?_
          rw [hch_info.2.2.2.2.2]
          exact Finset.mem_inter.mpr ⟨hch_info.2.2.2.1 hsS, Finset.mem_union_right _ hsS⟩
        have hih := hopDist_le_vertexDist_some_pair hch_info.1 hw_ch hs_start
          (Finset.mem_sdiff.mp hu_ch).1 P₂'.reachable
        have h1hop := h1hop_to_S s hsS P₁.reachable
        have hP_split : SimpleGraph.walkLength w P =
            SimpleGraph.walkLength w P₁ + SimpleGraph.walkLength w P₂ := by
          rw [hPeq, SimpleGraph.walkLength_append]
        have hd_le : 1 + ch.depth ≤ plan.depth := by
          simp only [plan, ShortcutPlan.depth_branch]; omega
        calc hopDist plan.graphTopology (plan.constructGraphWeight w) plan.depth v u
            ≤ hopDist plan.graphTopology (plan.constructGraphWeight w) (1 + ch.depth) v u :=
              hopDist_mono_hops _ _ hd_le v u
          _ ≤ hopDist plan.graphTopology (plan.constructGraphWeight w) 1 v s +
                hopDist plan.graphTopology (plan.constructGraphWeight w) ch.depth s u :=
              hopDist_triangle _ _ 1 ch.depth v s u
          _ ≤ (H.vertexDist w v s : WithTop ℝ) +
                hopDist ch.graphTopology (ch.constructGraphWeight w) ch.depth s u :=
              add_le_add h1hop (hopDist_mono_graph_weight hch_sub_w.1 hch_sub_w.2 ch.depth s u)
          _ ≤ (H.vertexDist w v s : WithTop ℝ) + (ch.graph.vertexDist w s u : WithTop ℝ) :=
              add_le_add le_rfl hih
          _ ≤ (SimpleGraph.walkLength w P₁ : WithTop ℝ) +
                (SimpleGraph.walkLength w P₂' : WithTop ℝ) :=
              add_le_add (WithTop.coe_le_coe.mpr (SimpleGraph.vertexDist_le hw P₁))
                (WithTop.coe_le_coe.mpr (SimpleGraph.vertexDist_le hw_ch P₂'))
          _ = (H.vertexDist w v u : WithTop ℝ) := by
              rw [← WithTop.coe_add, hP₂'w, ← hP_split, hPw]

/-- **Lemma 4** (`lemma:FewToAllShortcuts-Length-on-v0S`): For all `v ∈ V₀ ∪ S` and `u ∈ V`
reachable from `v` in `G`, the `l`-hop shortest distance in `(G', w')` equals `d_{G, w}(v, u)`
for `l = max 2 ⌊log_{1.5} |V|⌋` (and already for `plan.depth` hops). -/
theorem distance_preservation_some_pair {p : ℕ} {plan : ShortcutPlan V}
    (hval : plan.Valid p) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w s(a, b))
    {v u : V} (hv : v ∈ plan.startSet ∪ plan.topSep) (hu : u ∈ plan.activeVerts)
    (hr : plan.graph.Reachable v u) :
    let l := max 2 (Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ)))
    hopDist plan.graphTopology (plan.constructGraphWeight w) l v u =
      (plan.graph.vertexDist w v u : WithTop ℝ) := by
  classical
  have hlow := coe_vertexDist_le_hopDist_of_edge_ge hw
    (shortcutEdge_reachable_and_ge hval hw).1 (shortcutEdge_reachable_and_ge hval hw).2
    (max 2 (Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ)))) v u
  have hd_le : plan.depth ≤ max 2 (Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ))) :=
    (recursion_depth_le_max_floor_logb hval).trans (max_le_max_right _ (by omega))
  have hup := (hopDist_mono_hops _ _ hd_le v u).trans
    (hopDist_le_vertexDist_some_pair hval hw hv hu hr)
  exact le_antisymm hup hlow

/-- Core inductive upper bound for **Lemma 5**: `2 * plan.depth` hops suffice for ALL reachable
pairs `v, u ∈ plan.activeVerts`. -/
theorem hopDist_le_vertexDist_all_pairs {p : ℕ} :
    ∀ {plan : ShortcutPlan V}, plan.Valid p →
      ∀ {w : Sym2 V → ℝ}, (∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w s(a, b)) →
        ∀ ⦃v u : V⦄, v ∈ plan.activeVerts → u ∈ plan.activeVerts →
          plan.graph.Reachable v u →
          hopDist plan.graphTopology (plan.constructGraphWeight w) (2 * plan.depth) v u ≤
            (plan.graph.vertexDist w v u : WithTop ℝ)
  | .leaf A H V₀, hval, w, hw, v, u, hv, hu, hr => by
    classical
    simp only [ShortcutPlan.graph_leaf, ShortcutPlan.activeVerts_leaf,
      ShortcutPlan.depth_leaf] at hw hv hu hr ⊢
    by_cases hvu : v = u
    · subst hvu
      rw [SimpleGraph.vertexDist_self hw]
      exact hopDist_self_le_zero _ _ _ _
    · have he : s(v, u) ∈ leafShortcutPairs A H := mem_leafShortcutPairs_of_reachable hv hu hvu hr
      have hadj : (ShortcutPlan.leaf A H V₀).graphTopology.Adj v u :=
        (ShortcutPlan.graphTopology_adj_iff _).mpr ⟨hvu, Or.inr (by simpa using he)⟩
      have hw_le : (ShortcutPlan.leaf A H V₀).constructGraphWeight w s(v, u) ≤
          H.vertexDist w v u := by
        have htop : (ShortcutPlan.leaf A H V₀).constructGraphWeightTop w s(v, u) ≤
            (H.vertexDist w v u : WithTop ℝ) := by
          rw [ShortcutPlan.constructGraphWeightTop_eq_min, ShortcutPlan.shortcutWeightTop_leaf]
          refine (min_le_right _ _).trans ?_
          simp only [he, ↓reduceIte, WithTop.coe_le_coe]
          have hout : s((s(v, u) : Sym2 V).out.1, (s(v, u) : Sym2 V).out.2) = s(v, u) :=
            Quot.out_eq s(v, u)
          rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, SimpleGraph.vertexDist_comm]
        rw [ShortcutPlan.constructGraphWeightTop_eq_coe _ w hadj, WithTop.coe_le_coe] at htop
        exact htop
      calc hopDist (ShortcutPlan.leaf A H V₀).graphTopology
              ((ShortcutPlan.leaf A H V₀).constructGraphWeight w) 2 v u
          ≤ (SimpleGraph.walkLength ((ShortcutPlan.leaf A H V₀).constructGraphWeight w)
              hadj.toWalk : WithTop ℝ) := hopDist_le_walkLength _ _ hadj.toWalk (by simp)
        _ = ((ShortcutPlan.leaf A H V₀).constructGraphWeight w s(v, u) : WithTop ℝ) := by
            rw [SimpleGraph.walkLength_toWalk]
        _ ≤ (H.vertexDist w v u : WithTop ℝ) := WithTop.coe_le_coe.mpr hw_le
  | .branch A H V₀ S children, hval, w, hw, v, u, hv, hu, hr => by
    classical
    have hval' := hval
    rw [ShortcutPlan.valid_branch_iff] at hval
    obtain ⟨_, _, _, _, _, hch, _, hcomp, _⟩ := hval
    simp only [ShortcutPlan.graph_branch, ShortcutPlan.activeVerts_branch] at hw hv hu hr ⊢
    set plan := ShortcutPlan.branch A H V₀ S children
    obtain ⟨P, _, hPw⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hr
    rcases walk_split_last_in_set S P with hno | ⟨s, P₁, P₂, hsS, _, hPeq⟩
    · have hu_notS : u ∉ S := hno u (Walk.end_mem_support P)
      have hv_notS : v ∉ S := hno v (Walk.start_mem_support P)
      obtain ⟨ch, hch_mem, hu_ch, hclosed, hstep⟩ :=
        hcomp u (Finset.mem_sdiff.mpr ⟨hu, hu_notS⟩)
      have hch_info := hch ch hch_mem
      have hch_sub_w := child_le_branch_topology_and_weight A V₀ S hch_mem hch_info.2.2.2.2.1 w
      have hw_ch : ∀ ⦃a b : V⦄, ch.graph.Adj a b → 0 ≤ w s(a, b) :=
        fun _ _ h => hw (hch_info.2.2.2.2.1 h)
      have hstep' : ∀ x y : V, H.Adj x y → x ∈ ch.activeVerts \ S →
          y ∈ (ch.activeVerts \ S) ∪ S → ch.graph.Adj x y := fun x y hxy hx hy => by
        rw [Finset.sdiff_union_of_subset hch_info.2.2.2.1] at hy
        exact hstep x y hxy hx hy
      have hlift := exists_walk_in_child_of_tail_avoid hclosed hstep' w P hu_ch
        (fun z hz => hno z (List.mem_of_mem_tail hz)) (Or.inr hv_notS)
      have hv_ch : v ∈ ch.activeVerts := (Finset.mem_sdiff.mp (hlift.1 hv_notS)).1
      obtain ⟨P', hP'w⟩ := hlift.2.2 hv_notS
      have hih := hopDist_le_vertexDist_all_pairs hch_info.1 hw_ch hv_ch
        (Finset.mem_sdiff.mp hu_ch).1 P'.reachable
      have hch_d : ch.depth ≤ plan.depth := by
        have := le_foldr_max ShortcutPlan.depth children hch_mem
        simp only [plan, ShortcutPlan.depth_branch]; omega
      calc hopDist plan.graphTopology (plan.constructGraphWeight w) (2 * plan.depth) v u
          ≤ hopDist plan.graphTopology (plan.constructGraphWeight w) (2 * ch.depth) v u :=
            hopDist_mono_hops _ _ (Nat.mul_le_mul_left 2 hch_d) v u
        _ ≤ hopDist ch.graphTopology (ch.constructGraphWeight w) (2 * ch.depth) v u :=
            hopDist_mono_graph_weight hch_sub_w.1 hch_sub_w.2 (2 * ch.depth) v u
        _ ≤ (ch.graph.vertexDist w v u : WithTop ℝ) := hih
        _ ≤ (SimpleGraph.walkLength w P' : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (SimpleGraph.vertexDist_le hw_ch P')
        _ = (H.vertexDist w v u : WithTop ℝ) := by rw [hP'w, hPw]
    · have hs_union : s ∈ plan.startSet ∪ plan.topSep :=
        Finset.mem_union_right _ (by simpa [plan] using hsS)
      have hw_plan : ∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w s(a, b) := by
        simpa [plan] using hw
      have h1 := hopDist_le_vertexDist_some_pair hval' hw_plan hs_union
        (by simpa [plan] using hv) (by simpa [plan] using P₁.reachable.symm)
      have h2 := hopDist_le_vertexDist_some_pair hval' hw_plan hs_union
        (by simpa [plan] using hu) (by simpa [plan] using P₂.reachable)
      simp only [plan, ShortcutPlan.graph_branch] at h1 h2
      rw [hopDist_comm] at h1
      rw [SimpleGraph.vertexDist_comm] at h1
      have hP_split : SimpleGraph.walkLength w P =
          SimpleGraph.walkLength w P₁ + SimpleGraph.walkLength w P₂ := by
        rw [hPeq, SimpleGraph.walkLength_append]
      have h2d : 2 * plan.depth = plan.depth + plan.depth := two_mul _
      rw [h2d]
      calc hopDist plan.graphTopology (plan.constructGraphWeight w) (plan.depth + plan.depth) v u
          ≤ hopDist plan.graphTopology (plan.constructGraphWeight w) plan.depth v s +
              hopDist plan.graphTopology (plan.constructGraphWeight w) plan.depth s u :=
            hopDist_triangle _ _ plan.depth plan.depth v s u
        _ ≤ (H.vertexDist w v s : WithTop ℝ) + (H.vertexDist w s u : WithTop ℝ) :=
            add_le_add h1 h2
        _ ≤ (SimpleGraph.walkLength w P₁ : WithTop ℝ) +
              (SimpleGraph.walkLength w P₂ : WithTop ℝ) :=
            add_le_add (WithTop.coe_le_coe.mpr (SimpleGraph.vertexDist_le hw P₁))
              (WithTop.coe_le_coe.mpr (SimpleGraph.vertexDist_le hw P₂))
        _ = (H.vertexDist w v u : WithTop ℝ) := by
            rw [← WithTop.coe_add, ← hP_split, hPw]

/-- **Lemma 5** (`lemma:Gprime-and-G-APSD-is-same`): For every pair `v, u ∈ V` reachable in `G`,
the `l`-hop shortest distance in `(G', w')` equals `d_{G, w}(v, u)` where
`l = 2 * max 2 ⌊log_{1.5} |V|⌋`. -/
theorem distance_preservation_all_pairs {p : ℕ} {plan : ShortcutPlan V}
    (hval : plan.Valid p) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, plan.graph.Adj a b → 0 ≤ w s(a, b))
    {v u : V} (hv : v ∈ plan.activeVerts) (hu : u ∈ plan.activeVerts)
    (hr : plan.graph.Reachable v u) :
    let l := 2 * max 2 (Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ)))
    hopDist plan.graphTopology (plan.constructGraphWeight w) l v u =
      (plan.graph.vertexDist w v u : WithTop ℝ) := by
  classical
  have hlow := coe_vertexDist_le_hopDist_of_edge_ge hw
    (shortcutEdge_reachable_and_ge hval hw).1 (shortcutEdge_reachable_and_ge hval hw).2
    (2 * max 2 (Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ)))) v u
  have hd_le : 2 * plan.depth ≤
      2 * max 2 (Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ))) :=
    Nat.mul_le_mul_left 2
      ((recursion_depth_le_max_floor_logb hval).trans (max_le_max_right _ (by omega)))
  have hup := (hopDist_mono_hops _ _ hd_le v u).trans
    (hopDist_le_vertexDist_all_pairs hval hw hv hu hr)
  exact le_antisymm hup hlow

end DistancePreservation

end Papers.arxiv_2306_05916
