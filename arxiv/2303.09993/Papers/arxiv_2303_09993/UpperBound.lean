module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Julien Portier, "Bounds for the
   competition-independence game on trees", arXiv:2303.09993, https://arxiv.org/abs/2303.09993,
   DOI: https://doi.org/10.1016/j.disc.2023.113827. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.CompetitionIndependence
public import PaperLib.Combinatorics.Domination.GoddardHenning
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bound for the Competition-Independence Game on Trees (`arXiv:2303.09993`, §§1–2)

Formalizes the family of trees $T_k$ of order $n = 2(3k + 1)$, Diminisher's strategy proving
$I_s(T_k) \le 3 + \lfloor 5k / 2 \rfloor \le \frac{5}{12} n + \frac{13}{6}$, the existence of
arbitrarily large trees satisfying $I_s(T) \le \frac{5n + 26}{12}$, and the resulting disproof of
Henning's $\frac{3}{7} n$ conjecture from Sections 1–2 of Jan Petr and Julien Portier, *Bounds for
the Competition-Independence game on trees* (`arXiv:2303.09993`, *Discrete Mathematics* 2024),
under standard Lean axioms.

## Main declarations (in `namespace Papers.«arxiv-2303.09993»`)

- **Subdivided three-stars $S_k$ and Petr–Portier trees $T_k$**:
  `SubdividedThreeStarVertex`, `subdividedThreeStar`, `isTree_subdividedThreeStar`,
  `PetrPortierVertex`, `petrPortierTree`, `card_petrPortierVertex`, `nat_card_petrPortierVertex`,
  `isTree_petrPortierTree`, `ncard_edgeSet_petrPortierTree`,
  `compIndepSweller_petrPortierTree_zero`.
- **Diminisher's strategy on $T_k$**:
  `petrPortierMiddleBranches`, `petrPortierUntouchedBranches`,
  `ncard_add_card_middleBranches_le`, `compIndepSwellerFrom_petrPortierTree_le_of_center_mem`,
  `compIndepSweller_petrPortierTree_le_nat`, `compIndepSweller_petrPortierTree_le`,
  `exists_isTree_compIndepSweller_le`.
- **Arbitrarily large extremal trees and disproof of Henning's conjecture**:
  `exists_arbitrarily_large_isTree_compIndepSweller_le`,
  `exists_arbitrarily_large_edgeSet_isTree_compIndepSweller_le`,
  `compIndepSweller_petrPortierTree_lt_three_sevenths`,
  `exists_arbitrarily_large_isTree_compIndepSweller_lt_three_sevenths`,
  `not_forall_isTree_compIndepSweller_ge_three_sevenths`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.09993`), Conjecture 1.1
(`\label{HenningConj}`, lines 90–92), Theorem 1.2 (`\label{Example512}`, lines 96–98), and
Section 2 (Theorem 2.1, Figure 1 `Comp_Ind_G.pdf`, and proof on lines 106–126).
-/

public section

namespace Papers.arxiv_2303_09993

open SimpleGraph

/-! ### 1. Explicit Construction of $S_k$ and $T_k$ -/

/-- Vertex type of the graph $S_k$ formed by $k$ paths on $3$ vertices (`some (j, 0)`,
`some (j, 1)`, `some (j, 2)`), each joined at endpoint `some (j, 0)` to the central vertex
`none`. -/
abbrev SubdividedThreeStarVertex (k : ℕ) : Type := Option (Fin k × Fin 3)

/-- The graph $S_k$ formed by $k$ paths on $3$ vertices, each connected by one endpoint to a
central vertex `none`. -/
def subdividedThreeStar (k : ℕ) : SimpleGraph (SubdividedThreeStarVertex k) where
  Adj u v :=
    match u, v with
    | none, some (_, c) => c = 0
    | some (_, c), none => c = 0
    | some (j₁, c₁), some (j₂, c₂) =>
        j₁ = j₂ ∧ ((c₁ : ℕ) + 1 = (c₂ : ℕ) ∨ (c₂ : ℕ) + 1 = (c₁ : ℕ))
    | none, none => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by cases u with | none => exact h | some _ => omega⟩

lemma not_subdividedThreeStar_adj_none_none (k : ℕ) :
    ¬ (subdividedThreeStar k).Adj none none := id

@[simp] lemma subdividedThreeStar_adj_none_some (k : ℕ) (j : Fin k) (c : Fin 3) :
    (subdividedThreeStar k).Adj none (some (j, c)) ↔ c = 0 := by rfl

@[simp] lemma subdividedThreeStar_adj_some_none (k : ℕ) (j : Fin k) (c : Fin 3) :
    (subdividedThreeStar k).Adj (some (j, c)) none ↔ c = 0 := by rfl

@[simp] lemma subdividedThreeStar_adj_some_some (k : ℕ) (j₁ j₂ : Fin k) (c₁ c₂ : Fin 3) :
    (subdividedThreeStar k).Adj (some (j₁, c₁)) (some (j₂, c₂)) ↔
      j₁ = j₂ ∧ ((c₁ : ℕ) + 1 = (c₂ : ℕ) ∨ (c₂ : ℕ) + 1 = (c₁ : ℕ)) := by rfl

lemma card_subdividedThreeStarVertex (k : ℕ) :
    Fintype.card (SubdividedThreeStarVertex k) = 3 * k + 1 := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; ring

lemma nat_card_subdividedThreeStarVertex (k : ℕ) :
    Nat.card (SubdividedThreeStarVertex k) = 3 * k + 1 := by
  rw [Nat.card_eq_fintype_card, card_subdividedThreeStarVertex]

private lemma reachable_none_subdividedThreeStar (k : ℕ) (u : SubdividedThreeStarVertex k) :
    (subdividedThreeStar k).Reachable none u := by
  cases u with
  | none => exact Reachable.refl none
  | some jc =>
    rcases jc with ⟨j, c⟩
    have h0 : (subdividedThreeStar k).Reachable none (some (j, 0)) := Adj.reachable (by simp)
    have h1 : (subdividedThreeStar k).Reachable none (some (j, 1)) :=
      h0.trans (Adj.reachable (by simp))
    fin_cases c
    · exact h0
    · exact h1
    · exact h1.trans (Adj.reachable (by simp))

private def subdividedThreeStarEdgeMap (k : ℕ) (jc : Fin k × Fin 3) :
    (subdividedThreeStar k).edgeSet :=
  match jc.2 with
  | ⟨0, _⟩ => ⟨s(none, some (jc.1, 0)), by simp⟩
  | ⟨1, _⟩ => ⟨s(some (jc.1, 0), some (jc.1, 1)), by simp⟩
  | ⟨2, _⟩ => ⟨s(some (jc.1, 1), some (jc.1, 2)), by simp⟩

private lemma bijective_subdividedThreeStarEdgeMap (k : ℕ) :
    Function.Bijective (subdividedThreeStarEdgeMap k) := by
  refine ⟨fun ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hval : (subdividedThreeStarEdgeMap k (j₁, c₁)).1 =
        (subdividedThreeStarEdgeMap k (j₂, c₂)).1 := congrArg Subtype.val h
    fin_cases c₁ <;> fin_cases c₂ <;>
      first
      | exact Prod.ext (by simpa [subdividedThreeStarEdgeMap] using hval) rfl
      | exact False.elim (by simp [subdividedThreeStarEdgeMap] at hval)
  · induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      rcases u with _ | ⟨j₁, c₁⟩ <;> rcases v with _ | ⟨j₂, c₂⟩
      · exact False.elim (not_subdividedThreeStar_adj_none_none k he)
      · rw [subdividedThreeStar_adj_none_some] at he; subst he; exact ⟨(j₂, 0), rfl⟩
      · rw [subdividedThreeStar_adj_some_none] at he; subst he
        exact ⟨(j₁, 0), Subtype.ext Sym2.eq_swap⟩
      · rw [subdividedThreeStar_adj_some_some] at he; rcases he with ⟨rfl, hc⟩
        fin_cases c₁ <;> fin_cases c₂ <;> simp at hc
        · exact ⟨(j₁, 1), rfl⟩
        · exact ⟨(j₁, 1), Subtype.ext Sym2.eq_swap⟩
        · exact ⟨(j₁, 2), rfl⟩
        · exact ⟨(j₁, 2), Subtype.ext Sym2.eq_swap⟩

private lemma nat_card_edgeSet_subdividedThreeStar (k : ℕ) :
    Nat.card (subdividedThreeStar k).edgeSet = 3 * k := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_subdividedThreeStarEdgeMap k))]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; ring

/-- For every $k \in \mathbb{N}$, the graph $S_k$ (`subdividedThreeStar k`) is a tree. -/
theorem isTree_subdividedThreeStar (k : ℕ) : (subdividedThreeStar k).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (reachable_none_subdividedThreeStar k u).symm.trans
    (reachable_none_subdividedThreeStar k v)⟩, ?_⟩
  rw [nat_card_edgeSet_subdividedThreeStar, nat_card_subdividedThreeStarVertex]

/-- Vertex type of the Petr–Portier tree $T_k$, consisting of two copies of $S_k$ indexed by
`Bool`. -/
abbrev PetrPortierVertex (k : ℕ) : Type := Bool × SubdividedThreeStarVertex k

/-- The tree $T_k$ obtained by taking two copies of $S_k$ (`subdividedThreeStar k`) indexed by
`Bool` and joining their central vertices `(false, none)` and `(true, none)` by an edge. -/
def petrPortierTree (k : ℕ) : SimpleGraph (PetrPortierVertex k) where
  Adj x y :=
    (x.1 = y.1 ∧ (subdividedThreeStar k).Adj x.2 y.2) ∨
      (x.1 ≠ y.1 ∧ x.2 = none ∧ y.2 = none)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hb, ha⟩ ↦ Or.inl ⟨hb.symm, ha.symm⟩)
    (fun ⟨hb, hx, hy⟩ ↦ Or.inr ⟨hb.symm, hy, hx⟩)⟩
  loopless := ⟨fun x h ↦ h.elim (fun ⟨_, ha⟩ ↦ (subdividedThreeStar k).loopless.irrefl x.2 ha)
    (fun ⟨hb, _, _⟩ ↦ hb rfl)⟩

lemma petrPortierTree_adj_def (k : ℕ) (x y : PetrPortierVertex k) :
    (petrPortierTree k).Adj x y =
      ((x.1 = y.1 ∧ (subdividedThreeStar k).Adj x.2 y.2) ∨
        (x.1 ≠ y.1 ∧ x.2 = none ∧ y.2 = none)) := by
  exact propext Iff.rfl

@[simp, grind =] lemma petrPortierTree_adj_iff (k : ℕ) (x y : PetrPortierVertex k) :
    (petrPortierTree k).Adj x y ↔
      (x.1 = y.1 ∧ (subdividedThreeStar k).Adj x.2 y.2) ∨
        (x.1 ≠ y.1 ∧ x.2 = none ∧ y.2 = none) := by rfl

/-- The vertex count of $T_k$ as a `Fintype.card` is $2(3k + 1)$. -/
theorem card_petrPortierVertex (k : ℕ) :
    Fintype.card (PetrPortierVertex k) = 2 * (3 * k + 1) := by
  rw [Fintype.card_prod, Fintype.card_bool, card_subdividedThreeStarVertex]

/-- The vertex count of $T_k$ as a `Nat.card` is $2(3k + 1)$. -/
theorem nat_card_petrPortierVertex (k : ℕ) :
    Nat.card (PetrPortierVertex k) = 2 * (3 * k + 1) := by
  rw [Nat.card_eq_fintype_card, card_petrPortierVertex]

private def copyHom (k : ℕ) (b : Bool) : subdividedThreeStar k →g petrPortierTree k where
  toFun u := (b, u)
  map_rel' h := Or.inl ⟨rfl, h⟩

private def petrPortierEdgeMap (k : ℕ) :
    Option (Bool × (subdividedThreeStar k).edgeSet) → (petrPortierTree k).edgeSet
  | none => ⟨s((false, none), (true, none)), by simp⟩
  | some (b, e) =>
    ⟨Sym2.map (fun u ↦ (b, u)) e.1, by
      rcases e with ⟨d, hd⟩
      induction d using Sym2.ind with | _ u v => exact Or.inl ⟨rfl, hd⟩⟩

private lemma bijective_petrPortierEdgeMap (k : ℕ) :
    Function.Bijective (petrPortierEdgeMap k) := by
  refine ⟨fun x y h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hfst : Sym2.map Prod.fst (petrPortierEdgeMap k x).1 =
        Sym2.map Prod.fst (petrPortierEdgeMap k y).1 :=
      congrArg (Sym2.map Prod.fst ∘ Subtype.val) h
    rcases x with _ | ⟨b₁, d₁, hd₁⟩ <;> rcases y with _ | ⟨b₂, d₂, hd₂⟩
    · rfl
    · induction d₂ using Sym2.ind with
      | _ u v =>
        change s(false, true) = s(b₂, b₂) at hfst
        rcases Sym2.eq_iff.mp hfst with ⟨rfl, hb⟩ | ⟨hb, rfl⟩ <;> cases hb
    · induction d₁ using Sym2.ind with
      | _ u v =>
        change s(b₁, b₁) = s(false, true) at hfst
        rcases Sym2.eq_iff.mp hfst with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> cases hb
    · have hb : b₁ = b₂ := by
        induction d₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction d₂ using Sym2.ind with
          | _ u₂ v₂ =>
            change s(b₁, b₁) = s(b₂, b₂) at hfst
            exact (Sym2.eq_iff.mp hfst).elim And.left And.left
      subst hb
      have hinj : Function.Injective (fun u : SubdividedThreeStarVertex k ↦ (b₁, u)) :=
        fun _ _ h' ↦ (Prod.mk.inj h').2
      have hd : d₁ = d₂ := Sym2.map.injective hinj (congrArg Subtype.val h)
      subst hd; rfl
  · induction e using Sym2.ind with
    | _ x y =>
      rcases x with ⟨b₁, u₁⟩; rcases y with ⟨b₂, u₂⟩
      rw [mem_edgeSet, petrPortierTree_adj_iff] at he
      rcases he with ⟨rfl, hadj⟩ | ⟨hb, rfl, rfl⟩
      · exact ⟨some (b₁, ⟨s(u₁, u₂), hadj⟩), rfl⟩
      · cases b₁ <;> cases b₂
        · exact False.elim (hb rfl)
        · exact ⟨none, rfl⟩
        · exact ⟨none, Subtype.ext Sym2.eq_swap⟩
        · exact False.elim (hb rfl)

private lemma nat_card_edgeSet_petrPortierTree (k : ℕ) :
    Nat.card (petrPortierTree k).edgeSet = 6 * k + 1 := by
  let _ := Fintype.ofFinite (subdividedThreeStar k).edgeSet
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_petrPortierEdgeMap k)),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
    ← Nat.card_eq_fintype_card, nat_card_edgeSet_subdividedThreeStar]
  ring

/-- The number of edges of $T_k$ is $6k + 1$. -/
theorem ncard_edgeSet_petrPortierTree (k : ℕ) :
    (petrPortierTree k).edgeSet.ncard = 6 * k + 1 := by
  rw [← Nat.card_coe_set_eq, nat_card_edgeSet_petrPortierTree]

private lemma reachable_false_none_petrPortierTree (k : ℕ) (x : PetrPortierVertex k) :
    (petrPortierTree k).Reachable (false, none) x := by
  rcases x with ⟨b, u⟩
  have hbu : (petrPortierTree k).Reachable (b, none) (b, u) :=
    (reachable_none_subdividedThreeStar k u).map (copyHom k b)
  cases b
  · exact hbu
  · exact (Adj.reachable (by simp)).trans hbu

/-- For every $k \in \mathbb{N}$, the Petr–Portier graph $T_k$ (`petrPortierTree k`) is a tree. -/
theorem isTree_petrPortierTree (k : ℕ) : (petrPortierTree k).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun x y ↦ (reachable_false_none_petrPortierTree k x).symm.trans
    (reachable_false_none_petrPortierTree k y)⟩, ?_⟩
  rw [nat_card_edgeSet_petrPortierTree, nat_card_petrPortierVertex]; omega

/-- Base case $k = 0$: $T_0 \cong K_2$ has $I_s(T_0) = 1$. -/
theorem compIndepSweller_petrPortierTree_zero :
    (petrPortierTree 0).compIndepSweller = 1 := by
  have htop : petrPortierTree 0 = ⊤ := by
    ext ⟨_, u₁⟩ ⟨_, u₂⟩
    rcases u₁ with _ | ⟨j, _⟩
    · rcases u₂ with _ | ⟨j, _⟩
      · simp
      · exact Fin.elim0 j
    · exact Fin.elim0 j
  rw [htop]; exact compIndepSweller_top

/-! ### 2. Diminisher's Strategy and the Upper Bound on $I_s(T_k)$ -/

/-- Branches `j : Fin k` in the opposite copy `!b` whose middle vertex `(!b, some (j, 1))` belongs
to `I`. -/
noncomputable def petrPortierMiddleBranches {k : ℕ} (b : Bool)
    (I : Set (PetrPortierVertex k)) : Finset (Fin k) :=
  @Finset.filter (Fin k) (fun j ↦ (!b, some (j, 1)) ∈ I)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma petrPortierMiddleBranches_def {k : ℕ} (b : Bool) (I : Set (PetrPortierVertex k)) :
    petrPortierMiddleBranches b I =
      @Finset.filter (Fin k) (fun j ↦ (!b, some (j, 1)) ∈ I)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  exact Eq.symm rfl

@[simp] lemma mem_petrPortierMiddleBranches {k : ℕ} (b : Bool) (I : Set (PetrPortierVertex k))
    (j : Fin k) : j ∈ petrPortierMiddleBranches b I ↔ (!b, some (j, 1)) ∈ I := by
  rw [petrPortierMiddleBranches_def]; simp

/-- Untouched branches `j : Fin k` in the opposite copy `!b`, i.e., branches where none of
`(!b, some (j, 0))`, `(!b, some (j, 1))`, `(!b, some (j, 2))` belongs to `I`. -/
noncomputable def petrPortierUntouchedBranches {k : ℕ} (b : Bool)
    (I : Set (PetrPortierVertex k)) : Finset (Fin k) :=
  @Finset.filter (Fin k) (fun j ↦ ∀ c : Fin 3, (!b, some (j, c)) ∉ I)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma petrPortierUntouchedBranches_def {k : ℕ} (b : Bool) (I : Set (PetrPortierVertex k)) :
    petrPortierUntouchedBranches b I =
      @Finset.filter (Fin k) (fun j ↦ ∀ c : Fin 3, (!b, some (j, c)) ∉ I)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  exact Eq.symm rfl

@[simp] lemma mem_petrPortierUntouchedBranches {k : ℕ} (b : Bool) (I : Set (PetrPortierVertex k))
    (j : Fin k) : j ∈ petrPortierUntouchedBranches b I ↔ ∀ c : Fin 3, (!b, some (j, c)) ∉ I := by
  rw [petrPortierUntouchedBranches_def]; simp

private lemma petrPortierMiddleBranches_mono {k : ℕ} (b : Bool)
    {I J : Set (PetrPortierVertex k)} (hIJ : I ⊆ J) :
    petrPortierMiddleBranches b I ⊆ petrPortierMiddleBranches b J := fun j hj ↦
  (mem_petrPortierMiddleBranches b J j).mpr (hIJ ((mem_petrPortierMiddleBranches b I j).mp hj))

private lemma petrPortierUntouchedBranches_anti {k : ℕ} (b : Bool)
    {I J : Set (PetrPortierVertex k)} (hIJ : I ⊆ J) :
    petrPortierUntouchedBranches b J ⊆ petrPortierUntouchedBranches b I := fun j hj ↦ by
  rw [mem_petrPortierUntouchedBranches] at hj ⊢
  exact fun c hc ↦ hj c (hIJ hc)

/-- Any independent set `J` of $T_k$ containing the central vertex `(b, none)` has size at most
$1 + 3k - |M_1(J)|$, where $M_1(J)$ is the set of branches in copy `!b` whose middle vertex
belongs to `J`. -/
theorem ncard_add_card_middleBranches_le {k : ℕ} {b : Bool} {J : Set (PetrPortierVertex k)}
    (hJ : (petrPortierTree k).IsIndepSet J) (hb : (b, none) ∈ J) :
    J.ncard + (petrPortierMiddleBranches b J).card ≤ 1 + 3 * k := by
  classical
  let f : Unit ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ petrPortierMiddleBranches b J → PetrPortierVertex k :=
    fun s ↦ match s with
    | Sum.inl () => (!b, none)
    | Sum.inr (Sum.inl j) => (b, some (j, 0))
    | Sum.inr (Sum.inr (Sum.inl j)) =>
        if (b, some (j, 1)) ∈ J then (b, some (j, 2)) else (b, some (j, 1))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
        if j ∈ petrPortierMiddleBranches b J then (!b, some (j, 0)) else (!b, some (j, 1))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => (!b, some (j.1, 2))
  have hrange : Set.range f ⊆ Jᶜ := by
    rintro _ ⟨s, rfl⟩; rw [Set.mem_compl_iff]
    rcases s with ⟨⟩ | j | j | j | ⟨j, hj⟩
    · exact fun hm ↦ hJ hb hm (by simp [f]) (by simp [f])
    · exact fun hm ↦ hJ hb hm (by simp [f]) (by simp [f])
    · dsimp only [f]; split_ifs with h1
      · exact fun h2 ↦ hJ h1 h2 (by simp) (by simp)
      · exact h1
    · dsimp only [f]; split_ifs with hm
      · exact fun h0 ↦ hJ h0 ((mem_petrPortierMiddleBranches b J j).mp hm) (by simp) (by simp)
      · simpa [mem_petrPortierMiddleBranches] using hm
    · exact fun h2 ↦ hJ ((mem_petrPortierMiddleBranches b J j).mp hj) h2
        (by simp [f]) (by simp [f])
  have hinj : Function.Injective f := by
    let g : PetrPortierVertex k → ℕ := fun v ↦ match v.2 with
      | none => 0
      | some (_, c) => if v.1 = b then (if c = 0 then 1 else 2) else (if c = 2 then 4 else 3)
    let idx : PetrPortierVertex k → Option (Fin k) := fun v ↦ match v.2 with
      | none => none
      | some (j, _) => some j
    have hg0 : ∀ u, g (f (Sum.inl u)) = 0 := fun _ ↦ rfl
    have hg1 : ∀ j, g (f (Sum.inr (Sum.inl j))) = 1 := fun j ↦ by simp [g, f]
    have hg2 : ∀ j, g (f (Sum.inr (Sum.inr (Sum.inl j)))) = 2 := fun j ↦ by
      dsimp only [f]; split_ifs <;> simp [g]
    have hg3 : ∀ j, g (f (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = 3 := fun j ↦ by
      dsimp only [f]; split_ifs <;> simp [g]
    have hg4 : ∀ j, g (f (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))) = 4 := fun j ↦ by simp [g, f]
    have hi1 : ∀ j, idx (f (Sum.inr (Sum.inl j))) = some j := fun _ ↦ rfl
    have hi2 : ∀ j, idx (f (Sum.inr (Sum.inr (Sum.inl j)))) = some j := fun j ↦ by
      dsimp only [f]; split_ifs <;> rfl
    have hi3 : ∀ j, idx (f (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = some j := fun j ↦ by
      dsimp only [f]; split_ifs <;> rfl
    have hi4 : ∀ j, idx (f (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))) = some j.1 := fun _ ↦ rfl
    intro s₁ s₂ heq
    have hge : g (f s₁) = g (f s₂) := congrArg g heq
    have hie : idx (f s₁) = idx (f s₂) := congrArg idx heq
    rcases s₁ with ⟨⟩ | j₁ | j₁ | j₁ | j₁ <;> rcases s₂ with ⟨⟩ | j₂ | j₂ | j₂ | j₂ <;>
      simp only [hg0, hg1, hg2, hg3, hg4] at hge <;> try omega
    · rfl
    · rw [hi1, hi1] at hie; exact congrArg (Sum.inr ∘ Sum.inl) (Option.some.inj hie)
    · rw [hi2, hi2] at hie; exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Option.some.inj hie)
    · rw [hi3, hi3] at hie
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (Option.some.inj hie)
    · rw [hi4, hi4] at hie
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) (Subtype.ext (Option.some.inj hie))
  have hle : (Set.range f).ncard ≤ Jᶜ.ncard := Set.ncard_le_ncard hrange (Set.toFinite _)
  rw [Set.ncard_range_of_injective hinj] at hle
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unique, Fintype.card_fin,
    Fintype.card_coe] at hle
  have hcompl : Jᶜ.ncard + J.ncard = 2 * (3 * k + 1) := by
    rw [Set.ncard_compl_add_ncard J (Set.toFinite _), nat_card_petrPortierVertex]
  omega

private lemma petrPortierUntouchedBranches_eq_empty_of_isDominatingSet {k : ℕ} {b : Bool}
    {I : Set (PetrPortierVertex k)} (hdom : (petrPortierTree k).IsDominatingSet I) :
    petrPortierUntouchedBranches b I = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj; rw [mem_petrPortierUntouchedBranches] at hj
  obtain ⟨⟨by', uy⟩, hyI, hadj⟩ := (isDominatingSet_iff _ _).mp hdom (!b, some (j, 2)) (hj 2)
  rw [petrPortierTree_adj_iff] at hadj
  rcases hadj with ⟨hb_eq, hadj⟩ | ⟨_, hnone, _⟩
  · subst hb_eq
    rcases uy with _ | ⟨j', c⟩
    · simp at hadj
    · rw [subdividedThreeStar_adj_some_some] at hadj; rcases hadj with ⟨rfl, hc⟩
      fin_cases c <;> simp at hc; exact hj 1 hyI
  · simp at hnone

private lemma card_petrPortierUntouchedBranches_le_insert {k : ℕ} (b : Bool)
    (I : Set (PetrPortierVertex k)) (v : PetrPortierVertex k) :
    (petrPortierUntouchedBranches b I).card ≤
      (petrPortierUntouchedBranches b (insert v I)).card + 1 := by
  have hsub := petrPortierUntouchedBranches_anti b (Set.subset_insert v I)
  have hsdiff :
      (petrPortierUntouchedBranches b I \ petrPortierUntouchedBranches b (insert v I)).card ≤ 1 :=
    Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
      rw [Finset.mem_sdiff, mem_petrPortierUntouchedBranches,
        mem_petrPortierUntouchedBranches] at hj₁ hj₂
      rcases hj₁ with ⟨hj₁I, hj₁not⟩; rcases hj₂ with ⟨hj₂I, hj₂not⟩
      push Not at hj₁not hj₂not
      obtain ⟨c₁, hc₁⟩ := hj₁not; obtain ⟨c₂, hc₂⟩ := hj₂not
      have hv₁ : (!b, some (j₁, c₁)) = v := (Set.mem_insert_iff.mp hc₁).resolve_right (hj₁I c₁)
      have hv₂ : (!b, some (j₂, c₂)) = v := (Set.mem_insert_iff.mp hc₂).resolve_right (hj₂I c₂)
      have heq := hv₁.trans hv₂.symm
      simp only [Prod.mk.injEq, Option.some.injEq, true_and] at heq; exact heq.1
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  omega

private lemma middleMove_notMem_setClosedNeighborSet {k : ℕ} {b : Bool}
    {I : Set (PetrPortierVertex k)} {j : Fin k} (hj : j ∈ petrPortierUntouchedBranches b I) :
    (!b, some (j, 1)) ∉ (petrPortierTree k).setClosedNeighborSet I := by
  rw [mem_petrPortierUntouchedBranches] at hj; rw [mem_setClosedNeighborSet]
  rintro (hm | ⟨⟨by', uy⟩, hyI, hadj⟩)
  · exact hj 1 hm
  · rw [petrPortierTree_adj_iff] at hadj
    rcases hadj with ⟨hb_eq, hadj⟩ | ⟨_, _, hnone⟩
    · subst hb_eq
      rcases uy with _ | ⟨j', c⟩
      · simp at hadj
      · rw [subdividedThreeStar_adj_some_some] at hadj; rcases hadj with ⟨rfl, hc⟩
        fin_cases c <;> simp at hc
        · exact hj 0 hyI
        · exact hj 2 hyI
    · simp at hnone

private lemma card_middleBranches_insert_middle {k : ℕ} {b : Bool}
    {I : Set (PetrPortierVertex k)} {j : Fin k} (hj : j ∈ petrPortierUntouchedBranches b I) :
    (petrPortierMiddleBranches b (insert (!b, some (j, 1)) I)).card =
      (petrPortierMiddleBranches b I).card + 1 := by
  have heq : petrPortierMiddleBranches b (insert (!b, some (j, 1)) I) =
      insert j (petrPortierMiddleBranches b I) := by ext j'; simp [Set.mem_insert_iff]
  have hnotMem : j ∉ petrPortierMiddleBranches b I := by
    rw [mem_petrPortierMiddleBranches]; exact (mem_petrPortierUntouchedBranches b I j).mp hj 1
  rw [heq, Finset.card_insert_of_notMem hnotMem]

private lemma card_untouchedBranches_insert_middle {k : ℕ} {b : Bool}
    {I : Set (PetrPortierVertex k)} {j : Fin k} (hj : j ∈ petrPortierUntouchedBranches b I) :
    (petrPortierUntouchedBranches b (insert (!b, some (j, 1)) I)).card + 1 =
      (petrPortierUntouchedBranches b I).card := by
  have heq : petrPortierUntouchedBranches b (insert (!b, some (j, 1)) I) =
      (petrPortierUntouchedBranches b I).erase j := by
    ext j'
    simp only [mem_petrPortierUntouchedBranches, Set.mem_insert_iff, not_or, Finset.mem_erase]
    refine ⟨fun h ↦ ⟨fun hjj' ↦ (h 1).1 (by simp [hjj']), fun c ↦ (h c).2⟩,
      fun ⟨hne, h⟩ c ↦ ⟨fun heq' ↦ ?_, h c⟩⟩
    simp only [Prod.mk.injEq, Option.some.injEq, true_and] at heq'; exact hne heq'.1
  rw [heq, Finset.card_erase_add_one hj]

private lemma indep_insert_step {k : ℕ} {I : Set (PetrPortierVertex k)} {u : PetrPortierVertex k}
    (hI : (petrPortierTree k).IsIndepSet I)
    (hu : u ∉ (petrPortierTree k).setClosedNeighborSet I) :
    (petrPortierTree k).IsIndepSet (insert u I) ∧
      (insert u I).ncard = I.ncard + 1 ∧
      (insert u I).ncard ≤ Nat.card (PetrPortierVertex k) := by
  have huI : u ∉ I := fun hm ↦
    hu ((petrPortierTree k).mem_setClosedNeighborSet I u |>.mpr (Or.inl hm))
  exact ⟨(isIndepSet_insert_iff_notMem_setClosedNeighborSet huI).mpr ⟨hI, hu⟩,
    Set.ncard_insert_of_notMem huI (Set.toFinite _),
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _) |>.trans_eq
      (Set.ncard_univ (α := PetrPortierVertex k))⟩

private lemma compIndepSwellerFrom_petrPortierTree_le_aux (k m : ℕ) :
    ∀ {I : Set (PetrPortierVertex k)} {b : Bool},
      Nat.card (PetrPortierVertex k) - I.ncard ≤ m →
      (petrPortierTree k).IsIndepSet I →
      (b, none) ∈ I →
      (petrPortierTree k).compIndepSwellerFrom I ≤
        1 + 3 * k -
          ((petrPortierMiddleBranches b I).card +
            (petrPortierUntouchedBranches b I).card / 2) := by
  induction m with
  | zero =>
    intro I b hm hI hb
    have hdom : (petrPortierTree k).IsDominatingSet I := by
      rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]
      intro u; by_contra hu
      obtain ⟨_, hcard_ins, hle_univ⟩ := indep_insert_step hI hu
      omega
    rw [(petrPortierTree k).compIndepSwellerFrom_eq_of_isDominatingSet hdom,
      petrPortierUntouchedBranches_eq_empty_of_isDominatingSet hdom, Finset.card_empty]
    have hbound := ncard_add_card_middleBranches_le hI hb; omega
  | succ m ih =>
    intro I b hm hI hb
    refine (petrPortierTree k).compIndepSwellerFrom_le_of_forall_move (fun hdom ↦ ?_)
      (fun v hv ↦ ?_)
    · rw [petrPortierUntouchedBranches_eq_empty_of_isDominatingSet hdom, Finset.card_empty]
      have hbound := ncard_add_card_middleBranches_le hI hb; omega
    · obtain ⟨hI', hcardI', _⟩ := indep_insert_step hI hv
      have hb' : (b, none) ∈ insert v I := Set.mem_insert_of_mem v hb
      have hmid_le := Finset.card_le_card
        (petrPortierMiddleBranches_mono b (Set.subset_insert v I))
      have hunt_le := card_petrPortierUntouchedBranches_le_insert b I v
      by_cases hne : (petrPortierUntouchedBranches b (insert v I)).Nonempty
      · obtain ⟨j, hj⟩ := hne
        have hw := middleMove_notMem_setClosedNeighborSet hj
        obtain ⟨hI'', hcardI'', hle_univ⟩ := indep_insert_step hI' hw
        have hstep := ih (by omega) hI'' (Set.mem_insert_of_mem _ hb')
        have hmid'' := card_middleBranches_insert_middle hj
        have hunt'' := card_untouchedBranches_insert_middle hj
        exact (petrPortierTree k).compIndepDiminisherFrom_le_of_exists_move
          ⟨(!b, some (j, 1)), hw, hstep.trans (by omega)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hunt_zero : (petrPortierUntouchedBranches b (insert v I)).card = 0 := by simp [hne]
        by_cases hdom' : (petrPortierTree k).IsDominatingSet (insert v I)
        · rw [(petrPortierTree k).compIndepDiminisherFrom_eq_of_isDominatingSet hdom']
          have hbound' := ncard_add_card_middleBranches_le hI' hb'; omega
        · obtain ⟨w, hw⟩ : ∃ w, w ∉ (petrPortierTree k).setClosedNeighborSet (insert v I) := by
            rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall] at hdom'
            push Not at hdom'; exact hdom'
          obtain ⟨hI'', hcardI'', hle_univ⟩ := indep_insert_step hI' hw
          have hmid'' := Finset.card_le_card
            (petrPortierMiddleBranches_mono b (Set.subset_insert w (insert v I)))
          have hstep := ih (by omega) hI'' (Set.mem_insert_of_mem w hb')
          exact (petrPortierTree k).compIndepDiminisherFrom_le_of_exists_move
            ⟨w, hw, hstep.trans (by omega)⟩

/-- Core invariant of Diminisher's middle-vertex strategy on $T_k$: from any independent set `I`
containing a central vertex `(b, none)`, Diminisher limits the final independent set size to at
most $1 + 3k - (|M_1(I)| + \lfloor |U(I)| / 2 \rfloor)$. -/
theorem compIndepSwellerFrom_petrPortierTree_le_of_center_mem (k : ℕ)
    {I : Set (PetrPortierVertex k)} {b : Bool}
    (hI : (petrPortierTree k).IsIndepSet I) (hb : (b, none) ∈ I) :
    (petrPortierTree k).compIndepSwellerFrom I ≤
      1 + 3 * k -
        ((petrPortierMiddleBranches b I).card +
          (petrPortierUntouchedBranches b I).card / 2) :=
  compIndepSwellerFrom_petrPortierTree_le_aux k (Nat.card (PetrPortierVertex k) - I.ncard)
    le_rfl hI hb

/-- Exact integer upper bound $I_s(T_k) \le 3 + \lfloor 5k / 2 \rfloor$ for every
$k \in \mathbb{N}$ via Diminisher's strategy. -/
theorem compIndepSweller_petrPortierTree_le_nat (k : ℕ) :
    (petrPortierTree k).compIndepSweller ≤ 3 + 5 * k / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [compIndepSweller_petrPortierTree_zero]; omega
  · rw [(petrPortierTree k).compIndepSweller_eq_compIndepSwellerFrom_empty]
    refine (petrPortierTree k).compIndepSwellerFrom_le_of_forall_move
      (fun hdom ↦ False.elim <| not_isEmpty_of_nonempty (PetrPortierVertex k)
        ((petrPortierTree k).isDominatingSet_empty_iff.mp hdom))
      (fun s₁ _ ↦ ?_)
    let I₁ : Set (PetrPortierVertex k) := insert s₁ ∅
    have hs₁_indep : (petrPortierTree k).IsIndepSet I₁ := fun x hx y hy hne ↦ by
      simp only [I₁, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx hy
      exact False.elim (hne (hx.trans hy.symm))
    rcases s₁ with ⟨b₁, _ | ⟨j₀, c₀⟩⟩
    · let j₀ : Fin k := ⟨0, hk⟩
      have hj₀ : j₀ ∈ petrPortierUntouchedBranches b₁ I₁ := by
        rw [mem_petrPortierUntouchedBranches]; intro c hc; simp [I₁] at hc
      have hw := middleMove_notMem_setClosedNeighborSet hj₀
      obtain ⟨hI₂, _, _⟩ := indep_insert_step hs₁_indep hw
      have hb₂ : (b₁, none) ∈ insert (!b₁, some (j₀, 1)) I₁ :=
        Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hunt₁ : petrPortierUntouchedBranches b₁ I₁ = Finset.univ := by ext j; simp [I₁]
      have hmid₂ := card_middleBranches_insert_middle hj₀
      have hunt₂ : (petrPortierUntouchedBranches b₁ (insert (!b₁, some (j₀, 1)) I₁)).card + 1 =
          k := by
        rw [card_untouchedBranches_insert_middle hj₀, hunt₁, Finset.card_univ, Fintype.card_fin]
      have hstep := compIndepSwellerFrom_petrPortierTree_le_of_center_mem k hI₂ hb₂
      exact (petrPortierTree k).compIndepDiminisherFrom_le_of_exists_move
        ⟨(!b₁, some (j₀, 1)), hw, hstep.trans (by omega)⟩
    · let b : Bool := !b₁
      have hw : (b, none) ∉ (petrPortierTree k).setClosedNeighborSet I₁ := by
        rw [mem_setClosedNeighborSet]
        rintro (hm | ⟨y, hy, hadj⟩)
        · simp [I₁] at hm
        · rcases Set.mem_insert_iff.mp hy with rfl | hfalse
          · simp [b] at hadj
          · exact False.elim hfalse
      obtain ⟨hI₂, _, _⟩ := indep_insert_step hs₁_indep hw
      have herase_sub : Finset.univ.erase j₀ ⊆
          petrPortierUntouchedBranches b (insert (b, none) I₁) := by
        intro j hj; rw [Finset.mem_erase] at hj; rw [mem_petrPortierUntouchedBranches]
        intro c hc
        simp only [I₁, b, Bool.not_not, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
          Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false, false_or] at hc
        exact hj.1 hc.2.1
      have hunt₂ : k - 1 ≤ (petrPortierUntouchedBranches b (insert (b, none) I₁)).card := by
        have hcard := Finset.card_le_card herase_sub
        have herase : (Finset.univ.erase j₀).card + 1 = k := by
          rw [Finset.card_erase_add_one (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        omega
      have hstep :=
        compIndepSwellerFrom_petrPortierTree_le_of_center_mem k hI₂ (Set.mem_insert _ _)
      exact (petrPortierTree k).compIndepDiminisherFrom_le_of_exists_move
        ⟨(b, none), hw, hstep.trans (by omega)⟩

/-- Real-valued upper bound $I_s(T_k) \le \frac{5}{12} |V(T_k)| + \frac{13}{6}$ on the
Petr–Portier tree $T_k$. -/
theorem compIndepSweller_petrPortierTree_le (k : ℕ) :
    ((petrPortierTree k).compIndepSweller : ℝ) ≤
      (5 : ℝ) / 12 * (Nat.card (PetrPortierVertex k) : ℝ) + 13 / 6 := by
  have hnat : ((petrPortierTree k).compIndepSweller : ℝ) ≤ ((3 + 5 * k / 2 : ℕ) : ℝ) := by
    exact_mod_cast compIndepSweller_petrPortierTree_le_nat k
  have hdiv : ((5 * k / 2 : ℕ) : ℝ) ≤ (5 : ℝ) * (k : ℝ) / 2 := by
    have hmul : (2 : ℝ) * ((5 * k / 2 : ℕ) : ℝ) ≤ (5 : ℝ) * (k : ℝ) := by
      exact_mod_cast Nat.mul_div_le (5 * k) 2
    linarith
  rw [nat_card_petrPortierVertex]
  push_cast at hnat ⊢
  linarith

/-- For every $k \in \mathbb{N}$, there exists a tree $T$ on `Fin (2 * (3 * k + 1))` such that
$I_s(T) \le \frac{5}{12} \cdot 2(3k + 1) + \frac{13}{6}$. -/
theorem exists_isTree_compIndepSweller_le (k : ℕ) :
    ∃ T : SimpleGraph (Fin (2 * (3 * k + 1))),
      T.IsTree ∧
        (T.compIndepSweller : ℝ) ≤ (5 : ℝ) / 12 * ((2 * (3 * k + 1) : ℕ) : ℝ) + 13 / 6 := by
  let e : PetrPortierVertex k ≃ Fin (2 * (3 * k + 1)) :=
    Fintype.equivFinOfCardEq (card_petrPortierVertex k)
  let T : SimpleGraph (Fin (2 * (3 * k + 1))) := (petrPortierTree k).comap e.symm
  let iso : petrPortierTree k ≃g T := ⟨e, by simp [T]⟩
  refine ⟨T, iso.isTree_iff.mp (isTree_petrPortierTree k), ?_⟩
  rw [← iso.compIndepSweller_eq, ← nat_card_petrPortierVertex k]
  exact compIndepSweller_petrPortierTree_le k

/-! ### 3. Arbitrarily Large Extremal Trees and Disproof of Henning's Conjecture -/

/-- For every threshold $M \in \mathbb{N}$, there exists a tree $T$ on $n \ge M$ vertices
satisfying $I_s(T) \le \frac{5n + 26}{12}$. -/
theorem exists_arbitrarily_large_isTree_compIndepSweller_le (M : ℕ) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
      M ≤ n ∧ T.IsTree ∧ (T.compIndepSweller : ℝ) ≤ (5 * (n : ℝ) + 26) / 12 := by
  obtain ⟨T, hT, hle⟩ := exists_isTree_compIndepSweller_le M
  refine ⟨2 * (3 * M + 1), T, by omega, hT, hle.trans_eq ?_⟩
  ring

/-- Edge-size formulation: for every threshold $M \in \mathbb{N}$, there exists a tree $T$ on $n$
vertices with at least $M$ edges satisfying $I_s(T) \le \frac{5n + 26}{12}$. -/
theorem exists_arbitrarily_large_edgeSet_isTree_compIndepSweller_le (M : ℕ) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
      M ≤ T.edgeSet.ncard ∧ T.IsTree ∧ (T.compIndepSweller : ℝ) ≤ (5 * (n : ℝ) + 26) / 12 := by
  obtain ⟨T, hT, hle⟩ := exists_isTree_compIndepSweller_le M
  have hedge : T.edgeSet.ncard + 1 = 2 * (3 * M + 1) := by
    simpa using (isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mp hT).2
  refine ⟨2 * (3 * M + 1), T, by omega, hT, hle.trans_eq ?_⟩
  ring

/-- Every Petr–Portier tree $T_k$ with $k \ge 31$ (order $n = 2(3k + 1) \ge 188$) strictly
violates Henning's $\frac{3}{7} n$ lower bound: $I_s(T_k) < \frac{3}{7} |V(T_k)|$. -/
theorem compIndepSweller_petrPortierTree_lt_three_sevenths {k : ℕ} (hk : 31 ≤ k) :
    ((petrPortierTree k).compIndepSweller : ℝ) <
      (3 : ℝ) / 7 * (Nat.card (PetrPortierVertex k) : ℝ) := by
  have hle := compIndepSweller_petrPortierTree_le k
  have hn : (188 : ℝ) ≤ (Nat.card (PetrPortierVertex k) : ℝ) := by
    rw [nat_card_petrPortierVertex]
    exact_mod_cast (show 188 ≤ 2 * (3 * k + 1) by omega)
  linarith

/-- There exist arbitrarily large trees $T$ of order $n$ satisfying $I_s(T) < \frac{3}{7} n$. -/
theorem exists_arbitrarily_large_isTree_compIndepSweller_lt_three_sevenths (M : ℕ) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
      M ≤ n ∧ T.IsTree ∧ (T.compIndepSweller : ℝ) < (3 : ℝ) / 7 * (n : ℝ) := by
  let k := max M 31
  obtain ⟨T, hT, hle⟩ := exists_isTree_compIndepSweller_le k
  have hnM : M ≤ 2 * (3 * k + 1) := by
    have hMk : M ≤ k := le_max_left M 31; omega
  have hn188 : (188 : ℝ) ≤ ((2 * (3 * k + 1) : ℕ) : ℝ) := by
    have h31 : 31 ≤ k := le_max_right M 31
    exact_mod_cast (show 188 ≤ 2 * (3 * k + 1) by omega)
  refine ⟨2 * (3 * k + 1), T, hnM, hT, ?_⟩
  linarith

/-- Disproof of Henning's conjecture: it is false that every tree $T$ of order $n$ satisfies
$I_s(T) \ge \frac{3}{7} n$. -/
theorem not_forall_isTree_compIndepSweller_ge_three_sevenths :
    ¬ (∀ (n : ℕ) (T : SimpleGraph (Fin n)),
        T.IsTree → (3 : ℝ) / 7 * (n : ℝ) ≤ (T.compIndepSweller : ℝ)) := by
  intro h
  obtain ⟨n, T, _, hT, hlt⟩ :=
    exists_arbitrarily_large_isTree_compIndepSweller_lt_three_sevenths 0
  linarith [h n T hT]

end Papers.arxiv_2303_09993
