module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Finite matchability under the
   matroidal Hall's condition", arXiv:2305.12803, https://arxiv.org/abs/2305.12803, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.006. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.InfiniteMatroid.HallConjecture

/-!
# Preliminaries: Finitary Matroids, Matchability, and Augmenting Paths

This module formalizes Sections 1 and 2 of Attila Joó, "Finite matchability under the matroidal
Hall's condition" (`arXiv:2305.12803`), setting up the finitary independence axiomatization,
matchability and finite matchability, hereditariness of the matroidal Hall condition, reachability
cones in Edmonds' auxiliary exchange digraph, the augmenting-path span and arc-persistence lemmas,
and iterated augmentation reachability.

## Main declarations

- `Papers.arxiv_2305_12803.IsFinitarySystem`,
  `Papers.arxiv_2305_12803.finitary_iff_isFinitarySystem`,
  `Papers.arxiv_2305_12803.matroidOfFinitarySystem`: axiomatic characterization of finitary
  matroids via finite cardinality augmentation and finitary compactness.
- `Papers.arxiv_2305_12803.IsMatchable`, `Papers.arxiv_2305_12803.IsFinitelyMatchable`,
  `Papers.arxiv_2305_12803.IsMatchable.isFinitelyMatchable`,
  `Papers.arxiv_2305_12803.IsFinitelyMatchable.exists_finite_indep`: matchability and finite
  matchability of ordered matroid pairs, together with finite-spanning witness extraction and
  positive/negative witnesses on `[Nontrivial α]` and `ℕ`.
- `Papers.arxiv_2305_12803.hallCondition_delete_contract`: hereditariness of the matroidal Hall
  condition under deletion in the first matroid and contraction in the second.
- `Papers.arxiv_2305_12803.exchangeReachableSet`: set-sourced reachability `E(X, I)` in the
  auxiliary exchange digraph `D(I)`.
- `Papers.arxiv_2305_12803.augPath_symmDiff`,
  `Papers.arxiv_2305_12803.augPath_symmDiff_of_chain`,
  `Papers.arxiv_2305_12803.isAugmentingPath_iff_exists_chain_no_jump`,
  `Papers.arxiv_2305_12803.arc_pres_of_disjoint_augPath`: augmenting-path independence and span
  formulas, equivalence with chordless chains, and outgoing arc persistence.
- `Papers.arxiv_2305_12803.IterAugReachable`: inductive closure `𝒜(I)` under finite sequences
  of augmenting-path symmetric differences, preserving common independence, finiteness,
  cardinality monotonicity, and closure monotonicity.

## Source correspondence

In `Finite_matchability.tex` (`arXiv:2305.12803`):
- `\label{def: finitary matroid}` (axioms (I)–(IV)): `IsFinitarySystem`, `isFinitarySystem_def`,
  `finitary_iff_isFinitarySystem`, `matroidOfFinitarySystem`,
  `matroidOfFinitarySystem_ground`, `matroidOfFinitarySystem_indep`,
  `instFinitaryMatroidOfFinitarySystem`.
- Section 1 & Section 2 matchability definitions: `IsMatchable`, `isMatchable_def`,
  `IsFinitelyMatchable`, `isFinitelyMatchable_def`, `IsMatchable.isFinitelyMatchable`,
  `IsFinitelyMatchable.exists_finite_indep`.
- `\label{obs: Hall herdeit}`: `hallCondition_delete_contract`.
- Section 2 reachability set `E(X, I)`: `exchangeReachableSet`, `exchangeReachableSet_def`,
  `mem_exchangeReachableSet_iff`, `exchangeReachableSet_subset_ground`,
  `exchangeReachableSet_singleton`, `exchangeReachableSet_mono`, `subset_exchangeReachableSet`,
  `mem_exchangeReachableSet_of_exchangeArc`.
- `\label{lem: aug path x_0 x_2n}`: `augPath_symmDiff`, `augPath_symmDiff_of_chain`,
  `isAugmentingPath_iff_exists_chain_no_jump`.
- `\label{lem: arc pres aug}`: `arc_pres_of_disjoint_augPath`.
- Section 2 iterated augmentations `𝒜(I)`: `IterAugReachable`, `iterAugReachable_refl`,
  `iterAugReachable_single`, `IterAugReachable.step'`, `IterAugReachable.trans`,
  `IterAugReachable.indep_left`, `IterAugReachable.indep_right`, `IterAugReachable.indep`,
  `IterAugReachable.finite`, `IterAugReachable.ncard_le`,
  `IterAugReachable.closure_left_mono`, `IterAugReachable.closure_right_mono`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matroid

namespace Papers.arxiv_2305_12803

/-! ### 1. Finitary Matroids -/

section FinitaryMatroids

variable {α : Type*} {E : Set α} {Indep : Set α → Prop}

/-- An independence system `(E, Indep)` satisfies the finitary matroid axioms if `Indep ∅` holds,
`Indep` is downward closed under inclusion, finite independent sets satisfy cardinality
augmentation, a set is independent whenever all its finite subsets are independent, and every
independent set is a subset of `E`. -/
def IsFinitarySystem (E : Set α) (Indep : Set α → Prop) : Prop :=
  Indep ∅ ∧
    (∀ ⦃I J⦄, Indep J → I ⊆ J → Indep I) ∧
    (∀ ⦃I J⦄, Indep I → I.Finite → Indep J → J.Finite → I.ncard < J.ncard →
      ∃ e ∈ J, e ∉ I ∧ Indep (insert e I)) ∧
    (∀ I, (∀ J, J ⊆ I → J.Finite → Indep J) → Indep I) ∧
    (∀ I, Indep I → I ⊆ E)

/-- Definitional expansion of `IsFinitarySystem`. -/
lemma isFinitarySystem_def (E : Set α) (Indep : Set α → Prop) :
    IsFinitarySystem E Indep ↔
      Indep ∅ ∧
        (∀ ⦃I J⦄, Indep J → I ⊆ J → Indep I) ∧
        (∀ ⦃I J⦄, Indep I → I.Finite → Indep J → J.Finite → I.ncard < J.ncard →
          ∃ e ∈ J, e ∉ I ∧ Indep (insert e I)) ∧
        (∀ I, (∀ J, J ⊆ I → J.Finite → Indep J) → Indep I) ∧
        (∀ I, Indep I → I ⊆ E) :=
  Iff.rfl

/-- Empty-set axiom for `IsFinitarySystem`. -/
lemma IsFinitarySystem.indep_empty (h : IsFinitarySystem E Indep) : Indep ∅ := h.1

/-- Hereditary subset axiom for `IsFinitarySystem`. -/
lemma IsFinitarySystem.indep_subset (h : IsFinitarySystem E Indep) ⦃I J : Set α⦄
    (hJ : Indep J) (hIJ : I ⊆ J) : Indep I := h.2.1 hJ hIJ

/-- Finite cardinality augmentation axiom for `IsFinitarySystem`. -/
lemma IsFinitarySystem.indep_aug (h : IsFinitarySystem E Indep) ⦃I J : Set α⦄
    (hI : Indep I) (hIfin : I.Finite) (hJ : Indep J) (hJfin : J.Finite)
    (hlt : I.ncard < J.ncard) : ∃ e ∈ J, e ∉ I ∧ Indep (insert e I) :=
  h.2.2.1 hI hIfin hJ hJfin hlt

/-- Finitary compactness axiom for `IsFinitarySystem`. -/
lemma IsFinitarySystem.indep_compact (h : IsFinitarySystem E Indep) (I : Set α)
    (hfin : ∀ J, J ⊆ I → J.Finite → Indep J) : Indep I := h.2.2.2.1 I hfin

/-- Ground-set inclusion for `IsFinitarySystem`. -/
lemma IsFinitarySystem.subset_ground (h : IsFinitarySystem E Indep) (I : Set α)
    (hI : Indep I) : I ⊆ E := h.2.2.2.2 I hI

/-- A matroid `M` is `Matroid.Finitary` if and only if `(M.E, M.Indep)` satisfies
`IsFinitarySystem`. -/
theorem finitary_iff_isFinitarySystem (M : Matroid α) :
    M.Finitary ↔ IsFinitarySystem M.E M.Indep := by
  refine ⟨fun _ ↦ ⟨M.empty_indep, fun _ _ hJ hIJ ↦ hJ.subset hIJ,
    fun I J hI hIfin hJ hJfin hlt ↦ ?_, fun I h ↦ indep_of_forall_finite_subset_indep I h,
    fun _ hI ↦ hI.subset_ground⟩, fun h ↦ ⟨h.indep_compact⟩⟩
  have henc : I.encard < J.encard := by
    rw [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq]
    exact Nat.cast_lt.mpr hlt
  obtain ⟨e, ⟨heJ, heI⟩, hins⟩ := hI.augment hJ henc
  exact ⟨e, heJ, heI, hins⟩

/-- Constructs a finitary `Matroid α` from a witness `h : IsFinitarySystem E Indep`. -/
def matroidOfFinitarySystem {E : Set α} {Indep : Set α → Prop}
    (h : IsFinitarySystem E Indep) : Matroid α :=
  (IndepMatroid.ofFinitaryCardAugment E Indep h.indep_empty h.indep_subset h.indep_aug
    h.indep_compact h.subset_ground).matroid

/-- The ground set of `matroidOfFinitarySystem h` is `E`. -/
@[simp]
lemma matroidOfFinitarySystem_ground (h : IsFinitarySystem E Indep) :
    (matroidOfFinitarySystem h).E = E := rfl

/-- The independence predicate of `matroidOfFinitarySystem h` is `Indep`. -/
@[simp]
lemma matroidOfFinitarySystem_indep (h : IsFinitarySystem E Indep) :
    (matroidOfFinitarySystem h).Indep = Indep := rfl

/-- Every matroid built by `matroidOfFinitarySystem` is finitary. -/
instance instFinitaryMatroidOfFinitarySystem (h : IsFinitarySystem E Indep) :
    (matroidOfFinitarySystem h).Finitary :=
  (finitary_iff_isFinitarySystem _).mpr h

/-- Intended-domain witness: `unifOn Set.univ 1` on `ℕ` yields a finitary independence system
whose induced matroid recovers `unifOn Set.univ 1`. -/
theorem isFinitarySystem_unifOn_nat :
    IsFinitarySystem (univ : Set ℕ) (unifOn (univ : Set ℕ) 1).Indep :=
  (finitary_iff_isFinitarySystem _).mp inferInstance

/-- Reconstructing `unifOn Set.univ 1` on `ℕ` via `matroidOfFinitarySystem` recovers the
original matroid. -/
theorem matroidOfFinitarySystem_unifOn_nat_eq :
    matroidOfFinitarySystem isFinitarySystem_unifOn_nat = unifOn (univ : Set ℕ) 1 :=
  ext_indep rfl fun _ _ ↦ Iff.rfl

end FinitaryMatroids

/-! ### 2. Matchability and Finite Matchability -/

section Matchability

variable {α : Type*} {M N : Matroid α}

/-- An ordered pair `(M, N)` of matroids is *matchable* if `N` admits a base that is
independent in `M`. -/
def IsMatchable (M N : Matroid α) : Prop :=
  ∃ B, N.IsBase B ∧ M.Indep B

/-- Definitional expansion of `IsMatchable`. -/
lemma isMatchable_def (M N : Matroid α) :
    IsMatchable M N ↔ ∃ B, N.IsBase B ∧ M.Indep B :=
  Iff.rfl

/-- An ordered pair `(M, N)` of matroids is *finitely matchable* if every finite subset `F ⊆ N.E`
is `N`-spanned by an `M`-independent set `I`. -/
def IsFinitelyMatchable (M N : Matroid α) : Prop :=
  ∀ F ⊆ N.E, F.Finite → ∃ I, M.Indep I ∧ F ⊆ N.closure I

/-- Definitional expansion of `IsFinitelyMatchable`. -/
lemma isFinitelyMatchable_def (M N : Matroid α) :
    IsFinitelyMatchable M N ↔ ∀ F ⊆ N.E, F.Finite → ∃ I, M.Indep I ∧ F ⊆ N.closure I :=
  Iff.rfl

/-- Every matchable pair `(M, N)` is finitely matchable. -/
theorem IsMatchable.isFinitelyMatchable (h : IsMatchable M N) : IsFinitelyMatchable M N := by
  obtain ⟨B, hBN, hBM⟩ := h
  exact fun _ hF _ ↦ ⟨B, hBM, hBN.closure_eq.symm ▸ hF⟩

/-- When `N` is finitary and `(M, N)` is finitely matchable, every finite subset `F ⊆ N.E` is
`N`-spanned by a finite `M`-independent set. -/
theorem IsFinitelyMatchable.exists_finite_indep [N.Finitary] (h : IsFinitelyMatchable M N)
    {F : Set α} (hF : F ⊆ N.E) (hFfin : F.Finite) :
    ∃ I, M.Indep I ∧ I.Finite ∧ F ⊆ N.closure I := by
  obtain ⟨I, hIM, hFcl⟩ := h F hF hFfin
  obtain ⟨J, hJI, hJfin, -, hFJ⟩ := exists_subset_finite_closure_of_subset_closure hFfin hFcl
  exact ⟨J, hIM.subset hJI, hJfin, hFJ⟩

/-- Positive non-vacuity witness on `[Nontrivial α]`: there exist distinct finitary matroids
`M ≠ N` on a nonempty common ground set that are matchable and finitely matchable. -/
theorem exists_isMatchable_nonempty (α : Type*) [Nontrivial α] :
    ∃ M N : Matroid α,
      M.Finitary ∧ N.Finitary ∧ M.E.Nonempty ∧ M ≠ N ∧
        IsMatchable M N ∧ IsFinitelyMatchable M N := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := freeOn E
  let N : Matroid α := unifOn E 1
  have h2 : E.encard = ((2 : ℕ) : ℕ∞) := by simpa [E] using encard_pair hab
  have hne : M ≠ N := by
    intro heq
    have hEind : M.Indep E := freeOn_indep Subset.rfl
    rw [heq, unifOn_indep_iff, h2] at hEind
    exact absurd (Nat.cast_le (α := ℕ∞).mp hEind.2) (by decide)
  have haE : ({a} : Set α) ⊆ E := singleton_subset_iff.mpr (mem_insert a {b})
  have h1E : ((1 : ℕ) : ℕ∞) ≤ E.encard := h2 ▸ Nat.cast_le.mpr (by decide)
  have hBaseN : N.IsBase {a} := (unifOn_isBase_iff_of_le h1E).mpr ⟨haE, encard_singleton a⟩
  have hmatch : IsMatchable M N := ⟨{a}, hBaseN, freeOn_indep haE⟩
  exact ⟨M, N, inferInstance, inferInstance, ⟨a, mem_insert a {b}⟩, hne, hmatch,
    hmatch.isFinitelyMatchable⟩

/-- Negative witness on `[Nontrivial α]`: there exist finitary matroids `M, N` on a nonempty
common ground set failing both `IsFinitelyMatchable M N` and `IsMatchable M N`. -/
theorem exists_not_isFinitelyMatchable (α : Type*) [Nontrivial α] :
    ∃ M N : Matroid α,
      M.Finitary ∧ N.Finitary ∧ M.E.Nonempty ∧ M.E = N.E ∧
        ¬ IsFinitelyMatchable M N ∧ ¬ IsMatchable M N := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := unifOn E 1
  let N : Matroid α := freeOn E
  have h2 : E.encard = ((2 : ℕ) : ℕ∞) := by simpa [E] using encard_pair hab
  have hnot : ¬ IsFinitelyMatchable M N := by
    intro hfm
    obtain ⟨I, hIM, hEI⟩ := hfm E rfl.subset (by simp [E])
    rw [freeOn_closure_eq, subset_inter_iff] at hEI
    have hIE : I = E := Subset.antisymm hIM.subset_ground hEI.1
    rw [hIE, unifOn_indep_iff, h2] at hIM
    exact absurd (Nat.cast_le (α := ℕ∞).mp hIM.2) (by decide)
  exact ⟨M, N, inferInstance, inferInstance, ⟨a, mem_insert a {b}⟩, rfl, hnot,
    fun hm ↦ hnot hm.isFinitelyMatchable⟩

/-- Infinite finitary witness on `ℕ`: `(freeOn Set.univ, unifOn Set.univ 1)` is a pair of
distinct finitary matroids that is matchable and finitely matchable. -/
theorem unifOn_nat_matchable_and_finitelyMatchable :
    (freeOn (univ : Set ℕ)).Finitary ∧ (unifOn (univ : Set ℕ) 1).Finitary ∧
      IsMatchable (freeOn (univ : Set ℕ)) (unifOn (univ : Set ℕ) 1) ∧
        IsFinitelyMatchable (freeOn (univ : Set ℕ)) (unifOn (univ : Set ℕ) 1) := by
  have h1le : ((1 : ℕ) : ℕ∞) ≤ (univ : Set ℕ).encard :=
    (encard_singleton (0 : ℕ)).symm.trans_le (encard_mono (subset_univ {0}))
  have hB : (unifOn (univ : Set ℕ) 1).IsBase {0} :=
    (unifOn_isBase_iff_of_le h1le).mpr ⟨subset_univ {0}, encard_singleton 0⟩
  have hm : IsMatchable (freeOn (univ : Set ℕ)) (unifOn (univ : Set ℕ) 1) :=
    ⟨{0}, hB, freeOn_indep (subset_univ {0})⟩
  exact ⟨inferInstance, inferInstance, hm, hm.isFinitelyMatchable⟩

/-- Infinite negative witness on `ℕ`: `(unifOn Set.univ 1, freeOn Set.univ)` fails finite
matchability. -/
theorem not_isFinitelyMatchable_unifOn_freeOn_nat :
    ¬ IsFinitelyMatchable (unifOn (univ : Set ℕ) 1) (freeOn (univ : Set ℕ)) := by
  intro hfm
  let F : Set ℕ := {0, 1}
  obtain ⟨I, hIM, hFI⟩ := hfm F (subset_univ F) (by simp [F])
  rw [freeOn_closure_eq, inter_univ] at hFI
  rw [unifOn_indep_iff] at hIM
  have h2 : F.encard = ((2 : ℕ) : ℕ∞) := encard_pair (by decide)
  have hle : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := h2 ▸ (encard_mono hFI).trans hIM.2
  exact absurd (Nat.cast_le (α := ℕ∞).mp hle) (by decide)

end Matchability

/-! ### 3. Hereditary Matroidal Hall Condition -/

section HallCondition

variable {α : Type*} {M N : Matroid α}

/-- Hereditariness of the matroidal Hall condition: if `M.HasMatroidalHallCondition N`, then
`(M ＼ X).HasMatroidalHallCondition (N ／ X)` for every `X : Set α`. -/
theorem hallCondition_delete_contract (h : M.HasMatroidalHallCondition N) (X : Set α) :
    (M ＼ X).HasMatroidalHallCondition (N ／ X) :=
  h.delete_contract X

end HallCondition

/-! ### 4. Reachable Set `E(X, I)` in the Exchange Digraph -/

section ExchangeReachableSet

variable {α : Type*} {M N : Matroid α} {I X Y : Set α} {x y z : α}

/-- The set `E(X, I)` of ground elements of `M` reachable from `X` via directed walks in
`M.exchangeArc N I`. -/
def exchangeReachableSet (M N : Matroid α) (I X : Set α) : Set α :=
  {y ∈ M.E | ∃ x ∈ X, Relation.ReflTransGen (M.exchangeArc N I) x y}

/-- Definitional expansion of `exchangeReachableSet`. -/
lemma exchangeReachableSet_def (M N : Matroid α) (I X : Set α) :
    exchangeReachableSet M N I X =
      {y ∈ M.E | ∃ x ∈ X, Relation.ReflTransGen (M.exchangeArc N I) x y} :=
  rfl

/-- Membership characterization for `exchangeReachableSet`. -/
@[simp, grind =]
lemma mem_exchangeReachableSet_iff :
    y ∈ exchangeReachableSet M N I X ↔
      y ∈ M.E ∧ ∃ x ∈ X, Relation.ReflTransGen (M.exchangeArc N I) x y :=
  Iff.rfl

/-- `exchangeReachableSet M N I X` is contained in `M.E`. -/
lemma exchangeReachableSet_subset_ground (M N : Matroid α) (I X : Set α) :
    exchangeReachableSet M N I X ⊆ M.E := fun _ h ↦ h.1

/-- On a singleton `{x}`, `exchangeReachableSet M N I {x}` equals `M.exchangeReachable N I x`. -/
lemma exchangeReachableSet_singleton (M N : Matroid α) (I : Set α) (x : α) :
    exchangeReachableSet M N I {x} = M.exchangeReachable N I x := by
  ext y; simp

/-- Monotonicity of `exchangeReachableSet` in the source set `X`. -/
lemma exchangeReachableSet_mono {X Y : Set α} (hXY : X ⊆ Y) :
    exchangeReachableSet M N I X ⊆ exchangeReachableSet M N I Y :=
  fun _ ⟨hyE, x, hx, hxy⟩ ↦ ⟨hyE, x, hXY hx, hxy⟩

/-- Every subset `X ⊆ M.E` is contained in `exchangeReachableSet M N I X`. -/
lemma subset_exchangeReachableSet (hX : X ⊆ M.E) :
    X ⊆ exchangeReachableSet M N I X :=
  fun x hx ↦ ⟨hX hx, x, hx, .refl⟩

/-- `exchangeReachableSet M N I X` is closed under outgoing `M.exchangeArc N I` steps when
`M.E = N.E` and `I ⊆ M.E`. -/
lemma mem_exchangeReachableSet_of_exchangeArc (hE : M.E = N.E) (hIE : I ⊆ M.E)
    (hy : y ∈ exchangeReachableSet M N I X) (hyz : M.exchangeArc N I y z) :
    z ∈ exchangeReachableSet M N I X := by
  obtain ⟨_, x, hxX, hxy⟩ := hy
  exact ⟨hyz.right_mem_ground hE hIE, x, hxX, hxy.tail hyz⟩

/-- Membership in `exchangeReachableSet M N I X` as union over `x ∈ X` of
`M.exchangeReachable N I x`. -/
lemma mem_exchangeReachableSet_iff_exists_mem_exchangeReachable :
    y ∈ exchangeReachableSet M N I X ↔ ∃ x ∈ X, y ∈ M.exchangeReachable N I x := by
  simp only [mem_exchangeReachableSet_iff, mem_exchangeReachable_iff]
  exact ⟨fun ⟨hyE, x, hx, hxy⟩ ↦ ⟨x, hx, hyE, hxy⟩, fun ⟨x, hx, hyE, hxy⟩ ↦ ⟨hyE, x, hx, hxy⟩⟩

end ExchangeReachableSet

/-! ### 5. Augmenting Path Span Formulas and Arc Persistence -/

section AugmentingPaths

variable {α : Type*} {M N : Matroid α} {I P : Set α}

/-- Augmenting a common independent set `I` along an augmenting path `P` yields a common
independent set `symmDiff I P` whose `M`-closure is `M.closure (insert (augmentingPathEnd hP) I)`
and whose `N`-closure is `N.closure (insert (augmentingPathStart hP) I)`. -/
theorem augPath_symmDiff (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hP : M.IsAugmentingPath N I P) :
    M.Indep (symmDiff I P) ∧ N.Indep (symmDiff I P) ∧
      M.closure (symmDiff I P) = M.closure (insert (Matroid.augmentingPathEnd hP) I) ∧
      N.closure (symmDiff I P) = N.closure (insert (Matroid.augmentingPathStart hP) I) :=
  ⟨hP.indep_symmDiff_left hE hIM, hP.indep_symmDiff_right hE hIN,
    hP.closure_symmDiff_insert_end hE hIM, hP.closure_symmDiff_insert_start hE hIN⟩

/-- Explicit-chain form of `augPath_symmDiff` for an augmenting path `P = range x` represented by
`x : Fin (2 * n + 1) → α`. -/
theorem augPath_symmDiff_of_chain (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hP : M.IsAugmentingPath N I P) {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P) :
    M.Indep (symmDiff I P) ∧ N.Indep (symmDiff I P) ∧
      M.closure (symmDiff I P) = M.closure (insert (x ⟨2 * n, by omega⟩) I) ∧
      N.closure (symmDiff I P) = N.closure (insert (x 0) I) :=
  ⟨hP.indep_symmDiff_left hE hIM, hP.indep_symmDiff_right hE hIN,
    hP.closure_symmDiff_left hE hIM hx hxP, hP.closure_symmDiff_right hE hIN hx hxP⟩

/-- Any augmenting chain `x : Fin (2 * n + 1) → α` without forward jumping arcs has range an
augmenting path `Matroid.IsAugmentingPath`. -/
theorem isAugmentingPath_of_isAugmentingChain_no_jump (hE : M.E = N.E) (hIE : I ⊆ M.E)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : M.IsAugmentingChain N I x)
    (hnojump : ∀ i j : Fin (2 * n + 1), (i : ℕ) + 1 < (j : ℕ) →
      ¬ M.exchangeArc N I (x i) (x j)) :
    M.IsAugmentingPath N I (range x) := by
  refine ⟨⟨n, x, hx, rfl⟩, fun Q ⟨m, y, hy, hyQ⟩ hQsub ↦ ?_⟩
  subst hyQ
  have hprefix : ∀ k : ℕ, (hk : k < 2 * m + 1) →
      ∃ hkx : k < 2 * n + 1, y ⟨k, hk⟩ = x ⟨k, hkx⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · intro _
        have hy0_mem : y 0 ∈ range x \ N.closure I :=
          ⟨hQsub (mem_range_self 0), hy.start_mem.2⟩
        rw [hx.range_sdiff_closure_right hE hIE, mem_singleton_iff] at hy0_mem
        exact ⟨by omega, hy0_mem⟩
      · intro hk1
        obtain ⟨hkx, hkeq⟩ := ih k (Nat.lt_succ_self k) (by omega)
        have hk_ne_last : (⟨k, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ :=
          Fin.ne_of_val_ne (by simp; omega)
        have hyk_cl : y ⟨k, by omega⟩ ∈ M.closure I :=
          hy.mem_closure_left_of_ne_last hE hIE hk_ne_last
        have hk_lt_2n : k < 2 * n := by
          by_contra hge
          have hkeq2n : k = 2 * n := by omega
          have hxend : x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure I := hx.end_mem
          have : x ⟨k, hkx⟩ = x ⟨2 * n, by omega⟩ := congrArg x (Fin.ext hkeq2n)
          exact hxend.2 (this ▸ hkeq ▸ hyk_cl)
        have hk1x : k + 1 < 2 * n + 1 := by omega
        obtain ⟨j, hj⟩ : y ⟨k + 1, hk1⟩ ∈ range x := hQsub (mem_range_self _)
        have hk1_le_j : k + 1 ≤ (j : ℕ) := by
          by_contra hlt
          have hj_lt : (j : ℕ) < k + 1 := Nat.lt_of_not_ge hlt
          obtain ⟨hjx, hjeq⟩ := ih j hj_lt (by omega)
          have hyeq : y ⟨j, by omega⟩ = y ⟨k + 1, hk1⟩ := by
            rw [hjeq, show (⟨j, hjx⟩ : Fin (2 * n + 1)) = j from Fin.ext rfl, hj]
          have hidx := congrArg Fin.val (hy.injective hyeq)
          dsimp only at hidx
          omega
        have harc : M.exchangeArc N I (x ⟨k, hkx⟩) (x j) := by
          have hy_step := hy.exchangeArc_step ⟨k, by omega⟩
          dsimp only [Fin.castSucc_mk, Fin.succ_mk] at hy_step
          rwa [hkeq, ← hj] at hy_step
        have hnot_lt : ¬ (k + 1 < (j : ℕ)) := fun hlt ↦
          hnojump ⟨k, hkx⟩ j (by dsimp only; exact hlt) harc
        have hj_eq : j = ⟨k + 1, hk1x⟩ := Fin.ext (by dsimp; omega)
        exact ⟨hk1x, hj.symm.trans (congrArg x hj_eq)⟩
  obtain ⟨hmn_lt, hlast_eq⟩ := hprefix (2 * m) (by omega)
  have hlast_notcl : x ⟨2 * m, hmn_lt⟩ ∉ M.closure I := by
    rw [← hlast_eq]
    exact hy.end_mem.2
  have hlast_fin : (⟨2 * m, hmn_lt⟩ : Fin (2 * n + 1)) = ⟨2 * n, by omega⟩ :=
    (hx.notMem_closure_left_iff hE hIE ⟨2 * m, hmn_lt⟩).mp hlast_notcl
  have hm_eq : m = n := by
    have := congrArg Fin.val hlast_fin
    dsimp only at this
    omega
  have hcard : (range x).ncard ≤ (range y).ncard := by
    rw [hx.ncard_range, hy.ncard_range, hm_eq]
  exact (eq_of_subset_of_ncard_le hQsub hcard (finite_range x)).symm.subset

/-- Characterization of `Matroid.IsAugmentingPath` as sets admitting an `IsAugmentingChain`
without forward jumping arcs. -/
theorem isAugmentingPath_iff_exists_chain_no_jump (hE : M.E = N.E) (hIE : I ⊆ M.E) :
    M.IsAugmentingPath N I P ↔
      ∃ (n : ℕ) (x : Fin (2 * n + 1) → α),
        M.IsAugmentingChain N I x ∧
        (∀ i j : Fin (2 * n + 1), (i : ℕ) + 1 < (j : ℕ) → ¬ M.exchangeArc N I (x i) (x j)) ∧
        range x = P := by
  refine ⟨fun hP ↦ ?_, fun ⟨n, x, hx, hnojump, hxP⟩ ↦
    hxP ▸ isAugmentingPath_of_isAugmentingChain_no_jump hE hIE hx hnojump⟩
  obtain ⟨n, x, hx, hxP⟩ := hP.exists_chain
  exact ⟨n, x, hx, fun _ _ hij ↦ hP.not_exchangeArc_of_add_one_lt hE hx hxP hij, hxP⟩

/-- Outgoing arc persistence under augmenting-path symmetric difference: if `P` avoids `x` and
all out-neighbours of `x` in `D(I)`, then every outgoing arc from `x` in `D(I)` persists in
`D(symmDiff I P)`. -/
theorem arc_pres_of_disjoint_augPath (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hP : M.IsAugmentingPath N I P) {x : α} (hxP : x ∉ P)
    (hout : ∀ y, M.exchangeArc N I x y → y ∉ P) :
    ∀ y, M.exchangeArc N I x y → M.exchangeArc N (symmDiff I P) x y :=
  fun _ hy ↦ hP.exchangeArc_symmDiff hE hIM hIN hxP hout hy

end AugmentingPaths

/-! ### 6. Iterated Augmentation Reachability `𝒜(I)` -/

section IterAugReachable

variable {α : Type*} {M N : Matroid α} {I J K P : Set α}

/-- `IterAugReachable M N I J` holds when `J` is obtained from `I` by a finite sequence of
augmenting-path symmetric-difference steps (`J ∈ 𝒜(I)`). -/
inductive IterAugReachable (M N : Matroid α) : Set α → Set α → Prop
  | refl {I : Set α} : IterAugReachable M N I I
  | step {I K J : Set α} (hIK : IterAugReachable M N I K) (P : Set α)
      (hP : M.IsAugmentingPath N K P) (hKJ : J = symmDiff K P) :
      IterAugReachable M N I J

/-- Reflexivity of `IterAugReachable`. -/
lemma iterAugReachable_refl (M N : Matroid α) (I : Set α) : IterAugReachable M N I I :=
  .refl

/-- Single augmenting-path step in `IterAugReachable`. -/
lemma iterAugReachable_single (hP : M.IsAugmentingPath N I P) :
    IterAugReachable M N I (symmDiff I P) :=
  IterAugReachable.refl.step P hP rfl

/-- Right-extension step for `IterAugReachable` directly yielding `symmDiff K P`. -/
lemma IterAugReachable.step' (hIK : IterAugReachable M N I K) (P : Set α)
    (hP : M.IsAugmentingPath N K P) : IterAugReachable M N I (symmDiff K P) :=
  hIK.step P hP rfl

/-- Transitivity of `IterAugReachable`. -/
lemma IterAugReachable.trans (hIJ : IterAugReachable M N I J)
    (hJK : IterAugReachable M N J K) : IterAugReachable M N I K := by
  induction hJK with
  | refl => exact hIJ
  | step _ P hP h => exact ‹IterAugReachable M N I _›.step P hP h

/-- Left-extension step for `IterAugReachable`. -/
lemma IterAugReachable.head (hP : M.IsAugmentingPath N I P)
    (hPJ : IterAugReachable M N (symmDiff I P) J) : IterAugReachable M N I J :=
  (iterAugReachable_single hP).trans hPJ

/-- `IterAugReachable` preserves independence in `M`. -/
lemma IterAugReachable.indep_left (hE : M.E = N.E) (hIM : M.Indep I)
    (h : IterAugReachable M N I J) : M.Indep J := by
  induction h with
  | refl => exact hIM
  | step _ _ hP hKJ ih => subst hKJ; exact hP.indep_symmDiff_left hE ih

/-- `IterAugReachable` preserves independence in `N`. -/
lemma IterAugReachable.indep_right (hE : M.E = N.E) (hIN : N.Indep I)
    (h : IterAugReachable M N I J) : N.Indep J := by
  induction h with
  | refl => exact hIN
  | step _ _ hP hKJ ih => subst hKJ; exact hP.indep_symmDiff_right hE ih

/-- `IterAugReachable` preserves common independence in `M` and `N`. -/
lemma IterAugReachable.indep (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (h : IterAugReachable M N I J) : M.Indep J ∧ N.Indep J :=
  ⟨h.indep_left hE hIM, h.indep_right hE hIN⟩

/-- `IterAugReachable` preserves finiteness. -/
lemma IterAugReachable.finite (hIfin : I.Finite) (h : IterAugReachable M N I J) : J.Finite := by
  induction h with
  | refl => exact hIfin
  | step _ _ hP hKJ ih => subst hKJ; exact (ih.union hP.finite).subset symmDiff_subset_union

/-- Every set reachable from a finite set `I` via `IterAugReachable` has `ncard` at least
`I.ncard`. -/
lemma IterAugReachable.ncard_le (hE : M.E = N.E) (hIfin : I.Finite)
    (h : IterAugReachable M N I J) : I.ncard ≤ J.ncard := by
  induction h with
  | refl => exact le_rfl
  | step hIK _ hP hKJ ih =>
    subst hKJ
    rw [hP.ncard_symmDiff hE (hIK.finite hIfin)]
    omega

/-- `IterAugReachable` is monotone with respect to `M.closure` when `I` is `M`-independent and
`M.E = N.E`. -/
theorem IterAugReachable.closure_left_mono (hE : M.E = N.E) (hIM : M.Indep I)
    (h : IterAugReachable M N I J) : M.closure I ⊆ M.closure J := by
  induction h with
  | refl => exact Subset.rfl
  | step hIK _ hP hKJ ih =>
    subst hKJ
    have hKM := hIK.indep_left hE hIM
    rw [hP.closure_symmDiff_insert_end hE hKM]
    exact ih.trans (M.closure_subset_closure (subset_insert _ _))

/-- `IterAugReachable` is monotone with respect to `N.closure` when `I` is `N`-independent and
`M.E = N.E`. -/
theorem IterAugReachable.closure_right_mono (hE : M.E = N.E) (hIN : N.Indep I)
    (h : IterAugReachable M N I J) : N.closure I ⊆ N.closure J := by
  induction h with
  | refl => exact Subset.rfl
  | step hIK _ hP hKJ ih =>
    subst hKJ
    have hKN := hIK.indep_right hE hIN
    rw [hP.closure_symmDiff_insert_start hE hKN]
    exact ih.trans (N.closure_subset_closure (subset_insert _ _))

/-- Positive non-vacuity witness on `[Nontrivial α]`: there exist common independent sets `I ≠ J`
connected by `IterAugReachable`. -/
theorem exists_iterAugReachable_ne (α : Type*) [Nontrivial α] :
    ∃ (M N : Matroid α) (I J : Set α),
      M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ I ≠ J ∧ IterAugReachable M N I J := by
  obtain ⟨M, N, I, P, hE, hIM, hIN, hP⟩ := exists_isAugmentingPath α
  have hne : I ≠ symmDiff I P := by
    intro heq
    obtain ⟨x, hxP⟩ := hP.nonempty
    have : x ∈ symmDiff I P ↔ x ∈ I := by rw [← heq]
    simp [Set.mem_symmDiff, hxP] at this
  exact ⟨M, N, I, symmDiff I P, hE, hIM, hIN, hne, iterAugReachable_single hP⟩

end IterAugReachable

end Papers.arxiv_2305_12803
