module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann-Kathrin Elm, Hendrik Heine,
   "Limit-closed Profiles", arXiv:2309.06954, https://arxiv.org/abs/2309.06954. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SeparationSystem.ProfileUncrossing
public import Papers.arxiv_2309_06954.PointedSubuniverse
import Papers.arxiv_2309_06954.EquivalenceClasses

/-!
# A Tangle-Tree Theorem for Submodular Separation Systems

Under standard Lean axioms, this module formalizes the inductive tree-set construction and main
tangle-tree theorem of Section 5 of Ann-Kathrin Elm and Hendrik Heine,
*Limit-closed Profiles*, `arXiv:2309.06954` (`v1`).

## Main declarations

* `Papers.arxiv_2309_06954.stepUnion`, `subset_stepUnion`, `lem_step_treeSet`,
  `lem_step_maximal`: one-step union `T_{k+1} = T_k ∪ ⋃_P T_P` and its inductive invariants
  (`limitclosedprofiles.tex`, L450--482).
* `Papers.arxiv_2309_06954.thm_main_with_rem_hereditary`, `thm_main`, `rem_main_maximal`,
  `thm_main_of_isOrderBoundedChainClosed`: Main Theorem and Remark (L353--359),
  both under `ProfileOf.IsHereditarilyClosed` and under `IsOrderBoundedChainClosed U` with
  `ProfileOf.IsClosed`.

## Source correspondence

Corresponds to the inductive construction and Main Theorem of Section 5 in
`limitclosedprofiles.tex` (`arXiv:2309.06954v1`):
* Inductive invariants (`limitclosedprofiles.tex`, L368--376):
  `LevelTree`, `levelZero`, `levelStep`, `levelSeq`.
* `T_{k+1}` union and step lemmas (`limitclosedprofiles.tex`, L450--482):
  `Papers.arxiv_2309_06954.stepUnion`, `Papers.arxiv_2309_06954.subset_stepUnion`,
  `Papers.arxiv_2309_06954.lem_step_treeSet`, `Papers.arxiv_2309_06954.lem_step_maximal`.
* Main Theorem `\label{main}` and Remark (`limitclosedprofiles.tex`, L353--359, L484--487):
  `Papers.arxiv_2309_06954.thm_main_with_rem_hereditary`,
  `Papers.arxiv_2309_06954.thm_main`,
  `Papers.arxiv_2309_06954.rem_main_maximal`,
  `Papers.arxiv_2309_06954.thm_main_of_isOrderBoundedChainClosed`.

## Formalization Notes

* Section 5 (`limitclosedprofiles.tex`, L378--379, L416) claims that for closed profiles in any
  submodular universe `U`, the `≤ k`-separations of `U_P` are chain-closed, every profile in
  `\mathcal{Q}_P` is closed, and `X` has a least element. `Counterexamples.lean` refutes all
  three claims at `k = 1` on `Set ℕ` (`section5_induced_closed_counterexample`). Strengthening
  to `ProfileOf.IsHereditarilyClosed` (`thm_main`) or `IsOrderBoundedChainClosed U`
  (`thm_main_of_isOrderBoundedChainClosed`) restores all results.
-/

public section

namespace Papers.arxiv_2309_06954

open Combinatorics Combinatorics.SeparationOrder
open Combinatorics.SeparationLattice (Subuniv)
open Combinatorics.SubmodularUniverse
open Combinatorics.ProfileOf hiding Distinguishes distinguishes_def distinguishes_iff
  distinguishes_comm distinguishes_rev_iff
open scoped Combinatorics.SeparationOrder

/-! ### Part 3: Inductive Tree Sets `T_k` and Main Theorem -/
section InductiveTangleTree

variable {U : Type*} [SubmodularUniverse U]

private lemma induce_congr {P : ProfileOf U} {l₁ l₂ : ℕ} (h₁ : l₁ ≤ P.order) (h₂ : l₂ ≤ P.order)
    (heq : l₁ = l₂) : P.induce l₁ h₁ = P.induce l₂ h₂ := by subst heq; rfl

private lemma distinguishes_induce_iff {P Q : ProfileOf U} {l m : ℕ}
    (hl : l ≤ P.order) (hm : m ≤ Q.order) {t : U} (htl : ord t < l) (htm : ord t < m) :
    ProfileOf.Distinguishes t (P.induce l hl) (Q.induce m hm) ↔
      ProfileOf.Distinguishes t P Q := by
  have hitl : ord (rev t) < l := by rwa [ord_rev]
  have hitm : ord (rev t) < m := by rwa [ord_rev]
  simp only [ProfileOf.distinguishes_iff, SeparationLattice.distinguishes_iff, mem_toSet_iff,
    mem_induce_iff, htl, htm, hitl, hitm, and_true]

private lemma efficientlyDistinguishes_of_induce {P Q : ProfileOf U} {l m : ℕ}
    (hl : l ≤ P.order) (hm : m ≤ Q.order) {t : U}
    (ht : EfficientlyDistinguishes t (P.induce l hl) (Q.induce m hm)) :
    EfficientlyDistinguishes t P Q := by
  have htl : ord t < l := by simpa only [order_induce] using ht.distinguishes.ord_lt_left
  have htm : ord t < m := by simpa only [order_induce] using ht.distinguishes.ord_lt_right
  refine efficientlyDistinguishes_iff.mpr ⟨(distinguishes_induce_iff hl hm htl htm).mp
    ht.distinguishes, fun u hu ↦ ?_⟩
  by_contra! hult
  exact Nat.not_le_of_lt hult
    (ht.ord_le ((distinguishes_induce_iff hl hm (hult.trans htl) (hult.trans htm)).mpr hu))

private lemma exists_fiber_treeSet {Ps : Set (ProfileOf U)}
    (hreg : ∀ R ∈ Ps, R.IsRegular) (hrob : ∀ R ∈ Ps, R.IsRobust)
    (hcl : ∀ R ∈ Ps, R.IsHereditarilyClosed)
    {k : ℕ} {T_k : Set U} (hTk_nest : IsNested T_k) (hTk_ord : ∀ ⦃t : U⦄, t ∈ T_k → ord t < k)
    (hTk_eff : ∀ ⦃t : U⦄, t ∈ T_k →
      ∃ R₁ ∈ inducedProfiles Ps k, ∃ R₂ ∈ inducedProfiles Ps k, EfficientlyDistinguishes t R₁ R₂)
    {P : ProfileOf U} (hPk : P ∈ inducedProfiles Ps k) :
    ∃ T_P : Set U, T_P ⊆ (pointedSubuniverse (maxProfileTree P T_k) : Set U) ∧
      IsRegularTreeSet T_P ∧ (∀ ⦃t : U⦄, t ∈ T_P → ord t = k ∧ ∃ Q₁ ∈ fiberProfiles Ps k P,
        ∃ Q₂ ∈ fiberProfiles Ps k P, EfficientlyDistinguishes t Q₁ Q₂) ∧
      (∀ ⦃Q₁ Q₂ : ProfileOf U⦄, Q₁ ∈ fiberProfiles Ps k P → Q₂ ∈ fiberProfiles Ps k P →
        Q₁ ≠ Q₂ → ∃ t ∈ T_P, EfficientlyDistinguishes t Q₁ Q₂) ∧
      (∀ Q ∈ fiberProfiles Ps k P, ∀ s ∈ (Q : Set U) ∩ T_P,
        ∃ m, Maximal (· ∈ (Q : Set U) ∩ T_P) m ∧ s ≤ m) := by
  let N_P := maxProfileTree P T_k
  let A := pointedSubuniverse N_P
  let F := fiberProfiles Ps k P
  let S_A : Set A := ordSubsys A (k + 1)
  have hSA_inv : IsRevClosed S_A := isRevClosed_ordSubsys (k + 1)
  obtain ⟨T', hT'S, hT'tree, hT'dist, hT'min, hT'max⟩ := cor_nonregular_abstract_universe hSA_inv
    (by rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
        simpa only [S_A, order_restrictSubuniv, ← (mem_fiberProfiles_iff.mp hQ).2.1] using
          ProfileOf.isClosed_iff.mp (isClosed_restrictPointed N_P
            (isClosed_of_mem_inducedProfiles hcl (mem_fiberProfiles_iff.mp hQ).1)))
    (lem_orderly_ordSubsys (Ps := restrictSubuniv A '' F)
      (by rintro _ ⟨Q, hQ, rfl⟩
          rw [order_restrictSubuniv]
          exact (mem_fiberProfiles_iff.mp hQ).2.1)
      ⟨restrictSubuniv A P, by
        rintro _ ⟨Q, hQ, rfl⟩
        obtain ⟨_, _, hle, rfl⟩ := mem_fiberProfiles_iff.mp hQ
        exact (restrictSubuniv_induce A Q k hle).symm⟩)
  let T_P : Set U := Subtype.val '' T'
  have hpull_dist : ∀ {t' : A} {Q₁ Q₂ : ProfileOf U},
      SeparationLattice.Distinguishes t' (restrictSubuniv A Q₁ : Set A)
        (restrictSubuniv A Q₂ : Set A) → ProfileOf.Distinguishes (t' : U) Q₁ Q₂ :=
    fun {t' _ _} hd ↦ by
      rcases SeparationLattice.distinguishes_iff.mp hd with ⟨hnd, hmem⟩
      refine ProfileOf.distinguishes_iff.mpr (SeparationLattice.distinguishes_iff.mpr ⟨?_, ?_⟩)
      · rw [isDegenerate_iff] at hnd ⊢
        exact fun h ↦ hnd (Subtype.ext (by simpa only [A.coe_rev] using h))
      · simpa only [mem_toSet_iff, mem_restrictSubuniv_iff, A.coe_rev] using hmem
  have hTP_eff : ∀ ⦃t : U⦄, t ∈ T_P → ord t = k ∧
      ∃ Q₁ ∈ F, ∃ Q₂ ∈ F, EfficientlyDistinguishes t Q₁ Q₂ := by
    rintro _ ⟨t', ht', rfl⟩
    have ht'_ord : ord (t' : U) < k + 1 := by
      simpa only [Subuniv.coe_ord] using mem_ordSubsys_iff.mp (hT'S ht')
    obtain ⟨_, ⟨_, ⟨Q₁, hQ₁, rfl⟩, rfl⟩, _, ⟨_, ⟨Q₂, hQ₂, rfl⟩, rfl⟩, hd⟩ := hT'min t' ht'
    have hdU := hpull_dist hd
    have htk : ord (t' : U) = k :=
      by_contra fun _ ↦ not_distinguishes_of_mem_fiberProfiles hQ₁ hQ₂ (by omega) hdU
    refine ⟨htk, Q₁, hQ₁, Q₂, hQ₂, efficientlyDistinguishes_iff.mpr ⟨hdU, fun _ hu ↦ ?_⟩⟩
    by_contra! hlt
    exact not_distinguishes_of_mem_fiberProfiles hQ₁ hQ₂ (by omega) hu
  have hTP_reg : IsRegularTreeSet T_P := by
    let S'' := Subsep.ofIsRevClosed hSA_inv
    rcases isTreeSet_iff.mp hT'tree with ⟨hinv', hnest', _⟩
    have lift : ∀ {x : A} (hx : x ∈ T'), (⟨x, (Subsep.mem_ofIsRevClosed hSA_inv).mpr
        (hT'S hx)⟩ : S'') ∈ subsepPull S'' T' := fun hx ↦ mem_subsepPull_iff.mpr hx
    refine isRegularTreeSet_iff.mpr ⟨?_, isNested_iff.mpr ?_, fun t ht ↦ ?_⟩
    · rintro _ ⟨t', ht', rfl⟩
      exact ⟨rev t', mem_subsepPull_iff.mp (hinv'.rev_mem (lift ht')), A.coe_rev t'⟩
    · rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
      have hle : ∀ {a b : S''}, a ≤ b ↔ ((a.1 : U) ≤ (b.1 : U)) := fun {_ _} ↦ A.coe_le_coe.symm
      simpa only [isNestedPair_iff, hle, Subsep.coe_rev, A.coe_rev] using
        isNested_iff.mp hnest' (lift ht₁) (lift ht₂)
    · obtain ⟨_, Q₁, hQ₁, Q₂, hQ₂, heff⟩ := hTP_eff ht
      have hr₁ := isRegular_of_mem_inducedProfiles hreg (mem_fiberProfiles_iff.mp hQ₁).1
      have hr₂ := isRegular_of_mem_inducedProfiles hreg (mem_fiberProfiles_iff.mp hQ₂).1
      rcases (SeparationLattice.distinguishes_iff.mp
        (ProfileOf.distinguishes_iff.mp heff.distinguishes)).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [⟨fun hs ↦ hr₂.not_isCoSmall h₂ (isCoSmall_rev_iff.mpr hs), hr₁.not_isCoSmall h₁⟩,
        ⟨fun hs ↦ hr₁.not_isCoSmall h₁ (isCoSmall_rev_iff.mpr hs), hr₂.not_isCoSmall h₂⟩]
  refine ⟨T_P, by rintro _ ⟨t', _, rfl⟩; exact t'.2, hTP_reg, hTP_eff,
    fun Q₁ Q₂ hQ₁ hQ₂ hne ↦ ?_, fun Q hQ s ⟨hsQ, t', ht', heq⟩ ↦ ?_⟩
  · obtain ⟨u, huA, _, hu_dist⟩ := lem_may_restrict_to_pointedSubuniverse hreg hrob hTk_nest
      hTk_ord hTk_eff hPk (fun Q hQ ↦ isClosed_of_mem_inducedProfiles hcl
        (mem_fiberProfiles_iff.mp hQ).1) hQ₁ hQ₂ hne
    have hne_set : (restrictSubuniv A Q₁ : Set A) ≠ (restrictSubuniv A Q₂ : Set A) := fun heq ↦ by
      have hiff := Set.ext_iff.mp heq ⟨u, huA⟩
      simp only [mem_toSet_iff, mem_restrictSubuniv_iff] at hiff
      rcases (SeparationLattice.distinguishes_iff.mp (ProfileOf.distinguishes_iff.mp hu_dist)).2
        with ⟨hu₁, hiu₂⟩ | ⟨hiu₁, hu₂⟩
      exacts [Q₂.rev_notMem (hiff.mp hu₁) hiu₂, Q₁.rev_notMem (hiff.mpr hu₂) hiu₁]
    obtain ⟨t', ht', hd⟩ := hT'dist ⟨_, ⟨Q₁, hQ₁, rfl⟩, rfl⟩ ⟨_, ⟨Q₂, hQ₂, rfl⟩, rfl⟩ hne_set
    have htk : ord (t' : U) = k := (hTP_eff ⟨t', ht', rfl⟩).1
    refine ⟨(t' : U), ⟨t', ht', rfl⟩,
      efficientlyDistinguishes_iff.mpr ⟨hpull_dist hd, fun _ hv ↦ ?_⟩⟩
    by_contra! hlt
    exact not_distinguishes_of_mem_fiberProfiles hQ₁ hQ₂ (by omega) hv
  · subst heq
    obtain ⟨m', ⟨⟨hm'Q, hm'T'⟩, hm'max⟩, hsm'⟩ := hT'max (restrictSubuniv A Q)
      ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩ t' ⟨mem_restrictSubuniv_iff.mpr hsQ, ht'⟩
    exact ⟨(m' : U), ⟨⟨mem_restrictSubuniv_iff.mp hm'Q, ⟨m', hm'T', rfl⟩⟩,
      fun _ ⟨hyQ, _, hy'T', hy'eq⟩ hmy ↦ by
        subst hy'eq
        exact A.coe_le_coe.mpr (hm'max ⟨mem_restrictSubuniv_iff.mpr hyQ, hy'T'⟩
          (A.coe_le_coe.mp hmy))⟩,
      A.coe_le_coe.mpr hsm'⟩

/-- Union `T_k ∪ ⋃_{P} T_P` forming the `(k + 1)`-st tree set in Section 5
(`limitclosedprofiles.tex`, L450). -/
def stepUnion (Ps : Set (ProfileOf U)) (k : ℕ) (T_k : Set U) (T_fib : ProfileOf U → Set U) :
    Set U := T_k ∪ ⋃ (P : ProfileOf U) (_ : P ∈ inducedProfiles Ps k ∧ P.order = k), T_fib P

lemma stepUnion_def (Ps : Set (ProfileOf U)) (k : ℕ) (T_k : Set U) (T_fib : ProfileOf U → Set U) :
    stepUnion Ps k T_k T_fib = T_k ∪
      ⋃ (P : ProfileOf U) (_ : P ∈ inducedProfiles Ps k ∧ P.order = k), T_fib P := by rfl

/-- Monotonicity of one inductive step: `T_k ⊆ stepUnion Ps k T_k T_fib`. -/
theorem subset_stepUnion (Ps : Set (ProfileOf U)) (k : ℕ) (T_k : Set U)
    (T_fib : ProfileOf U → Set U) : T_k ⊆ stepUnion Ps k T_k T_fib :=
  Set.subset_union_left

private lemma exists_max_rev_le_of_ne {Ps : Set (ProfileOf U)} {k : ℕ} {T_k : Set U}
    (hTk_inv : IsRevClosed T_k)
    (hTk_dist : EfficientlyDistinguishesSet T_k (inducedProfiles Ps k))
    (hTk_max : ∀ R ∈ inducedProfiles Ps k, ∀ s ∈ (R : Set U) ∩ T_k,
      ∃ n, Maximal (· ∈ (R : Set U) ∩ T_k) n ∧ s ≤ n)
    {P₁ P₂ : ProfileOf U} (hP₁k : P₁ ∈ inducedProfiles Ps k) (hP₂k : P₂ ∈ inducedProfiles Ps k)
    (hP₁ord : P₁.order = k) (hP₂ord : P₂.order = k) (hne : P₁ ≠ P₂) :
    ∃ n₁ ∈ maxProfileTree P₁ T_k, ∃ n₂ ∈ maxProfileTree P₂ T_k, rev n₁ ≤ n₂ := by
  obtain ⟨_, _, hdist₀⟩ := exists_distinguishes_of_order_eq_of_ne (hP₁ord.trans hP₂ord.symm) hne
  obtain ⟨s, hsTk, hseff⟩ :=
    efficientlyDistinguishesSet_iff.mp hTk_dist hP₁k hP₂k (distinguishable_iff.mpr ⟨_, hdist₀⟩)
  obtain ⟨u, huTk, huP₁, hiuP₂⟩ : ∃ u ∈ T_k, u ∈ P₁ ∧ rev u ∈ P₂ := by
    rcases (SeparationLattice.distinguishes_iff.mp
      (ProfileOf.distinguishes_iff.mp hseff.distinguishes)).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [⟨s, hsTk, h₁, h₂⟩, ⟨rev s, hTk_inv.rev_mem hsTk, h₁,
      by simpa only [rev_rev, mem_toSet_iff] using h₂⟩]
  obtain ⟨n₁, hn₁, hun₁⟩ := hTk_max P₁ hP₁k u ⟨huP₁, huTk⟩
  obtain ⟨n₂, hn₂, hiun₂⟩ := hTk_max P₂ hP₂k (rev u) ⟨hiuP₂, hTk_inv.rev_mem huTk⟩
  exact ⟨n₁, mem_maxProfileTree_iff.mpr hn₁, n₂, mem_maxProfileTree_iff.mpr hn₂,
    (antitone_rev hun₁).trans hiun₂⟩

/-- Lemma (`limitclosedprofiles.tex`, L452--468): `T_{k+1} = stepUnion Ps k T_k T_fib` is a
regular tree set (hence a tree set) whose elements have order `< k + 1` and efficiently
distinguish pairs in `inducedProfiles Ps (k + 1)`, and `T_{k+1}` efficiently distinguishes
`inducedProfiles Ps (k + 1)`. -/
theorem lem_step_treeSet {Ps : Set (ProfileOf U)} {k : ℕ} {T_k : Set U}
    {T_fib : ProfileOf U → Set U} (hTk_reg : IsRegularTreeSet T_k)
    (hTk_ord : ∀ ⦃t : U⦄, t ∈ T_k → ord t < k) (hTk_eff : ∀ ⦃t : U⦄, t ∈ T_k →
      ∃ R₁ ∈ inducedProfiles Ps k, ∃ R₂ ∈ inducedProfiles Ps k, EfficientlyDistinguishes t R₁ R₂)
    (hTk_dist : EfficientlyDistinguishesSet T_k (inducedProfiles Ps k))
    (hTk_max : ∀ R ∈ inducedProfiles Ps k, ∀ s ∈ (R : Set U) ∩ T_k,
      ∃ n, Maximal (· ∈ (R : Set U) ∩ T_k) n ∧ s ≤ n)
    (hfib_sub : ∀ ⦃P : ProfileOf U⦄, P ∈ inducedProfiles Ps k → P.order = k →
      T_fib P ⊆ (pointedSubuniverse (maxProfileTree P T_k) : Set U))
    (hfib_reg : ∀ ⦃P : ProfileOf U⦄, P ∈ inducedProfiles Ps k → P.order = k →
      IsRegularTreeSet (T_fib P))
    (hfib_eff : ∀ ⦃P : ProfileOf U⦄, P ∈ inducedProfiles Ps k → P.order = k →
      ∀ ⦃t : U⦄, t ∈ T_fib P → ord t = k ∧ ∃ Q₁ ∈ fiberProfiles Ps k P,
        ∃ Q₂ ∈ fiberProfiles Ps k P, EfficientlyDistinguishes t Q₁ Q₂)
    (hfib_dist : ∀ ⦃P : ProfileOf U⦄, P ∈ inducedProfiles Ps k → P.order = k →
      ∀ ⦃Q₁ Q₂ : ProfileOf U⦄, Q₁ ∈ fiberProfiles Ps k P → Q₂ ∈ fiberProfiles Ps k P →
        Q₁ ≠ Q₂ → ∃ t ∈ T_fib P, EfficientlyDistinguishes t Q₁ Q₂) :
    let T_next := stepUnion Ps k T_k T_fib
    IsRegularTreeSet T_next ∧ IsTreeSet T_next ∧
      (∀ ⦃t : U⦄, t ∈ T_next → ord t < k + 1) ∧
      (∀ ⦃t : U⦄, t ∈ T_next → ∃ Q₁ ∈ inducedProfiles Ps (k + 1),
        ∃ Q₂ ∈ inducedProfiles Ps (k + 1), EfficientlyDistinguishes t Q₁ Q₂) ∧
      EfficientlyDistinguishesSet T_next (inducedProfiles Ps (k + 1)) := by
  intro T_next
  rcases isRegularTreeSet_iff.mp hTk_reg with ⟨hTk_inv, hTk_nest, hTk_ns⟩
  have hnest_Tk_fib : ∀ {x y : U} {P : ProfileOf U}, x ∈ T_k →
      P ∈ inducedProfiles Ps k → P.order = k → y ∈ T_fib P → IsNestedPair x y :=
    fun {x y P} hx hPk hPord hy ↦ (P.mem_or_rev_mem (by rw [hPord]; exact hTk_ord hx)).elim
      (fun hxP ↦ let ⟨n, hn, hxn⟩ := hTk_max P hPk x ⟨hxP, hx⟩
        (mem_pointedSubuniverse_iff.mp (SetLike.mem_coe.mp (hfib_sub hPk hPord hy)) n
          (mem_maxProfileTree_iff.mpr hn)).elim
          (fun hny ↦ IsNestedPair.of_le (hxn.trans hny))
          fun hny ↦ isNestedPair_rev_right.mp (IsNestedPair.of_le (hxn.trans hny)))
      fun hixP ↦ let ⟨n, hn, hixn⟩ := hTk_max P hPk (rev x) ⟨hixP, hTk_inv.rev_mem hx⟩
        isNestedPair_rev_left.mp
          ((mem_pointedSubuniverse_iff.mp (SetLike.mem_coe.mp (hfib_sub hPk hPord hy)) n
            (mem_maxProfileTree_iff.mpr hn)).elim
            (fun hny ↦ IsNestedPair.of_le (hixn.trans hny))
            fun hny ↦ isNestedPair_rev_right.mp (IsNestedPair.of_le (hixn.trans hny)))
  have hreg_next : IsRegularTreeSet T_next := isRegularTreeSet_iff.mpr
    ⟨hTk_inv.union (IsRevClosed.iUnion fun P ↦ IsRevClosed.iUnion fun hP ↦
      (isRegularTreeSet_iff.mp (hfib_reg hP.1 hP.2)).1), isNested_iff.mpr fun x y hx hy ↦ by
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact isNested_iff.mp hTk_nest hx hy
      · obtain ⟨P, ⟨hPk, hPord⟩, hyP⟩ := Set.mem_iUnion₂.mp hy
        exact hnest_Tk_fib hx hPk hPord hyP
      · obtain ⟨P, ⟨hPk, hPord⟩, hxP⟩ := Set.mem_iUnion₂.mp hx
        exact (hnest_Tk_fib hy hPk hPord hxP).symm
      · obtain ⟨P₁, ⟨hP₁k, hP₁ord⟩, hxP₁⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨P₂, ⟨hP₂k, hP₂ord⟩, hyP₂⟩ := Set.mem_iUnion₂.mp hy
        by_cases heq : P₁ = P₂
        · subst heq
          exact isNested_iff.mp (isRegularTreeSet_iff.mp (hfib_reg hP₁k hP₁ord)).2.1 hxP₁ hyP₂
        · obtain ⟨n₁, hn₁, n₂, hn₂, hinv_le⟩ := exists_max_rev_le_of_ne hTk_inv hTk_dist hTk_max
            hP₁k hP₂k hP₁ord hP₂ord heq
          rcases mem_pointedSubuniverse_iff.mp (SetLike.mem_coe.mp
            (hfib_sub hP₁k hP₁ord hxP₁)) n₁ hn₁ with h₁ | h₁ <;>
            rcases mem_pointedSubuniverse_iff.mp (SetLike.mem_coe.mp
              (hfib_sub hP₂k hP₂ord hyP₂)) n₂ hn₂ with h₂ | h₂
          exacts [isNestedPair_iff.mpr (.inr (.inr (.inl
              ((antitone_rev h₁).trans (hinv_le.trans h₂))))),
            isNestedPair_iff.mpr (.inr (.inr (.inr
              ((antitone_rev h₁).trans (hinv_le.trans h₂))))),
            isNestedPair_iff.mpr (.inl ((le_rev_comm.mp h₁).trans (hinv_le.trans h₂))),
            isNestedPair_iff.mpr (.inr (.inl
              ((le_rev_comm.mp h₁).trans (hinv_le.trans h₂))))],
      fun _ ht ↦ ht.elim (fun ht ↦ hTk_ns ht) fun ht ↦ by
        obtain ⟨P, ⟨hPk, hPord⟩, htP⟩ := Set.mem_iUnion₂.mp ht
        exact (isRegularTreeSet_iff.mp (hfib_reg hPk hPord)).2.2 htP⟩
  refine ⟨hreg_next, hreg_next.isTreeSet, fun t ht ↦ ht.elim (fun ht ↦ Nat.lt_succ_of_lt
    (hTk_ord ht)) fun ht ↦ by obtain ⟨P, ⟨hPk, hPord⟩, htP⟩ := Set.mem_iUnion₂.mp ht
                              have htk := (hfib_eff hPk hPord htP).1; omega,
    fun t ht ↦ ht.elim (fun ht ↦ by
      obtain ⟨R₁, hR₁, R₂, hR₂, heff⟩ := hTk_eff ht
      obtain ⟨P₁, hP₁, rfl⟩ := mem_inducedProfiles_iff.mp hR₁
      obtain ⟨P₂, hP₂, rfl⟩ := mem_inducedProfiles_iff.mp hR₂
      have := heff.distinguishes.ord_lt_left
      have := heff.distinguishes.ord_lt_right
      rw [order_induce] at *
      have heff' := efficientlyDistinguishes_of_induce _ _ heff
      exact ⟨P₁.induce (min P₁.order (k + 1)) (Nat.min_le_left _ _),
        mem_inducedProfiles_iff.mpr ⟨P₁, hP₁, rfl⟩,
        P₂.induce (min P₂.order (k + 1)) (Nat.min_le_left _ _),
        mem_inducedProfiles_iff.mpr ⟨P₂, hP₂, rfl⟩,
        efficientlyDistinguishes_iff.mpr ⟨(distinguishes_induce_iff _ _ (by omega)
          (by omega)).mpr heff'.distinguishes, fun _ hu ↦ heff'.ord_le
            ((distinguishes_induce_iff _ _ (by simpa only [order_induce] using hu.ord_lt_left)
              (by simpa only [order_induce] using hu.ord_lt_right)).mp hu)⟩⟩) fun ht ↦ by
      obtain ⟨P, ⟨hPk, hPord⟩, htP⟩ := Set.mem_iUnion₂.mp ht
      obtain ⟨_, Q₁, hQ₁, Q₂, hQ₂, heff⟩ := hfib_eff hPk hPord htP
      exact ⟨Q₁, (mem_fiberProfiles_iff.mp hQ₁).1, Q₂, (mem_fiberProfiles_iff.mp hQ₂).1, heff⟩,
    efficientlyDistinguishesSet_iff.mpr fun Q₁ Q₂ hQ₁ hQ₂ hd ↦ by
      obtain ⟨s, hs⟩ := exists_efficientlyDistinguishes_of_distinguishable hd
      have := hs.distinguishes.ord_lt_left
      have := hs.distinguishes.ord_lt_right
      have := order_le_of_mem_inducedProfiles hQ₁
      have := order_le_of_mem_inducedProfiles hQ₂
      by_cases hslt : ord s < k
      · obtain ⟨t, htTk, hteff⟩ := efficientlyDistinguishesSet_iff.mp hTk_dist
          (inducedProfiles_trans (Nat.le_succ k) hQ₁) (inducedProfiles_trans (Nat.le_succ k) hQ₂)
          (distinguishable_iff.mpr ⟨s, (distinguishes_induce_iff (Nat.min_le_left _ _)
            (Nat.min_le_left _ _) (by omega) (by omega)).mpr hs.distinguishes⟩)
        exact ⟨t, .inl htTk, efficientlyDistinguishes_of_induce _ _ hteff⟩
      · have hsk : ord s = k := by omega
        let P₁ := Q₁.induce k (by omega)
        let P₂ := Q₂.induce k (by omega)
        have hP₁k : P₁ ∈ inducedProfiles Ps k := induce_mem_inducedProfiles hQ₁ (Nat.le_succ k) _
        have hPeq : P₁ = P₂ := by_contra fun hneP ↦ by
          obtain ⟨u, hu_ord, hu_dist⟩ := exists_distinguishes_of_order_eq_of_ne
            (by simp only [P₁, P₂, order_induce]) hneP
          rw [order_induce] at hu_ord
          exact Nat.not_le_of_lt (hsk ▸ hu_ord) (hs.ord_le ((distinguishes_induce_iff _ _
            (by have := hu_dist.ord_lt_left; rw [order_induce] at this; exact this)
            (by have := hu_dist.ord_lt_right; rw [order_induce] at this; exact this)).mp hu_dist))
        obtain ⟨t, htP, hteff⟩ := hfib_dist hP₁k (order_induce Q₁ k _)
          (mem_fiberProfiles_iff.mpr ⟨hQ₁, by omega, ⟨by omega, rfl⟩⟩)
          (mem_fiberProfiles_iff.mpr ⟨hQ₂, by omega, ⟨by omega, hPeq.symm⟩⟩)
          hs.distinguishes.ne
        exact ⟨t, .inr (Set.mem_iUnion₂.mpr ⟨P₁, ⟨hP₁k, order_induce Q₁ k _⟩, htP⟩), hteff⟩⟩

/-- Lemma (`limitclosedprofiles.tex`, L472--482): for every `Q ∈ inducedProfiles Ps (k + 1)`,
every separation in `Q ∩ stepUnion Ps k T_k T_fib` lies below a maximal element of
`Q ∩ stepUnion Ps k T_k T_fib`. -/
theorem lem_step_maximal {Ps : Set (ProfileOf U)} (hreg : ∀ R ∈ Ps, R.IsRegular)
    {k : ℕ} {T_k : Set U} {T_fib : ProfileOf U → Set U} (hTk_reg : IsRegularTreeSet T_k)
    (hTk_ord : ∀ ⦃t : U⦄, t ∈ T_k → ord t < k)
    (hTk_dist : EfficientlyDistinguishesSet T_k (inducedProfiles Ps k))
    (hTk_max : ∀ R ∈ inducedProfiles Ps k, ∀ s ∈ (R : Set U) ∩ T_k,
      ∃ n, Maximal (· ∈ (R : Set U) ∩ T_k) n ∧ s ≤ n)
    (hfib_sub : ∀ ⦃P : ProfileOf U⦄, P ∈ inducedProfiles Ps k → P.order = k →
      T_fib P ⊆ (pointedSubuniverse (maxProfileTree P T_k) : Set U))
    (hfib_reg : ∀ ⦃P : ProfileOf U⦄, P ∈ inducedProfiles Ps k → P.order = k →
      IsRegularTreeSet (T_fib P))
    (hfib_ord : ∀ ⦃P : ProfileOf U⦄, P ∈ inducedProfiles Ps k → P.order = k →
      ∀ ⦃t : U⦄, t ∈ T_fib P → ord t = k)
    (hfib_max : ∀ ⦃P : ProfileOf U⦄, P ∈ inducedProfiles Ps k → P.order = k →
      ∀ Q ∈ fiberProfiles Ps k P, ∀ s ∈ (Q : Set U) ∩ T_fib P,
        ∃ m, Maximal (· ∈ (Q : Set U) ∩ T_fib P) m ∧ s ≤ m) :
    let T_next := stepUnion Ps k T_k T_fib
    ∀ Q ∈ inducedProfiles Ps (k + 1), ∀ s ∈ (Q : Set U) ∩ T_next,
      ∃ m, Maximal (· ∈ (Q : Set U) ∩ T_next) m ∧ s ≤ m := by
  intro T_next Q hQ s hs
  have hQ_le := order_le_of_mem_inducedProfiles hQ
  rcases isRegularTreeSet_iff.mp hTk_reg with ⟨hTk_inv, _, _⟩
  by_cases hQ_lt : Q.order ≤ k
  · obtain ⟨P₀, hP₀, hQP₀⟩ := mem_inducedProfiles_iff.mp hQ
    have : P₀.order ≤ k := by
      have := congrArg ProfileOf.order hQP₀
      rw [order_induce] at this
      omega
    have hQk : Q ∈ inducedProfiles Ps k :=
      (hQP₀.trans (by rw [induce_congr _ le_rfl (Nat.min_eq_left (by omega)), induce_self])) ▸
        mem_inducedProfiles_of_order_le hP₀ this
    rw [show (Q : Set U) ∩ T_next = (Q : Set U) ∩ T_k from Set.ext fun x ↦
      ⟨fun ⟨hxQ, hxT⟩ ↦ ⟨hxQ, hxT.elim id fun hxfib ↦ by
        obtain ⟨P, ⟨hPk, hPord⟩, hxP⟩ := Set.mem_iUnion₂.mp hxfib
        have := hfib_ord hPk hPord hxP
        have := Q.ord_lt hxQ
        omega⟩,
      fun ⟨hxQ, hxTk⟩ ↦ ⟨hxQ, .inl hxTk⟩⟩] at hs ⊢
    exact hTk_max Q hQk s hs
  · have hQ_ord : Q.order = k + 1 := by omega
    have hQ_reg : Q.IsRegular := isRegular_of_mem_inducedProfiles hreg hQ
    let Q' := Q.induce k (by omega)
    have hQ'k : Q' ∈ inducedProfiles Ps k := induce_mem_inducedProfiles hQ (Nat.le_succ k) _
    have hQ'ord : Q'.order = k := order_induce Q k _
    have hQF : Q ∈ fiberProfiles Ps k Q' :=
      mem_fiberProfiles_iff.mpr ⟨hQ, hQ_ord, ⟨by omega, rfl⟩⟩
    have hle_NQ' : ∀ {x : U}, x ∈ (Q : Set U) ∩ T_next → x ∉ T_fib Q' →
        ∃ n ∈ maxProfileTree Q' T_k, x ≤ n := fun ⟨hxQ, hxT⟩ hxnot ↦ by
      rcases hxT with hxTk | hxfib
      · obtain ⟨n, hn, hxn⟩ := hTk_max Q' hQ'k _ ⟨mem_induce_iff.mpr ⟨hxQ, hTk_ord hxTk⟩, hxTk⟩
        exact ⟨n, mem_maxProfileTree_iff.mpr hn, hxn⟩
      · obtain ⟨P, ⟨hPk, hPord⟩, hxP⟩ := Set.mem_iUnion₂.mp hxfib
        obtain ⟨nP, hnP, nQ, hnQ, hinv_le⟩ := exists_max_rev_le_of_ne hTk_inv hTk_dist hTk_max
          hPk hQ'k hPord hQ'ord fun heq ↦ hxnot (heq ▸ hxP)
        rcases mem_pointedSubuniverse_iff.mp (SetLike.mem_coe.mp
          (hfib_sub hPk hPord hxP)) nP hnP with hnPx | hnPix
        · exact False.elim (Q.rev_notMem hxQ (hQ_reg.mem_of_le
            (by rw [ord_rev, hfib_ord hPk hPord hxP, hQ_ord]; omega)
            (mem_induce_iff.mp (mem_maxProfileTree_iff.mp hnQ).1.1).1
              ((antitone_rev hnPx).trans hinv_le)))
        · exact ⟨nQ, hnQ, (le_rev_comm.mp hnPix).trans hinv_le⟩
    have hmax_fib : ∀ {m : U}, Maximal (· ∈ (Q : Set U) ∩ T_fib Q') m →
        Maximal (· ∈ (Q : Set U) ∩ T_next) m := fun hm ↦
      ⟨⟨hm.1.1, .inr (Set.mem_iUnion₂.mpr ⟨Q', ⟨hQ'k, hQ'ord⟩, hm.1.2⟩)⟩, fun y hy hmy ↦ by
        by_cases hyQ' : y ∈ T_fib Q'
        · exact hm.2 ⟨hy.1, hyQ'⟩ hmy
        · obtain ⟨n, hn, hyn⟩ := hle_NQ' hy hyQ'
          exact (mem_pointedSubuniverse_iff.mp (SetLike.mem_coe.mp
            (hfib_sub hQ'k hQ'ord hm.1.2)) n hn).elim (fun hnm ↦ hyn.trans hnm) fun hnim ↦
            False.elim (((isRegularTreeSet_iff.mp (hfib_reg hQ'k hQ'ord)).2.2 hm.1.2).1
              (isSmall_iff.mpr (hmy.trans (hyn.trans hnim))))⟩
    by_cases hsQ' : s ∈ T_fib Q'
    · obtain ⟨m, hm, hsm⟩ := hfib_max hQ'k hQ'ord Q hQF s ⟨hs.1, hsQ'⟩
      exact ⟨m, hmax_fib hm, hsm⟩
    · obtain ⟨n, hn, hsn⟩ := hle_NQ' hs hsQ'
      by_cases hex : ∃ t ∈ (Q : Set U) ∩ T_fib Q', n ≤ t
      · obtain ⟨t, ht, hnt⟩ := hex
        obtain ⟨m, hm, htm⟩ := hfib_max hQ'k hQ'ord Q hQF t ht
        exact ⟨m, hmax_fib hm, hsn.trans (hnt.trans htm)⟩
      · push Not at hex
        have hn' := mem_maxProfileTree_iff.mp hn
        refine ⟨n, ⟨⟨(mem_induce_iff.mp hn'.1.1).1, .inl hn'.1.2⟩, fun y hy hny ↦ ?_⟩, hsn⟩
        by_cases hyQ' : y ∈ T_fib Q'
        · exact False.elim (hex y ⟨hy.1, hyQ'⟩ hny)
        · obtain ⟨n₂, hn₂, hyn₂⟩ := hle_NQ' hy hyQ'
          exact hyn₂.trans (hn'.2 (mem_maxProfileTree_iff.mp hn₂).1 (hny.trans hyn₂))

/-- Inductive state bundling the invariants of `T_k` (`limitclosedprofiles.tex`, L368--373). -/
private structure LevelTree (Ps : Set (ProfileOf U)) (k : ℕ) where
  seps : Set U
  isRegularTreeSet : IsRegularTreeSet seps
  ord_lt : ∀ ⦃t : U⦄, t ∈ seps → ord t < k
  efficient : ∀ ⦃t : U⦄, t ∈ seps →
    ∃ R₁ ∈ inducedProfiles Ps k, ∃ R₂ ∈ inducedProfiles Ps k, EfficientlyDistinguishes t R₁ R₂
  distinguishes : EfficientlyDistinguishesSet seps (inducedProfiles Ps k)
  has_max : ∀ R ∈ inducedProfiles Ps k, ∀ s ∈ (R : Set U) ∩ seps,
    ∃ n, Maximal (· ∈ (R : Set U) ∩ seps) n ∧ s ≤ n

/-- Base tree set `T_0 = ∅` (`limitclosedprofiles.tex`, L375). -/
private def levelZero (Ps : Set (ProfileOf U)) : LevelTree Ps 0 where
  seps := ∅
  isRegularTreeSet := isRegularTreeSet_empty
  ord_lt _ ht := False.elim ht
  efficient _ ht := False.elim ht
  distinguishes := efficientlyDistinguishesSet_iff.mpr fun _ _ hP hQ hdist ↦
    False.elim (hdist.ne ((Set.mem_singleton_iff.mp (inducedProfiles_zero_subset Ps hP)).trans
      (Set.mem_singleton_iff.mp (inducedProfiles_zero_subset Ps hQ)).symm))
  has_max _ _ _ hs := False.elim hs.2

/-- Inductive step constructing `T_{k+1}` from `T_k` (`limitclosedprofiles.tex`, L447--482). -/
private noncomputable def levelStep {Ps : Set (ProfileOf U)}
    (hreg : ∀ R ∈ Ps, R.IsRegular) (hrob : ∀ R ∈ Ps, R.IsRobust)
    (hcl : ∀ R ∈ Ps, R.IsHereditarilyClosed) (k : ℕ) (L : LevelTree Ps k) :
    LevelTree Ps (k + 1) := by
  classical
  let hTk_nest := (isRegularTreeSet_iff.mp L.isRegularTreeSet).2.1
  let T_fib : ProfileOf U → Set U := fun P ↦ if hP : P ∈ inducedProfiles Ps k then
    Classical.choose (exists_fiber_treeSet hreg hrob hcl hTk_nest L.ord_lt L.efficient hP) else ∅
  have hspec : ∀ {P : ProfileOf U} (hPk : P ∈ inducedProfiles Ps k),
      T_fib P ⊆ (pointedSubuniverse (maxProfileTree P L.seps) : Set U) ∧
      IsRegularTreeSet (T_fib P) ∧ (∀ ⦃t : U⦄, t ∈ T_fib P → ord t = k ∧
        ∃ Q₁ ∈ fiberProfiles Ps k P, ∃ Q₂ ∈ fiberProfiles Ps k P,
          EfficientlyDistinguishes t Q₁ Q₂) ∧
      (∀ ⦃Q₁ Q₂ : ProfileOf U⦄, Q₁ ∈ fiberProfiles Ps k P → Q₂ ∈ fiberProfiles Ps k P →
        Q₁ ≠ Q₂ → ∃ t ∈ T_fib P, EfficientlyDistinguishes t Q₁ Q₂) ∧
      (∀ Q ∈ fiberProfiles Ps k P, ∀ s ∈ (Q : Set U) ∩ T_fib P,
        ∃ m, Maximal (· ∈ (Q : Set U) ∩ T_fib P) m ∧ s ≤ m) := fun {P} hPk ↦ by
    simp only [T_fib, hPk, ↓reduceDIte]
    exact Classical.choose_spec
      (exists_fiber_treeSet hreg hrob hcl hTk_nest L.ord_lt L.efficient hPk)
  have hstep := lem_step_treeSet L.isRegularTreeSet L.ord_lt L.efficient L.distinguishes L.has_max
    (fun _ hPk _ ↦ (hspec hPk).1) (fun _ hPk _ ↦ (hspec hPk).2.1)
    (fun _ hPk _ ↦ (hspec hPk).2.2.1) (fun _ hPk _ ↦ (hspec hPk).2.2.2.1)
  have hmax := lem_step_maximal hreg L.isRegularTreeSet L.ord_lt L.distinguishes L.has_max
    (fun _ hPk _ ↦ (hspec hPk).1) (fun _ hPk _ ↦ (hspec hPk).2.1)
    (fun _ hPk _ _ ht ↦ ((hspec hPk).2.2.1 ht).1) (fun _ hPk _ ↦ (hspec hPk).2.2.2.2)
  exact ⟨stepUnion Ps k L.seps T_fib, hstep.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2, hmax⟩

private lemma levelStep_subset_and_ord {Ps : Set (ProfileOf U)}
    (hreg : ∀ R ∈ Ps, R.IsRegular) (hrob : ∀ R ∈ Ps, R.IsRobust)
    (hcl : ∀ R ∈ Ps, R.IsHereditarilyClosed) (k : ℕ) (L : LevelTree Ps k) :
    L.seps ⊆ (levelStep hreg hrob hcl k L).seps ∧
      ∀ ⦃x : U⦄, x ∈ (levelStep hreg hrob hcl k L).seps → ord x < k → x ∈ L.seps := by
  classical
  refine ⟨fun _ hx ↦ .inl hx, fun _ hx _ ↦ hx.elim id fun hxfib ↦ ?_⟩
  obtain ⟨P, ⟨hPk, _⟩, hxP⟩ := Set.mem_iUnion₂.mp hxfib
  have hspec := Classical.choose_spec (exists_fiber_treeSet hreg hrob hcl
    (isRegularTreeSet_iff.mp L.isRegularTreeSet).2.1 L.ord_lt L.efficient hPk)
  simp only [hPk, ↓reduceDIte] at hxP
  have := (hspec.2.2.1 hxP).1
  omega

/-- Recursive sequence `k ↦ T_k` (`limitclosedprofiles.tex`, L367--376). -/
private noncomputable def levelSeq {Ps : Set (ProfileOf U)}
    (hreg : ∀ R ∈ Ps, R.IsRegular) (hrob : ∀ R ∈ Ps, R.IsRobust)
    (hcl : ∀ R ∈ Ps, R.IsHereditarilyClosed) : ∀ k : ℕ, LevelTree Ps k
  | 0 => levelZero Ps
  | k + 1 => levelStep hreg hrob hcl k (levelSeq hreg hrob hcl k)

private lemma levelSeq_mono {Ps : Set (ProfileOf U)}
    (hreg : ∀ R ∈ Ps, R.IsRegular) (hrob : ∀ R ∈ Ps, R.IsRobust)
    (hcl : ∀ R ∈ Ps, R.IsHereditarilyClosed) {i j : ℕ} (hij : i ≤ j) :
    (levelSeq hreg hrob hcl i).seps ⊆ (levelSeq hreg hrob hcl j).seps := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact ih.trans (levelStep_subset_and_ord hreg hrob hcl m _).1

private lemma mem_levelSeq_of_ord_lt {Ps : Set (ProfileOf U)}
    (hreg : ∀ R ∈ Ps, R.IsRegular) (hrob : ∀ R ∈ Ps, R.IsRobust)
    (hcl : ∀ R ∈ Ps, R.IsHereditarilyClosed) {k m : ℕ} {x : U}
    (hx : x ∈ (levelSeq hreg hrob hcl m).seps) (hord : ord x < k) :
    x ∈ (levelSeq hreg hrob hcl k).seps := by
  induction m with
  | zero => exact False.elim hx
  | succ m ih =>
    exact if hmk : m + 1 ≤ k then levelSeq_mono hreg hrob hcl hmk hx
      else ih ((levelStep_subset_and_ord hreg hrob hcl m _).2 hx (by omega))

/-- **Main Theorem with Maximal-Element Remark** (`limitclosedprofiles.tex`, Theorem
`\label{main}` and Remark, L353--359): for any collection `Ps` of regular, robust, hereditarily
closed profiles of a submodular universe `U`, there exists a regular tree set (hence tree set) `T`
that efficiently distinguishes `Ps`, in which every separation efficiently distinguishes two
profiles in `Ps`, and such that for every `P ∈ Ps`, every separation in `P ∩ T` lies below a
maximal element of `P ∩ T`. -/
theorem thm_main_with_rem_hereditary {Ps : Set (ProfileOf U)}
    (hreg : ∀ P ∈ Ps, P.IsRegular) (hrob : ∀ P ∈ Ps, P.IsRobust)
    (hcl : ∀ P ∈ Ps, P.IsHereditarilyClosed) :
    ∃ T : Set U, IsRegularTreeSet T ∧ IsTreeSet T ∧
      EfficientlyDistinguishesSet T Ps ∧
      (∀ t ∈ T, ∃ P ∈ Ps, ∃ Q ∈ Ps, EfficientlyDistinguishes t P Q) ∧
      (∀ P ∈ Ps, ∀ s ∈ (P : Set U) ∩ T, ∃ m, Maximal (· ∈ (P : Set U) ∩ T) m ∧ s ≤ m) := by
  let seq := levelSeq hreg hrob hcl
  let T : Set U := ⋃ k : ℕ, (seq k).seps
  have hT_reg : IsRegularTreeSet T := isRegularTreeSet_iff.mpr
    ⟨IsRevClosed.iUnion fun k ↦ (isRegularTreeSet_iff.mp (seq k).isRegularTreeSet).1,
      isNested_iff.mpr fun x y hx hy ↦ by
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
        exact isNested_iff.mp (isRegularTreeSet_iff.mp (seq (max i j)).isRegularTreeSet).2.1
          (levelSeq_mono hreg hrob hcl (Nat.le_max_left i j) hxi)
          (levelSeq_mono hreg hrob hcl (Nat.le_max_right i j) hyj),
      fun _ hx ↦ let ⟨_, hxi⟩ := Set.mem_iUnion.mp hx
        (isRegularTreeSet_iff.mp (seq _).isRegularTreeSet).2.2 hxi⟩
  refine ⟨T, hT_reg, hT_reg.isTreeSet, efficientlyDistinguishesSet_iff.mpr ?_, ?_, ?_⟩
  · intro P Q hP hQ hdist
    obtain ⟨s, hs⟩ := exists_efficientlyDistinguishes_of_distinguishable hdist
    have := hs.distinguishes.ord_lt_left
    have := hs.distinguishes.ord_lt_right
    obtain ⟨t, ht, hteff⟩ := efficientlyDistinguishesSet_iff.mp (seq (ord s + 1)).distinguishes
      (mem_inducedProfiles_iff.mpr ⟨P, hP, rfl⟩) (mem_inducedProfiles_iff.mpr ⟨Q, hQ, rfl⟩)
      (distinguishable_iff.mpr ⟨s,
        (distinguishes_induce_iff (Nat.min_le_left _ _) (Nat.min_le_left _ _)
          (by omega) (by omega)).mpr hs.distinguishes⟩)
    exact ⟨t, Set.mem_iUnion.mpr ⟨_, ht⟩, efficientlyDistinguishes_of_induce _ _ hteff⟩
  · intro t ht
    obtain ⟨k, htk⟩ := Set.mem_iUnion.mp ht
    obtain ⟨R₁, hR₁, R₂, hR₂, heff⟩ := (seq k).efficient htk
    obtain ⟨P, hP, rfl⟩ := mem_inducedProfiles_iff.mp hR₁
    obtain ⟨Q, hQ, rfl⟩ := mem_inducedProfiles_iff.mp hR₂
    exact ⟨P, hP, Q, hQ, efficientlyDistinguishes_of_induce _ _ heff⟩
  · intro P hP s hs
    rw [show (P : Set U) ∩ T = (P : Set U) ∩ (seq P.order).seps from Set.ext fun x ↦
      ⟨fun ⟨hxP, hxT⟩ ↦ let ⟨_, hxm⟩ := Set.mem_iUnion.mp hxT
        ⟨hxP, mem_levelSeq_of_ord_lt hreg hrob hcl hxm (P.ord_lt hxP)⟩,
      fun ⟨hxP, hxseq⟩ ↦ ⟨hxP, Set.mem_iUnion.mpr ⟨P.order, hxseq⟩⟩⟩] at hs ⊢
    exact (seq P.order).has_max P (mem_inducedProfiles_of_order_le hP le_rfl) s hs

/-- **Main Theorem** (`\label{main}`, `limitclosedprofiles.tex`, L353--355): existence of a tree
set `T` efficiently distinguishing any collection `Ps` of regular, robust, hereditarily closed
profiles such that every `t ∈ T` efficiently distinguishes two profiles in `Ps`. -/
theorem thm_main {Ps : Set (ProfileOf U)}
    (hreg : ∀ P ∈ Ps, P.IsRegular) (hrob : ∀ P ∈ Ps, P.IsRobust)
    (hcl : ∀ P ∈ Ps, P.IsHereditarilyClosed) :
    ∃ T : Set U, IsTreeSet T ∧ EfficientlyDistinguishesSet T Ps ∧
      ∀ t ∈ T, ∃ P ∈ Ps, ∃ Q ∈ Ps, EfficientlyDistinguishes t P Q :=
  let ⟨T, _, hT, hdist, heff, _⟩ := thm_main_with_rem_hereditary hreg hrob hcl
  ⟨T, hT, hdist, heff⟩

/-- **Remark to Theorem `\label{main}`** (`limitclosedprofiles.tex`, L357--359): the tree set `T`
of `thm_main` can simultaneously be chosen so that for every `P ∈ Ps`, every element of `P ∩ T`
is less than or equal to a maximal element of `P ∩ T`. -/
theorem rem_main_maximal {Ps : Set (ProfileOf U)}
    (hreg : ∀ P ∈ Ps, P.IsRegular) (hrob : ∀ P ∈ Ps, P.IsRobust)
    (hcl : ∀ P ∈ Ps, P.IsHereditarilyClosed) :
    ∃ T : Set U, IsTreeSet T ∧ EfficientlyDistinguishesSet T Ps ∧
      (∀ t ∈ T, ∃ P ∈ Ps, ∃ Q ∈ Ps, EfficientlyDistinguishes t P Q) ∧
      (∀ P ∈ Ps, ∀ s ∈ (P : Set U) ∩ T, ∃ m, Maximal (· ∈ (P : Set U) ∩ T) m ∧ s ≤ m) :=
  let ⟨T, _, hT, hdist, heff, hmax⟩ := thm_main_with_rem_hereditary hreg hrob hcl
  ⟨T, hT, hdist, heff, hmax⟩

/-- **Main Theorem under Order-Bounded Chain-Closedness** (`limitclosedprofiles.tex`, L353--359):
when `U` satisfies `IsOrderBoundedChainClosed U`, closedness (`P.IsClosed`) suffices directly
without assuming `P.IsHereditarilyClosed`. -/
theorem thm_main_of_isOrderBoundedChainClosed (hU : IsOrderBoundedChainClosed U)
    {Ps : Set (ProfileOf U)}
    (hreg : ∀ P ∈ Ps, P.IsRegular) (hrob : ∀ P ∈ Ps, P.IsRobust)
    (hcl : ∀ P ∈ Ps, P.IsClosed) :
    ∃ T : Set U, IsRegularTreeSet T ∧ IsTreeSet T ∧
      EfficientlyDistinguishesSet T Ps ∧
      (∀ t ∈ T, ∃ P ∈ Ps, ∃ Q ∈ Ps, EfficientlyDistinguishes t P Q) ∧
      (∀ P ∈ Ps, ∀ s ∈ (P : Set U) ∩ T, ∃ m, Maximal (· ∈ (P : Set U) ∩ T) m ∧ s ≤ m) :=
  thm_main_with_rem_hereditary hreg hrob fun P hP ↦
    (hcl P hP).isHereditarilyClosed_of_isOrderBoundedChainClosed hU

end InductiveTangleTree

end Papers.arxiv_2309_06954
