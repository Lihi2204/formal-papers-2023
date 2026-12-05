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

public import Papers.arxiv_2305_12803.NegligibleStable
public import Papers.arxiv_2305_12803.EquivClasses

/-!
# Maximal Directed Sets and the Stable Redaction Lemma

This module formalizes Section 3.3 and the stable redaction lemma of Attila Joó, "Finite
matchability under the matroidal Hall's condition" (`arXiv:2305.12803`), in Lean with standard
axioms:

1. **Maximal directed sets of equivalence classes**: lifts `M.closure`, `N.closure`, and
   `M.exchangeReachable` to `SpanClass M N`, defines `spanLeftOfClasses`, `spanRightOfClasses`,
   and `upwardClasses`, proves the existence of a maximal directed set `𝒟 : Set (SpanClass M N)`
   via Zorn's lemma, and establishes nonemptiness, membership of `SpanClass.empty M N`, and
   downward closure of `𝒟`.
2. **Blocking `x`-augmentations**: shows that neither `augXYSet M N 𝒟 x y` nor
   `augXMSet M N 𝒟 x` is cofinal in `𝒟` for `x ∈ M.E \ spanRightOfClasses M N 𝒟`, and deduces
   the existence of a blocking class `c₀ ∈ 𝒟` above which no class admits an `x`-augmentation.
3. **Reachability monotonicity and `M`-spanning**: establishes cone monotonicity along iterated
   augmentations and the quotient partial order above a blocking class `c₀`, together with
   `M`-spanning of `M.exchangeReachable N I.1 x` by `I.1 ∩ M.exchangeReachable N I.1 x`.
4. **Sets `W`, `S`, and negligibility of `M.E \ W`**: defines `reachableUnionOfClasses` (`W`) and
   `stableCoreOfClasses` (`S`), proves `M.E \ spanRightOfClasses M N 𝒟 ⊆ W`, reachability
   containment `M.exchangeReachable N J.1 y ⊆ W` for `y ∈ W`, negligibility of `M.E \ W`, and
   that `S` `M`-spans `W`.
5. **Stable redaction**: proves `exists_spanning_forall_mem_exists_isStable` for finitary matroids
   `(M, N)` without nonempty negligible sets, constructing for each `x ∈ S` a pointwise convergent
   sequence of finite common independent sets whose limit `I` is `(M ↾ S, N ↾ S)`-stable and
   `M`-spans `x` (extending `(I_n ∩ I) ∪ (C₀ \ {z})` inside `I_n ∪ (C₀ \ {z})` to an `N`-basis `K`).

## Main declarations

- `Papers.arxiv_2305_12803.SpanClass.closureLeft`,
  `Papers.arxiv_2305_12803.SpanClass.closureRight`,
  `Papers.arxiv_2305_12803.SpanClass.exchangeReachable`: quotient-lifted closure and exchange
  reachability operators on `SpanClass M N`.
- `Papers.arxiv_2305_12803.spanLeftOfClasses`,
  `Papers.arxiv_2305_12803.spanRightOfClasses`,
  `Papers.arxiv_2305_12803.upwardClasses`,
  `Papers.arxiv_2305_12803.exists_maximal_directedOn_spanClass`,
  `Papers.arxiv_2305_12803.Maximal.empty_mem_of_directedOn`,
  `Papers.arxiv_2305_12803.Maximal.isLowerSet_of_directedOn`: maximal directed sets in
  `SpanClass M N` and their basic properties.
- `Papers.arxiv_2305_12803.augXYSet`,
  `Papers.arxiv_2305_12803.augXMSet`,
  `Papers.arxiv_2305_12803.augXYSet_not_cofinal`,
  `Papers.arxiv_2305_12803.augXMSet_not_cofinal`,
  `Papers.arxiv_2305_12803.exists_class_no_augXStep`: non-cofinality of augmentation sets and
  existence of `x`-augmentation blocking classes.
- `Papers.arxiv_2305_12803.exchangeReachable_subset_of_iterAugReachable`,
  `Papers.arxiv_2305_12803.SpanClass.exchangeReachable_mono_of_le`,
  `Papers.arxiv_2305_12803.exchangeReachable_subset_closure_inter`: reachability monotonicity
  and `M`-spanning of reachability cones.
- `Papers.arxiv_2305_12803.reachableUnionOfClasses`,
  `Papers.arxiv_2305_12803.stableCoreOfClasses`,
  `Papers.arxiv_2305_12803.exchangeReachable_subset_reachableUnion`,
  `Papers.arxiv_2305_12803.isNegligible_sdiff_reachableUnion`,
  `Papers.arxiv_2305_12803.reachableUnion_subset_closure_stableCore`: negligibility of `M.E \ W`
  and `M`-spanning of `W` by `S`.
- `Papers.arxiv_2305_12803.exists_spanning_forall_mem_exists_isStable`: the stable redaction
  lemma.

## Source correspondence

In `Finite_matchability.tex` (`arXiv:2305.12803`):
- Section 3.3 maximal directed set: `exists_maximal_directedOn_spanClass`.
- `\label{obs: nonempty dowclosed D}`: `Maximal.nonempty_of_directedOn`,
  `Maximal.empty_mem_of_directedOn`, `Maximal.isLowerSet_of_directedOn`.
- Section 3.3 spans and upper cones: `spanLeftOfClasses`, `spanRightOfClasses`, `upwardClasses`.
- `\label{obs: xy aug no cofin}`: `augXYSet`, `augXYSet_not_cofinal`.
- `\label{obs: xM aug no cofin}`: `augXMSet`, `augXMSet_not_cofinal`.
- `\label{l: [I_e]}`: `exists_class_no_augXStep`.
- `\label{lem: E(x, I) increasing}`: `exchangeReachable_subset_of_iterAugReachable`.
- `\label{cor: rachability in D([I])}`: `SpanClass.exchangeReachable_mono_of_le`.
- `\label{lem: E(x,I) M-span}`: `exchangeReachable_subset_closure_inter`.
- Section 3.3 sets `W` and `S`: `reachableUnionOfClasses`, `stableCoreOfClasses`,
  `sdiff_spanRight_subset_reachableUnion`.
- `\label{obs: reach from y}`: `exchangeReachable_subset_reachableUnion`,
  `exchangeReachable_subset_reachableUnion_of_mem_stableCore`.
- `\label{prop: G neglig}`: `isNegligible_sdiff_reachableUnion`.
- `\label{obs: L spanned by S}`: `reachableUnion_subset_closure_stableCore`.
- `\label{lem: stable redaction}`: `exists_spanning_forall_mem_exists_isStable`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matroid

namespace Papers.arxiv_2305_12803

/-! ### 1. `SpanClass` Helpers and Maximal Directed Sets -/

section SpanClassHelpers

variable {α : Type*} {M N : Matroid α}

/-- Left matroid closure `M.closure` lifted to `SpanClass M N`. -/
def SpanClass.closureLeft (c : SpanClass M N) : Set α :=
  Quotient.lift (fun I : FinCommonIndep M N ↦ M.closure I.1)
    (fun _ _ h ↦ SpanEquiv.closure_left_eq h) c

/-- Evaluation of `SpanClass.closureLeft` on a representative `⟦I⟧`. -/
@[simp, grind =]
lemma SpanClass.closureLeft_mk (I : FinCommonIndep M N) :
    SpanClass.closureLeft (⟦I⟧ : SpanClass M N) = M.closure I.1 := rfl

/-- `SpanClass.closureLeft` is monotone with respect to the quotient order. -/
lemma SpanClass.closureLeft_mono {c₁ c₂ : SpanClass M N} (h : c₁ ≤ c₂) :
    SpanClass.closureLeft c₁ ⊆ SpanClass.closureLeft c₂ :=
  Quotient.inductionOn₂ c₁ c₂
    (fun _ _ hle ↦ (SpanClass.mk_le_mk_iff.mp hle).closure_left_subset) h

/-- Every `SpanClass.closureLeft c` is contained in `M.E`. -/
lemma SpanClass.closureLeft_subset_ground (c : SpanClass M N) :
    SpanClass.closureLeft c ⊆ M.E :=
  Quotient.inductionOn c fun I ↦ M.closure_subset_ground I.1

/-- Right matroid closure `N.closure` lifted to `SpanClass M N`. -/
def SpanClass.closureRight (c : SpanClass M N) : Set α :=
  Quotient.lift (fun I : FinCommonIndep M N ↦ N.closure I.1)
    (fun _ _ h ↦ SpanEquiv.closure_right_eq h) c

/-- Evaluation of `SpanClass.closureRight` on a representative `⟦I⟧`. -/
@[simp, grind =]
lemma SpanClass.closureRight_mk (I : FinCommonIndep M N) :
    SpanClass.closureRight (⟦I⟧ : SpanClass M N) = N.closure I.1 := rfl

/-- `SpanClass.closureRight` is monotone with respect to the quotient order. -/
lemma SpanClass.closureRight_mono {c₁ c₂ : SpanClass M N} (h : c₁ ≤ c₂) :
    SpanClass.closureRight c₁ ⊆ SpanClass.closureRight c₂ :=
  Quotient.inductionOn₂ c₁ c₂
    (fun _ _ hle ↦ (SpanClass.mk_le_mk_iff.mp hle).closure_right_subset) h

/-- Every `SpanClass.closureRight c` is contained in `N.E`. -/
lemma SpanClass.closureRight_subset_ground (c : SpanClass M N) :
    SpanClass.closureRight c ⊆ N.E :=
  Quotient.inductionOn c fun I ↦ N.closure_subset_ground I.1

/-- Reachability set `M.exchangeReachable N I.1 x` lifted to `SpanClass M N`. -/
def SpanClass.exchangeReachable (hE : M.E = N.E) (c : SpanClass M N) (x : α) : Set α :=
  Quotient.lift (fun I : FinCommonIndep M N ↦ M.exchangeReachable N I.1 x)
    (fun I J h ↦ exchangeReachable_eq_of_spanEquiv hE I.indep_left I.indep_right I.finite
      J.indep_left J.indep_right J.finite h x) c

/-- Evaluation of `SpanClass.exchangeReachable` on a representative `⟦I⟧`. -/
@[simp, grind =]
lemma SpanClass.exchangeReachable_mk (hE : M.E = N.E) (I : FinCommonIndep M N) (x : α) :
    SpanClass.exchangeReachable hE (⟦I⟧ : SpanClass M N) x = M.exchangeReachable N I.1 x := rfl

/-- Every `SpanClass.exchangeReachable hE c x` is contained in `M.E`. -/
lemma SpanClass.exchangeReachable_subset_ground (hE : M.E = N.E) (c : SpanClass M N) (x : α) :
    SpanClass.exchangeReachable hE c x ⊆ M.E :=
  Quotient.inductionOn c fun I ↦ Matroid.exchangeReachable_subset_ground M N I.1 x

/-- Every ground element `x ∈ M.E` lies in `SpanClass.exchangeReachable hE c x`. -/
lemma mem_spanClass_exchangeReachable_self (hE : M.E = N.E) (c : SpanClass M N) {x : α}
    (hx : x ∈ M.E) : x ∈ SpanClass.exchangeReachable hE c x :=
  Quotient.inductionOn c fun _ ↦ mem_exchangeReachable_self hx

private lemma mk_le_of_iterAugReachable (hE : M.E = N.E) {I J : FinCommonIndep M N}
    (h : IterAugReachable M N I.1 J.1) : (⟦I⟧ : SpanClass M N) ≤ ⟦J⟧ :=
  (spanLe_iff_classIterAugReachable hE I J).mpr
    (classIterAugReachable_of_iterAugReachable hE I J h)

/-- The union of `M`-closures over all classes in `𝒟`, denoted `span_M(𝒟)`. -/
def spanLeftOfClasses (M N : Matroid α) (𝒟 : Set (SpanClass M N)) : Set α :=
  ⋃ c ∈ 𝒟, SpanClass.closureLeft c

/-- Definitional expansion of `spanLeftOfClasses`. -/
lemma spanLeftOfClasses_def (M N : Matroid α) (𝒟 : Set (SpanClass M N)) :
    spanLeftOfClasses M N 𝒟 = ⋃ c ∈ 𝒟, SpanClass.closureLeft c := rfl

/-- Membership characterization for `spanLeftOfClasses`. -/
@[simp, grind =]
lemma mem_spanLeftOfClasses_iff {𝒟 : Set (SpanClass M N)} {x : α} :
    x ∈ spanLeftOfClasses M N 𝒟 ↔ ∃ c ∈ 𝒟, x ∈ SpanClass.closureLeft c := by
  simp only [spanLeftOfClasses, mem_iUnion, exists_prop]

/-- Every `spanLeftOfClasses M N 𝒟` is contained in `M.E`. -/
lemma spanLeftOfClasses_subset_ground (𝒟 : Set (SpanClass M N)) :
    spanLeftOfClasses M N 𝒟 ⊆ M.E :=
  iUnion₂_subset fun c _ ↦ SpanClass.closureLeft_subset_ground c

/-- If `⟦I⟧ ∈ 𝒟`, then `M.closure I.1 ⊆ spanLeftOfClasses M N 𝒟`. -/
lemma closure_left_subset_spanLeftOfClasses {𝒟 : Set (SpanClass M N)} {I : FinCommonIndep M N}
    (hI : (⟦I⟧ : SpanClass M N) ∈ 𝒟) : M.closure I.1 ⊆ spanLeftOfClasses M N 𝒟 :=
  fun _ hy ↦ mem_spanLeftOfClasses_iff.mpr ⟨⟦I⟧, hI, hy⟩

/-- The union of `N`-closures over all classes in `𝒟`, denoted `span_N(𝒟)`. -/
def spanRightOfClasses (M N : Matroid α) (𝒟 : Set (SpanClass M N)) : Set α :=
  ⋃ c ∈ 𝒟, SpanClass.closureRight c

/-- Definitional expansion of `spanRightOfClasses`. -/
lemma spanRightOfClasses_def (M N : Matroid α) (𝒟 : Set (SpanClass M N)) :
    spanRightOfClasses M N 𝒟 = ⋃ c ∈ 𝒟, SpanClass.closureRight c := rfl

/-- Membership characterization for `spanRightOfClasses`. -/
@[simp, grind =]
lemma mem_spanRightOfClasses_iff {𝒟 : Set (SpanClass M N)} {x : α} :
    x ∈ spanRightOfClasses M N 𝒟 ↔ ∃ c ∈ 𝒟, x ∈ SpanClass.closureRight c := by
  simp only [spanRightOfClasses, mem_iUnion, exists_prop]

/-- Every `spanRightOfClasses M N 𝒟` is contained in `N.E`. -/
lemma spanRightOfClasses_subset_ground (𝒟 : Set (SpanClass M N)) :
    spanRightOfClasses M N 𝒟 ⊆ N.E :=
  iUnion₂_subset fun c _ ↦ SpanClass.closureRight_subset_ground c

/-- If `⟦I⟧ ∈ 𝒟`, then `N.closure I.1 ⊆ spanRightOfClasses M N 𝒟`. -/
lemma closure_right_subset_spanRightOfClasses {𝒟 : Set (SpanClass M N)} {I : FinCommonIndep M N}
    (hI : (⟦I⟧ : SpanClass M N) ∈ 𝒟) : N.closure I.1 ⊆ spanRightOfClasses M N 𝒟 :=
  fun _ hy ↦ mem_spanRightOfClasses_iff.mpr ⟨⟦I⟧, hI, hy⟩

/-- The upward cone `{c ∈ 𝒟 | c₀ ≤ c}` of classes in `𝒟` above `c₀`. -/
def upwardClasses (𝒟 : Set (SpanClass M N)) (c₀ : SpanClass M N) : Set (SpanClass M N) :=
  {c ∈ 𝒟 | c₀ ≤ c}

/-- Definitional expansion of `upwardClasses`. -/
lemma upwardClasses_def (𝒟 : Set (SpanClass M N)) (c₀ : SpanClass M N) :
    upwardClasses 𝒟 c₀ = {c ∈ 𝒟 | c₀ ≤ c} := rfl

/-- Membership characterization for `upwardClasses`. -/
@[simp, grind =]
lemma mem_upwardClasses_iff {𝒟 : Set (SpanClass M N)} {c₀ c : SpanClass M N} :
    c ∈ upwardClasses 𝒟 c₀ ↔ c ∈ 𝒟 ∧ c₀ ≤ c := Iff.rfl

/-- Every `upwardClasses 𝒟 c₀` is a subset of `𝒟`. -/
lemma upwardClasses_subset (𝒟 : Set (SpanClass M N)) (c₀ : SpanClass M N) :
    upwardClasses 𝒟 c₀ ⊆ 𝒟 := fun _ h ↦ h.1

/-- If `c₀ ∈ 𝒟`, then `c₀ ∈ upwardClasses 𝒟 c₀`. -/
lemma mem_upwardClasses_self {𝒟 : Set (SpanClass M N)} {c₀ : SpanClass M N} (hc₀ : c₀ ∈ 𝒟) :
    c₀ ∈ upwardClasses 𝒟 c₀ := ⟨hc₀, le_rfl⟩

/-- If `c₁ ≤ c₂`, then `upwardClasses 𝒟 c₂ ⊆ upwardClasses 𝒟 c₁`. -/
lemma upwardClasses_subset_of_le (𝒟 : Set (SpanClass M N)) {c₁ c₂ : SpanClass M N}
    (h : c₁ ≤ c₂) : upwardClasses 𝒟 c₂ ⊆ upwardClasses 𝒟 c₁ := fun _ hc ↦ ⟨hc.1, h.trans hc.2⟩

/-- Zorn's lemma yields a `⊆`-maximal `≤`-directed subset `𝒟 : Set (SpanClass M N)`. -/
theorem exists_maximal_directedOn_spanClass (M N : Matroid α) :
    ∃ 𝒟 : Set (SpanClass M N), Maximal (DirectedOn (· ≤ ·)) 𝒟 := by
  refine zorn_subset {𝒟 : Set (SpanClass M N) | DirectedOn (· ≤ ·) 𝒟} fun 𝒞 h𝒞 hchain ↦
    ⟨⋃₀ 𝒞, ?_, fun _ ↦ subset_sUnion_of_mem⟩
  intro x hx y hy
  obtain ⟨S₁, hS₁, hxS₁⟩ := mem_sUnion.mp hx
  obtain ⟨S₂, hS₂, hyS₂⟩ := mem_sUnion.mp hy
  rcases hchain.total hS₁ hS₂ with h12 | h21
  · obtain ⟨z, hzS₂, hxz, hyz⟩ := h𝒞 hS₂ x (h12 hxS₁) y hyS₂
    exact ⟨z, subset_sUnion_of_mem hS₂ hzS₂, hxz, hyz⟩
  · obtain ⟨z, hzS₁, hxz, hyz⟩ := h𝒞 hS₁ x hxS₁ y (h21 hyS₂)
    exact ⟨z, subset_sUnion_of_mem hS₁ hzS₁, hxz, hyz⟩

/-- Any maximal directed subset `𝒟 : Set (SpanClass M N)` contains `SpanClass.empty M N`. -/
theorem Maximal.empty_mem_of_directedOn {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) : SpanClass.empty M N ∈ 𝒟 := by
  let 𝒟' : Set (SpanClass M N) := insert (SpanClass.empty M N) 𝒟
  have hdir' : DirectedOn (· ≤ ·) 𝒟' := by
    intro a ha b hb
    rcases mem_insert_iff.mp ha with rfl | haD <;> rcases mem_insert_iff.mp hb with rfl | hbD
    · exact ⟨SpanClass.empty M N, mem_insert _ _, le_rfl, le_rfl⟩
    · exact ⟨b, mem_insert_of_mem _ hbD, SpanClass.empty_le b, le_rfl⟩
    · exact ⟨a, mem_insert_of_mem _ haD, le_rfl, SpanClass.empty_le a⟩
    · obtain ⟨z, hzD, haz, hbz⟩ := hD.1 a haD b hbD
      exact ⟨z, mem_insert_of_mem _ hzD, haz, hbz⟩
  exact (hD.2 hdir' (subset_insert _ _)) (mem_insert _ _)

/-- Any maximal directed subset `𝒟 : Set (SpanClass M N)` is nonempty. -/
theorem Maximal.nonempty_of_directedOn {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) : 𝒟.Nonempty :=
  ⟨SpanClass.empty M N, Maximal.empty_mem_of_directedOn hD⟩

/-- Any maximal directed subset `𝒟 : Set (SpanClass M N)` is downward closed. -/
theorem Maximal.isLowerSet_of_directedOn {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) : IsLowerSet 𝒟 := by
  let 𝒟' : Set (SpanClass M N) := {c : SpanClass M N | ∃ d ∈ 𝒟, c ≤ d}
  have hdir' : DirectedOn (· ≤ ·) 𝒟' := by
    rintro a ⟨da, hda, hada⟩ b ⟨db, hdb, hbdb⟩
    obtain ⟨z, hzD, hdaz, hdbz⟩ := hD.1 da hda db hdb
    exact ⟨z, ⟨z, hzD, le_rfl⟩, hada.trans hdaz, hbdb.trans hdbz⟩
  exact fun a b hba haD ↦ (hD.2 hdir' fun d hd ↦ ⟨d, hd, le_rfl⟩) ⟨a, haD, hba⟩

private lemma directedOn_exists_upper_of_finite {𝒟 : Set (SpanClass M N)}
    (hne : 𝒟.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒟) {S : Set (SpanClass M N)}
    (hSfin : S.Finite) (hS : S ⊆ 𝒟) : ∃ u ∈ 𝒟, ∀ s ∈ S, s ≤ u := by
  induction S, hSfin using Set.Finite.induction_on with
  | empty => obtain ⟨u, hu⟩ := hne; exact ⟨u, hu, fun _ h ↦ h.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨u₁, hu₁, hus⟩ := ih ((subset_insert a s).trans hS)
    obtain ⟨u, hu, hau, hu₁u⟩ := hdir a (hS (mem_insert a s)) u₁ hu₁
    exact ⟨u, hu, fun z hz ↦ (mem_insert_iff.mp hz).elim (· ▸ hau) fun hzs ↦ (hus z hzs).trans hu₁u⟩

end SpanClassHelpers

/-! ### 2. Blocking `x`-Augmentations -/

section BlockingAugmentations

variable {α : Type*} {M N : Matroid α}

private lemma walk_parity_iff' {m : ℕ} {I : Set α} {w : Fin (m + 1) → α}
    (hwalk : ∀ k : Fin m, M.exchangeArc N I (w k.castSucc) (w k.succ))
    (t : ℕ) (ht : t < m + 1) : w ⟨t, ht⟩ ∈ I ↔ (Even t ↔ w 0 ∈ I) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := (hwalk ⟨t, by omega⟩).mem_iff_notMem
    dsimp only [Fin.castSucc_mk, Fin.succ_mk] at hstep
    rw [ih (by omega)] at hstep
    have hev : Even (t + 1) ↔ ¬ Even t := Nat.even_add_one
    tauto

private lemma exists_walk_of_reflTransGen' {I : Set α} {x y : α}
    (hxy : Relation.ReflTransGen (M.exchangeArc N I) x y) :
    ∃ (m : ℕ) (z : Fin (m + 1) → α), z 0 = x ∧ z ⟨m, by omega⟩ = y ∧
      ∀ k : Fin m, M.exchangeArc N I (z k.castSucc) (z k.succ) := by
  induction hxy with
  | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, Fin.elim0⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, z, hz0, hzm, hwalk⟩ := ih
    let z' : Fin (m + 2) → α := fun i ↦ if hi : (i : ℕ) ≤ m then z ⟨i, by omega⟩ else c
    refine ⟨m + 1, z', by simp [z', hz0], by simp [z'], fun k ↦ ?_⟩
    by_cases hk : (k : ℕ) < m
    · simpa [z', le_of_lt hk, show (k : ℕ) + 1 ≤ m by omega] using hwalk ⟨k, hk⟩
    · have hkeq : (k : ℕ) = m := by omega
      simpa [z', hkeq, hzm, show ¬ ((k : ℕ) + 1 ≤ m) by omega] using hbc

private lemma exists_augPath_with_endpoints (hE : M.E = N.E) {I : Set α}
    (hIM : M.Indep I) {x y : α}
    (hx : x ∈ M.E \ N.closure I) (hy : y ∈ M.E \ M.closure I)
    (hxy : Relation.ReflTransGen (M.exchangeArc N I) x y) :
    ∃ (P : Set α) (hP : M.IsAugmentingPath N I P),
      Matroid.augmentingPathStart hP = x ∧ Matroid.augmentingPathEnd hP = y := by
  classical
  have hx_notI : x ∉ I := fun h ↦ hx.2 (N.inter_ground_subset_closure I ⟨h, hE ▸ hx.1⟩)
  have hy_notI : y ∉ I := fun h ↦ hy.2 (M.subset_closure I hIM.subset_ground h)
  obtain ⟨m, z0, hz0, hzm, hwalk0⟩ := exists_walk_of_reflTransGen' hxy
  have hpar := walk_parity_iff' hwalk0 m (by omega)
  rw [hz0, hzm] at hpar
  have hm_even : Even m := by by_contra hnot; simp [hx_notI, hy_notI, hnot] at hpar
  obtain ⟨n₁, hn₁⟩ := hm_even
  have hm_eq : m = 2 * n₁ := by omega
  subst hm_eq
  have hex : ∃ n : ℕ, ∃ z : Fin (2 * n + 1) → α, z 0 = x ∧ z ⟨2 * n, by omega⟩ = y ∧
      ∀ k : Fin (2 * n), M.exchangeArc N I (z k.castSucc) (z k.succ) := ⟨n₁, z0, hz0, hzm, hwalk0⟩
  let n₀ := Nat.find hex
  obtain ⟨z, hz0', hzlast, hzwalk⟩ := Nat.find_spec hex
  have hcut : ∀ d : ℕ, 0 < d → d ≤ n₀ → ∀ (a : ℕ) (ha : a + 2 * d ≤ 2 * (Nat.find hex)),
      ((a + 2 * d = 2 * (Nat.find hex) ∧ z ⟨a, by omega⟩ = y) ∨
        ∃ hb : a + 2 * d + 1 < 2 * (Nat.find hex) + 1,
          M.exchangeArc N I (z ⟨a, by omega⟩) (z ⟨a + 2 * d + 1, hb⟩)) → False := by
    intro d hd hdn a ha hcond
    let m' := n₀ - d
    let w : Fin (2 * m' + 1) → α := fun i ↦
      if (i : ℕ) ≤ a then z ⟨i.1, by omega⟩ else z ⟨i.1 + 2 * d, by omega⟩
    have hw_last : w ⟨2 * m', by omega⟩ = y := by
      dsimp only [w, m', n₀] at *
      split_ifs with h
      · rcases hcond with ⟨ha_end, hza⟩ | ⟨hb, -⟩
        · convert hza using 2; exact Fin.ext (by dsimp only; omega)
        · omega
      · convert hzlast using 2; exact Fin.ext (by dsimp only; omega)
    refine Nat.find_min hex (by omega : m' < n₀) ⟨w, by simp [w, hz0'], hw_last, fun k ↦ ?_⟩
    dsimp only [w] at *; split_ifs with h1 h2 h2
    · exact hzwalk ⟨k.1, by omega⟩
    · have hka : (k : ℕ) = a := by simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
      rcases hcond with ⟨ha_end, -⟩ | ⟨hb, harc⟩
      · dsimp only [m', n₀] at *; omega
      · convert harc using 2
        · exact Fin.ext (by simp only [Fin.val_castSucc, hka])
        · exact Fin.ext (by simp only [Fin.val_succ]; omega)
    · exfalso; simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
    · convert hzwalk ⟨k.1 + 2 * d, by dsimp only [m', n₀] at *; omega⟩ using 2
      · exact Fin.ext (by simp only [Fin.val_castSucc])
      · exact Fin.ext (by simp only [Fin.val_succ]; omega)
  have hz_inj : Function.Injective z := by
    suffices hdir : ∀ a b : Fin (2 * n₀ + 1), (a : ℕ) < (b : ℕ) → z a ≠ z b from fun a b hab ↦
      by_contra fun hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
        (fun h ↦ hdir a b h hab) fun h ↦ hdir b a h hab.symm
    intro a b hlt hab
    have hpar_a := walk_parity_iff' hzwalk a.1 a.2
    have hpar_b := walk_parity_iff' hzwalk b.1 b.2
    rw [hab] at hpar_a
    obtain ⟨d, hd⟩ := (Nat.even_sub (le_of_lt hlt)).mpr (by tauto)
    by_cases hbend : (b : ℕ) = 2 * n₀
    · exact hcut d (by omega) (by omega) a.1 (by omega)
        (Or.inl ⟨by omega, hab.trans ((congrArg z (Fin.ext hbend)).trans hzlast)⟩)
    · refine hcut d (by omega) (by omega) a.1 (by omega) (Or.inr ⟨by omega, ?_⟩)
      convert hab ▸ hzwalk ⟨b.1, by omega⟩ using 2
      exact Fin.ext (by dsimp only [Fin.val_succ]; omega)
  have hz_nojump : ∀ i j : Fin (2 * n₀ + 1), (i : ℕ) + 1 < (j : ℕ) →
      ¬ M.exchangeArc N I (z i) (z j) := by
    intro i j hij harc
    have hpar_i := walk_parity_iff' hzwalk i.1 i.2
    have hpar_j := walk_parity_iff' hzwalk j.1 j.2
    have hdiff := harc.mem_iff_notMem
    have hodd : Odd ((j : ℕ) - (i : ℕ)) := Nat.not_even_iff_odd.mp fun hev ↦ by
      rw [Nat.even_sub (by omega)] at hev; tauto
    obtain ⟨d, hd⟩ := hodd
    refine hcut d (by omega) (by omega) i.1 (by omega)
      (Or.inr ⟨show (i : ℕ) + 2 * d + 1 < 2 * Nat.find hex + 1 by omega, ?_⟩)
    convert harc using 2; exact Fin.ext (by dsimp only; omega)
  have hz_chain : M.IsAugmentingChain N I z := ⟨hz_inj, hz0'.symm ▸ hx, hzlast.symm ▸ hy, hzwalk⟩
  have hP := isAugmentingPath_of_isAugmentingChain_no_jump hE hIM.subset_ground hz_chain hz_nojump
  exact ⟨range z, hP,
    (hP.augmentingPathStart_eq_of_chain hE hIM.subset_ground hz_chain rfl).trans hz0',
    (hP.augmentingPathEnd_eq_of_chain hE hIM.subset_ground hz_chain rfl).trans hzlast⟩

private lemma reflTransGen_start_mem_of_isAugmentingPath (hE : M.E = N.E) {I P : Set α}
    (hIE : I ⊆ M.E) (hP : M.IsAugmentingPath N I P) {u : α} (hu : u ∈ P) :
    Relation.ReflTransGen (M.exchangeArc N I) (Matroid.augmentingPathStart hP) u := by
  obtain ⟨n, z, hz, rfl⟩ := hP.exists_chain
  obtain ⟨i, rfl⟩ := hu
  rw [hP.augmentingPathStart_eq_of_chain hE hIE hz rfl]
  suffices h : ∀ k : ℕ, (hk : k < 2 * n + 1) →
      Relation.ReflTransGen (M.exchangeArc N I) (z 0) (z ⟨k, hk⟩) from h i.1 i.2
  intro k
  induction k with
  | zero => intro _; exact .refl
  | succ k ih => intro hk; exact (ih (by omega)).tail (hz.exchangeArc_step ⟨k, by omega⟩)

private lemma reflTransGen_mem_end_of_isAugmentingPath (hE : M.E = N.E) {I P : Set α}
    (hIE : I ⊆ M.E) (hP : M.IsAugmentingPath N I P) {u : α} (hu : u ∈ P) :
    Relation.ReflTransGen (M.exchangeArc N I) u (Matroid.augmentingPathEnd hP) := by
  obtain ⟨n, z, hz, rfl⟩ := hP.exists_chain
  obtain ⟨i, rfl⟩ := hu
  rw [hP.augmentingPathEnd_eq_of_chain hE hIE hz rfl]
  suffices h : ∀ t : ℕ, (ht : t ≤ 2 * n) →
      Relation.ReflTransGen (M.exchangeArc N I)
        (z ⟨2 * n - t, by omega⟩) (z ⟨2 * n, by omega⟩) by
    simpa [Nat.sub_sub_self (Nat.le_of_lt_succ i.2)] using h (2 * n - i.1) (Nat.sub_le _ _)
  intro t
  induction t with
  | zero => intro _; exact .refl
  | succ t ih =>
    intro ht
    have hstep := hz.exchangeArc_step ⟨2 * n - (t + 1), by omega⟩
    have hsucc : (⟨2 * n - (t + 1), by omega⟩ : Fin (2 * n)).succ = ⟨2 * n - t, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    dsimp only [Fin.castSucc_mk] at hstep
    rw [hsucc] at hstep
    exact Relation.ReflTransGen.head hstep (ih (by omega))

/-- The set `𝒟_{x,y}` of classes in `𝒟` admitting an `xy`-augmentation. -/
def augXYSet (M N : Matroid α) (𝒟 : Set (SpanClass M N)) (x y : α) : Set (SpanClass M N) :=
  {c ∈ 𝒟 | ∃ c', ClassAugXYStep M N c c' x y}

/-- Definitional expansion of `augXYSet`. -/
lemma augXYSet_def (M N : Matroid α) (𝒟 : Set (SpanClass M N)) (x y : α) :
    augXYSet M N 𝒟 x y = {c ∈ 𝒟 | ∃ c', ClassAugXYStep M N c c' x y} := rfl

/-- Membership characterization for `augXYSet`. -/
@[simp, grind =]
lemma mem_augXYSet_iff {𝒟 : Set (SpanClass M N)} {x y : α} {c : SpanClass M N} :
    c ∈ augXYSet M N 𝒟 x y ↔ c ∈ 𝒟 ∧ ∃ c', ClassAugXYStep M N c c' x y := Iff.rfl

/-- The union `𝒟_{x,M} = ⋃ y ∈ span_M(𝒟), 𝒟_{x,y}` of classes in `𝒟` admitting an
`xy`-augmentation for some `y ∈ span_M(𝒟)`. -/
def augXMSet (M N : Matroid α) (𝒟 : Set (SpanClass M N)) (x : α) : Set (SpanClass M N) :=
  ⋃ y ∈ spanLeftOfClasses M N 𝒟, augXYSet M N 𝒟 x y

/-- Definitional expansion of `augXMSet`. -/
lemma augXMSet_def (M N : Matroid α) (𝒟 : Set (SpanClass M N)) (x : α) :
    augXMSet M N 𝒟 x = ⋃ y ∈ spanLeftOfClasses M N 𝒟, augXYSet M N 𝒟 x y := rfl

/-- Membership characterization for `augXMSet`. -/
@[simp, grind =]
lemma mem_augXMSet_iff {𝒟 : Set (SpanClass M N)} {x : α} {c : SpanClass M N} :
    c ∈ augXMSet M N 𝒟 x ↔
      c ∈ 𝒟 ∧ ∃ y ∈ spanLeftOfClasses M N 𝒟, ∃ c', ClassAugXYStep M N c c' x y := by
  simp only [augXMSet, mem_iUnion, mem_augXYSet_iff, exists_prop]
  exact ⟨fun ⟨y, hy, hc, hc'⟩ ↦ ⟨hc, y, hy, hc'⟩, fun ⟨hc, y, hy, hc'⟩ ↦ ⟨y, hy, hc, hc'⟩⟩

private lemma exists_classAugXStep_of_isAugmentingPath (hE : M.E = N.E)
    {I : FinCommonIndep M N} {P : Set α} (hP : M.IsAugmentingPath N I.1 P) {x : α}
    (hxP : Matroid.augmentingPathStart hP = x) :
    ∃ c', ClassAugXStep M N (⟦I⟧ : SpanClass M N) c' x := by
  let Pbox : FinCommonIndep M N :=
    ⟨symmDiff I.1 P, hP.indep_symmDiff_left hE I.indep_left,
      hP.indep_symmDiff_right hE I.indep_right,
      (I.finite.union hP.finite).subset symmDiff_subset_union⟩
  exact ⟨⟦Pbox⟧, Matroid.augmentingPathEnd hP,
    (classAugXYStep_mk_iff hE I ⟦Pbox⟧ x (Matroid.augmentingPathEnd hP)).mpr
      ⟨P, hP, hxP, rfl, rfl⟩⟩

private lemma classAugXYStep_mem_closureRight (hE : M.E = N.E) {c c' : SpanClass M N} {x y : α}
    (hstep : ClassAugXYStep M N c c' x y) : x ∈ SpanClass.closureRight c' ∧ c ≤ c' := by
  refine Quotient.inductionOn c (fun I hstep ↦ ?_) hstep
  obtain ⟨P, hP, hxP, -, rfl⟩ := (classAugXYStep_mk_iff hE I c' x y).mp hstep
  have hcl := hP.closure_symmDiff_insert_start hE I.indep_right
  have hxN : x ∈ N.E := hE ▸ hxP ▸ (Matroid.augmentingPathStart_mem hP).2.1
  let Pbox : FinCommonIndep M N :=
    ⟨symmDiff I.1 P, hP.indep_symmDiff_left hE I.indep_left,
      hP.indep_symmDiff_right hE I.indep_right,
      (I.finite.union hP.finite).subset symmDiff_subset_union⟩
  have hx_mem : x ∈ SpanClass.closureRight (⟦Pbox⟧ : SpanClass M N) := by
    rw [SpanClass.closureRight_mk, hcl]
    exact N.mem_closure_of_mem' (hxP ▸ mem_insert x I.1) hxN
  exact ⟨hx_mem, ClassIterAugReachable.le hE (.step .refl ⟨y, hstep⟩)⟩

private lemma classAugXYStep_le_of_le (hE : M.E = N.E) {c₁ c₂ d₁ d₂ : SpanClass M N} {x y : α}
    (hc : c₁ ≤ c₂) (h₁ : ClassAugXYStep M N c₁ d₁ x y) (h₂ : ClassAugXYStep M N c₂ d₂ x y) :
    d₁ ≤ d₂ := by
  revert h₁ h₂ hc
  refine Quotient.inductionOn₂ c₁ c₂ fun I₁ I₂ hc h₁ h₂ ↦ ?_
  obtain ⟨P₁, hP₁, hx₁, hy₁, rfl⟩ := (classAugXYStep_mk_iff hE I₁ d₁ x y).mp h₁
  obtain ⟨P₂, hP₂, hx₂, hy₂, rfl⟩ := (classAugXYStep_mk_iff hE I₂ d₂ x y).mp h₂
  obtain ⟨hM₁, hN₁, hclM₁, hclN₁⟩ := augPath_symmDiff hE I₁.indep_left I₁.indep_right hP₁
  obtain ⟨hM₂, hN₂, hclM₂, hclN₂⟩ := augPath_symmDiff hE I₂.indep_left I₂.indep_right hP₂
  have hle := SpanClass.mk_le_mk_iff.mp hc
  have hyM : y ∈ M.E := hy₁ ▸ (Matroid.augmentingPathEnd_mem hP₁).2.1
  have hxN : x ∈ N.E := hE ▸ hx₁ ▸ (Matroid.augmentingPathStart_mem hP₁).2.1
  have hsubM : symmDiff I₁.1 P₁ ⊆ M.closure (symmDiff I₂.1 P₂) := by
    refine (M.subset_closure _ hM₁.subset_ground).trans ?_
    rw [hclM₁, hclM₂, hy₁, hy₂]
    exact closure_subset_closure_of_subset_closure <| insert_subset
      (M.mem_closure_of_mem' (mem_insert y I₂.1) hyM)
      ((Subset.trans hle inter_subset_left).trans (M.closure_subset_closure (subset_insert _ _)))
  have hsubN : symmDiff I₁.1 P₁ ⊆ N.closure (symmDiff I₂.1 P₂) := by
    refine (N.subset_closure _ hN₁.subset_ground).trans ?_
    rw [hclN₁, hclN₂, hx₁, hx₂]
    exact closure_subset_closure_of_subset_closure <| insert_subset
      (N.mem_closure_of_mem' (mem_insert x I₂.1) hxN)
      ((Subset.trans hle inter_subset_right).trans (N.closure_subset_closure (subset_insert _ _)))
  exact SpanClass.mk_le_mk_iff.mpr (subset_inter hsubM hsubN)

private lemma classAugXYStep_le_of_mem_closureLeft (hE : M.E = N.E)
    {c₁ c₂ d₁ d₂ : SpanClass M N} {x y₁ y₂ : α} (hc : c₁ ≤ c₂)
    (hy₁ : y₁ ∈ SpanClass.closureLeft c₂)
    (h₁ : ClassAugXYStep M N c₁ d₁ x y₁) (h₂ : ClassAugXYStep M N c₂ d₂ x y₂) : d₁ ≤ d₂ := by
  revert hy₁ h₁ h₂ hc
  refine Quotient.inductionOn₂ c₁ c₂ fun I₁ I₂ hc hy₁ h₁ h₂ ↦ ?_
  obtain ⟨P₁, hP₁, hx₁, hy₁_eq, rfl⟩ := (classAugXYStep_mk_iff hE I₁ d₁ x y₁).mp h₁
  obtain ⟨P₂, hP₂, hx₂, hy₂_eq, rfl⟩ := (classAugXYStep_mk_iff hE I₂ d₂ x y₂).mp h₂
  obtain ⟨hM₁, hN₁, hclM₁, hclN₁⟩ := augPath_symmDiff hE I₁.indep_left I₁.indep_right hP₁
  obtain ⟨hM₂, hN₂, hclM₂, hclN₂⟩ := augPath_symmDiff hE I₂.indep_left I₂.indep_right hP₂
  have hle := SpanClass.mk_le_mk_iff.mp hc
  have hxN : x ∈ N.E := hE ▸ hx₁ ▸ (Matroid.augmentingPathStart_mem hP₁).2.1
  have hsubM : symmDiff I₁.1 P₁ ⊆ M.closure (symmDiff I₂.1 P₂) := by
    refine (M.subset_closure _ hM₁.subset_ground).trans ?_
    rw [hclM₁, hclM₂, hy₁_eq, hy₂_eq]
    refine closure_subset_closure_of_subset_closure <| insert_subset ?_ ?_
    · exact M.closure_subset_closure (subset_insert _ _) hy₁
    · exact (Subset.trans hle inter_subset_left).trans
        (M.closure_subset_closure (subset_insert _ _))
  have hsubN : symmDiff I₁.1 P₁ ⊆ N.closure (symmDiff I₂.1 P₂) := by
    refine (N.subset_closure _ hN₁.subset_ground).trans ?_
    rw [hclN₁, hclN₂, hx₁, hx₂]
    exact closure_subset_closure_of_subset_closure <| insert_subset
      (N.mem_closure_of_mem' (mem_insert x I₂.1) hxN)
      ((Subset.trans hle inter_subset_right).trans (N.closure_subset_closure (subset_insert _ _)))
  exact SpanClass.mk_le_mk_iff.mpr (subset_inter hsubM hsubN)

/-- If `𝒟` is maximal directed and `x ∈ M.E \ spanRightOfClasses M N 𝒟`, then `augXYSet M N 𝒟 x y`
is not cofinal in `𝒟` for any `y`. -/
theorem augXYSet_not_cofinal (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) {x : α} (hx : x ∈ M.E \ spanRightOfClasses M N 𝒟)
    (y : α) : ¬ ∀ c ∈ 𝒟, ∃ d ∈ augXYSet M N 𝒟 x y, c ≤ d := by
  intro hcof
  let 𝒟' : Set (SpanClass M N) := 𝒟 ∪ {c' | ∃ c ∈ 𝒟, ClassAugXYStep M N c c' x y}
  have hdir' : DirectedOn (· ≤ ·) 𝒟' := by
    intro a ha b hb
    have hred : ∀ u ∈ 𝒟', ∃ c ∈ 𝒟, ∃ u', u ≤ u' ∧ ClassAugXYStep M N c u' x y := by
      intro u hu
      rcases hu with huD | ⟨c, hcD, hstep⟩
      · obtain ⟨d, ⟨hdD, u', hstep⟩, hud⟩ := hcof u huD
        exact ⟨d, hdD, u', hud.trans (classAugXYStep_mem_closureRight hE hstep).2, hstep⟩
      · exact ⟨c, hcD, u, le_rfl, hstep⟩
    obtain ⟨ca, hca, a', haa', ha_step⟩ := hred a ha
    obtain ⟨cb, hcb, b', hbb', hb_step⟩ := hred b hb
    obtain ⟨d₀, hd₀, hca_d₀, hcb_d₀⟩ := hD.1 ca hca cb hcb
    obtain ⟨d, ⟨hdD, w, hw_step⟩, hd₀d⟩ := hcof d₀ hd₀
    refine ⟨w, Or.inr ⟨d, hdD, hw_step⟩, ?_, ?_⟩
    · exact haa'.trans (classAugXYStep_le_of_le hE (hca_d₀.trans hd₀d) ha_step hw_step)
    · exact hbb'.trans (classAugXYStep_le_of_le hE (hcb_d₀.trans hd₀d) hb_step hw_step)
  have hsub : 𝒟' ⊆ 𝒟 := hD.2 hdir' subset_union_left
  obtain ⟨d, ⟨hdD, c', hstep⟩, -⟩ := hcof _ (Maximal.empty_mem_of_directedOn hD)
  exact hx.2 (mem_spanRightOfClasses_iff.mpr
    ⟨c', hsub (Or.inr ⟨d, hdD, hstep⟩), (classAugXYStep_mem_closureRight hE hstep).1⟩)

/-- If `𝒟` is maximal directed and `x ∈ M.E \ spanRightOfClasses M N 𝒟`, then `augXMSet M N 𝒟 x`
is not cofinal in `𝒟`. -/
theorem augXMSet_not_cofinal (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) {x : α} (hx : x ∈ M.E \ spanRightOfClasses M N 𝒟) :
    ¬ ∀ c ∈ 𝒟, ∃ d ∈ augXMSet M N 𝒟 x, c ≤ d := by
  intro hcof
  let 𝒟' : Set (SpanClass M N) :=
    𝒟 ∪ {c' | ∃ c ∈ 𝒟, ∃ y ∈ spanLeftOfClasses M N 𝒟, ClassAugXYStep M N c c' x y}
  have hdir' : DirectedOn (· ≤ ·) 𝒟' := by
    intro a ha b hb
    have hred : ∀ u ∈ 𝒟',
        ∃ c ∈ 𝒟, ∃ w ∈ 𝒟, ∃ y ∈ SpanClass.closureLeft w,
          ∃ u', u ≤ u' ∧ ClassAugXYStep M N c u' x y := by
      intro u hu
      rcases hu with huD | ⟨c, hcD, y, hyL, hstep⟩
      · obtain ⟨d, hdM, hud⟩ := hcof u huD
        obtain ⟨hdD, y, hyL, u', hstep⟩ := mem_augXMSet_iff.mp hdM
        obtain ⟨w, hwD, hyw⟩ := mem_spanLeftOfClasses_iff.mp hyL
        exact ⟨d, hdD, w, hwD, y, hyw, u',
          hud.trans (classAugXYStep_mem_closureRight hE hstep).2, hstep⟩
      · obtain ⟨w, hwD, hyw⟩ := mem_spanLeftOfClasses_iff.mp hyL
        exact ⟨c, hcD, w, hwD, y, hyw, u, le_rfl, hstep⟩
    obtain ⟨ca, hca, wa, hwa, ya, hya, a', haa', ha_step⟩ := hred a ha
    obtain ⟨cb, hcb, wb, hwb, yb, hyb, b', hbb', hb_step⟩ := hred b hb
    obtain ⟨u, hu, hupper⟩ := directedOn_exists_upper_of_finite
      (Maximal.nonempty_of_directedOn hD) hD.1
      (show ({ca, wa, cb, wb} : Set (SpanClass M N)).Finite by simp)
      (by intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption)
    obtain ⟨d, hdM, hud⟩ := hcof u hu
    obtain ⟨hdD, y₃, hy₃L, c', hc'_step⟩ := mem_augXMSet_iff.mp hdM
    refine ⟨c', Or.inr ⟨d, hdD, y₃, hy₃L, hc'_step⟩, ?_, ?_⟩
    · have hca_d : ca ≤ d := (hupper ca (by simp)).trans hud
      have hwa_d : wa ≤ d := (hupper wa (by simp)).trans hud
      exact haa'.trans (classAugXYStep_le_of_mem_closureLeft hE hca_d
        (SpanClass.closureLeft_mono hwa_d hya) ha_step hc'_step)
    · have hcb_d : cb ≤ d := (hupper cb (by simp)).trans hud
      have hwb_d : wb ≤ d := (hupper wb (by simp)).trans hud
      exact hbb'.trans (classAugXYStep_le_of_mem_closureLeft hE hcb_d
        (SpanClass.closureLeft_mono hwb_d hyb) hb_step hc'_step)
  have hsub : 𝒟' ⊆ 𝒟 := hD.2 hdir' subset_union_left
  obtain ⟨d, hdM, -⟩ := hcof _ (Maximal.empty_mem_of_directedOn hD)
  obtain ⟨hdD, y, hyL, c', hstep⟩ := mem_augXMSet_iff.mp hdM
  exact hx.2 (mem_spanRightOfClasses_iff.mpr
    ⟨c', hsub (Or.inr ⟨d, hdD, y, hyL, hstep⟩), (classAugXYStep_mem_closureRight hE hstep).1⟩)

private lemma exchangeReachable_subset_of_disjoint_augPath (hE : M.E = N.E) {I P : Set α}
    (hIM : M.Indep I) (hIN : N.Indep I) (hP : M.IsAugmentingPath N I P) {x : α}
    (hdisj : Disjoint P (M.exchangeReachable N I x)) :
    M.exchangeReachable N I x ⊆ M.exchangeReachable N (symmDiff I P) x := by
  intro y ⟨hyE, hxy⟩
  refine ⟨hyE, ?_⟩
  induction hxy with
  | refl => exact .refl
  | @tail b c hxb hbc ih =>
    have hbR : b ∈ M.exchangeReachable N I x :=
      ⟨hbc.left_mem_ground hIM.subset_ground, hxb⟩
    have hbP : b ∉ P := fun h ↦ hdisj.notMem_of_mem_left h hbR
    have hout : ∀ z, M.exchangeArc N I b z → z ∉ P := fun z hbz hzP ↦
      hdisj.notMem_of_mem_left hzP
        (mem_exchangeReachable_of_exchangeArc hE hIM.subset_ground hbR hbz)
    exact (ih (hbc.left_mem_ground hIM.subset_ground)).tail
      (arc_pres_of_disjoint_augPath hE hIM hIN hP hbP hout c hbc)

/-- For every `x ∈ M.E \ spanRightOfClasses M N 𝒟`, there exists `c₀ ∈ 𝒟` above which no class
in `𝒟` admits an `x`-augmentation. -/
theorem exists_class_no_augXStep (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) {x : α} (hx : x ∈ M.E \ spanRightOfClasses M N 𝒟) :
    ∃ c₀ ∈ 𝒟, ∀ c ∈ upwardClasses 𝒟 c₀, ¬ ∃ c', ClassAugXStep M N c c' x := by
  have hnot := augXMSet_not_cofinal hE hD hx
  push Not at hnot
  obtain ⟨c₀, hc₀, hnoM⟩ := hnot
  refine ⟨c₀, hc₀, fun c hc ⟨c', y, hstep⟩ ↦ ?_⟩
  induction c using Quotient.ind with
  | _ J =>
    obtain ⟨P, hP, hxP, hyP, -⟩ := (classAugXYStep_mk_iff hE J c' x y).mp hstep
    have hy_notL : y ∉ spanLeftOfClasses M N 𝒟 := fun hyL ↦
      hnoM ⟦J⟧ (mem_augXMSet_iff.mpr ⟨hc.1, y, hyL, c', hstep⟩) hc.2
    have hup_sub : upwardClasses 𝒟 (⟦J⟧ : SpanClass M N) ⊆ augXYSet M N 𝒟 x y := by
      intro k₀ hk₀
      induction k₀ using Quotient.ind with
      | _ K =>
        obtain ⟨K', hJK', hK'K⟩ := exists_iterAugReachable_spanEquiv_of_spanLe hE
          J.indep_left J.indep_right J.finite K.indep_left K.indep_right K.finite
          (SpanClass.mk_le_mk_iff.mp hk₀.2)
        have hreach_ind : ∀ {L : Set α}, IterAugReachable M N J.1 L →
            ∀ (hLM : M.Indep L) (hLN : N.Indep L) (hLfin : L.Finite),
              (⟦⟨L, hLM, hLN, hLfin⟩⟧ : SpanClass M N) ≤ ⟦K⟧ →
              y ∈ M.exchangeReachable N L x := by
          intro L hJL
          induction hJL with
          | refl =>
            intro _ _ _ _
            have hyP_mem : y ∈ P := hyP ▸ (Matroid.augmentingPathEnd_mem hP).1
            exact ⟨hyP ▸ (Matroid.augmentingPathEnd_mem hP).2.1,
              hxP ▸ reflTransGen_start_mem_of_isAugmentingPath hE J.indep_left.subset_ground hP
                hyP_mem⟩
          | @step K_mid _ hJL' Q hQ hLL' ih =>
            intro hL'M hL'N hL'fin hL'K
            subst hLL'
            have hLM := hJL'.indep_left hE J.indep_left
            have hLN := hJL'.indep_right hE J.indep_right
            have hLfin := hJL'.finite J.finite
            let Lbox : FinCommonIndep M N := ⟨K_mid, hLM, hLN, hLfin⟩
            let L'box : FinCommonIndep M N := ⟨symmDiff K_mid Q, hL'M, hL'N, hL'fin⟩
            have hL_le_K : (⟦Lbox⟧ : SpanClass M N) ≤ ⟦K⟧ :=
              (mk_le_of_iterAugReachable hE (iterAugReachable_single hQ)).trans hL'K
            have hL_D : (⟦Lbox⟧ : SpanClass M N) ∈ 𝒟 :=
              Maximal.isLowerSet_of_directedOn hD hL_le_K hk₀.1
            have hL_up : c₀ ≤ ⟦Lbox⟧ := hc.2.trans (mk_le_of_iterAugReachable hE hJL')
            have hdisj : Disjoint Q (M.exchangeReachable N K_mid x) := by
              rw [disjoint_left]
              intro u huQ huR
              let q := Matroid.augmentingPathEnd hQ
              have hxq : Relation.ReflTransGen (M.exchangeArc N K_mid) x q :=
                huR.2.trans (reflTransGen_mem_end_of_isAugmentingPath hE hLM.subset_ground hQ huQ)
              have hx_mem : x ∈ M.E \ N.closure K_mid :=
                ⟨hx.1, fun hxcl ↦ hx.2 (closure_right_subset_spanRightOfClasses hL_D hxcl)⟩
              have hq_mem : q ∈ M.E \ M.closure K_mid := (Matroid.augmentingPathEnd_mem hQ).2
              obtain ⟨R, hR, hxR, hqR⟩ :=
                exists_augPath_with_endpoints hE hLM hx_mem hq_mem hxq
              have hq_clL' : q ∈ M.closure (symmDiff K_mid Q) := by
                rw [hQ.closure_symmDiff_insert_end hE hLM]
                exact M.mem_closure_of_mem' (mem_insert q K_mid) hq_mem.1
              have hq_span : q ∈ spanLeftOfClasses M N 𝒟 :=
                closure_left_subset_spanLeftOfClasses hk₀.1
                  ((SpanClass.mk_le_mk_iff.mp hL'K).closure_left_subset hq_clL')
              let Rbox : FinCommonIndep M N :=
                ⟨symmDiff K_mid R, hR.indep_symmDiff_left hE hLM, hR.indep_symmDiff_right hE hLN,
                  (hLfin.union hR.finite).subset symmDiff_subset_union⟩
              have hstep_R : ClassAugXYStep M N (⟦Lbox⟧ : SpanClass M N) ⟦Rbox⟧ x q :=
                (classAugXYStep_mk_iff hE Lbox ⟦Rbox⟧ x q).mpr ⟨R, hR, hxR, hqR, rfl⟩
              exact hnoM ⟦Lbox⟧ (mem_augXMSet_iff.mpr ⟨hL_D, q, hq_span, ⟦Rbox⟧, hstep_R⟩) hL_up
            exact exchangeReachable_subset_of_disjoint_augPath hE hLM hLN hQ hdisj
              (ih hLM hLN hLfin hL_le_K)
        have hK'M := hJK'.indep_left hE J.indep_left
        have hK'N := hJK'.indep_right hE J.indep_right
        have hK'fin := hJK'.finite J.finite
        let K'box : FinCommonIndep M N := ⟨K', hK'M, hK'N, hK'fin⟩
        have hK'eq : (⟦K'box⟧ : SpanClass M N) = ⟦K⟧ := SpanClass.mk_eq_mk_iff.mpr hK'K
        have hyR : y ∈ M.exchangeReachable N K' x :=
          hreach_ind hJK' hK'M hK'N hK'fin (le_of_eq hK'eq)
        have hx_mem : x ∈ M.E \ N.closure K' :=
          ⟨hx.1, fun hxcl ↦ hx.2 (closure_right_subset_spanRightOfClasses hk₀.1
            (hK'K.closure_right_eq ▸ hxcl))⟩
        have hy_mem : y ∈ M.E \ M.closure K' :=
          ⟨hyR.1, fun hycl ↦ hy_notL (closure_left_subset_spanLeftOfClasses hk₀.1
            (hK'K.closure_left_eq ▸ hycl))⟩
        obtain ⟨R, hR, hxR, hyR_end⟩ :=
          exists_augPath_with_endpoints hE hK'M hx_mem hy_mem hyR.2
        let Rbox : FinCommonIndep M N :=
          ⟨symmDiff K' R, hR.indep_symmDiff_left hE hK'M, hR.indep_symmDiff_right hE hK'N,
            (hK'fin.union hR.finite).subset symmDiff_subset_union⟩
        refine mem_augXYSet_iff.mpr ⟨hk₀.1, ⟦Rbox⟧, ?_⟩
        rw [← hK'eq]
        exact (classAugXYStep_mk_iff hE K'box ⟦Rbox⟧ x y).mpr ⟨R, hR, hxR, hyR_end, rfl⟩
    refine augXYSet_not_cofinal hE hD hx y fun d hd ↦ ?_
    obtain ⟨e, heD, hde, hJe⟩ := hD.1 d hd ⟦J⟧ hc.1
    exact ⟨e, hup_sub ⟨heD, hJe⟩, hde⟩

end BlockingAugmentations

/-! ### 3. Reachability Monotonicity and `M`-Spanning -/

section ReachabilityMonotonicity

variable {α : Type*} {M N : Matroid α}

/-- Above a blocking class `c₀ ∈ 𝒟` for `x`, iterated augmenting-path reachability
`IterAugReachable M N I.1 J.1` preserves and increases the reachability cone
`M.exchangeReachable N I.1 x`, while keeping its intersection with `I.1` and `J.1` unchanged. -/
theorem exchangeReachable_subset_of_iterAugReachable (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) {x : α} (hx : x ∈ M.E \ spanRightOfClasses M N 𝒟)
    {c₀ : SpanClass M N} (hno : ∀ c ∈ upwardClasses 𝒟 c₀, ¬ ∃ c', ClassAugXStep M N c c' x)
    {I J : FinCommonIndep M N} (hI : (⟦I⟧ : SpanClass M N) ∈ upwardClasses 𝒟 c₀)
    (hJ : (⟦J⟧ : SpanClass M N) ∈ upwardClasses 𝒟 c₀) (hIJ : IterAugReachable M N I.1 J.1) :
    M.exchangeReachable N I.1 x ⊆ M.exchangeReachable N J.1 x ∧
      M.exchangeReachable N I.1 x ∩ I.1 = M.exchangeReachable N I.1 x ∩ J.1 := by
  suffices hgen : ∀ {L : Set α}, IterAugReachable M N I.1 L →
      ∀ (hLM : M.Indep L) (hLN : N.Indep L) (hLfin : L.Finite),
        (⟦⟨L, hLM, hLN, hLfin⟩⟧ : SpanClass M N) ∈ upwardClasses 𝒟 c₀ →
        M.exchangeReachable N I.1 x ⊆ M.exchangeReachable N L x ∧
          M.exchangeReachable N I.1 x ∩ I.1 = M.exchangeReachable N I.1 x ∩ L from
    hgen hIJ J.indep_left J.indep_right J.finite hJ
  intro L hIL
  induction hIL with
  | refl => intro _ _ _ _; exact ⟨Subset.rfl, rfl⟩
  | @step K _ hIK P hP hKL ih =>
    intro hLM hLN hLfin hL_up
    subst hKL
    have hKM := hIK.indep_left hE I.indep_left
    have hKN := hIK.indep_right hE I.indep_right
    have hKfin := hIK.finite I.finite
    let Kbox : FinCommonIndep M N := ⟨K, hKM, hKN, hKfin⟩
    let Lbox : FinCommonIndep M N := ⟨symmDiff K P, hLM, hLN, hLfin⟩
    have hK_up : (⟦Kbox⟧ : SpanClass M N) ∈ upwardClasses 𝒟 c₀ :=
      ⟨Maximal.isLowerSet_of_directedOn hD
        (mk_le_of_iterAugReachable hE (iterAugReachable_single hP)) hL_up.1,
        hI.2.trans (mk_le_of_iterAugReachable hE hIK)⟩
    obtain ⟨hsub_IK, hinter_IK⟩ := ih hKM hKN hKfin hK_up
    have hdisj : Disjoint P (M.exchangeReachable N K x) := by
      rw [disjoint_left]
      intro u huP huR
      have hx_mem : x ∈ M.E \ N.closure K :=
        ⟨hx.1, fun hxcl ↦ hx.2 (closure_right_subset_spanRightOfClasses hK_up.1 hxcl)⟩
      obtain ⟨Q, hQ, hxQ⟩ :=
        hP.exists_start_eq_of_reflTransGen_mem hE hKM.subset_ground hx_mem huP huR.2
      exact hno ⟦Kbox⟧ hK_up (exists_classAugXStep_of_isAugmentingPath hE hQ hxQ)
    refine ⟨hsub_IK.trans (exchangeReachable_subset_of_disjoint_augPath hE hKM hKN hP hdisj), ?_⟩
    rw [hinter_IK]
    ext z
    simp only [mem_inter_iff, Set.mem_symmDiff]
    exact ⟨fun ⟨hzR, hzK⟩ ↦
        ⟨hzR, Or.inl ⟨hzK, fun hzP ↦ hdisj.notMem_of_mem_left hzP (hsub_IK hzR)⟩⟩,
      fun ⟨hzR, h⟩ ↦ ⟨hzR, h.elim (fun h ↦ h.1) fun h ↦ absurd h.1
        (fun hzP ↦ hdisj.notMem_of_mem_left hzP (hsub_IK hzR))⟩⟩

/-- Above a blocking class `c₀ ∈ 𝒟` for `x`, `SpanClass.exchangeReachable hE · x` is monotone with
respect to `≤` on `upwardClasses 𝒟 c₀`. -/
theorem SpanClass.exchangeReachable_mono_of_le (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) {x : α} (hx : x ∈ M.E \ spanRightOfClasses M N 𝒟)
    {c₀ c₁ c₂ : SpanClass M N} (hno : ∀ c ∈ upwardClasses 𝒟 c₀, ¬ ∃ c', ClassAugXStep M N c c' x)
    (hc₁ : c₁ ∈ upwardClasses 𝒟 c₀) (hc₂ : c₂ ∈ upwardClasses 𝒟 c₀) (hle : c₁ ≤ c₂) :
    SpanClass.exchangeReachable hE c₁ x ⊆ SpanClass.exchangeReachable hE c₂ x := by
  revert hc₁ hc₂ hle
  refine Quotient.inductionOn₂ c₁ c₂ fun I J hc₁ hc₂ hle ↦ ?_
  obtain ⟨J', hIJ', hJ'J⟩ := exists_iterAugReachable_spanEquiv_of_spanLe hE I.indep_left
    I.indep_right I.finite J.indep_left J.indep_right J.finite (SpanClass.mk_le_mk_iff.mp hle)
  let J'box : FinCommonIndep M N :=
    ⟨J', hIJ'.indep_left hE I.indep_left, hIJ'.indep_right hE I.indep_right, hIJ'.finite I.finite⟩
  have hJ'eq : (⟦J'box⟧ : SpanClass M N) = ⟦J⟧ := SpanClass.mk_eq_mk_iff.mpr hJ'J
  have hsub := (exchangeReachable_subset_of_iterAugReachable hE hD hx hno hc₁ (hJ'eq ▸ hc₂) hIJ').1
  rw [SpanClass.exchangeReachable_mk, SpanClass.exchangeReachable_mk,
    ← exchangeReachable_eq_of_spanEquiv hE J'box.indep_left J'box.indep_right J'box.finite
      J.indep_left J.indep_right J.finite hJ'J]
  exact hsub

private lemma mem_exchangeReachable_of_le (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) {x : α} (hx : x ∈ M.E \ spanRightOfClasses M N 𝒟)
    {c₀ c₁ : SpanClass M N} (hno : ∀ c ∈ upwardClasses 𝒟 c₀, ¬ ∃ c', ClassAugXStep M N c c' x)
    (hc₁ : c₁ ∈ upwardClasses 𝒟 c₀) {y : α} (hy : y ∈ SpanClass.exchangeReachable hE c₁ x)
    {J : FinCommonIndep M N} (hJD : (⟦J⟧ : SpanClass M N) ∈ 𝒟) (hle : c₁ ≤ ⟦J⟧) :
    y ∈ M.exchangeReachable N J.1 x := by
  rw [← SpanClass.exchangeReachable_mk hE J x]
  exact SpanClass.exchangeReachable_mono_of_le hE hD hx hno hc₁
    (upwardClasses_subset_of_le 𝒟 hc₁.2 ⟨hJD, hle⟩) hle hy

/-- Above a blocking class `c₀ ∈ 𝒟` for `x`, the reachability cone `M.exchangeReachable N I.1 x` is
`M`-spanned by `I.1 ∩ M.exchangeReachable N I.1 x`. -/
theorem exchangeReachable_subset_closure_inter (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    {x : α} (hx : x ∈ M.E \ spanRightOfClasses M N 𝒟) {c₀ : SpanClass M N}
    (hno : ∀ c ∈ upwardClasses 𝒟 c₀, ¬ ∃ c', ClassAugXStep M N c c' x)
    {I : FinCommonIndep M N} (hI : (⟦I⟧ : SpanClass M N) ∈ upwardClasses 𝒟 c₀) :
    M.exchangeReachable N I.1 x ⊆ M.closure (I.1 ∩ M.exchangeReachable N I.1 x) := by
  intro y hyR
  by_cases hyI : y ∈ I.1
  · exact M.mem_closure_of_mem' ⟨hyI, hyR⟩ hyR.1
  · have hycl : y ∈ M.closure I.1 := by
      by_contra hnot
      have hx_mem : x ∈ M.E \ N.closure I.1 :=
        ⟨hx.1, fun hxcl ↦ hx.2 (closure_right_subset_spanRightOfClasses hI.1 hxcl)⟩
      obtain ⟨P, hP, hxP⟩ :=
        exists_isAugmentingPath_start_eq_of_reflTransGen hE I.indep_left.subset_ground
          hx_mem ⟨hyR.1, hnot⟩ hyR.2
      exact hno ⟦I⟧ hI (exists_classAugXStep_of_isAugmentingPath hE hP hxP)
    exact (fundCircuit_eq_of_forall_exchangeArc_mem I.indep_left
      (I.indep_left.inter_right _) ⟨hyR.1, hyI⟩ hycl fun z hyz ↦
      ⟨((exchangeArc_iff_of_notMem hyI).mp hyz).2.1,
        mem_exchangeReachable_of_exchangeArc hE I.indep_left.subset_ground hyR hyz⟩).1

end ReachabilityMonotonicity

/-! ### 4. Sets `W`, `S`, Negligibility of `M.E \ W`, and `M`-Spanning of `W` -/

section ReachableUnionAndNegligibility

variable {α : Type*} {M N : Matroid α}

/-- Choice-free union `W` of all reachability cones `SpanClass.exchangeReachable hE c x` over
`x ∈ M.E \ spanRightOfClasses M N 𝒟`, blocking classes `c₀ ∈ 𝒟` for `x`, and
`c ∈ upwardClasses 𝒟 c₀`. -/
def reachableUnionOfClasses (M N : Matroid α) (hE : M.E = N.E)
    (𝒟 : Set (SpanClass M N)) : Set α :=
  ⋃ (x ∈ M.E \ spanRightOfClasses M N 𝒟)
    (c₀ ∈ {c₀ ∈ 𝒟 | ∀ c ∈ upwardClasses 𝒟 c₀, ¬ ∃ c', ClassAugXStep M N c c' x})
    (c ∈ upwardClasses 𝒟 c₀),
    SpanClass.exchangeReachable hE c x

/-- Definitional expansion of `reachableUnionOfClasses`. -/
lemma reachableUnionOfClasses_def (M N : Matroid α) (hE : M.E = N.E)
    (𝒟 : Set (SpanClass M N)) :
    reachableUnionOfClasses M N hE 𝒟 =
      ⋃ (x ∈ M.E \ spanRightOfClasses M N 𝒟)
        (c₀ ∈ {c₀ ∈ 𝒟 | ∀ c ∈ upwardClasses 𝒟 c₀, ¬ ∃ c', ClassAugXStep M N c c' x})
        (c ∈ upwardClasses 𝒟 c₀),
        SpanClass.exchangeReachable hE c x := rfl

/-- Membership characterization for `reachableUnionOfClasses`. -/
@[simp, grind =]
lemma mem_reachableUnionOfClasses_iff (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)} {y : α} :
    y ∈ reachableUnionOfClasses M N hE 𝒟 ↔
      ∃ x ∈ M.E \ spanRightOfClasses M N 𝒟,
        ∃ c₀ ∈ 𝒟, (∀ c ∈ upwardClasses 𝒟 c₀, ¬ ∃ c', ClassAugXStep M N c c' x) ∧
          ∃ c ∈ upwardClasses 𝒟 c₀, y ∈ SpanClass.exchangeReachable hE c x := by
  simp only [reachableUnionOfClasses, mem_iUnion, mem_sep_iff, exists_prop]
  exact ⟨fun ⟨x, hx, c₀, ⟨hc₀, hno⟩, c, hc, hy⟩ ↦ ⟨x, hx, c₀, hc₀, hno, c, hc, hy⟩,
    fun ⟨x, hx, c₀, hc₀, hno, c, hc, hy⟩ ↦ ⟨x, hx, c₀, ⟨hc₀, hno⟩, c, hc, hy⟩⟩

/-- Every `reachableUnionOfClasses M N hE 𝒟` is contained in `M.E`. -/
lemma reachableUnionOfClasses_subset_ground (hE : M.E = N.E) (𝒟 : Set (SpanClass M N)) :
    reachableUnionOfClasses M N hE 𝒟 ⊆ M.E := fun _ hy ↦ by
  obtain ⟨x, -, _, -, -, c, -, hyR⟩ := (mem_reachableUnionOfClasses_iff hE).mp hy
  exact SpanClass.exchangeReachable_subset_ground hE c x hyR

/-- The stable-redaction candidate `S := W ∩ spanRightOfClasses M N 𝒟`. -/
def stableCoreOfClasses (M N : Matroid α) (hE : M.E = N.E)
    (𝒟 : Set (SpanClass M N)) : Set α :=
  reachableUnionOfClasses M N hE 𝒟 ∩ spanRightOfClasses M N 𝒟

/-- Definitional expansion of `stableCoreOfClasses`. -/
lemma stableCoreOfClasses_def (M N : Matroid α) (hE : M.E = N.E)
    (𝒟 : Set (SpanClass M N)) :
    stableCoreOfClasses M N hE 𝒟 =
      reachableUnionOfClasses M N hE 𝒟 ∩ spanRightOfClasses M N 𝒟 := rfl

/-- Membership characterization for `stableCoreOfClasses`. -/
@[simp, grind =]
lemma mem_stableCoreOfClasses_iff (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)} {y : α} :
    y ∈ stableCoreOfClasses M N hE 𝒟 ↔
      y ∈ reachableUnionOfClasses M N hE 𝒟 ∧ y ∈ spanRightOfClasses M N 𝒟 := Iff.rfl

/-- `stableCoreOfClasses M N hE 𝒟` is contained in `reachableUnionOfClasses M N hE 𝒟`. -/
lemma stableCoreOfClasses_subset_reachableUnion (hE : M.E = N.E) (𝒟 : Set (SpanClass M N)) :
    stableCoreOfClasses M N hE 𝒟 ⊆ reachableUnionOfClasses M N hE 𝒟 := inter_subset_left

/-- `stableCoreOfClasses M N hE 𝒟` is contained in `M.E`. -/
lemma stableCoreOfClasses_subset_ground (hE : M.E = N.E) (𝒟 : Set (SpanClass M N)) :
    stableCoreOfClasses M N hE 𝒟 ⊆ M.E :=
  (stableCoreOfClasses_subset_reachableUnion hE 𝒟).trans
    (reachableUnionOfClasses_subset_ground hE 𝒟)

/-- Every element of `M.E \ spanRightOfClasses M N 𝒟` belongs to
`reachableUnionOfClasses M N hE 𝒟`. -/
theorem sdiff_spanRight_subset_reachableUnion (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) :
    M.E \ spanRightOfClasses M N 𝒟 ⊆ reachableUnionOfClasses M N hE 𝒟 := by
  intro x hx
  obtain ⟨c₀, hc₀, hno⟩ := exists_class_no_augXStep hE hD hx
  exact (mem_reachableUnionOfClasses_iff hE).mpr
    ⟨x, hx, c₀, hc₀, hno, c₀, mem_upwardClasses_self hc₀,
      mem_spanClass_exchangeReachable_self hE c₀ hx.1⟩

/-- For every `y ∈ W`, there exist `x_y ∈ M.E \ spanRightOfClasses M N 𝒟`, a blocking class
`c₀_y ∈ 𝒟`, and `c_y ∈ upwardClasses 𝒟 c₀_y` with `y ∈ SpanClass.exchangeReachable hE c_y x_y`,
and for any `⟦J⟧ ∈ upwardClasses 𝒟 c_y`, `M.exchangeReachable N J.1 y ⊆ W`. -/
theorem exchangeReachable_subset_reachableUnion (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) {y : α}
    (hy : y ∈ reachableUnionOfClasses M N hE 𝒟) :
    ∃ x_y ∈ M.E \ spanRightOfClasses M N 𝒟,
      ∃ c₀_y ∈ 𝒟, (∀ c ∈ upwardClasses 𝒟 c₀_y, ¬ ∃ c', ClassAugXStep M N c c' x_y) ∧
        ∃ c_y ∈ upwardClasses 𝒟 c₀_y, y ∈ SpanClass.exchangeReachable hE c_y x_y ∧
          ∀ J : FinCommonIndep M N, (⟦J⟧ : SpanClass M N) ∈ upwardClasses 𝒟 c_y →
            M.exchangeReachable N J.1 y ⊆ reachableUnionOfClasses M N hE 𝒟 := by
  obtain ⟨x_y, hx_y, c₀_y, hc₀_y, hno_y, c_y, hc_y, hyR⟩ :=
    (mem_reachableUnionOfClasses_iff hE).mp hy
  refine ⟨x_y, hx_y, c₀_y, hc₀_y, hno_y, c_y, hc_y, hyR, fun J hJ ↦ ?_⟩
  have hy_J := mem_exchangeReachable_of_le hE hD hx_y hno_y hc_y hyR hJ.1 hJ.2
  intro z hz
  refine (mem_reachableUnionOfClasses_iff hE).mpr
    ⟨x_y, hx_y, c₀_y, hc₀_y, hno_y, ⟦J⟧, upwardClasses_subset_of_le 𝒟 hc_y.2 hJ, ?_⟩
  rw [SpanClass.exchangeReachable_mk]
  exact ⟨hz.1, hy_J.2.trans hz.2⟩

/-- Specialized form of `exchangeReachable_subset_reachableUnion` for `y ∈ S`. -/
theorem exchangeReachable_subset_reachableUnion_of_mem_stableCore (hE : M.E = N.E)
    {𝒟 : Set (SpanClass M N)} (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) {y : α}
    (hy : y ∈ stableCoreOfClasses M N hE 𝒟) :
    ∃ x_y ∈ M.E \ spanRightOfClasses M N 𝒟,
      ∃ c₀_y ∈ 𝒟, (∀ c ∈ upwardClasses 𝒟 c₀_y, ¬ ∃ c', ClassAugXStep M N c c' x_y) ∧
        ∃ c_y ∈ upwardClasses 𝒟 c₀_y, y ∈ SpanClass.exchangeReachable hE c_y x_y ∧
          ∀ J : FinCommonIndep M N, (⟦J⟧ : SpanClass M N) ∈ upwardClasses 𝒟 c_y →
            M.exchangeReachable N J.1 y ⊆ reachableUnionOfClasses M N hE 𝒟 :=
  exchangeReachable_subset_reachableUnion hE hD hy.1

private lemma indep_contract_of_subset_closure {M : Matroid α} {K I' J : Set α}
    (hK : M.Indep K) (hJM : (M ／ K).Indep J) (hsub : I' ⊆ M.closure K) :
    (M ／ I').Indep J := by
  obtain ⟨hdisj, hMJK⟩ := hK.contract_indep_iff.1 hJM
  have hdisj_cl : Disjoint J (M.closure K) := disjoint_left.mpr fun e heJ hecl ↦
    ((hK.insert_indep_iff_of_notMem (hdisj.notMem_of_mem_left heJ)).1
      (hMJK.subset (insert_subset (Or.inl heJ) subset_union_right))).2 hecl
  have hdel : ((M ／ K) ＼ (M.closure K \ K)).Indep J :=
    delete_indep_iff.mpr ⟨hJM, hdisj_cl.mono_right sdiff_subset⟩
  rw [← M.contract_closure_eq_contract_delete K,
    show M ／ M.closure K = (M ／ I') ／ (M.closure K \ I') by
      rw [contract_contract, union_sdiff_cancel hsub]] at hdel
  exact hdel.of_contract

/-- The complement `G := M.E \ W` is `(M, N)`-negligible. -/
theorem isNegligible_sdiff_reachableUnion (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) :
    IsNegligible M N (M.E \ reachableUnionOfClasses M N hE 𝒟) := by
  classical
  let W := reachableUnionOfClasses M N hE 𝒟
  refine isNegligible_iff_no_loops.mpr ⟨sdiff_subset, fun X hXG hXfin _ Y hYM hYfin _ ↦ ?_⟩
  have hYW : Y ⊆ W := fun y hy ↦ by_contra fun hyW ↦ (hYM hy).2 ⟨(hYM hy).1, hyW⟩
  have hX_span : X ⊆ spanRightOfClasses M N 𝒟 := fun x hx ↦ by_contra fun hxR ↦
    (hXG hx).2 (sdiff_spanRight_subset_reachableUnion hE hD ⟨(hXG hx).1, hxR⟩)
  choose cx hcx_mem hcx_cl using fun x : ↑X ↦ mem_spanRightOfClasses_iff.mp (hX_span x.2)
  choose x_y hx_y c₀_y hc₀_y hno_y c_y hc_y hyR hreach_y using
    fun y : ↑Y ↦ exchangeReachable_subset_reachableUnion hE hD (hYW y.2)
  have hSX_fin : (range cx).Finite := have := hXfin.to_subtype; finite_range cx
  have hSY_fin : (range c_y).Finite := have := hYfin.to_subtype; finite_range c_y
  obtain ⟨u, huD, hupper⟩ := directedOn_exists_upper_of_finite
    (Maximal.nonempty_of_directedOn hD) hD.1 (hSX_fin.union hSY_fin)
    (union_subset (by rintro _ ⟨x, rfl⟩; exact hcx_mem x) (by rintro _ ⟨y, rfl⟩; exact (hc_y y).1))
  induction u using Quotient.ind with
  | _ J =>
    have hX_cl : X ⊆ N.closure J.1 := fun x hxX ↦
      SpanClass.closureRight_mono (hupper _ (Or.inl ⟨⟨x, hxX⟩, rfl⟩)) (hcx_cl ⟨x, hxX⟩)
    have hY_cl : Y ⊆ M.closure J.1 := fun y hyY ↦ by
      let y' : ↑Y := ⟨y, hyY⟩
      have hcy_le : c_y y' ≤ ⟦J⟧ := hupper _ (Or.inr ⟨y', rfl⟩)
      have hJ_up : (⟦J⟧ : SpanClass M N) ∈ upwardClasses 𝒟 (c₀_y y') :=
        upwardClasses_subset_of_le 𝒟 (hc_y y').2 ⟨huD, hcy_le⟩
      exact M.closure_subset_closure inter_subset_left
        (exchangeReachable_subset_closure_inter hE (hx_y y') (hno_y y') hJ_up
          (mem_exchangeReachable_of_le hE hD (hx_y y') (hno_y y') (hc_y y') (hyR y') huD hcy_le))
    let J_X : Set α := (J.1 ∩ X) ∪ ⋃ x ∈ X \ J.1, (N.fundCircuit x J.1 \ {x})
    let J_Y : Set α := (J.1 ∩ Y) ∪ ⋃ y ∈ Y \ J.1, (M.fundCircuit y J.1 \ {y})
    have hJX_sub : J_X ⊆ J.1 := union_subset inter_subset_left <| iUnion₂_subset fun x _ ↦
      fun z ⟨hzC, hzx⟩ ↦ (N.fundCircuit_subset_insert x J.1 hzC).resolve_left hzx
    have hJY_sub : J_Y ⊆ J.1 := union_subset inter_subset_left <| iUnion₂_subset fun y _ ↦
      fun z ⟨hzC, hzy⟩ ↦ (M.fundCircuit_subset_insert y J.1 hzC).resolve_left hzy
    have hX_JX : X ⊆ N.closure J_X := fun x hxX ↦ by
      by_cases hxJ : x ∈ J.1
      · exact N.mem_closure_of_mem' (Or.inl ⟨hxJ, hxX⟩) (hE ▸ (hXG hxX).1)
      · have hC := J.indep_right.fundCircuit_isCircuit (hX_cl hxX) hxJ
        have hsub : N.fundCircuit x J.1 \ {x} ⊆ J_X := fun z hz ↦
          mem_union_right _ (mem_iUnion₂.mpr ⟨x, ⟨hxX, hxJ⟩, hz⟩)
        exact N.closure_subset_closure hsub
          (hC.mem_closure_sdiff_singleton_of_mem (N.mem_fundCircuit x J.1))
    have hY_JY : Y ⊆ M.closure J_Y := fun y hyY ↦ by
      by_cases hyJ : y ∈ J.1
      · exact M.mem_closure_of_mem' (Or.inl ⟨hyJ, hyY⟩)
          (reachableUnionOfClasses_subset_ground hE 𝒟 (hYW hyY))
      · have hC := J.indep_left.fundCircuit_isCircuit (hY_cl hyY) hyJ
        have hsub : M.fundCircuit y J.1 \ {y} ⊆ J_Y := fun z hz ↦
          mem_union_right _ (mem_iUnion₂.mpr ⟨y, ⟨hyY, hyJ⟩, hz⟩)
        exact M.closure_subset_closure hsub
          (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit y J.1))
    have hdisj : Disjoint J_X J_Y := by
      rw [disjoint_left]
      intro u huX huY
      have hu_to_X : ∃ x ∈ X, Relation.ReflTransGen (M.exchangeArc N J.1) u x := by
        rcases huX with ⟨-, hxX⟩ | huX
        · exact ⟨u, hxX, .refl⟩
        · obtain ⟨x, ⟨hxX, hxJ⟩, huC, hux⟩ := mem_iUnion₂.mp huX
          have huJ : u ∈ J.1 := (N.fundCircuit_subset_insert x J.1 huC).resolve_left hux
          exact ⟨x, hxX, Relation.ReflTransGen.single
            ((exchangeArc_iff_of_mem huJ).mpr ⟨⟨hE ▸ (hXG hxX).1, hxJ⟩, hX_cl hxX, huC⟩)⟩
      have hY_to_u : ∃ y ∈ Y, Relation.ReflTransGen (M.exchangeArc N J.1) y u := by
        rcases huY with ⟨-, hyY⟩ | huY
        · exact ⟨u, hyY, .refl⟩
        · obtain ⟨y, ⟨hyY, hyJ⟩, huC, huy⟩ := mem_iUnion₂.mp huY
          exact ⟨y, hyY, Relation.ReflTransGen.single ((exchangeArc_iff_of_notMem hyJ).mpr
            ⟨⟨reachableUnionOfClasses_subset_ground hE 𝒟 (hYW hyY), hyJ⟩,
              (M.fundCircuit_subset_insert y J.1 huC).resolve_left huy, hY_cl hyY, huC⟩)⟩
      obtain ⟨x, hxX, hux⟩ := hu_to_X
      obtain ⟨y, hyY, hyu⟩ := hY_to_u
      exact (hXG hxX).2 (hreach_y ⟨y, hyY⟩ J ⟨huD, hupper _ (Or.inr ⟨⟨y, hyY⟩, rfl⟩)⟩
        ⟨(hXG hxX).1, hyu.trans hux⟩)
    have hJY_ind : M.Indep J_Y := J.indep_left.subset hJY_sub
    have hJX_con : (M ／ J_Y).Indep J_X :=
      hJY_ind.contract_indep_iff.mpr ⟨hdisj, J.indep_left.subset (union_subset hJX_sub hJY_sub)⟩
    exact ⟨J_X, indep_contract_of_subset_closure hJY_ind hJX_con hY_JY, hX_JX⟩

/-- The set `S := W ∩ spanRightOfClasses M N 𝒟` `M`-spans `W`. -/
theorem reachableUnion_subset_closure_stableCore (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)}
    (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟) :
    reachableUnionOfClasses M N hE 𝒟 ⊆ M.closure (stableCoreOfClasses M N hE 𝒟) := by
  let W := reachableUnionOfClasses M N hE 𝒟
  let S := stableCoreOfClasses M N hE 𝒟
  intro x hxW
  by_cases hxR : x ∈ spanRightOfClasses M N 𝒟
  · exact M.mem_closure_of_mem' ⟨hxW, hxR⟩ (reachableUnionOfClasses_subset_ground hE 𝒟 hxW)
  · have hx_diff : x ∈ M.E \ spanRightOfClasses M N 𝒟 :=
      ⟨reachableUnionOfClasses_subset_ground hE 𝒟 hxW, hxR⟩
    obtain ⟨c₀, hc₀, hno⟩ := exists_class_no_augXStep hE hD hx_diff
    induction c₀ using Quotient.ind with
    | _ I =>
      by_cases hxloop : M.IsLoop x
      · exact hxloop.mem_closure S
      · have hxI : x ∉ I.1 := fun hxI ↦ hxR (closure_right_subset_spanRightOfClasses hc₀
          (N.subset_closure I.1 I.indep_right.subset_ground hxI))
        have hxcl : x ∈ M.closure I.1 := by
          by_contra hnot
          have hxN : x ∈ M.E \ N.closure I.1 :=
            ⟨hx_diff.1, fun hxcl ↦ hxR (closure_right_subset_spanRightOfClasses hc₀ hxcl)⟩
          obtain ⟨P, hP, hxP⟩ := exists_isAugmentingPath_start_eq_of_reflTransGen hE
            I.indep_left.subset_ground hxN ⟨hx_diff.1, hnot⟩ .refl
          exact hno ⟦I⟧ (mem_upwardClasses_self hc₀)
            (exists_classAugXStep_of_isAugmentingPath hE hP hxP)
        have hC := I.indep_left.fundCircuit_isCircuit hxcl hxI
        have hsub : M.fundCircuit x I.1 \ {x} ⊆ S := by
          intro z ⟨hzC, hzx⟩
          have hzI : z ∈ I.1 := (M.fundCircuit_subset_insert x I.1 hzC).resolve_left hzx
          have harc : M.exchangeArc N I.1 x z :=
            (exchangeArc_iff_of_notMem hxI).mpr ⟨⟨hx_diff.1, hxI⟩, hzI, hxcl, hzC⟩
          have hzW : z ∈ W := (mem_reachableUnionOfClasses_iff hE).mpr
            ⟨x, hx_diff, ⟦I⟧, hc₀, hno, ⟦I⟧, mem_upwardClasses_self hc₀,
              ⟨I.indep_left.subset_ground hzI, Relation.ReflTransGen.single harc⟩⟩
          exact ⟨hzW, closure_right_subset_spanRightOfClasses hc₀
            (N.subset_closure I.1 I.indep_right.subset_ground hzI)⟩
        exact M.closure_subset_closure hsub
          (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x I.1))

end ReachableUnionAndNegligibility

/-! ### 5. The Stable Redaction Lemma -/

section StableRedaction

variable {α : Type*}

private lemma exists_subset_of_finite_iUnion_ge {I_seq : ℕ → Set α} {F : Set α}
    (hFfin : F.Finite) (hF : ∀ u ∈ F, ∃ m, ∀ n ≥ m, u ∈ I_seq n) :
    ∃ m, ∀ n ≥ m, F ⊆ I_seq n := by
  induction F, hFfin using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ _ ↦ empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨m₁, hm₁⟩ := hF a (mem_insert a s)
    obtain ⟨m₂, hm₂⟩ := ih fun u hu ↦ hF u (mem_insert_of_mem a hu)
    exact ⟨max m₁ m₂, fun n hn z hz ↦ (mem_insert_iff.mp hz).elim
      (· ▸ hm₁ n ((le_max_left m₁ m₂).trans hn))
      (fun hzs ↦ hm₂ n ((le_max_right m₁ m₂).trans hn) hzs)⟩

private lemma exists_minimal_finite_sdiff_indep {N : Matroid α} (I D : Set α)
    (hDfin : D.Finite) (hnot : ¬ N.Indep (I ∪ D)) :
    ∃ J₁ ⊆ D, J₁.Finite ∧ ¬ N.Indep (I ∪ J₁) ∧ ∀ z ∈ J₁, N.Indep (I ∪ (J₁ \ {z})) := by
  classical
  let D_fin : Finset α := hDfin.toFinset
  let 𝒜 : Finset (Finset α) := D_fin.powerset.filter fun s ↦ ¬ N.Indep (I ∪ (s : Set α))
  have hD_mem : D_fin ∈ 𝒜 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, by
    simpa [D_fin] using hnot⟩
  obtain ⟨J₁_fin, hJ₁_mem, hJ₁_min⟩ := 𝒜.exists_min_image Finset.card ⟨D_fin, hD_mem⟩
  obtain ⟨hJ₁_pow, hJ₁_not⟩ := Finset.mem_filter.mp hJ₁_mem
  have hJ₁_sub : (J₁_fin : Set α) ⊆ D := fun u hu ↦
    hDfin.mem_toFinset.mp (Finset.mem_powerset.mp hJ₁_pow hu)
  refine ⟨(J₁_fin : Set α), hJ₁_sub, J₁_fin.finite_toSet, hJ₁_not, fun z hz ↦ ?_⟩
  have h_erase_pow : J₁_fin.erase z ∈ D_fin.powerset :=
    Finset.mem_powerset.mpr ((Finset.erase_subset z J₁_fin).trans (Finset.mem_powerset.mp hJ₁_pow))
  have h_not_mem : J₁_fin.erase z ∉ 𝒜 := fun hmem ↦
    Nat.not_lt_of_ge (hJ₁_min _ hmem) (Finset.card_erase_lt_of_mem (Finset.mem_coe.mp hz))
  rw [Finset.mem_filter, not_and, not_not] at h_not_mem
  simpa [Finset.coe_erase] using h_not_mem h_erase_pow

private lemma exists_redaction_seq {M N : Matroid α} (hE : M.E = N.E)
    {𝒟 : Set (SpanClass M N)} (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟)
    {S : Set α} (hS_eq : S = spanRightOfClasses M N 𝒟)
    (c_y : ↑S → SpanClass M N) (hc_mem_D : ∀ y : ↑S, c_y y ∈ 𝒟)
    (J₀ : FinCommonIndep M N) (hJ₀ : (⟦J₀⟧ : SpanClass M N) ∈ 𝒟) :
    ∃ I_seq : ℕ → FinCommonIndep M N,
      I_seq 0 = J₀ ∧
        (∀ n, (⟦I_seq n⟧ : SpanClass M N) ∈ 𝒟) ∧
        (∀ n, IterAugReachable M N (I_seq n).1 (I_seq (n + 1)).1) ∧
        (∀ n, ∀ y ∈ (I_seq n).1, ∃ hyS : y ∈ S, c_y ⟨y, hyS⟩ ≤ ⟦I_seq (n + 1)⟧) := by
  classical
  let State := {I : FinCommonIndep M N // (⟦I⟧ : SpanClass M N) ∈ 𝒟}
  have hnext : ∀ s : State,
      ∃ t : State, IterAugReachable M N s.1.1 t.1.1 ∧
        ∀ y ∈ s.1.1, ∃ hyS : y ∈ S, c_y ⟨y, hyS⟩ ≤ ⟦t.1⟧ := by
    intro ⟨I₀, hI₀⟩
    have hI₀S : I₀.1 ⊆ S := by
      rw [hS_eq]
      exact (N.subset_closure I₀.1 I₀.indep_right.subset_ground).trans
        (closure_right_subset_spanRightOfClasses hI₀)
    let C_I : Set (SpanClass M N) := insert (⟦I₀⟧ : SpanClass M N)
      (range (fun y : ↑I₀.1 ↦ c_y ⟨y.1, hI₀S y.2⟩))
    have hCI_fin : C_I.Finite :=
      have := I₀.finite.to_subtype
      (finite_range _).insert _
    have hCI_sub : C_I ⊆ 𝒟 := by
      rintro c (rfl | ⟨y, rfl⟩)
      · exact hI₀
      · exact hc_mem_D ⟨y.1, hI₀S y.2⟩
    obtain ⟨U, hUD, hU_upper⟩ := directedOn_exists_upper_of_finite
      (Maximal.nonempty_of_directedOn hD) hD.1 hCI_fin hCI_sub
    induction U using Quotient.ind with
    | _ Urep =>
      have hIU : SpanLe M N I₀.1 Urep.1 :=
        SpanClass.mk_le_mk_iff.mp (hU_upper ⟦I₀⟧ (mem_insert _ _))
      obtain ⟨I₁, hI₁_reach, hI₁_eq⟩ := exists_iterAugReachable_spanEquiv_of_spanLe hE
        I₀.indep_left I₀.indep_right I₀.finite Urep.indep_left Urep.indep_right Urep.finite hIU
      let I₁box : FinCommonIndep M N := ⟨I₁, hI₁_reach.indep_left hE I₀.indep_left,
        hI₁_reach.indep_right hE I₀.indep_right, hI₁_reach.finite I₀.finite⟩
      have hI₁_U : (⟦I₁box⟧ : SpanClass M N) = ⟦Urep⟧ := SpanClass.mk_eq_mk_iff.mpr hI₁_eq
      refine ⟨⟨I₁box, hI₁_U ▸ hUD⟩, hI₁_reach, fun y hyI₀ ↦ ⟨hI₀S hyI₀, ?_⟩⟩
      rw [hI₁_U]
      exact hU_upper _ (mem_insert_of_mem _ ⟨⟨y, hyI₀⟩, rfl⟩)
  let seq : ℕ → State := Nat.rec ⟨J₀, hJ₀⟩ fun _ s ↦ (hnext s).choose
  exact ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (seq n).2, fun n ↦ (hnext (seq n)).choose_spec.1,
    fun n ↦ (hnext (seq n)).choose_spec.2⟩

private lemma redaction_limit_isStable {M N : Matroid α} [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) {𝒟 : Set (SpanClass M N)} (hD : Maximal (DirectedOn (· ≤ ·)) 𝒟)
    {S : Set α} (hS_M : S ⊆ M.E) (hS_eq : S = spanRightOfClasses M N 𝒟)
    (x_y : ↑S → α) (hx_y : ∀ y, x_y y ∈ M.E \ spanRightOfClasses M N 𝒟)
    (c₀_y : ↑S → SpanClass M N)
    (hno_y : ∀ y, ∀ c ∈ upwardClasses 𝒟 (c₀_y y), ¬ ∃ c', ClassAugXStep M N c c' (x_y y))
    (c_y : ↑S → SpanClass M N) (hc_y : ∀ y, c_y y ∈ upwardClasses 𝒟 (c₀_y y))
    (hyR : ∀ y, y.1 ∈ SpanClass.exchangeReachable hE (c_y y) (x_y y))
    (J_y : ↑S → FinCommonIndep M N) (hJ_y : ∀ y, (⟦J_y y⟧ : SpanClass M N) = c_y y)
    (I_seq : ℕ → FinCommonIndep M N) (hI_D : ∀ n, (⟦I_seq n⟧ : SpanClass M N) ∈ 𝒟)
    (hI_reach_le : ∀ {m n}, m ≤ n → IterAugReachable M N (I_seq m).1 (I_seq n).1)
    (hI_step_c : ∀ n, ∀ y ∈ (I_seq n).1, ∃ hyS : y ∈ S, c_y ⟨y, hyS⟩ ≤ ⟦I_seq (n + 1)⟧)
    (I : Set α) (hmem_I_iff : ∀ u, u ∈ I ↔ ∃ m, ∀ n ≥ m, u ∈ (I_seq n).1)
    (hI_M : M.Indep I) (hI_N : N.Indep I) (hI_S : I ⊆ S)
    (hUnion_cl : (⋃ n, (I_seq n).1) ⊆ M.closure I) :
    IsStable (M ↾ S) (N ↾ S) I := by
  classical
  have hS_N : S ⊆ N.E := hE ▸ hS_M
  by_contra hnot_stab
  rw [isStable_iff_union, and_iff_right ⟨hI_M, hI_S⟩, and_iff_right ⟨hI_N, hI_S⟩] at hnot_stab
  push Not at hnot_stab
  obtain ⟨J₀, hdisj₀, hMIJ₀_res, hNJ₀_res, hnot_NIJ₀_res⟩ := hnot_stab
  have hMIJ₀ : M.Indep (I ∪ J₀) := (restrict_indep_iff.mp hMIJ₀_res).1
  have hIJ₀_S : I ∪ J₀ ⊆ S := (restrict_indep_iff.mp hMIJ₀_res).2
  have hNJ₀ : N.Indep J₀ := (restrict_indep_iff.mp hNJ₀_res).1
  have hnot_NIJ₀ : ¬ N.Indep (I ∪ J₀) := fun hN ↦ hnot_NIJ₀_res ⟨hN, hIJ₀_S⟩
  obtain ⟨C, hC_sub, hC⟩ :=
    ((not_indep_iff (hIJ₀_S.trans hS_N)).mp hnot_NIJ₀).exists_isCircuit_subset
  have hnot_NID : ¬ N.Indep (I ∪ (C \ I)) := fun hN ↦ hC.not_indep (hN.subset fun z hz ↦
    (em (z ∈ I)).elim Or.inl fun hzI ↦ Or.inr ⟨hz, hzI⟩)
  obtain ⟨J₁, hJ₁_sub, -, hnot_NIJ₁, hJ₁_min⟩ :=
    exists_minimal_finite_sdiff_indep I (C \ I) hC.finite.sdiff hnot_NID
  have hJ₁_J₀ : J₁ ⊆ J₀ := hJ₁_sub.trans fun z ⟨hzC, hzI⟩ ↦ (hC_sub hzC).resolve_left hzI
  have hJ₁_S : J₁ ⊆ S := hJ₁_J₀.trans (subset_union_right.trans hIJ₀_S)
  have hdisj₁ : Disjoint I J₁ := hdisj₀.mono_right hJ₁_J₀
  have hMIJ₁ : M.Indep (I ∪ J₁) := hMIJ₀.subset (union_subset_union_right I hJ₁_J₀)
  have hNJ₁ : N.Indep J₁ := hNJ₀.subset hJ₁_J₀
  obtain ⟨C₀, hC₀_sub, hC₀⟩ := ((not_indep_iff ((union_subset hI_S hJ₁_S).trans hS_N)).mp
    hnot_NIJ₁).exists_isCircuit_subset
  have hJ₁_eq : C₀ \ I = J₁ := by
    refine Subset.antisymm (fun z ⟨hzC₀, hzI⟩ ↦ (hC₀_sub hzC₀).resolve_left hzI) fun z hzJ₁ ↦
      ⟨by_contra fun hzC₀ ↦ hC₀.not_indep ((hJ₁_min z hzJ₁).subset fun u huC₀ ↦
        (hC₀_sub huC₀).elim Or.inl fun huJ₁ ↦ Or.inr ⟨huJ₁, fun heq ↦ hzC₀ (heq ▸ huC₀)⟩),
      hdisj₁.notMem_of_mem_right hzJ₁⟩
  obtain ⟨z, hz_sdiff⟩ : (C₀ \ I).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦
    hC₀.not_indep (hI_N.subset (sdiff_eq_empty.mp hemp))
  have hzJ₁ : z ∈ J₁ := hJ₁_eq ▸ hz_sdiff
  have hzS : z ∈ S := hJ₁_S hzJ₁
  have hN_Cz : N.Indep (I ∪ (C₀ \ {z})) := (hJ₁_min z hzJ₁).subset fun u hu ↦
    hu.elim Or.inl fun ⟨huC₀, huz⟩ ↦ (hC₀_sub huC₀).elim Or.inl fun huJ₁ ↦ Or.inr ⟨huJ₁, huz⟩
  obtain ⟨y₀, hy₀I, hy₀C₀⟩ : (I ∩ C₀).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦
    hC₀.not_indep (hNJ₁.subset fun u huC₀ ↦ (hC₀_sub huC₀).elim
      (fun huI ↦ False.elim (eq_empty_iff_forall_notMem.mp hemp u ⟨huI, huC₀⟩)) id)
  have hIC₀_fin : (I ∩ C₀).Finite := hC₀.finite.inter_of_right I
  obtain ⟨m, hm⟩ := exists_subset_of_finite_iUnion_ge hIC₀_fin fun u hu ↦ (hmem_I_iff u).mp hu.1
  let m₀ := m + 1
  have hcy_m₀ : ∀ y ∈ I ∩ C₀, ∃ hyS : y ∈ S, c_y ⟨y, hyS⟩ ≤ ⟦I_seq m₀⟧ := fun y hy ↦
    hI_step_c m y (hm m le_rfl hy)
  have hFy_ex : ∀ y : ↑(I ∩ C₀),
      ∃ F : Set α, F ⊆ I ∧ F.Finite ∧ (J_y ⟨y.1, hI_S y.2.1⟩).1 ⊆ M.closure F := by
    intro y
    let y' : ↑S := ⟨y.1, hI_S y.2.1⟩
    have hJ_cl_m₀ : (J_y y').1 ⊆ M.closure (I_seq m₀).1 := by
      obtain ⟨hyS, hcle⟩ := hcy_m₀ y.1 y.2
      have hcle' : (⟦J_y y'⟧ : SpanClass M N) ≤ ⟦I_seq m₀⟧ := by simpa [hJ_y y'] using hcle
      exact Subset.trans (SpanClass.mk_le_mk_iff.mp hcle') inter_subset_left
    have hJ_cl_I : (J_y y').1 ⊆ M.closure I := hJ_cl_m₀.trans
      (closure_subset_closure_of_subset_closure
        ((subset_iUnion (fun n ↦ (I_seq n).1) m₀).trans hUnion_cl))
    obtain ⟨F, hFI, hFfin, -, hJ_F⟩ :=
      exists_subset_finite_closure_of_subset_closure (J_y y').finite hJ_cl_I
    exact ⟨F, hFI, hFfin, hJ_F⟩
  choose F_y hF_sub hF_fin hJ_F_cl using hFy_ex
  let U_fin : Set α := (I ∩ C₀) ∪ ⋃ y : ↑(I ∩ C₀), F_y y
  have hU_fin : U_fin.Finite :=
    have := hIC₀_fin.to_subtype
    hIC₀_fin.union (finite_iUnion fun y ↦ hF_fin y)
  obtain ⟨n₁, hn₁⟩ := exists_subset_of_finite_iUnion_ge hU_fin fun u hu ↦
    (hmem_I_iff u).mp (union_subset inter_subset_left (iUnion_subset fun y ↦ hF_sub y) hu)
  let n := max m₀ n₁
  have hm₀_n : m₀ ≤ n := le_max_left m₀ n₁
  have hU_In : U_fin ⊆ (I_seq n).1 := hn₁ n (le_max_right m₀ n₁)
  have hIC₀_In : I ∩ C₀ ⊆ (I_seq n).1 := subset_union_left.trans hU_In
  have hC₀_disj_In : Disjoint (C₀ \ I) (I_seq n).1 := disjoint_left.mpr fun u ⟨huC₀, huI⟩ huIn ↦
    ((hI_M.insert_indep_iff_of_notMem huI).mp
      (hMIJ₁.subset (insert_subset (Or.inr (hJ₁_eq ▸ ⟨huC₀, huI⟩)) subset_union_left))).2
      (hUnion_cl (mem_iUnion.mpr ⟨n, huIn⟩))
  have hM_In_C₀ : M.Indep ((I_seq n).1 ∪ (C₀ \ I)) := by
    have hM_con_I : (M ／ I).Indep (C₀ \ I) := hI_M.contract_indep_iff.mpr
      ⟨disjoint_sdiff_self_left, hMIJ₁.subset (union_subset
        (fun u ⟨huC₀, huI⟩ ↦ Or.inr (hJ₁_eq ▸ ⟨huC₀, huI⟩)) subset_union_left)⟩
    have hM_con_In : (M ／ (I_seq n).1).Indep (C₀ \ I) := indep_contract_of_subset_closure hI_M
      hM_con_I ((subset_iUnion (fun k ↦ (I_seq k).1) n).trans hUnion_cl)
    exact union_comm ((I_seq n).1) (C₀ \ I) ▸
      ((I_seq n).indep_left.contract_indep_iff.mp hM_con_In).2
  let K₀ : Set α := ((I_seq n).1 ∩ I) ∪ (C₀ \ {z})
  obtain ⟨K, hK_basis, hK₀_K⟩ := (hN_Cz.subset (union_subset_union_left _ inter_subset_right))
    |>.subset_isBasis_of_subset (union_subset_union_left _ inter_subset_left)
      (union_subset (I_seq n).indep_right.subset_ground (sdiff_subset.trans hC₀.subset_ground))
  have hK_N : N.Indep K := hK_basis.indep
  have hK_sub_InC₀ : K ⊆ (I_seq n).1 ∪ (C₀ \ I) := fun u huK ↦ by
    rcases hK_basis.subset huK with huIn | ⟨huC₀, -⟩
    · exact Or.inl huIn
    · exact (em (u ∈ I)).elim (fun huI ↦ Or.inl (hIC₀_In ⟨huI, huC₀⟩)) fun huI ↦ Or.inr ⟨huC₀, huI⟩
  have hK_M : M.Indep K := hM_In_C₀.subset hK_sub_InC₀
  have hK_fin : K.Finite := ((I_seq n).finite.union hC₀.finite).subset
    (hK_sub_InC₀.trans (union_subset_union_right _ sdiff_subset))
  let Kbox : FinCommonIndep M N := ⟨K, hK_M, hK_N, hK_fin⟩
  have hz_not_K : z ∉ K := fun h ↦ (hK_basis.subset h).elim
    (hC₀_disj_In.notMem_of_mem_left hz_sdiff) (·.2 rfl)
  have hz_not_clM : z ∉ M.closure K :=
    ((hK_M.insert_indep_iff_of_notMem hz_not_K).mp
      (hM_In_C₀.subset (insert_subset (Or.inr hz_sdiff) hK_sub_InC₀))).2
  have hC₀_sub_ins : C₀ ⊆ insert z K := fun u huC₀ ↦
    (eq_or_ne u z).elim (· ▸ mem_insert z K)
      fun huz ↦ mem_insert_of_mem z (hK₀_K (Or.inr ⟨huC₀, huz⟩))
  have hy₀_K : y₀ ∈ K := hK₀_K (Or.inl ⟨hIC₀_In ⟨hy₀I, hy₀C₀⟩, hy₀I⟩)
  have harc_y₀z : M.exchangeArc N K y₀ z := by
    refine (exchangeArc_iff_of_mem hy₀_K).mpr ⟨⟨hS_N hzS, hz_not_K⟩, ?_, ?_⟩
    · exact N.closure_subset_closure (fun _ hu ↦ hK₀_K (Or.inr hu))
        (hC₀.mem_closure_sdiff_singleton_of_mem hz_sdiff.1)
    · rw [← hC₀.eq_fundCircuit_of_subset hK_N hC₀_sub_ins]; exact hy₀C₀
  have hC₀_sdiff_S : C₀ \ I ⊆ S := hJ₁_eq ▸ hJ₁_S
  choose du hdu_mem hdu_cl using fun u : ↑(C₀ \ I) ↦
    mem_spanRightOfClasses_iff.mp (hS_eq ▸ hC₀_sdiff_S u.2)
  let S_K' : Set (SpanClass M N) := insert (⟦I_seq n⟧ : SpanClass M N)
    ((range du) ∪ range (fun u : ↑(C₀ \ I) ↦ c_y ⟨u.1, hC₀_sdiff_S u.2⟩))
  have hSK'_fin : S_K'.Finite :=
    ((@finite_range _ _ du hC₀.finite.sdiff.to_subtype).union
      (@finite_range _ _ (fun u : ↑(C₀ \ I) ↦ c_y ⟨u.1, hC₀_sdiff_S u.2⟩)
        hC₀.finite.sdiff.to_subtype)).insert _
  have hSK'_sub : S_K' ⊆ 𝒟 := by
    rintro c (rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact hI_D n
    · exact hdu_mem u
    · exact (hc_y ⟨u.1, hC₀_sdiff_S u.2⟩).1
  obtain ⟨K', hK'D, hK'_upper⟩ := directedOn_exists_upper_of_finite
    (Maximal.nonempty_of_directedOn hD) hD.1 hSK'_fin hSK'_sub
  have hK_D : (⟦Kbox⟧ : SpanClass M N) ∈ 𝒟 := by
    induction K' using Quotient.ind with
    | _ K'rep =>
      have hK_le_K' : (⟦Kbox⟧ : SpanClass M N) ≤ ⟦K'rep⟧ := by
        refine SpanClass.mk_le_mk_iff.mpr fun w hwK ↦ ?_
        rcases hK_sub_InC₀ hwK with hwIn | hwC₀
        · exact SpanClass.mk_le_mk_iff.mp (hK'_upper _ (mem_insert _ _)) hwIn
        · let w' : ↑(C₀ \ I) := ⟨w, hwC₀⟩
          let ws : ↑S := ⟨w, hC₀_sdiff_S hwC₀⟩
          have hwN : w ∈ N.closure K'rep.1 := SpanClass.closureRight_mono
            (hK'_upper _ (mem_insert_of_mem _ (Or.inl ⟨w', rfl⟩))) (hdu_cl w')
          have hcw_le : c_y ws ≤ ⟦K'rep⟧ :=
            hK'_upper _ (mem_insert_of_mem _ (Or.inr ⟨w', rfl⟩))
          have hK'_up : (⟦K'rep⟧ : SpanClass M N) ∈ upwardClasses 𝒟 (c₀_y ws) :=
            upwardClasses_subset_of_le 𝒟 (hc_y ws).2 ⟨hK'D, hcw_le⟩
          exact ⟨M.closure_subset_closure inter_subset_left
            (exchangeReachable_subset_closure_inter hE (hx_y ws) (hno_y ws) hK'_up
              (mem_exchangeReachable_of_le hE hD (hx_y ws) (hno_y ws) (hc_y ws)
                (hyR ws) hK'D hcw_le)), hwN⟩
      exact Maximal.isLowerSet_of_directedOn hD hK_le_K' hK'D
  let y₀' : ↑(I ∩ C₀) := ⟨y₀, hy₀I, hy₀C₀⟩
  let y₀s : ↑S := ⟨y₀, hI_S hy₀I⟩
  have hcy₀_le_K : c_y y₀s ≤ ⟦Kbox⟧ := by
    rw [← hJ_y y₀s]
    refine SpanClass.mk_le_mk_iff.mpr (subset_inter ?_ ?_)
    · have hF_sub_K : F_y y₀' ⊆ K := fun u hu ↦
        hK₀_K (Or.inl ⟨hU_In (Or.inr (mem_iUnion.mpr ⟨y₀', hu⟩)), hF_sub y₀' hu⟩)
      exact (hJ_F_cl y₀').trans (M.closure_subset_closure hF_sub_K)
    · have hJ_N_m₀ : (J_y y₀s).1 ⊆ N.closure (I_seq m₀).1 := by
        obtain ⟨hyS, hcle⟩ := hcy_m₀ y₀ ⟨hy₀I, hy₀C₀⟩
        have hcle' : (⟦J_y y₀s⟧ : SpanClass M N) ≤ ⟦I_seq m₀⟧ := by simpa [hJ_y y₀s] using hcle
        exact Subset.trans (SpanClass.mk_le_mk_iff.mp hcle') inter_subset_right
      exact (hJ_N_m₀.trans ((hI_reach_le hm₀_n).closure_right_mono hE (I_seq m₀).indep_right)).trans
        (closure_subset_closure_of_subset_closure (subset_union_left.trans hK_basis.subset_closure))
  have hK_up : (⟦Kbox⟧ : SpanClass M N) ∈ upwardClasses 𝒟 (c₀_y y₀s) :=
    upwardClasses_subset_of_le 𝒟 (hc_y y₀s).2 ⟨hK_D, hcy₀_le_K⟩
  have hy₀_R : y₀ ∈ M.exchangeReachable N K (x_y y₀s) :=
    mem_exchangeReachable_of_le hE hD (hx_y y₀s) (hno_y y₀s) (hc_y y₀s) (hyR y₀s) hK_D hcy₀_le_K
  have hz_R : z ∈ M.exchangeReachable N K (x_y y₀s) :=
    mem_exchangeReachable_of_exchangeArc hE hK_M.subset_ground hy₀_R harc_y₀z
  have hx_mem : x_y y₀s ∈ M.E \ N.closure K :=
    ⟨(hx_y y₀s).1, fun hxcl ↦ (hx_y y₀s).2 (closure_right_subset_spanRightOfClasses hK_D hxcl)⟩
  obtain ⟨P, hP, hxP⟩ := exists_isAugmentingPath_start_eq_of_reflTransGen hE
    hK_M.subset_ground hx_mem ⟨hS_M hzS, hz_not_clM⟩ hz_R.2
  exact hno_y y₀s ⟦Kbox⟧ hK_up (exists_classAugXStep_of_isAugmentingPath hE hP hxP)

/-- **The Stable Redaction Lemma**: if `(M, N)` are finitary matroids on a common ground set
`M.E = N.E` admitting no nonempty `(M, N)`-negligible set, then there exists an `M`-spanning set
`S` such that every `x ∈ S` is `M`-spanned by some `(M ↾ S, N ↾ S)`-stable set. -/
theorem exists_spanning_forall_mem_exists_isStable (M N : Matroid α) [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) (hnoneg : ∀ G, IsNegligible M N G → G = ∅) :
    ∃ S, M.Spanning S ∧ ∀ x ∈ S, ∃ I, IsStable (M ↾ S) (N ↾ S) I ∧ x ∈ M.closure I := by
  classical
  obtain ⟨𝒟, hD⟩ := exists_maximal_directedOn_spanClass M N
  let W := reachableUnionOfClasses M N hE 𝒟
  let S := stableCoreOfClasses M N hE 𝒟
  have hG_emp : M.E \ W = ∅ := hnoneg (M.E \ W) (isNegligible_sdiff_reachableUnion hE hD)
  have hW_eq : W = M.E :=
    Subset.antisymm (reachableUnionOfClasses_subset_ground hE 𝒟) (sdiff_eq_empty.mp hG_emp)
  have hS_eq : S = spanRightOfClasses M N 𝒟 := by
    change W ∩ spanRightOfClasses M N 𝒟 = spanRightOfClasses M N 𝒟
    rw [hW_eq, inter_eq_right]
    exact (spanRightOfClasses_subset_ground 𝒟).trans hE.symm.subset
  have hS_M : S ⊆ M.E := stableCoreOfClasses_subset_ground hE 𝒟
  have hS_span : M.Spanning S := (spanning_iff_ground_subset_closure hS_M).mpr
    (hW_eq ▸ reachableUnion_subset_closure_stableCore hE hD)
  refine ⟨S, hS_span, fun x hxS ↦ ?_⟩
  choose x_y hx_y c₀_y _ hno_y c_y hc_y hyR _ using
    fun y : ↑S ↦ exchangeReachable_subset_reachableUnion_of_mem_stableCore hE hD y.2
  choose J_y hJ_y using fun y : ↑S ↦ Quotient.exists_rep (c_y y)
  let x' : ↑S := ⟨x, hxS⟩
  obtain ⟨I_seq, hI_0, hI_D, hI_step, hI_step_c⟩ := exists_redaction_seq hE hD hS_eq c_y
    (fun y ↦ (hc_y y).1) (J_y x') (hJ_y x' ▸ (hc_y x').1)
  have hI_reach_le : ∀ {m n}, m ≤ n → IterAugReachable M N (I_seq m).1 (I_seq n).1 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact iterAugReachable_refl M N _
    | succ k _ ih => exact ih.trans (hI_step k)
  let I : Set α := ⋃ m, ⋂ n > m, (I_seq n).1
  have hmem_I_iff : ∀ u, u ∈ I ↔ ∃ m, ∀ n ≥ m, u ∈ (I_seq n).1 := fun u ↦
    ⟨fun hu ↦ let ⟨m, hm⟩ := mem_iUnion.mp hu; ⟨m + 1, fun n hn ↦ mem_iInter₂.mp hm n hn⟩,
     fun ⟨m, hm⟩ ↦ mem_iUnion.mpr ⟨m, mem_iInter₂.mpr fun n hn ↦ hm n (le_of_lt hn)⟩⟩
  have hI_M : M.Indep I := indep_of_forall_finite_subset_indep I fun F hFI hFfin ↦ by
    obtain ⟨m, hm⟩ := exists_subset_of_finite_iUnion_ge hFfin fun u hu ↦ (hmem_I_iff u).mp (hFI hu)
    exact (I_seq m).indep_left.subset (hm m le_rfl)
  have hI_N : N.Indep I := indep_of_forall_finite_subset_indep I fun F hFI hFfin ↦ by
    obtain ⟨m, hm⟩ := exists_subset_of_finite_iUnion_ge hFfin fun u hu ↦ (hmem_I_iff u).mp (hFI hu)
    exact (I_seq m).indep_right.subset (hm m le_rfl)
  have hI_S : I ⊆ S := fun u hu ↦ by
    obtain ⟨m, hm⟩ := (hmem_I_iff u).mp hu
    rw [hS_eq]
    exact closure_right_subset_spanRightOfClasses (hI_D m)
      (N.subset_closure _ (I_seq m).indep_right.subset_ground (hm m le_rfl))
  have hUnion_cl : (⋃ n, (I_seq n).1) ⊆ M.closure I := fun u hu ↦ by
    obtain ⟨n, hun⟩ := mem_iUnion.mp hu
    obtain ⟨hyS, hcy_le⟩ := hI_step_c n u hun
    let u' : ↑S := ⟨u, hyS⟩
    have h_up1 : (⟦I_seq (n + 1)⟧ : SpanClass M N) ∈ upwardClasses 𝒟 (c₀_y u') :=
      upwardClasses_subset_of_le 𝒟 (hc_y u').2 ⟨hI_D (n + 1), hcy_le⟩
    let R := M.exchangeReachable N (I_seq (n + 1)).1 (x_y u')
    have huR : u ∈ R := mem_exchangeReachable_of_le hE hD (hx_y u') (hno_y u')
      (hc_y u') (hyR u') (hI_D (n + 1)) hcy_le
    have hR_cl := exchangeReachable_subset_closure_inter hE (hx_y u') (hno_y u') h_up1 huR
    have hinter_sub : (I_seq (n + 1)).1 ∩ R ⊆ I := fun v ⟨hv1, hvR⟩ ↦
      (hmem_I_iff v).mpr ⟨n + 1, fun m hm ↦ by
        have h_upm : (⟦I_seq m⟧ : SpanClass M N) ∈ upwardClasses 𝒟 (c₀_y u') :=
          upwardClasses_subset_of_le 𝒟 h_up1.2
            ⟨hI_D m, mk_le_of_iterAugReachable hE (hI_reach_le hm)⟩
        have hinter := (exchangeReachable_subset_of_iterAugReachable hE hD (hx_y u') (hno_y u')
          h_up1 h_upm (hI_reach_le hm)).2
        exact (hinter.subset ⟨hvR, hv1⟩).2⟩
    exact M.closure_subset_closure hinter_sub hR_cl
  have hx_cl : x ∈ M.closure I := by
    have hx_R0 : x ∈ M.exchangeReachable N (I_seq 0).1 (x_y x') := by
      rw [hI_0, ← SpanClass.exchangeReachable_mk hE (J_y x') (x_y x'), hJ_y x']
      exact hyR x'
    have h_up0 : (⟦I_seq 0⟧ : SpanClass M N) ∈ upwardClasses 𝒟 (c₀_y x') := by
      rw [hI_0, hJ_y x']; exact hc_y x'
    exact closure_subset_closure_of_subset_closure
      (inter_subset_left.trans ((subset_iUnion (fun n ↦ (I_seq n).1) 0).trans hUnion_cl))
      (exchangeReachable_subset_closure_inter hE (hx_y x') (hno_y x') h_up0 hx_R0)
  exact ⟨I, redaction_limit_isStable hE hD hS_M hS_eq x_y hx_y c₀_y hno_y c_y hc_y hyR
    J_y hJ_y I_seq hI_D hI_reach_le hI_step_c I hmem_I_iff hI_M hI_N hI_S hUnion_cl,
    hx_cl⟩

end StableRedaction

end Papers.arxiv_2305_12803
