module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Tsaban, "Selection principles and
   proofs from the Book", arXiv:2301.13158, https://arxiv.org/abs/2301.13158v1, DOI:
   https://doi.org/10.4153/S0008439523000905. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Metrizable.CardinalInvariants
public import PaperLib.Topology.SelectionPrinciples.Basic
public import PaperLib.Topology.SelectionPrinciples.Covers
public import PaperLib.Topology.SelectionPrinciples.Games
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Compactness.SigmaCompact

import Mathlib.Topology.Separation.Regular

/-!
# Winning Strategies in the Menger Game and Almost Menger Game

Formalization of Section 4 (`\label{sec:Bob}`, *When Bob has a winning strategy in the Menger
game*) of Boaz Tsaban, *"Selection principles and proofs from the Book"* (`arXiv:2301.13158`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For the transfinite
Menger game $\mathsf{G}_{\mathrm{fin}}^\alpha(\mathcal{A}, \mathcal{B})$ and Theorem 4.4, see
`Papers.arxiv_2301_13158.TransfiniteMengerGame`.

## Main declarations

- `FinSelectionStrategyNat`, `IsLegalFinSelectionStrategyNat`, `HasBobWinningStrategyNat`,
  `HasBobWinningStrategyNat.mono`: sequential finite-selection strategies for Bob.
- `unrestrictedOpenCovers_nonempty`, `bobWinsFinGame_iff_hasBobWinningStrategyNat`,
  `hasBobWinningStrategyNat_unrestrictedOpenCovers_iff_properOpenCovers`,
  `bobWinsFinGame_unrestrictedOpenCovers_iff_hasBobWinningStrategyNat`: equivalence with
  `Topology.BobWinsFinGame` and unrestricted open covers.
- `IsRelativelyCompact`, `isRelativelyCompact_iff_isCompact_closure`,
  `iUnion_closure_eq_univ_of_isRelativelyCompact`,
  `exists_compact_union_of_relativelyCompact_union`: relatively compact subsets and Lemma 4.1.
- `basisOpenCovers`, `isRelativelyCompact_iInter_sUnion_properBasis`,
  `isRelativelyCompact_iInter_sUnion_basis`: basis open covers $\mathcal{O}_{\mathcal{B}}(X)$
  and Lemma 4.2.
- `exists_countable_isRelativelyCompact_iUnion_of_bobWinningStrategy`,
  `sigmaCompactSpace_of_bobWinningStrategy`, `sigmaCompactSpace_of_bobWinsFinGame`: Theorem 4.3
  via Scheepers's tree argument without $H$-closed sets.
- `exists_compact_union_of_bobWinningStrategyNat`, `exists_compact_union_of_bobWinsFinGame`:
  unconditional Corollary 4.5.
- `IsClosureCover`, `closureOpenCovers`, `IsRelativelyAlmostCompact`,
  `hasBobWinningStrategyNat_closureOpenCovers_iff_exists_countable_isRelativelyAlmostCompact`,
  `bobWinsFinGame_closureOpenCovers_iff_exists_countable_isRelativelyAlmostCompact`: the almost
  Menger game and Scheepers's Theorem 4.6.
-/

public section

namespace Papers.arxiv_2301_13158

universe u

open Set Topology TopologicalSpace
open scoped Cardinal

/-! ### The Menger game $\mathsf{G}_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ -/

section MengerGames

/-- A strategy for Bob in $\mathsf{G}_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ of length
$\omega$: at round $n \in \mathbb{N}$, given Alice's moves $U_0, \dots, U_n$, Bob selects a finite
family $\mathcal{F}_n$. -/
abbrev FinSelectionStrategyNat (X : Type*) : Type _ :=
  ∀ (n : ℕ), (Fin (n + 1) → Set (Set X)) → Finset (Set X)

/-- A strategy `σ` is **legal** for $\mathcal{A}$ if whenever Alice's moves $U_0, \dots, U_n$
all lie in $\mathcal{A}$, Bob's response satisfies $\sigma(U_0, \dots, U_n) \subseteq U_n$. -/
def IsLegalFinSelectionStrategyNat {X : Type*} (𝒜 : Set (Set (Set X)))
    (σ : FinSelectionStrategyNat X) : Prop :=
  ∀ (n : ℕ) (u : Fin (n + 1) → Set (Set X)),
    (∀ i, u i ∈ 𝒜) → (σ n u : Set (Set X)) ⊆ u (Fin.last n)

@[simp, grind =]
theorem isLegalFinSelectionStrategyNat_iff {X : Type*} {𝒜 : Set (Set (Set X))}
    {σ : FinSelectionStrategyNat X} :
    IsLegalFinSelectionStrategyNat 𝒜 σ ↔
      ∀ (n : ℕ) (u : Fin (n + 1) → Set (Set X)),
        (∀ i, u i ∈ 𝒜) → (σ n u : Set (Set X)) ⊆ u (Fin.last n) := by rfl

/-- Bob has a winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ of
length $\omega$. -/
def HasBobWinningStrategyNat {X : Type*} (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∃ σ : FinSelectionStrategyNat X, IsLegalFinSelectionStrategyNat 𝒜 σ ∧
    ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ 𝒜) →
      (⋃ n, (σ n (fun i ↦ U i.1) : Set (Set X))) ∈ ℬ

@[simp, grind =]
theorem hasBobWinningStrategyNat_iff {X : Type*} {𝒜 ℬ : Set (Set (Set X))} :
    HasBobWinningStrategyNat 𝒜 ℬ ↔
      ∃ σ : FinSelectionStrategyNat X, IsLegalFinSelectionStrategyNat 𝒜 σ ∧
        ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ 𝒜) →
          (⋃ n, (σ n (fun i ↦ U i.1) : Set (Set X))) ∈ ℬ := by rfl

/-- Monotonicity of Bob's winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$
under shrinking $\mathcal{A}$ and enlarging $\mathcal{B}$. -/
theorem HasBobWinningStrategyNat.mono {X : Type*} {𝒜 𝒜' ℬ ℬ' : Set (Set (Set X))}
    (h : HasBobWinningStrategyNat 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasBobWinningStrategyNat 𝒜' ℬ' := by
  obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyNat_iff.mp h
  exact hasBobWinningStrategyNat_iff.mpr
    ⟨σ, fun n u hu ↦ hleg n u fun i ↦ h𝒜 (hu i), fun U hU ↦ hℬ (hwin U fun n ↦ h𝒜 (hU n))⟩

/-- The family of unrestricted open covers `Topology.unrestrictedCoversIn {U : Set X | IsOpen U}`
is always nonempty, as `{Set.univ}` belongs to it. -/
theorem unrestrictedOpenCovers_nonempty (X : Type*) [TopologicalSpace X] :
    (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}).Nonempty :=
  ⟨{Set.univ}, mem_unrestrictedCoversIn_iff.mpr
    ⟨singleton_subset_iff.mpr isOpen_univ, isUnrestrictedCover_iff.mpr (sUnion_singleton _)⟩⟩

/-- When $\mathcal{A}$ is nonempty, `Topology.BobWinsFinGame 𝒜 ℬ` is equivalent to
`HasBobWinningStrategyNat 𝒜 ℬ`. -/
theorem bobWinsFinGame_iff_hasBobWinningStrategyNat {X : Type*} {𝒜 ℬ : Set (Set (Set X))}
    (h𝒜 : 𝒜.Nonempty) :
    Topology.BobWinsFinGame 𝒜 ℬ ↔ HasBobWinningStrategyNat 𝒜 ℬ := by
  classical
  constructor
  · intro h
    obtain ⟨τ, hwin⟩ := Topology.bobWinsFinGame_iff.mp h
    obtain ⟨_, hτ⟩ := Topology.FinGameBobStrategy.isWinning_iff.mp hwin
    let σ : FinSelectionStrategyNat X := fun n u ↦
      if hfin : (τ.move (List.ofFn u)).Finite then hfin.toFinset else ∅
    have hleg_eq : ∀ (n : ℕ) (u : Fin (n + 1) → Set (Set X)), (∀ i, u i ∈ 𝒜) →
        (σ n u : Set (Set X)) = τ.move (List.ofFn u) ∧
          (σ n u : Set (Set X)) ⊆ u (Fin.last n) := fun n u hu ↦ by
      let A : ℕ → Set (Set X) := fun m ↦ if hm : m < n + 1 then u ⟨m, hm⟩ else h𝒜.some
      have hA : ∀ m, A m ∈ 𝒜 := fun m ↦ by
        dsimp only [A]; split_ifs with hm; exacts [hu ⟨m, hm⟩, h𝒜.some_mem]
      have hlist : List.ofFn (fun i : Fin (n + 1) ↦ A i) = List.ofFn u := by
        refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
        have hk : k < n + 1 := by simpa using hk₁
        simp [A]
      have hstep := (hτ A hA).1 n
      rw [hlist, show A n = u (Fin.last n) by simp [A, Fin.last]] at hstep
      have hfin := hstep.2
      dsimp only [σ]; split_ifs
      rw [Set.Finite.coe_toFinset]; exact ⟨rfl, hstep.1⟩
    refine hasBobWinningStrategyNat_iff.mpr
      ⟨σ, fun n u hu ↦ (hleg_eq n u hu).2, fun U hU ↦ ?_⟩
    rw [iUnion_congr fun n ↦ (hleg_eq n (fun i ↦ U i.1) (fun i ↦ hU i.1)).1]
    exact (hτ U hU).2
  · intro h
    obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyNat_iff.mp h
    let τ : Topology.FinGameBobStrategy (Set X) :=
      { move := fun l ↦ match hn : l.length with
          | 0 => ∅
          | n + 1 => (σ n (fun i : Fin (n + 1) ↦ l[i.1]'(hn ▸ i.2)) : Set (Set X)) }
    have hmove : ∀ (n : ℕ) (A : ℕ → Set (Set X)),
        τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) =
          (σ n (fun i ↦ A i.1) : Set (Set X)) := fun n A ↦ by
      dsimp only [τ]; split
      next h0 => simp at h0
      next m hm =>
        have hmn : m = n := by simp at hm; omega
        subst hmn
        exact congrArg (fun f ↦ (σ m f : Set (Set X)))
          (funext fun i ↦ by rw [List.getElem_ofFn])
    refine Topology.bobWinsFinGame_iff.mpr
      ⟨τ, Topology.FinGameBobStrategy.isWinning_iff.mpr ⟨h𝒜, fun A hA ↦ ⟨fun n ↦ ?_, ?_⟩⟩⟩
    · rw [hmove n A]
      exact ⟨hleg n (fun i ↦ A i.1) (fun i ↦ hA i.1), Finset.finite_toSet _⟩
    · simp_rw [hmove]; exact hwin A hA

private lemma mem_unrestrictedOpenCovers_of_proper {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (Set X)} (h : 𝒰 ∈ properOpenCovers X) :
    𝒰 ∈ Topology.unrestrictedCoversIn {U : Set X | IsOpen U} :=
  mem_unrestrictedCoversIn_iff.mpr
    ⟨fun _ hU ↦ (mem_properOpenCovers_iff.mp h).1 _ hU,
      isUnrestrictedCover_iff.mpr (isProperCover_iff.mp (mem_properOpenCovers_iff.mp h).2).1⟩

private lemma mem_properOpenCovers_of_unrestricted {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (Set X)} (h : 𝒰 ∈ Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
    (huniv : Set.univ ∉ 𝒰) : 𝒰 ∈ properOpenCovers X :=
  mem_properOpenCovers_iff.mpr
    ⟨fun _ hW ↦ (mem_unrestrictedCoversIn_iff.mp h).1 hW,
      isProperCover_iff.mpr ⟨isUnrestrictedCover_iff.mp (mem_unrestrictedCoversIn_iff.mp h).2,
        huniv⟩⟩

private lemma hasBobWinningStrategyNat_unrestricted_of_proper {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set (Set X))}
    (hclosed : ∀ ℱ : Set (Set X), (∀ W ∈ ℱ, IsOpen W) → Set.univ ∈ ℱ → ℱ ∈ ℬ)
    (h : HasBobWinningStrategyNat (properOpenCovers X) ℬ) :
    HasBobWinningStrategyNat (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) ℬ := by
  classical
  let 𝒪_all := Topology.unrestrictedCoversIn {U : Set X | IsOpen U}
  obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyNat_iff.mp h
  let σ' : FinSelectionStrategyNat X := fun n u ↦
    if hno : ∀ i : Fin (n + 1), Set.univ ∉ u i then σ n u
    else if huniv : Set.univ ∈ u (Fin.last n) then {Set.univ}
    else ∅
  have hleg' : IsLegalFinSelectionStrategyNat 𝒪_all σ' := fun n u hu ↦ by
    dsimp only [σ']; split_ifs with hno huniv
    · exact hleg n u fun i ↦ mem_properOpenCovers_of_unrestricted (hu i) (hno i)
    · simpa using huniv
    · simp
  refine hasBobWinningStrategyNat_iff.mpr ⟨σ', hleg', fun U hU ↦ ?_⟩
  by_cases hex : ∃ n, Set.univ ∈ U n
  · let n₀ := Nat.find hex
    have hn₀ : Set.univ ∈ U n₀ := Nat.find_spec hex
    have hnot_all : ¬ ∀ i : Fin (n₀ + 1), Set.univ ∉ (fun j : Fin (n₀ + 1) ↦ U j.1) i :=
      fun hall ↦ hall (Fin.last n₀) hn₀
    have hmem_univ : Set.univ ∈ ⋃ n, (σ' n (fun i ↦ U i.1) : Set (Set X)) := by
      refine mem_iUnion.mpr ⟨n₀, ?_⟩
      dsimp only [σ']; split_ifs with h1 h2
      · exact (hnot_all h1).elim
      · simp
      · exact (h2 (by simpa [Fin.last] using hn₀)).elim
    exact hclosed _ (fun W hW ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.mp hW
      exact (mem_unrestrictedCoversIn_iff.mp (hU n)).1
        (hleg' n (fun i ↦ U i.1) (fun i ↦ hU i.1) hn)) hmem_univ
  · have hno_all : ∀ n, Set.univ ∉ U n := fun n hn ↦ hex ⟨n, hn⟩
    have heq : (⋃ n, (σ' n (fun i ↦ U i.1) : Set (Set X))) =
        ⋃ n, (σ n (fun i ↦ U i.1) : Set (Set X)) := by
      refine iUnion_congr fun n ↦ ?_
      dsimp only [σ']; split
      · rfl
      · next h1' => exact (h1' fun i ↦ hno_all i.1).elim
    rw [heq]; exact hwin U fun n ↦ mem_properOpenCovers_of_unrestricted (hU n) (hno_all n)

/-- Bob has a winning strategy in the Menger game on unrestricted open covers
`Topology.unrestrictedCoversIn {U : Set X | IsOpen U}` if and only if Bob has a winning strategy
on proper open covers `Topology.properOpenCovers X`. -/
theorem hasBobWinningStrategyNat_unrestrictedOpenCovers_iff_properOpenCovers
    {X : Type*} [TopologicalSpace X] :
    HasBobWinningStrategyNat (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) ↔
      HasBobWinningStrategyNat (properOpenCovers X) (properOpenCovers X) := by
  constructor
  · intro h
    obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyNat_iff.mp h
    refine hasBobWinningStrategyNat_iff.mpr
      ⟨σ, fun n u hu ↦ hleg n u fun i ↦ mem_unrestrictedOpenCovers_of_proper (hu i),
        fun U hU ↦ ?_⟩
    have hcov_all := mem_unrestrictedCoversIn_iff.mp
      (hwin U fun n ↦ mem_unrestrictedOpenCovers_of_proper (hU n))
    refine mem_properOpenCovers_iff.mpr ⟨fun W hW ↦ hcov_all.1 hW,
      isProperCover_iff.mpr ⟨isUnrestrictedCover_iff.mp hcov_all.2, fun huniv ↦ ?_⟩⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp huniv
    exact (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hU n)).2).2
      (hleg n (fun i ↦ U i.1) (fun i ↦ mem_unrestrictedOpenCovers_of_proper (hU i.1)) hn)
  · intro h
    exact hasBobWinningStrategyNat_unrestricted_of_proper
      (fun _ hopen huniv ↦ mem_unrestrictedCoversIn_iff.mpr
        ⟨hopen, isUnrestrictedCover_iff.mpr (eq_univ_of_univ_subset (subset_sUnion_of_mem huniv))⟩)
      (h.mono Subset.rfl fun _ hU ↦ mem_unrestrictedOpenCovers_of_proper hU)

/-- Equivalence between `Topology.BobWinsFinGame` on unrestricted open covers and
`HasBobWinningStrategyNat` on proper open covers. -/
theorem bobWinsFinGame_unrestrictedOpenCovers_iff_hasBobWinningStrategyNat
    {X : Type*} [TopologicalSpace X] :
    Topology.BobWinsFinGame (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) ↔
      HasBobWinningStrategyNat (properOpenCovers X) (properOpenCovers X) :=
  (bobWinsFinGame_iff_hasBobWinningStrategyNat (unrestrictedOpenCovers_nonempty X)).trans
    hasBobWinningStrategyNat_unrestrictedOpenCovers_iff_properOpenCovers

end MengerGames

/-! ### Relatively compact sets and Lemma 4.1 -/

section RelativelyCompact

variable {X : Type*} [TopologicalSpace X]

/-- A subset $K \subseteq X$ is **relatively compact** in $X$ if every open cover of the entire
space $X$ has a finite subfamily covering $K$. -/
def IsRelativelyCompact (K : Set X) : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ K ⊆ ⋃₀ ℱ

@[simp, grind =]
theorem isRelativelyCompact_iff {K : Set X} :
    IsRelativelyCompact K ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ K ⊆ ⋃₀ ℱ := by rfl

/-- Every subset of a relatively compact set is relatively compact. -/
theorem IsRelativelyCompact.mono {K₁ K₂ : Set X} (h₂ : IsRelativelyCompact K₂) (hsub : K₁ ⊆ K₂) :
    IsRelativelyCompact K₁ := fun 𝒰 hopen hcov ↦
  let ⟨ℱ, hℱsub, hℱfin, hK₂⟩ := h₂ 𝒰 hopen hcov; ⟨ℱ, hℱsub, hℱfin, hsub.trans hK₂⟩

/-- Every compact set is relatively compact in any topological space. -/
theorem isRelativelyCompact_of_isCompact {K : Set X} (hK : IsCompact K) :
    IsRelativelyCompact K := by
  classical
  intro 𝒰 hopen hcov
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun U : 𝒰 ↦ (U : Set X))
    (fun U ↦ hopen U.1 U.2) (by rw [← sUnion_eq_iUnion, hcov]; exact subset_univ K)
  refine ⟨(t.image Subtype.val : Set (Set X)), ?_, Finset.finite_toSet _, fun x hx ↦ ?_⟩
  · intro V hV; rw [Finset.mem_coe, Finset.mem_image] at hV; obtain ⟨U, _, rfl⟩ := hV; exact U.2
  · obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_sUnion.mpr ⟨U.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hUt), hxU⟩

/-- If `Set.univ` is relatively compact in $X$, then `Set.univ` is compact. -/
theorem isCompact_univ_of_isRelativelyCompact_univ
    (h : IsRelativelyCompact (Set.univ : Set X)) : IsCompact (Set.univ : Set X) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hopen hcov ↦ ?_
  obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := h (Set.range U)
    (by rintro _ ⟨i, rfl⟩; exact hopen i) (by rw [sUnion_range]; exact eq_univ_of_univ_subset hcov)
  choose idx hidx using fun V : ℱ ↦ show ∃ i, U i = V.1 from hℱsub V.2
  refine ⟨hℱfin.toFinset.attach.image fun V ↦ idx ⟨V.1, hℱfin.mem_toFinset.mp V.2⟩, fun x _ ↦ ?_⟩
  obtain ⟨V, hVℱ, hxV⟩ := mem_sUnion.mp (hℱcov (mem_univ x))
  exact mem_iUnion₂.mpr ⟨idx ⟨V, hVℱ⟩,
    Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨V, hℱfin.mem_toFinset.mpr hVℱ⟩),
    by rwa [hidx ⟨V, hVℱ⟩]⟩

/-- In a regular topological space $X$, a subset $K \subseteq X$ is relatively compact if and
only if its closure $\overline{K}$ is compact. -/
theorem isRelativelyCompact_iff_isCompact_closure [RegularSpace X] {K : Set X} :
    IsRelativelyCompact K ↔ IsCompact (closure K) := by
  classical
  refine ⟨fun hrel ↦ isCompact_iff_finite_subcover.mpr fun {ι} U hopen hcov ↦ ?_,
    fun hcomp ↦ (isRelativelyCompact_of_isCompact hcomp).mono subset_closure⟩
  let 𝒱 : Set (Set X) := {(closure K)ᶜ} ∪ {W : Set X | IsOpen W ∧ ∃ i : ι, closure W ⊆ U i}
  have h𝒱open : ∀ V ∈ 𝒱, IsOpen V := by
    rintro V (rfl | ⟨hW, _⟩); exacts [isClosed_closure.isOpen_compl, hW]
  have h𝒱cov : ⋃₀ 𝒱 = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
    by_cases hx : x ∈ closure K
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hx)
      obtain ⟨W, hWopen, hxW, hWsub⟩ := isCompact_singleton.exists_isOpen_closure_subset
        ((hopen i).mem_nhdsSet.mpr (singleton_subset_iff.mpr hxi))
      exact mem_sUnion.mpr ⟨W, Or.inr ⟨hWopen, i, hWsub⟩, singleton_subset_iff.mp hxW⟩
    · exact mem_sUnion.mpr ⟨(closure K)ᶜ, Or.inl rfl, hx⟩
  obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := hrel 𝒱 h𝒱open h𝒱cov
  let ℱ' : Set (Set X) := ℱ \ {(closure K)ᶜ}
  have hℱ'fin : ℱ'.Finite := hℱfin.sdiff
  have hKsub : K ⊆ ⋃₀ ℱ' := fun x hxK ↦ by
    obtain ⟨V, hVℱ, hxV⟩ := mem_sUnion.mp (hℱcov hxK)
    refine mem_sUnion.mpr ⟨V, ⟨hVℱ, fun hVeq ↦ ?_⟩, hxV⟩
    rw [mem_singleton_iff] at hVeq; subst hVeq; exact hxV (subset_closure hxK)
  have hℱ'prop : ∀ W ∈ ℱ', ∃ i : ι, closure W ⊆ U i := fun W hW ↦ by
    rcases hℱsub hW.1 with rfl | ⟨_, hi⟩; exacts [(hW.2 rfl).elim, hi]
  choose idx hidx using fun W : ℱ' ↦ hℱ'prop W.1 W.2
  have hcl_sub : closure K ⊆ ⋃ W ∈ ℱ', closure W := by
    refine (hℱ'fin.isClosed_biUnion fun _ _ ↦ isClosed_closure).closure_subset_iff.mpr
      fun x hxK ↦ ?_
    obtain ⟨W, hWℱ', hxW⟩ := mem_sUnion.mp (hKsub hxK)
    exact mem_iUnion₂.mpr ⟨W, hWℱ', subset_closure hxW⟩
  refine ⟨hℱ'fin.toFinset.attach.image fun W ↦ idx ⟨W.1, hℱ'fin.mem_toFinset.mp W.2⟩,
    fun x hxcl ↦ ?_⟩
  obtain ⟨W, hWℱ', hxWcl⟩ := mem_iUnion₂.mp (hcl_sub hxcl)
  exact mem_iUnion₂.mpr ⟨idx ⟨W, hWℱ'⟩,
    Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨W, hℱ'fin.mem_toFinset.mpr hWℱ'⟩),
    hidx ⟨W, hWℱ'⟩ hxWcl⟩

/-- **Lemma 4.1, indexed form**: in a regular topological space $X$,
if $X = \bigcup_{i \in \iota} K_i$ where each $K_i$ is relatively compact, then
$X = \bigcup_{i \in \iota} \overline{K_i}$ and each $\overline{K_i}$ is compact. -/
theorem iUnion_closure_eq_univ_of_isRelativelyCompact [RegularSpace X]
    {ι : Type*} {K : ι → Set X}
    (hK : ∀ i, IsRelativelyCompact (K i)) (hcov : ⋃ i, K i = Set.univ) :
    (∀ i, IsCompact (closure (K i))) ∧ ⋃ i, closure (K i) = Set.univ :=
  ⟨fun i ↦ isRelativelyCompact_iff_isCompact_closure.mp (hK i),
    eq_univ_of_univ_subset (hcov ▸ iUnion_mono fun _ ↦ subset_closure)⟩

end RelativelyCompact

/-- **Lemma 4.1**: if a regular topological space $X$ is a union of
at most $\kappa$ relatively compact sets, then $X$ is a union of at most $\kappa$ compact sets. -/
theorem exists_compact_union_of_relativelyCompact_union {X : Type u} [TopologicalSpace X]
    [RegularSpace X] {κ : Cardinal.{u}}
    (h : ∃ (ι : Type u) (_ : #ι ≤ κ) (K : ι → Set X),
      (∀ i, IsRelativelyCompact (K i)) ∧ ⋃ i, K i = Set.univ) :
    ∃ (ι : Type u) (_ : #ι ≤ κ) (K : ι → Set X),
      (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  obtain ⟨ι, hcard, K, hK, hcov⟩ := h
  obtain ⟨hcomp, hclcov⟩ := iUnion_closure_eq_univ_of_isRelativelyCompact hK hcov
  exact ⟨ι, hcard, fun i ↦ closure (K i), hcomp, hclcov⟩

/-! ### Basis covers $\mathcal{O}_{\mathcal{B}}(X)$ and Lemma 4.2 -/

section BasisCovers

/-- For a family $\mathcal{B} \subseteq \mathcal{P}(X)$, $\mathcal{O}_{\mathcal{B}}(X)$ is the
family of all subfamilies $\mathcal{U} \subseteq \mathcal{B}$ covering $X$. -/
def basisOpenCovers {X : Type*} (ℬ : Set (Set X)) : Set (Set (Set X)) :=
  {𝒰 | 𝒰 ⊆ ℬ ∧ ⋃₀ 𝒰 = Set.univ}

@[simp, grind =]
theorem mem_basisOpenCovers_iff {X : Type*} {ℬ : Set (Set X)} {𝒰 : Set (Set X)} :
    𝒰 ∈ basisOpenCovers ℬ ↔ 𝒰 ⊆ ℬ ∧ ⋃₀ 𝒰 = Set.univ := by rfl

private lemma exists_basisRefinement {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    {𝒰 : Set (Set X)} (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = Set.univ) :
    ∃ 𝒱 : basisOpenCovers ℬ, ∀ B ∈ 𝒱.1, ∃ U ∈ 𝒰, B ⊆ U := by
  let 𝒱 : Set (Set X) := {B ∈ ℬ | ∃ U ∈ 𝒰, B ⊆ U}
  have h𝒱cov : ⋃₀ 𝒱 = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hcov ▸ mem_univ x)
    obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬ.exists_subset_of_mem_open hxU (hopen U hU)
    exact mem_sUnion.mpr ⟨B, ⟨hBℬ, U, hU, hBU⟩, hxB⟩
  exact ⟨⟨𝒱, mem_basisOpenCovers_iff.mpr ⟨fun _ hB ↦ hB.1, h𝒱cov⟩⟩, fun _ hB ↦ hB.2⟩

private lemma exists_properBasisRefinement {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    {𝒰 : Set (Set X)} (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = Set.univ)
    (huniv : Set.univ ∉ 𝒰) :
    ∃ 𝒱 ∈ basisOpenCovers ℬ ∩ properOpenCovers X, ∀ B ∈ 𝒱, ∃ U ∈ 𝒰, B ⊆ U := by
  obtain ⟨𝒱, href⟩ := exists_basisRefinement hℬ hopen hcov
  have h𝒱 := mem_basisOpenCovers_iff.mp 𝒱.2
  refine ⟨𝒱.1, ⟨𝒱.2, mem_properOpenCovers_iff.mpr ⟨fun B hB ↦ hℬ.isOpen (h𝒱.1 hB),
    isProperCover_iff.mpr ⟨h𝒱.2, fun huniv𝒱 ↦ ?_⟩⟩⟩, href⟩
  obtain ⟨U, hU, hsub⟩ := href Set.univ huniv𝒱
  exact huniv (eq_univ_of_univ_subset hsub ▸ hU)

/-- A topological space with a finite topological basis is compact. -/
theorem isCompact_univ_of_finite_basis {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ) (hℬfin : ℬ.Finite) :
    IsCompact (Set.univ : Set X) := by
  have hopen_fin : {U : Set X | IsOpen U}.Finite := by
    let toPow : Set X → Set ℬ := fun U ↦ {B : ℬ | (B : Set X) ⊆ U}
    have hinj : Set.InjOn toPow {U : Set X | IsOpen U} := fun U₁ hU₁ U₂ hU₂ heq ↦ by
      ext x; constructor
      · intro hx₁; obtain ⟨B, hBℬ, hxB, hBU₁⟩ := hℬ.exists_subset_of_mem_open hx₁ hU₁
        exact (heq ▸ hBU₁ : (⟨B, hBℬ⟩ : ℬ) ∈ toPow U₂) hxB
      · intro hx₂; obtain ⟨B, hBℬ, hxB, hBU₂⟩ := hℬ.exists_subset_of_mem_open hx₂ hU₂
        exact (heq.symm ▸ hBU₂ : (⟨B, hBℬ⟩ : ℬ) ∈ toPow U₁) hxB
    have hfinB : Finite ℬ := hℬfin.to_subtype
    exact (Set.toFinite (Set.univ : Set (Set ℬ))).of_injOn (fun _ _ ↦ mem_univ _) hinj
  exact isCompact_univ_of_isRelativelyCompact_univ fun 𝒰 hopen hcov ↦
    ⟨𝒰, Subset.rfl, hopen_fin.subset hopen, hcov.ge⟩

/-- If no basis cover in $\mathcal{O}_{\mathcal{B}}(X)$ is a proper open cover of $X$, then $X$ is
compact. -/
theorem isCompact_univ_of_disjoint_properOpenCovers {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (hempty : Disjoint (basisOpenCovers ℬ) (properOpenCovers X)) :
    IsCompact (Set.univ : Set X) := by
  refine isCompact_univ_of_isRelativelyCompact_univ fun 𝒰 hopen hcov ↦ ?_
  by_cases huniv : Set.univ ∈ 𝒰
  · exact ⟨{Set.univ}, singleton_subset_iff.mpr huniv, finite_singleton _,
      by simp [sUnion_singleton]⟩
  · obtain ⟨𝒱, h𝒱, _⟩ := exists_properBasisRefinement hℬ hopen hcov huniv
    exact (Set.disjoint_left.mp hempty h𝒱.1 h𝒱.2).elim

private lemma iInter_properBasis_cover_aux {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (op : Set X → Set X) (hop_mono : ∀ B U, B ⊆ U → op B ⊆ op U)
    (hop_univ : ∀ x : X, x ∈ op Set.univ)
    (σ : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X} → Finset (Set X))
    (hσ : ∀ 𝒱, (σ 𝒱 : Set (Set X)) ⊆ 𝒱.1.1) :
    ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧
        (⋂ 𝒱 : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X},
          ⋃ B ∈ (σ 𝒱 : Set (Set X)), op B) ⊆ ⋃ U ∈ ℱ, op U := by
  classical
  intro 𝒰 hopen hcov
  by_cases huniv : Set.univ ∈ 𝒰
  · exact ⟨{Set.univ}, singleton_subset_iff.mpr huniv, finite_singleton _,
      fun x _ ↦ mem_iUnion₂.mpr ⟨Set.univ, mem_singleton _, hop_univ x⟩⟩
  · obtain ⟨𝒱, h𝒱, href⟩ := exists_properBasisRefinement hℬ hopen hcov huniv
    let 𝒱' : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X} := ⟨⟨𝒱, h𝒱.1⟩, h𝒱.2⟩
    choose f hfU hfsub using fun B : σ 𝒱' ↦ href B.1 (hσ 𝒱' B.2)
    let ℱ : Finset (Set X) := (σ 𝒱').attach.image f
    refine ⟨(ℱ : Set (Set X)), fun U hU ↦ ?_, Finset.finite_toSet ℱ, fun x hx ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hU; obtain ⟨B, _, rfl⟩ := hU; exact hfU B
    · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp (mem_iInter.mp hx 𝒱')
      exact mem_iUnion₂.mpr ⟨f ⟨B, hB⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
        hop_mono B (f ⟨B, hB⟩) (hfsub ⟨B, hB⟩) hxB⟩

/-- Proper-cover variant of Lemma 4.2: intersecting
$\bigcup \sigma(\mathcal{V})$ over proper basis open covers yields a relatively compact subset. -/
theorem isRelativelyCompact_iInter_sUnion_properBasis {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (σ : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X} → Finset (Set X))
    (hσ : ∀ 𝒱, (σ 𝒱 : Set (Set X)) ⊆ 𝒱.1.1) :
    IsRelativelyCompact
      (⋂ 𝒱 : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X}, ⋃₀ (σ 𝒱 : Set (Set X))) :=
  fun 𝒰 hopen hcov ↦ by
    obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ := iInter_properBasis_cover_aux hℬ id (fun _ _ h ↦ h)
      (fun _ ↦ mem_univ _) σ hσ 𝒰 hopen hcov
    refine ⟨ℱ, hsub, hfin, fun x hx ↦ ?_⟩
    simp_rw [sUnion_eq_biUnion] at hx ⊢
    exact hcovℱ hx

/-- **Lemma 4.2**: for any topological basis $\mathcal{B}$ of $X$
and any choice function $\sigma : \mathcal{O}_{\mathcal{B}}(X) \to \mathrm{Finset}(\mathcal{P}(X))$
selecting a finite subfamily $\sigma(\mathcal{U}) \subseteq \mathcal{U}$ from each basis cover
$\mathcal{U}$, the intersection $\bigcap_{\mathcal{U} \in \mathcal{O}_{\mathcal{B}}(X)}
\bigcup \sigma(\mathcal{U})$ is relatively compact in $X$. -/
theorem isRelativelyCompact_iInter_sUnion_basis {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (σ : basisOpenCovers ℬ → Finset (Set X))
    (hσ : ∀ 𝒰 : basisOpenCovers ℬ, (σ 𝒰 : Set (Set X)) ⊆ 𝒰.1) :
    IsRelativelyCompact (⋂ 𝒰 : basisOpenCovers ℬ, ⋃₀ (σ 𝒰 : Set (Set X))) := by
  classical
  intro 𝒰 hopen hcov
  obtain ⟨𝒱, href⟩ := exists_basisRefinement hℬ hopen hcov
  choose f hfU hfsub using fun B : σ 𝒱 ↦ href B.1 (hσ 𝒱 B.2)
  let ℱ : Finset (Set X) := (σ 𝒱).attach.image f
  refine ⟨(ℱ : Set (Set X)), fun U hU ↦ ?_, Finset.finite_toSet ℱ, fun x hx ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hU; obtain ⟨B, _, rfl⟩ := hU; exact hfU B
  · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp (mem_iInter.mp hx 𝒱)
    exact mem_sUnion.mpr ⟨f ⟨B, hB⟩,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)), hfsub ⟨B, hB⟩ hxB⟩

end BasisCovers

/-! ### Theorem 4.3 and Corollary 4.5 -/

section SecondCountableMenger

private noncomputable def liftBasisFinset {X : Type*} (ℬ : Set (Set X))
    (F : Finset (Set X)) : Finset ↥ℬ := by
  classical exact F.subtype (· ∈ ℬ)

private lemma coe_liftBasisFinset {X : Type*} {ℬ : Set (Set X)} {F : Finset (Set X)}
    (hF : (F : Set (Set X)) ⊆ ℬ) :
    ((liftBasisFinset ℬ F).image Subtype.val : Set (Set X)) = (F : Set (Set X)) := by
  classical
  ext U
  simp only [liftBasisFinset, Finset.coe_image, mem_image, Finset.mem_subtype,
    Subtype.exists, exists_and_right, exists_eq_right, Finset.mem_coe]
  exact ⟨fun ⟨_, hU⟩ ↦ hU, fun hU ↦ ⟨hF hU, hU⟩⟩

private noncomputable def chooseNextCover {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (σ : FinSelectionStrategyNat X)
    (𝒰₀ : basisOpenCovers ℬ) (n : ℕ) (pref : Fin n → Set (Set X))
    (a : Finset ↥ℬ) : basisOpenCovers ℬ := by
  classical
  let fiber : Set (basisOpenCovers ℬ) :=
    {𝒱 | 𝒱.1 ∈ properOpenCovers X ∧ liftBasisFinset ℬ (σ n (Fin.snoc pref 𝒱.1)) = a}
  exact if h : fiber.Nonempty then h.choose else 𝒰₀

private lemma chooseNextCover_mem_proper {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (σ : FinSelectionStrategyNat X)
    (𝒰₀ : basisOpenCovers ℬ) (h𝒰₀ : 𝒰₀.1 ∈ properOpenCovers X)
    (n : ℕ) (pref : Fin n → Set (Set X)) (a : Finset ↥ℬ) :
    (chooseNextCover σ 𝒰₀ n pref a).1 ∈ properOpenCovers X := by
  dsimp only [chooseNextCover]; split_ifs with h; exacts [h.choose_spec.1, h𝒰₀]

private lemma chooseNextCover_spec {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (σ : FinSelectionStrategyNat X)
    (hleg : IsLegalFinSelectionStrategyNat (properOpenCovers X) σ)
    (𝒰₀ : basisOpenCovers ℬ) (n : ℕ) (pref : Fin n → Set (Set X))
    (hpref : ∀ i : Fin n, pref i ∈ properOpenCovers X)
    (𝒱 : basisOpenCovers ℬ) (h𝒱 : 𝒱.1 ∈ properOpenCovers X) :
    let a := liftBasisFinset ℬ (σ n (Fin.snoc pref 𝒱.1))
    (σ n (Fin.snoc pref 𝒱.1) : Set (Set X)) =
      (σ n (Fin.snoc pref (chooseNextCover σ 𝒰₀ n pref a).1) : Set (Set X)) := by
  dsimp only
  let a := liftBasisFinset ℬ (σ n (Fin.snoc pref 𝒱.1))
  have hfib : {𝒲 : basisOpenCovers ℬ | 𝒲.1 ∈ properOpenCovers X ∧
      liftBasisFinset ℬ (σ n (Fin.snoc pref 𝒲.1)) = a}.Nonempty := ⟨𝒱, h𝒱, rfl⟩
  have hcov : chooseNextCover σ 𝒰₀ n pref a = hfib.choose := by
    dsimp only [chooseNextCover]; split_ifs; rfl
  have hsub₁ : (σ n (Fin.snoc pref 𝒱.1) : Set (Set X)) ⊆ ℬ :=
    (hleg n _ (Fin.lastCases (by rw [Fin.snoc_last]; exact h𝒱)
      fun i ↦ by rw [Fin.snoc_castSucc]; exact hpref i)).trans
      (by rw [Fin.snoc_last]; exact (mem_basisOpenCovers_iff.mp 𝒱.2).1)
  have hsub₂ : (σ n (Fin.snoc pref (chooseNextCover σ 𝒰₀ n pref a).1) : Set (Set X)) ⊆ ℬ :=
    (hleg n _ (Fin.lastCases (by rw [Fin.snoc_last]; rw [hcov]; exact hfib.choose_spec.1)
      fun i ↦ by rw [Fin.snoc_castSucc]; exact hpref i)).trans
      (by
        rw [Fin.snoc_last]
        exact (mem_basisOpenCovers_iff.mp (chooseNextCover σ 𝒰₀ n pref a).2).1)
  rw [← coe_liftBasisFinset hsub₁, ← coe_liftBasisFinset hsub₂, hcov, hfib.choose_spec.2]

private noncomputable def buildBasisBranch {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (σ : FinSelectionStrategyNat X)
    (𝒰₀ : basisOpenCovers ℬ) :
    ∀ n : ℕ, (Fin n → Finset ↥ℬ) → (Fin n → basisOpenCovers ℬ) :=
  Nat.rec (fun _ ↦ Fin.elim0) fun n prev p ↦
    let prevCov := prev (Fin.init p)
    Fin.snoc prevCov (chooseNextCover σ 𝒰₀ n (fun i ↦ (prevCov i).1) (p (Fin.last n)))

private lemma buildBasisBranch_mem_proper {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (σ : FinSelectionStrategyNat X)
    (𝒰₀ : basisOpenCovers ℬ) (h𝒰₀ : 𝒰₀.1 ∈ properOpenCovers X) :
    ∀ (n : ℕ) (p : Fin n → Finset ↥ℬ) (i : Fin n),
      (buildBasisBranch σ 𝒰₀ n p i).1 ∈ properOpenCovers X
  | 0, _, i => Fin.elim0 i
  | n + 1, p, i => by
    dsimp only [buildBasisBranch]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]; exact chooseNextCover_mem_proper σ 𝒰₀ h𝒰₀ _ _ _
    · rw [Fin.snoc_castSucc]; exact buildBasisBranch_mem_proper σ 𝒰₀ h𝒰₀ n (Fin.init p) j

private lemma basisBranch_tree_eq_univ {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} {σ : FinSelectionStrategyNat X} {𝒰₀ : basisOpenCovers ℬ}
    (h𝒰₀ : 𝒰₀.1 ∈ properOpenCovers X)
    (body : Finset (Set X) → Set X)
    (hwin_cov : ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ properOpenCovers X) →
      (⋃ n, body (σ n (fun i ↦ U i.1))) = Set.univ) :
    (⋃ node : Σ n : ℕ, (Fin n → Finset ↥ℬ),
      ⋂ a : Finset ↥ℬ, body (σ node.1
        (Fin.snoc (fun i ↦ (buildBasisBranch σ 𝒰₀ node.1 node.2 i).1)
          (chooseNextCover σ 𝒰₀ node.1
            (fun i ↦ (buildBasisBranch σ 𝒰₀ node.1 node.2 i).1) a).1))) = Set.univ := by
  classical
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  by_contra hx; simp only [mem_iUnion, mem_iInter, not_exists, not_forall] at hx
  choose nextA hnextA using fun node : Σ n : ℕ, (Fin n → Finset ↥ℬ) ↦ hx node
  let pref : ∀ n : ℕ, Fin n → Finset ↥ℬ :=
    Nat.rec Fin.elim0 fun n prev ↦ Fin.snoc (α := fun _ ↦ Finset ↥ℬ) prev (nextA ⟨n, prev⟩)
  have hbranch_init : ∀ (n : ℕ) (i : Fin n),
      buildBasisBranch σ 𝒰₀ (n + 1) (pref (n + 1)) i.castSucc =
        buildBasisBranch σ 𝒰₀ n (pref n) i := fun n i ↦ by
    dsimp only [buildBasisBranch]; rw [Fin.snoc_castSucc, Fin.init_snoc]
  have hbranch_le : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      buildBasisBranch σ 𝒰₀ n (pref n) ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ =
        buildBasisBranch σ 𝒰₀ m (pref m) i := fun m n hmn i ↦ by
    induction hmn with
    | refl => rfl
    | @step k hmk ih => exact (hbranch_init k ⟨i.1, lt_of_lt_of_le i.2 hmk⟩).trans ih
  let U : ℕ → Set (Set X) := fun n ↦
    (buildBasisBranch σ 𝒰₀ (n + 1) (pref (n + 1)) (Fin.last n)).1
  obtain ⟨n, hxn⟩ := mem_iUnion.mp
    ((hwin_cov U fun n ↦ buildBasisBranch_mem_proper σ 𝒰₀ h𝒰₀ _ _ _) ▸ mem_univ x)
  have hsnoc_eq : (fun i : Fin (n + 1) ↦ U i.1) =
      Fin.snoc (fun i : Fin n ↦ (buildBasisBranch σ 𝒰₀ n (pref n) i).1)
        (chooseNextCover σ 𝒰₀ n (fun i ↦ (buildBasisBranch σ 𝒰₀ n (pref n) i).1)
          (nextA ⟨n, pref n⟩)).1 := by
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_last, U, pref, buildBasisBranch, Fin.snoc_last, Fin.init_snoc]
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc, U]
      exact (congrArg (fun c ↦ c.1)
        (hbranch_le (j.1 + 1) n (Nat.succ_le_of_lt j.2) (Fin.last j.1))).symm
  exact hnextA ⟨n, pref n⟩ (hsnoc_eq ▸ hxn)

private lemma exists_basisList_iUnion_iInter {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (op : Set X → Set X) (hop_mono : ∀ B U, B ⊆ U → op B ⊆ op U)
    (hop_sub : ∀ U : Set X, U ⊆ op U) (hop_univ : ∀ x : X, x ∈ op Set.univ)
    {target : Set (Set (Set X))}
    (h : HasBobWinningStrategyNat (properOpenCovers X) target)
    (htarget : ∀ ℱ ∈ target, (⋃ W ∈ ℱ, op W) = Set.univ) :
    ∃ K : List (Finset ↥ℬ) → Set X,
      (∀ s 𝒰, (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ K s ⊆ ⋃ U ∈ ℱ, op U) ∧
      ⋃ s, K s = Set.univ := by
  by_cases hdisj : Disjoint (basisOpenCovers ℬ) (properOpenCovers X)
  · have hcomp := isCompact_univ_of_disjoint_properOpenCovers hℬ hdisj
    refine ⟨fun _ ↦ Set.univ, fun _ 𝒰 hopen hcov ↦ ?_, iUnion_const _⟩
    obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ :=
      (isRelativelyCompact_iff.mp (isRelativelyCompact_of_isCompact hcomp)) 𝒰 hopen hcov
    exact ⟨ℱ, hsub, hfin, fun x _ ↦ by
      obtain ⟨U, hUℱ, hxU⟩ := mem_sUnion.mp (hcovℱ (mem_univ x))
      exact mem_iUnion₂.mpr ⟨U, hUℱ, hop_sub U hxU⟩⟩
  · obtain ⟨𝒰₀, h𝒰₀basis, h𝒰₀prop⟩ := Set.not_disjoint_iff.mp hdisj
    obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyNat_iff.mp h
    let body : Finset (Set X) → Set X := fun F ↦ ⋃ U ∈ (F : Set (Set X)), op U
    let toNode : List (Finset ↥ℬ) → Σ n : ℕ, (Fin n → Finset ↥ℬ) :=
      fun s ↦ ⟨s.length, fun i ↦ s[i.1]⟩
    refine ⟨fun s ↦ ⋂ a : Finset ↥ℬ, body (σ (toNode s).1
        (Fin.snoc (fun i ↦ (buildBasisBranch σ ⟨𝒰₀, h𝒰₀basis⟩ (toNode s).1 (toNode s).2 i).1)
          (chooseNextCover σ ⟨𝒰₀, h𝒰₀basis⟩ (toNode s).1
            (fun i ↦ (buildBasisBranch σ ⟨𝒰₀, h𝒰₀basis⟩ (toNode s).1 (toNode s).2 i).1) a).1)),
      fun s 𝒰 hopen hcov ↦ ?_, ?_⟩
    · let node := toNode s
      let pref : Fin node.1 → Set (Set X) :=
        fun i ↦ (buildBasisBranch σ ⟨𝒰₀, h𝒰₀basis⟩ node.1 node.2 i).1
      let σ_node : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X} → Finset (Set X) :=
        fun 𝒱 ↦ σ node.1 (Fin.snoc (α := fun _ ↦ Set (Set X)) pref 𝒱.1.1)
      have hσ_node : ∀ 𝒱, (σ_node 𝒱 : Set (Set X)) ⊆ 𝒱.1.1 := fun 𝒱 ↦ by
        have hall : ∀ i : Fin (node.1 + 1),
            Fin.snoc (α := fun _ ↦ Set (Set X)) pref 𝒱.1.1 i ∈ properOpenCovers X :=
          fun i ↦ Fin.lastCases (motive := fun j ↦
            Fin.snoc (α := fun _ ↦ Set (Set X)) pref 𝒱.1.1 j ∈ properOpenCovers X)
            (by rw [Fin.snoc_last]; exact 𝒱.2)
            (fun j ↦ by
              rw [Fin.snoc_castSucc]
              exact buildBasisBranch_mem_proper σ ⟨𝒰₀, h𝒰₀basis⟩ h𝒰₀prop node.1 node.2 j) i
        exact (hleg node.1 _ hall).trans (by rw [Fin.snoc_last])
      obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ :=
        iInter_properBasis_cover_aux hℬ op hop_mono hop_univ σ_node hσ_node 𝒰 hopen hcov
      refine ⟨ℱ, hsub, hfin, fun x hx ↦ hcovℱ (mem_iInter.mpr fun 𝒱 ↦ ?_)⟩
      have hxa := mem_iInter.mp hx (liftBasisFinset ℬ (σ_node 𝒱))
      have heq := chooseNextCover_spec σ hleg ⟨𝒰₀, h𝒰₀basis⟩ node.1 pref
        (fun j ↦ buildBasisBranch_mem_proper σ ⟨𝒰₀, h𝒰₀basis⟩ h𝒰₀prop node.1 node.2 j)
        𝒱.1 𝒱.2
      dsimp only [body, σ_node] at hxa ⊢
      rwa [Finset.coe_injective heq]
    · have hcov := @basisBranch_tree_eq_univ X _ ℬ σ ⟨𝒰₀, h𝒰₀basis⟩ h𝒰₀prop body
        fun U hU ↦ by
          have heq : (⋃ n, body (σ n (fun i ↦ U i.1))) =
              (⋃ W ∈ (⋃ n, (σ n (fun i ↦ U i.1) : Set (Set X))), op W) := by
            ext y; simp only [body, mem_iUnion]; tauto
          rw [heq]; exact htarget _ (hwin U hU)
      rw [← hcov]; ext x; simp only [mem_iUnion]
      refine ⟨fun ⟨s, hs⟩ ↦ ⟨toNode s, hs⟩, fun ⟨⟨n, p⟩, hp⟩ ↦ ⟨List.ofFn p, ?_⟩⟩
      have hnode : toNode (List.ofFn p) = ⟨n, p⟩ := by
        dsimp only [toNode]
        refine Sigma.ext List.length_ofFn
          (Function.hfunext (congrArg Fin List.length_ofFn) fun i j hij ↦ ?_)
        dsimp only; rw [List.getElem_ofFn]
        exact heq_of_eq (congrArg p (Fin.ext ((Fin.heq_ext_iff List.length_ofFn).mp hij)))
      exact hnode ▸ hp

/-- **Theorem 4.3, general second-countable form**: if $X$ is second
countable and Bob has a winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X),
\mathcal{O}(X))$, then $X$ is a countable union of relatively compact subsets. -/
theorem exists_countable_isRelativelyCompact_iUnion_of_bobWinningStrategy
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (h : HasBobWinningStrategyNat (properOpenCovers X) (properOpenCovers X)) :
    ∃ K : ℕ → Set X, (∀ n, IsRelativelyCompact (K n)) ∧ ⋃ n, K n = Set.univ := by
  classical
  obtain ⟨ℬ, hℬcnt, _, hℬ⟩ := exists_countable_basis X
  obtain ⟨K, hK, hcov⟩ := exists_basisList_iUnion_iInter hℬ id (fun _ _ h ↦ h)
    (fun _ _ h ↦ h) (fun _ ↦ mem_univ _) h fun ℱ hℱ ↦ by
      have heq : (⋃ W ∈ ℱ, id W) = ⋃₀ ℱ := sUnion_eq_biUnion.symm
      rw [heq]; exact (isProperCover_iff.mp (mem_properOpenCovers_iff.mp hℱ).2).1
  have hcntB : Countable ↥ℬ := hℬcnt.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat (List (Finset ↥ℬ))
  refine ⟨fun n ↦ K (enum n), fun n 𝒰 hopen hcov𝒰 ↦ ?_, ?_⟩
  · obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ := hK (enum n) 𝒰 hopen hcov𝒰
    exact ⟨ℱ, hsub, hfin, by simpa [sUnion_eq_biUnion] using hcovℱ⟩
  · rw [← hcov]; ext x; simp only [mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨enum n, hn⟩, fun ⟨s, hs⟩ ↦ let ⟨n, hn⟩ := henum s; ⟨n, hn ▸ hs⟩⟩

/-- **Theorem 4.3**: if $X$ is a regular second-countable topological
space and Bob has a winning strategy in the Menger game $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X),
\mathcal{O}(X))$, then $X$ is $\sigma$-compact. -/
theorem sigmaCompactSpace_of_bobWinningStrategy
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X]
    (h : HasBobWinningStrategyNat (properOpenCovers X) (properOpenCovers X)) :
    SigmaCompactSpace X := by
  obtain ⟨K, hKrel, hcov⟩ := exists_countable_isRelativelyCompact_iUnion_of_bobWinningStrategy h
  obtain ⟨hKcomp, hclcov⟩ := iUnion_closure_eq_univ_of_isRelativelyCompact hKrel hcov
  exact ⟨⟨fun n ↦ closure (K n), hKcomp, hclcov⟩⟩

/-- **Theorem 4.3** stated for `Topology.BobWinsFinGame` on unrestricted
open covers. -/
theorem sigmaCompactSpace_of_bobWinsFinGame
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X]
    (h : Topology.BobWinsFinGame (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})) :
    SigmaCompactSpace X :=
  sigmaCompactSpace_of_bobWinningStrategy
    (bobWinsFinGame_unrestrictedOpenCovers_iff_hasBobWinningStrategyNat.mp h)

/-- **Corollary 4.5**: let $X$ be a regular topological space of weight
$\kappa = w(X)$. If Bob has a winning strategy in the ordinary Menger game
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X), \mathcal{O}(X))$, then $X$ is a union of at most
$\kappa$ compact sets. -/
theorem exists_compact_union_of_bobWinningStrategyNat
    {X : Type u} [TopologicalSpace X] [RegularSpace X]
    (h : HasBobWinningStrategyNat (properOpenCovers X) (properOpenCovers X)) :
    ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  classical
  set κ := topologicalWeight X
  obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  rcases lt_or_ge κ Cardinal.aleph0 with hκ_fin | hκ_inf
  · cases isEmpty_or_nonempty X with
    | inl hempty =>
      exact ⟨PEmpty.{u + 1}, by simp, PEmpty.elim, fun i ↦ PEmpty.elim i,
        eq_univ_of_forall fun x ↦ isEmptyElim x⟩
    | inr hne =>
      have hcomp := isCompact_univ_of_finite_basis hℬ
        (Cardinal.lt_aleph0_iff_set_finite.mp (hℬcard ▸ hκ_fin))
      have hκ_ne : κ ≠ 0 := mt (topologicalWeight_eq_zero_iff X).mp (not_isEmpty_of_nonempty X)
      exact ⟨PUnit.{u + 1}, by simpa using Cardinal.one_le_iff_ne_zero.mpr hκ_ne,
        fun _ ↦ Set.univ, fun _ ↦ hcomp, iUnion_const _⟩
  · obtain ⟨K, hK, hcov⟩ := exists_basisList_iUnion_iInter hℬ id (fun _ _ h ↦ h)
      (fun _ _ h ↦ h) (fun _ ↦ mem_univ _) h fun ℱ hℱ ↦ by
        have heq : (⋃ W ∈ ℱ, id W) = ⋃₀ ℱ := sUnion_eq_biUnion.symm
        rw [heq]; exact (isProperCover_iff.mp (mem_properOpenCovers_iff.mp hℱ).2).1
    have hB_inf : Infinite ↥ℬ := Cardinal.infinite_iff.mpr (hℬcard ▸ hκ_inf)
    have hFinB_inf : Infinite (Finset ↥ℬ) :=
      Infinite.of_injective (fun b : ↥ℬ ↦ ({b} : Finset ↥ℬ))
        (fun _ _ heq ↦ Finset.singleton_injective heq)
    have hcard : #(List (Finset ↥ℬ)) ≤ κ := by
      rw [Cardinal.mk_list_eq_mk (Finset ↥ℬ), Cardinal.mk_finset_of_infinite ↥ℬ, hℬcard]
    exact exists_compact_union_of_relativelyCompact_union
      ⟨List (Finset ↥ℬ), hcard, K, fun s 𝒰 hopen hcov𝒰 ↦ by
        obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ := hK s 𝒰 hopen hcov𝒰
        exact ⟨ℱ, hsub, hfin, by simpa [sUnion_eq_biUnion] using hcovℱ⟩, hcov⟩

/-- **Corollary 4.5** stated for `Topology.BobWinsFinGame` on unrestricted
open covers. -/
theorem exists_compact_union_of_bobWinsFinGame
    {X : Type u} [TopologicalSpace X] [RegularSpace X]
    (h : Topology.BobWinsFinGame (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})) :
    ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ :=
  exists_compact_union_of_bobWinningStrategyNat
    (bobWinsFinGame_unrestrictedOpenCovers_iff_hasBobWinningStrategyNat.mp h)

end SecondCountableMenger

/-! ### Almost Menger game and Theorem 4.6 (`\label{thm:aMgame}`, Scheepers) -/

section AlmostMenger

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{U}$ of subsets of $X$ is a **closure cover** if every $U \in \mathcal{U}$
is open and $\bigcup_{U \in \mathcal{U}} \overline{U} = X$. -/
def IsClosureCover (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, closure U) = Set.univ

@[simp, grind =]
theorem isClosureCover_iff {𝒰 : Set (Set X)} :
    IsClosureCover 𝒰 ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, closure U) = Set.univ := by rfl

variable (X) in
/-- The family $\overline{\mathcal{O}}(X)$ of all open families whose closures cover $X$. -/
def closureOpenCovers : Set (Set (Set X)) := {𝒰 | IsClosureCover 𝒰}

@[simp, grind =]
theorem mem_closureOpenCovers_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ closureOpenCovers X ↔ IsClosureCover 𝒰 := by rfl

/-- A subset $K \subseteq X$ is **relatively almost compact** in $X$ if every open cover
$\mathcal{U}$ of $X$ admits a finite subfamily $\mathcal{F} \subseteq \mathcal{U}$ with
$K \subseteq \bigcup_{U \in \mathcal{F}} \overline{U}$. -/
def IsRelativelyAlmostCompact (K : Set X) : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ K ⊆ ⋃ U ∈ ℱ, closure U

@[simp, grind =]
theorem isRelativelyAlmostCompact_iff {K : Set X} :
    IsRelativelyAlmostCompact K ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ K ⊆ ⋃ U ∈ ℱ, closure U := by rfl

/-- Every subset of a relatively almost compact set is relatively almost compact. -/
theorem IsRelativelyAlmostCompact.mono {K₁ K₂ : Set X}
    (h₂ : IsRelativelyAlmostCompact K₂) (hsub : K₁ ⊆ K₂) :
    IsRelativelyAlmostCompact K₁ := fun 𝒰 hopen hcov ↦
  let ⟨ℱ, hℱsub, hℱfin, hK₂⟩ := h₂ 𝒰 hopen hcov; ⟨ℱ, hℱsub, hℱfin, hsub.trans hK₂⟩

/-- Every relatively compact set is relatively almost compact. -/
theorem IsRelativelyCompact.isRelativelyAlmostCompact {K : Set X}
    (h : IsRelativelyCompact K) : IsRelativelyAlmostCompact K := fun 𝒰 hopen hcov ↦ by
  obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := (isRelativelyCompact_iff.mp h) 𝒰 hopen hcov
  refine ⟨ℱ, hℱsub, hℱfin, fun x hx ↦ ?_⟩
  obtain ⟨U, hUℱ, hxU⟩ := mem_sUnion.mp (hℱcov hx)
  exact mem_iUnion₂.mpr ⟨U, hUℱ, subset_closure hxU⟩

/-- **Theorem 4.6 (`\label{thm:aMgame}`, Scheepers)**: for any second-countable topological space
$X$ (without any separation hypothesis), Bob has a winning strategy in the almost Menger game
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X), \overline{\mathcal{O}}(X))$ if and only if $X$ is a
countable union of relatively almost compact sets. -/
theorem hasBobWinningStrategyNat_closureOpenCovers_iff_exists_countable_isRelativelyAlmostCompact
    [SecondCountableTopology X] :
    HasBobWinningStrategyNat (properOpenCovers X) (closureOpenCovers X) ↔
      ∃ K : ℕ → Set X, (∀ n, IsRelativelyAlmostCompact (K n)) ∧ ⋃ n, K n = Set.univ := by
  classical
  constructor
  · intro h
    obtain ⟨ℬ, hℬcnt, _, hℬ⟩ := exists_countable_basis X
    obtain ⟨K, hK, hcov⟩ := exists_basisList_iUnion_iInter hℬ closure
      (fun _ _ h ↦ closure_mono h) (fun _ _ hx ↦ subset_closure hx)
      (fun _ ↦ subset_closure (mem_univ _)) h fun ℱ hℱ ↦ (mem_closureOpenCovers_iff.mp hℱ).2
    have hcntB : Countable ↥ℬ := hℬcnt.to_subtype
    obtain ⟨enum, henum⟩ := exists_surjective_nat (List (Finset ↥ℬ))
    refine ⟨fun n ↦ K (enum n), fun n 𝒰 hopen hcov𝒰 ↦ hK (enum n) 𝒰 hopen hcov𝒰, ?_⟩
    rw [← hcov]; ext x; simp only [mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨enum n, hn⟩, fun ⟨s, hs⟩ ↦ let ⟨n, hn⟩ := henum s; ⟨n, hn ▸ hs⟩⟩
  · rintro ⟨K, hK, hcov⟩
    let σ : FinSelectionStrategyNat X := fun n u ↦
      if hu : ∀ i : Fin (n + 1), u i ∈ properOpenCovers X then
        let hlast := mem_properOpenCovers_iff.mp (hu (Fin.last n))
        (hK n (u (Fin.last n)) hlast.1 (isProperCover_iff.mp hlast.2).1).choose_spec.2.1.toFinset
      else ∅
    refine hasBobWinningStrategyNat_iff.mpr ⟨σ, fun n u hu ↦ ?_,
      fun U hU ↦ mem_closureOpenCovers_iff.mpr ⟨?_, ?_⟩⟩
    · dsimp only [σ]; split_ifs
      have hlast := mem_properOpenCovers_iff.mp (hu (Fin.last n))
      simpa using (hK n (u (Fin.last n)) hlast.1
        (isProperCover_iff.mp hlast.2).1).choose_spec.1
    · intro W hW; obtain ⟨n, hWn⟩ := mem_iUnion.mp hW
      dsimp only [σ] at hWn; split_ifs at hWn with hcond
      · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hWn
        have hlast := mem_properOpenCovers_iff.mp (hU n)
        exact hlast.1 W ((hK n (U n) hlast.1
          (isProperCover_iff.mp hlast.2).1).choose_spec.1 hWn)
      · simp at hWn
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
      have hlast := mem_properOpenCovers_iff.mp (hU n)
      obtain ⟨W, hW, hxWcl⟩ := mem_iUnion₂.mp
        ((hK n (U n) hlast.1 (isProperCover_iff.mp hlast.2).1).choose_spec.2.2 hxn)
      refine mem_iUnion₂.mpr ⟨W, mem_iUnion.mpr ⟨n, ?_⟩, hxWcl⟩
      dsimp only [σ]; split_ifs with hcond
      · rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hW
      · exact (hcond fun i ↦ hU i.1).elim

/-- Equivalence between `HasBobWinningStrategyNat` on unrestricted open covers and proper open
covers for the almost Menger target `closureOpenCovers X`. -/
theorem hasBobWinningStrategyNat_unrestrictedOpenCovers_closureOpenCovers_iff :
    HasBobWinningStrategyNat (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (closureOpenCovers X) ↔
      HasBobWinningStrategyNat (properOpenCovers X) (closureOpenCovers X) :=
  ⟨fun h ↦ h.mono (fun _ hU ↦ mem_unrestrictedOpenCovers_of_proper hU) Subset.rfl,
    hasBobWinningStrategyNat_unrestricted_of_proper fun _ hopen huniv ↦
      mem_closureOpenCovers_iff.mpr ⟨hopen, eq_univ_of_univ_subset fun x _ ↦
        mem_iUnion₂.mpr ⟨Set.univ, huniv, subset_closure (mem_univ x)⟩⟩⟩

/-- **Theorem 4.6 (`\label{thm:aMgame}`, Scheepers)** stated for `Topology.BobWinsFinGame` on
unrestricted open covers. -/
theorem bobWinsFinGame_closureOpenCovers_iff_exists_countable_isRelativelyAlmostCompact
    [SecondCountableTopology X] :
    Topology.BobWinsFinGame (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (closureOpenCovers X) ↔
      ∃ K : ℕ → Set X, (∀ n, IsRelativelyAlmostCompact (K n)) ∧ ⋃ n, K n = Set.univ :=
  (bobWinsFinGame_iff_hasBobWinningStrategyNat (unrestrictedOpenCovers_nonempty X)).trans
    (hasBobWinningStrategyNat_unrestrictedOpenCovers_closureOpenCovers_iff.trans
      hasBobWinningStrategyNat_closureOpenCovers_iff_exists_countable_isRelativelyAlmostCompact)

end AlmostMenger

end Papers.arxiv_2301_13158
