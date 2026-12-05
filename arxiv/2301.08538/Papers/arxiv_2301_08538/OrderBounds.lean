module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eero Hyry, Markus Klemetti, "Finite
   presentation of finitely determined modules", arXiv:2301.08538 (v1),
   https://arxiv.org/abs/2301.08538v1, DOI: https://doi.org/10.1080/00927872.2023.2234034.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Minimal
public import Mathlib.Order.WithBot

/-!
# Order Bounds, Minimal Upper Bounds, and Infinitary Integer Grids

This module develops the order-theoretic foundations for persistence modules over posets with
finite least upper bounds and over the extended integer grid $(\mathbb{Z} \cup \{-\infty\})^n$,
proved under standard Lean axioms.

For an arbitrary partially ordered set `C`, we define minimal upper bounds `mubSet`, maximal
lower bounds `mlbSet`, and the closure operator `hatSet` ($\hat{S}$) taking minimal upper bounds
of finite nonempty subsets. We compare the literal condition that every finite subset has a unique
minimal upper bound (`IsStronglyBoundedAboveLiteral`) against mub-completeness (`IsMubComplete`)
and existence of finite least upper bounds (`HasFiniteLUB`), proving
`HasFiniteLUB C ↔ IsStronglyBoundedAboveLiteral C ∧ IsMubComplete C` and constructing the concrete
counterexample poset `DescendingBoundsPoset` showing that uniqueness of minimal upper bounds alone
neither implies mub-completeness nor makes `hatSet` idempotent.

For join-semilattices with a least element (`[SemilatticeSup C] [OrderBot C]`), we define the
finite supremum `mub`, the bottom-augmented closure `tildeSet` ($\tilde{S}$), and the monotone
approximation map `alphaVal` / `alphaHom` / `alphaFunctor` sending $c$ to
$\mathrm{mub}(S \cap {\downarrow}c)$, and prove idempotence of $\hat{S}$ and invariance of
$\alpha_S$ under replacing $S$ by $\hat{S}$ or $\tilde{S}$.

On the extended integer grid `ExtIntGrid n` ($(\mathbb{Z} \cup \{-\infty\})^n$), we establish
coordinatewise formulas for `mub` and `mlb`, closure properties of finite cartesian subsets
`cartSet` and `extCartSet` (including extended boxes `extBox`), coordinatewise decompositions of
the order morphisms `alphaCart` and `betaCart`, and integer-grid stabilization bounds above any
extended grid point.

## Main declarations

* `Papers.arxiv_2301_08538.mubSet`, `Papers.arxiv_2301_08538.mlbSet`,
  `Papers.arxiv_2301_08538.hatSet`, `Papers.arxiv_2301_08538.tildeSet`: minimal upper bounds,
  maximal lower bounds, and subset closures $\hat{S}$ and $\tilde{S}$.
* `Papers.arxiv_2301_08538.IsStronglyBoundedAboveLiteral`,
  `Papers.arxiv_2301_08538.IsMubComplete`, `Papers.arxiv_2301_08538.HasFiniteLUB`,
  `Papers.arxiv_2301_08538.DescendingBoundsPoset`: comparison of unique-minimal-upper-bound
  posets with mub-complete and finite-LUB posets, plus the descending-chain counterexample.
* `Papers.arxiv_2301_08538.mub`, `Papers.arxiv_2301_08538.alphaVal`,
  `Papers.arxiv_2301_08538.alphaHom`, `Papers.arxiv_2301_08538.alphaFunctor`: finite least
  upper bounds and the poset morphism $\alpha_S \colon C \to \tilde{S}$.
* `Papers.arxiv_2301_08538.IntGrid`, `Papers.arxiv_2301_08538.ExtIntGrid`,
  `Papers.arxiv_2301_08538.intToExtGrid`, `Papers.arxiv_2301_08538.mlb`: integer and extended
  integer grids $\mathbb{Z}^n$ and $\overline{\mathbb{Z}}^n$, canonical embedding, and finite
  greatest lower bounds.
* `Papers.arxiv_2301_08538.cartSet`, `Papers.arxiv_2301_08538.extCartSet`,
  `Papers.arxiv_2301_08538.extBox`, `Papers.arxiv_2301_08538.alphaCart`,
  `Papers.arxiv_2301_08538.betaCart`, `Papers.arxiv_2301_08538.alphaCoord`,
  `Papers.arxiv_2301_08538.betaCoord`: cartesian subsets, extended boxes $\overline{[a, b]}$,
  and coordinatewise decompositions of $\alpha_{\overline{S}}$ and $\beta_S$.
* `Papers.arxiv_2301_08538.exists_intGrid_ge_alphaCart_eq`: finite-grid stabilization witness
  above any $c \in \overline{\mathbb{Z}}^n$ preserving $\alpha_{\overline{S}}$.

## Source correspondence

* Section 2, Notation 2.1: `mubSet`, `hatSet`, `hatSet_eq_biUnion_of_finite`.
* Section 2, Lemma 2.2: `hatSet_hatSet`, `tildeSet_hatSet`,
  `tildeSet_tildeSet`.
* Section 2, Proposition 2.3: `alphaVal_hatSet`, `alphaVal_tildeSet`.
* Section 2, Lemma 2.4: `hatSet_inter_Iic_alphaVal`.
* Section 3, Proposition 3.1: `mub_extIntGrid_apply`,
  `isGreatest_mub_extIntGrid_apply`, `mlb_extIntGrid_apply`, `isLeast_mlb_extIntGrid_apply`.
* Section 3, Example 3.2: `extBox`, `mem_extBox_iff`.
* Section 3, Lemma 3.3: `mub_mem_cartSet`, `mlb_mem_cartSet`,
  `hatSet_extCartSet`, `tildeSet_extCartSet`.
* Section 3, Proposition 3.4: `alphaCart_apply`, `betaCart_apply`.
* Section 3, Proposition 3.5 (`\label{jatkuvuus}`, order-theoretic step):
  `exists_intGrid_ge_alphaCart_eq`, `alphaCart_intToExtGrid_eq_of_mem_Icc`.

## Formalization Notes

* Section 2, p. 3–4 (line 214 and Lemma 2.2 `\label{hattu_pois}` in `arXiv:2301.08538v1`): the
  prose states that having a unique minimal upper bound for every finite subset is equivalent to
  being a join-semilattice with a least element (and implies mub-completeness). In infinite posets
  with descending chains of upper bounds, uniqueness of minimal upper bounds alone does not imply
  mub-completeness or $\hat{\hat{S}} = \hat{S}$; `DescendingBoundsPoset` satisfies
  `IsStronglyBoundedAboveLiteral` while failing `IsMubComplete`, `HasFiniteLUB`, and
  $\hat{\hat{S}} = \hat{S}$ (`hatSet_hatSet_ne_descendingBoundsPoset`). Adding `IsMubComplete`
  restores equivalence with `HasFiniteLUB` (`hasFiniteLUB_iff_literal_and_mubComplete`), i.e.,
  join-semilattices with bottom `[SemilatticeSup C] [OrderBot C]`, on which all Section 2 results
  hold verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2301_08538

open CategoryTheory

universe v

/-! ### Minimal upper bounds, maximal lower bounds, and subset closures -/

section PartialOrder

variable {C : Type v} [PartialOrder C]

/-- The set of minimal upper bounds $\mathrm{mub}(S)$ of a subset $S$ of a poset. -/
def mubSet (S : Set C) : Set C := {x : C | Minimal (· ∈ upperBounds S) x}

/-- Explicit set-builder formula for `mubSet`. -/
theorem mubSet_def (S : Set C) : mubSet S = {x : C | Minimal (· ∈ upperBounds S) x} := rfl

/-- Membership in `mubSet S` means minimality among upper bounds of `S`. -/
@[simp, grind =]
theorem mem_mubSet_iff {S : Set C} {x : C} :
    x ∈ mubSet S ↔ Minimal (· ∈ upperBounds S) x := Iff.rfl

/-- The set of maximal lower bounds $\mathrm{mlb}(S)$ of a subset $S$ of a poset. -/
def mlbSet (S : Set C) : Set C := {x : C | Maximal (· ∈ lowerBounds S) x}

/-- Explicit set-builder formula for `mlbSet`. -/
theorem mlbSet_def (S : Set C) : mlbSet S = {x : C | Maximal (· ∈ lowerBounds S) x} := rfl

/-- Membership in `mlbSet S` means maximality among lower bounds of `S`. -/
@[simp, grind =]
theorem mem_mlbSet_iff {S : Set C} {x : C} :
    x ∈ mlbSet S ↔ Maximal (· ∈ lowerBounds S) x := Iff.rfl

/-- If `x` is a least upper bound of `S`, then `x` is the unique minimal upper bound of `S`. -/
theorem mubSet_eq_singleton_of_isLUB {S : Set C} {x : C} (hx : IsLUB S x) : mubSet S = {x} := by
  ext y
  simp only [mem_mubSet_iff, Minimal, Set.mem_singleton_iff]
  exact ⟨fun hy ↦ le_antisymm (hy.2 hx.1 (hx.2 hy.1)) (hx.2 hy.1),
    fun hy ↦ hy ▸ ⟨hx.1, fun _ hz _ ↦ hx.2 hz⟩⟩

/-- If `x` is a greatest lower bound of `S`, then `x` is the unique maximal lower bound of `S`. -/
theorem mlbSet_eq_singleton_of_isGLB {S : Set C} {x : C} (hx : IsGLB S x) : mlbSet S = {x} := by
  ext y
  simp only [mem_mlbSet_iff, Maximal, Set.mem_singleton_iff]
  exact ⟨fun hy ↦ le_antisymm (hx.2 hy.1) (hy.2 hx.1 (hx.2 hy.1)),
    fun hy ↦ hy ▸ ⟨hx.1, fun _ hz _ ↦ hx.2 hz⟩⟩

/-- Minimal upper bounds of a singleton `{c}` reduce to `{c}`. -/
@[simp]
theorem mubSet_singleton (c : C) : mubSet ({c} : Set C) = {c} :=
  mubSet_eq_singleton_of_isLUB isLUB_singleton

/-- Maximal lower bounds of a singleton `{c}` reduce to `{c}`. -/
@[simp]
theorem mlbSet_singleton (c : C) : mlbSet ({c} : Set C) = {c} :=
  mlbSet_eq_singleton_of_isGLB isGLB_singleton

/-- The closure $\hat{S}$ consisting of minimal upper bounds of finite nonempty subsets of $S$. -/
def hatSet (S : Set C) : Set C :=
  ⋃ (S' : Set C) (_ : S' ⊆ S) (_ : S'.Finite) (_ : S'.Nonempty), mubSet S'

/-- Explicit indexed-union formula for `hatSet`. -/
theorem hatSet_def (S : Set C) :
    hatSet S = ⋃ (S' : Set C) (_ : S' ⊆ S) (_ : S'.Finite) (_ : S'.Nonempty), mubSet S' := rfl

/-- Membership characterization for `hatSet S`. -/
@[simp, grind =]
theorem mem_hatSet_iff {S : Set C} {x : C} :
    x ∈ hatSet S ↔ ∃ S' ⊆ S, S'.Finite ∧ S'.Nonempty ∧ x ∈ mubSet S' := by
  simp only [hatSet, Set.mem_iUnion, exists_prop]

/-- Every subset $S$ is contained in $\hat{S}$ via singleton subsets. -/
theorem self_subset_hatSet {S : Set C} : S ⊆ hatSet S := fun s hs ↦
  mem_hatSet_iff.mpr ⟨{s}, Set.singleton_subset_iff.mpr hs, Set.finite_singleton s,
    Set.singleton_nonempty s, by simp⟩

/-- `hatSet` is monotone with respect to subset inclusion. -/
theorem hatSet_mono {S T : Set C} (hST : S ⊆ T) : hatSet S ⊆ hatSet T := fun _ hx ↦ by
  rcases mem_hatSet_iff.mp hx with ⟨S', hS', hfin, hne, hx⟩
  exact mem_hatSet_iff.mpr ⟨S', hS'.trans hST, hfin, hne, hx⟩

/-- For a finite subset $S$, the finiteness condition on subsets $S' \subseteq S$ in `hatSet S`
is redundant. -/
theorem hatSet_eq_biUnion_of_finite {S : Set C} (hS : S.Finite) :
    hatSet S = ⋃ (S' : Set C) (_ : S' ⊆ S) (_ : S'.Nonempty), mubSet S' := by
  ext x
  simp only [mem_hatSet_iff, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨S', hS', _, hne, hx⟩ ↦ ⟨S', hS', hne, hx⟩,
    fun ⟨S', hS', hne, hx⟩ ↦ ⟨S', hS', hS.subset hS', hne, hx⟩⟩

end PartialOrder

/-! ### Literal unique minimal upper bounds vs. mub-completeness and finite LUBs -/

/-- Literal unique-minimal-upper-bound condition: every finite subset of `C` has a unique minimal
upper bound. -/
def IsStronglyBoundedAboveLiteral (C : Type*) [PartialOrder C] : Prop :=
  ∀ S : Set C, S.Finite → ∃! x : C, x ∈ mubSet S

/-- Unfolding lemma for `IsStronglyBoundedAboveLiteral`. -/
theorem isStronglyBoundedAboveLiteral_def (C : Type*) [PartialOrder C] :
    IsStronglyBoundedAboveLiteral C ↔ ∀ S : Set C, S.Finite → ∃! x : C, x ∈ mubSet S := Iff.rfl

/-- Mub-completeness for finite subsets: every upper bound of a finite subset lies above some
minimal upper bound of that subset. -/
def IsMubComplete (C : Type*) [PartialOrder C] : Prop :=
  ∀ S : Set C, S.Finite → ∀ u ∈ upperBounds S, ∃ m ∈ mubSet S, m ≤ u

/-- Unfolding lemma for `IsMubComplete`. -/
theorem isMubComplete_def (C : Type*) [PartialOrder C] :
    IsMubComplete C ↔ ∀ S : Set C, S.Finite → ∀ u ∈ upperBounds S, ∃ m ∈ mubSet S, m ≤ u :=
  Iff.rfl

/-- Existence of least upper bounds for all finite subsets of `C`. -/
def HasFiniteLUB (C : Type*) [PartialOrder C] : Prop :=
  ∀ S : Set C, S.Finite → ∃ x : C, IsLUB S x

/-- Unfolding lemma for `HasFiniteLUB`. -/
theorem hasFiniteLUB_def (C : Type*) [PartialOrder C] :
    HasFiniteLUB C ↔ ∀ S : Set C, S.Finite → ∃ x : C, IsLUB S x := Iff.rfl

/-- Having least upper bounds for all finite subsets is equivalent to having unique minimal upper
bounds for all finite subsets together with mub-completeness. -/
theorem hasFiniteLUB_iff_literal_and_mubComplete {C : Type*} [PartialOrder C] :
    HasFiniteLUB C ↔ IsStronglyBoundedAboveLiteral C ∧ IsMubComplete C := by
  constructor
  · intro h
    refine ⟨fun S hS ↦ ?_, fun S hS u hu ↦ ?_⟩ <;> rcases h S hS with ⟨x, hx⟩ <;>
      rw [mubSet_eq_singleton_of_isLUB hx]
    · exact ⟨x, rfl, fun _ hy ↦ hy⟩
    · exact ⟨x, rfl, hx.2 hu⟩
  · rintro ⟨hlit, hmub⟩ S hS
    rcases hlit S hS with ⟨x, hx, huniq⟩
    refine ⟨x, hx.1, fun u hu ↦ ?_⟩
    rcases hmub S hS u hu with ⟨m, hm, hmu⟩
    exact huniq m hm ▸ hmu

/-- Any join-semilattice with a least element has least upper bounds for all finite subsets. -/
theorem hasFiniteLUB_of_semilatticeSup_orderBot (C : Type*) [SemilatticeSup C] [OrderBot C] :
    HasFiniteLUB C := fun _ hS ↦
  ⟨hS.toFinset.sup id, by simpa [hS.coe_toFinset] using Finset.isLUB_sup_id (s := hS.toFinset)⟩

/-- Any join-semilattice with a least element satisfies `IsStronglyBoundedAboveLiteral`. -/
theorem isStronglyBoundedAboveLiteral_of_semilatticeSup_orderBot
    (C : Type*) [SemilatticeSup C] [OrderBot C] : IsStronglyBoundedAboveLiteral C :=
  (hasFiniteLUB_iff_literal_and_mubComplete.mp (hasFiniteLUB_of_semilatticeSup_orderBot C)).1

/-- Any join-semilattice with a least element satisfies `IsMubComplete`. -/
theorem isMubComplete_of_semilatticeSup_orderBot (C : Type*) [SemilatticeSup C] [OrderBot C] :
    IsMubComplete C :=
  (hasFiniteLUB_iff_literal_and_mubComplete.mp (hasFiniteLUB_of_semilatticeSup_orderBot C)).2

/-! ### Counterexample poset with an infinite descending chain of upper bounds -/

/-- Counterexample poset with bottom `bot`, incomparable atoms `elA` and `elB`, an isolated
minimal upper bound `elU` of `{elA, elB}`, an infinite descending chain `chain 0 > chain 1 > ...`
of upper bounds above `elA` and `elB` incomparable with `elU`, and top element `top`. -/
inductive DescendingBoundsPoset : Type
  | bot : DescendingBoundsPoset
  | elA : DescendingBoundsPoset
  | elB : DescendingBoundsPoset
  | elU : DescendingBoundsPoset
  | chain (n : ℕ) : DescendingBoundsPoset
  | top : DescendingBoundsPoset
  deriving DecidableEq

/-- Order relation on `DescendingBoundsPoset`. -/
def DescendingBoundsPoset.leRel : DescendingBoundsPoset → DescendingBoundsPoset → Prop
  | .bot, _ => True
  | _, .top => True
  | .elA, .elA | .elA, .elU | .elA, .chain _ => True
  | .elB, .elB | .elB, .elU | .elB, .chain _ => True
  | .elU, .elU => True
  | .chain m, .chain n => n ≤ m
  | _, _ => False

/-- Partial order structure on the counterexample poset `DescendingBoundsPoset`. -/
instance instPartialOrderDescendingBoundsPoset : PartialOrder DescendingBoundsPoset where
  le := DescendingBoundsPoset.leRel
  le_refl x := by cases x <;> simp [DescendingBoundsPoset.leRel]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [DescendingBoundsPoset.leRel]
    omega
  le_antisymm x y := by
    cases x <;> cases y <;> simp [DescendingBoundsPoset.leRel]
    omega

/-- In `DescendingBoundsPoset`, `{elA, elB}` has `elU` as its unique minimal upper bound. -/
theorem mubSet_pair_elA_elB_descendingBoundsPoset :
    mubSet ({.elA, .elB} : Set DescendingBoundsPoset) = {.elU} := by
  ext x
  simp only [mem_mubSet_iff, Minimal, upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hA, hB⟩, hmin⟩
    cases x with
    | bot | elB => cases hA
    | elA => cases hB
    | elU => rfl
    | chain n =>
      have hlt : DescendingBoundsPoset.chain (n + 1) ≤ .chain n :=
        Nat.le_succ n
      have hge : DescendingBoundsPoset.chain n ≤ .chain (n + 1) :=
        hmin (y := .chain (n + 1)) ⟨trivial, trivial⟩ hlt
      change n + 1 ≤ n at hge
      omega
    | top =>
      have hge : DescendingBoundsPoset.top ≤ .elU := hmin (y := .elU) ⟨trivial, trivial⟩ trivial
      cases hge
  · rintro rfl
    refine ⟨⟨trivial, trivial⟩, fun y ⟨hyA, hyB⟩ hyU ↦ ?_⟩
    cases y with
    | bot | elB => cases hyA
    | elA => cases hyB
    | elU => exact trivial
    | chain _ | top => cases hyU

/-- Every finite subset of `DescendingBoundsPoset` has a unique minimal upper bound. -/
theorem isStronglyBoundedAboveLiteral_descendingBoundsPoset :
    IsStronglyBoundedAboveLiteral DescendingBoundsPoset := by
  intro S _hS
  classical
  have top_ge : ∀ x : DescendingBoundsPoset, x ≤ .top := fun x ↦ by
    cases x <;> exact trivial
  have bot_le' : ∀ x : DescendingBoundsPoset, .bot ≤ x := fun _ ↦ trivial
  by_cases htop : DescendingBoundsPoset.top ∈ S
  · rw [mubSet_eq_singleton_of_isLUB ⟨fun x _ ↦ top_ge x, fun _ hu ↦ hu htop⟩]
    exact ⟨.top, rfl, fun _ hy ↦ hy⟩
  by_cases hU : DescendingBoundsPoset.elU ∈ S
  · by_cases hC : ∃ n : ℕ, DescendingBoundsPoset.chain n ∈ S
    · rcases hC with ⟨n, hn⟩
      have hlub : IsLUB S .top := ⟨fun x _ ↦ top_ge x, fun u hu ↦ by
        have h1 := hu hU; have h2 := hu hn
        cases u <;> simp [LE.le, DescendingBoundsPoset.leRel] at h1 h2 ⊢⟩
      rw [mubSet_eq_singleton_of_isLUB hlub]
      exact ⟨.top, rfl, fun _ hy ↦ hy⟩
    · push Not at hC
      have hlub : IsLUB S .elU := ⟨fun x hx ↦ by
        cases x with
        | top => exact False.elim (htop hx)
        | chain n => exact False.elim (hC n hx)
        | _ => exact trivial, fun _ hu ↦ hu hU⟩
      rw [mubSet_eq_singleton_of_isLUB hlub]
      exact ⟨.elU, rfl, fun _ hy ↦ hy⟩
  · by_cases hC : ∃ n : ℕ, DescendingBoundsPoset.chain n ∈ S
    · let n₀ := Nat.find hC
      have hlub : IsLUB S (.chain n₀) := ⟨fun x hx ↦ by
        cases x with
        | bot | elA | elB => exact trivial
        | elU => exact False.elim (hU hx)
        | chain m => exact Nat.find_min' hC hx
        | top => exact False.elim (htop hx), fun _ hu ↦ hu (Nat.find_spec hC)⟩
      rw [mubSet_eq_singleton_of_isLUB hlub]
      exact ⟨.chain n₀, rfl, fun _ hy ↦ hy⟩
    · push Not at hC
      have hsub : ∀ x ∈ S, x = .bot ∨ x = .elA ∨ x = .elB := fun x hx ↦ by
        cases x with
        | bot => exact Or.inl rfl
        | elA => exact Or.inr (Or.inl rfl)
        | elB => exact Or.inr (Or.inr rfl)
        | elU => exact False.elim (hU hx)
        | chain n => exact False.elim (hC n hx)
        | top => exact False.elim (htop hx)
      by_cases hA : DescendingBoundsPoset.elA ∈ S
      · by_cases hB : DescendingBoundsPoset.elB ∈ S
        · have hub : upperBounds S = upperBounds ({.elA, .elB} : Set DescendingBoundsPoset) := by
            ext u
            simp only [upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
              forall_eq, Set.mem_ofPred_eq]
            refine ⟨fun hu ↦ ⟨hu hA, hu hB⟩, fun ⟨huA, huB⟩ x hx ↦ ?_⟩
            rcases hsub x hx with rfl | rfl | rfl
            · exact bot_le' u
            · exact huA
            · exact huB
          have hmub : mubSet S = {.elU} := by
            rw [mubSet_def, hub, ← mubSet_def, mubSet_pair_elA_elB_descendingBoundsPoset]
          rw [hmub]
          exact ⟨.elU, rfl, fun _ hy ↦ hy⟩
        · have hlub : IsLUB S .elA := ⟨fun x hx ↦ by
            rcases hsub x hx with rfl | rfl | rfl
            · exact trivial
            · exact trivial
            · exact False.elim (hB hx), fun _ hu ↦ hu hA⟩
          rw [mubSet_eq_singleton_of_isLUB hlub]
          exact ⟨.elA, rfl, fun _ hy ↦ hy⟩
      · by_cases hB : DescendingBoundsPoset.elB ∈ S
        · have hlub : IsLUB S .elB := ⟨fun x hx ↦ by
            rcases hsub x hx with rfl | rfl | rfl
            · exact trivial
            · exact False.elim (hA hx)
            · exact trivial, fun _ hu ↦ hu hB⟩
          rw [mubSet_eq_singleton_of_isLUB hlub]
          exact ⟨.elB, rfl, fun _ hy ↦ hy⟩
        · have hlub : IsLUB S .bot := ⟨fun x hx ↦ by
            rcases hsub x hx with rfl | rfl | rfl
            · exact trivial
            · exact False.elim (hA hx)
            · exact False.elim (hB hx), fun u _ ↦ bot_le' u⟩
          rw [mubSet_eq_singleton_of_isLUB hlub]
          exact ⟨.bot, rfl, fun _ hy ↦ hy⟩

/-- `DescendingBoundsPoset` is not mub-complete: `chain 0` bounds `{elA, elB}` from above, yet the
unique minimal upper bound `elU` does not lie below `chain 0`. -/
theorem not_isMubComplete_descendingBoundsPoset : ¬ IsMubComplete DescendingBoundsPoset := by
  intro hmub
  have hub : DescendingBoundsPoset.chain 0 ∈
      upperBounds ({.elA, .elB} : Set DescendingBoundsPoset) := by
    rintro x (rfl | rfl) <;> exact trivial
  rcases hmub _ (by simp) (.chain 0) hub with ⟨m, hm, hle⟩
  rw [mubSet_pair_elA_elB_descendingBoundsPoset, Set.mem_singleton_iff] at hm
  subst hm
  cases hle

/-- `DescendingBoundsPoset` does not have least upper bounds for all finite subsets. -/
theorem not_hasFiniteLUB_descendingBoundsPoset : ¬ HasFiniteLUB DescendingBoundsPoset := by
  rw [hasFiniteLUB_iff_literal_and_mubComplete]
  exact fun h ↦ not_isMubComplete_descendingBoundsPoset h.2

/-- For $S = \{\mathrm{elA}, \mathrm{elB}, \mathrm{chain}\,0\}$ in `DescendingBoundsPoset`, `S` is
finite and `top ∈ hatSet (hatSet S)` while `top ∉ hatSet S`, so `hatSet (hatSet S) ≠ hatSet S`. -/
theorem hatSet_hatSet_ne_descendingBoundsPoset :
    let S : Set DescendingBoundsPoset := {.elA, .elB, .chain 0}
    S.Finite ∧ .top ∈ hatSet (hatSet S) ∧ .top ∉ hatSet S ∧ hatSet (hatSet S) ≠ hatSet S := by
  dsimp only
  let S : Set DescendingBoundsPoset := {.elA, .elB, .chain 0}
  have hU_mem : DescendingBoundsPoset.elU ∈ hatSet S := by
    rw [mem_hatSet_iff]
    refine ⟨{.elA, .elB}, fun x hx ↦ ?_, by simp, by simp, ?_⟩
    · rcases hx with rfl | rfl <;> simp [S]
    · rw [mubSet_pair_elA_elB_descendingBoundsPoset]; rfl
  have hc0_mem : DescendingBoundsPoset.chain 0 ∈ hatSet S := self_subset_hatSet (by simp [S])
  have htop_mem : DescendingBoundsPoset.top ∈ hatSet (hatSet S) := by
    rw [mem_hatSet_iff]
    refine ⟨{.elU, .chain 0}, fun x hx ↦ ?_, by simp, by simp, ?_⟩
    · rcases hx with rfl | rfl
      · exact hU_mem
      · exact hc0_mem
    · have hlub : IsLUB ({.elU, .chain 0} : Set DescendingBoundsPoset) .top :=
        ⟨fun x _ ↦ by cases x <;> exact trivial, fun u hu ↦ by
          have h1 : DescendingBoundsPoset.elU ≤ u := hu (by simp)
          have h2 : DescendingBoundsPoset.chain 0 ≤ u := hu (by simp)
          cases u <;> simp [LE.le, DescendingBoundsPoset.leRel] at h1 h2 ⊢⟩
      rw [mubSet_eq_singleton_of_isLUB hlub]; rfl
  have htop_not_mem : DescendingBoundsPoset.top ∉ hatSet S := by
    rw [mem_hatSet_iff]
    rintro ⟨S', hS', _, _, hmin⟩
    have hc0_ub : DescendingBoundsPoset.chain 0 ∈ upperBounds S' := fun x hx ↦ by
      have hxS : x ∈ S := hS' hx
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
      rcases hxS with rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact le_rfl
    have hge : DescendingBoundsPoset.top ≤ .chain 0 := hmin.2 hc0_ub trivial
    cases hge
  exact ⟨by simp, htop_mem, htop_not_mem, fun heq ↦ htop_not_mem (heq ▸ htop_mem)⟩

/-- On $S = \{\mathrm{elA}, \mathrm{elB}, \mathrm{chain}\,0\}$ in `DescendingBoundsPoset`, taking
the unique minimal upper bound of $S \cap {\downarrow}c$ sends `chain 1` to `elU` and `chain 0` to
`chain 0`, violating both deflationarity (`¬ elU ≤ chain 1`) and monotonicity (`chain 1 ≤ chain 0`
yet `¬ elU ≤ chain 0`). -/
theorem literal_alpha_not_monotone_descendingBoundsPoset :
    let S : Set DescendingBoundsPoset := {.elA, .elB, .chain 0}
    mubSet (S ∩ Set.Iic (.chain 1)) = {.elU} ∧
      mubSet (S ∩ Set.Iic (.chain 0)) = {.chain 0} ∧
      DescendingBoundsPoset.chain 1 ≤ .chain 0 ∧
      ¬ DescendingBoundsPoset.elU ≤ .chain 1 ∧
      ¬ DescendingBoundsPoset.elU ≤ .chain 0 := by
  dsimp only
  let S : Set DescendingBoundsPoset := {.elA, .elB, .chain 0}
  have h1 : S ∩ Set.Iic (.chain 1) = {.elA, .elB} := by
    ext x
    simp only [S, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iic]
    constructor
    · rintro ⟨rfl | rfl | rfl, hle⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · change 1 ≤ 0 at hle; omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, trivial⟩
      · exact ⟨Or.inr (Or.inl rfl), trivial⟩
  have h0 : IsLUB (S ∩ Set.Iic (.chain 0)) (.chain 0) :=
    ⟨fun _ hx ↦ hx.2, fun _ hu ↦ hu ⟨by simp [S], Set.mem_Iic.mpr le_rfl⟩⟩
  refine ⟨h1 ▸ mubSet_pair_elA_elB_descendingBoundsPoset, mubSet_eq_singleton_of_isLUB h0, ?_,
    ?_, ?_⟩
  · exact Nat.zero_le 1
  · intro h; cases h
  · intro h; cases h

/-! ### Join-semilattices with bottom: `mub`, `tildeSet`, and the morphism `alpha` -/

section TildeSet

variable {C : Type v} [PartialOrder C] [OrderBot C]

/-- The bottom-augmented closure $\tilde{S} := \hat{S} \cup \{\bot\}$. -/
def tildeSet (S : Set C) : Set C := hatSet S ∪ {⊥}

/-- Explicit union formula for `tildeSet`. -/
theorem tildeSet_def (S : Set C) : tildeSet S = hatSet S ∪ {⊥} := rfl

/-- Membership characterization for `tildeSet S`. -/
@[simp, grind =]
theorem mem_tildeSet_iff {S : Set C} {x : C} : x ∈ tildeSet S ↔ x ∈ hatSet S ∨ x = ⊥ := by
  simp only [tildeSet, Set.mem_union, Set.mem_singleton_iff]

/-- The least element `⊥` always belongs to `tildeSet S`. -/
theorem bot_mem_tildeSet {S : Set C} : (⊥ : C) ∈ tildeSet S := Or.inr rfl

/-- `hatSet S` is contained in `tildeSet S`. -/
theorem hatSet_subset_tildeSet {S : Set C} : hatSet S ⊆ tildeSet S := Set.subset_union_left

/-- Every subset `S` is contained in `tildeSet S`. -/
theorem self_subset_tildeSet {S : Set C} : S ⊆ tildeSet S :=
  self_subset_hatSet.trans hatSet_subset_tildeSet

end TildeSet

section SemilatticeSupOrderBot

variable {C : Type v} [SemilatticeSup C] [OrderBot C]

/-- The unique minimal upper bound (least upper bound) of a finite subset `S` of a join-semilattice
with least element. -/
noncomputable def mub (S : Set C) (hS : S.Finite) : C := hS.toFinset.sup id

/-- Explicit `Finset.sup` formula for `mub`. -/
theorem mub_def (S : Set C) (hS : S.Finite) : mub S hS = hS.toFinset.sup id := rfl

/-- `mub S hS` is the least upper bound of `S`. -/
theorem isLUB_mub {S : Set C} (hS : S.Finite) : IsLUB S (mub S hS) := by
  simpa [mub, hS.coe_toFinset] using Finset.isLUB_sup_id (s := hS.toFinset)

/-- `mub` depends only on the underlying set `S`. -/
theorem mub_congr {S T : Set C} (hS : S.Finite) (hT : T.Finite) (h : S = T) :
    mub S hS = mub T hT :=
  (isLUB_mub hS).unique (h ▸ isLUB_mub hT)

/-- For a finite subset `S`, `mubSet S` is the singleton `{mub S hS}`. -/
theorem mubSet_eq_singleton_mub {S : Set C} (hS : S.Finite) : mubSet S = {mub S hS} :=
  mubSet_eq_singleton_of_isLUB (isLUB_mub hS)

/-- Universal upper-bound property of `mub`. -/
@[simp, grind =]
theorem mub_le_iff {S : Set C} (hS : S.Finite) {c : C} :
    mub S hS ≤ c ↔ ∀ s ∈ S, s ≤ c :=
  isLUB_le_iff (isLUB_mub hS)

/-- Every element of `S` lies below `mub S hS`. -/
theorem le_mub {S : Set C} (hS : S.Finite) {s : C} (hs : s ∈ S) : s ≤ mub S hS :=
  (isLUB_mub hS).1 hs

/-- The minimal upper bound of the empty set is `⊥`. -/
@[simp]
theorem mub_empty {hS : (∅ : Set C).Finite} : mub (∅ : Set C) hS = ⊥ := by simp [mub]

/-- The minimal upper bound of a singleton `{c}` is `c`. -/
@[simp]
theorem mub_singleton (c : C) {hS : ({c} : Set C).Finite} : mub ({c} : Set C) hS = c := by
  simp [mub]

/-- `mub` converts finite unions into binary joins. -/
theorem mub_union {S T : Set C} (hS : S.Finite) (hT : T.Finite) :
    mub (S ∪ T) (hS.union hT) = mub S hS ⊔ mub T hT := by
  apply le_antisymm
  · rw [mub_le_iff]
    rintro x (hx | hx)
    · exact (le_mub hS hx).trans le_sup_left
    · exact (le_mub hT hx).trans le_sup_right
  · exact sup_le ((mub_le_iff hS).mpr fun _ hx ↦ le_mub (hS.union hT) (Or.inl hx))
      ((mub_le_iff hT).mpr fun _ hx ↦ le_mub (hS.union hT) (Or.inr hx))

/-- Inserting `⊥` into a finite subset does not change `mub`. -/
@[simp]
theorem mub_insert_bot {S : Set C} (hS : S.Finite) :
    mub (insert (⊥ : C) S) (hS.insert ⊥) = mub S hS := by
  apply le_antisymm
  · rw [mub_le_iff]
    rintro x (rfl | hx)
    · exact bot_le
    · exact le_mub hS hx
  · exact (mub_le_iff hS).mpr fun _ hx ↦ le_mub (hS.insert ⊥) (Set.mem_insert_of_mem _ hx)

/-- Monotonicity of `mub` with respect to subset inclusion. -/
theorem mub_mono {S T : Set C} (hS : S.Finite) (hT : T.Finite) (hST : S ⊆ T) :
    mub S hS ≤ mub T hT :=
  (mub_le_iff hS).mpr fun _ hs ↦ le_mub hT (hST hs)

/-- Membership in `hatSet S` is equivalent to being `mub S' hS'` for a finite nonempty subset
`S' ⊆ S`. -/
theorem mem_hatSet_iff_exists_mub {S : Set C} {x : C} :
    x ∈ hatSet S ↔ ∃ (S' : Set C) (hS' : S'.Finite), S' ⊆ S ∧ S'.Nonempty ∧ x = mub S' hS' := by
  rw [mem_hatSet_iff]
  constructor
  · rintro ⟨S', hS', hfin, hne, hx⟩
    rw [mubSet_eq_singleton_mub hfin, Set.mem_singleton_iff] at hx
    exact ⟨S', hfin, hS', hne, hx⟩
  · rintro ⟨S', hfin, hS', hne, rfl⟩
    refine ⟨S', hS', hfin, hne, ?_⟩
    rw [mubSet_eq_singleton_mub hfin]; rfl

/-- If `S` is finite, then `hatSet S` is finite. -/
theorem hatSet_finite {S : Set C} (hS : S.Finite) : (hatSet S).Finite := by
  refine ((Finset.finite_toSet hS.toFinset.powerset).image fun T : Finset C ↦ T.sup id).subset ?_
  intro x hx
  rcases mem_hatSet_iff_exists_mub.mp hx with ⟨S', hS', hsub, _, rfl⟩
  refine ⟨hS'.toFinset, ?_, rfl⟩
  simp only [Finset.coe_powerset, Set.mem_preimage, hS'.coe_toFinset, hS.coe_toFinset]
  exact hsub

/-- If `S` is finite, then `tildeSet S` is finite. -/
theorem tildeSet_finite {S : Set C} (hS : S.Finite) : (tildeSet S).Finite :=
  (hatSet_finite hS).union (Set.finite_singleton ⊥)

/-- General idempotence helper for `hatSet`. -/
private theorem hatSet_idem_aux (S : Set C) : hatSet (hatSet S) = hatSet S := by
  apply Set.Subset.antisymm _ self_subset_hatSet
  intro x hx
  rw [mem_hatSet_iff_exists_mub] at hx ⊢
  rcases hx with ⟨T, hT, hTsub, hTne, rfl⟩
  classical
  have hex : ∀ t : ↥T, ∃ (U : Set C) (hU : U.Finite), U ⊆ S ∧ U.Nonempty ∧ t.1 = mub U hU := by
    intro ⟨t, ht⟩
    rcases mem_hatSet_iff_exists_mub.mp (hTsub ht) with ⟨U, hU, hUS, hUne, htU⟩
    exact ⟨U, hU, hUS, hUne, htU⟩
  choose U hUfin hUS hUne hUt using hex
  have : Finite ↥T := hT.to_subtype
  let W : Set C := ⋃ t : ↥T, U t
  have hWfin : W.Finite := Set.finite_iUnion hUfin
  rcases hTne with ⟨t₀, ht₀⟩
  rcases hUne ⟨t₀, ht₀⟩ with ⟨u₀, hu₀⟩
  refine ⟨W, hWfin, Set.iUnion_subset hUS, ⟨u₀, Set.mem_iUnion.mpr ⟨⟨t₀, ht₀⟩, hu₀⟩⟩,
    le_antisymm ?_ ?_⟩
  · rw [mub_le_iff]
    intro t ht
    have ht_eq : t = mub (U ⟨t, ht⟩) (hUfin ⟨t, ht⟩) := hUt ⟨t, ht⟩
    rw [ht_eq]
    exact mub_mono (hUfin ⟨t, ht⟩) hWfin (Set.subset_iUnion U ⟨t, ht⟩)
  · rw [mub_le_iff]
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨⟨t, ht⟩, hwU⟩
    exact (le_mub (hUfin ⟨t, ht⟩) hwU).trans (hUt ⟨t, ht⟩ ▸ le_mub hT ht)

/-- For any finite subset `S`, taking minimal upper bounds of nonempty subsets is idempotent:
$\hat{\hat{S}} = \hat{S}$. -/
theorem hatSet_hatSet {S : Set C} (hS : S.Finite) : hatSet (hatSet S) = hatSet S := by
  apply Set.Subset.antisymm _ self_subset_hatSet
  rw [hatSet_eq_biUnion_of_finite (hatSet_finite hS)]
  intro x hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  rcases hx with ⟨T, hTsub, hTne, hxT⟩
  have hT : T.Finite := (hatSet_finite hS).subset hTsub
  exact hatSet_idem_aux S ▸ mem_hatSet_iff.mpr ⟨T, hTsub, hT, hTne, hxT⟩

/-- Inserting `⊥` into `S` turns `hatSet` into `tildeSet S`. -/
@[simp]
theorem hatSet_insert_bot {S : Set C} : hatSet (insert (⊥ : C) S) = tildeSet S := by
  ext x
  simp only [mem_hatSet_iff_exists_mub, mem_tildeSet_iff]
  constructor
  · rintro ⟨T, hT, hTsub, _, rfl⟩
    by_cases hdiff : (T \ {⊥}).Nonempty
    · left
      have hfin' : (T \ {⊥}).Finite := hT.sdiff
      have hsub' : T \ {⊥} ⊆ S := fun y hy ↦
        (hTsub hy.1).elim (fun h ↦ False.elim (hy.2 h)) id
      refine ⟨T \ {⊥}, hfin', hsub', hdiff, le_antisymm ?_ (mub_mono hfin' hT Set.sdiff_subset)⟩
      rw [mub_le_iff]
      intro y hy
      by_cases hyb : y = ⊥
      · subst hyb; exact bot_le
      · exact le_mub hfin' ⟨hy, hyb⟩
    · right
      refine le_antisymm ((mub_le_iff hT).mpr fun y hy ↦ ?_) bot_le
      by_contra hne
      exact hdiff ⟨y, hy, fun hb ↦ hne (Set.mem_singleton_iff.mp hb).le⟩
  · rintro (⟨T, hT, hTsub, hTne, rfl⟩ | rfl)
    · exact ⟨T, hT, hTsub.trans (Set.subset_insert ⊥ S), hTne, rfl⟩
    · exact ⟨{⊥}, Set.finite_singleton ⊥,
        Set.singleton_subset_iff.mpr (Set.mem_insert ⊥ S), Set.singleton_nonempty ⊥, by simp⟩

/-- Inserting `⊥` into `S` leaves `tildeSet` unchanged. -/
@[simp]
theorem tildeSet_insert_bot {S : Set C} : tildeSet (insert (⊥ : C) S) = tildeSet S := by
  ext x; simp [tildeSet_def, hatSet_insert_bot]

/-- `tildeSet` of `hatSet S` equals `tildeSet S`. -/
@[simp]
theorem tildeSet_hatSet {S : Set C} : tildeSet (hatSet S) = tildeSet S := by
  rw [tildeSet_def, hatSet_idem_aux, ← tildeSet_def]

/-- `hatSet` of `tildeSet S` equals `tildeSet S`. -/
@[simp]
theorem hatSet_tildeSet {S : Set C} : hatSet (tildeSet S) = tildeSet S := by
  have heq : tildeSet S = insert (⊥ : C) (hatSet S) := by
    rw [tildeSet_def, Set.union_comm, Set.singleton_union]
  rw [heq, hatSet_insert_bot, tildeSet_hatSet, ← heq]

/-- `tildeSet` is idempotent: $\tilde{\tilde{S}} = \tilde{S}$. -/
@[simp]
theorem tildeSet_tildeSet {S : Set C} : tildeSet (tildeSet S) = tildeSet S := by
  rw [tildeSet_def, hatSet_tildeSet,
    Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr bot_mem_tildeSet)]

/-- The underlying order-theoretic map $\alpha_S(c) := \mathrm{mub}(S \cap {\downarrow}c)$. -/
noncomputable def alphaVal (S : Set C) (hS : S.Finite) (c : C) : C :=
  mub (S ∩ Set.Iic c) (hS.inter_of_left _)

/-- Explicit definition of `alphaVal`. -/
theorem alphaVal_def (S : Set C) (hS : S.Finite) (c : C) :
    alphaVal S hS c = mub (S ∩ Set.Iic c) (hS.inter_of_left _) := rfl

/-- Universal upper-bound characterization of `alphaVal S hS c`. -/
@[simp, grind =]
theorem alphaVal_le_iff {S : Set C} (hS : S.Finite) {c d : C} :
    alphaVal S hS c ≤ d ↔ ∀ s ∈ S, s ≤ c → s ≤ d := by
  simp [alphaVal, mub_le_iff]

/-- Every element of `S` below `c` lies below `alphaVal S hS c`. -/
theorem le_alphaVal {S : Set C} (hS : S.Finite) {s c : C} (hs : s ∈ S) (hsc : s ≤ c) :
    s ≤ alphaVal S hS c :=
  le_mub (hS.inter_of_left _) ⟨hs, Set.mem_Iic.mpr hsc⟩

/-- If `S ∩ Set.Iic c` is nonempty, then `alphaVal S hS c` belongs to `hatSet S`. -/
theorem alphaVal_mem_hatSet_of_nonempty {S : Set C} (hS : S.Finite) {c : C}
    (hne : (S ∩ Set.Iic c).Nonempty) : alphaVal S hS c ∈ hatSet S :=
  mem_hatSet_iff_exists_mub.mpr ⟨S ∩ Set.Iic c, hS.inter_of_left _, Set.inter_subset_left, hne, rfl⟩

/-- If `S ∩ Set.Iic c` is empty, then `alphaVal S hS c = ⊥`. -/
theorem alphaVal_eq_bot_of_inter_Iic_eq_empty {S : Set C} (hS : S.Finite) {c : C}
    (hemp : S ∩ Set.Iic c = ∅) : alphaVal S hS c = ⊥ := by
  rw [alphaVal, mub_congr (hS.inter_of_left _) Set.finite_empty hemp, mub_empty]

/-- For every `c`, `alphaVal S hS c` belongs to `tildeSet S`. -/
theorem alphaVal_mem_tildeSet {S : Set C} (hS : S.Finite) (c : C) :
    alphaVal S hS c ∈ tildeSet S := by
  rcases (S ∩ Set.Iic c).eq_empty_or_nonempty with hemp | hne
  · exact mem_tildeSet_iff.mpr (Or.inr (alphaVal_eq_bot_of_inter_Iic_eq_empty hS hemp))
  · exact hatSet_subset_tildeSet (alphaVal_mem_hatSet_of_nonempty hS hne)

/-- `alphaVal S hS` is deflationary: $\alpha_S(c) \le c$. -/
theorem alphaVal_le {S : Set C} (hS : S.Finite) (c : C) : alphaVal S hS c ≤ c :=
  (alphaVal_le_iff hS).mpr fun _ _ hsc ↦ hsc

/-- `alphaVal S hS` is monotone. -/
theorem monotone_alphaVal {S : Set C} (hS : S.Finite) : Monotone (alphaVal S hS) := fun _ _ hcd ↦
  mub_mono (hS.inter_of_left _) (hS.inter_of_left _)
    (Set.inter_subset_inter_right S (Set.Iic_subset_Iic.mpr hcd))

/-- `alphaVal S hS` fixes every element of `hatSet S`. -/
theorem alphaVal_eq_self_of_mem_hatSet {S : Set C} (hS : S.Finite) {c : C} (hc : c ∈ hatSet S) :
    alphaVal S hS c = c := by
  apply le_antisymm (alphaVal_le hS c)
  rcases mem_hatSet_iff_exists_mub.mp hc with ⟨S', hS', hsub, _, rfl⟩
  exact (mub_le_iff hS').mpr fun _ hs ↦ le_alphaVal hS (hsub hs) (le_mub hS' hs)

/-- `alphaVal S hS` fixes every element of `tildeSet S`. -/
theorem alphaVal_eq_self_of_mem_tildeSet {S : Set C} (hS : S.Finite) {c : C}
    (hc : c ∈ tildeSet S) : alphaVal S hS c = c := by
  rcases mem_tildeSet_iff.mp hc with hc | rfl
  · exact alphaVal_eq_self_of_mem_hatSet hS hc
  · exact le_antisymm (alphaVal_le hS ⊥) bot_le

/-- `alphaVal S hS` is idempotent. -/
@[simp]
theorem alphaVal_idem {S : Set C} (hS : S.Finite) (c : C) :
    alphaVal S hS (alphaVal S hS c) = alphaVal S hS c :=
  alphaVal_eq_self_of_mem_tildeSet hS (alphaVal_mem_tildeSet hS c)

/-- Elements of `S` below `alphaVal S hS c` coincide with elements of `S` below `c`. -/
@[simp]
theorem inter_Iic_alphaVal {S : Set C} (hS : S.Finite) (c : C) :
    S ∩ Set.Iic (alphaVal S hS c) = S ∩ Set.Iic c := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_Iic]
  exact ⟨fun ⟨hs, hle⟩ ↦ ⟨hs, hle.trans (alphaVal_le hS c)⟩,
    fun ⟨hs, hle⟩ ↦ ⟨hs, le_alphaVal hS hs hle⟩⟩

/-- Equality of downset intersections with `S` implies equality of `alphaVal S hS`. -/
theorem inter_Iic_eq_imp_alphaVal_eq {S : Set C} (hS : S.Finite) {c d : C}
    (h : S ∩ Set.Iic c = S ∩ Set.Iic d) : alphaVal S hS c = alphaVal S hS d :=
  mub_congr (hS.inter_of_left _) (hS.inter_of_left _) h

/-- `alphaVal S hS c = alphaVal S hS d` holds if and only if `S ∩ Set.Iic c = S ∩ Set.Iic d`. -/
theorem alphaVal_eq_iff_inter_Iic_eq {S : Set C} (hS : S.Finite) {c d : C} :
    alphaVal S hS c = alphaVal S hS d ↔ S ∩ Set.Iic c = S ∩ Set.Iic d := by
  refine ⟨fun h ↦ ?_, inter_Iic_eq_imp_alphaVal_eq hS⟩
  rw [← inter_Iic_alphaVal hS c, h, inter_Iic_alphaVal hS d]

/-- Inserting `⊥` into `S` does not change `alphaVal`. -/
@[simp]
theorem alphaVal_insert_bot {S : Set C} (hS : S.Finite) (c : C) :
    alphaVal (insert (⊥ : C) S) (hS.insert ⊥) c = alphaVal S hS c := by
  have heq : insert (⊥ : C) S ∩ Set.Iic c = insert (⊥ : C) (S ∩ Set.Iic c) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_Iic]
    exact ⟨fun ⟨hx, hle⟩ ↦ hx.elim Or.inl fun hxS ↦ Or.inr ⟨hxS, hle⟩,
      fun hx ↦ hx.elim (fun hxb ↦ ⟨Or.inl hxb, hxb ▸ bot_le⟩) fun ⟨hxS, hle⟩ ↦ ⟨Or.inr hxS, hle⟩⟩
  rw [alphaVal, mub_congr ((hS.insert ⊥).inter_of_left _) ((hS.inter_of_left _).insert ⊥) heq,
    mub_insert_bot (hS.inter_of_left _), ← alphaVal]

/-- Bundled monotone map $\alpha_S \colon C \to \tilde{S}$. -/
noncomputable def alphaHom (S : Set C) (hS : S.Finite) : C →o ↥(tildeSet S) where
  toFun c := ⟨alphaVal S hS c, by exact alphaVal_mem_tildeSet hS c⟩
  monotone' := by exact monotone_alphaVal hS

/-- Coercion of `alphaHom S hS c` to `C` equals `alphaVal S hS c`. -/
@[simp, grind =]
theorem coe_alphaHom_apply (S : Set C) (hS : S.Finite) (c : C) :
    ((alphaHom S hS c : ↥(tildeSet S)) : C) = alphaVal S hS c := rfl

/-- Preorder functor $\alpha_S \colon C \to \tilde{S}$ associated to `alphaHom S hS`. -/
noncomputable def alphaFunctor (S : Set C) (hS : S.Finite) : C ⥤ ↥(tildeSet S) :=
  (alphaHom S hS).monotone.functor

/-- Object action of `alphaFunctor S hS`. -/
@[simp, grind =]
theorem alphaFunctor_obj (S : Set C) (hS : S.Finite) (c : C) :
    (alphaFunctor S hS).obj c = alphaHom S hS c := rfl

/-- Replacing a finite subset `S` by `hatSet S` leaves `alphaVal` unchanged:
$\alpha_{\hat{S}} = \alpha_S$. -/
theorem alphaVal_hatSet {S : Set C} (hS : S.Finite) :
    alphaVal (hatSet S) (hatSet_finite hS) = alphaVal S hS := by
  ext c
  apply le_antisymm
  · rw [alphaVal_le_iff]
    intro x hx hxc
    rcases mem_hatSet_iff_exists_mub.mp hx with ⟨S', hS', hsub, _, rfl⟩
    exact (mub_le_iff hS').mpr fun _ hs ↦ le_alphaVal hS (hsub hs) ((le_mub hS' hs).trans hxc)
  · exact mub_mono (hS.inter_of_left _) ((hatSet_finite hS).inter_of_left _)
      (Set.inter_subset_inter_left _ self_subset_hatSet)

/-- Replacing a finite subset `S` by `tildeSet S` leaves `alphaVal` unchanged:
$\alpha_{\tilde{S}} = \alpha_S$. -/
theorem alphaVal_tildeSet {S : Set C} (hS : S.Finite) :
    alphaVal (tildeSet S) (tildeSet_finite hS) = alphaVal S hS := by
  ext c
  have heq : tildeSet S = insert (⊥ : C) (hatSet S) := by
    rw [tildeSet_def, Set.union_comm, Set.singleton_union]
  have hcongr : alphaVal (tildeSet S) (tildeSet_finite hS) c =
      alphaVal (insert (⊥ : C) (hatSet S)) ((hatSet_finite hS).insert ⊥) c :=
    mub_congr _ _ (by rw [heq])
  rw [hcongr, alphaVal_insert_bot (hatSet_finite hS), alphaVal_hatSet hS]

/-- Downset intersections of `hatSet S` with `alphaVal S hS c` and with `c` coincide:
$\hat{S} \cap {\downarrow}\alpha_S(c) = \hat{S} \cap {\downarrow}c$. -/
theorem hatSet_inter_Iic_alphaVal {S : Set C} (hS : S.Finite) (c : C) :
    hatSet S ∩ Set.Iic (alphaVal S hS c) = hatSet S ∩ Set.Iic c := by
  rw [← congr_fun (alphaVal_hatSet hS) c]
  exact inter_Iic_alphaVal (hatSet_finite hS) c

end SemilatticeSupOrderBot

/-! ### Extended integer grids $\overline{\mathbb{Z}}^n$, `mlb`, and coordinatewise bounds -/

/-- The $n$-dimensional integer grid $\mathbb{Z}^n$. -/
abbrev IntGrid (n : ℕ) : Type := Fin n → ℤ

/-- The $n$-dimensional extended integer grid
$\overline{\mathbb{Z}}^n = (\mathbb{Z} \cup \{-\infty\})^n$. -/
abbrev ExtIntGrid (n : ℕ) : Type := Fin n → WithBot ℤ

/-- Canonical order-preserving embedding $\mathbb{Z}^n \hookrightarrow \overline{\mathbb{Z}}^n$. -/
def intToExtGrid (n : ℕ) : IntGrid n →o ExtIntGrid n where
  toFun d i := (d i : WithBot ℤ)
  monotone' _ _ hcd i := by exact WithBot.coe_le_coe.mpr (hcd i)

/-- Coordinatewise evaluation of `intToExtGrid`. -/
@[simp, grind =]
theorem intToExtGrid_apply (n : ℕ) (d : IntGrid n) (i : Fin n) :
    intToExtGrid n d i = (d i : WithBot ℤ) := rfl

/-- `intToExtGrid n` reflects and preserves order. -/
@[simp, grind =]
theorem intToExtGrid_le_iff {n : ℕ} {c d : IntGrid n} :
    intToExtGrid n c ≤ intToExtGrid n d ↔ c ≤ d :=
  ⟨fun h i ↦ WithBot.coe_le_coe.mp (h i), fun h i ↦ WithBot.coe_le_coe.mpr (h i)⟩

/-- `intToExtGrid n` is injective. -/
theorem intToExtGrid_injective (n : ℕ) : Function.Injective (intToExtGrid n) :=
  fun _ _ h ↦ funext fun i ↦ WithBot.coe_injective (congr_fun h i)

/-- The unique maximal lower bound (greatest lower bound) $\mathrm{mlb}(S)$ of a finite nonempty
subset $S \subseteq \overline{\mathbb{Z}}^n$. -/
noncomputable def mlb {n : ℕ} (S : Set (ExtIntGrid n)) (hS : S.Finite) (hne : S.Nonempty) :
    ExtIntGrid n :=
  hS.toFinset.inf' (hS.toFinset_nonempty.mpr hne) id

/-- Explicit `Finset.inf'` formula for `mlb`. -/
theorem mlb_def {n : ℕ} (S : Set (ExtIntGrid n)) (hS : S.Finite) (hne : S.Nonempty) :
    mlb S hS hne = hS.toFinset.inf' (hS.toFinset_nonempty.mpr hne) id := rfl

/-- `mlb S hS hne` is the greatest lower bound of `S`. -/
theorem isGLB_mlb {n : ℕ} {S : Set (ExtIntGrid n)} (hS : S.Finite) (hne : S.Nonempty) :
    IsGLB S (mlb S hS hne) := by
  simpa [mlb, hS.coe_toFinset] using
    Finset.isGLB_inf' (s := hS.toFinset) (hS.toFinset_nonempty.mpr hne)

/-- `mlb` depends only on the underlying set `S`. -/
theorem mlb_congr {n : ℕ} {S T : Set (ExtIntGrid n)} (hS : S.Finite) (hSne : S.Nonempty)
    (hT : T.Finite) (hTne : T.Nonempty) (h : S = T) : mlb S hS hSne = mlb T hT hTne :=
  (isGLB_mlb hS hSne).unique (h ▸ isGLB_mlb hT hTne)

/-- For a finite nonempty subset `S` of `ExtIntGrid n`, `mlbSet S` is `{mlb S hS hne}`. -/
theorem mlbSet_eq_singleton_mlb {n : ℕ} {S : Set (ExtIntGrid n)} (hS : S.Finite)
    (hne : S.Nonempty) : mlbSet S = {mlb S hS hne} :=
  mlbSet_eq_singleton_of_isGLB (isGLB_mlb hS hne)

/-- Universal lower-bound characterization of `mlb`. -/
@[simp, grind =]
theorem le_mlb_iff {n : ℕ} {S : Set (ExtIntGrid n)} (hS : S.Finite) (hne : S.Nonempty)
    {c : ExtIntGrid n} : c ≤ mlb S hS hne ↔ ∀ s ∈ S, c ≤ s :=
  le_isGLB_iff (isGLB_mlb hS hne)

/-- `mlb S hS hne` lies below every element of `S`. -/
theorem mlb_le {n : ℕ} {S : Set (ExtIntGrid n)} (hS : S.Finite) (hne : S.Nonempty)
    {s : ExtIntGrid n} (hs : s ∈ S) : mlb S hS hne ≤ s :=
  (isGLB_mlb hS hne).1 hs

/-- Antitonicity of `mlb` with respect to subset inclusion. -/
theorem mlb_anti {n : ℕ} {S T : Set (ExtIntGrid n)} (hS : S.Finite) (hSne : S.Nonempty)
    (hT : T.Finite) (hTne : T.Nonempty) (hST : S ⊆ T) : mlb T hT hTne ≤ mlb S hS hSne :=
  (le_mlb_iff hS hSne).mpr fun _ hs ↦ mlb_le hT hTne (hST hs)

/-- For a finite nonempty subset $S \subseteq \overline{\mathbb{Z}}^n$, `(mub S hS) i` is the
greatest element of the $i$-th coordinate projection $p_i(S)$. -/
theorem isGreatest_mub_extIntGrid_apply {n : ℕ} {S : Set (ExtIntGrid n)} (hS : S.Finite)
    (hne : S.Nonempty) (i : Fin n) :
    IsGreatest ((fun x : ExtIntGrid n ↦ x i) '' S) (mub S hS i) := by
  have hfn : hS.toFinset.Nonempty := hS.toFinset_nonempty.mpr hne
  have heq : mub S hS i = (hS.toFinset.image fun x : ExtIntGrid n ↦ x i).max' (hfn.image _) := by
    rw [mub_def, Finset.sup_apply, ← Finset.sup'_eq_sup hfn]
    change hS.toFinset.sup' hfn (id ∘ fun x : ExtIntGrid n ↦ x i) = _
    rw [Finset.sup'_comp_eq_image hfn id, ← Finset.max'_eq_sup']
  rw [heq]
  simpa [hS.coe_toFinset] using
    Finset.isGreatest_max' (hS.toFinset.image fun x : ExtIntGrid n ↦ x i) (hfn.image _)

/-- Coordinatewise `Finset.max'` formula for `mub` of a finite nonempty subset of
$\overline{\mathbb{Z}}^n$. -/
theorem mub_extIntGrid_apply {n : ℕ} {S : Set (ExtIntGrid n)} (hS : S.Finite) (hne : S.Nonempty)
    (i : Fin n) :
    mub S hS i =
      (hS.image fun x : ExtIntGrid n ↦ x i).toFinset.max'
        ((hS.image fun x : ExtIntGrid n ↦ x i).toFinset_nonempty.mpr (hne.image _)) :=
  (isGreatest_mub_extIntGrid_apply hS hne i).unique <| by
    simpa using Finset.isGreatest_max' (hS.image fun x : ExtIntGrid n ↦ x i).toFinset
      ((hS.image fun x : ExtIntGrid n ↦ x i).toFinset_nonempty.mpr (hne.image _))

/-- For a finite nonempty subset $S \subseteq \overline{\mathbb{Z}}^n$, `(mlb S hS hne) i` is the
least element of the $i$-th coordinate projection $p_i(S)$. -/
theorem isLeast_mlb_extIntGrid_apply {n : ℕ} {S : Set (ExtIntGrid n)} (hS : S.Finite)
    (hne : S.Nonempty) (i : Fin n) :
    IsLeast ((fun x : ExtIntGrid n ↦ x i) '' S) (mlb S hS hne i) := by
  have hfn : hS.toFinset.Nonempty := hS.toFinset_nonempty.mpr hne
  have heq : mlb S hS hne i =
      (hS.toFinset.image fun x : ExtIntGrid n ↦ x i).min' (hfn.image _) := by
    rw [mlb_def, Finset.inf'_apply]
    change hS.toFinset.inf' hfn (id ∘ fun x : ExtIntGrid n ↦ x i) = _
    rw [Finset.inf'_comp_eq_image hfn id, ← Finset.min'_eq_inf']
  rw [heq]
  simpa [hS.coe_toFinset] using
    Finset.isLeast_min' (hS.toFinset.image fun x : ExtIntGrid n ↦ x i) (hfn.image _)

/-- Coordinatewise `Finset.min'` formula for `mlb` of a finite nonempty subset of
$\overline{\mathbb{Z}}^n$. -/
theorem mlb_extIntGrid_apply {n : ℕ} {S : Set (ExtIntGrid n)} (hS : S.Finite) (hne : S.Nonempty)
    (i : Fin n) :
    mlb S hS hne i =
      (hS.image fun x : ExtIntGrid n ↦ x i).toFinset.min'
        ((hS.image fun x : ExtIntGrid n ↦ x i).toFinset_nonempty.mpr (hne.image _)) :=
  (isLeast_mlb_extIntGrid_apply hS hne i).unique <| by
    simpa using Finset.isLeast_min' (hS.image fun x : ExtIntGrid n ↦ x i).toFinset
      ((hS.image fun x : ExtIntGrid n ↦ x i).toFinset_nonempty.mpr (hne.image _))

/-! ### Cartesian subsets, extended intervals, and morphisms $\alpha$ and $\beta$ -/

/-- Cartesian subset $S_1 \times \cdots \times S_n \subseteq \overline{\mathbb{Z}}^n$. -/
def cartSet {n : ℕ} (S : Fin n → Set (WithBot ℤ)) : Set (ExtIntGrid n) := Set.univ.pi S

/-- Explicit definition of `cartSet`. -/
theorem cartSet_def {n : ℕ} (S : Fin n → Set (WithBot ℤ)) : cartSet S = Set.univ.pi S := rfl

/-- Coordinatewise membership characterization for `cartSet S`. -/
@[simp, grind =]
theorem mem_cartSet_iff {n : ℕ} {S : Fin n → Set (WithBot ℤ)} {c : ExtIntGrid n} :
    c ∈ cartSet S ↔ ∀ i : Fin n, c i ∈ S i := Set.mem_univ_pi

/-- Extended cartesian subset $\overline{S} := (S_1 \cup \{-\infty\}) \times \cdots \times
(S_n \cup \{-\infty\}) \subseteq \overline{\mathbb{Z}}^n$. -/
def extCartSet {n : ℕ} (S : Fin n → Set (WithBot ℤ)) : Set (ExtIntGrid n) :=
  Set.univ.pi (fun i ↦ S i ∪ {⊥})

/-- Explicit definition of `extCartSet`. -/
theorem extCartSet_def {n : ℕ} (S : Fin n → Set (WithBot ℤ)) :
    extCartSet S = Set.univ.pi (fun i ↦ S i ∪ {⊥}) := rfl

/-- Coordinatewise membership characterization for `extCartSet S`. -/
@[simp, grind =]
theorem mem_extCartSet_iff {n : ℕ} {S : Fin n → Set (WithBot ℤ)} {c : ExtIntGrid n} :
    c ∈ extCartSet S ↔ ∀ i : Fin n, c i ∈ S i ∨ c i = ⊥ := by
  simp [extCartSet, or_comm]

/-- If each factor `S i` is finite, then `cartSet S` is finite. -/
theorem cartSet_finite {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) :
    (cartSet S).Finite := Set.Finite.pi hS

/-- If each factor `S i` is finite, then `extCartSet S` is finite. -/
theorem extCartSet_finite {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite) :
    (extCartSet S).Finite := Set.Finite.pi fun i ↦ (hS i).union (Set.finite_singleton ⊥)

/-- The least element $(-\infty, \ldots, -\infty)$ belongs to every `extCartSet S`. -/
theorem bot_mem_extCartSet {n : ℕ} {S : Fin n → Set (WithBot ℤ)} :
    (⊥ : ExtIntGrid n) ∈ extCartSet S := fun _ _ ↦ Or.inr rfl

/-- `cartSet S` is contained in `extCartSet S`. -/
theorem cartSet_subset_extCartSet {n : ℕ} {S : Fin n → Set (WithBot ℤ)} :
    cartSet S ⊆ extCartSet S := fun _ hc i hi ↦ Or.inl (hc i hi)

/-- Extended closed interval $\overline{[a, b]} \subseteq \overline{\mathbb{Z}}^n$ associated to
$a, b \in \mathbb{Z}^n$. -/
def extBox {n : ℕ} (a b : IntGrid n) : Set (ExtIntGrid n) :=
  extCartSet (fun i ↦ (↑) '' Set.Icc (a i) (b i))

/-- Every extended box `extBox a b` is finite. -/
theorem extBox_finite {n : ℕ} (a b : IntGrid n) : (extBox a b).Finite :=
  extCartSet_finite fun i ↦ (Set.finite_Icc (a i) (b i)).image _

/-- Coordinatewise characterization of $\overline{[a, b]}$: each coordinate either lies between
$a_i$ and $b_i$ or equals $-\infty$. -/
@[simp, grind =]
theorem mem_extBox_iff {n : ℕ} {a b : IntGrid n} {c : ExtIntGrid n} :
    c ∈ extBox a b ↔
      ∀ i : Fin n, (a i : WithBot ℤ) ≤ c i ∧ c i ≤ (b i : WithBot ℤ) ∨ c i = ⊥ := by
  rw [extBox, mem_extCartSet_iff]
  refine forall_congr' fun i ↦ ?_
  cases c i <;> simp [Set.mem_Icc]

/-- Every finite subset of $\overline{\mathbb{Z}}^n$ is contained in $\overline{[a, b]}$ for some
$a \le b$ in $\mathbb{Z}^n$. -/
theorem exists_extBox_superset_of_finite {n : ℕ} {S : Set (ExtIntGrid n)} (hS : S.Finite) :
    ∃ a b : IntGrid n, a ≤ b ∧ S ⊆ extBox a b := by
  classical
  have hex : ∀ i : Fin n, ∃ aᵢ bᵢ : ℤ, aᵢ ≤ bᵢ ∧
      ∀ c ∈ S, (aᵢ : WithBot ℤ) ≤ c i ∧ c i ≤ (bᵢ : WithBot ℤ) ∨ c i = ⊥ := fun i ↦ by
    let Z : Set ℤ := ((↑) : ℤ → WithBot ℤ) ⁻¹' ((fun c : ExtIntGrid n ↦ c i) '' S)
    have hZ : Z.Finite := (hS.image _).preimage WithBot.coe_injective.injOn
    rcases Z.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, 0, le_rfl, fun c hc ↦ ?_⟩
      cases hci : c i with
      | bot => exact Or.inr rfl
      | coe z => exact False.elim (hemp.subset ⟨c, hc, hci⟩)
    · let fZ := hZ.toFinset
      have hfne : fZ.Nonempty := hZ.toFinset_nonempty.mpr hne
      refine ⟨fZ.min' hfne, fZ.max' hfne, Finset.min'_le_max' fZ hfne, fun c hc ↦ ?_⟩
      cases hci : c i with
      | bot => exact Or.inr rfl
      | coe z =>
        have hz : z ∈ fZ := hZ.mem_toFinset.mpr ⟨c, hc, hci⟩
        exact Or.inl ⟨WithBot.coe_le_coe.mpr (Finset.min'_le fZ z hz),
          WithBot.coe_le_coe.mpr (Finset.le_max' fZ z hz)⟩
  choose a b hab hmem using hex
  exact ⟨a, b, hab, fun c hc ↦ mem_extBox_iff.mpr fun i ↦ hmem i c hc⟩

/-- Cartesian subsets of $\overline{\mathbb{Z}}^n$ are closed under finite nonempty `mub`. -/
theorem mub_mem_cartSet {n : ℕ} {S : Fin n → Set (WithBot ℤ)} {T : Set (ExtIntGrid n)}
    (hTS : T ⊆ cartSet S) (hT : T.Finite) (hTne : T.Nonempty) : mub T hT ∈ cartSet S := by
  rw [mem_cartSet_iff]
  intro i
  rcases (isGreatest_mub_extIntGrid_apply hT hTne i).1 with ⟨t, ht, hti⟩
  exact hti ▸ mem_cartSet_iff.mp (hTS ht) i

/-- Cartesian subsets of $\overline{\mathbb{Z}}^n$ are closed under finite nonempty `mlb`. -/
theorem mlb_mem_cartSet {n : ℕ} {S : Fin n → Set (WithBot ℤ)} {T : Set (ExtIntGrid n)}
    (hTS : T ⊆ cartSet S) (hT : T.Finite) (hTne : T.Nonempty) : mlb T hT hTne ∈ cartSet S := by
  rw [mem_cartSet_iff]
  intro i
  rcases (isLeast_mlb_extIntGrid_apply hT hTne i).1 with ⟨t, ht, hti⟩
  exact hti ▸ mem_cartSet_iff.mp (hTS ht) i

/-- Every extended cartesian subset $\overline{S}$ satisfies $\hat{\overline{S}} = \overline{S}$. -/
@[simp]
theorem hatSet_extCartSet {n : ℕ} {S : Fin n → Set (WithBot ℤ)} :
    hatSet (extCartSet S) = extCartSet S := by
  apply Set.Subset.antisymm _ self_subset_hatSet
  intro x hx
  rcases mem_hatSet_iff_exists_mub.mp hx with ⟨T, hT, hTsub, hTne, rfl⟩
  exact mub_mem_cartSet (S := fun i ↦ S i ∪ {⊥}) hTsub hT hTne

/-- Every extended cartesian subset $\overline{S}$ satisfies
$\tilde{\overline{S}} = \overline{S}$. -/
@[simp]
theorem tildeSet_extCartSet {n : ℕ} {S : Fin n → Set (WithBot ℤ)} :
    tildeSet (extCartSet S) = extCartSet S := by
  rw [tildeSet_def, hatSet_extCartSet,
    Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr bot_mem_extCartSet)]

/-- Poset morphism $\alpha_{\overline{S}} \colon \overline{\mathbb{Z}}^n \to \overline{S}$ for a
finite cartesian subset $S$. -/
noncomputable def alphaCart {n : ℕ} (S : Fin n → Set (WithBot ℤ)) (hS : ∀ i, (S i).Finite) :
    ExtIntGrid n →o ↥(extCartSet S) where
  toFun c := ⟨alphaVal (extCartSet S) (extCartSet_finite hS) c,
    by exact (tildeSet_extCartSet (S := S)).subset (alphaVal_mem_tildeSet (extCartSet_finite hS) c)⟩
  monotone' := by exact monotone_alphaVal (extCartSet_finite hS)

/-- Coercion of `alphaCart S hS c` to `ExtIntGrid n` equals `alphaVal (extCartSet S) _ c`. -/
@[simp, grind =]
theorem coe_alphaCart_apply {n : ℕ} (S : Fin n → Set (WithBot ℤ)) (hS : ∀ i, (S i).Finite)
    (c : ExtIntGrid n) :
    ((alphaCart S hS c : ↥(extCartSet S)) : ExtIntGrid n) =
      alphaVal (extCartSet S) (extCartSet_finite hS) c := rfl

/-- Preorder functor $\alpha_{\overline{S}} \colon \overline{\mathbb{Z}}^n \to \overline{S}$. -/
noncomputable def alphaCartFunctor {n : ℕ} (S : Fin n → Set (WithBot ℤ))
    (hS : ∀ i, (S i).Finite) : ExtIntGrid n ⥤ ↥(extCartSet S) :=
  (alphaCart S hS).monotone.functor

/-- Object action of `alphaCartFunctor`. -/
@[simp, grind =]
theorem alphaCartFunctor_obj {n : ℕ} (S : Fin n → Set (WithBot ℤ)) (hS : ∀ i, (S i).Finite)
    (c : ExtIntGrid n) : (alphaCartFunctor S hS).obj c = alphaCart S hS c := rfl

/-- `alphaCart S hS` lies below the identity: $\alpha(c) \le c$. -/
theorem alphaCart_le {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (c : ExtIntGrid n) : (alphaCart S hS c).1 ≤ c :=
  alphaVal_le (extCartSet_finite hS) c

/-- `alphaCart S hS` restricts to the identity on $\overline{S}$. -/
@[simp]
theorem alphaCart_eq_self_of_mem {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (c : ↥(extCartSet S)) : alphaCart S hS c.1 = c := by
  ext1; exact alphaVal_eq_self_of_mem_tildeSet (extCartSet_finite hS) (self_subset_tildeSet c.2)

/-- If every coordinate factor `S i` is nonempty, then `cartSet S` is cofinal above every element
of `extCartSet S`: $S \cap {\uparrow}c \ne \emptyset$. -/
theorem cartSet_inter_Ici_nonempty {n : ℕ} {S : Fin n → Set (WithBot ℤ)}
    (hne : ∀ i, (S i).Nonempty) (c : ↥(extCartSet S)) : (cartSet S ∩ Set.Ici c.1).Nonempty := by
  classical
  refine ⟨fun i ↦ if c.1 i ∈ S i then c.1 i else (hne i).some, ?_, Set.mem_Ici.mpr fun i ↦ ?_⟩
  · rw [mem_cartSet_iff]
    intro i; split_ifs with hi
    · exact hi
    · exact (hne i).some_mem
  · dsimp only; split_ifs with hi
    · exact le_rfl
    · exact (mem_extCartSet_iff.mp c.2 i).elim (fun h ↦ False.elim (hi h)) fun hb ↦ hb ▸ bot_le

/-- Dual poset morphism $\beta_S \colon \overline{S} \to S$ mapping $c \in \overline{S}$ to
$\mathrm{mlb}(S \cap {\uparrow}c)$. -/
noncomputable def betaCart {n : ℕ} (S : Fin n → Set (WithBot ℤ)) (hS : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) : ↥(extCartSet S) →o ↥(cartSet S) where
  toFun c :=
    ⟨mlb (cartSet S ∩ Set.Ici c.1) ((cartSet_finite hS).inter_of_left _)
        (cartSet_inter_Ici_nonempty hne c),
      by
        exact mlb_mem_cartSet Set.inter_subset_left ((cartSet_finite hS).inter_of_left _)
          (cartSet_inter_Ici_nonempty hne c)⟩
  monotone' c d hcd := by
    exact mlb_anti ((cartSet_finite hS).inter_of_left _) (cartSet_inter_Ici_nonempty hne d)
      ((cartSet_finite hS).inter_of_left _) (cartSet_inter_Ici_nonempty hne c)
      (Set.inter_subset_inter_right (cartSet S) (Set.Ici_subset_Ici.mpr hcd))

/-- Coercion of `betaCart S hS hne c` to `ExtIntGrid n` equals `mlb` of `cartSet S ∩ Set.Ici c.1`.
-/
@[simp, grind =]
theorem coe_betaCart_apply {n : ℕ} (S : Fin n → Set (WithBot ℤ)) (hS : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) (c : ↥(extCartSet S)) :
    ((betaCart S hS hne c : ↥(cartSet S)) : ExtIntGrid n) =
      mlb (cartSet S ∩ Set.Ici c.1) ((cartSet_finite hS).inter_of_left _)
        (cartSet_inter_Ici_nonempty hne c) := rfl

/-- `betaCart S hS hne` is inflationary: $c \le \beta(c)$ for all $c \in \overline{S}$. -/
theorem le_betaCart {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) (c : ↥(extCartSet S)) : c.1 ≤ (betaCart S hS hne c).1 :=
  (le_mlb_iff ((cartSet_finite hS).inter_of_left _) (cartSet_inter_Ici_nonempty hne c)).mpr
    fun _ hs ↦ Set.mem_Ici.mp hs.2

/-- `betaCart S hS hne` fixes every element whose underlying point already belongs to `cartSet S`.
-/
theorem betaCart_val_eq_self_of_mem {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) {c : ↥(extCartSet S)} (hc : c.1 ∈ cartSet S) :
    (betaCart S hS hne c).1 = c.1 :=
  le_antisymm (mlb_le ((cartSet_finite hS).inter_of_left _) (cartSet_inter_Ici_nonempty hne c)
    ⟨hc, Set.mem_Ici.mpr le_rfl⟩) (le_betaCart hS hne c)

/-- `betaCart S hS hne` restricts to the identity on `cartSet S`. -/
@[simp]
theorem betaCart_eq_self_of_mem {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) (c : ↥(cartSet S)) :
    betaCart S hS hne ⟨c.1, cartSet_subset_extCartSet c.2⟩ = c := by
  ext1; exact betaCart_val_eq_self_of_mem hS hne c.2

/-- Preorder functor $\beta_S \colon \overline{S} \to S$. -/
noncomputable def betaCartFunctor {n : ℕ} (S : Fin n → Set (WithBot ℤ)) (hS : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) : ↥(extCartSet S) ⥤ ↥(cartSet S) :=
  (betaCart S hS hne).monotone.functor

/-- Object action of `betaCartFunctor`. -/
@[simp, grind =]
theorem betaCartFunctor_obj {n : ℕ} (S : Fin n → Set (WithBot ℤ)) (hS : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) (c : ↥(extCartSet S)) :
    (betaCartFunctor S hS hne).obj c = betaCart S hS hne c := rfl

/-! ### One-dimensional coordinate maps and coordinatewise formulas -/

/-- In the linearly ordered poset $\overline{\mathbb{Z}}$, `tildeSet` of `Si ∪ {⊥}` equals
`Si ∪ {⊥}`. -/
private theorem tildeSet_union_bot_withBotInt (Si : Set (WithBot ℤ)) :
    tildeSet (Si ∪ {⊥}) = Si ∪ {⊥} := by
  apply Set.Subset.antisymm _ self_subset_tildeSet
  intro x hx
  rcases mem_tildeSet_iff.mp hx with hx | rfl
  · rcases mem_hatSet_iff_exists_mub.mp hx with ⟨T, hT, hTsub, hTne, rfl⟩
    have hfn : hT.toFinset.Nonempty := hT.toFinset_nonempty.mpr hTne
    have hmub : mub T hT = hT.toFinset.max' hfn := by
      rw [mub_def, ← Finset.sup'_eq_sup hfn, Finset.max'_eq_sup']
    exact hmub ▸ hTsub (hT.mem_toFinset.mp (Finset.max'_mem _ hfn))
  · exact Or.inr rfl

/-- One-dimensional coordinate morphism $\alpha_{\overline{S_i}} \colon \overline{\mathbb{Z}} \to
S_i \cup \{-\infty\}$. -/
noncomputable def alphaCoord (Si : Set (WithBot ℤ)) (hSi : Si.Finite) :
    WithBot ℤ →o ↥(Si ∪ {⊥}) where
  toFun x :=
    ⟨alphaVal (Si ∪ {⊥}) (hSi.union (Set.finite_singleton ⊥)) x, by
      exact (tildeSet_union_bot_withBotInt Si).subset
        (alphaVal_mem_tildeSet (hSi.union (Set.finite_singleton ⊥)) x)⟩
  monotone' := by exact monotone_alphaVal (hSi.union (Set.finite_singleton ⊥))

/-- Coercion of `alphaCoord Si hSi x` to `WithBot ℤ`. -/
@[simp, grind =]
theorem coe_alphaCoord_apply (Si : Set (WithBot ℤ)) (hSi : Si.Finite) (x : WithBot ℤ) :
    ((alphaCoord Si hSi x : ↥(Si ∪ {⊥})) : WithBot ℤ) =
      alphaVal (Si ∪ {⊥}) (hSi.union (Set.finite_singleton ⊥)) x := rfl

/-- `(alphaCoord Si hSi x).1` is the greatest element of `(Si ∪ {⊥}) ∩ Set.Iic x`. -/
theorem isGreatest_alphaCoord (Si : Set (WithBot ℤ)) (hSi : Si.Finite) (x : WithBot ℤ) :
    IsGreatest ((Si ∪ {⊥}) ∩ Set.Iic x) (alphaCoord Si hSi x).1 := by
  let E := (Si ∪ {⊥}) ∩ Set.Iic x
  have hE : E.Finite := (hSi.union (Set.finite_singleton ⊥)).inter_of_left _
  have hEne : E.Nonempty := ⟨⊥, Or.inr rfl, Set.mem_Iic.mpr bot_le⟩
  have hfn : hE.toFinset.Nonempty := hE.toFinset_nonempty.mpr hEne
  have heq : (alphaCoord Si hSi x).1 = hE.toFinset.max' hfn := by
    rw [coe_alphaCoord_apply, alphaVal_def, mub_def, ← Finset.sup'_eq_sup hfn, Finset.max'_eq_sup']
  rw [heq]
  simpa [E] using Finset.isGreatest_max' hE.toFinset hfn

/-- For $x \in S_i \cup \{-\infty\}$ and nonempty $S_i$, the upset intersection
$S_i \cap {\uparrow}x$ is nonempty. -/
theorem inter_Ici_nonempty_of_mem_union_bot {Si : Set (WithBot ℤ)} (hne : Si.Nonempty)
    (x : ↥(Si ∪ {⊥})) : (Si ∩ Set.Ici x.1).Nonempty := by
  rcases x.2 with hx | hbot
  · exact ⟨x.1, hx, Set.mem_Ici.mpr le_rfl⟩
  · rcases hne with ⟨s, hs⟩
    exact ⟨s, hs, Set.mem_Ici.mpr (by rw [Set.mem_singleton_iff.mp hbot]; exact bot_le)⟩

/-- One-dimensional coordinate morphism $\beta_{S_i} \colon S_i \cup \{-\infty\} \to S_i$ mapping
$x$ to $\min(S_i \cap {\uparrow}x)$. -/
noncomputable def betaCoord (Si : Set (WithBot ℤ)) (hSi : Si.Finite) (hne : Si.Nonempty) :
    ↥(Si ∪ {⊥}) →o ↥Si where
  toFun x :=
    ⟨(hSi.inter_of_left (Set.Ici x.1)).toFinset.min'
        ((hSi.inter_of_left (Set.Ici x.1)).toFinset_nonempty.mpr
          (inter_Ici_nonempty_of_mem_union_bot hne x)),
      by
        exact ((hSi.inter_of_left (Set.Ici x.1)).mem_toFinset.mp
          (Finset.min'_mem _ _)).1⟩
  monotone' x y hxy := by
    refine Subtype.mk_le_mk.mpr ?_
    rw [Finset.le_min'_iff]
    intro z hz
    have hz' := (hSi.inter_of_left (Set.Ici y.1)).mem_toFinset.mp hz
    exact Finset.min'_le _ z ((hSi.inter_of_left (Set.Ici x.1)).mem_toFinset.mpr
      ⟨hz'.1, Set.mem_Ici.mpr ((Subtype.mk_le_mk.mp hxy).trans (Set.mem_Ici.mp hz'.2))⟩)

/-- Coercion of `betaCoord Si hSi hne x` to `WithBot ℤ`. -/
@[simp, grind =]
theorem coe_betaCoord_apply (Si : Set (WithBot ℤ)) (hSi : Si.Finite) (hne : Si.Nonempty)
    (x : ↥(Si ∪ {⊥})) :
    ((betaCoord Si hSi hne x : ↥Si) : WithBot ℤ) =
      (hSi.inter_of_left (Set.Ici x.1)).toFinset.min'
        ((hSi.inter_of_left (Set.Ici x.1)).toFinset_nonempty.mpr
          (inter_Ici_nonempty_of_mem_union_bot hne x)) := rfl

/-- `(betaCoord Si hSi hne x).1` is the least element of `Si ∩ Set.Ici x.1`. -/
theorem isLeast_betaCoord (Si : Set (WithBot ℤ)) (hSi : Si.Finite) (hne : Si.Nonempty)
    (x : ↥(Si ∪ {⊥})) : IsLeast (Si ∩ Set.Ici x.1) (betaCoord Si hSi hne x).1 := by
  rw [coe_betaCoord_apply]
  simpa using Finset.isLeast_min' (hSi.inter_of_left (Set.Ici x.1)).toFinset
    ((hSi.inter_of_left (Set.Ici x.1)).toFinset_nonempty.mpr
      (inter_Ici_nonempty_of_mem_union_bot hne x))

/-- `betaCoord` fixes elements that already lie in `Si`. -/
theorem betaCoord_eq_self_of_mem {Si : Set (WithBot ℤ)} (hSi : Si.Finite) (hne : Si.Nonempty)
    {x : ↥(Si ∪ {⊥})} (hx : x.1 ∈ Si) : (betaCoord Si hSi hne x).1 = x.1 :=
  (isLeast_betaCoord Si hSi hne x).unique
    ⟨⟨hx, Set.mem_Ici.mpr le_rfl⟩, fun _ hy ↦ Set.mem_Ici.mp hy.2⟩

/-- Coordinatewise formula for $\alpha_{\overline{S}}$:
$\alpha(c)_i = \alpha_i(c_i)$ for all $c \in \overline{\mathbb{Z}}^n$ and $i$. -/
theorem alphaCart_apply {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (c : ExtIntGrid n) (i : Fin n) :
    (alphaCart S hS c).1 i = (alphaCoord (S i) (hS i) (c i)).1 := by
  let E := extCartSet S ∩ Set.Iic c
  have hE : E.Finite := (extCartSet_finite hS).inter_of_left _
  have hEne : E.Nonempty := ⟨⊥, bot_mem_extCartSet, Set.mem_Iic.mpr bot_le⟩
  have hproj : (fun x : ExtIntGrid n ↦ x i) '' E = (S i ∪ {⊥}) ∩ Set.Iic (c i) := by
    ext d
    simp only [E, Set.mem_image, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨x, ⟨hxS, hxc⟩, rfl⟩
      exact ⟨hxS i trivial, hxc i⟩
    · rintro ⟨hdS, hdc⟩
      refine ⟨Function.update (⊥ : ExtIntGrid n) i d, ⟨?_, ?_⟩,
        Function.update_self i d (⊥ : ExtIntGrid n)⟩
      · intro j _; by_cases hji : j = i
        · subst hji; simpa using hdS
        · simp [hji]
      · intro j; by_cases hji : j = i
        · subst hji; simpa using hdc
        · simp [hji]
  have h1 := isGreatest_mub_extIntGrid_apply hE hEne i
  rw [hproj] at h1
  exact h1.unique (isGreatest_alphaCoord (S i) (hS i) (c i))

/-- Coordinatewise formula for $\beta_S$:
$\beta(c)_i = \beta_i(c_i)$ for all $c \in \overline{S}$ and $i$. -/
theorem betaCart_apply {n : ℕ} {S : Fin n → Set (WithBot ℤ)} (hS : ∀ i, (S i).Finite)
    (hne : ∀ i, (S i).Nonempty) (c : ↥(extCartSet S)) (i : Fin n) :
    (betaCart S hS hne c).1 i =
      (betaCoord (S i) (hS i) (hne i) ⟨c.1 i, c.2 i trivial⟩).1 := by
  let F := cartSet S ∩ Set.Ici c.1
  have hF : F.Finite := (cartSet_finite hS).inter_of_left _
  rcases cartSet_inter_Ici_nonempty hne c with ⟨s, hsS, hsc⟩
  have hproj : (fun x : ExtIntGrid n ↦ x i) '' F = S i ∩ Set.Ici (c.1 i) := by
    ext d
    simp only [F, Set.mem_image, Set.mem_inter_iff, Set.mem_Ici]
    constructor
    · rintro ⟨x, ⟨hxS, hcx⟩, rfl⟩
      exact ⟨hxS i trivial, hcx i⟩
    · rintro ⟨hdS, hcd⟩
      refine ⟨Function.update s i d, ⟨?_, ?_⟩, Function.update_self i d s⟩
      · intro j _; by_cases hji : j = i
        · subst hji; simpa using hdS
        · simpa [hji] using hsS j trivial
      · intro j; by_cases hji : j = i
        · subst hji; simpa using hcd
        · simpa [hji] using Set.mem_Ici.mp hsc j
  have h1 := isLeast_mlb_extIntGrid_apply hF ⟨s, hsS, hsc⟩ i
  rw [hproj] at h1
  exact h1.unique (isLeast_betaCoord (S i) (hS i) (hne i) ⟨c.1 i, c.2 i trivial⟩)

/-! ### Explicit one-dimensional interval formulas and grid stabilization -/

/-- Explicit evaluation of `alphaCoord` on a closed integer interval $[a, b]$ ($a \le b$). -/
theorem alphaCoord_Icc_eq {a b : ℤ} (hab : a ≤ b)
    (hfin : (((↑) : ℤ → WithBot ℤ) '' Set.Icc a b).Finite) (x : WithBot ℤ) :
    (alphaCoord (((↑) : ℤ → WithBot ℤ) '' Set.Icc a b) hfin x).1 =
      if x < (a : WithBot ℤ) then ⊥ else min x (b : WithBot ℤ) := by
  let Si : Set (WithBot ℤ) := ((↑) : ℤ → WithBot ℤ) '' Set.Icc a b
  apply (isGreatest_alphaCoord Si hfin x).unique
  split_ifs with hlt
  · refine ⟨⟨Or.inr rfl, Set.mem_Iic.mpr bot_le⟩, ?_⟩
    rintro y ⟨hyS | hbot, hyx⟩
    · rcases hyS with ⟨z, ⟨haz, _⟩, rfl⟩
      exact False.elim
        ((not_le_of_gt hlt) ((WithBot.coe_le_coe.mpr haz).trans (Set.mem_Iic.mp hyx)))
    · exact (Set.mem_singleton_iff.mp hbot).le
  · push Not at hlt
    cases x with
    | bot => exact False.elim ((WithBot.bot_lt_coe a).not_ge hlt)
    | coe z =>
      have haz : a ≤ z := WithBot.coe_le_coe.mp hlt
      have hmem : ((min z b : ℤ) : WithBot ℤ) ∈ Si :=
        ⟨min z b, ⟨le_min haz hab, min_le_right z b⟩, rfl⟩
      have hmin : min (z : WithBot ℤ) (b : WithBot ℤ) = ((min z b : ℤ) : WithBot ℤ) := rfl
      rw [hmin]
      refine ⟨⟨Or.inl hmem, Set.mem_Iic.mpr (WithBot.coe_le_coe.mpr (min_le_left z b))⟩, ?_⟩
      rintro y ⟨hyS | hbot, hyz⟩
      · rcases hyS with ⟨w, ⟨_, hwb⟩, rfl⟩
        exact WithBot.coe_le_coe.mpr (le_min (WithBot.coe_le_coe.mp (Set.mem_Iic.mp hyz)) hwb)
      · exact (Set.mem_singleton_iff.mp hbot) ▸ bot_le

/-- Explicit evaluation of `betaCoord` on a closed integer interval $[a, b]$ ($a \le b$). -/
theorem betaCoord_Icc_eq {a b : ℤ} (hab : a ≤ b)
    (hfin : (((↑) : ℤ → WithBot ℤ) '' Set.Icc a b).Finite)
    (hne : (((↑) : ℤ → WithBot ℤ) '' Set.Icc a b).Nonempty)
    (x : ↥((((↑) : ℤ → WithBot ℤ) '' Set.Icc a b) ∪ {⊥})) :
    (betaCoord (((↑) : ℤ → WithBot ℤ) '' Set.Icc a b) hfin hne x).1 =
      match x.1 with | ⊥ => (a : WithBot ℤ) | (z : ℤ) => (z : WithBot ℤ) := by
  rcases x with ⟨xval, hx⟩
  cases xval with
  | bot =>
    change (betaCoord _ hfin hne ⟨⊥, hx⟩).1 = (a : WithBot ℤ)
    apply (isLeast_betaCoord _ hfin hne ⟨⊥, hx⟩).unique
    refine ⟨⟨⟨a, ⟨le_rfl, hab⟩, rfl⟩, Set.mem_Ici.mpr bot_le⟩, ?_⟩
    rintro _ ⟨⟨z, ⟨haz, _⟩, rfl⟩, _⟩
    exact WithBot.coe_le_coe.mpr haz
  | coe z =>
    have hz : (z : WithBot ℤ) ∈ ((↑) : ℤ → WithBot ℤ) '' Set.Icc a b :=
      hx.elim id fun hbot ↦ by cases Set.mem_singleton_iff.mp hbot
    exact betaCoord_eq_self_of_mem hfin hne hz

/-- One-dimensional integer stabilization: for any finite $S_i \subseteq \overline{\mathbb{Z}}$
and $x \in \overline{\mathbb{Z}}$, there exists $z \in \mathbb{Z}$ with $x \le z$ and
$\alpha_i(z) = \alpha_i(x)$. -/
theorem exists_int_ge_alphaCoord_eq {Si : Set (WithBot ℤ)} (hSi : Si.Finite) (x : WithBot ℤ) :
    ∃ z : ℤ, x ≤ (z : WithBot ℤ) ∧ alphaCoord Si hSi (z : WithBot ℤ) = alphaCoord Si hSi x := by
  cases x with
  | coe z => exact ⟨z, le_rfl, rfl⟩
  | bot =>
    classical
    let Z : Set ℤ := ((↑) : ℤ → WithBot ℤ) ⁻¹' Si
    have hZ : Z.Finite := hSi.preimage WithBot.coe_injective.injOn
    have hbot_val : (alphaCoord Si hSi ⊥).1 = ⊥ :=
      le_antisymm (alphaVal_le (hSi.union (Set.finite_singleton ⊥)) ⊥) bot_le
    rcases Z.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, bot_le, Subtype.ext ?_⟩
      rw [hbot_val]
      apply (isGreatest_alphaCoord Si hSi ((0 : ℤ) : WithBot ℤ)).unique
      refine ⟨⟨Or.inr rfl, Set.mem_Iic.mpr bot_le⟩, ?_⟩
      rintro y ⟨hyS | hbot, _⟩
      · cases y with
        | bot => exact le_rfl
        | coe m => exact False.elim (hemp.subset hyS)
      · exact (Set.mem_singleton_iff.mp hbot).le
    · let a := hZ.toFinset.min' (hZ.toFinset_nonempty.mpr hne)
      refine ⟨a - 1, bot_le, Subtype.ext ?_⟩
      rw [hbot_val]
      apply (isGreatest_alphaCoord Si hSi ((a - 1 : ℤ) : WithBot ℤ)).unique
      refine ⟨⟨Or.inr rfl, Set.mem_Iic.mpr bot_le⟩, ?_⟩
      rintro y ⟨hyS | hbot, hyle⟩
      · cases y with
        | bot => exact le_rfl
        | coe m =>
          have ham : a ≤ m := Finset.min'_le _ m (hZ.mem_toFinset.mpr hyS)
          have hma : m ≤ a - 1 := WithBot.coe_le_coe.mp (Set.mem_Iic.mp hyle)
          omega
      · exact (Set.mem_singleton_iff.mp hbot).le

/-- Finite-grid stabilization above any $c \in \overline{\mathbb{Z}}^n$: there exists
$c' \in \mathbb{Z}^n$ with $c \le c'$ and $\alpha_{\overline{S}}(c') = \alpha_{\overline{S}}(c)$. -/
theorem exists_intGrid_ge_alphaCart_eq {n : ℕ} {S : Fin n → Set (WithBot ℤ)}
    (hS : ∀ i, (S i).Finite) (c : ExtIntGrid n) :
    ∃ c' : IntGrid n, c ≤ intToExtGrid n c' ∧
      alphaCart S hS (intToExtGrid n c') = alphaCart S hS c := by
  choose c' hc'le hc'eq using fun i ↦ exists_int_ge_alphaCoord_eq (hS i) (c i)
  refine ⟨c', hc'le, ?_⟩
  ext i
  rw [alphaCart_apply hS (intToExtGrid n c') i, alphaCart_apply hS c i, intToExtGrid_apply,
    hc'eq i]

/-- For every $d \in \mathbb{Z}^n$ with $c \le d \le c'$ where $\alpha(c') = \alpha(c)$,
monotonicity forces $\alpha(d) = \alpha(c)$. -/
theorem alphaCart_intToExtGrid_eq_of_mem_Icc {n : ℕ} {S : Fin n → Set (WithBot ℤ)}
    (hS : ∀ i, (S i).Finite) {c : ExtIntGrid n} {c' d : IntGrid n}
    (hc' : alphaCart S hS (intToExtGrid n c') = alphaCart S hS c)
    (hcd : c ≤ intToExtGrid n d) (hdc' : d ≤ c') :
    alphaCart S hS (intToExtGrid n d) = alphaCart S hS c :=
  le_antisymm
    (hc' ▸ (alphaCart S hS).monotone ((intToExtGrid n).monotone hdc'))
    ((alphaCart S hS).monotone hcd)

end Papers.arxiv_2301_08538
