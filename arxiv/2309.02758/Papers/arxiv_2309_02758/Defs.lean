module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Maletti, Nils Oskar Nuernbergk,
   "Pumping Lemmata for Recognizable Weighted Languages over Artinian Semirings",
   arXiv:2309.02758, https://arxiv.org/abs/2309.02758, DOI:
   https://doi.org/10.4204/EPTCS.386.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Length

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Core Definitions for Pumping Lemmata over Artinian Semirings

Formalizes the foundational definitions and reusable API from Sections 2–5 of
Andreas Maletti and Nils Oskar Nuernbergk, *Pumping Lemmata for Recognizable Weighted Languages
over Artinian Semirings* (`arXiv:2309.02758`).

## Main definitions

- `semimoduleLength`: length `ℓ(M) : ℕ∞` of a semimodule `M` over a semiring `S` as the height of
  `⊤` in `Submodule S M` (coinciding with `Module.length` when `S` is a ring and `M` is a group).
- `HasFiniteLength`: predicate asserting `semimoduleLength S M ≠ ⊤` (Section 3, Definition 3.1).
- `IsArtinianSemiring`: commutative semiring over which every finitely generated semimodule has
  finite length (Section 3, Definition 3.7).
- `IsPseudoregular`: endomorphism `α : Module.End S M` with `im α = im (α ^ 2)`
  (Section 4, Definition 4.2).
- `LinearRepresentation`, `IsRecognizable`: linear representations `(Q, in, out, μ)` and
  recognizable weighted languages `L : FreeMonoid α → S` (Section 2).
- `IsQuasipower`, `IsSubword`: quasipowers of order `n` (Section 5, Definition 5.2) and contiguous
  subwords in `FreeMonoid α`.
- `BooleanSemiring`: the Boolean semifield `𝔹 = ({0, 1}, max, min, 0, 1)` (Section 2).
-/

public section

namespace Papers.arxiv_2309_02758

universe u v w

/-! ### Boolean semifield `𝔹` -/

/-- The Boolean semifield `𝔹 = ({0, 1}, max, min, 0, 1)` (Section 2). -/
@[ext]
structure BooleanSemiring where
  /-- Underlying Boolean value (`false = 0`, `true = 1`). -/
  val : Bool
  deriving DecidableEq

namespace BooleanSemiring

/-- Equivalence between `BooleanSemiring` and `Bool`. -/
def equivBool : BooleanSemiring ≃ Bool where
  toFun := BooleanSemiring.val
  invFun := BooleanSemiring.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype BooleanSemiring := Fintype.ofEquiv Bool equivBool.symm
instance : Zero BooleanSemiring := ⟨⟨false⟩⟩
instance : One BooleanSemiring := ⟨⟨true⟩⟩
instance : Add BooleanSemiring := ⟨fun a b ↦ ⟨a.val || b.val⟩⟩
instance : Mul BooleanSemiring := ⟨fun a b ↦ ⟨a.val && b.val⟩⟩
instance : Inv BooleanSemiring := ⟨fun a ↦ a⟩

@[simp] theorem zero_val : (0 : BooleanSemiring).val = false := rfl
@[simp] theorem one_val : (1 : BooleanSemiring).val = true := rfl
@[simp] theorem add_val (a b : BooleanSemiring) : (a + b).val = (a.val || b.val) := rfl
@[simp] theorem mul_val (a b : BooleanSemiring) : (a * b).val = (a.val && b.val) := rfl
@[simp] theorem inv_val (a : BooleanSemiring) : (a⁻¹).val = a.val := rfl

instance : Nontrivial BooleanSemiring :=
  ⟨⟨0, 1, by intro h; exact Bool.false_ne_true (congrArg BooleanSemiring.val h)⟩⟩

instance : CommSemiring BooleanSemiring where
  add_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    ext; cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by rcases a with ⟨a⟩; ext; cases a <;> rfl
  add_zero a := by rcases a with ⟨a⟩; ext; cases a <;> rfl
  add_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; ext; cases a <;> cases b <;> rfl
  nsmul := nsmulRec
  left_distrib a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    ext; cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    ext; cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by rcases a with ⟨a⟩; ext; cases a <;> rfl
  mul_zero a := by rcases a with ⟨a⟩; ext; cases a <;> rfl
  mul_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    ext; cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by rcases a with ⟨a⟩; ext; cases a <;> rfl
  mul_one a := by rcases a with ⟨a⟩; ext; cases a <;> rfl
  mul_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; ext; cases a <;> cases b <;> rfl

instance : Semifield BooleanSemiring where
  inv_zero := rfl
  mul_inv_cancel a ha := by
    rcases a with ⟨a⟩
    cases a
    · exfalso; exact ha rfl
    · rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl

end BooleanSemiring

/-! ### Semimodule length and finite-length semimodules -/

section Length

variable (S : Type u) (M : Type v) [Semiring S] [AddCommMonoid M] [Module S M]

/-- The length `ℓ(M) ∈ ℕ ∪ {∞}` of an `S`-semimodule `M`, defined as the supremum of the lengths
of strictly increasing chains of subsemimodules of `M` (Section 3). -/
noncomputable def semimoduleLength : ℕ∞ :=
  Order.height (⊤ : Submodule S M)

/-- A semimodule `M` has *finite length* if `ℓ(M) ∈ ℕ`, i.e., `ℓ(M) ≠ ∞`
(Section 3, Definition 3.1). -/
def HasFiniteLength : Prop :=
  semimoduleLength S M ≠ ⊤

theorem hasFiniteLength_iff_ne_top :
    HasFiniteLength S M ↔ semimoduleLength S M ≠ ⊤ :=
  Iff.rfl

theorem semimoduleLength_eq_krullDim_unbot :
    semimoduleLength S M =
      (Order.krullDim (Submodule S M)).unbot (by simp [Order.krullDim_eq_bot_iff]) := by
  apply WithBot.coe_injective
  rw [semimoduleLength, Order.height_top_eq_krullDim, WithBot.coe_unbot]

theorem semimoduleLength_eq_moduleLength {R : Type u} {N : Type v}
    [Ring R] [AddCommGroup N] [Module R N] :
    semimoduleLength R N = Module.length R N :=
  (Module.length_eq_height R N).symm

theorem hasFiniteLength_iff_lt_top :
    HasFiniteLength S M ↔ semimoduleLength S M < ⊤ :=
  lt_top_iff_ne_top.symm

theorem hasFiniteLength_iff_isFiniteLength {R : Type u} {N : Type v}
    [Ring R] [AddCommGroup N] [Module R N] :
    HasFiniteLength R N ↔ IsFiniteLength R N := by
  rw [HasFiniteLength, semimoduleLength_eq_moduleLength, Module.length_ne_top_iff]

variable {S M}

theorem HasFiniteLength.ne_top (hM : HasFiniteLength S M) : semimoduleLength S M ≠ ⊤ :=
  hM

theorem HasFiniteLength.of_ne_top (h : semimoduleLength S M ≠ ⊤) : HasFiniteLength S M :=
  h

theorem HasFiniteLength.natCast_toNat (hM : HasFiniteLength S M) :
    ((semimoduleLength S M).toNat : ℕ∞) = semimoduleLength S M :=
  ENat.natCast_toNat hM

theorem semimoduleLength_eq_top_of_forall_natCast_le
    (h : ∀ m : ℕ, (m : ℕ∞) ≤ semimoduleLength S M) :
    semimoduleLength S M = ⊤ := by
  by_contra hne
  have hle := h ((semimoduleLength S M).toNat + 1)
  rw [← ENat.natCast_toNat hne] at hle
  have hnat : (semimoduleLength S M).toNat + 1 ≤ (semimoduleLength S M).toNat :=
    Nat.cast_le.mp hle
  omega

theorem semimoduleLength_le_iff {n : ℕ∞} :
    semimoduleLength S M ≤ n ↔ ∀ p : LTSeries (Submodule S M), (p.length : ℕ∞) ≤ n := by
  rw [semimoduleLength, Order.height_le_iff]
  exact ⟨fun h p ↦ h le_top, fun h p _ ↦ h p⟩

theorem ltSeries_length_le_semimoduleLength (p : LTSeries (Submodule S M)) :
    (p.length : ℕ∞) ≤ semimoduleLength S M :=
  Order.length_le_height le_top

theorem exists_ltSeries_of_le_semimoduleLength {n : ℕ} (h : (n : ℕ∞) ≤ semimoduleLength S M) :
    ∃ p : LTSeries (Submodule S M), p.length = n := by
  obtain ⟨p, _, hlen⟩ := Order.exists_series_of_le_height (⊤ : Submodule S M) h
  exact ⟨p, hlen⟩

theorem semimoduleLength_eq_zero_iff :
    semimoduleLength S M = 0 ↔ Subsingleton M := by
  rw [← WithBot.coe_inj, semimoduleLength, Order.height_top_eq_krullDim, WithBot.coe_zero,
    Order.krullDim_eq_zero_iff_of_orderTop, Submodule.subsingleton_iff]

theorem semimoduleLength_pos_iff :
    0 < semimoduleLength S M ↔ Nontrivial M := by
  rw [pos_iff_ne_zero, ne_eq, semimoduleLength_eq_zero_iff, not_subsingleton_iff_nontrivial]

theorem semimoduleLength_congr {N : Type w} [AddCommMonoid N] [Module S N]
    (e : M ≃ₗ[S] N) : semimoduleLength S M = semimoduleLength S N := by
  have hord : Submodule S M ≃o Submodule S N := Submodule.orderIsoMapComap e
  change Order.height (⊤ : Submodule S M) = Order.height (⊤ : Submodule S N)
  rw [← Order.height_orderIso hord (⊤ : Submodule S M), OrderIso.map_top]

theorem hasFiniteLength_congr {N : Type w} [AddCommMonoid N] [Module S N]
    (e : M ≃ₗ[S] N) : HasFiniteLength S M ↔ HasFiniteLength S N := by
  simp only [HasFiniteLength, semimoduleLength_congr e]

/-- Every finite semimodule has finite length (Section 3, Example 3.2(ii)). -/
theorem hasFiniteLength_of_finite [Finite M] : HasFiniteLength S M := by
  classical
  have : Fintype M := Fintype.ofFinite M
  have hle : semimoduleLength S M ≤ (Fintype.card M : ℕ∞) := by
    rw [semimoduleLength_le_iff]
    intro p
    have hcard : ∀ i : Fin (p.length + 1), i.val ≤ (p i : Set M).toFinset.card := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : (p j.castSucc : Set M).toFinset ⊂ (p j.succ : Set M).toFinset := by
          rw [Set.toFinset_ssubset_toFinset]
          exact SetLike.coe_ssubset_coe.mpr (p.strictMono j.castSucc_lt_succ)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Finset.card_lt_card hlt))
    have hfin : p.length ≤ Fintype.card M := by
      have h1 := hcard (Fin.last p.length)
      have h2 : (p (Fin.last p.length) : Set M).toFinset.card ≤ Fintype.card M :=
        Finset.card_le_univ _
      exact le_trans h1 h2
    exact Nat.cast_le.mpr hfin
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- In a semimodule `M` of finite length `r`, every weakly increasing chain of length `r + 1`
has an adjacent equality. -/
theorem HasFiniteLength.exists_eq_succ_of_mono (hM : HasFiniteLength S M)
    (c : Fin ((semimoduleLength S M).toNat + 2) → Submodule S M) (hc : Monotone c) :
    ∃ i : Fin ((semimoduleLength S M).toNat + 1), c i.castSucc = c i.succ := by
  by_contra h
  push Not at h
  have hstrict : StrictMono c :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ lt_of_le_of_ne (hc i.castSucc_le_succ) (h i)
  let p : LTSeries (Submodule S M) :=
    { length := (semimoduleLength S M).toNat + 1
      toFun := c
      step := fun i ↦ hstrict i.castSucc_lt_succ }
  have hlen := ltSeries_length_le_semimoduleLength p
  have hcast : ((semimoduleLength S M).toNat : ℕ∞) = semimoduleLength S M := ENat.natCast_toNat hM
  rw [← hcast] at hlen
  have hnat : (semimoduleLength S M).toNat + 1 ≤ (semimoduleLength S M).toNat :=
    Nat.cast_le.mp hlen
  omega

/-- In a semimodule `M` of finite length `r`, every weakly decreasing chain of length `r + 1`
has an adjacent equality. -/
theorem HasFiniteLength.exists_eq_succ_of_anti (hM : HasFiniteLength S M)
    (c : Fin ((semimoduleLength S M).toNat + 2) → Submodule S M) (hc : Antitone c) :
    ∃ i : Fin ((semimoduleLength S M).toNat + 1), c i.castSucc = c i.succ := by
  let d : Fin ((semimoduleLength S M).toNat + 2) → Submodule S M := fun i ↦ c i.rev
  have hd : Monotone d := fun i j hij ↦ hc (Fin.rev_le_rev.mpr hij)
  obtain ⟨j, hj⟩ := hM.exists_eq_succ_of_mono d hd
  refine ⟨j.rev, ?_⟩
  have h1 : j.rev.castSucc = j.succ.rev := by ext; simp [Fin.val_rev]
  have h2 : j.rev.succ = j.castSucc.rev := by ext; simp [Fin.val_rev]; omega
  rw [h1, h2]
  exact hj.symm

/-- Every finite-length semimodule is finitely generated (Section 3). -/
theorem HasFiniteLength.module_finite (hM : HasFiniteLength S M) : Module.Finite S M := by
  classical
  rw [Module.finite_def]
  by_contra hnotfg
  have hstep : ∀ s : Finset M, ∃ x : M, x ∉ Submodule.span S (s : Set M) := by
    intro s
    by_contra hall
    push Not at hall
    have htop : Submodule.span S (s : Set M) = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    exact hnotfg ⟨s, htop⟩
  let step : Finset M → Finset M := fun s ↦ insert (hstep s).choose s
  let gen : ℕ → Finset M := fun n ↦ step^[n] ∅
  have hgen_succ : ∀ n, gen (n + 1) = insert (hstep (gen n)).choose (gen n) := fun n ↦
    Function.iterate_succ_apply' step n ∅
  have hstrict : StrictMono (fun n : ℕ ↦ Submodule.span S (gen n : Set M)) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [hgen_succ n, Finset.coe_insert]
    have hsub : Submodule.span S (gen n : Set M) ≤
        Submodule.span S (insert (hstep (gen n)).choose (gen n) : Set M) :=
      Submodule.span_mono (Set.subset_insert _ _)
    refine lt_of_le_of_ne hsub fun heq ↦ ?_
    have hmem : (hstep (gen n)).choose ∈
        Submodule.span S (insert (hstep (gen n)).choose (gen n) : Set M) :=
      Submodule.subset_span (Set.mem_insert _ _)
    rw [← heq] at hmem
    exact (hstep (gen n)).choose_spec hmem
  let p : LTSeries (Submodule S M) :=
    { length := (semimoduleLength S M).toNat + 1
      toFun := fun i ↦ Submodule.span S (gen i.val : Set M)
      step := fun i ↦ hstrict i.castSucc_lt_succ }
  have hlen := ltSeries_length_le_semimoduleLength p
  rw [← ENat.natCast_toNat hM] at hlen
  have hnat : (semimoduleLength S M).toNat + 1 ≤ (semimoduleLength S M).toNat :=
    Nat.cast_le.mp hlen
  omega

/-- Lemma 3.3 (`finitemap`): For any linear map `φ : M →ₗ[S] N`, `ℓ(im φ) ≤ ℓ(M)`. -/
theorem semimoduleLength_range_le {N : Type w} [AddCommMonoid N] [Module S N]
    (φ : M →ₗ[S] N) :
    semimoduleLength S (LinearMap.range φ) ≤ semimoduleLength S M := by
  rw [semimoduleLength_le_iff]
  intro p
  let f : Submodule S (LinearMap.range φ) → Submodule S M :=
    fun L ↦ Submodule.comap φ.rangeRestrict L
  have hf : StrictMono f := by
    intro A B hAB
    refine lt_of_le_of_ne (Submodule.comap_mono hAB.le) fun heq ↦ ?_
    apply hAB.ne
    apply le_antisymm hAB.le
    intro y hy
    obtain ⟨x, hx⟩ := LinearMap.surjective_rangeRestrict φ y
    have hxB : x ∈ f B := by rwa [Submodule.mem_comap, hx]
    rw [← heq] at hxB
    rwa [Submodule.mem_comap, hx] at hxB
  let q : LTSeries (Submodule S M) :=
    { length := p.length
      toFun := fun i ↦ f (p i)
      step := fun i ↦ hf (p.step i) }
  exact ltSeries_length_le_semimoduleLength q

/-- The image of a linear map from a finite-length semimodule has finite length. -/
theorem HasFiniteLength.range {N : Type w} [AddCommMonoid N] [Module S N]
    (hM : HasFiniteLength S M) (φ : M →ₗ[S] N) :
    HasFiniteLength S (LinearMap.range φ) :=
  ne_top_of_le_ne_top hM (semimoduleLength_range_le φ)

/-- A surjective linear image of a semimodule has length at most that of the domain. -/
theorem semimoduleLength_le_of_surjective {N : Type w} [AddCommMonoid N] [Module S N]
    (φ : M →ₗ[S] N) (hφ : Function.Surjective φ) :
    semimoduleLength S N ≤ semimoduleLength S M := by
  have heq : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ
  have e : LinearMap.range φ ≃ₗ[S] N :=
    (LinearEquiv.ofEq _ _ heq).trans Submodule.topEquiv
  rw [← semimoduleLength_congr e]
  exact semimoduleLength_range_le φ

end Length

/-! ### Artinian semirings -/

section ArtinianSemiring

/-- A commutative semiring `S` is *Artinian* if every finitely generated `S`-semimodule has
finite length (Section 3, Definition 3.7). -/
def IsArtinianSemiring (S : Type u) [CommSemiring S] : Prop :=
  ∀ (M : Type u) [AddCommMonoid M] [Module S M], Module.Finite S M → HasFiniteLength S M

theorem isArtinianSemiring_iff {S : Type u} [CommSemiring S] :
    IsArtinianSemiring S ↔
      ∀ (M : Type u) [AddCommMonoid M] [Module S M], Module.Finite S M → HasFiniteLength S M :=
  Iff.rfl

private theorem hasFiniteLength_of_fin_free {S : Type u} [CommSemiring S]
    (hfree : ∀ n : ℕ, HasFiniteLength S (Fin n → S))
    {M : Type v} [AddCommMonoid M] [Module S M] (hfin : Module.Finite S M) :
    HasFiniteLength S M := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp hfin
  let e := s.equivFin
  let g : Fin s.card → M := fun i ↦ (e.symm i).1
  let φ : (Fin s.card → S) →ₗ[S] M := Fintype.linearCombination S g
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    intro x hx
    refine ⟨Pi.single (e ⟨x, hx⟩) (1 : S), ?_⟩
    simp [φ, g, Fintype.linearCombination_apply_single]
  exact ne_top_of_le_ne_top (hfree s.card) (semimoduleLength_le_of_surjective φ hsurj)

theorem isArtinianSemiring_iff_fin_free {S : Type u} [CommSemiring S] :
    IsArtinianSemiring S ↔ ∀ n : ℕ, HasFiniteLength S (Fin n → S) := by
  constructor
  · intro hS n
    exact hS (Fin n → S) inferInstance
  · intro hfree M _ _ hfin
    exact hasFiniteLength_of_fin_free hfree hfin

/-- Over an Artinian semiring `S`, every finitely generated `S`-semimodule in any universe has
finite length. -/
theorem IsArtinianSemiring.hasFiniteLength_of_finite {S : Type u} [CommSemiring S]
    (hS : IsArtinianSemiring S) {M : Type v} [AddCommMonoid M] [Module S M]
    (hfin : Module.Finite S M) : HasFiniteLength S M :=
  hasFiniteLength_of_fin_free (isArtinianSemiring_iff_fin_free.mp hS) hfin

/-- Every finite commutative semiring is Artinian (Section 3). -/
theorem isArtinianSemiring_of_finite {S : Type u} [CommSemiring S] [Finite S] :
    IsArtinianSemiring S := by
  rw [isArtinianSemiring_iff_fin_free]
  intro n
  exact hasFiniteLength_of_finite

end ArtinianSemiring

/-! ### Pseudoregular endomorphisms -/

section Pseudoregular

variable {S : Type u} {M : Type v} [Semiring S] [AddCommMonoid M] [Module S M]

/-- An endomorphism `α ∈ End(M)` is *pseudoregular* if `im α = im (α ^ 2)`
(Section 4, Definition 4.2). -/
def IsPseudoregular (α : Module.End S M) : Prop :=
  LinearMap.range α = LinearMap.range (α ^ 2)

theorem isPseudoregular_iff {α : Module.End S M} :
    IsPseudoregular α ↔ LinearMap.range α = LinearMap.range (α ^ 2) :=
  Iff.rfl

theorem isPseudoregular_zero : IsPseudoregular (0 : Module.End S M) := by
  simp [IsPseudoregular, sq]

theorem isPseudoregular_one : IsPseudoregular (1 : Module.End S M) := by
  simp [IsPseudoregular]

theorem isPseudoregular_of_surjective {α : Module.End S M} (hα : Function.Surjective α) :
    IsPseudoregular α := by
  have h2 : Function.Surjective (α * α) := hα.comp hα
  rw [IsPseudoregular, sq, LinearMap.range_eq_top.mpr hα, LinearMap.range_eq_top.mpr h2]

end Pseudoregular

/-! ### Dual isomorphism for finite-rank free semimodules -/

section FreeDual

/-- For any commutative semiring `S` and finite type `Q`, the dual semimodule `(S^Q)∨` is
isomorphic to `S^Q` (Section 2). -/
noncomputable def piDualEquiv (S : Type u) [CommSemiring S] (Q : Type w) [Finite Q] :
    Module.Dual S (Q → S) ≃ₗ[S] (Q → S) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact
    { toFun := fun f q ↦ f (Pi.single q 1)
      map_add' := fun f g ↦ by ext q; simp
      map_smul' := fun r f ↦ by ext q; simp
      invFun := fun a ↦
        { toFun := fun v ↦ ∑ q : Q, a q * v q
          map_add' := fun v w ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r v ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            ring }
      left_inv := fun f ↦ by
        refine LinearMap.ext fun v ↦ ?_
        have hv : v = ∑ q : Q, v q • Pi.single q (1 : S) := by
          ext p
          simp [Finset.sum_apply, Pi.single_apply]
        change (∑ q : Q, f (Pi.single q 1) * v q) = f v
        conv_rhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      right_inv := fun a ↦ by
        ext q
        simp [Pi.single_apply] }

end FreeDual

/-! ### Weighted languages, linear representations, and quasipowers -/

section WeightedLanguages

/-- A *linear representation* `(Q, in, out, μ)` over alphabet `α`, commutative semiring `S`,
and state type `Q` (Section 2). -/
@[ext]
structure LinearRepresentation (α : Type u) (S : Type v) [CommSemiring S] (Q : Type w) where
  /-- Input linear functional `in ∈ (S^Q)∨`. -/
  input : Module.Dual S (Q → S)
  /-- Output vector `out ∈ S^Q`. -/
  output : Q → S
  /-- Monoid homomorphism `μ : α* → End(S^Q)`. -/
  transition : FreeMonoid α →* Module.End S (Q → S)

namespace LinearRepresentation

variable {α : Type u} {S : Type v} [CommSemiring S] {Q : Type w}

/-- The weighted language computed by a linear representation:
`eval rep w = in (μ(w) out)`. -/
def eval (rep : LinearRepresentation α S Q) (w : FreeMonoid α) : S :=
  rep.input (rep.transition w rep.output)

theorem eval_eq (rep : LinearRepresentation α S Q) (w : FreeMonoid α) :
    rep.eval w = rep.input (rep.transition w rep.output) := by
  rfl

/-- Predicate stating that `rep` is a linear representation of weighted language `L`. -/
def Represents (rep : LinearRepresentation α S Q) (L : FreeMonoid α → S) : Prop :=
  ∀ w : FreeMonoid α, L w = rep.eval w

theorem represents_iff (rep : LinearRepresentation α S Q) (L : FreeMonoid α → S) :
    rep.Represents L ↔ ∀ w : FreeMonoid α, L w = rep.eval w :=
  Iff.rfl

theorem Represents.apply {rep : LinearRepresentation α S Q} {L : FreeMonoid α → S}
    (h : rep.Represents L) (w : FreeMonoid α) : L w = rep.eval w :=
  h w

theorem represents_self (rep : LinearRepresentation α S Q) : rep.Represents rep.eval :=
  fun _ ↦ rfl

/-- Transport a linear representation along a bijection of state sets. -/
def reindex {Q' : Type*} (rep : LinearRepresentation α S Q) (e : Q ≃ Q') :
    LinearRepresentation α S Q' :=
  let lin : (Q → S) ≃ₗ[S] (Q' → S) := LinearEquiv.funCongrLeft S S e.symm
  { input := rep.input.comp lin.symm.toLinearMap
    output := lin rep.output
    transition :=
      { toFun := fun w ↦ (lin.toLinearMap.comp (rep.transition w)).comp lin.symm.toLinearMap
        map_one' := by
          ext v q'
          change lin (rep.transition 1 (lin.symm v)) q' = v q'
          rw [map_one, one_apply_eq_self, LinearEquiv.apply_symm_apply]
        map_mul' := fun w₁ w₂ ↦ by
          ext v q'
          change lin (rep.transition (w₁ * w₂) (lin.symm v)) q' =
            lin (rep.transition w₁ (lin.symm (lin (rep.transition w₂ (lin.symm v))))) q'
          rw [LinearEquiv.symm_apply_apply, map_mul, mul_apply_eq_comp] } }

theorem eval_reindex {Q' : Type*} (rep : LinearRepresentation α S Q) (e : Q ≃ Q')
    (w : FreeMonoid α) : (rep.reindex e).eval w = rep.eval w := by
  let lin : (Q → S) ≃ₗ[S] (Q' → S) := LinearEquiv.funCongrLeft S S e.symm
  change rep.input (lin.symm (lin (rep.transition w (lin.symm (lin rep.output))))) =
    rep.input (rep.transition w rep.output)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end LinearRepresentation

/-- A weighted language `L : α* → S` is *recognizable* if it admits a linear representation with
a finite state set (Section 2). -/
def IsRecognizable {α : Type u} {S : Type v} [CommSemiring S] (L : FreeMonoid α → S) : Prop :=
  ∃ (n : ℕ) (rep : LinearRepresentation α S (Fin n)), rep.Represents L

theorem isRecognizable_iff {α : Type u} {S : Type v} [CommSemiring S] (L : FreeMonoid α → S) :
    IsRecognizable L ↔ ∃ (n : ℕ) (rep : LinearRepresentation α S (Fin n)), rep.Represents L :=
  Iff.rfl

/-- Universe-polymorphic characterization of recognizability via any finite state type `Q`. -/
theorem isRecognizable_iff_exists_finite {α : Type u} {S : Type v} [CommSemiring S]
    (L : FreeMonoid α → S) :
    IsRecognizable L ↔
      ∃ (Q : Type w) (_ : Finite Q) (rep : LinearRepresentation α S Q), rep.Represents L := by
  constructor
  · rintro ⟨n, rep, hrep⟩
    refine ⟨ULift.{w} (Fin n), inferInstance, rep.reindex Equiv.ulift.symm, fun w ↦ ?_⟩
    rw [LinearRepresentation.eval_reindex, hrep w]
  · rintro ⟨Q, hfin, rep, hrep⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
    refine ⟨n, rep.reindex e, fun w ↦ ?_⟩
    rw [LinearRepresentation.eval_reindex, hrep w]

private theorem freeMonoid_ext_toList {α : Type u} {u v : FreeMonoid α}
    (h : FreeMonoid.toList u = FreeMonoid.toList v) : u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

/-- Word length in the free monoid `α*`. -/
def wordLength {α : Type u} (w : FreeMonoid α) : ℕ :=
  (FreeMonoid.toList w).length

theorem wordLength_eq {α : Type u} (w : FreeMonoid α) :
    wordLength w = (FreeMonoid.toList w).length := by
  rfl

@[simp] theorem wordLength_ofList {α : Type u} (l : List α) :
    wordLength (FreeMonoid.ofList l) = l.length := by
  simp [wordLength]

@[simp] theorem wordLength_one {α : Type u} : wordLength (1 : FreeMonoid α) = 0 := by
  simp [wordLength]

@[simp] theorem wordLength_of {α : Type u} (a : α) : wordLength (FreeMonoid.of a) = 1 := by
  simp [wordLength]

@[simp] theorem wordLength_mul {α : Type u} (u v : FreeMonoid α) :
    wordLength (u * v) = wordLength u + wordLength v := by
  simp [wordLength]

@[simp] theorem wordLength_pow {α : Type u} (x : FreeMonoid α) (k : ℕ) :
    wordLength (x ^ k) = k * wordLength x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, wordLength_mul, ih, Nat.succ_mul]

theorem wordLength_eq_zero_iff {α : Type u} {w : FreeMonoid α} :
    wordLength w = 0 ↔ w = 1 := by
  rw [wordLength, List.length_eq_zero_iff]
  exact ⟨fun h ↦ by rw [← FreeMonoid.ofList_toList w, h]; rfl, fun h ↦ by simp [h]⟩

theorem wordLength_pos_iff {α : Type u} {w : FreeMonoid α} :
    0 < wordLength w ↔ w ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wordLength_eq_zero_iff]

/-- Contiguous subword (factor) relation in `α*`: `x` is a subword of `w` if `w = u x v`. -/
def IsSubword {α : Type u} (x w : FreeMonoid α) : Prop :=
  ∃ u v : FreeMonoid α, w = u * x * v

theorem isSubword_iff {α : Type u} {x w : FreeMonoid α} :
    IsSubword x w ↔ ∃ u v : FreeMonoid α, w = u * x * v :=
  Iff.rfl

theorem IsSubword.refl {α : Type u} (w : FreeMonoid α) : IsSubword w w :=
  ⟨1, 1, by simp⟩

theorem IsSubword.trans {α : Type u} {x y z : FreeMonoid α}
    (hxy : IsSubword x y) (hyz : IsSubword y z) : IsSubword x z := by
  rcases hxy with ⟨u₁, v₁, rfl⟩
  rcases hyz with ⟨u₂, v₂, rfl⟩
  exact ⟨u₂ * u₁, v₁ * v₂, by simp [mul_assoc]⟩

theorem isSubword_mul_left {α : Type u} (u v : FreeMonoid α) : IsSubword u (u * v) :=
  ⟨1, v, by simp⟩

theorem isSubword_mul_right {α : Type u} (u v : FreeMonoid α) : IsSubword v (u * v) :=
  ⟨u, 1, by simp⟩

theorem ofList_drop_take_isSubword {α : Type u} (w : FreeMonoid α) (a b : ℕ) :
    IsSubword (FreeMonoid.ofList (((FreeMonoid.toList w).drop a).take b)) w := by
  let l := FreeMonoid.toList w
  refine ⟨FreeMonoid.ofList (l.take a), FreeMonoid.ofList (l.drop (a + b)), ?_⟩
  apply freeMonoid_ext_toList
  simp only [FreeMonoid.toList_mul, l]
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- Quasipowers of order `n` in `α*` (Section 5, Definition 5.2). -/
inductive IsQuasipower {α : Type u} : ℕ → FreeMonoid α → Prop
  | zero {w : FreeMonoid α} (hw : w ≠ 1) : IsQuasipower 0 w
  | succ {n : ℕ} {u v : FreeMonoid α} (hu : IsQuasipower n u) :
      IsQuasipower (n + 1) (u * v * u)

theorem IsQuasipower.ne_one {α : Type u} {n : ℕ} {w : FreeMonoid α}
    (hw : IsQuasipower n w) : w ≠ 1 := by
  induction hw with
  | zero h => exact h
  | @succ _ u v _ ih =>
    intro h
    have hlen : wordLength (u * v * u) = 0 := by rw [h, wordLength_one]
    rw [wordLength_mul, wordLength_mul] at hlen
    have hu : wordLength u = 0 := by omega
    exact ih (wordLength_eq_zero_iff.mp hu)

end WeightedLanguages

end Papers.arxiv_2309_02758

end
