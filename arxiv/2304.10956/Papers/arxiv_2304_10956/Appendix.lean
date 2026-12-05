module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Category.BddDistLat
public import Mathlib.Order.PrimeIdeal
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Order.Priestley

import Mathlib.Order.PrimeSeparator

/-!
# Ultrafilter Kleisli Preliminaries, the Two-Element Poset, and Lattice Separation Properties

This module formalizes the foundational preliminaries on the ultrafilter monad $\beta$, the
universe-polymorphic two-element bounded distributive lattice and Priestley space
$\mathbf{2} = \{0 < 1\}$, and the lattice and ultrafilter separation results from Appendix A of
Lingyuan Ye, *Ultraposet, Distributive Lattice, and Coherent Locale* (`arXiv:2304.10956v1`).

## Main declarations

- `kleisliPair`, `kleisliPairMap`: Kleisli pairing
  $\langle \mu, \nu \rangle$ of an ultrafilter family $\mu : T \to \beta S$ with an ultrafilter
  $\nu \in \beta T$ (and its pointwise extension to $\nu : R \to \beta T$), together with monadic
  unit, associativity, pushforward, and Stone–Čech convergence laws
  (`kleisliPair_pure_right`, `kleisliPair_pure_left`,
  `kleisliPair_assoc`, `kleisliPair_eq_joinM_map`,
  `kleisliPairMap_pure_right`, `kleisliPairMap_assoc`,
  `kleisliPairMap_comp_right`).
- `ultrafilter_map_injective_of_injective`, `mem_range_ultrafilter_map_iff_of_injective`:
  injectivity and range characterization of ultrafilter pushforward $i_* : \beta S \to \beta T$
  along an injection $i : S \hookrightarrow T$.
- `TwoPoset`: universe-polymorphic two-element lattice $\mathbf{2} = \{0 < 1\}$ equipped with
  `LinearOrder`, `CompleteBooleanAlgebra`, `Fintype`, `DecidableEq`, `Inhabited`, `Nontrivial`,
  discrete `TopologicalSpace`, `DiscreteTopology`, `CompactSpace`, `T2Space`,
  `OrderClosedTopology`, `PriestleySpace`, and `TwoPoset.orderIsoBool`.
- `exists_maximal_ideal_disjoint_pfilter`,
  `isPrime_of_maximal_ideal_disjoint_pfilter`,
  `exists_maximal_pfilter_disjoint_ideal`,
  `isPrime_of_maximal_pfilter_disjoint_ideal`: Zorn extension of disjoint ideals and
  filters in a distributive lattice to maximal disjoint ideals and filters, and primality of such
  maximal extensions.
- `HasFiniteIntersectionProperty`,
  `exists_ultrafilter_of_hasFiniteIntersectionProperty`,
  `exists_ultrafilter_of_finite_iInter_nonempty`: finite intersection property and
  ultrafilter extension for set families.
- `instPartialOrderBoundedLatticeHom`, `boundedLatticeHom_le_def`,
  `TwoPoset.exists_boundedLatticeHom_eq_iff_isPrime_ideal`,
  `boundedLatticeHomTwoOrderIsoPrimeIdealDual`,
  `homTwoOrderIsoPrimeIdealDual`: pointwise order on bounded lattice morphisms,
  prime-ideal characterization of bounded distributive lattice morphisms $D \to \mathbf{2}$, and
  contravariant order isomorphism with prime ideals of $D$.
- `coe_eq_biInter_isPrime`, `eq_sInf_isPrime_ge`,
  `exists_isPrime_ideal_mem_notMem_of_not_le`: representation of every ideal of a
  distributive lattice as the intersection of prime ideals containing it, and completeness of
  propositional logic via prime-ideal separation of non-inequalities $p \not\le q$.

## Source correspondence

Corresponds to `arXiv:2304.10956v1` (`ultrposet.tex`):

- `\label{sec:basic}` (lines 76–105) and `\label{rem:converge}` (lines 106–110):
  `kleisliPair`, `kleisliPairMap`, `kleisliPair_pure_right`,
  `kleisliPair_pure_left`, `kleisliPair_assoc`,
  `kleisliPair_eq_joinM_map`, `tendsto_kleisliPair`,
  `kleisliPairMap_pure_right`, `kleisliPairMap_assoc`,
  `kleisliPairMap_comp_right`, `ultrafilter_map_injective_of_injective`,
  `mem_range_ultrafilter_map_iff_of_injective`.
- `\label{sec:basic}` (lines 222–227): `TwoPoset`, `TwoPoset.equivBool`,
  `TwoPoset.orderIsoBool`, and its complete Boolean and compact ordered Priestley instances.
- `\label{app}`, `\label{lem:dismax}` (lines 1044–1057):
  `exists_maximal_ideal_disjoint_pfilter`,
  `isPrime_of_maximal_ideal_disjoint_pfilter`,
  `exists_maximal_pfilter_disjoint_ideal`,
  `isPrime_of_maximal_pfilter_disjoint_ideal`.
- `\label{lem:maximalideal}` (lines 1063–1070):
  `HasFiniteIntersectionProperty`,
  `exists_ultrafilter_of_hasFiniteIntersectionProperty`,
  `exists_ultrafilter_of_finite_iInter_nonempty`.
- `\label{lem:modelprim}` (lines 1076–1083):
  `TwoPoset.exists_boundedLatticeHom_eq_iff_isPrime_ideal`,
  `TwoPoset.exists_boundedLatticeHom_coe_eq_iff_isPrime_ideal`,
  `boundedLatticeHomTwoOrderIsoPrimeIdealDual`,
  `homTwoOrderIsoPrimeIdealDual`.
- `\label{lem:idealintersecprime}` (lines 1087–1092):
  `coe_eq_biInter_isPrime`, `eq_sInf_isPrime_ge`.
- `\label{cor:completeness}` (lines 1094–1099):
  `exists_isPrime_ideal_mem_notMem_of_not_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2304_10956

/-! ### Ultrafilter Kleisli pairing and pushforward preliminaries -/

section Kleisli

open Ultrafilter

variable {S T R W : Type*}

/-- Kleisli pairing $\langle \mu, \nu \rangle$ of an ultrafilter-valued family
$\mu : T \to \beta S$ with an ultrafilter $\nu \in \beta T$, defined via monadic bind
`ν.bind μ`. -/
def kleisliPair (μ : T → Ultrafilter S) (ν : Ultrafilter T) : Ultrafilter S := ν.bind μ

/-- Definitional unfolding of `kleisliPair`. -/
theorem kleisliPair_def (μ : T → Ultrafilter S) (ν : Ultrafilter T) :
    kleisliPair μ ν = ν.bind μ := rfl

@[simp, grind =]
theorem coe_kleisliPair (μ : T → Ultrafilter S) (ν : Ultrafilter T) :
    ((kleisliPair μ ν : Ultrafilter S) : Filter S) =
      Filter.bind (ν : Filter T) (fun t ↦ (μ t : Filter S)) := rfl

@[simp, grind =]
theorem mem_kleisliPair_iff {μ : T → Ultrafilter S} {ν : Ultrafilter T} {A : Set S} :
    A ∈ kleisliPair μ ν ↔ {t : T | A ∈ μ t} ∈ ν := Filter.mem_bind'

@[simp, grind =]
theorem kleisliPair_pure_right (μ : T → Ultrafilter S) (t : T) :
    kleisliPair μ (pure t) = μ t := by ext A; simp

@[simp]
theorem kleisliPair_pure_left (i : T → S) (ν : Ultrafilter T) :
    kleisliPair (fun t ↦ pure (i t)) ν = ν.map i := by ext A; simp; rfl

@[simp, grind =]
theorem kleisliPair_pure_comp (i : T → S) (ν : Ultrafilter T) :
    kleisliPair (pure ∘ i) ν = ν.map i := kleisliPair_pure_left i ν

/-- Kleisli associativity $\langle \mu, \langle \nu, \lambda \rangle \rangle =
\langle r \mapsto \langle \mu, \nu_r \rangle, \lambda \rangle$ for ultrafilters. -/
theorem kleisliPair_assoc (μ : T → Ultrafilter S) (ν : R → Ultrafilter T) (lam : Ultrafilter R) :
    kleisliPair μ (kleisliPair ν lam) = kleisliPair (fun r ↦ kleisliPair μ (ν r)) lam := by
  ext A; simp

/-- Pushforward commutes with `kleisliPair` on the left family. -/
theorem map_kleisliPair (f : S → R) (μ : T → Ultrafilter S) (ν : Ultrafilter T) :
    (kleisliPair μ ν).map f = kleisliPair (fun t ↦ (μ t).map f) ν := by ext A; simp

/-- Precomposing the right ultrafilter with a pushforward rewrites `kleisliPair` via function
composition on the family. -/
theorem kleisliPair_map (μ : T → Ultrafilter S) (g : R → T) (lam : Ultrafilter R) :
    kleisliPair μ (lam.map g) = kleisliPair (μ ∘ g) lam := by ext A; simp

/-- `kleisliPair μ ν` coincides with the monadic multiplication `joinM` applied to the
pushforward ultrafilter `ν.map μ` on `Ultrafilter S`. -/
theorem kleisliPair_eq_joinM_map (μ : T → Ultrafilter S) (ν : Ultrafilter T) :
    kleisliPair μ ν = joinM (ν.map μ) := by
  ext A
  change A ∈ kleisliPair μ ν ↔ A ∈ (ν.map μ).bind id
  simp; rfl

/-- In the Stone–Čech topology on `Ultrafilter S`, `μ` tends along `ν` to `kleisliPair μ ν`. -/
theorem tendsto_kleisliPair (μ : T → Ultrafilter S) (ν : Ultrafilter T) :
    Filter.Tendsto μ (ν : Filter T) (𝓝 (kleisliPair μ ν)) := by
  rw [Filter.Tendsto, ← coe_map, ultrafilter_converges_iff]
  exact kleisliPair_eq_joinM_map μ ν

/-- Unique Stone–Čech convergence characterization of `kleisliPair μ ν`: the pushforward
`ν.map μ` converges to `θ` in `Ultrafilter S` if and only if `θ = kleisliPair μ ν`. -/
theorem map_le_nhds_iff_eq_kleisliPair {μ : T → Ultrafilter S} {ν : Ultrafilter T}
    {θ : Ultrafilter S} :
    ((ν.map μ : Ultrafilter (Ultrafilter S)) : Filter (Ultrafilter S)) ≤ 𝓝 θ ↔
      θ = kleisliPair μ ν := by
  rw [ultrafilter_converges_iff, kleisliPair_eq_joinM_map]

/-- Pointwise Kleisli pairing $\langle \mu, \nu \rangle : R \to \beta S$ of families
$\mu : T \to \beta S$ and $\nu : R \to \beta T$, sending $r \mapsto \langle \mu, \nu_r \rangle$. -/
def kleisliPairMap (μ : T → Ultrafilter S) (ν : R → Ultrafilter T) : R → Ultrafilter S :=
  fun r ↦ kleisliPair μ (ν r)

/-- Definitional unfolding of `kleisliPairMap`. -/
theorem kleisliPairMap_def (μ : T → Ultrafilter S) (ν : R → Ultrafilter T) :
    kleisliPairMap μ ν = fun r ↦ kleisliPair μ (ν r) := rfl

@[simp, grind =]
theorem kleisliPairMap_apply (μ : T → Ultrafilter S) (ν : R → Ultrafilter T) (r : R) :
    kleisliPairMap μ ν r = kleisliPair μ (ν r) := rfl

@[simp, grind =]
theorem kleisliPairMap_pure_right (μ : T → Ultrafilter S) :
    kleisliPairMap μ pure = μ := by funext t; simp

@[simp]
theorem kleisliPairMap_pure_left (i : T → S) (ν : R → Ultrafilter T) :
    kleisliPairMap (fun t ↦ pure (i t)) ν = fun r ↦ (ν r).map i := by funext r; simp

@[simp, grind =]
theorem kleisliPairMap_pure_comp (i : T → S) (ν : R → Ultrafilter T) :
    kleisliPairMap (pure ∘ i) ν = fun r ↦ (ν r).map i := kleisliPairMap_pure_left i ν

/-- Associativity $\langle \mu, \langle \nu, \lambda \rangle \rangle =
\langle \langle \mu, \nu \rangle, \lambda \rangle$ for pointwise Kleisli pairing of ultrafilter
families. -/
theorem kleisliPairMap_assoc (μ : T → Ultrafilter S) (ν : R → Ultrafilter T)
    (lam : W → Ultrafilter R) :
    kleisliPairMap μ (kleisliPairMap ν lam) = kleisliPairMap (kleisliPairMap μ ν) lam := by
  funext w; exact kleisliPair_assoc μ ν (lam w)

/-- Pointwise naturality $\langle \mu, \nu \circ g \rangle = \langle \mu, \nu \rangle \circ g$ in
the second argument of `kleisliPairMap`. -/
theorem kleisliPairMap_comp_right (μ : T → Ultrafilter S) (ν : R → Ultrafilter T) (g : W → R) :
    kleisliPairMap μ (ν ∘ g) = kleisliPairMap μ ν ∘ g := rfl

end Kleisli

section InjectivePushforward

open Ultrafilter

variable {S T : Type*}

@[scoped simp, scoped grind =]
theorem ultrafilter_map_comap {i : S → T} (ν : Ultrafilter T) (hi : Function.Injective i)
    (h : Set.range i ∈ ν) :
    (ν.comap hi h).map i = ν := by
  ext B
  rw [mem_map, mem_comap, Set.image_preimage_eq_inter_range]
  exact ⟨fun hB ↦ Filter.mem_of_superset hB Set.inter_subset_left, fun hB ↦ Filter.inter_mem hB h⟩

@[scoped simp, scoped grind =]
theorem ultrafilter_comap_map {i : S → T} (μ : Ultrafilter S) (hi : Function.Injective i)
    (h : Set.range i ∈ μ.map i := by rw [mem_map, Set.preimage_range]; exact Filter.univ_mem) :
    (μ.map i).comap hi h = μ := by
  ext A
  rw [mem_comap, mem_map, Set.preimage_image_eq A hi]

/-- Pushforward of ultrafilters along an injective function $i : S \hookrightarrow T$ is
injective. -/
theorem ultrafilter_map_injective_of_injective {i : S → T} (hi : Function.Injective i) :
    Function.Injective (Ultrafilter.map i) := by
  intro μ₁ μ₂ h
  have h₁ : Set.range i ∈ μ₁.map i := by
    rw [mem_map, Set.preimage_range]
    exact Filter.univ_mem
  rw [← ultrafilter_comap_map μ₁ hi h₁, ← ultrafilter_comap_map μ₂ hi (h ▸ h₁)]
  congr 1

/-- An ultrafilter $\nu \in \beta T$ lies in the image of $i_* : \beta S \to \beta T$ for an
injective map $i : S \hookrightarrow T$ if and only if $\mathrm{range}(i) \in \nu$. -/
theorem mem_range_ultrafilter_map_iff_of_injective {i : S → T} (hi : Function.Injective i)
    {ν : Ultrafilter T} :
    ν ∈ Set.range (Ultrafilter.map i) ↔ Set.range i ∈ ν := by
  refine ⟨?_, fun h ↦ ⟨ν.comap hi h, ultrafilter_map_comap ν hi h⟩⟩
  rintro ⟨μ, rfl⟩
  rw [mem_map, Set.preimage_range]
  exact Filter.univ_mem

end InjectivePushforward

/-! ### Universe-polymorphic two-element lattice $\mathbf{2} = \{0 < 1\}$ -/

section TwoPosetCarrier

universe u

/-- Universe-polymorphic two-element poset $\mathbf{2} = \{0 < 1\}$ (`⊥ < ⊤`), modeled on
`ULift.{u} Bool` so that `TwoPoset.{u} : Type u` in every universe `u`. -/
structure TwoPoset : Type u where
  /-- Construct an element of `TwoPoset` from a universe-lifted Boolean value. -/
  ofULift ::
  /-- Underlying universe-lifted Boolean value (`false` for `⊥`, `true` for `⊤`). -/
  toULift : ULift.{u} Bool
  deriving DecidableEq

namespace TwoPoset

/-- Construct an element of `TwoPoset.{u}` from a Boolean value (`false` for `⊥`,
`true` for `⊤`). -/
def ofBool (b : Bool) : TwoPoset.{u} :=
  ⟨ULift.up b⟩

/-- Definitional unfolding of `TwoPoset.ofBool`. -/
theorem ofBool_def (b : Bool) : ofBool.{u} b = ⟨ULift.up b⟩ :=
  rfl

/-- Underlying Boolean value of an element of `TwoPoset.{u}` (`false` for `⊥`,
`true` for `⊤`). -/
def toBool (x : TwoPoset.{u}) : Bool :=
  x.toULift.down

/-- Definitional unfolding of `TwoPoset.toBool`. -/
theorem toBool_def (x : TwoPoset.{u}) : x.toBool = x.toULift.down :=
  rfl

@[simp, grind =]
theorem toBool_ofBool (b : Bool) : (ofBool.{u} b).toBool = b :=
  rfl

@[simp, grind =]
theorem ofBool_toBool (x : TwoPoset.{u}) : ofBool x.toBool = x :=
  rfl

/-- Two elements of `TwoPoset.{u}` are equal when their underlying Booleans coincide. -/
@[ext]
theorem ext {x y : TwoPoset.{u}} (h : x.toBool = y.toBool) : x = y :=
  congrArg ofBool h

/-- `TwoPoset.toBool` is injective. -/
theorem toBool_injective : Function.Injective (toBool : TwoPoset.{u} → Bool) :=
  fun _ _ ↦ ext

/-- Canonical equivalence between `TwoPoset.{u}` and `Bool`. -/
def equivBool : TwoPoset.{u} ≃ Bool where
  toFun := toBool
  invFun := ofBool
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `TwoPoset.equivBool`. -/
theorem equivBool_def :
    equivBool.{u} = ⟨toBool, ofBool, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

@[simp, grind =]
theorem equivBool_apply (x : TwoPoset.{u}) : equivBool x = x.toBool :=
  rfl

@[simp, grind =]
theorem equivBool_symm_apply (b : Bool) : equivBool.{u}.symm b = ofBool b :=
  rfl

/-- Pointwise `≤` on `TwoPoset.{u}` lifted from `Bool`. -/
instance instLE : LE TwoPoset.{u} where
  le x y := x.toBool ≤ y.toBool

/-- Strict `<` on `TwoPoset.{u}` lifted from `Bool`. -/
instance instLT : LT TwoPoset.{u} where
  lt x y := x.toBool < y.toBool

/-- Binary join `⊔` on `TwoPoset.{u}` lifted from `Bool`. -/
instance instMax : Max TwoPoset.{u} where
  max x y := ofBool (x.toBool ⊔ y.toBool)

/-- Binary meet `⊓` on `TwoPoset.{u}` lifted from `Bool`. -/
instance instMin : Min TwoPoset.{u} where
  min x y := ofBool (x.toBool ⊓ y.toBool)

/-- Three-way comparison on `TwoPoset.{u}` lifted from `Bool`. -/
instance instOrd : Ord TwoPoset.{u} where
  compare x y := compare x.toBool y.toBool

/-- Linear order $0 < 1$ on `TwoPoset.{u}` transported from `Bool`. -/
instance instLinearOrder : LinearOrder TwoPoset.{u} :=
  toBool_injective.linearOrder toBool Iff.rfl Iff.rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Bounded order structure on `TwoPoset.{u}` with `⊥ = ofBool false` and
`⊤ = ofBool true`. -/
instance instBoundedOrder : BoundedOrder TwoPoset.{u} where
  top := ofBool true
  bot := ofBool false
  le_top x := Bool.le_true x.toBool
  bot_le x := Bool.false_le x.toBool

/-- Default `Inhabited` instance on `TwoPoset.{u}` pointing to `⊥`. -/
instance instInhabited : Inhabited TwoPoset.{u} where
  default := ⊥

/-- `TwoPoset.{u}` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial : Nontrivial TwoPoset.{u} where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ Bool.false_ne_true (congrArg toBool h)⟩

/-- Computable Boolean algebra structure on `TwoPoset.{u}`. -/
instance instBooleanAlgebra : BooleanAlgebra TwoPoset.{u} where
  __ := instBoundedOrder
  compl x := ofBool (!x.toBool)
  inf_compl_le_bot x := x.toBool.and_not_self.le
  top_le_sup_compl x := x.toBool.or_not_self.ge

/-- Two-element `Fintype` structure `{⊥, ⊤}` on `TwoPoset.{u}`. -/
instance instFintype : Fintype TwoPoset.{u} :=
  Fintype.ofEquiv Bool equivBool.symm

/-- Discrete topology (`⊥`) on `TwoPoset.{u}`. -/
instance instTopologicalSpace : TopologicalSpace TwoPoset.{u} :=
  ⊥

/-- `TwoPoset.{u}` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology TwoPoset.{u} where
  eq_bot := rfl

/-- `TwoPoset.{u}` is compact. -/
instance instCompactSpace : CompactSpace TwoPoset.{u} :=
  Finite.compactSpace

/-- `TwoPoset.{u}` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space TwoPoset.{u} :=
  DiscreteTopology.toT2Space

/-- `TwoPoset.{u}` has an order-closed topology (`≤` is closed in `TwoPoset × TwoPoset`). -/
instance instOrderClosedTopology : OrderClosedTopology TwoPoset.{u} where
  isClosed_le' := isClosed_discrete _

/-- `TwoPoset.{u}` satisfies the Priestley separation axiom. -/
instance instPriestleySpace : PriestleySpace TwoPoset.{u} where
  priestley {x _} hxy :=
    ⟨Set.Ici x, isClopen_discrete _, IsUpperSet.Ici x, (le_rfl : x ≤ x), hxy⟩

/-- Complete Boolean algebra structure on `TwoPoset.{u}` transported from `Bool`. -/
noncomputable instance (priority := 100) instCompleteBooleanAlgebra :
    CompleteBooleanAlgebra TwoPoset.{u} where
  __ := instBooleanAlgebra
  sSup s := ofBool (sSup (toBool '' s))
  sInf s := ofBool (sInf (toBool '' s))
  isLUB_sSup _ := ⟨fun _ hx ↦ le_sSup (Set.mem_image_of_mem toBool hx),
    fun x hx ↦ sSup_le (Set.forall_mem_image.mpr fun y hy ↦ (hx hy : y.toBool ≤ x.toBool))⟩
  isGLB_sInf _ := ⟨fun _ hx ↦ sInf_le (Set.mem_image_of_mem toBool hx),
    fun x hx ↦ le_sInf (Set.forall_mem_image.mpr fun y hy ↦ (hx hy : x.toBool ≤ y.toBool))⟩

@[simp, grind =] theorem ofBool_false : ofBool.{u} false = ⊥ := rfl

@[simp, grind =] theorem ofBool_true : ofBool.{u} true = ⊤ := rfl

@[simp, grind =] theorem toBool_bot : (⊥ : TwoPoset.{u}).toBool = false := rfl

@[simp, grind =] theorem toBool_top : (⊤ : TwoPoset.{u}).toBool = true := rfl

@[simp, grind =] theorem toBool_sup (x y : TwoPoset.{u}) : (x ⊔ y).toBool = (x.toBool ⊔ y.toBool) :=
  rfl

@[simp, grind =] theorem toBool_inf (x y : TwoPoset.{u}) : (x ⊓ y).toBool = (x.toBool ⊓ y.toBool) :=
  rfl

@[simp, grind =] theorem toBool_compl (x : TwoPoset.{u}) : xᶜ.toBool = !x.toBool := rfl

@[simp, grind =] theorem toBool_le_toBool {x y : TwoPoset.{u}} : x.toBool ≤ y.toBool ↔ x ≤ y :=
  Iff.rfl

@[simp, grind =] theorem toBool_lt_toBool {x y : TwoPoset.{u}} : x.toBool < y.toBool ↔ x < y :=
  Iff.rfl

@[simp, grind =] theorem toBool_inj {x y : TwoPoset.{u}} : x.toBool = y.toBool ↔ x = y :=
  ⟨ext, congrArg toBool⟩

@[simp, grind =] theorem toBool_eq_false_iff {x : TwoPoset.{u}} : x.toBool = false ↔ x = ⊥ :=
  toBool_inj (y := ⊥)

@[simp, grind =] theorem toBool_eq_true_iff {x : TwoPoset.{u}} : x.toBool = true ↔ x = ⊤ :=
  toBool_inj (y := ⊤)

@[simp, grind =]
theorem toBool_sSup (s : Set TwoPoset.{u}) : (sSup s).toBool = sSup (toBool '' s) := rfl

@[simp, grind =]
theorem toBool_sInf (s : Set TwoPoset.{u}) : (sInf s).toBool = sInf (toBool '' s) := rfl

/-- Every element of `TwoPoset.{u}` is either `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top (x : TwoPoset.{u}) : x = ⊥ ∨ x = ⊤ := by
  rw [← ofBool_toBool x]; cases x.toBool <;> simp

@[simp, grind =] theorem card : Fintype.card TwoPoset.{u} = 2 := by
  simpa using Fintype.card_congr equivBool.{u}

/-- The finite universe of `TwoPoset.{u}` consists of `{⊥, ⊤}`. -/
theorem univ_eq : (Finset.univ : Finset TwoPoset.{u}) = {⊥, ⊤} := by
  ext x; rcases eq_bot_or_eq_top x with rfl | rfl <;> simp

@[simp] theorem ne_bot_iff {x : TwoPoset.{u}} : x ≠ ⊥ ↔ x = ⊤ := by
  rcases eq_bot_or_eq_top x with rfl | rfl <;> simp

@[simp] theorem ne_top_iff {x : TwoPoset.{u}} : x ≠ ⊤ ↔ x = ⊥ := by
  rcases eq_bot_or_eq_top x with rfl | rfl <;> simp

/-- An element of `TwoPoset.{u}` equals `⊤` if and only if it is distinct from `⊥`. -/
theorem eq_top_iff_ne_bot {x : TwoPoset.{u}} : x = ⊤ ↔ x ≠ ⊥ := ne_bot_iff.symm

/-- An element of `TwoPoset.{u}` equals `⊥` if and only if it is distinct from `⊤`. -/
theorem eq_bot_iff_ne_top {x : TwoPoset.{u}} : x = ⊥ ↔ x ≠ ⊤ := ne_top_iff.symm

/-- Negation of `≤` in `TwoPoset.{u}` holds precisely when the left side is `⊤` and the
right side is `⊥`. -/
theorem not_le_iff {x y : TwoPoset.{u}} : ¬ x ≤ y ↔ x = ⊤ ∧ y = ⊥ := by
  rcases eq_bot_or_eq_top x with rfl | rfl <;> rcases eq_bot_or_eq_top y with rfl | rfl <;> simp

/-- In `TwoPoset.{u}`, `x ≤ ⊥` holds if and only if `x = ⊥`. -/
theorem le_bot_iff {x : TwoPoset.{u}} : x ≤ ⊥ ↔ x = ⊥ := _root_.le_bot_iff

/-- In `TwoPoset.{u}`, `⊤ ≤ x` holds if and only if `x = ⊤`. -/
theorem top_le_iff {x : TwoPoset.{u}} : ⊤ ≤ x ↔ x = ⊤ := _root_.top_le_iff

/-- Two elements of `TwoPoset.{u}` are equal if and only if one is `⊥` iff the other is
`⊥`. -/
theorem eq_iff_eq_bot_iff {x y : TwoPoset.{u}} : x = y ↔ (x = ⊥ ↔ y = ⊥) := by
  rcases eq_bot_or_eq_top x with rfl | rfl <;> rcases eq_bot_or_eq_top y with rfl | rfl <;> simp

/-- In `TwoPoset.{u}`, `x ≤ y` holds if and only if `y = ⊥` implies `x = ⊥`. -/
theorem le_iff_eq_bot_imp {x y : TwoPoset.{u}} : x ≤ y ↔ (y = ⊥ → x = ⊥) := by
  rcases eq_bot_or_eq_top x with rfl | rfl <;> rcases eq_bot_or_eq_top y with rfl | rfl <;> simp

/-- In `TwoPoset.{u}`, a binary join equals `⊤` if and only if one of the summands is `⊤`. -/
@[grind =] theorem sup_eq_top_iff {x y : TwoPoset.{u}} : x ⊔ y = ⊤ ↔ x = ⊤ ∨ y = ⊤ := by
  rcases eq_bot_or_eq_top x with rfl | rfl <;> rcases eq_bot_or_eq_top y with rfl | rfl <;> simp

/-- In `TwoPoset.{u}`, a binary meet equals `⊥` if and only if one of the factors is `⊥`. -/
@[grind =] theorem inf_eq_bot_iff {x y : TwoPoset.{u}} : x ⊓ y = ⊥ ↔ x = ⊥ ∨ y = ⊥ := by
  rcases eq_bot_or_eq_top x with rfl | rfl <;> rcases eq_bot_or_eq_top y with rfl | rfl <;> simp

@[simp, grind =] theorem sSup_eq_top_iff {s : Set TwoPoset.{u}} : sSup s = ⊤ ↔ ⊤ ∈ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ top_unique (le_sSup h)⟩
  by_contra hnot
  have hle : sSup s ≤ ⊥ := sSup_le fun x hx ↦ by
    rcases eq_bot_or_eq_top x with rfl | rfl
    · exact le_rfl
    · exact (hnot hx).elim
  exact top_ne_bot (h ▸ le_bot_iff.mp hle)

@[simp, grind =] theorem sInf_eq_bot_iff {s : Set TwoPoset.{u}} : sInf s = ⊥ ↔ ⊥ ∈ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ bot_unique (sInf_le h)⟩
  by_contra hnot
  have hge : ⊤ ≤ sInf s := le_sInf fun x hx ↦ by
    rcases eq_bot_or_eq_top x with rfl | rfl
    · exact (hnot hx).elim
    · exact le_rfl
  exact bot_ne_top (top_le_iff.mp (h ▸ hge))

/-- Canonical order isomorphism between `TwoPoset.{u}` and `Bool`. -/
def orderIsoBool : TwoPoset.{u} ≃o Bool where
  toEquiv := equivBool
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `TwoPoset.orderIsoBool`. -/
theorem orderIsoBool_def : orderIsoBool.{u} = ⟨equivBool, Iff.rfl⟩ := rfl

@[simp, grind =] theorem orderIsoBool_apply (x : TwoPoset.{u}) : orderIsoBool x = x.toBool := rfl

@[simp, grind =] theorem orderIsoBool_symm_apply (b : Bool) : orderIsoBool.{u}.symm b = ofBool b :=
  rfl

end TwoPoset

end TwoPosetCarrier

/-! ### Appendix A.1: Maximal disjoint ideals and filters in distributive lattices -/

section Separation

variable {D : Type*} [DistribLattice D]

/-- Given a distributive lattice $D$, an ideal $I$, and a filter $F$ disjoint from $I$, $I$
extends to an ideal $J \ge I$ maximal among ideals disjoint from $F$. -/
theorem exists_maximal_ideal_disjoint_pfilter {I : Order.Ideal D} {F : Order.PFilter D}
    (hIF : Disjoint (I : Set D) (F : Set D)) :
    ∃ J : Order.Ideal D,
      I ≤ J ∧ Maximal (fun K : Order.Ideal D ↦ Disjoint (K : Set D) (F : Set D)) J := by
  let S : Set (Order.Ideal D) := {K : Order.Ideal D | Disjoint (K : Set D) (F : Set D)}
  refine zorn_le_nonempty₀ S ?_ I hIF
  intro c hcS hcChain y hy
  have hcSetChain : IsChain (· ⊆ ·) (SetLike.coe '' c : Set (Set D)) := by
    rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩ hne
    exact hcChain hK₁ hK₂ fun h ↦ hne (congrArg SetLike.coe h)
  have hIdeal : Order.IsIdeal (⋃₀ (SetLike.coe '' c : Set (Set D))) :=
    Order.isIdeal_sUnion_of_isChain
      (by rintro _ ⟨K, _, rfl⟩; exact K.isIdeal) hcSetChain ⟨y, Set.mem_image_of_mem SetLike.coe hy⟩
  refine ⟨hIdeal.toIdeal, ?_, fun K hK ↦ ?_⟩
  · change Disjoint (⋃₀ (SetLike.coe '' c : Set (Set D))) (F : Set D)
    rw [Set.disjoint_sUnion_left]
    rintro _ ⟨K, hK, rfl⟩
    exact hcS hK
  · change (K : Set D) ⊆ ⋃₀ (SetLike.coe '' c : Set (Set D))
    exact Set.subset_sUnion_of_mem (Set.mem_image_of_mem SetLike.coe hK)

/-- Any ideal $J$ of a distributive lattice $D$ that is maximal among ideals disjoint from a
filter $F$ is prime. -/
theorem isPrime_of_maximal_ideal_disjoint_pfilter {F : Order.PFilter D} {J : Order.Ideal D}
    (hJ : Maximal (fun K : Order.Ideal D ↦ Disjoint (K : Set D) (F : Set D)) J) :
    J.IsPrime := by
  obtain ⟨K, hKprime, hJK, hFK⟩ :=
    DistribLattice.prime_ideal_of_disjoint_filter_ideal hJ.prop.symm
  rwa [hJ.eq_of_le hFK.symm hJK]

/-- Given a distributive lattice $D$, a filter $F$, and an ideal $I$ disjoint from $F$, $F$
extends to a filter $G \ge F$ maximal among filters disjoint from $I$. -/
theorem exists_maximal_pfilter_disjoint_ideal {F : Order.PFilter D} {I : Order.Ideal D}
    (hFI : Disjoint (F : Set D) (I : Set D)) :
    ∃ G : Order.PFilter D,
      F ≤ G ∧ Maximal (fun H : Order.PFilter D ↦ Disjoint (H : Set D) (I : Set D)) G := by
  have hDisjDual : Disjoint (F.dual : Set Dᵒᵈ) ((⟨I⟩ : Order.PFilter Dᵒᵈ) : Set Dᵒᵈ) := hFI
  obtain ⟨J, hFJ, hMax⟩ :=
    exists_maximal_ideal_disjoint_pfilter (I := F.dual) (F := (⟨I⟩ : Order.PFilter Dᵒᵈ)) hDisjDual
  exact ⟨⟨J⟩, hFJ, hMax.1, fun H hHI hJH ↦ hMax.2 hHI hJH⟩

/-- Any filter $G$ of a distributive lattice $D$ that is maximal among filters disjoint from an
ideal $I$ is prime. -/
theorem isPrime_of_maximal_pfilter_disjoint_ideal {I : Order.Ideal D} {G : Order.PFilter D}
    (hG : Maximal (fun H : Order.PFilter D ↦ Disjoint (H : Set D) (I : Set D)) G) :
    G.IsPrime := by
  obtain ⟨J, hJprime, hIJ, hGJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hG.prop
  let pair := hJprime.toPrimePair
  have hGF : G ≤ pair.F := by
    intro x hx
    rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff]
    exact Set.disjoint_left.mp hGJ hx
  have hFI : Disjoint (pair.F : Set D) (I : Set D) := pair.disjoint.symm.mono_right hIJ
  rw [hG.eq_of_le hFI hGF]
  exact pair.F_isPrime

end Separation

/-! ### Appendix A.2: Finite intersection property and ultrafilter extension -/

section FiniteIntersectionProperty

open Ultrafilter

variable {X ι : Type*}

/-- A family $\mathcal{F} \subseteq \mathcal{P}(X)$ has the finite intersection property if every
finite subfamily $t \subseteq \mathcal{F}$ has nonempty intersection $\bigcap_{A \in t} A$
(including the empty subfamily, whose intersection `Set.univ` witnesses nonemptiness of $X$). -/
def HasFiniteIntersectionProperty (ℱ : Set (Set X)) : Prop :=
  ∀ t : Finset (Set X), (↑t : Set (Set X)) ⊆ ℱ → (⋂ A ∈ t, A).Nonempty

/-- Definitional unfolding of `HasFiniteIntersectionProperty`. -/
theorem hasFiniteIntersectionProperty_def (ℱ : Set (Set X)) :
    HasFiniteIntersectionProperty ℱ =
      ∀ t : Finset (Set X), (↑t : Set (Set X)) ⊆ ℱ → (⋂ A ∈ t, A).Nonempty :=
  rfl

@[simp, grind =]
theorem hasFiniteIntersectionProperty_iff {ℱ : Set (Set X)} :
    HasFiniteIntersectionProperty ℱ ↔
      ∀ t : Finset (Set X), (↑t : Set (Set X)) ⊆ ℱ → (⋂ A ∈ t, A).Nonempty :=
  Iff.rfl

/-- Every family $\mathcal{F}$ of subsets of $X$ with the finite intersection property extends to
an ultrafilter $\mu$ on $X$ containing all members of $\mathcal{F}$. -/
theorem exists_ultrafilter_of_hasFiniteIntersectionProperty {ℱ : Set (Set X)}
    (h : HasFiniteIntersectionProperty ℱ) :
    ∃ μ : Ultrafilter X, ∀ A ∈ ℱ, A ∈ μ := by
  obtain ⟨μ, hμ⟩ := exists_ultrafilter_of_finite_inter_nonempty ℱ fun t ht ↦ by
    rw [Set.sInter_eq_biInter]
    exact h t ht
  exact ⟨μ, fun A hA ↦ hμ hA⟩

/-- Every indexed family $\{K_i\}_{i \in \iota}$ of subsets of $X$ whose finite intersections are
all nonempty extends to an ultrafilter $\mu$ on $X$ with $K_i \in \mu$ for every $i$. -/
theorem exists_ultrafilter_of_finite_iInter_nonempty {K : ι → Set X}
    (h : ∀ t : Finset ι, (⋂ i ∈ t, K i).Nonempty) :
    ∃ μ : Ultrafilter X, ∀ i, K i ∈ μ := by
  classical
  have hFIP : HasFiniteIntersectionProperty (Set.range K) := by
    intro t ht
    let g : {A // A ∈ t} → ι := fun A ↦ (ht A.2).choose
    obtain ⟨x, hx⟩ := h (t.attach.image g)
    refine ⟨x, Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩
    have hg : K (g ⟨A, hA⟩) = A := (ht hA).choose_spec
    rw [← hg]
    exact Set.mem_iInter₂.mp hx (g ⟨A, hA⟩)
      (Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨μ, hμ⟩ := exists_ultrafilter_of_hasFiniteIntersectionProperty hFIP
  exact ⟨μ, fun i ↦ hμ (K i) (Set.mem_range_self i)⟩

end FiniteIntersectionProperty

/-! ### Appendix A.3: Models of bounded distributive lattices and prime ideals -/

section BoundedLatticeHomOrder

variable {α β : Type*} [Lattice α] [Lattice β] [BoundedOrder α] [BoundedOrder β]

/-- Pointwise partial order on `BoundedLatticeHom α β` lifted along coercion to functions. -/
scoped instance instPartialOrderBoundedLatticeHom : PartialOrder (BoundedLatticeHom α β) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

@[scoped simp, scoped grind =]
theorem boundedLatticeHom_coe_le_coe {f g : BoundedLatticeHom α β} : (f : α → β) ≤ g ↔ f ≤ g :=
  Iff.rfl

@[scoped simp, scoped grind =]
theorem boundedLatticeHom_coe_lt_coe {f g : BoundedLatticeHom α β} : (f : α → β) < g ↔ f < g :=
  Iff.rfl

/-- Pointwise characterization of `≤` on `BoundedLatticeHom α β`. -/
theorem boundedLatticeHom_le_def {f g : BoundedLatticeHom α β} : f ≤ g ↔ ∀ a, f a ≤ g a :=
  Iff.rfl

end BoundedLatticeHomOrder

section KerTwoIdeal

universe u
variable {D : Type*} [Lattice D] [BoundedOrder D]

/-- The order ideal $\varphi^{-1}(\{\bot\})$ associated with a bounded lattice morphism
$\varphi : D \to \mathbf{2}$. -/
def kerTwoIdeal (φ : BoundedLatticeHom D TwoPoset.{u}) : Order.Ideal D where
  carrier := φ ⁻¹' {⊥}
  lower' _ _ hqp hp := TwoPoset.le_bot_iff.mp (hp ▸ OrderHomClass.mono φ hqp)
  nonempty' := ⟨⊥, map_bot φ⟩
  directed' p hp q hq := ⟨p ⊔ q, by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp hq ⊢
    rw [map_sup, hp, hq, bot_sup_eq], le_sup_left, le_sup_right⟩

/-- Definitional unfolding of `kerTwoIdeal`. -/
theorem kerTwoIdeal_def (φ : BoundedLatticeHom D TwoPoset.{u}) :
    (kerTwoIdeal φ : Set D) = φ ⁻¹' {⊥} :=
  rfl

@[simp, grind =]
theorem coe_kerTwoIdeal (φ : BoundedLatticeHom D TwoPoset.{u}) :
    (kerTwoIdeal φ : Set D) = φ ⁻¹' {⊥} :=
  rfl

@[simp, grind =]
theorem mem_kerTwoIdeal_iff {φ : BoundedLatticeHom D TwoPoset.{u}} {p : D} :
    p ∈ kerTwoIdeal φ ↔ φ p = ⊥ :=
  Iff.rfl

/-- For any bounded lattice morphism $\varphi : D \to \mathbf{2}$, the ideal
$\varphi^{-1}(\{\bot\})$ is prime. -/
instance instIsPrimeKerTwoIdeal (φ : BoundedLatticeHom D TwoPoset.{u}) :
    (kerTwoIdeal φ).IsPrime := by
  have hProper : (kerTwoIdeal φ).IsProper :=
    Order.Ideal.isProper_of_notMem (p := ⊤) (by simp)
  rw [Order.Ideal.isPrime_iff_mem_or_mem]
  intro p q hpq
  rw [mem_kerTwoIdeal_iff, map_inf, TwoPoset.inf_eq_bot_iff] at hpq
  exact hpq

end KerTwoIdeal

section PrimeIdealTwoHom

universe u
variable {D : Type*} [DistribLattice D] [BoundedOrder D]

/-- Characteristic bounded distributive lattice morphism $\chi_I : D \to \mathbf{2}$ associated
with a prime ideal $I \subseteq D$, sending $p \in I$ to $\bot$ ($0$) and $p \notin I$ to $\top$
($1$). -/
noncomputable def toBoundedLatticeHomTwo (I : Order.Ideal D) [hI : I.IsPrime] :
    BoundedLatticeHom D TwoPoset.{u} where
  toFun p :=
    let _ : Decidable (p ∈ I) := Classical.propDecidable (p ∈ I)
    if p ∈ I then ⊥ else ⊤
  map_sup' p q := by
    classical
    by_cases hp : p ∈ I <;> by_cases hq : q ∈ I <;> simp [Order.Ideal.sup_mem_iff, hp, hq]
  map_inf' p q := by
    classical
    by_cases hp : p ∈ I <;> by_cases hq : q ∈ I
    · have hpq : p ⊓ q ∈ I := I.lower inf_le_left hp
      simp [hp, hq, hpq]
    · have hpq : p ⊓ q ∈ I := I.lower inf_le_left hp
      simp [hp, hq, hpq]
    · have hpq : p ⊓ q ∈ I := I.lower inf_le_right hq
      simp [hp, hq, hpq]
    · have hpq : p ⊓ q ∉ I := fun h ↦ (hI.mem_or_mem h).elim hp hq
      simp [hp, hq, hpq]
  map_top' := by
    classical
    simp [hI.toIsProper.top_notMem]
  map_bot' := by
    classical
    simp [I.bot_mem]

@[simp, grind =]
theorem toBoundedLatticeHomTwo_apply_eq_bot_iff (I : Order.Ideal D) [I.IsPrime] (p : D) :
    (toBoundedLatticeHomTwo I : BoundedLatticeHom D TwoPoset.{u}) p = ⊥ ↔ p ∈ I := by
  classical
  change (if p ∈ I then (⊥ : TwoPoset.{u}) else ⊤) = ⊥ ↔ p ∈ I
  split_ifs with hp <;> simp [hp]

@[simp, grind =]
theorem toBoundedLatticeHomTwo_apply_eq_top_iff (I : Order.Ideal D) [I.IsPrime] (p : D) :
    (toBoundedLatticeHomTwo I : BoundedLatticeHom D TwoPoset.{u}) p = ⊤ ↔ p ∉ I := by
  rw [← TwoPoset.ne_bot_iff, ne_eq, toBoundedLatticeHomTwo_apply_eq_bot_iff]

@[simp, grind =]
theorem kerTwoIdeal_toBoundedLatticeHomTwo (I : Order.Ideal D) [I.IsPrime] :
    kerTwoIdeal (toBoundedLatticeHomTwo I : BoundedLatticeHom D TwoPoset.{u}) = I := by
  ext p
  simp

@[simp, grind =]
theorem toBoundedLatticeHomTwo_kerTwoIdeal (φ : BoundedLatticeHom D TwoPoset.{u}) :
    toBoundedLatticeHomTwo (kerTwoIdeal φ) = φ :=
  BoundedLatticeHom.ext fun p ↦ by
    rw [TwoPoset.eq_iff_eq_bot_iff, toBoundedLatticeHomTwo_apply_eq_bot_iff,
      mem_kerTwoIdeal_iff]

end PrimeIdealTwoHom

namespace TwoPoset

universe u

/-- A map $x : D \to \mathbf{2}$ on a bounded distributive lattice $D$ extends to (coincides with)
a bounded distributive lattice morphism if and only if $x^{-1}(\{\bot\})$ is a prime ideal of
$D$. -/
theorem exists_boundedLatticeHom_coe_eq_iff_isPrime_ideal {D : Type*} [DistribLattice D]
    [BoundedOrder D] (x : D → TwoPoset.{u}) :
    (∃ φ : BoundedLatticeHom D TwoPoset.{u}, ⇑φ = x) ↔
      ∃ I : Order.Ideal D, I.IsPrime ∧ (I : Set D) = x ⁻¹' {⊥} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨kerTwoIdeal φ, inferInstance, rfl⟩
  · rintro ⟨I, hI, hIeq⟩
    refine ⟨toBoundedLatticeHomTwo I, funext fun p ↦ ?_⟩
    rw [eq_iff_eq_bot_iff, toBoundedLatticeHomTwo_apply_eq_bot_iff,
      ← SetLike.mem_coe, hIeq, Set.mem_preimage, Set.mem_singleton_iff]

/-- A monotone map $x : D \to_{\mathrm{o}} \mathbf{2}$ from a bounded distributive lattice $D$ to
$\mathbf{2}$ is a bounded distributive lattice morphism if and only if $x^{-1}(\{\bot\})$ is a
prime ideal in $D$. -/
theorem exists_boundedLatticeHom_eq_iff_isPrime_ideal {D : Type*} [DistribLattice D]
    [BoundedOrder D] (x : D →o TwoPoset.{u}) :
    (∃ φ : BoundedLatticeHom D TwoPoset.{u}, ⇑φ = ⇑x) ↔
      ∃ I : Order.Ideal D, I.IsPrime ∧ (I : Set D) = x ⁻¹' {⊥} :=
  exists_boundedLatticeHom_coe_eq_iff_isPrime_ideal ⇑x

end TwoPoset

section BddDistLatModels

universe u

/-- Contravariant order isomorphism identifying models $\mathrm{Hom}_{\mathbf{DL}}(D, \mathbf{2})$
under the pointwise order with prime ideals of a bounded distributive lattice $D$ ordered by
reverse inclusion $\supseteq$. -/
noncomputable def boundedLatticeHomTwoOrderIsoPrimeIdealDual (D : Type*) [DistribLattice D]
    [BoundedOrder D] :
    BoundedLatticeHom D TwoPoset.{u} ≃o {I : Order.Ideal D // I.IsPrime}ᵒᵈ where
  toFun φ := OrderDual.toDual ⟨kerTwoIdeal φ, inferInstance⟩
  invFun x :=
    have : (OrderDual.ofDual x).1.IsPrime := (OrderDual.ofDual x).2
    toBoundedLatticeHomTwo (OrderDual.ofDual x).1
  left_inv φ := toBoundedLatticeHomTwo_kerTwoIdeal φ
  right_inv x := by
    have : (OrderDual.ofDual x).1.IsPrime := (OrderDual.ofDual x).2
    exact congrArg OrderDual.toDual
      (Subtype.ext (kerTwoIdeal_toBoundedLatticeHomTwo (OrderDual.ofDual x).1))
  map_rel_iff' {φ ψ} := by
    change kerTwoIdeal ψ ≤ kerTwoIdeal φ ↔ φ ≤ ψ
    simp only [← Order.Ideal.coe_subset_coe, coe_kerTwoIdeal, Set.subset_def,
      Set.mem_preimage, Set.mem_singleton_iff, boundedLatticeHom_le_def,
      TwoPoset.le_iff_eq_bot_imp]

/-- Pointwise characterization of `boundedLatticeHomTwoOrderIsoPrimeIdealDual`. -/
theorem boundedLatticeHomTwoOrderIsoPrimeIdealDual_def {D : Type*} [DistribLattice D]
    [BoundedOrder D] (φ : BoundedLatticeHom D TwoPoset.{u}) :
    boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} D φ =
      OrderDual.toDual ⟨kerTwoIdeal φ, instIsPrimeKerTwoIdeal φ⟩ :=
  rfl

@[simp, grind =]
theorem boundedLatticeHomTwoOrderIsoPrimeIdealDual_apply {D : Type*} [DistribLattice D]
    [BoundedOrder D] (φ : BoundedLatticeHom D TwoPoset.{u}) :
    boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} D φ =
      OrderDual.toDual ⟨kerTwoIdeal φ, instIsPrimeKerTwoIdeal φ⟩ :=
  rfl

@[simp, grind =]
theorem coe_ofDual_boundedLatticeHomTwoOrderIsoPrimeIdealDual {D : Type*} [DistribLattice D]
    [BoundedOrder D] (φ : BoundedLatticeHom D TwoPoset.{u}) :
    (((OrderDual.ofDual (boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} D φ)).1 : Order.Ideal D) :
        Set D) = φ ⁻¹' {⊥} :=
  rfl

@[simp, grind =]
theorem boundedLatticeHomTwoOrderIsoPrimeIdealDual_symm_apply {D : Type*} [DistribLattice D]
    [BoundedOrder D] (x : {I : Order.Ideal D // I.IsPrime}ᵒᵈ) :
    (boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} D).symm x =
      @toBoundedLatticeHomTwo D _ _ (OrderDual.ofDual x).1 (OrderDual.ofDual x).2 :=
  rfl

/-- Evaluation of `(boundedLatticeHomTwoOrderIsoPrimeIdealDual D).symm x` at `p` yields `⊥` iff
`p` belongs to the prime ideal `x`. -/
@[grind =]
theorem boundedLatticeHomTwoOrderIsoPrimeIdealDual_symm_apply_eq_bot_iff {D : Type*}
    [DistribLattice D] [BoundedOrder D] (x : {I : Order.Ideal D // I.IsPrime}ᵒᵈ) (p : D) :
    (boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} D).symm x p = ⊥ ↔
      p ∈ (OrderDual.ofDual x).1 := by
  have : (OrderDual.ofDual x).1.IsPrime := (OrderDual.ofDual x).2
  exact toBoundedLatticeHomTwo_apply_eq_bot_iff (OrderDual.ofDual x).1 p

/-- Evaluation of `(boundedLatticeHomTwoOrderIsoPrimeIdealDual D).symm x` at `p` yields `⊤` iff
`p` does not belong to the prime ideal `x`. -/
@[grind =]
theorem boundedLatticeHomTwoOrderIsoPrimeIdealDual_symm_apply_eq_top_iff {D : Type*}
    [DistribLattice D] [BoundedOrder D] (x : {I : Order.Ideal D // I.IsPrime}ᵒᵈ) (p : D) :
    (boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} D).symm x p = ⊤ ↔
      p ∉ (OrderDual.ofDual x).1 := by
  have : (OrderDual.ofDual x).1.IsPrime := (OrderDual.ofDual x).2
  exact toBoundedLatticeHomTwo_apply_eq_top_iff (OrderDual.ofDual x).1 p

/-- Pointwise partial order on `BddDistLat` morphisms lifted from `BoundedLatticeHom`. -/
scoped instance instPartialOrderBddDistLatHom {X Y : BddDistLat.{u}} :
    PartialOrder (X ⟶ Y) :=
  PartialOrder.lift BddDistLat.Hom.hom (fun _ _ ↦ BddDistLat.Hom.ext)

@[scoped simp, scoped grind =]
theorem bddDistLat_hom_le_hom {X Y : BddDistLat.{u}} {f g : X ⟶ Y} : f.hom ≤ g.hom ↔ f ≤ g :=
  Iff.rfl

/-- Categorical specialization of `boundedLatticeHomTwoOrderIsoPrimeIdealDual` for bundled
bounded distributive lattices `X : BddDistLat.{u}`. -/
noncomputable def homTwoOrderIsoPrimeIdealDual (X : BddDistLat.{u}) :
    (X ⟶ BddDistLat.of TwoPoset.{u}) ≃o {I : Order.Ideal X // I.IsPrime}ᵒᵈ where
  toFun f := boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} X f.hom
  invFun x := BddDistLat.ofHom ((boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} X).symm x)
  left_inv f := BddDistLat.hom_ext
    ((boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} X).symm_apply_apply f.hom)
  right_inv x := (boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} X).apply_symm_apply x
  map_rel_iff' := (boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} X).map_rel_iff

/-- Definitional unfolding of `homTwoOrderIsoPrimeIdealDual` on morphisms. -/
theorem homTwoOrderIsoPrimeIdealDual_def (X : BddDistLat.{u})
    (f : X ⟶ BddDistLat.of TwoPoset.{u}) :
    homTwoOrderIsoPrimeIdealDual X f = boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} X f.hom :=
  rfl

@[simp, grind =]
theorem homTwoOrderIsoPrimeIdealDual_apply (X : BddDistLat.{u})
    (f : X ⟶ BddDistLat.of TwoPoset.{u}) :
    homTwoOrderIsoPrimeIdealDual X f = boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} X f.hom :=
  rfl

@[simp, grind =]
theorem homTwoOrderIsoPrimeIdealDual_symm_apply (X : BddDistLat.{u})
    (x : {I : Order.Ideal X // I.IsPrime}ᵒᵈ) :
    (homTwoOrderIsoPrimeIdealDual X).symm x =
      BddDistLat.ofHom ((boundedLatticeHomTwoOrderIsoPrimeIdealDual.{u} X).symm x) :=
  rfl

end BddDistLatModels

/-! ### Appendix A.4 & A.5: Prime ideal intersection and propositional completeness -/

section PrimeIdealInter

/-- Every ideal $I$ of a distributive lattice $D$ equals the intersection of all prime ideals of
$D$ containing $I$. -/
theorem coe_eq_biInter_isPrime {D : Type*} [DistribLattice D] (I : Order.Ideal D) :
    (I : Set D) = ⋂ (J : Order.Ideal D) (_ : J.IsPrime ∧ I ≤ J), (J : Set D) := by
  ext p
  simp only [SetLike.mem_coe, Set.mem_iInter]
  refine ⟨fun hp J hJ ↦ hJ.2 hp, fun hp ↦ ?_⟩
  by_contra hpI
  have hDisj : Disjoint (I : Set D) (Order.PFilter.principal p : Set D) := by
    rw [Set.disjoint_left]
    intro x hxI hxF
    exact hpI (I.lower (Order.PFilter.mem_principal.mp hxF) hxI)
  obtain ⟨J, hIJ, hMax⟩ := exists_maximal_ideal_disjoint_pfilter hDisj
  have hJprime : J.IsPrime := isPrime_of_maximal_ideal_disjoint_pfilter hMax
  exact Set.disjoint_left.mp hMax.prop (hp J ⟨hJprime, hIJ⟩)
    (Order.PFilter.mem_principal.mpr le_rfl)

/-- In a distributive lattice $D$ with bottom, every ideal $I$ equals the infimum `sInf` of all
prime ideals containing $I$. -/
theorem eq_sInf_isPrime_ge {D : Type*} [DistribLattice D] [OrderBot D] (I : Order.Ideal D) :
    I = sInf {J : Order.Ideal D | J.IsPrime ∧ I ≤ J} := by
  apply Order.Ideal.ext
  rw [Order.Ideal.coe_sInf]
  exact coe_eq_biInter_isPrime I

end PrimeIdealInter

/-- Completeness of propositional logic for distributive lattices: if $p \not\le q$ in a
distributive lattice $D$, there exists a prime ideal $x$ of $D$ containing $q$ and omitting $p$. -/
theorem exists_isPrime_ideal_mem_notMem_of_not_le {D : Type*} [DistribLattice D]
    {p q : D} (h : ¬ p ≤ q) :
    ∃ x : Order.Ideal D, x.IsPrime ∧ q ∈ x ∧ p ∉ x := by
  have hp : p ∉ ((Order.Ideal.principal q : Order.Ideal D) : Set D) := by
    simpa only [SetLike.mem_coe, Order.Ideal.mem_principal] using h
  rw [coe_eq_biInter_isPrime (Order.Ideal.principal q), Set.mem_iInter₂] at hp
  push Not at hp
  obtain ⟨x, ⟨hxPrime, hqx⟩, hpx⟩ := hp
  exact ⟨x, hxPrime, Order.Ideal.principal_le_iff.mp hqx, hpx⟩

end Papers.arxiv_2304_10956
