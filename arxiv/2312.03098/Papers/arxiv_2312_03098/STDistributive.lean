module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Emamy-K., Gustavo A. Melendez Rios,
   "ST-Distributive and ST-Modular Lattices", arXiv:2312.03098 (v1),
   https://arxiv.org/abs/2312.03098. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ForbiddenSublattice
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Minimal
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Sublattice

/-!
# $ST$-Distributive Lattices: Basic Theory, Search Algorithm, Distributive Elements, and SS-Lattices

This module formalizes the general theory of $ST$-distributive lattices from Section 2 (Subsections
2.1–2.3, 2.6, and 2.7) of M. R. Emamy-K. and Gustavo A. Meléndez Ríos, *"ST-distributive and
ST-modular Lattices"* (`arXiv:2312.03098v1`), under standard Lean axioms.

## Main declarations

- `IsSTMeetDistrib`, `IsSTJoinDistrib`, `IsSTDistrib`: relative meet-, join-, and full
  $ST$-distributivity of a lattice `L` for `S, T : Set L`, with `_def` and `@[simp, grind =]`
  `_iff` lemmas and equivalence with `IsDistribLattice L` at `S = T = Set.univ`.
- `CounterexLattice`: seven-element non-modular lattice `{bot, a, b, c, d, e, top}` separating
  $ST$-meet and $ST$-join distributivity (and reused in Section 3.1), with computable `Lattice`,
  `BoundedOrder`, `Fintype`, decidable relations, and `@[simp, grind =]` evaluation lemmas.
- `IsMaximalSTPair`: maximal proper subset pairs `(S, T)` inducing $ST$-distributivity, with
  $\mathbf{N}_5$ and $\mathbf{M}_3$ examples and proper distributive sublattice characterizations.
- `efficiency_criteria`, `inf_sup_and_sup_inf_of_le_or_ge`, `inf_sup_and_sup_inf_of_ge_both`,
  `inf_sup_and_sup_inf_of_le_both`, `isSTDistrib_of_isChain`, `IsChain.isSTDistrib`,
  `IsSTDistrib.union_left`, `maxSTDistribSet`, `STDistribSet`: order-theoretic efficiency criteria,
  adjoining `⊥`/`⊤`, chain criterion, union closure, complete distributive / Boolean lattice
  $\mathcal{S}(L, T)$, and preservation under sublattices, products, homomorphisms, and duals.
- `nonIdentityElems`, `IsSearchFeasiblePair`, `IsConstrainedMaximalSTPair`, `algoCandidateS`,
  `stSearchAlgo`: constrained $ST$-search over $L^* = L \setminus \{\bot, \top\}$, coordinatewise
  maximality equivalence, `algoCandidateS` criterion, and verified executable search algorithm.
- `sublatticeClosure`, `IsDistribElem`, `distrSet`, `IsMeetDistribElem`, `mDistrSet`,
  `IsJoinDistribElem`, `jDistrSet`, `bot_mem_distrSet`, `top_mem_distrSet`: Birkhoff distributive,
  meet-distributive, and join-distributive elements, distributivity of `⊥` and `⊤`, separation
  witnesses in $\mathbf{N}_5$ and $\mathbf{M}_3$, and $(\mathrm{Distr}\;L)L$-distributivity.
- `IsSSLattice`: Stanley's supersolvable lattices, $\Delta K$- and $K\Delta$-distributivity for
  chains `K`, non-distributive witness on `DiamondM3`, and strict extension witnesses.

## Source correspondence

In `ST-distr_and_ST-mod_paper_v3.tex` (`arXiv:2312.03098v1`):
- Subsection 2.1: Definition 1 (`\label{st-distr}`, Eqs.
  `\label{st-meet_distr}`), Figures 1–3, Examples 1–4, Definition 2, and line 278:
  `IsSTMeetDistrib`, `IsSTJoinDistrib`, `IsSTDistrib`, `isDistribLattice_iff_isSTDistrib_univ`,
  `CounterexLattice`, `pentagonN5_isSTDistrib_example`,
  `counterexLattice_isSTMeetDistrib_not_join`, `diamondM3_isSTDistrib_not_symm`, `IsMaximalSTPair`,
  `pentagonN5_not_isMaximalSTPair_example`, `pentagonN5_isMaximalSTPair_example`,
  `sublattice_isDistribLattice_iff_isSTDistrib`,
  `sublattice_maximal_proper_distrib_of_isMaximalSTPair`.
- Subsection 2.2: Property 1 (`\label{eff_crit}`, Eqs. `\label{meet_distr}`), line 335, Example
  5, Property 2, Lemma 1, and Proposition 1 (lines 374–382):
  `efficiency_criteria`, `isSTDistrib_union_bot_top_iff`, `isSTDistrib_of_isChain`,
  `IsChain.isSTDistrib`, `IsSTDistrib.union_left`, `maxSTDistribSet`, `STDistribSet`,
  `IsSTDistrib.sublattice`, `IsSTDistrib.prod`, `IsSTDistrib.image_latticeHom`,
  `isSTDistrib_dual_iff`, `IsSTDistrib.sublattice_dual`.
- Subsection 2.3: Problem 1, lines 407–409, and
  Algorithm 1: `nonIdentityElems`, `IsSearchFeasiblePair`,
  `IsConstrainedMaximalSTPair`, `isConstrainedMaximalSTPair_iff_maximal`, `algoCandidateS`,
  `isConstrainedMaximalSTPair_iff_algoCandidateS`, `stSearchAlgo`, `mem_stSearchAlgo_iff`.
- Subsection 2.6: Definitions 6–8 and lines 1125–1182: `sublatticeClosure`,
  `IsDistribElem`, `distrSet`, `IsMeetDistribElem`, `mDistrSet`, `IsJoinDistribElem`, `jDistrSet`,
  `bot_mem_distrSet`, `top_mem_distrSet`, `pentagonN5_a_mem_mDistrSet_not_jDistrSet`,
  `pentagonN5_b_mem_jDistrSet_not_mDistrSet`, `pentagonN5_c_mem_mDistr_jDistr_not_distrSet`,
  `diamondM3_a_not_mem_mDistr_jDistr_distr`, `isSTMeetDistrib_mDistrSet_univ`,
  `isSTJoinDistrib_jDistrSet_univ`, `isSTDistrib_distrSet_univ`.
- Subsection 2.7: Definition 9 and lines 1190–1195: `IsSSLattice`,
  `IsSSLattice.isSTDistrib_left`, `IsSSLattice.isSTDistrib_right`, `diamondM3_isSSLattice`,
  `pentagonN5_not_isSSLattice`, `pentagonN5_chains_isSTDistrib_not_distrib_closure`,
  `diamondM3_nonchain_isSTDistrib_not_distrib_closure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_03098

open PaperLib

/-! ### 1. Basic Definitions of $ST$-Distributivity (Subsection 2.1) -/

section BasicDefinitions
variable {L : Type*} [Lattice L]

/-- A lattice `L` is $ST$-meet distributive with respect to subsets `S, T : Set L` if meet with
every element of `S` distributes over binary joins of elements of `T`. -/
def IsSTMeetDistrib (S T : Set L) : Prop :=
  ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ (s ⊓ t₂)

/-- Definitional equality for `IsSTMeetDistrib`. -/
theorem isSTMeetDistrib_def (S T : Set L) :
    IsSTMeetDistrib S T =
      (∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ (s ⊓ t₂)) := rfl

/-- Pointwise characterization of `IsSTMeetDistrib`. -/
@[simp, grind =] theorem isSTMeetDistrib_iff {S T : Set L} :
    IsSTMeetDistrib S T ↔
      ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ (s ⊓ t₂) := Iff.rfl

/-- A lattice `L` is $ST$-join distributive with respect to subsets `S, T : Set L` if join with
every element of `S` distributes over binary meets of elements of `T`. -/
def IsSTJoinDistrib (S T : Set L) : Prop :=
  ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ (s ⊔ t₂)

/-- Definitional equality for `IsSTJoinDistrib`. -/
theorem isSTJoinDistrib_def (S T : Set L) :
    IsSTJoinDistrib S T =
      (∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ (s ⊔ t₂)) := rfl

/-- Pointwise characterization of `IsSTJoinDistrib`. -/
@[simp, grind =] theorem isSTJoinDistrib_iff {S T : Set L} :
    IsSTJoinDistrib S T ↔
      ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ (s ⊔ t₂) := Iff.rfl

/-- A lattice `L` is $ST$-distributive with respect to subsets `S, T : Set L` if it is both
$ST$-meet distributive and $ST$-join distributive. -/
def IsSTDistrib (S T : Set L) : Prop := IsSTMeetDistrib S T ∧ IsSTJoinDistrib S T

/-- Definitional equality for `IsSTDistrib`. -/
theorem isSTDistrib_def (S T : Set L) :
    IsSTDistrib S T = (IsSTMeetDistrib S T ∧ IsSTJoinDistrib S T) := rfl

/-- Conjunction characterization of `IsSTDistrib`. -/
@[simp, grind =] theorem isSTDistrib_iff {S T : Set L} :
    IsSTDistrib S T ↔ IsSTMeetDistrib S T ∧ IsSTJoinDistrib S T := Iff.rfl

/-- Subset monotonicity of `IsSTMeetDistrib` in both subset arguments. -/
theorem IsSTMeetDistrib.mono {S₁ S₂ T₁ T₂ : Set L} (h : IsSTMeetDistrib S₂ T₂)
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) : IsSTMeetDistrib S₁ T₁ :=
  fun s hs t₁ ht₁ t₂ ht₂ ↦ h s (hS hs) t₁ (hT ht₁) t₂ (hT ht₂)

/-- Subset monotonicity of `IsSTJoinDistrib` in both subset arguments. -/
theorem IsSTJoinDistrib.mono {S₁ S₂ T₁ T₂ : Set L} (h : IsSTJoinDistrib S₂ T₂)
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) : IsSTJoinDistrib S₁ T₁ :=
  fun s hs t₁ ht₁ t₂ ht₂ ↦ h s (hS hs) t₁ (hT ht₁) t₂ (hT ht₂)

/-- Subset monotonicity of `IsSTDistrib` in both subset arguments. -/
theorem IsSTDistrib.mono {S₁ S₂ T₁ T₂ : Set L} (h : IsSTDistrib S₂ T₂)
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) : IsSTDistrib S₁ T₁ :=
  ⟨h.1.mono hS hT, h.2.mono hS hT⟩

/-- Every lattice is vacuously $\emptyset T$-distributive for any subset `T`. -/
theorem isSTDistrib_empty_left (T : Set L) : IsSTDistrib (∅ : Set L) T :=
  ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-- Every lattice is vacuously $S\emptyset$-distributive for any subset `S`. -/
theorem isSTDistrib_empty_right (S : Set L) : IsSTDistrib S (∅ : Set L) :=
  ⟨fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩

/-- Every lattice is $S\{t\}$-distributive for any subset `S` and singleton `{t}` by idempotency. -/
theorem isSTDistrib_singleton_right (S : Set L) (t : L) : IsSTDistrib S ({t} : Set L) := by
  refine ⟨fun s _ t₁ ht₁ t₂ ht₂ ↦ ?_, fun s _ t₁ ht₁ t₂ ht₂ ↦ ?_⟩ <;>
    simp_all only [Set.mem_singleton_iff, sup_idem, inf_idem]

/-- A lattice `L` is distributive (`IsDistribLattice L`) if and only if `L` is $LL$-distributive
(`IsSTDistrib Set.univ Set.univ`). -/
theorem isDistribLattice_iff_isSTDistrib_univ :
    IsDistribLattice L ↔ IsSTDistrib (Set.univ : Set L) Set.univ :=
  ⟨fun h ↦ ⟨fun x _ y _ z _ ↦ h.inf_sup_left x y z, fun x _ y _ z _ ↦ h.sup_inf_left x y z⟩,
    fun h ↦ isDistribLattice_iff_inf_sup_left.mpr fun x y z ↦ h.1 x trivial y trivial z trivial⟩

/-- Every distributive lattice is $ST$-distributive for all subsets `S, T : Set L`. -/
theorem isSTDistrib_of_isDistribLattice [IsDistribLattice L] (S T : Set L) : IsSTDistrib S T :=
  (isDistribLattice_iff_isSTDistrib_univ.mp ‹_›).mono (Set.subset_univ S) (Set.subset_univ T)

end BasicDefinitions

/-! ### 2. The Seven-Element Counterexample Lattice and Subsection 2.1 Examples -/

/-- Seven-element finite lattice `{bot, a, b, c, d, e, top}` with covering relations
`bot ⋖ d`, `bot ⋖ e`, `d ⋖ b`, `d ⋖ a`, `e ⋖ a`, `e ⋖ c`, `b ⋖ top`, `a ⋖ top`, and `c ⋖ top`,
used to separate $ST$-meet and $ST$-join distributivity as well as $ST$-modular properties. -/
inductive CounterexLattice : Type
  /-- Least element `0`. -/
  | bot
  /-- Interior element `a = d ⊔ e` covered by `top`. -/
  | a
  /-- Left coatom `b` above `d`. -/
  | b
  /-- Right coatom `c` above `e`. -/
  | c
  /-- Left atom `d = b ⊓ a`. -/
  | d
  /-- Right atom `e = a ⊓ c`. -/
  | e
  /-- Greatest element `1`. -/
  | top
  deriving DecidableEq

namespace CounterexLattice

/-- `CounterexLattice` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial CounterexLattice := ⟨⟨bot, top, by decide⟩⟩

/-- Binary join operation on `CounterexLattice`. -/
def supFun : CounterexLattice → CounterexLattice → CounterexLattice
  | bot, x | x, bot => x
  | top, _ | _, top => top
  | a, a | d, a | a, d | e, a | a, e | d, e | e, d => a
  | b, b | d, b | b, d => b
  | c, c | e, c | c, e => c
  | d, d => d
  | e, e => e
  | a, b | b, a | a, c | c, a | b, c | c, b | b, e | e, b | c, d | d, c => top

/-- Binary meet operation on `CounterexLattice`. -/
def infFun : CounterexLattice → CounterexLattice → CounterexLattice
  | top, x | x, top => x
  | bot, _ | _, bot => bot
  | a, a => a
  | b, b => b
  | c, c => c
  | d, d | d, a | a, d | d, b | b, d | a, b | b, a => d
  | e, e | e, a | a, e | e, c | c, e | a, c | c, a => e
  | d, e | e, d | b, c | c, b | b, e | e, b | c, d | d, c => bot

/-- Lattice structure on `CounterexLattice`. -/
instance instLattice : Lattice CounterexLattice where
  sup := supFun; inf := infFun; le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Bounded order structure on `CounterexLattice` with bottom `bot` and top `top`. -/
instance instBoundedOrder : BoundedOrder CounterexLattice where
  bot := bot; bot_le x := by cases x <;> rfl
  top := top; le_top x := by cases x <;> rfl

/-- Computable decidability of `≤` on `CounterexLattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : CounterexLattice → CounterexLattice → Prop) :=
  fun x y ↦ decEq (x ⊔ y) y

/-- Computable decidability of `<` on `CounterexLattice`. -/
instance instDecidableLT : DecidableRel (· < · : CounterexLattice → CounterexLattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- Explicit seven-element `Fintype` instance on `CounterexLattice`. -/
instance instFintype : Fintype CounterexLattice where
  elems := {bot, a, b, c, d, e, top}; complete x := by cases x <;> decide

/-- `CounterexLattice` has cardinality `7`. -/
@[simp, grind =] theorem card : Fintype.card CounterexLattice = 7 := rfl
@[simp, grind =] theorem bot_eq : (⊥ : CounterexLattice) = bot := rfl
@[simp, grind =] theorem top_eq : (⊤ : CounterexLattice) = top := rfl
@[grind =] theorem bot_sup (x : CounterexLattice) : bot ⊔ x = x := by cases x <;> rfl
@[grind =] theorem sup_bot (x : CounterexLattice) : x ⊔ bot = x := by cases x <;> rfl
@[grind =] theorem top_sup (x : CounterexLattice) : top ⊔ x = top := by cases x <;> rfl
@[grind =] theorem sup_top (x : CounterexLattice) : x ⊔ top = top := by cases x <;> rfl
@[grind =] theorem bot_inf (x : CounterexLattice) : bot ⊓ x = bot := by cases x <;> rfl
@[grind =] theorem inf_bot (x : CounterexLattice) : x ⊓ bot = bot := by cases x <;> rfl
@[grind =] theorem top_inf (x : CounterexLattice) : top ⊓ x = x := by cases x <;> rfl
@[grind =] theorem inf_top (x : CounterexLattice) : x ⊓ top = x := by cases x <;> rfl
@[simp, grind =] theorem a_sup_b : (a : CounterexLattice) ⊔ b = top := rfl
@[simp, grind =] theorem b_sup_a : (b : CounterexLattice) ⊔ a = top := rfl
@[simp, grind =] theorem a_sup_c : (a : CounterexLattice) ⊔ c = top := rfl
@[simp, grind =] theorem c_sup_a : (c : CounterexLattice) ⊔ a = top := rfl
@[simp, grind =] theorem a_sup_d : (a : CounterexLattice) ⊔ d = a := rfl
@[simp, grind =] theorem d_sup_a : (d : CounterexLattice) ⊔ a = a := rfl
@[simp, grind =] theorem a_sup_e : (a : CounterexLattice) ⊔ e = a := rfl
@[simp, grind =] theorem e_sup_a : (e : CounterexLattice) ⊔ a = a := rfl
@[simp, grind =] theorem b_sup_c : (b : CounterexLattice) ⊔ c = top := rfl
@[simp, grind =] theorem c_sup_b : (c : CounterexLattice) ⊔ b = top := rfl
@[simp, grind =] theorem b_sup_d : (b : CounterexLattice) ⊔ d = b := rfl
@[simp, grind =] theorem d_sup_b : (d : CounterexLattice) ⊔ b = b := rfl
@[simp, grind =] theorem b_sup_e : (b : CounterexLattice) ⊔ e = top := rfl
@[simp, grind =] theorem e_sup_b : (e : CounterexLattice) ⊔ b = top := rfl
@[simp, grind =] theorem c_sup_d : (c : CounterexLattice) ⊔ d = top := rfl
@[simp, grind =] theorem d_sup_c : (d : CounterexLattice) ⊔ c = top := rfl
@[simp, grind =] theorem c_sup_e : (c : CounterexLattice) ⊔ e = c := rfl
@[simp, grind =] theorem e_sup_c : (e : CounterexLattice) ⊔ c = c := rfl
@[simp, grind =] theorem d_sup_e : (d : CounterexLattice) ⊔ e = a := rfl
@[simp, grind =] theorem e_sup_d : (e : CounterexLattice) ⊔ d = a := rfl
@[simp, grind =] theorem a_inf_b : (a : CounterexLattice) ⊓ b = d := rfl
@[simp, grind =] theorem b_inf_a : (b : CounterexLattice) ⊓ a = d := rfl
@[simp, grind =] theorem a_inf_c : (a : CounterexLattice) ⊓ c = e := rfl
@[simp, grind =] theorem c_inf_a : (c : CounterexLattice) ⊓ a = e := rfl
@[simp, grind =] theorem a_inf_d : (a : CounterexLattice) ⊓ d = d := rfl
@[simp, grind =] theorem d_inf_a : (d : CounterexLattice) ⊓ a = d := rfl
@[simp, grind =] theorem a_inf_e : (a : CounterexLattice) ⊓ e = e := rfl
@[simp, grind =] theorem e_inf_a : (e : CounterexLattice) ⊓ a = e := rfl
@[simp, grind =] theorem b_inf_c : (b : CounterexLattice) ⊓ c = bot := rfl
@[simp, grind =] theorem c_inf_b : (c : CounterexLattice) ⊓ b = bot := rfl
@[simp, grind =] theorem b_inf_d : (b : CounterexLattice) ⊓ d = d := rfl
@[simp, grind =] theorem d_inf_b : (d : CounterexLattice) ⊓ b = d := rfl
@[simp, grind =] theorem b_inf_e : (b : CounterexLattice) ⊓ e = bot := rfl
@[simp, grind =] theorem e_inf_b : (e : CounterexLattice) ⊓ b = bot := rfl
@[simp, grind =] theorem c_inf_d : (c : CounterexLattice) ⊓ d = bot := rfl
@[simp, grind =] theorem d_inf_c : (d : CounterexLattice) ⊓ c = bot := rfl
@[simp, grind =] theorem c_inf_e : (c : CounterexLattice) ⊓ e = e := rfl
@[simp, grind =] theorem e_inf_c : (e : CounterexLattice) ⊓ c = e := rfl
@[simp, grind =] theorem d_inf_e : (d : CounterexLattice) ⊓ e = bot := rfl
@[simp, grind =] theorem e_inf_d : (e : CounterexLattice) ⊓ d = bot := rfl
@[simp] theorem bot_le_val (x : CounterexLattice) : bot ≤ x := bot_le
@[simp] theorem le_top_val (x : CounterexLattice) : x ≤ top := le_top
@[simp] theorem not_a_le_bot : ¬ ((a : CounterexLattice) ≤ bot) := by decide
@[simp] theorem not_b_le_bot : ¬ ((b : CounterexLattice) ≤ bot) := by decide
@[simp] theorem not_c_le_bot : ¬ ((c : CounterexLattice) ≤ bot) := by decide
@[simp] theorem not_d_le_bot : ¬ ((d : CounterexLattice) ≤ bot) := by decide
@[simp] theorem not_e_le_bot : ¬ ((e : CounterexLattice) ≤ bot) := by decide
@[simp] theorem not_top_le_bot : ¬ ((top : CounterexLattice) ≤ bot) := by decide
@[simp] theorem not_top_le_a : ¬ ((top : CounterexLattice) ≤ a) := by decide
@[simp] theorem not_top_le_b : ¬ ((top : CounterexLattice) ≤ b) := by decide
@[simp] theorem not_top_le_c : ¬ ((top : CounterexLattice) ≤ c) := by decide
@[simp] theorem not_top_le_d : ¬ ((top : CounterexLattice) ≤ d) := by decide
@[simp] theorem not_top_le_e : ¬ ((top : CounterexLattice) ≤ e) := by decide
@[simp] theorem d_le_a : (d : CounterexLattice) ≤ a := by decide
@[simp] theorem d_le_b : (d : CounterexLattice) ≤ b := by decide
@[simp] theorem e_le_a : (e : CounterexLattice) ≤ a := by decide
@[simp] theorem e_le_c : (e : CounterexLattice) ≤ c := by decide
@[simp] theorem not_a_le_b : ¬ ((a : CounterexLattice) ≤ b) := by decide
@[simp] theorem not_a_le_c : ¬ ((a : CounterexLattice) ≤ c) := by decide
@[simp] theorem not_a_le_d : ¬ ((a : CounterexLattice) ≤ d) := by decide
@[simp] theorem not_a_le_e : ¬ ((a : CounterexLattice) ≤ e) := by decide
@[simp] theorem not_b_le_a : ¬ ((b : CounterexLattice) ≤ a) := by decide
@[simp] theorem not_b_le_c : ¬ ((b : CounterexLattice) ≤ c) := by decide
@[simp] theorem not_b_le_d : ¬ ((b : CounterexLattice) ≤ d) := by decide
@[simp] theorem not_b_le_e : ¬ ((b : CounterexLattice) ≤ e) := by decide
@[simp] theorem not_c_le_a : ¬ ((c : CounterexLattice) ≤ a) := by decide
@[simp] theorem not_c_le_b : ¬ ((c : CounterexLattice) ≤ b) := by decide
@[simp] theorem not_c_le_d : ¬ ((c : CounterexLattice) ≤ d) := by decide
@[simp] theorem not_c_le_e : ¬ ((c : CounterexLattice) ≤ e) := by decide
@[simp] theorem not_d_le_c : ¬ ((d : CounterexLattice) ≤ c) := by decide
@[simp] theorem not_d_le_e : ¬ ((d : CounterexLattice) ≤ e) := by decide
@[simp] theorem not_e_le_b : ¬ ((e : CounterexLattice) ≤ b) := by decide
@[simp] theorem not_e_le_d : ¬ ((e : CounterexLattice) ≤ d) := by decide

/-- `CounterexLattice` is not modular (witnessed by `d < b` with side element `c`). -/
theorem not_isModularLattice : ¬ IsModularLattice CounterexLattice :=
  not_isModularLattice_iff.mpr ⟨b, c, d, by decide, by decide⟩

/-- `CounterexLattice` is not distributive. -/
theorem not_isDistribLattice : ¬ IsDistribLattice CounterexLattice :=
  fun h ↦ not_isModularLattice h.toIsModularLattice

end CounterexLattice

section BasicExamplesAndMaximalPairs

/-- In the non-distributive pentagon lattice `PentagonN5` (where `.a < .b` corresponds to `v < u`
and `.c` to `w`), choosing `S = {.b, .a}` and `T = {.c, .bot}` yields an $ST$-distributive pair. -/
theorem pentagonN5_isSTDistrib_example :
    IsSTDistrib ({.b, .a} : Set PentagonN5) {.c, .bot} := by
  rw [isSTDistrib_iff, isSTMeetDistrib_iff, isSTJoinDistrib_iff]
  constructor <;> rintro s (rfl | rfl) t₁ (rfl | rfl) t₂ (rfl | rfl) <;> decide

/-- In `CounterexLattice`, `S = {.a}` and `T = {.b, .c}` make the lattice $ST$-meet distributive
but not $ST$-join distributive, showing `IsSTMeetDistrib` and `IsSTJoinDistrib` are inequivalent. -/
theorem counterexLattice_isSTMeetDistrib_not_join :
    IsSTMeetDistrib ({.a} : Set CounterexLattice) {.b, .c} ∧
      ¬ IsSTJoinDistrib ({.a} : Set CounterexLattice) {.b, .c} :=
  ⟨by rw [isSTMeetDistrib_iff]; rintro s rfl t₁ (rfl | rfl) t₂ (rfl | rfl) <;> decide,
    fun h ↦ absurd (h .a rfl .b (Or.inl rfl) .c (Or.inr rfl)) (by decide)⟩

/-- In the modular diamond lattice `DiamondM3`, `S = {.a, .b}` and `T = {.c}` make `DiamondM3`
$ST$-distributive while failing $TS$-distributivity, showing `(S, T)` is ordered. -/
theorem diamondM3_isSTDistrib_not_symm :
    IsSTDistrib ({.a, .b} : Set DiamondM3) {.c} ∧
      ¬ IsSTDistrib ({.c} : Set DiamondM3) {.a, .b} :=
  ⟨isSTDistrib_singleton_right _ _,
    fun h ↦ absurd (h.1 .c rfl .a (Or.inl rfl) .b (Or.inr rfl)) (by decide)⟩

/-- A pair `(S, T)` of proper subsets of a lattice `L` is a maximal $ST$-pair if `L` is
$ST$-distributive and neither `S` nor `T` admits a proper strict superset preserving
$ST$-distributivity. -/
def IsMaximalSTPair {L : Type*} [Lattice L] (S T : Set L) : Prop :=
  S ≠ Set.univ ∧ T ≠ Set.univ ∧ IsSTDistrib S T ∧
    (∀ S' : Set L, S ⊂ S' → S' ≠ Set.univ → ¬ IsSTDistrib S' T) ∧
    (∀ T' : Set L, T ⊂ T' → T' ≠ Set.univ → ¬ IsSTDistrib S T')

/-- Definitional equality for `IsMaximalSTPair`. -/
theorem isMaximalSTPair_def {L : Type*} [Lattice L] (S T : Set L) :
    IsMaximalSTPair S T =
      (S ≠ Set.univ ∧ T ≠ Set.univ ∧ IsSTDistrib S T ∧
        (∀ S' : Set L, S ⊂ S' → S' ≠ Set.univ → ¬ IsSTDistrib S' T) ∧
        (∀ T' : Set L, T ⊂ T' → T' ≠ Set.univ → ¬ IsSTDistrib S T')) := rfl

/-- Conjunctive characterization of `IsMaximalSTPair`. -/
@[simp, grind =] theorem isMaximalSTPair_iff {L : Type*} [Lattice L] {S T : Set L} :
    IsMaximalSTPair S T ↔
      S ≠ Set.univ ∧ T ≠ Set.univ ∧ IsSTDistrib S T ∧
        (∀ S' : Set L, S ⊂ S' → S' ≠ Set.univ → ¬ IsSTDistrib S' T) ∧
        (∀ T' : Set L, T ⊂ T' → T' ≠ Set.univ → ¬ IsSTDistrib S T') := Iff.rfl

/-- In `PentagonN5`, the $ST$-distributive pair `S = {.b, .a}` and `T = {.c, .bot}` is not a
maximal $ST$-pair because `S' = {.bot, .b, .a, .c}` properly extends `S`. -/
theorem pentagonN5_not_isMaximalSTPair_example :
    ¬ IsMaximalSTPair ({.b, .a} : Set PentagonN5) {.c, .bot} := by
  rw [isMaximalSTPair_iff]; rintro ⟨_, _, _, hmaxS, _⟩
  refine hmaxS {.bot, .b, .a, .c} ⟨by rintro x (rfl | rfl) <;> simp, ?_⟩ ?_ ?_
  · intro hsub; have hmem : PentagonN5.bot ∈ ({.b, .a} : Set PentagonN5) := hsub (by simp)
    simp at hmem
  · intro huniv
    have hmem : PentagonN5.top ∈ ({.bot, .b, .a, .c} : Set PentagonN5) := huniv ▸ Set.mem_univ _
    simp at hmem
  · rw [isSTDistrib_iff, isSTMeetDistrib_iff, isSTJoinDistrib_iff]
    constructor <;> rintro s (rfl | rfl | rfl | rfl) t₁ (rfl | rfl) t₂ (rfl | rfl) <;> decide

/-- In `PentagonN5`, `S' = {.bot, .b, .a, .c}` (`{0, u, v, w}`) and `T' = {.bot, .top, .c}`
(`{0, 1, w}`) form a maximal $ST$-pair. -/
theorem pentagonN5_isMaximalSTPair_example :
    IsMaximalSTPair ({.bot, .b, .a, .c} : Set PentagonN5) {.bot, .top, .c} := by
  rw [isMaximalSTPair_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro huniv
    have hmem : PentagonN5.top ∈ ({.bot, .b, .a, .c} : Set PentagonN5) := huniv ▸ Set.mem_univ _
    simp at hmem
  · intro huniv
    have hmem : PentagonN5.a ∈ ({.bot, .top, .c} : Set PentagonN5) := huniv ▸ Set.mem_univ _
    simp at hmem
  · rw [isSTDistrib_iff, isSTMeetDistrib_iff, isSTJoinDistrib_iff]
    constructor <;>
      rintro s (rfl | rfl | rfl | rfl) t₁ (rfl | rfl | rfl) t₂ (rfl | rfl | rfl) <;> decide
  · intro S'' ⟨hsub, hnot⟩ hne _
    refine hne (Set.eq_univ_of_forall fun x ↦ ?_)
    cases x with
    | top => by_contra htop; refine hnot fun z hz ↦ ?_; cases z <;> simp_all
    | _ => exact hsub (by simp)
  · intro T'' ⟨hsub, hnot⟩ _ hdist
    have hor : PentagonN5.a ∈ T'' ∨ PentagonN5.b ∈ T'' := by
      by_contra! hnone; refine hnot fun z hz ↦ ?_; cases z <;> simp_all
    rcases hor with ha | hb
    · exact absurd (hdist.1 .b (by simp) .a ha .c (hsub (by simp))) (by decide)
    · exact absurd (hdist.2 .a (by simp) .b hb .c (hsub (by simp))) (by decide)

/-- For any sublattice `K` of `L`, `K` is a distributive lattice if and only if `L` is
$KK$-distributive (`IsSTDistrib (K : Set L) (K : Set L)`). -/
theorem sublattice_isDistribLattice_iff_isSTDistrib {L : Type*} [Lattice L] (K : Sublattice L) :
    IsDistribLattice K ↔ IsSTDistrib (K : Set L) (K : Set L) :=
  ⟨fun h ↦ ⟨fun x hx y hy z hz ↦ congr_arg Subtype.val (h.inf_sup_left ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩),
      fun x hx y hy z hz ↦ congr_arg Subtype.val (h.sup_inf_left ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)⟩,
    fun h ↦ isDistribLattice_iff_inf_sup_left.mpr fun x y z ↦ Subtype.ext (h.1 x x.2 y y.2 z z.2)⟩

/-- If `(K, K)` is a maximal $ST$-pair for a sublattice `K` of `L`, then `K` is a maximal proper
distributive sublattice of `L`. -/
theorem sublattice_maximal_proper_distrib_of_isMaximalSTPair {L : Type*} [Lattice L]
    {K : Sublattice L} (hmax : IsMaximalSTPair (K : Set L) (K : Set L)) :
    K ≠ ⊤ ∧ IsDistribLattice K ∧ ∀ K' : Sublattice L, K < K' → K' ≠ ⊤ → ¬ IsDistribLattice K' := by
  rcases isMaximalSTPair_iff.mp hmax with ⟨hne, _, hdist, hmaxS, _⟩
  exact ⟨mt Sublattice.coe_eq_univ.mpr hne,
    (sublattice_isDistribLattice_iff_isSTDistrib K).mpr hdist,
    fun K' hlt hne' hdist' ↦ hmaxS K' hlt (mt Sublattice.coe_eq_univ.mp hne')
      (((sublattice_isDistribLattice_iff_isSTDistrib K').mp hdist').mono Set.Subset.rfl hlt.le)⟩

end BasicExamplesAndMaximalPairs

/-! ### 3. Efficiency Criteria, Complete Lattice $\mathcal{S}(L, T)$, and Preservation (2.2) -/

section BasicProperties
variable {L : Type*} [Lattice L]

/-- First efficiency criterion: if `b` and `c` are comparable (`b ≤ c ∨ c ≤ b`), then every `a : L`
distributes both meet-over-join and join-over-meet across `(b, c)`. -/
theorem inf_sup_and_sup_inf_of_le_or_ge {a b c : L} (h : b ≤ c ∨ c ≤ b) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) ∧ a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  rcases h with hbc | hcb
  · exact ⟨by rw [sup_eq_right.mpr hbc, sup_eq_right.mpr (inf_le_inf_left a hbc)],
      by rw [inf_eq_left.mpr hbc, inf_eq_left.mpr (sup_le_sup_left hbc a)]⟩
  · exact ⟨by rw [sup_eq_left.mpr hcb, sup_eq_left.mpr (inf_le_inf_left a hcb)],
      by rw [inf_eq_right.mpr hcb, inf_eq_right.mpr (sup_le_sup_left hcb a)]⟩

/-- Second efficiency criterion: if `b ≤ a` and `c ≤ a`, then `a` distributes both meet-over-join
and join-over-meet across `(b, c)`. -/
theorem inf_sup_and_sup_inf_of_ge_both {a b c : L} (hb : b ≤ a) (hc : c ≤ a) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) ∧ a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) :=
  ⟨by rw [inf_eq_right.mpr (sup_le hb hc), inf_eq_right.mpr hb, inf_eq_right.mpr hc],
    by rw [sup_eq_left.mpr (inf_le_left.trans hb), sup_eq_left.mpr hb, sup_eq_left.mpr hc,
      inf_idem]⟩

/-- Third efficiency criterion: if `a ≤ b` and `a ≤ c`, then `a` distributes both meet-over-join
and join-over-meet across `(b, c)`. -/
theorem inf_sup_and_sup_inf_of_le_both {a b c : L} (hb : a ≤ b) (hc : a ≤ c) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) ∧ a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) :=
  ⟨by rw [inf_eq_left.mpr (hb.trans le_sup_left), inf_eq_left.mpr hb, inf_eq_left.mpr hc,
      sup_idem],
    by rw [sup_eq_right.mpr (le_inf hb hc), sup_eq_right.mpr hb, sup_eq_right.mpr hc]⟩

/-- Combined order-theoretic efficiency criteria: if `(a, b, c)` satisfies `b ≤ c ∨ c ≤ b`,
`b ≤ a ∧ c ≤ a`, or `a ≤ b ∧ a ≤ c`, then both distributive equations hold for `(a, b, c)`. -/
theorem efficiency_criteria {a b c : L}
    (h : (b ≤ c ∨ c ≤ b) ∨ (b ≤ a ∧ c ≤ a) ∨ (a ≤ b ∧ a ≤ c)) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) ∧ a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  rcases h with h1 | ⟨hb, hc⟩ | ⟨hb, hc⟩
  exacts [inf_sup_and_sup_inf_of_le_or_ge h1, inf_sup_and_sup_inf_of_ge_both hb hc,
    inf_sup_and_sup_inf_of_le_both hb hc]

/-- Adjoining `⊥` to `S` preserves and reflects `IsSTDistrib`. -/
theorem isSTDistrib_insert_bot_left_iff [OrderBot L] {S T : Set L} :
    IsSTDistrib (insert ⊥ S) T ↔ IsSTDistrib S T := by
  refine ⟨fun h ↦ h.mono (Set.subset_insert ⊥ S) Set.Subset.rfl, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro s (rfl | hs) t₁ ht₁ t₂ ht₂
    exacts [(inf_sup_and_sup_inf_of_le_both bot_le bot_le).1, h.1 s hs t₁ ht₁ t₂ ht₂]
  · rintro s (rfl | hs) t₁ ht₁ t₂ ht₂
    exacts [(inf_sup_and_sup_inf_of_le_both bot_le bot_le).2, h.2 s hs t₁ ht₁ t₂ ht₂]

/-- Adjoining `⊤` to `S` preserves and reflects `IsSTDistrib`. -/
theorem isSTDistrib_insert_top_left_iff [OrderTop L] {S T : Set L} :
    IsSTDistrib (insert ⊤ S) T ↔ IsSTDistrib S T := by
  refine ⟨fun h ↦ h.mono (Set.subset_insert ⊤ S) Set.Subset.rfl, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro s (rfl | hs) t₁ ht₁ t₂ ht₂
    exacts [(inf_sup_and_sup_inf_of_ge_both le_top le_top).1, h.1 s hs t₁ ht₁ t₂ ht₂]
  · rintro s (rfl | hs) t₁ ht₁ t₂ ht₂
    exacts [(inf_sup_and_sup_inf_of_ge_both le_top le_top).2, h.2 s hs t₁ ht₁ t₂ ht₂]

/-- Adjoining `⊥` to `T` preserves and reflects `IsSTDistrib`. -/
theorem isSTDistrib_insert_bot_right_iff [OrderBot L] {S T : Set L} :
    IsSTDistrib S (insert ⊥ T) ↔ IsSTDistrib S T := by
  refine ⟨fun h ↦ h.mono Set.Subset.rfl (Set.subset_insert ⊥ T), fun h ↦ ⟨?_, ?_⟩⟩
  · rintro s hs t₁ (rfl | ht₁) t₂ (rfl | ht₂)
    exacts [(inf_sup_and_sup_inf_of_le_or_ge (Or.inl bot_le)).1,
      (inf_sup_and_sup_inf_of_le_or_ge (Or.inl bot_le)).1,
      (inf_sup_and_sup_inf_of_le_or_ge (Or.inr bot_le)).1, h.1 s hs t₁ ht₁ t₂ ht₂]
  · rintro s hs t₁ (rfl | ht₁) t₂ (rfl | ht₂)
    exacts [(inf_sup_and_sup_inf_of_le_or_ge (Or.inl bot_le)).2,
      (inf_sup_and_sup_inf_of_le_or_ge (Or.inl bot_le)).2,
      (inf_sup_and_sup_inf_of_le_or_ge (Or.inr bot_le)).2, h.2 s hs t₁ ht₁ t₂ ht₂]

/-- Adjoining `⊤` to `T` preserves and reflects `IsSTDistrib`. -/
theorem isSTDistrib_insert_top_right_iff [OrderTop L] {S T : Set L} :
    IsSTDistrib S (insert ⊤ T) ↔ IsSTDistrib S T := by
  refine ⟨fun h ↦ h.mono Set.Subset.rfl (Set.subset_insert ⊤ T), fun h ↦ ⟨?_, ?_⟩⟩
  · rintro s hs t₁ (rfl | ht₁) t₂ (rfl | ht₂)
    exacts [(inf_sup_and_sup_inf_of_le_or_ge (Or.inr le_top)).1,
      (inf_sup_and_sup_inf_of_le_or_ge (Or.inr le_top)).1,
      (inf_sup_and_sup_inf_of_le_or_ge (Or.inl le_top)).1, h.1 s hs t₁ ht₁ t₂ ht₂]
  · rintro s hs t₁ (rfl | ht₁) t₂ (rfl | ht₂)
    exacts [(inf_sup_and_sup_inf_of_le_or_ge (Or.inr le_top)).2,
      (inf_sup_and_sup_inf_of_le_or_ge (Or.inr le_top)).2,
      (inf_sup_and_sup_inf_of_le_or_ge (Or.inl le_top)).2, h.2 s hs t₁ ht₁ t₂ ht₂]

/-- Adjoining `{⊥, ⊤}` to both `S` and `T` in a bounded lattice preserves and reflects
`IsSTDistrib`. -/
theorem isSTDistrib_union_bot_top_iff [BoundedOrder L] {S T : Set L} :
    IsSTDistrib (S ∪ {⊥, ⊤}) (T ∪ {⊥, ⊤}) ↔ IsSTDistrib S T := by
  have hS : S ∪ ({⊥, ⊤} : Set L) = insert ⊥ (insert ⊤ S) := by ext; simp [or_comm]
  have hT : T ∪ ({⊥, ⊤} : Set L) = insert ⊥ (insert ⊤ T) := by ext; simp [or_comm]
  rw [hS, hT, isSTDistrib_insert_bot_left_iff, isSTDistrib_insert_top_left_iff,
    isSTDistrib_insert_bot_right_iff, isSTDistrib_insert_top_right_iff]

/-- Whenever `T` is a chain of `L`, `L` is $ST$-distributive for any subset `S : Set L`. -/
theorem isSTDistrib_of_isChain (S : Set L) {T : Set L} (hT : IsChain (· ≤ ·) T) :
    IsSTDistrib S T := by
  have hcomp : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≤ t₂ ∨ t₂ ≤ t₁ := fun t₁ ht₁ t₂ ht₂ ↦
    (eq_or_ne t₁ t₂).elim (fun heq ↦ Or.inl heq.le) (hT ht₁ ht₂)
  exact ⟨fun _ _ t₁ ht₁ t₂ ht₂ ↦ (inf_sup_and_sup_inf_of_le_or_ge (hcomp t₁ ht₁ t₂ ht₂)).1,
    fun _ _ t₁ ht₁ t₂ ht₂ ↦ (inf_sup_and_sup_inf_of_le_or_ge (hcomp t₁ ht₁ t₂ ht₂)).2⟩

/-- Qualified `IsChain.isSTDistrib` form of `isSTDistrib_of_isChain`. -/
theorem IsChain.isSTDistrib {T : Set L} (hT : IsChain (· ≤ ·) T) (S : Set L) :
    IsSTDistrib S T := isSTDistrib_of_isChain S hT

/-- Union closure of $ST$-distributive left subsets for a fixed right subset `T`. -/
theorem IsSTDistrib.union_left {S₁ S₂ T : Set L} (h₁ : IsSTDistrib S₁ T)
    (h₂ : IsSTDistrib S₂ T) : IsSTDistrib (S₁ ∪ S₂) T :=
  ⟨fun s hs t₁ ht₁ t₂ ht₂ ↦ hs.elim (fun h ↦ h₁.1 s h t₁ ht₁ t₂ ht₂)
      (fun h ↦ h₂.1 s h t₁ ht₁ t₂ ht₂),
    fun s hs t₁ ht₁ t₂ ht₂ ↦ hs.elim (fun h ↦ h₁.2 s h t₁ ht₁ t₂ ht₂)
      (fun h ↦ h₂.2 s h t₁ ht₁ t₂ ht₂)⟩

/-- Intersection closure of $ST$-distributive left subsets for a fixed right subset `T`. -/
theorem IsSTDistrib.inter_left {S₁ S₂ T : Set L} (h₁ : IsSTDistrib S₁ T) :
    IsSTDistrib (S₁ ∩ S₂) T := h₁.mono Set.inter_subset_left Set.Subset.rfl

/-- Maximum subset `S ⊆ L` making `L` $ST$-distributive for a fixed subset `T : Set L`. -/
def maxSTDistribSet (T : Set L) : Set L :=
  {s : L | (∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ (s ⊓ t₂)) ∧
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ (s ⊔ t₂))}

/-- Membership characterization for `maxSTDistribSet T`. -/
@[simp, grind =] theorem mem_maxSTDistribSet_iff {T : Set L} {s : L} :
    s ∈ maxSTDistribSet T ↔
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ (s ⊓ t₂)) ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ (s ⊔ t₂)) := Iff.rfl

/-- A lattice `L` is $ST$-distributive if and only if `S ⊆ maxSTDistribSet T`. -/
theorem isSTDistrib_iff_subset_maxSTDistribSet {S T : Set L} :
    IsSTDistrib S T ↔ S ⊆ maxSTDistribSet T :=
  ⟨fun ⟨h₁, h₂⟩ s hs ↦ ⟨h₁ s hs, h₂ s hs⟩,
    fun h ↦ ⟨fun _ hs ↦ (h hs).1, fun _ hs ↦ (h hs).2⟩⟩

/-- For any `T : Set L`, `L` is `(maxSTDistribSet T) T`-distributive. -/
theorem isSTDistrib_maxSTDistribSet (T : Set L) : IsSTDistrib (maxSTDistribSet T) T :=
  isSTDistrib_iff_subset_maxSTDistribSet.mpr Set.Subset.rfl

/-- Antitone dependence of `maxSTDistribSet` on `T`. -/
theorem maxSTDistribSet_anti {T₁ T₂ : Set L} (h : T₁ ⊆ T₂) :
    maxSTDistribSet T₂ ⊆ maxSTDistribSet T₁ :=
  isSTDistrib_iff_subset_maxSTDistribSet.mp
    ((isSTDistrib_maxSTDistribSet T₂).mono Set.Subset.rfl h)

/-- In a distributive lattice `L`, `maxSTDistribSet T = Set.univ` for every `T`. -/
theorem maxSTDistribSet_eq_univ_of_isDistribLattice [IsDistribLattice L] (T : Set L) :
    maxSTDistribSet T = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun s ↦
    isSTDistrib_iff_subset_maxSTDistribSet.mp (isSTDistrib_of_isDistribLattice Set.univ T)
      (Set.mem_univ s)

/-- Whenever `T` is a chain of `L`, `maxSTDistribSet T = Set.univ`. -/
theorem maxSTDistribSet_eq_univ_of_isChain {T : Set L} (hT : IsChain (· ≤ ·) T) :
    maxSTDistribSet T = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun s ↦
    isSTDistrib_iff_subset_maxSTDistribSet.mp (isSTDistrib_of_isChain Set.univ hT) (Set.mem_univ s)

/-- The complete distributive lattice $\mathcal{S}(L, T)$ of all subsets `S ⊆ L` for which `L` is
$ST$-distributive, ordered by inclusion. -/
@[ext]
structure STDistribSet (T : Set L) where
  /-- Underlying subset `S ⊆ L`. -/
  carrier : Set L
  /-- Proof that `L` is $ST$-distributive with respect to `carrier` and `T`. -/
  isSTDistrib' : IsSTDistrib carrier T

namespace STDistribSet
variable {T : Set L}

/-- `SetLike` coercion sending an element of `STDistribSet T` to its underlying subset of `L`. -/
instance instSetLike : SetLike (STDistribSet T) L where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

/-- Every `S : STDistribSet T` makes `L` $ST$-distributive. -/
theorem isSTDistrib (S : STDistribSet T) : IsSTDistrib (S : Set L) T := S.isSTDistrib'

/-- Every `S : STDistribSet T` is contained in `maxSTDistribSet T`. -/
theorem subset_maxSTDistribSet (S : STDistribSet T) : (S : Set L) ⊆ maxSTDistribSet T :=
  isSTDistrib_iff_subset_maxSTDistribSet.mp S.isSTDistrib

/-- Partial order on `STDistribSet T` induced by set inclusion. -/
instance instPartialOrder : PartialOrder (STDistribSet T) :=
  PartialOrder.ofSetLike (STDistribSet T)

/-- Binary join on `STDistribSet T` given by set union. -/
instance instMax : Max (STDistribSet T) where
  max S₁ S₂ := ⟨(S₁ : Set L) ∪ S₂, by exact S₁.isSTDistrib.union_left S₂.isSTDistrib⟩

/-- Binary meet on `STDistribSet T` given by set intersection. -/
instance instMin : Min (STDistribSet T) where
  min S₁ S₂ := ⟨(S₁ : Set L) ∩ S₂, by exact S₁.isSTDistrib.inter_left⟩

/-- Least element `∅` of `STDistribSet T`. -/
instance instBot : Bot (STDistribSet T) where
  bot := ⟨∅, by exact isSTDistrib_empty_left T⟩

/-- Greatest element `maxSTDistribSet T` of `STDistribSet T`. -/
instance instTop : Top (STDistribSet T) where
  top := ⟨maxSTDistribSet T, by exact isSTDistrib_maxSTDistribSet T⟩

/-- Arbitrary supremum on `STDistribSet T` given by set union. -/
instance instSupSet : SupSet (STDistribSet T) where
  sSup 𝒜 := ⟨⋃ S ∈ 𝒜, (S : Set L), by
    exact isSTDistrib_iff_subset_maxSTDistribSet.mpr
      (Set.iUnion₂_subset fun S _ ↦ S.subset_maxSTDistribSet)⟩

/-- Arbitrary infimum on `STDistribSet T`, coinciding with set intersection on nonempty families
and equal to `maxSTDistribSet T` on the empty family. -/
instance instInfSet : InfSet (STDistribSet T) where
  sInf 𝒜 := ⟨maxSTDistribSet T ∩ ⋂ S ∈ 𝒜, (S : Set L), by
    exact isSTDistrib_iff_subset_maxSTDistribSet.mpr Set.inter_subset_left⟩

/-- Relative difference on `STDistribSet T` given by set difference. -/
instance instSDiff : SDiff (STDistribSet T) where
  sdiff S₁ S₂ := ⟨(S₁ : Set L) \ S₂, by
    exact isSTDistrib_iff_subset_maxSTDistribSet.mpr
      (Set.sdiff_subset.trans S₁.subset_maxSTDistribSet)⟩

/-- Relative complement inside `maxSTDistribSet T` on `STDistribSet T`. -/
instance instCompl : Compl (STDistribSet T) where
  compl S := ⟨maxSTDistribSet T \ S, by
    exact isSTDistrib_iff_subset_maxSTDistribSet.mpr Set.sdiff_subset⟩

/-- Heyting implication on `STDistribSet T`. -/
instance instHImp : HImp (STDistribSet T) where
  himp S₁ S₂ := ⟨(maxSTDistribSet T \ S₁) ∪ S₂, by
    exact isSTDistrib_iff_subset_maxSTDistribSet.mpr
      (Set.union_subset Set.sdiff_subset S₂.subset_maxSTDistribSet)⟩

@[simp, norm_cast] theorem coe_sup (S₁ S₂ : STDistribSet T) :
    ((S₁ ⊔ S₂ : STDistribSet T) : Set L) = (S₁ : Set L) ∪ S₂ := rfl
@[simp, norm_cast] theorem coe_inf (S₁ S₂ : STDistribSet T) :
    ((S₁ ⊓ S₂ : STDistribSet T) : Set L) = (S₁ : Set L) ∩ S₂ := rfl
@[simp, norm_cast] theorem coe_bot : ((⊥ : STDistribSet T) : Set L) = ∅ := rfl
@[simp, norm_cast] theorem coe_top : ((⊤ : STDistribSet T) : Set L) = maxSTDistribSet T := rfl
@[simp, norm_cast] theorem coe_sSup (𝒜 : Set (STDistribSet T)) :
    ((sSup 𝒜 : STDistribSet T) : Set L) = ⋃ S ∈ 𝒜, (S : Set L) := rfl
theorem coe_sInf (𝒜 : Set (STDistribSet T)) :
    ((sInf 𝒜 : STDistribSet T) : Set L) = maxSTDistribSet T ∩ ⋂ S ∈ 𝒜, (S : Set L) := rfl

/-- On any nonempty family `𝒜` of `STDistribSet T`, the carrier of `sInf 𝒜` is literally the
set-theoretic intersection `⋂ S ∈ 𝒜, (S : Set L)`. -/
@[simp] theorem coe_sInf_of_nonempty {𝒜 : Set (STDistribSet T)} (h𝒜 : 𝒜.Nonempty) :
    ((sInf 𝒜 : STDistribSet T) : Set L) = ⋂ S ∈ 𝒜, (S : Set L) := by
  rcases h𝒜 with ⟨S₀, hS₀⟩
  exact Set.inter_eq_right.mpr
    ((Set.biInter_subset_of_mem hS₀).trans S₀.subset_maxSTDistribSet)

@[simp] theorem coe_sdiff (S₁ S₂ : STDistribSet T) :
    ((S₁ \ S₂ : STDistribSet T) : Set L) = (S₁ : Set L) \ S₂ := rfl
@[simp, norm_cast] theorem coe_compl (S : STDistribSet T) :
    ((Sᶜ : STDistribSet T) : Set L) = maxSTDistribSet T \ S := rfl
@[simp] theorem coe_himp (S₁ S₂ : STDistribSet T) :
    ((S₁ ⇨ S₂ : STDistribSet T) : Set L) = (maxSTDistribSet T \ S₁) ∪ S₂ := rfl

/-- Canonical order isomorphism identifying `STDistribSet T` with the power set
`Set (maxSTDistribSet T)`. -/
def orderIsoPowerset (T : Set L) : STDistribSet T ≃o Set (maxSTDistribSet T) where
  toFun S := ((↑) : maxSTDistribSet T → L) ⁻¹' (S : Set L)
  invFun U := ⟨((↑) : maxSTDistribSet T → L) '' U, by
    refine isSTDistrib_iff_subset_maxSTDistribSet.mpr ?_
    rintro _ ⟨x, _, rfl⟩; exact x.2⟩
  left_inv S := by
    ext x; simp only [SetLike.mem_coe, Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨y, _, hyS, hyx⟩ ↦ hyx ▸ hyS, fun hx ↦ ⟨x, S.subset_maxSTDistribSet hx, hx, rfl⟩⟩
  right_inv U := Subtype.coe_injective.preimage_image U
  map_rel_iff' {S₁ S₂} :=
    ⟨fun h x hx ↦ @h ⟨x, S₁.subset_maxSTDistribSet hx⟩ hx, fun h _ hx ↦ h hx⟩

/-- `STDistribSet T` forms a `CompleteBooleanAlgebra` via `orderIsoPowerset T`. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (STDistribSet T) :=
  (orderIsoPowerset T).injective.completeBooleanAlgebra (orderIsoPowerset T)
    (fun {_ _} ↦ (orderIsoPowerset T).le_iff_le)
    (fun {_ _} ↦ (orderIsoPowerset T).lt_iff_lt)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun 𝒜 ↦ by ext x; simp [orderIsoPowerset])
    (fun 𝒜 ↦ by ext ⟨x, hx⟩; simp [orderIsoPowerset, coe_sInf])
    (by ext ⟨x, hx⟩; simp [orderIsoPowerset]) rfl
    (fun S ↦ by ext ⟨x, hx⟩; simp [orderIsoPowerset])
    (fun S₁ S₂ ↦ by
      rw [himp_eq]; ext ⟨x, hx⟩
      change (x ∈ maxSTDistribSet T ∧ x ∉ S₁) ∨ x ∈ S₂ ↔ x ∈ S₂ ∨ x ∉ S₁
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr h1.2) Or.inl,
        fun h ↦ h.elim Or.inr (fun h1 ↦ Or.inl ⟨hx, h1⟩)⟩)
    (fun _ _ ↦ rfl)

/-- `STDistribSet T` forms a `CompleteDistribLattice` (with union as join and intersection as
meet). -/
abbrev instCompleteDistribLattice : CompleteDistribLattice (STDistribSet T) :=
  CompleteBooleanAlgebra.toCompleteDistribLattice

/-- When the ambient lattice `L` is finite, `STDistribSet T` is also finite. -/
instance instFinite [Finite L] : Finite (STDistribSet T) :=
  Finite.of_equiv (Set (maxSTDistribSet T)) (orderIsoPowerset T).toEquiv.symm

end STDistribSet

/-- Preservation of $ST$-distributivity under passage to a sublattice `K` of `L` via `S ∩ K` and
`T ∩ K` (pulled back to subsets of `K`). -/
theorem IsSTDistrib.sublattice {S T : Set L} (h : IsSTDistrib S T) (K : Sublattice L) :
    IsSTDistrib (((↑) : K → L) ⁻¹' S) (((↑) : K → L) ⁻¹' T) :=
  ⟨fun s hs t₁ ht₁ t₂ ht₂ ↦ Subtype.ext (h.1 s hs t₁ ht₁ t₂ ht₂),
    fun s hs t₁ ht₁ t₂ ht₂ ↦ Subtype.ext (h.2 s hs t₁ ht₁ t₂ ht₂)⟩

/-- Preservation of $ST$-distributivity under direct products of lattices. -/
theorem IsSTDistrib.prod {L' : Type*} [Lattice L'] {S T : Set L} {S' T' : Set L'}
    (h : IsSTDistrib S T) (h' : IsSTDistrib S' T') :
    IsSTDistrib (S ×ˢ S') (T ×ˢ T') :=
  ⟨fun s hs t₁ ht₁ t₂ ht₂ ↦ Prod.ext (h.1 s.1 hs.1 t₁.1 ht₁.1 t₂.1 ht₂.1)
      (h'.1 s.2 hs.2 t₁.2 ht₁.2 t₂.2 ht₂.2),
    fun s hs t₁ ht₁ t₂ ht₂ ↦ Prod.ext (h.2 s.1 hs.1 t₁.1 ht₁.1 t₂.1 ht₂.1)
      (h'.2 s.2 hs.2 t₁.2 ht₁.2 t₂.2 ht₂.2)⟩

/-- Preservation of $ST$-distributivity under arbitrary (and in particular surjective) lattice
homomorphisms `φ : LatticeHom L K`. -/
theorem IsSTDistrib.image_latticeHom {K : Type*} [Lattice K] {S T : Set L}
    (h : IsSTDistrib S T) (φ : LatticeHom L K) : IsSTDistrib (φ '' S) (φ '' T) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    rw [← map_sup, ← map_inf, h.1 s hs t₁ ht₁ t₂ ht₂, map_sup, map_inf, map_inf]
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    rw [← map_inf, ← map_sup, h.2 s hs t₁ ht₁ t₂ ht₂, map_inf, map_sup, map_sup]

/-- Under order duality `Lᵒᵈ`, $ST$-meet distributivity swaps with $ST$-join distributivity. -/
theorem isSTMeetDistrib_dual_iff {S T : Set L} :
    IsSTMeetDistrib (OrderDual.ofDual ⁻¹' S) (OrderDual.ofDual ⁻¹' T) ↔ IsSTJoinDistrib S T :=
  Iff.rfl

/-- Under order duality `Lᵒᵈ`, $ST$-join distributivity swaps with $ST$-meet distributivity. -/
theorem isSTJoinDistrib_dual_iff {S T : Set L} :
    IsSTJoinDistrib (OrderDual.ofDual ⁻¹' S) (OrderDual.ofDual ⁻¹' T) ↔ IsSTMeetDistrib S T :=
  Iff.rfl

/-- Preservation and reflection of $ST$-distributivity on the dual lattice `Lᵒᵈ` for arbitrary
subsets `S, T : Set L`. -/
theorem isSTDistrib_dual_iff {S T : Set L} :
    IsSTDistrib (OrderDual.ofDual ⁻¹' S) (OrderDual.ofDual ⁻¹' T) ↔ IsSTDistrib S T := and_comm

/-- Specialization of `isSTDistrib_dual_iff` to sublattices `S, T : Sublattice L` on `Lᵒᵈ`. -/
theorem IsSTDistrib.sublattice_dual {S T : Sublattice L}
    (h : IsSTDistrib (S : Set L) (T : Set L)) :
    IsSTDistrib (OrderDual.ofDual ⁻¹' (S : Set L)) (OrderDual.ofDual ⁻¹' (T : Set L)) :=
  isSTDistrib_dual_iff.mpr h

end BasicProperties

/-! ### 4. Constrained Search Problem and Algorithm on $L^*$ (Subsection 2.3) -/

section SearchAndAlgorithm

/-- The set $L^* = L \setminus \{\bot, \top\}$ of non-identity elements of a bounded lattice `L`. -/
def nonIdentityElems {L : Type*} [Lattice L] [BoundedOrder L] : Set L := {x : L | x ≠ ⊥ ∧ x ≠ ⊤}

/-- Membership characterization for `nonIdentityElems`. -/
@[simp, grind =] theorem mem_nonIdentityElems_iff {L : Type*} [Lattice L] [BoundedOrder L] {x : L} :
    x ∈ (nonIdentityElems : Set L) ↔ x ≠ ⊥ ∧ x ≠ ⊤ := Iff.rfl

/-- A pair `(S, T)` of subsets of a bounded lattice `L` is search-feasible if `S` and `T` are
disjoint, contained in `nonIdentityElems`, and both nonempty. -/
def IsSearchFeasiblePair {L : Type*} [Lattice L] [BoundedOrder L] (S T : Set L) : Prop :=
  Disjoint S T ∧ S ⊆ nonIdentityElems ∧ T ⊆ nonIdentityElems ∧ S.Nonempty ∧ T.Nonempty

/-- Conjunctive characterization of `IsSearchFeasiblePair`. -/
@[simp, grind =] theorem isSearchFeasiblePair_iff {L : Type*} [Lattice L] [BoundedOrder L]
    {S T : Set L} :
    IsSearchFeasiblePair S T ↔
      Disjoint S T ∧ S ⊆ nonIdentityElems ∧ T ⊆ nonIdentityElems ∧ S.Nonempty ∧ T.Nonempty :=
  Iff.rfl

/-- A pair `(S, T)` is a constrained maximal $ST$-pair if `(S, T)` is search-feasible, makes `L`
$ST$-distributive, and neither `S` nor `T` can be strictly enlarged within search-feasible
$ST$-distributive pairs. -/
def IsConstrainedMaximalSTPair {L : Type*} [Lattice L] [BoundedOrder L] (S T : Set L) : Prop :=
  IsSearchFeasiblePair S T ∧ IsSTDistrib S T ∧
    (∀ S' : Set L, S ⊂ S' → IsSearchFeasiblePair S' T → ¬ IsSTDistrib S' T) ∧
    (∀ T' : Set L, T ⊂ T' → IsSearchFeasiblePair S T' → ¬ IsSTDistrib S T')

/-- Conjunctive characterization of `IsConstrainedMaximalSTPair`. -/
@[simp, grind =] theorem isConstrainedMaximalSTPair_iff {L : Type*} [Lattice L] [BoundedOrder L]
    {S T : Set L} :
    IsConstrainedMaximalSTPair S T ↔
      IsSearchFeasiblePair S T ∧ IsSTDistrib S T ∧
        (∀ S' : Set L, S ⊂ S' → IsSearchFeasiblePair S' T → ¬ IsSTDistrib S' T) ∧
        (∀ T' : Set L, T ⊂ T' → IsSearchFeasiblePair S T' → ¬ IsSTDistrib S T') := Iff.rfl

/-- Separate coordinate maximality (`IsConstrainedMaximalSTPair S T`) is equivalent to joint
maximality in `Set L × Set L` under coordinatewise inclusion among search-feasible $ST$-distributive
pairs. -/
theorem isConstrainedMaximalSTPair_iff_maximal {L : Type*} [Lattice L] [BoundedOrder L]
    {S T : Set L} :
    IsConstrainedMaximalSTPair S T ↔
      Maximal (fun p : Set L × Set L ↦ IsSearchFeasiblePair p.1 p.2 ∧ IsSTDistrib p.1 p.2)
        (S, T) := by
  rw [isConstrainedMaximalSTPair_iff, Maximal]
  constructor
  · rintro ⟨hfeas, hdist, hmaxS, hmaxT⟩
    refine ⟨⟨hfeas, hdist⟩, fun ⟨S', T'⟩ ⟨hfeas', hdist'⟩ ⟨hSS', hTT'⟩ ↦ ?_⟩
    have hfeas_ST' : IsSearchFeasiblePair S T' :=
      ⟨hfeas'.1.mono_left hSS', hfeas.2.1, hfeas'.2.2.1, hfeas.2.2.2.1, hfeas'.2.2.2.2⟩
    have hT_eq : T' = T := by
      by_contra hne
      exact hmaxT T' (lt_of_le_of_ne hTT' (Ne.symm hne)) hfeas_ST' (hdist'.mono hSS' Set.Subset.rfl)
    subst hT_eq
    have hS_eq : S' = S := by
      by_contra hne
      exact hmaxS S' (lt_of_le_of_ne hSS' (Ne.symm hne)) hfeas' hdist'
    subst hS_eq; exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  · rintro ⟨⟨hfeas, hdist⟩, hmax⟩
    exact ⟨hfeas, hdist,
      fun S' hSS' hfeas' hdist' ↦ hSS'.not_ge (hmax (y := (S', T)) ⟨hfeas', hdist'⟩
        ⟨hSS'.le, Set.Subset.rfl⟩).1,
      fun T' hTT' hfeas' hdist' ↦ hTT'.not_ge (hmax (y := (S, T')) ⟨hfeas', hdist'⟩
        ⟨Set.Subset.rfl, hTT'.le⟩).2⟩

/-- Candidate set constructed in Step 1 of the $ST$-search algorithm for a subset `T ⊆ L`: all
non-identity elements outside `T` that distribute over `T`. -/
def algoCandidateS {L : Type*} [Lattice L] [BoundedOrder L] (T : Set L) : Set L :=
  (nonIdentityElems \ T) ∩ maxSTDistribSet T

/-- Membership characterization for `algoCandidateS T`. -/
@[simp, grind =] theorem mem_algoCandidateS_iff {L : Type*} [Lattice L] [BoundedOrder L]
    {T : Set L} {s : L} :
    s ∈ algoCandidateS T ↔ s ∈ nonIdentityElems ∧ s ∉ T ∧ s ∈ maxSTDistribSet T := by
  simp [algoCandidateS, and_assoc]

/-- Antitone dependence of `algoCandidateS` on `T`. -/
theorem algoCandidateS_anti {L : Type*} [Lattice L] [BoundedOrder L] {T₁ T₂ : Set L}
    (h : T₁ ⊆ T₂) : algoCandidateS T₂ ⊆ algoCandidateS T₁ := by
  intro s hs; rw [mem_algoCandidateS_iff] at hs ⊢
  exact ⟨hs.1, fun hm ↦ hs.2.1 (h hm), maxSTDistribSet_anti h hs.2.2⟩

/-- Algorithmic characterization of constrained maximal $ST$-pairs: `(S, T)` is a constrained
maximal $ST$-pair if and only if `T` is a nonempty subset of `nonIdentityElems`, `S` is nonempty
and equals `algoCandidateS T`, and no strict superset `T' ⊆ nonIdentityElems` has the same
maximum candidate set `algoCandidateS T' = S`. -/
theorem isConstrainedMaximalSTPair_iff_algoCandidateS {L : Type*} [Lattice L] [BoundedOrder L]
    {S T : Set L} :
    IsConstrainedMaximalSTPair S T ↔
      T ⊆ nonIdentityElems ∧ T.Nonempty ∧ S.Nonempty ∧ S = algoCandidateS T ∧
        ∀ T' : Set L, T ⊂ T' → T' ⊆ nonIdentityElems → algoCandidateS T' ≠ S := by
  constructor
  · intro h
    rcases isConstrainedMaximalSTPair_iff.mp h with ⟨⟨hdisj, hSsub, hTsub, hSne, hTne⟩,
      hdist, hmaxS, hmaxT⟩
    have hS_le : S ⊆ algoCandidateS T := fun s hs ↦
      mem_algoCandidateS_iff.mpr ⟨hSsub hs, Set.disjoint_left.mp hdisj hs,
        isSTDistrib_iff_subset_maxSTDistribSet.mp hdist hs⟩
    have hS_eq : S = algoCandidateS T := by
      by_contra hne
      exact hmaxS (algoCandidateS T) (lt_of_le_of_ne hS_le hne)
        ⟨Set.disjoint_left.mpr fun _ hx ↦ (mem_algoCandidateS_iff.mp hx).2.1,
          fun _ hx ↦ (mem_algoCandidateS_iff.mp hx).1, hTsub, hSne.mono hS_le, hTne⟩
        (isSTDistrib_iff_subset_maxSTDistribSet.mpr fun _ hx ↦ (mem_algoCandidateS_iff.mp hx).2.2)
    refine ⟨hTsub, hTne, hSne, hS_eq, fun T' hTT' hT'sub heq ↦ ?_⟩
    exact hmaxT T' hTT'
      ⟨heq ▸ Set.disjoint_left.mpr fun _ hx ↦ (mem_algoCandidateS_iff.mp hx).2.1,
        hSsub, hT'sub, hSne, hTne.mono hTT'.le⟩
      (heq ▸ isSTDistrib_iff_subset_maxSTDistribSet.mpr fun _ hx ↦
        (mem_algoCandidateS_iff.mp hx).2.2)
  · rintro ⟨hTsub, hTne, hSne, rfl, hnoT'⟩
    refine isConstrainedMaximalSTPair_iff.mpr
      ⟨⟨Set.disjoint_left.mpr fun _ hx ↦ (mem_algoCandidateS_iff.mp hx).2.1,
        fun _ hx ↦ (mem_algoCandidateS_iff.mp hx).1, hTsub, hSne, hTne⟩,
      isSTDistrib_iff_subset_maxSTDistribSet.mpr fun _ hx ↦ (mem_algoCandidateS_iff.mp hx).2.2,
      fun S' hssub hfeas' hdist' ↦ hssub.not_ge fun s hs ↦
        mem_algoCandidateS_iff.mpr ⟨hfeas'.2.1 hs, Set.disjoint_left.mp hfeas'.1 hs,
          isSTDistrib_iff_subset_maxSTDistribSet.mp hdist' hs⟩,
      fun T' hTT' hfeas' hdist' ↦ hnoT' T' hTT' hfeas'.2.2.1 (Set.Subset.antisymm
        (algoCandidateS_anti hTT'.le) fun s hs ↦
          mem_algoCandidateS_iff.mpr ⟨(mem_algoCandidateS_iff.mp hs).1,
            Set.disjoint_left.mp hfeas'.1 hs,
            isSTDistrib_iff_subset_maxSTDistribSet.mp hdist' hs⟩)⟩

/-- Finite set $L^* = L \setminus \{\bot, \top\}$ on a finite bounded lattice `L`. -/
def nonIdentityFinset (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] [DecidableEq L] :
    Finset L := Finset.univ.filter fun x ↦ x ≠ ⊥ ∧ x ≠ ⊤

@[simp] theorem coe_nonIdentityFinset (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableEq L] : ((nonIdentityFinset L : Finset L) : Set L) = nonIdentityElems := by
  ext x; simp [nonIdentityFinset]

/-- Computable `Finset` realization of `algoCandidateS` on a finite bounded lattice `L`. -/
def algoCandidateFinset {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] [DecidableEq L]
    (T : Finset L) : Finset L :=
  (nonIdentityFinset L \ T).filter fun s ↦
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ (s ⊓ t₂)) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ (s ⊔ t₂))

@[simp] theorem coe_algoCandidateFinset {L : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] [DecidableEq L] (T : Finset L) :
    ((algoCandidateFinset T : Finset L) : Set L) = algoCandidateS (T : Set L) := by
  ext s; simp [algoCandidateFinset, algoCandidateS, nonIdentityFinset, maxSTDistribSet, and_assoc]

section ExecutableAlgorithm
variable (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] [DecidableEq L]

/-- Cardinality-`(k + 1)` candidate pairs `(algoCandidateFinset T, T)` with nonempty `S`. -/
def stSearchLayer (k : ℕ) : Finset (Finset L × Finset L) :=
  (((nonIdentityFinset L).powersetCard (k + 1)).filter fun T ↦
    (algoCandidateFinset T).Nonempty).image fun T ↦ (algoCandidateFinset T, T)

/-- Single cardinality-layer pruning and insertion step of `stSearchAlgo`. -/
def stSearchStep (acc : Finset (Finset L × Finset L)) (k : ℕ) :
    Finset (Finset L × Finset L) :=
  (acc.filter fun p ↦ ∀ q ∈ stSearchLayer L k, ¬ (p.1 ⊆ q.1 ∧ p.2 ⊆ q.2)) ∪ stSearchLayer L k

/-- Computable $ST$-search algorithm processing nonempty subsets `T ⊆ nonIdentityFinset L` in
increasing order of cardinality (`1` through `|L*|`), building `S = algoCandidateFinset T`, and
retaining `(S, T)` when `S.Nonempty` while pruning pairs contained in newly added pairs. -/
def stSearchAlgo : Finset (Finset L × Finset L) :=
  (List.range (nonIdentityFinset L).card).foldl (stSearchStep L) ∅

private theorem mem_stSearchLayer_iff {k : ℕ} {p : Finset L × Finset L} :
    p ∈ stSearchLayer L k ↔
      ∃ T ⊆ nonIdentityFinset L, T.card = k + 1 ∧ (algoCandidateFinset T).Nonempty ∧
        p = (algoCandidateFinset T, T) := by
  simp only [stSearchLayer, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨T, ⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨T, h1, h2, h3, h4.symm⟩,
    fun ⟨T, h1, h2, h3, h4⟩ ↦ ⟨T, ⟨⟨h1, h2⟩, h3⟩, h4.symm⟩⟩

private theorem algoCandidateFinset_anti {T₁ T₂ : Finset L} (h : T₁ ⊆ T₂) :
    algoCandidateFinset T₂ ⊆ algoCandidateFinset T₁ := by
  rw [← Finset.coe_subset, coe_algoCandidateFinset, coe_algoCandidateFinset]
  exact algoCandidateS_anti (Finset.coe_subset.mpr h)

private theorem mem_foldl_stSearchStep_iff (m : ℕ) (p : Finset L × Finset L) :
    p ∈ (List.range m).foldl (stSearchStep L) ∅ ↔
      ∃ T ⊆ nonIdentityFinset L, 1 ≤ T.card ∧ T.card ≤ m ∧ (algoCandidateFinset T).Nonempty ∧
        p = (algoCandidateFinset T, T) ∧
        ∀ T' ⊆ nonIdentityFinset L, T'.card ≤ m → T ⊂ T' →
          algoCandidateFinset T' ≠ algoCandidateFinset T := by
  induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Finset.notMem_empty, false_iff]
    rintro ⟨_, _, h1, h0, _⟩; omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [stSearchStep, Finset.mem_union, Finset.mem_filter]
    rw [ih, mem_stSearchLayer_iff]
    constructor
    · rintro (⟨⟨T, hTsub, h1, hTm, hSne, rfl, hno⟩, hnot_dom⟩ | ⟨T, hTsub, hcard, hSne, rfl⟩)
      · refine ⟨T, hTsub, h1, Nat.le_succ_of_le hTm, hSne, rfl, fun T' hT'sub hT'le hTT' heq ↦ ?_⟩
        rcases Nat.of_le_succ hT'le with hle_m | hcard'
        · exact hno T' hT'sub hle_m hTT' heq
        · have hmem : (algoCandidateFinset T', T') ∈ stSearchLayer L m :=
            (mem_stSearchLayer_iff L).mpr ⟨T', hT'sub, hcard', heq ▸ hSne, rfl⟩
          exact hnot_dom _ hmem ⟨heq.symm.subset, hTT'.subset⟩
      · refine ⟨T, hTsub, by omega, by omega, hSne, rfl, fun T' _ hT'le hTT' _ ↦ ?_⟩
        have hlt : T.card < T'.card := Finset.card_lt_card hTT'; omega
    · rintro ⟨T, hTsub, h1, hTle, hSne, rfl, hno⟩
      rcases Nat.of_le_succ hTle with hTm | hcard
      · refine Or.inl ⟨⟨T, hTsub, h1, hTm, hSne, rfl,
            fun T' hT'sub hT'm hTT' ↦ hno T' hT'sub (Nat.le_succ_of_le hT'm) hTT'⟩, ?_⟩
        intro q hq ⟨hSsub, hTT'⟩
        rcases (mem_stSearchLayer_iff L).mp hq with ⟨T', hT'sub, hcard', _, rfl⟩
        have hss : T ⊂ T' := lt_of_le_of_ne hTT' (by intro heq; subst heq; omega)
        exact hno T' hT'sub (by omega) hss
          (Finset.Subset.antisymm (algoCandidateFinset_anti L hTT') hSsub)
      · exact Or.inr ⟨T, hTsub, hcard, hSne, rfl⟩

/-- Soundness and completeness of `stSearchAlgo`: `(S, T) ∈ stSearchAlgo L` if and only if
`((S : Set L), (T : Set L))` is a constrained maximal $ST$-pair of `L`. -/
theorem mem_stSearchAlgo_iff {S T : Finset L} :
    (S, T) ∈ stSearchAlgo L ↔ IsConstrainedMaximalSTPair (S : Set L) (T : Set L) := by
  rw [stSearchAlgo, mem_foldl_stSearchStep_iff, isConstrainedMaximalSTPair_iff_algoCandidateS]
  constructor
  · rintro ⟨T₀, hT₀sub, h1, _, hSne, hpair, hno⟩
    cases hpair
    refine ⟨?_, Finset.coe_nonempty.mpr (Finset.card_pos.mp h1), Finset.coe_nonempty.mpr hSne,
      coe_algoCandidateFinset T, fun T' hTT' hT'sub heq ↦ ?_⟩
    · rw [← coe_nonIdentityFinset L, Finset.coe_subset]; exact hT₀sub
    · let T'fin : Finset L := T'.toFinite.toFinset
      have hcoe : (T'fin : Set L) = T' := Set.Finite.coe_toFinset _
      have hT'fin_sub : T'fin ⊆ nonIdentityFinset L := by
        rw [← Finset.coe_subset, hcoe, coe_nonIdentityFinset]; exact hT'sub
      exact hno T'fin hT'fin_sub (Finset.card_le_card hT'fin_sub)
        (by rw [← Finset.coe_ssubset, hcoe]; exact hTT')
        (by rw [← Finset.coe_inj, coe_algoCandidateFinset, hcoe]; exact heq)
  · rintro ⟨hTsub, hTne, hSne, hSeq, hno⟩
    have hTfin_sub : T ⊆ nonIdentityFinset L := by
      rw [← Finset.coe_subset, coe_nonIdentityFinset]; exact hTsub
    have hSfin_eq : S = algoCandidateFinset T := by
      rw [← Finset.coe_inj, coe_algoCandidateFinset]; exact hSeq
    subst hSfin_eq
    refine ⟨T, hTfin_sub, Finset.card_pos.mpr (Finset.coe_nonempty.mp hTne),
      Finset.card_le_card hTfin_sub, Finset.coe_nonempty.mp hSne, rfl,
      fun T' hT'sub _ hTT' heq ↦ hno (T' : Set L) (Finset.coe_ssubset.mpr hTT') ?_ ?_⟩
    · rw [← coe_nonIdentityFinset L]; exact Finset.coe_subset.mpr hT'sub
    · rw [← coe_algoCandidateFinset, heq]

/-- Concrete constrained-search witness on `PentagonN5`:
`({.b, .a}, {.c}) ∈ stSearchAlgo PentagonN5`. -/
theorem pentagonN5_mem_stSearchAlgo_example :
    ({.b, .a}, {.c}) ∈ stSearchAlgo PentagonN5 := by
  rw [mem_stSearchAlgo_iff, isConstrainedMaximalSTPair_iff_algoCandidateS]
  refine ⟨by
      rintro x hx; rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; subst hx
      rw [mem_nonIdentityElems_iff]; decide,
    ⟨.c, by simp⟩, ⟨.b, by simp⟩, ?_, ?_⟩
  · ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_algoCandidateS_iff, mem_nonIdentityElems_iff,
      mem_maxSTDistribSet_iff, forall_eq, sup_idem, inf_idem, and_true]
    cases x <;> decide
  · intro T' ⟨hsub, hnot⟩ hT'sub heq
    have hor : PentagonN5.a ∈ T' ∨ PentagonN5.b ∈ T' := by
      by_contra! hnone; refine hnot fun z hz ↦ ?_
      have hz' := mem_nonIdentityElems_iff.mp (hT'sub hz)
      cases z <;> simp_all
    rcases hor with ha | hb
    · have hmem : PentagonN5.a ∈ algoCandidateS T' := by rw [heq]; simp
      exact (mem_algoCandidateS_iff.mp hmem).2.1 ha
    · have hmem : PentagonN5.b ∈ algoCandidateS T' := by rw [heq]; simp
      exact (mem_algoCandidateS_iff.mp hmem).2.1 hb

end ExecutableAlgorithm
end SearchAndAlgorithm

/-! ### 5. Connection to Distributive Elements (Subsection 2.6) -/

section DistributiveElements

/-- The sublattice `[A]` of `L` generated by a subset `A : Set L`. -/
def sublatticeClosure {L : Type*} [Lattice L] (A : Set L) : Sublattice L :=
  ⟨latticeClosure A, isSublattice_latticeClosure.supClosed, isSublattice_latticeClosure.infClosed⟩

@[simp] theorem coe_sublatticeClosure {L : Type*} [Lattice L] (A : Set L) :
    (sublatticeClosure A : Set L) = latticeClosure A := rfl

/-- Every generating subset `A` is contained in `sublatticeClosure A`. -/
theorem subset_sublatticeClosure {L : Type*} [Lattice L] (A : Set L) :
    A ⊆ sublatticeClosure A := subset_latticeClosure

/-- Galois insertion property of `sublatticeClosure`: `sublatticeClosure A ≤ K ↔ A ⊆ K`. -/
@[simp, grind =] theorem sublatticeClosure_le_iff {L : Type*} [Lattice L] {A : Set L}
    {K : Sublattice L} : sublatticeClosure A ≤ K ↔ A ⊆ K :=
  ⟨fun h ↦ (subset_sublatticeClosure A).trans h, fun h ↦ latticeClosure_min h K.isSublattice⟩

/-- Monotonicity of `sublatticeClosure`. -/
theorem sublatticeClosure_mono {L : Type*} [Lattice L] {A B : Set L} (h : A ⊆ B) :
    sublatticeClosure A ≤ sublatticeClosure B :=
  sublatticeClosure_le_iff.mpr (h.trans (subset_sublatticeClosure B))

private theorem isDistribLattice_of_sublattice_le {L : Type*} [Lattice L] {K₁ K₂ : Sublattice L}
    (hle : K₁ ≤ K₂) [h₂ : IsDistribLattice K₂] : IsDistribLattice K₁ :=
  isDistribLattice_iff_inf_sup_left.mpr fun x y z ↦ Subtype.ext <| by
    simpa using congr_arg Subtype.val (h₂.inf_sup_left ⟨x.1, hle x.2⟩ ⟨y.1, hle y.2⟩ ⟨z.1, hle z.2⟩)

/-- An element `a : L` is a distributive element (in Birkhoff's sense) if for every `x, y : L`,
the generated sublattice `[a, x, y]` is distributive. -/
def IsDistribElem {L : Type*} [Lattice L] (a : L) : Prop :=
  ∀ x y : L, IsDistribLattice (sublatticeClosure ({a, x, y} : Set L))

/-- Definitional characterization of `IsDistribElem`. -/
@[simp, grind =] theorem isDistribElem_iff {L : Type*} [Lattice L] {a : L} :
    IsDistribElem a ↔ ∀ x y : L, IsDistribLattice (sublatticeClosure ({a, x, y} : Set L)) :=
  Iff.rfl

/-- The set $\mathrm{Distr}\;L$ of all distributive elements of a lattice `L`. -/
def distrSet (L : Type*) [Lattice L] : Set L := {a : L | IsDistribElem a}

@[simp, grind =] theorem mem_distrSet_iff {L : Type*} [Lattice L] {a : L} :
    a ∈ distrSet L ↔ IsDistribElem a := Iff.rfl

/-- An element `a : L` is a meet-distributive element if `a ⊓ (x ⊔ y) = (a ⊓ x) ⊔ (a ⊓ y)` for all
`x, y : L`. -/
def IsMeetDistribElem {L : Type*} [Lattice L] (a : L) : Prop :=
  ∀ x y : L, a ⊓ (x ⊔ y) = (a ⊓ x) ⊔ (a ⊓ y)

@[simp, grind =] theorem isMeetDistribElem_iff {L : Type*} [Lattice L] {a : L} :
    IsMeetDistribElem a ↔ ∀ x y : L, a ⊓ (x ⊔ y) = (a ⊓ x) ⊔ (a ⊓ y) := Iff.rfl

/-- The set $\mathrm{mDistr}\;L$ of all meet-distributive elements of a lattice `L`. -/
def mDistrSet (L : Type*) [Lattice L] : Set L := {a : L | IsMeetDistribElem a}

@[simp, grind =] theorem mem_mDistrSet_iff {L : Type*} [Lattice L] {a : L} :
    a ∈ mDistrSet L ↔ IsMeetDistribElem a := Iff.rfl

/-- An element `a : L` is a join-distributive element if `a ⊔ (x ⊓ y) = (a ⊔ x) ⊓ (a ⊔ y)` for all
`x, y : L`. -/
def IsJoinDistribElem {L : Type*} [Lattice L] (a : L) : Prop :=
  ∀ x y : L, a ⊔ (x ⊓ y) = (a ⊔ x) ⊓ (a ⊔ y)

@[simp, grind =] theorem isJoinDistribElem_iff {L : Type*} [Lattice L] {a : L} :
    IsJoinDistribElem a ↔ ∀ x y : L, a ⊔ (x ⊓ y) = (a ⊔ x) ⊓ (a ⊔ y) := Iff.rfl

/-- The set $\mathrm{jDistr}\;L$ of all join-distributive elements of a lattice `L`. -/
def jDistrSet (L : Type*) [Lattice L] : Set L := {a : L | IsJoinDistribElem a}

@[simp, grind =] theorem mem_jDistrSet_iff {L : Type*} [Lattice L] {a : L} :
    a ∈ jDistrSet L ↔ IsJoinDistribElem a := Iff.rfl

/-- Every distributive element of `L` is both meet-distributive and join-distributive. -/
theorem IsDistribElem.isMeetAndJoinDistrib {L : Type*} [Lattice L] {a : L} (ha : IsDistribElem a) :
    IsMeetDistribElem a ∧ IsJoinDistribElem a := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · let hK := ha x y
    exact congr_arg Subtype.val (hK.inf_sup_left ⟨a, subset_sublatticeClosure _ (by simp)⟩
      ⟨x, subset_sublatticeClosure _ (by simp)⟩ ⟨y, subset_sublatticeClosure _ (by simp)⟩)
  · let hK := ha x y
    exact congr_arg Subtype.val (hK.sup_inf_left ⟨a, subset_sublatticeClosure _ (by simp)⟩
      ⟨x, subset_sublatticeClosure _ (by simp)⟩ ⟨y, subset_sublatticeClosure _ (by simp)⟩)

/-- Inclusion $\mathrm{Distr}\;L \subseteq \mathrm{mDistr}\;L \cap \mathrm{jDistr}\;L$. -/
theorem distrSet_subset_mDistr_inter_jDistr (L : Type*) [Lattice L] :
    distrSet L ⊆ mDistrSet L ∩ jDistrSet L := fun _ ha ↦ IsDistribElem.isMeetAndJoinDistrib ha

/-- In a distributive lattice `L`, every element is distributive (`distrSet L = Set.univ`). -/
theorem distrSet_eq_univ_of_isDistribLattice (L : Type*) [Lattice L] [IsDistribLattice L] :
    distrSet L = Set.univ := Set.eq_univ_of_forall fun _ _ _ ↦ inferInstance

private theorem botFiveSet_dichotomy {L : Type*} [Lattice L] [OrderBot L] {x y u v : L}
    (hu : u ∈ ({⊥, x ⊓ y, x, y, x ⊔ y} : Set L))
    (hv : v ∈ ({⊥, x ⊓ y, x, y, x ⊔ y} : Set L)) :
    (u ≤ v ∨ v ≤ u) ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  rcases hu with hu | hu | hu | hu | hu <;> rw [hu]
  · exact Or.inl (Or.inl bot_le)
  · rcases hv with hv | hv | hv | hv | hv <;> rw [hv]
    exacts [Or.inl (Or.inr bot_le), Or.inl (Or.inl le_rfl), Or.inl (Or.inl inf_le_left),
      Or.inl (Or.inl inf_le_right), Or.inl (Or.inl (inf_le_left.trans le_sup_left))]
  · rcases hv with hv | hv | hv | hv | hv <;> rw [hv]
    exacts [Or.inl (Or.inr bot_le), Or.inl (Or.inr inf_le_left), Or.inl (Or.inl le_rfl),
      Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl (Or.inl le_sup_left)]
  · rcases hv with hv | hv | hv | hv | hv <;> rw [hv]
    exacts [Or.inl (Or.inr bot_le), Or.inl (Or.inr inf_le_right), Or.inr (Or.inr ⟨rfl, rfl⟩),
      Or.inl (Or.inl le_rfl), Or.inl (Or.inl le_sup_right)]
  · rcases hv with hv | hv | hv | hv | hv <;> rw [hv]
    exacts [Or.inl (Or.inr bot_le), Or.inl (Or.inr (inf_le_left.trans le_sup_left)),
      Or.inl (Or.inr le_sup_left), Or.inl (Or.inr le_sup_right), Or.inl (Or.inl le_rfl)]

/-- In any lower-bounded lattice `L`, the bottom element `⊥` is a distributive element. -/
theorem bot_mem_distrSet {L : Type*} [Lattice L] [OrderBot L] : (⊥ : L) ∈ distrSet L := by
  intro x y
  let S₅ : Set L := {⊥, x ⊓ y, x, y, x ⊔ y}
  let K₅ : Sublattice L :=
    { carrier := S₅
      supClosed' := fun u hu v hv ↦ by
        rcases botFiveSet_dichotomy hu hv with (huv | hvu) | ⟨hu', hv'⟩ | ⟨hu', hv'⟩
        · exact (sup_of_le_right huv).symm ▸ hv
        · exact (sup_of_le_left hvu).symm ▸ hu
        · rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · rw [hu', hv', sup_comm]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      infClosed' := fun u hu v hv ↦ by
        rcases botFiveSet_dichotomy hu hv with (huv | hvu) | ⟨hu', hv'⟩ | ⟨hu', hv'⟩
        · exact (inf_of_le_left huv).symm ▸ hu
        · exact (inf_of_le_right hvu).symm ▸ hv
        · rw [hu', hv']; exact Or.inr (Or.inl rfl)
        · rw [hu', hv', inf_comm]; exact Or.inr (Or.inl rfl) }
  have hpair : ∀ a ∈ S₅, a ⊓ (x ⊔ y) = (a ⊓ x) ⊔ (a ⊓ y) := by
    intro a ha; rcases ha with h | h | h | h | h <;> rw [h]
    · exact (inf_sup_and_sup_inf_of_le_both bot_le bot_le).1
    · exact (inf_sup_and_sup_inf_of_le_both inf_le_left inf_le_right).1
    · rw [inf_sup_self, inf_idem, sup_inf_self]
    · rw [sup_comm x y, inf_sup_self, inf_idem, sup_comm, sup_inf_self]
    · exact (inf_sup_and_sup_inf_of_ge_both le_sup_left le_sup_right).1
  have hK₅ : IsDistribLattice K₅ := by
    rw [isDistribLattice_iff_inf_sup_left]
    intro a b c; apply Subtype.ext
    change a.1 ⊓ (b.1 ⊔ c.1) = (a.1 ⊓ b.1) ⊔ (a.1 ⊓ c.1)
    rcases botFiveSet_dichotomy b.2 c.2 with hcomp | ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exact (inf_sup_and_sup_inf_of_le_or_ge hcomp).1
    · rw [hb, hc]; exact hpair a.1 a.2
    · rw [hb, hc, sup_comm y x, sup_comm (a.1 ⊓ y) (a.1 ⊓ x)]; exact hpair a.1 a.2
  have hle : sublatticeClosure ({⊥, x, y} : Set L) ≤ K₅ := by
    rw [sublatticeClosure_le_iff]; intro z hz; rcases hz with h | h | h <;> rw [h]
    exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inl rfl)))]
  exact isDistribLattice_of_sublattice_le hle

/-- In any upper-bounded lattice `L`, the top element `⊤` is a distributive element. -/
theorem top_mem_distrSet {L : Type*} [Lattice L] [OrderTop L] : (⊤ : L) ∈ distrSet L := by
  intro x y
  have hdual : IsDistribLattice
      (sublatticeClosure ({(⊥ : Lᵒᵈ), OrderDual.toDual x, OrderDual.toDual y} : Set Lᵒᵈ)) :=
    bot_mem_distrSet (L := Lᵒᵈ) (OrderDual.toDual x) (OrderDual.toDual y)
  have hpre : OrderDual.ofDual ⁻¹' ({⊤, x, y} : Set L) =
      ({(⊥ : Lᵒᵈ), OrderDual.toDual x, OrderDual.toDual y} : Set Lᵒᵈ) := by
    ext z; cases z using OrderDual.rec; simp [OrderDual.toDual_eq_bot]
  have hmem : ∀ z : L, z ∈ sublatticeClosure ({⊤, x, y} : Set L) →
      OrderDual.toDual z ∈
        sublatticeClosure ({(⊥ : Lᵒᵈ), OrderDual.toDual x, OrderDual.toDual y} : Set Lᵒᵈ) := by
    intro z hz; change OrderDual.toDual z ∈ latticeClosure _
    rw [← hpre, ← ofDual_preimage_latticeClosure]; exact hz
  rw [isDistribLattice_iff_sup_inf_left]; intro a b c; apply Subtype.ext
  exact congr_arg (OrderDual.ofDual ∘ Subtype.val)
    (hdual.inf_sup_left ⟨OrderDual.toDual a.1, hmem a.1 a.2⟩
      ⟨OrderDual.toDual b.1, hmem b.1 b.2⟩ ⟨OrderDual.toDual c.1, hmem c.1 c.2⟩)

/-- In `PentagonN5`, the lower side-chain element `.a` (`v`) is meet-distributive but not
join-distributive (and hence not distributive). -/
theorem pentagonN5_a_mem_mDistrSet_not_jDistrSet :
    PentagonN5.a ∈ mDistrSet PentagonN5 ∧ PentagonN5.a ∉ jDistrSet PentagonN5 ∧
      PentagonN5.a ∉ distrSet PentagonN5 :=
  ⟨fun x y ↦ by cases x <;> cases y <;> decide,
    fun hj ↦ absurd (hj .b .c) (by decide),
    fun hd ↦ absurd ((IsDistribElem.isMeetAndJoinDistrib hd).2 .b .c) (by decide)⟩

/-- In `PentagonN5`, the upper side-chain element `.b` (`u`) is join-distributive but not
meet-distributive (and hence not distributive). -/
theorem pentagonN5_b_mem_jDistrSet_not_mDistrSet :
    PentagonN5.b ∈ jDistrSet PentagonN5 ∧ PentagonN5.b ∉ mDistrSet PentagonN5 ∧
      PentagonN5.b ∉ distrSet PentagonN5 :=
  ⟨fun x y ↦ by cases x <;> cases y <;> decide,
    fun hm ↦ absurd (hm .a .c) (by decide),
    fun hd ↦ absurd ((IsDistribElem.isMeetAndJoinDistrib hd).1 .a .c) (by decide)⟩

private theorem pentagonN5_sublatticeClosure_c_b_a_eq_top :
    sublatticeClosure ({.c, .b, .a} : Set PentagonN5) = ⊤ := by
  refine top_unique fun z _ ↦ ?_
  let K := sublatticeClosure ({.c, .b, .a} : Set PentagonN5)
  have hc : PentagonN5.c ∈ K := subset_sublatticeClosure _ (by simp)
  have hb : PentagonN5.b ∈ K := subset_sublatticeClosure _ (by simp)
  have ha : PentagonN5.a ∈ K := subset_sublatticeClosure _ (by simp)
  cases z
  exacts [PentagonN5.a_inf_c ▸ K.inf_mem ha hc, ha, hb, hc, PentagonN5.a_sup_c ▸ K.sup_mem ha hc]

/-- In `PentagonN5`, the isolated side element `.c` (`w`) is both meet-distributive and
join-distributive, yet fails to be a distributive element because `[{.c, .b, .a}] = PentagonN5`. -/
theorem pentagonN5_c_mem_mDistr_jDistr_not_distrSet :
    PentagonN5.c ∈ mDistrSet PentagonN5 ∧ PentagonN5.c ∈ jDistrSet PentagonN5 ∧
      PentagonN5.c ∉ distrSet PentagonN5 := by
  refine ⟨fun x y ↦ by cases x <;> cases y <;> decide,
    fun x y ↦ by cases x <;> cases y <;> decide, fun hd ↦ ?_⟩
  have hdist : IsDistribLattice (sublatticeClosure ({.c, .b, .a} : Set PentagonN5)) := hd .b .a
  rw [pentagonN5_sublatticeClosure_c_b_a_eq_top] at hdist
  exact PentagonN5.not_isDistribLattice Sublattice.topEquiv.isDistribLattice

/-- In `DiamondM3`, the atom `.a` is neither meet-distributive, nor join-distributive, nor
distributive. -/
theorem diamondM3_a_not_mem_mDistr_jDistr_distr :
    DiamondM3.a ∉ mDistrSet DiamondM3 ∧ DiamondM3.a ∉ jDistrSet DiamondM3 ∧
      DiamondM3.a ∉ distrSet DiamondM3 :=
  ⟨fun hm ↦ absurd (hm .b .c) (by decide),
    fun hj ↦ absurd (hj .b .c) (by decide),
    fun hd ↦ absurd ((IsDistribElem.isMeetAndJoinDistrib hd).1 .b .c) (by decide)⟩

/-- Every lattice `L` is `(mDistrSet L) Set.univ`-meet distributive. -/
theorem isSTMeetDistrib_mDistrSet_univ (L : Type*) [Lattice L] :
    IsSTMeetDistrib (mDistrSet L) Set.univ := fun _ hs x _ y _ ↦ hs x y

/-- Every lattice `L` is `(jDistrSet L) Set.univ`-join distributive. -/
theorem isSTJoinDistrib_jDistrSet_univ (L : Type*) [Lattice L] :
    IsSTJoinDistrib (jDistrSet L) Set.univ := fun _ hs x _ y _ ↦ hs x y

/-- Every lattice `L` is `(distrSet L) Set.univ`-distributive. -/
theorem isSTDistrib_distrSet_univ (L : Type*) [Lattice L] :
    IsSTDistrib (distrSet L) Set.univ :=
  ⟨(isSTMeetDistrib_mDistrSet_univ L).mono
      (fun _ ha ↦ (IsDistribElem.isMeetAndJoinDistrib ha).1) Set.Subset.rfl,
    (isSTJoinDistrib_jDistrSet_univ L).mono
      (fun _ ha ↦ (IsDistribElem.isMeetAndJoinDistrib ha).2) Set.Subset.rfl⟩

end DistributiveElements

/-! ### 6. Connection to Stanley's Supersolvable Lattices (Subsection 2.7) -/

section SupersolvableLattices

/-- Whenever the sublattice generated by `S ∪ T` is distributive, `L` is both $ST$-distributive and
$TS$-distributive. -/
theorem isSTDistrib_of_isDistribLattice_sublatticeClosure {L : Type*} [Lattice L] {S T : Set L}
    (h : IsDistribLattice (sublatticeClosure (S ∪ T))) :
    IsSTDistrib S T ∧ IsSTDistrib T S := by
  let K := sublatticeClosure (S ∪ T)
  have hKK := (sublattice_isDistribLattice_iff_isSTDistrib K).mp h
  exact ⟨hKK.mono (Set.subset_union_left.trans (subset_sublatticeClosure _))
      (Set.subset_union_right.trans (subset_sublatticeClosure _)),
    hKK.mono (Set.subset_union_right.trans (subset_sublatticeClosure _))
      (Set.subset_union_left.trans (subset_sublatticeClosure _))⟩

/-- A pair `(L, Δ)` is a supersolvable lattice (Stanley's SS-lattice) if `Δ` is a maximal chain of
`L` and for every chain `K` of `L`, the generated sublattice `[Δ ∪ K]` is distributive. -/
def IsSSLattice {L : Type*} [Lattice L] (Δ : Set L) : Prop :=
  IsMaxChain (· ≤ ·) Δ ∧
    ∀ K : Set L, IsChain (· ≤ ·) K → IsDistribLattice (sublatticeClosure (Δ ∪ K))

/-- Definitional equality for `IsSSLattice`. -/
theorem isSSLattice_def {L : Type*} [Lattice L] (Δ : Set L) :
    IsSSLattice Δ =
      (IsMaxChain (· ≤ ·) Δ ∧
        ∀ K : Set L, IsChain (· ≤ ·) K → IsDistribLattice (sublatticeClosure (Δ ∪ K))) := rfl

/-- Conjunctive characterization of `IsSSLattice`. -/
@[simp, grind =] theorem isSSLattice_iff {L : Type*} [Lattice L] {Δ : Set L} :
    IsSSLattice Δ ↔
      IsMaxChain (· ≤ ·) Δ ∧
        ∀ K : Set L, IsChain (· ≤ ·) K → IsDistribLattice (sublatticeClosure (Δ ∪ K)) := Iff.rfl

/-- If `(L, Δ)` is an SS-lattice, then `L` is $\Delta K$-distributive for every chain `K` of `L`. -/
theorem IsSSLattice.isSTDistrib_left {L : Type*} [Lattice L] {Δ K : Set L}
    (hΔ : IsSSLattice Δ) (hK : IsChain (· ≤ ·) K) : IsSTDistrib Δ K :=
  (isSTDistrib_of_isDistribLattice_sublatticeClosure (hΔ.2 K hK)).1

/-- If `(L, Δ)` is an SS-lattice, then `L` is $K\Delta$-distributive for every chain `K` of `L`. -/
theorem IsSSLattice.isSTDistrib_right {L : Type*} [Lattice L] {Δ K : Set L}
    (hΔ : IsSSLattice Δ) (hK : IsChain (· ≤ ·) K) : IsSTDistrib K Δ :=
  (isSTDistrib_of_isDistribLattice_sublatticeClosure (hΔ.2 K hK)).2

private theorem diamondM3_fourSet_isDistrib {u : DiamondM3} (hu : u = .b ∨ u = .c)
    {A : Set DiamondM3} (hA : A ⊆ {.bot, .a, u, .top}) :
    IsDistribLattice (sublatticeClosure A) := by
  rcases hu with rfl | rfl
  · let M : Sublattice DiamondM3 :=
      { carrier := {.bot, .a, .b, .top}
        supClosed' := by rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide
        infClosed' := by rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide }
    have hM : IsDistribLattice M := isDistribLattice_iff_inf_sup_left.mpr fun ⟨x, hx⟩ ⟨y, hy⟩
      ⟨z, hz⟩ ↦ Subtype.ext <| by
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl | rfl <;> decide
    exact isDistribLattice_of_sublattice_le (K₂ := M) (sublatticeClosure_le_iff.mpr hA)
  · let M : Sublattice DiamondM3 :=
      { carrier := {.bot, .a, .c, .top}
        supClosed' := by rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide
        infClosed' := by rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide }
    have hM : IsDistribLattice M := isDistribLattice_iff_inf_sup_left.mpr fun ⟨x, hx⟩ ⟨y, hy⟩
      ⟨z, hz⟩ ↦ Subtype.ext <| by
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl | rfl <;> decide
    exact isDistribLattice_of_sublattice_le (K₂ := M) (sublatticeClosure_le_iff.mpr hA)

/-- Non-distributive supersolvable lattice witness: `DiamondM3` with maximal chain
`Δ = {.bot, .a, .top}` is an SS-lattice. -/
theorem diamondM3_isSSLattice : IsSSLattice ({.bot, .a, .top} : Set DiamondM3) := by
  refine ⟨⟨by rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) _ <;> decide, fun T hT hsub ↦ ?_⟩,
    fun K hK ↦ ?_⟩
  · refine Set.Subset.antisymm hsub fun z hz ↦ ?_
    cases z with
    | bot => exact Or.inl rfl
    | a => exact Or.inr (Or.inl rfl)
    | top => exact Or.inr (Or.inr rfl)
    | b => exact absurd (hT (hsub (Or.inr (Or.inl rfl))) hz (by decide)) (by decide)
    | c => exact absurd (hT (hsub (Or.inr (Or.inl rfl))) hz (by decide)) (by decide)
  · by_cases hnb : DiamondM3.b ∈ K
    · have hnc : DiamondM3.c ∉ K := fun hc ↦ absurd (hK hnb hc (by decide)) (by decide)
      refine diamondM3_fourSet_isDistrib (Or.inl rfl) ?_
      rintro z (hz | hz)
      · rcases hz with rfl | rfl | rfl <;> simp
      · cases z <;> simp_all
    · refine diamondM3_fourSet_isDistrib (Or.inr rfl) ?_
      rintro z (hz | hz)
      · rcases hz with rfl | rfl | rfl <;> simp
      · cases z <;> simp_all

/-- `PentagonN5` admits no maximal chain `Δ` making `(PentagonN5, Δ)` an SS-lattice, even though
it admits nontrivial $ST$-distributive pairs. -/
theorem pentagonN5_not_isSSLattice (Δ : Set PentagonN5) : ¬ IsSSLattice Δ := by
  rintro ⟨⟨_, hmax⟩, hSS⟩
  by_cases hc : PentagonN5.c ∈ Δ
  · have hK : IsChain (· ≤ ·) ({.b, .a} : Set PentagonN5) := by
      rintro x (rfl | rfl) y (rfl | rfl) _ <;> decide
    have hdist := hSS {.b, .a} hK
    have htop : sublatticeClosure (Δ ∪ {.b, .a}) = ⊤ := by
      refine top_unique ?_; rw [← pentagonN5_sublatticeClosure_c_b_a_eq_top]
      refine sublatticeClosure_mono ?_; rintro z (rfl | rfl | rfl)
      exacts [Or.inl hc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    rw [htop] at hdist
    exact PentagonN5.not_isDistribLattice Sublattice.topEquiv.isDistribLattice
  · have hsub_side : Δ ⊆ {.bot, .a, .b, .top} := fun z hz ↦ by cases z <;> simp_all
    have hchain_full : IsChain (· ≤ ·) ({.bot, .a, .b, .top} : Set PentagonN5) := by
      rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) _ <;> decide
    have heq := hmax hchain_full hsub_side
    have hdist := hSS {.c} IsChain.singleton
    have htop : sublatticeClosure (Δ ∪ {.c}) = ⊤ := by
      refine top_unique ?_; rw [← pentagonN5_sublatticeClosure_c_b_a_eq_top]
      refine sublatticeClosure_mono ?_; rw [heq]; rintro z (rfl | rfl | rfl) <;> simp
    rw [htop] at hdist
    exact PentagonN5.not_isDistribLattice Sublattice.topEquiv.isDistribLattice

/-- Strict generality of $ST$-distributivity over SS-lattice chain generation (chain witness): in
`PentagonN5`, the chains `S = {.b, .a}` and `T = {.c, .bot}` satisfy `IsSTDistrib S T`, yet the
generated sublattice `[S ∪ T]` is all of `PentagonN5` and hence non-distributive. -/
theorem pentagonN5_chains_isSTDistrib_not_distrib_closure :
    IsChain (· ≤ ·) ({.b, .a} : Set PentagonN5) ∧
      IsChain (· ≤ ·) ({.c, .bot} : Set PentagonN5) ∧
      IsSTDistrib ({.b, .a} : Set PentagonN5) {.c, .bot} ∧
      ¬ IsDistribLattice
        (sublatticeClosure (({.b, .a} : Set PentagonN5) ∪ {.c, .bot})) := by
  refine ⟨by rintro x (rfl | rfl) y (rfl | rfl) _ <;> decide,
    by rintro x (rfl | rfl) y (rfl | rfl) _ <;> decide,
    pentagonN5_isSTDistrib_example, fun hdist ↦ ?_⟩
  have htop : sublatticeClosure (({.b, .a} : Set PentagonN5) ∪ {.c, .bot}) = ⊤ := by
    refine top_unique ?_; rw [← pentagonN5_sublatticeClosure_c_b_a_eq_top]
    refine sublatticeClosure_mono ?_; rintro z (rfl | rfl | rfl) <;> simp
  rw [htop] at hdist
  exact PentagonN5.not_isDistribLattice Sublattice.topEquiv.isDistribLattice

/-- Strict generality of $ST$-distributivity over SS-lattice chain pairs (non-chain witness): in
`DiamondM3`, `S = {.a, .b}` is not a chain and `[S ∪ T] = DiamondM3` is not distributive for
`T = {.c}`, yet `DiamondM3` is $ST$-distributive. -/
theorem diamondM3_nonchain_isSTDistrib_not_distrib_closure :
    ¬ IsChain (· ≤ ·) ({.a, .b} : Set DiamondM3) ∧
      IsSTDistrib ({.a, .b} : Set DiamondM3) {.c} ∧
      ¬ IsDistribLattice
        (sublatticeClosure (({.a, .b} : Set DiamondM3) ∪ {.c})) := by
  refine ⟨fun hch ↦ absurd (hch (Or.inl rfl) (Or.inr rfl) (by decide)) (by decide),
    diamondM3_isSTDistrib_not_symm.1, fun hdist ↦ ?_⟩
  have htop : sublatticeClosure (({.a, .b} : Set DiamondM3) ∪ {.c}) = ⊤ := by
    refine top_unique fun z _ ↦ ?_
    let K := sublatticeClosure (({.a, .b} : Set DiamondM3) ∪ {.c})
    have ha : DiamondM3.a ∈ K := subset_sublatticeClosure _ (by simp)
    have hb : DiamondM3.b ∈ K := subset_sublatticeClosure _ (by simp)
    have hc : DiamondM3.c ∈ K := subset_sublatticeClosure _ (by simp)
    cases z
    exacts [K.inf_mem ha hb, ha, hb, hc, K.sup_mem ha hb]
  rw [htop] at hdist
  exact DiamondM3.not_isDistribLattice Sublattice.topEquiv.isDistribLattice

end SupersolvableLattices

end Papers.arxiv_2312_03098
