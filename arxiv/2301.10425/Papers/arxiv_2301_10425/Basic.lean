module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi V, M S Sunitha, "k-Power Graphs of
   Finite Groups", arXiv:2301.10425 (v1), https://arxiv.org/abs/2301.10425v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.GroupTheory.PowerGraph.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.IteratedUnits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations and Edge/Connectivity Theory of $k$-Power Graphs of Finite Groups

This module formalizes the foundational definitions and the first part of Section 2 of Swathi V V
and M S Sunitha, *"k-Power Graphs of Finite Groups"* (`arXiv:2301.10425v1`), under standard Lean
axioms:

1. **Undirected and directed $k$-power graphs**:
   - `kPowerGraph G k` on any `[Monoid G]`, functorial isomorphisms `kPowerGraphIso`, and the
     spanning-subgraph inclusion `kPowerGraph_le_powerGraph` into `Group.powerGraph G`.
   - Additive cyclic specialization `cyclicKPowerGraph n k` on `ZMod n` and canonical graph
     isomorphisms `cyclicKPowerGraphIsoMultiplicative` and `cyclicKPowerGraphIsoOfIsCyclic`.
   - Directed $k$-power graphs `dirKPowerGraph G k` and `cyclicDirKPowerGraph n k`, functorial
     digraph isomorphisms, outdegree identities, and `Digraph.toSimpleGraphInclusive` bridges to
     the undirected $k$-power graphs.
   - Multiplicative order modulo $m$ (`mulOrderMod m a`) and primitive roots modulo $m$
     (`IsPrimitiveRootMod m a`), together with Euler-totient divisibility and unit-group generation.
2. **Congruence invariance, exact edge counts, concrete examples, and connectivity/diameter**:
   - Modular exponent invariance (`kPowerGraph_eq_of_modEq_natCard`, `kPowerGraph_eq_of_modEq_card`,
     `cyclicKPowerGraph_eq_of_modEq`) and the universal $|G| - 1$ edge upper bound
     (`card_edgeFinset_kPowerGraph_le_card_sub_one`).
   - Exact edge-count formulas in both `ℕ` and `ℚ` for arbitrary finite groups
     (`card_edgeFinset_kPowerGraph`, `card_edgeFinset_kPowerGraph_rat`) and for finite cyclic groups
     `ZMod n` (`card_edgeFinset_cyclicKPowerGraph`, `card_edgeFinset_cyclicKPowerGraph_rat`),
     together with evenness of element-order counts on `k₂.divisors` outside `k₁.divisors`.
   - Complete verification of the $k$-power graphs of `Equiv.Perm (Fin 3)` for $k = 2, 3, 4, 5$ and
     the star/tree structure of `cyclicKPowerGraph 4 2`.
   - Tree property of every connected finite $k$-power graph (`isTree_kPowerGraph_of_connected`,
     `isTree_cyclicKPowerGraph_of_connected`), connectedness characterizations for `ZMod n`
     (`connected_cyclicKPowerGraph_iff_exists_dvd_pow`) and arbitrary finite groups
     (`connected_kPowerGraph_iff`), and the diameter upper bound `diam_kPowerGraph_le_two_mul_sup`
     in terms of `minPowOrderDiv`.

## Main declarations

- `Papers.arxiv_2301_10425.kPowerGraph`, `Papers.arxiv_2301_10425.kPowerGraphIso`,
  `Papers.arxiv_2301_10425.kPowerGraph_le_powerGraph`
- `Papers.arxiv_2301_10425.cyclicKPowerGraph`,
  `Papers.arxiv_2301_10425.cyclicKPowerGraphIsoMultiplicative`,
  `Papers.arxiv_2301_10425.cyclicKPowerGraphIsoOfIsCyclic`
- `Papers.arxiv_2301_10425.dirKPowerGraph`, `Papers.arxiv_2301_10425.cyclicDirKPowerGraph`,
  `Papers.arxiv_2301_10425.toSimpleGraphInclusive_dirKPowerGraph`,
  `Papers.arxiv_2301_10425.toSimpleGraphInclusive_cyclicDirKPowerGraph`
- `Papers.arxiv_2301_10425.mulOrderMod`, `Papers.arxiv_2301_10425.IsPrimitiveRootMod`,
  `Papers.arxiv_2301_10425.isPrimitiveRootMod_iff_zpowers_eq_top`,
  `Papers.arxiv_2301_10425.isPrimitiveRootMod_iff_isPrimitiveRootUnit`
- `Papers.arxiv_2301_10425.kPowerGraph_eq_of_modEq_card`,
  `Papers.arxiv_2301_10425.cyclicKPowerGraph_eq_of_modEq`,
  `Papers.arxiv_2301_10425.card_edgeFinset_kPowerGraph_le_card_sub_one`
- `Papers.arxiv_2301_10425.even_card_orderOf_eq_of_dvd_gcd_sq_sub_one`,
  `Papers.arxiv_2301_10425.card_edgeFinset_kPowerGraph`,
  `Papers.arxiv_2301_10425.card_edgeFinset_kPowerGraph_rat`,
  `Papers.arxiv_2301_10425.card_edgeFinset_cyclicKPowerGraph`,
  `Papers.arxiv_2301_10425.card_edgeFinset_cyclicKPowerGraph_rat`
- `Papers.arxiv_2301_10425.card_edgeFinset_kPowerGraph_perm_fin_three_two`,
  `Papers.arxiv_2301_10425.card_edgeFinset_kPowerGraph_perm_fin_three_three`,
  `Papers.arxiv_2301_10425.card_edgeFinset_kPowerGraph_perm_fin_three_four`,
  `Papers.arxiv_2301_10425.card_edgeFinset_kPowerGraph_perm_fin_three_five`,
  `Papers.arxiv_2301_10425.cyclicKPowerGraph_four_two_eq_starGraph`,
  `Papers.arxiv_2301_10425.isTree_cyclicKPowerGraph_four_two`
- `Papers.arxiv_2301_10425.isTree_kPowerGraph_of_connected`,
  `Papers.arxiv_2301_10425.connected_cyclicKPowerGraph_iff_exists_dvd_pow`,
  `Papers.arxiv_2301_10425.isTree_cyclicKPowerGraph_of_connected`,
  `Papers.arxiv_2301_10425.connected_kPowerGraph_iff`, `Papers.arxiv_2301_10425.minPowOrderDiv`,
  `Papers.arxiv_2301_10425.dist_one_le_minPowOrderDiv`,
  `Papers.arxiv_2301_10425.ediam_kPowerGraph_le_two_mul_sup`,
  `Papers.arxiv_2301_10425.diam_kPowerGraph_le_two_mul_sup`,
  `Papers.arxiv_2301_10425.kPowerGraph_zmod_eight_two_benchmark`

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 96–104`, `500`): `kPowerGraph`, `kPowerGraph_le_powerGraph`,
    `cyclicKPowerGraph`, `dirKPowerGraph`, `cyclicDirKPowerGraph`,
    `toSimpleGraphInclusive_dirKPowerGraph`, `toSimpleGraphInclusive_cyclicDirKPowerGraph`.
  - Section 1 (`line 113`): `mulOrderMod`, `mulOrderMod_pos`, `pow_mulOrderMod_modEq_one`,
    `mulOrderMod_le_of_pow_modEq_one`, `mulOrderMod_dvd_iff_pow_modEq_one`,
    `mulOrderMod_dvd_totient`, `IsPrimitiveRootMod`, `isPrimitiveRootMod_iff_zpowers_eq_top`,
    `isPrimitiveRootMod_iff_isPrimitiveRootUnit`.
  - Section 2 (`line 118`): `kPowerGraph_eq_of_modEq_natCard`, `kPowerGraph_eq_of_modEq_card`,
    `cyclicKPowerGraph_eq_of_modEq`, `card_edgeFinset_kPowerGraph_le_card_sub_one`.
  - Section 2, Theorem 1 (`lines 119–125`): `even_card_orderOf_eq_of_dvd_gcd_sq_sub_one`,
    `card_edgeFinset_kPowerGraph`, `card_edgeFinset_kPowerGraph_rat`.
  - Section 2, Corollary 2 (`lines 127–129`): `card_edgeFinset_cyclicKPowerGraph`,
    `card_edgeFinset_cyclicKPowerGraph_rat`.
  - Section 2, Example 1 & Figures 1–4 (`lines 131–316`):
    `card_edgeFinset_kPowerGraph_perm_fin_three_two`, `kPowerGraph_perm_fin_three_two_adj_iff`,
    `not_connected_kPowerGraph_perm_fin_three_two`,
    `card_edgeFinset_kPowerGraph_perm_fin_three_three`, `kPowerGraph_perm_fin_three_three_adj_iff`,
    `not_connected_kPowerGraph_perm_fin_three_three`,
    `card_edgeFinset_kPowerGraph_perm_fin_three_four`, `kPowerGraph_perm_fin_three_four_adj_iff`,
    `not_connected_kPowerGraph_perm_fin_three_four`,
    `card_edgeFinset_kPowerGraph_perm_fin_three_five`, `kPowerGraph_perm_fin_three_five_adj_iff`,
    `not_connected_kPowerGraph_perm_fin_three_five`.
  - Section 2, Example 2 & Figure 5 (`lines 318–340`): `cyclicKPowerGraph_four_two_eq_starGraph`,
    `isTree_cyclicKPowerGraph_four_two`, `card_edgeFinset_cyclicKPowerGraph_four_two`.
  - Section 2, Proposition 3 (`lines 344–346`) & `line 413`:
    `connected_cyclicKPowerGraph_iff_exists_dvd_pow`, `isTree_cyclicKPowerGraph_of_connected`,
    `isTree_kPowerGraph_of_connected`.
  - Section 2, Theorem 4 (`lines 349–354`): `connected_kPowerGraph_iff`, `minPowOrderDiv`,
    `dist_one_le_minPowOrderDiv`, `ediam_kPowerGraph_le_two_mul_sup`,
    `diam_kPowerGraph_le_two_mul_sup`, `kPowerGraph_zmod_eight_two_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10425

open Finset

/-! ### Undirected $k$-Power Graphs of Monoids and Groups -/

section KPowerGraph

/-- The $k$-power graph of a monoid `G`: distinct vertices `x` and `y` are adjacent if and only if
`x ^ k = y` or `y ^ k = x`. -/
def kPowerGraph (G : Type*) [Monoid G] (k : ℕ) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x ^ k = y ∨ y ^ k = x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `kPowerGraph`. -/
lemma kPowerGraph_def (G : Type*) [Monoid G] (k : ℕ) :
    kPowerGraph G k =
      { Adj := fun x y ↦ x ≠ y ∧ (x ^ k = y ∨ y ^ k = x)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem kPowerGraph_adj {G : Type*} [Monoid G] {k : ℕ} {x y : G} :
    (kPowerGraph G k).Adj x y ↔ x ≠ y ∧ (x ^ k = y ∨ y ^ k = x) := Iff.rfl

instance instDecidableRelKPowerGraphAdj {G : Type*} [Monoid G] [DecidableEq G] {k : ℕ} :
    DecidableRel (kPowerGraph G k).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (x ^ k = y ∨ y ^ k = x)))

/-- Whenever `x ^ k ≠ x`, `x` is adjacent to `x ^ k` in `kPowerGraph G k`. -/
theorem kPowerGraph_adj_pow_self {G : Type*} [Monoid G] {k : ℕ} {x : G} (h : x ^ k ≠ x) :
    (kPowerGraph G k).Adj x (x ^ k) := ⟨h.symm, .inl rfl⟩

/-- The $0$-power graph of any monoid `G` is the star graph centered at `1`. -/
theorem kPowerGraph_zero_eq_starGraph (G : Type*) [Monoid G] :
    kPowerGraph G 0 = SimpleGraph.starGraph (1 : G) := by
  ext x y; simp [SimpleGraph.starGraph_adj, pow_zero, eq_comm, or_comm]

/-- The $1$-power graph of any monoid `G` is the empty graph `⊥`. -/
theorem kPowerGraph_one (G : Type*) [Monoid G] : kPowerGraph G 1 = ⊥ := by
  ext x y
  simp only [kPowerGraph_adj, pow_one, SimpleGraph.bot_adj, iff_false, not_and]
  rintro hne (h | h); exacts [hne h, hne h.symm]

/-- A multiplicative equivalence `e : G ≃* H` induces an isomorphism of $k$-power graphs. -/
def kPowerGraphIso {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) (k : ℕ) :
    kPowerGraph G k ≃g kPowerGraph H k where
  toEquiv := e.toEquiv
  map_rel_iff' := by intro x y; simp [kPowerGraph_adj, ← map_pow, e.injective.eq_iff]

/-- Definitional expansion of the underlying map of `kPowerGraphIso`. -/
lemma kPowerGraphIso_def {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) (k : ℕ) :
    (kPowerGraphIso e k : G → H) = e := rfl

@[simp, grind =]
theorem kPowerGraphIso_apply {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) (k : ℕ) (x : G) :
    kPowerGraphIso e k x = e x := rfl

@[simp, grind =]
theorem kPowerGraphIso_symm_apply {G H : Type*} [Monoid G] [Monoid H]
    (e : G ≃* H) (k : ℕ) (y : H) : (kPowerGraphIso e k).symm y = e.symm y := rfl

@[simp]
theorem kPowerGraphIso_refl (G : Type*) [Monoid G] (k : ℕ) :
    kPowerGraphIso (MulEquiv.refl G) k = SimpleGraph.Iso.refl := rfl

@[simp]
theorem kPowerGraphIso_symm {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) (k : ℕ) :
    kPowerGraphIso e.symm k = (kPowerGraphIso e k).symm := rfl

theorem kPowerGraphIso_trans {G H K : Type*} [Monoid G] [Monoid H] [Monoid K]
    (e₁ : G ≃* H) (e₂ : H ≃* K) (k : ℕ) :
    kPowerGraphIso (e₁.trans e₂) k = (kPowerGraphIso e₁ k).trans (kPowerGraphIso e₂ k) := rfl

/-- For any group `G` and natural number `k`, `kPowerGraph G k` is a spanning subgraph of the
power graph `Group.powerGraph G`. -/
theorem kPowerGraph_le_powerGraph {G : Type*} [Group G] {k : ℕ} :
    kPowerGraph G k ≤ Group.powerGraph G := by
  intro x y h
  rcases h.2 with rfl | rfl
  · exact ⟨h.1, .inr (Subgroup.npow_mem_zpowers x k)⟩
  · exact ⟨h.1, .inl (Subgroup.npow_mem_zpowers y k)⟩

/-- For `1 ≤ k` and an element `x` of a group `G`, `x ^ k = x` if and only if
`orderOf x ∣ k - 1`. -/
theorem pow_eq_self_iff_orderOf_dvd_sub_one {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k) {x : G} :
    x ^ k = x ↔ orderOf x ∣ k - 1 := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [orderOf_dvd_iff_pow_eq_one]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← hk_eq, pow_succ, h, one_mul]⟩
  calc
    x ^ (k - 1) = x ^ (k - 1) * x * x⁻¹ := by simp
    _ = x ^ k * x⁻¹ := by rw [← pow_succ, hk_eq]
    _ = x * x⁻¹ := by rw [h]
    _ = 1 := mul_inv_cancel x

/-- For `1 ≤ k` and an element `x` of a group `G`, `(x ^ k) ^ k = x` if and only if
`orderOf x ∣ k ^ 2 - 1`. -/
theorem pow_pow_eq_self_iff_orderOf_dvd_sq_sub_one {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    {x : G} : (x ^ k) ^ k = x ↔ orderOf x ∣ k ^ 2 - 1 := by
  rw [← pow_mul, ← sq]
  exact pow_eq_self_iff_orderOf_dvd_sub_one (by nlinarith)

end KPowerGraph

/-! ### Additive Cyclic $k$-Power Graphs on `ZMod n` -/

section CyclicKPowerGraph

/-- The additive $k$-power graph on the canonical cyclic group `ZMod n`: distinct elements
`x, y : ZMod n` are adjacent if and only if `k • x = y` or `k • y = x`. -/
def cyclicKPowerGraph (n k : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ (k • x = y ∨ k • y = x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `cyclicKPowerGraph`. -/
lemma cyclicKPowerGraph_def (n k : ℕ) :
    cyclicKPowerGraph n k =
      { Adj := fun x y ↦ x ≠ y ∧ (k • x = y ∨ k • y = x)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem cyclicKPowerGraph_adj {n k : ℕ} {x y : ZMod n} :
    (cyclicKPowerGraph n k).Adj x y ↔ x ≠ y ∧ (k • x = y ∨ k • y = x) := Iff.rfl

/-- Ring-multiplication characterization of adjacency in `cyclicKPowerGraph n k`. -/
theorem cyclicKPowerGraph_adj_mul {n k : ℕ} {x y : ZMod n} :
    (cyclicKPowerGraph n k).Adj x y ↔ x ≠ y ∧ ((k : ZMod n) * x = y ∨ (k : ZMod n) * y = x) := by
  simp [cyclicKPowerGraph_adj, nsmul_eq_mul]

instance instDecidableRelCyclicKPowerGraphAdj {n k : ℕ} :
    DecidableRel (cyclicKPowerGraph n k).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (k • x = y ∨ k • y = x)))

/-- Canonical graph isomorphism between `cyclicKPowerGraph n k` on `ZMod n` and
`kPowerGraph (Multiplicative (ZMod n)) k`. -/
def cyclicKPowerGraphIsoMultiplicative (n k : ℕ) :
    cyclicKPowerGraph n k ≃g kPowerGraph (Multiplicative (ZMod n)) k where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := by intro x y; simp [kPowerGraph_adj, cyclicKPowerGraph_adj, ← ofAdd_nsmul]

/-- Definitional expansion of the underlying map of `cyclicKPowerGraphIsoMultiplicative`. -/
lemma cyclicKPowerGraphIsoMultiplicative_def (n k : ℕ) :
    (cyclicKPowerGraphIsoMultiplicative n k : ZMod n → Multiplicative (ZMod n)) =
      Multiplicative.ofAdd := rfl

@[simp, grind =]
theorem cyclicKPowerGraphIsoMultiplicative_apply (n k : ℕ) (x : ZMod n) :
    cyclicKPowerGraphIsoMultiplicative n k x = Multiplicative.ofAdd x := rfl

@[simp, grind =]
theorem cyclicKPowerGraphIsoMultiplicative_symm_apply
    (n k : ℕ) (x : Multiplicative (ZMod n)) :
    (cyclicKPowerGraphIsoMultiplicative n k).symm x = Multiplicative.toAdd x := rfl

/-- Graph isomorphism from `cyclicKPowerGraph (Nat.card G) k` to `kPowerGraph G k` for any
cyclic group `G`. -/
noncomputable def cyclicKPowerGraphIsoOfIsCyclic (G : Type*) [Group G] [IsCyclic G] (k : ℕ) :
    cyclicKPowerGraph (Nat.card G) k ≃g kPowerGraph G k :=
  (cyclicKPowerGraphIsoMultiplicative (Nat.card G) k).trans
    (kPowerGraphIso (zmodCyclicMulEquiv ‹IsCyclic G›) k)

/-- For `1 ≤ k` and `x` in an additive group `A`, `k • x = x` if and only if
`addOrderOf x ∣ k - 1`. -/
theorem nsmul_eq_self_iff_addOrderOf_dvd_sub_one {A : Type*} [AddGroup A] {k : ℕ} (hk : 1 ≤ k)
    {x : A} : k • x = x ↔ addOrderOf x ∣ k - 1 := by
  simpa [← ofAdd_nsmul, orderOf_ofAdd_eq_addOrderOf] using
    pow_eq_self_iff_orderOf_dvd_sub_one (G := Multiplicative A) hk (x := Multiplicative.ofAdd x)

end CyclicKPowerGraph

/-! ### Directed $k$-Power Graphs -/

section DirKPowerGraph

/-- The directed $k$-power graph of a monoid `G`: there is an arc from `a` to `b` if and only if
`b = a ^ k`. -/
def dirKPowerGraph (G : Type*) [Monoid G] (k : ℕ) : Digraph G where
  Adj a b := b = a ^ k

/-- Definitional expansion of `dirKPowerGraph`. -/
lemma dirKPowerGraph_def (G : Type*) [Monoid G] (k : ℕ) :
    dirKPowerGraph G k = ⟨fun a b ↦ b = a ^ k⟩ := rfl

@[simp, grind =]
theorem dirKPowerGraph_adj {G : Type*} [Monoid G] {k : ℕ} {a b : G} :
    (dirKPowerGraph G k).Adj a b ↔ b = a ^ k := Iff.rfl

instance instDecidableRelDirKPowerGraphAdj {G : Type*} [Monoid G] [DecidableEq G] {k : ℕ} :
    DecidableRel (dirKPowerGraph G k).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (b = a ^ k))

/-- A multiplicative equivalence `e : G ≃* H` induces a digraph isomorphism between directed
$k$-power graphs. -/
def dirKPowerGraphIso {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) (k : ℕ) :
    (dirKPowerGraph G k).Iso (dirKPowerGraph H k) where
  toEquiv := e.toEquiv
  map_rel_iff' := by intro a b; simp [dirKPowerGraph_adj, ← map_pow, e.injective.eq_iff]

@[simp, grind =]
theorem dirKPowerGraphIso_apply {G H : Type*} [Monoid G] [Monoid H]
    (e : G ≃* H) (k : ℕ) (x : G) : dirKPowerGraphIso e k x = e x := rfl

@[simp, grind =]
theorem dirKPowerGraphIso_symm_apply {G H : Type*} [Monoid G] [Monoid H]
    (e : G ≃* H) (k : ℕ) (y : H) : (dirKPowerGraphIso e k).symm y = e.symm y := rfl

/-- The inclusive underlying simple graph of `dirKPowerGraph G k` is `kPowerGraph G k`. -/
@[simp]
theorem toSimpleGraphInclusive_dirKPowerGraph (G : Type*) [Monoid G] (k : ℕ) :
    (dirKPowerGraph G k).toSimpleGraphInclusive = kPowerGraph G k := by
  ext x y; simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, eq_comm]

/-- Every vertex in `dirKPowerGraph G k` on a finite monoid `G` has outdegree `1`. -/
@[simp]
theorem outDegree_dirKPowerGraph {G : Type*} [Monoid G] [Fintype G] (k : ℕ) (a : G) :
    (dirKPowerGraph G k).outDegree a = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  exact Finset.card_eq_one.mpr ⟨a ^ k, by ext x; simp⟩

/-- The additive directed $k$-power graph on `ZMod n`: there is an arc from `a` to `b` if and only
if `b = k • a`. -/
def cyclicDirKPowerGraph (n k : ℕ) : Digraph (ZMod n) where
  Adj a b := b = k • a

/-- Definitional expansion of `cyclicDirKPowerGraph`. -/
lemma cyclicDirKPowerGraph_def (n k : ℕ) :
    cyclicDirKPowerGraph n k = ⟨fun a b ↦ b = k • a⟩ := rfl

@[simp, grind =]
theorem cyclicDirKPowerGraph_adj {n k : ℕ} {a b : ZMod n} :
    (cyclicDirKPowerGraph n k).Adj a b ↔ b = k • a := Iff.rfl

/-- Ring-multiplication characterization of arcs in `cyclicDirKPowerGraph n k`. -/
theorem cyclicDirKPowerGraph_adj_mul {n k : ℕ} {a b : ZMod n} :
    (cyclicDirKPowerGraph n k).Adj a b ↔ b = (k : ZMod n) * a := by
  simp [cyclicDirKPowerGraph_adj, nsmul_eq_mul]

instance instDecidableRelCyclicDirKPowerGraphAdj {n k : ℕ} :
    DecidableRel (cyclicDirKPowerGraph n k).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (b = k • a))

/-- Canonical digraph isomorphism between `cyclicDirKPowerGraph n k` and
`dirKPowerGraph (Multiplicative (ZMod n)) k`. -/
def cyclicDirKPowerGraphIsoMultiplicative (n k : ℕ) :
    (cyclicDirKPowerGraph n k).Iso (dirKPowerGraph (Multiplicative (ZMod n)) k) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := by intro a b; simp [dirKPowerGraph_adj, cyclicDirKPowerGraph_adj, ← ofAdd_nsmul]

/-- Definitional expansion of the underlying map of `cyclicDirKPowerGraphIsoMultiplicative`. -/
lemma cyclicDirKPowerGraphIsoMultiplicative_def (n k : ℕ) :
    (cyclicDirKPowerGraphIsoMultiplicative n k : ZMod n → Multiplicative (ZMod n)) =
      Multiplicative.ofAdd := rfl

@[simp, grind =]
theorem cyclicDirKPowerGraphIsoMultiplicative_apply (n k : ℕ) (x : ZMod n) :
    cyclicDirKPowerGraphIsoMultiplicative n k x = Multiplicative.ofAdd x := rfl

@[simp, grind =]
theorem cyclicDirKPowerGraphIsoMultiplicative_symm_apply
    (n k : ℕ) (x : Multiplicative (ZMod n)) :
    (cyclicDirKPowerGraphIsoMultiplicative n k).symm x = Multiplicative.toAdd x := rfl

/-- The inclusive underlying simple graph of `cyclicDirKPowerGraph n k` is
`cyclicKPowerGraph n k`. -/
@[simp]
theorem toSimpleGraphInclusive_cyclicDirKPowerGraph (n k : ℕ) :
    (cyclicDirKPowerGraph n k).toSimpleGraphInclusive = cyclicKPowerGraph n k := by
  ext x y; simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, eq_comm]

/-- Every vertex in `cyclicDirKPowerGraph n k` (for `n ≠ 0`) has outdegree `1`. -/
@[simp]
theorem outDegree_cyclicDirKPowerGraph (n k : ℕ) [NeZero n] (a : ZMod n) :
    (cyclicDirKPowerGraph n k).outDegree a = 1 := by
  rw [Digraph.outDegree_eq_card_filter]
  exact Finset.card_eq_one.mpr ⟨k • a, by ext x; simp⟩

end DirKPowerGraph

/-! ### Multiplicative Order Modulo $m$ and Primitive Roots -/

section MulOrderMod

/-- The multiplicative order $\mathrm{ord}_m(a)$ of `a` modulo `m`, defined as the multiplicative
order `orderOf (a : ZMod m)`. -/
noncomputable def mulOrderMod (m a : ℕ) : ℕ := orderOf (a : ZMod m)

/-- Definitional expansion of `mulOrderMod`. -/
lemma mulOrderMod_def (m a : ℕ) : mulOrderMod m a = orderOf (a : ZMod m) := rfl

@[simp]
theorem mulOrderMod_eq_orderOf (m a : ℕ) : mulOrderMod m a = orderOf (a : ZMod m) := rfl

/-- When `a` is coprime to `m`, `mulOrderMod m a` agrees with the group-theoretic order of the
unit `ZMod.unitOfCoprime a h` in `(ZMod m)ˣ`. -/
theorem mulOrderMod_eq_orderOf_unitOfCoprime {m a : ℕ} (h : Nat.Coprime a m) :
    mulOrderMod m a = orderOf (ZMod.unitOfCoprime a h) := by
  rw [mulOrderMod_def, ← ZMod.coe_unitOfCoprime a h, orderOf_units]

/-- If `a` is coprime to `m`, then `0 < mulOrderMod m a`. -/
theorem mulOrderMod_pos {m a : ℕ} (h : Nat.Coprime a m) : 0 < mulOrderMod m a := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl : a = 1 := (Nat.coprime_zero_right a).mp h; simp
  · have : NeZero m := ⟨hm⟩
    rw [mulOrderMod_eq_orderOf_unitOfCoprime h]; exact orderOf_pos (ZMod.unitOfCoprime a h)

/-- Divisibility characterization of `mulOrderMod m a`: `mulOrderMod m a ∣ l` if and only if
`a ^ l ≡ 1 [MOD m]`. -/
theorem mulOrderMod_dvd_iff_pow_modEq_one {m a l : ℕ} :
    mulOrderMod m a ∣ l ↔ a ^ l ≡ 1 [MOD m] := by
  rw [mulOrderMod_def, orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow, ← Nat.cast_one,
    ZMod.natCast_eq_natCast_iff]

/-- Raising `a` to `mulOrderMod m a` yields `1` modulo `m`. -/
theorem pow_mulOrderMod_modEq_one {m a : ℕ} : a ^ mulOrderMod m a ≡ 1 [MOD m] :=
  mulOrderMod_dvd_iff_pow_modEq_one.mp dvd_rfl

/-- Minimality of `mulOrderMod m a`: if `0 < l` and `a ^ l ≡ 1 [MOD m]`, then
`mulOrderMod m a ≤ l`. -/
theorem mulOrderMod_le_of_pow_modEq_one {m a l : ℕ} (hl : 0 < l) (hmod : a ^ l ≡ 1 [MOD m]) :
    mulOrderMod m a ≤ l :=
  Nat.le_of_dvd hl (mulOrderMod_dvd_iff_pow_modEq_one.mpr hmod)

/-- By Euler's theorem, if `a` is coprime to `m`, then `mulOrderMod m a` divides `m.totient`. -/
theorem mulOrderMod_dvd_totient {m a : ℕ} (h : Nat.Coprime a m) :
    mulOrderMod m a ∣ m.totient := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have : NeZero m := ⟨hm⟩
    rw [mulOrderMod_eq_orderOf_unitOfCoprime h, ← ZMod.card_units_eq_totient m]
    exact orderOf_dvd_card

/-- If `a` is coprime to `m`, `mulOrderMod m a` is the least positive integer `l` satisfying
`a ^ l ≡ 1 [MOD m]`. -/
theorem mulOrderMod_eq_sInf {m a : ℕ} (h : Nat.Coprime a m) :
    mulOrderMod m a = sInf {l : ℕ | 0 < l ∧ a ^ l ≡ 1 [MOD m]} := by
  have hmem : mulOrderMod m a ∈ {l : ℕ | 0 < l ∧ a ^ l ≡ 1 [MOD m]} :=
    ⟨mulOrderMod_pos h, pow_mulOrderMod_modEq_one⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  obtain ⟨hpos, hmod⟩ := Nat.sInf_mem ⟨mulOrderMod m a, hmem⟩
  exact mulOrderMod_le_of_pow_modEq_one hpos hmod

/-- A natural number `a` is a primitive root modulo `m` if `a` is coprime to `m` and its
multiplicative order modulo `m` equals Euler's totient `m.totient`. -/
def IsPrimitiveRootMod (m a : ℕ) : Prop :=
  Nat.Coprime a m ∧ mulOrderMod m a = m.totient

/-- Definitional expansion of `IsPrimitiveRootMod`. -/
lemma isPrimitiveRootMod_def (m a : ℕ) :
    IsPrimitiveRootMod m a ↔ Nat.Coprime a m ∧ mulOrderMod m a = m.totient := Iff.rfl

@[simp, grind =]
theorem isPrimitiveRootMod_iff {m a : ℕ} :
    IsPrimitiveRootMod m a ↔ Nat.Coprime a m ∧ mulOrderMod m a = m.totient := Iff.rfl

/-- Every natural number is trivially a primitive root modulo `1`. -/
theorem isPrimitiveRootMod_one (a : ℕ) : IsPrimitiveRootMod 1 a := by
  refine ⟨Nat.coprime_one_right a, ?_⟩
  rw [mulOrderMod_def, Nat.totient_one, Subsingleton.elim ((a : ℕ) : ZMod 1) 1, orderOf_one]

/-- For nonzero `m` and `a` coprime to `m`, `a` is a primitive root modulo `m` if and only if
`ZMod.unitOfCoprime a h` generates the unit group `(ZMod m)ˣ`. -/
theorem isPrimitiveRootMod_iff_zpowers_eq_top {m a : ℕ} [NeZero m] (h : Nat.Coprime a m) :
    IsPrimitiveRootMod m a ↔ Subgroup.zpowers (ZMod.unitOfCoprime a h) = ⊤ := by
  rw [isPrimitiveRootMod_iff, and_iff_right h, mulOrderMod_eq_orderOf_unitOfCoprime h,
    ← ZMod.card_units_eq_totient m, ← Nat.card_zpowers, ← Nat.card_eq_fintype_card]
  refine ⟨fun hcard ↦ SetLike.coe_injective ?_, fun htop ↦ by rw [htop, Subgroup.card_top]⟩
  exact Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) (Set.subset_univ _)
    (by simpa [Nat.card_eq_fintype_card] using hcard.ge)

/-- For nonzero `m` and `a` coprime to `m`, `IsPrimitiveRootMod m a` coincides with
`PaperLib.ZMod.IsPrimitiveRootUnit m` on `ZMod.unitOfCoprime a h`. -/
theorem isPrimitiveRootMod_iff_isPrimitiveRootUnit {m a : ℕ} [NeZero m]
    (h : Nat.Coprime a m) :
    IsPrimitiveRootMod m a ↔ PaperLib.ZMod.IsPrimitiveRootUnit m (ZMod.unitOfCoprime a h) := by
  rw [isPrimitiveRootMod_iff_zpowers_eq_top h, PaperLib.ZMod.isPrimitiveRootUnit_def]

end MulOrderMod

/-! ### Modular Exponent Invariance and Universal $|G| - 1$ Edge Bound -/

section CongruenceAndEdgeBound

/-- If `k₁ ≡ k₂ [MOD Nat.card G]`, then `kPowerGraph G k₁ = kPowerGraph G k₂`. -/
theorem kPowerGraph_eq_of_modEq_natCard {G : Type*} [Group G] {k₁ k₂ : ℕ}
    (h : k₁ ≡ k₂ [MOD Nat.card G]) : kPowerGraph G k₁ = kPowerGraph G k₂ := by
  have hpow : ∀ x : G, x ^ k₁ = x ^ k₂ := fun x ↦ by
    rw [← pow_mod_natCard x k₁, ← pow_mod_natCard x k₂, h]
  ext x y; simp [hpow]

/-- For a finite group `G`, if `k₁ ≡ k₂ [MOD Fintype.card G]`, then
`kPowerGraph G k₁ = kPowerGraph G k₂`. -/
theorem kPowerGraph_eq_of_modEq_card {G : Type*} [Group G] [Fintype G] {k₁ k₂ : ℕ}
    (h : k₁ ≡ k₂ [MOD Fintype.card G]) : kPowerGraph G k₁ = kPowerGraph G k₂ := by
  rw [← Nat.card_eq_fintype_card] at h; exact kPowerGraph_eq_of_modEq_natCard h

/-- Reducing `k` modulo `Nat.card G` leaves `kPowerGraph G k` unchanged. -/
theorem kPowerGraph_mod_natCard (G : Type*) [Group G] (k : ℕ) :
    kPowerGraph G (k % Nat.card G) = kPowerGraph G k :=
  kPowerGraph_eq_of_modEq_natCard (Nat.mod_modEq k (Nat.card G))

/-- If `k₁ ≡ k₂ [MOD n]`, then `cyclicKPowerGraph n k₁ = cyclicKPowerGraph n k₂`. -/
theorem cyclicKPowerGraph_eq_of_modEq {n k₁ k₂ : ℕ} (h : k₁ ≡ k₂ [MOD n]) :
    cyclicKPowerGraph n k₁ = cyclicKPowerGraph n k₂ := by
  have hcast : (k₁ : ZMod n) = (k₂ : ZMod n) := (ZMod.natCast_eq_natCast_iff k₁ k₂ n).mpr h
  ext x y; simp only [cyclicKPowerGraph_adj_mul, hcast]

/-- Reducing `k` modulo `n` leaves `cyclicKPowerGraph n k` unchanged. -/
theorem cyclicKPowerGraph_mod (n k : ℕ) :
    cyclicKPowerGraph n (k % n) = cyclicKPowerGraph n k :=
  cyclicKPowerGraph_eq_of_modEq (Nat.mod_modEq k n)

private lemma edgeFinset_kPowerGraph_eq_image {G : Type*} [Monoid G] [Fintype G] [DecidableEq G]
    (k : ℕ) : (kPowerGraph G k).edgeFinset =
      ({x : G | x ^ k ≠ x} : Finset G).image (fun x ↦ s(x, x ^ k)) := by
  ext e; induction e using Sym2.ind with | h u v => ?_
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, kPowerGraph_adj, mem_image,
    mem_filter, mem_univ, true_and, Sym2.eq_iff]
  refine ⟨fun ⟨hne, hor⟩ ↦ ?_, ?_⟩
  · rcases hor with rfl | rfl; exacts [⟨u, hne.symm, .inl ⟨rfl, rfl⟩⟩, ⟨v, hne, .inr ⟨rfl, rfl⟩⟩]
  · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [⟨hx.symm, .inl rfl⟩, ⟨hx, .inr rfl⟩]

/-- The number of edges in the $k$-power graph of any finite group `G` is at most
`Fintype.card G - 1`. -/
theorem card_edgeFinset_kPowerGraph_le_card_sub_one {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (k : ℕ) : #(kPowerGraph G k).edgeFinset ≤ Fintype.card G - 1 := by
  rw [edgeFinset_kPowerGraph_eq_image]
  have hsub : ({x : G | x ^ k ≠ x} : Finset G) ⊆ Finset.univ.erase 1 := fun x hx ↦
    mem_erase.mpr ⟨by rintro rfl; exact (mem_filter.mp hx).2 (one_pow k), mem_univ x⟩
  exact card_image_le.trans ((card_le_card hsub).trans_eq (card_erase_of_mem (mem_univ 1)))

/-- `Set.ncard` formulation of the $|G| - 1$ edge upper bound on any finite group `G`. -/
theorem ncard_edgeSet_kPowerGraph_le_natCard_sub_one {G : Type*} [Group G] [Finite G] (k : ℕ) :
    (kPowerGraph G k).edgeSet.ncard ≤ Nat.card G - 1 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [← (kPowerGraph G k).coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  exact card_edgeFinset_kPowerGraph_le_card_sub_one k

end CongruenceAndEdgeBound

/-! ### Exact Edge Count of $k$-Power Graphs (General Finite Groups and `ZMod n`) -/

section ExactEdgeCount

private lemma card_eq_two_mul_card_image_sym2 {α : Type*} [DecidableEq α] (T : Finset α)
    (g : α → α) (hg_mem : ∀ x ∈ T, g x ∈ T) (hg_inv : ∀ x ∈ T, g (g x) = x)
    (hg_ne : ∀ x ∈ T, g x ≠ x) : #T = 2 * #(T.image (fun x ↦ s(x, g x))) := by
  let φ : α → Sym2 α := fun x ↦ s(x, g x)
  have hfib : ∀ e ∈ T.image φ, #{y ∈ T | φ y = e} = 2 := by
    intro e he; obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    have heq : {y ∈ T | φ y = φ x} = ({x, g x} : Finset α) := by
      ext y; simp only [mem_filter, mem_insert, mem_singleton, φ, Sym2.eq_iff]
      refine ⟨fun ⟨_, hor⟩ ↦ hor.elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1), fun hor ↦ ?_⟩
      rcases hor with rfl | rfl
      exacts [⟨hx, .inl ⟨rfl, rfl⟩⟩, ⟨hg_mem x hx, .inr ⟨rfl, hg_inv x hx⟩⟩]
    rw [heq]; exact card_pair (hg_ne x hx).symm
  calc
    #T = ∑ e ∈ T.image φ, #{y ∈ T | φ y = e} :=
      card_eq_sum_card_fiberwise fun x hx ↦ mem_image_of_mem φ hx
    _ = ∑ _e ∈ T.image φ, 2 := sum_congr rfl hfib
    _ = #(T.image φ) * 2 := by simp
    _ = 2 * #(T.image φ) := Nat.mul_comm _ _

/-- For a finite group `G`, `1 ≤ k`, and any divisor `d` of `Nat.gcd (k ^ 2 - 1) (Fintype.card G)`
that does not divide `Nat.gcd (k - 1) (Fintype.card G)`, the number of elements in `G` of order
`d` is even. -/
theorem even_card_orderOf_eq_of_dvd_gcd_sq_sub_one {G : Type*} [Group G] [Fintype G] {k d : ℕ}
    (hk : 1 ≤ k) (hd₂ : d ∣ Nat.gcd (k ^ 2 - 1) (Fintype.card G))
    (hd₁ : ¬ d ∣ Nat.gcd (k - 1) (Fintype.card G)) :
    2 ∣ #{x : G | orderOf x = d} := by
  classical
  let T : Finset G := Finset.univ.filter (fun x : G ↦ orderOf x = d)
  have hd_sq : d ∣ k ^ 2 - 1 := hd₂.trans (Nat.gcd_dvd_left _ _)
  have hd_n : d ∣ Fintype.card G := hd₂.trans (Nat.gcd_dvd_right _ _)
  have hd_not_sub : ¬ d ∣ k - 1 := fun h ↦ hd₁ (Nat.dvd_gcd h hd_n)
  have h_inv : ∀ x ∈ T, (x ^ k) ^ k = x := by
    intro x hx
    rw [mem_filter] at hx
    exact (pow_pow_eq_self_iff_orderOf_dvd_sq_sub_one hk).mpr (hx.2 ▸ hd_sq)
  have h_ne : ∀ x ∈ T, x ^ k ≠ x := by
    intro x hx hxk
    rw [mem_filter] at hx
    exact hd_not_sub (hx.2 ▸ (pow_eq_self_iff_orderOf_dvd_sub_one hk).mp hxk)
  have h_mem : ∀ x ∈ T, x ^ k ∈ T := by
    intro x hx; have hinv := h_inv x hx
    rw [mem_filter] at hx ⊢
    have hdvd1 : orderOf (x ^ k) ∣ orderOf x := orderOf_pow_dvd k
    have hdvd2 : orderOf x ∣ orderOf (x ^ k) := by
      conv_lhs => rw [← hinv]
      exact orderOf_pow_dvd k
    exact ⟨mem_univ _, (Nat.dvd_antisymm hdvd1 hdvd2).trans hx.2⟩
  exact ⟨_, card_eq_two_mul_card_image_sym2 T (fun x ↦ x ^ k) h_mem h_inv h_ne⟩

private lemma card_filter_orderOf_mem {G : Type*} [Group G] [Fintype G] (D : Finset ℕ) :
    #(Finset.univ.filter (fun x : G ↦ orderOf x ∈ D)) = ∑ d ∈ D, #{x : G | orderOf x = d} := by
  calc
    #(Finset.univ.filter (fun x : G ↦ orderOf x ∈ D))
        = ∑ d ∈ D, #((Finset.univ.filter (fun x : G ↦ orderOf x ∈ D)).filter
            (fun x : G ↦ orderOf x = d)) :=
      card_eq_sum_card_fiberwise fun _ hx ↦ (mem_filter.mp hx).2
    _ = ∑ d ∈ D, #{x : G | orderOf x = d} := by
      refine sum_congr rfl fun d hd ↦ congrArg card ?_
      ext x; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun h ↦ h ▸ hd

/-- **Exact edge count of `kPowerGraph G k` (`ℕ` form)**: for any finite group `G` and `1 ≤ k`,
with `k₁ = Nat.gcd (k - 1) (Fintype.card G)` and `k₂ = Nat.gcd (k ^ 2 - 1) (Fintype.card G)`,
the number of edges in `kPowerGraph G k` equals
`Fintype.card G - ∑ d ∈ k₁.divisors, t_d - (∑ d ∈ k₂.divisors \ div(k₁), t_d) / 2`. -/
theorem card_edgeFinset_kPowerGraph {G : Type*} [Group G] [Fintype G] [DecidableEq G] {k : ℕ}
    (hk : 1 ≤ k) :
    #(kPowerGraph G k).edgeFinset =
      Fintype.card G - ∑ d ∈ (Nat.gcd (k - 1) (Fintype.card G)).divisors, #{x : G | orderOf x = d} -
        (∑ d ∈ (Nat.gcd (k ^ 2 - 1) (Fintype.card G)).divisors.filter
          (fun d ↦ ¬ d ∣ Nat.gcd (k - 1) (Fintype.card G)), #{x : G | orderOf x = d}) / 2 := by
  set n := Fintype.card G; set k₁ := Nat.gcd (k - 1) n; set k₂ := Nat.gcd (k ^ 2 - 1) n
  have hk₁_ne : k₁ ≠ 0 := Nat.gcd_ne_zero_right Fintype.card_pos.ne'
  have hk₂_ne : k₂ ≠ 0 := Nat.gcd_ne_zero_right Fintype.card_pos.ne'
  let S₀ : Finset G := Finset.univ.filter (fun x : G ↦ x ^ k = x)
  let S : Finset G := Finset.univ.filter (fun x : G ↦ x ^ k ≠ x)
  let S₁ : Finset G := Finset.univ.filter (fun x : G ↦ x ^ k ≠ x ∧ (x ^ k) ^ k ≠ x)
  let S₂ : Finset G := Finset.univ.filter (fun x : G ↦ x ^ k ≠ x ∧ (x ^ k) ^ k = x)
  let φ : G → Sym2 G := fun x ↦ s(x, x ^ k)
  have hS₀_eq : S₀ = Finset.univ.filter (fun x : G ↦ orderOf x ∈ k₁.divisors) := by
    ext x; simp only [S₀, mem_filter, mem_univ, true_and, pow_eq_self_iff_orderOf_dvd_sub_one hk,
      Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨Nat.dvd_gcd h orderOf_dvd_card, hk₁_ne⟩,
      fun h ↦ h.1.trans (Nat.gcd_dvd_left _ _)⟩
  have hS₂_eq : S₂ =
      Finset.univ.filter (fun x : G ↦ orderOf x ∈ k₂.divisors.filter (fun d ↦ ¬ d ∣ k₁)) := by
    ext x
    simp only [S₂, mem_filter, mem_univ, true_and, ne_eq, pow_eq_self_iff_orderOf_dvd_sub_one hk,
      pow_pow_eq_self_iff_orderOf_dvd_sq_sub_one hk, Nat.mem_divisors]
    refine ⟨fun ⟨hn1, h2⟩ ↦ ⟨⟨Nat.dvd_gcd h2 orderOf_dvd_card, hk₂_ne⟩,
      fun hd1 ↦ hn1 (hd1.trans (Nat.gcd_dvd_left _ _))⟩,
      fun ⟨⟨hd2, _⟩, hnd1⟩ ↦ ⟨fun h1 ↦ hnd1 (Nat.dvd_gcd h1 orderOf_dvd_card),
        hd2.trans (Nat.gcd_dvd_left _ _)⟩⟩
  have hpart_univ : S₀ ∪ S = Finset.univ := by
    ext x; simp only [S₀, S, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact em (x ^ k = x)
  have hdisj_univ : Disjoint S₀ S := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hpart_S : S₁ ∪ S₂ = S := by
    ext x; simp only [S, S₁, S₂, mem_union, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (em ((x ^ k) ^ k = x)).elim (fun h ↦ .inr ⟨hx, h⟩) (fun h ↦ .inl ⟨hx, h⟩)⟩
  have hdisj_S : Disjoint S₁ S₂ := disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2
  have hdisj_img : Disjoint (S₁.image φ) (S₂.image φ) := by
    rw [disjoint_left]; intro e he1 he2
    obtain ⟨x, hx1, rfl⟩ := mem_image.mp he1; obtain ⟨y, hy2, heq⟩ := mem_image.mp he2
    rw [mem_filter] at hx1 hy2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, hxy⟩
    exacts [hx1.2.2 hy2.2.2, hx1.2.2 hxy]
  have hinj_S₁ : Set.InjOn φ (S₁ : Set G) := by
    intro x hx y hy heq; rw [mem_coe, mem_filter] at hx hy
    rcases Sym2.eq_iff.mp heq with ⟨hxy, _⟩ | ⟨rfl, hyx⟩
    exacts [hxy, (hy.2.2 hyx).elim]
  have hS₂_card : #S₂ = 2 * #(S₂.image φ) := by
    refine card_eq_two_mul_card_image_sym2 S₂ (fun x ↦ x ^ k) ?_
      (fun _ hx ↦ (mem_filter.mp hx).2.2) (fun _ hx ↦ (mem_filter.mp hx).2.1)
    intro x hx; rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, fun h ↦ hx.2.1 (hx.2.2.symm.trans h).symm, congrArg (· ^ k) hx.2.2⟩
  have hedge : #(kPowerGraph G k).edgeFinset = #S₁ + #(S₂.image φ) := by
    rw [edgeFinset_kPowerGraph_eq_image]; change #(S.image φ) = #S₁ + #(S₂.image φ)
    rw [← hpart_S, image_union, card_union_of_disjoint hdisj_img, card_image_of_injOn hinj_S₁]
  have huniv_card : #S₀ + (#S₁ + #S₂) = n := by
    rw [← card_union_of_disjoint hdisj_S, hpart_S, ← card_union_of_disjoint hdisj_univ,
      hpart_univ, card_univ]
  have hsum₀ : #S₀ = ∑ d ∈ k₁.divisors, #{x : G | orderOf x = d} := by
    rw [hS₀_eq, card_filter_orderOf_mem]
  have hsum₂ : #S₂ = ∑ d ∈ k₂.divisors.filter (fun d ↦ ¬ d ∣ k₁), #{x : G | orderOf x = d} := by
    rw [hS₂_eq, card_filter_orderOf_mem]
  rw [hedge, ← hsum₀, ← hsum₂]; omega

/-- **Exact edge count of `kPowerGraph G k` (`ℚ` form)**: termwise rational formulation without
integer division truncation. -/
theorem card_edgeFinset_kPowerGraph_rat {G : Type*} [Group G] [Fintype G] [DecidableEq G] {k : ℕ}
    (hk : 1 ≤ k) :
    (#(kPowerGraph G k).edgeFinset : ℚ) =
      (Fintype.card G : ℚ) -
        ∑ d ∈ (Nat.gcd (k - 1) (Fintype.card G)).divisors, (#{x : G | orderOf x = d} : ℚ) -
        ∑ d ∈ (Nat.gcd (k ^ 2 - 1) (Fintype.card G)).divisors.filter
          (fun d ↦ ¬ d ∣ Nat.gcd (k - 1) (Fintype.card G)), (#{x : G | orderOf x = d} : ℚ) / 2 := by
  set n := Fintype.card G; set k₁ := Nat.gcd (k - 1) n; set k₂ := Nat.gcd (k ^ 2 - 1) n
  set D₁ := k₁.divisors; set D₂ := k₂.divisors.filter (fun d ↦ ¬ d ∣ k₁)
  have hnat : #(kPowerGraph G k).edgeFinset =
      n - (∑ d ∈ D₁, #{x : G | orderOf x = d}) - (∑ d ∈ D₂, #{x : G | orderOf x = d}) / 2 :=
    card_edgeFinset_kPowerGraph (G := G) hk
  have heven_sum : 2 ∣ ∑ d ∈ D₂, #{x : G | orderOf x = d} := by
    refine dvd_sum fun d hd ↦ ?_; rw [mem_filter, Nat.mem_divisors] at hd
    exact even_card_orderOf_eq_of_dvd_gcd_sq_sub_one hk hd.1.1 hd.2
  have hle_total :
      (∑ d ∈ D₁, #{x : G | orderOf x = d}) + (∑ d ∈ D₂, #{x : G | orderOf x = d}) ≤ n := by
    have hdisj : Disjoint D₁ D₂ :=
      disjoint_left.mpr fun _ hd1 hd2 ↦ (mem_filter.mp hd2).2 (Nat.dvd_of_mem_divisors hd1)
    rw [← card_filter_orderOf_mem, ← card_filter_orderOf_mem, ← card_union_of_disjoint]
    · exact card_le_univ _
    · exact disjoint_filter.mpr fun _ _ hx1 hx2 ↦ disjoint_left.mp hdisj hx1 hx2
  obtain ⟨m, hm⟩ := heven_sum
  have hnat' : #(kPowerGraph G k).edgeFinset + (∑ d ∈ D₁, #{x : G | orderOf x = d}) + m = n := by
    omega
  have hq_total :
      (#(kPowerGraph G k).edgeFinset : ℚ) +
        (∑ d ∈ D₁, (#{x : G | orderOf x = d} : ℚ)) + (m : ℚ) = (n : ℚ) := by exact_mod_cast hnat'
  have hq_half : (m : ℚ) = ∑ d ∈ D₂, (#{x : G | orderOf x = d} : ℚ) / 2 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have h2m : (∑ d ∈ D₂, (#{x : G | orderOf x = d} : ℚ)) = 2 * (m : ℚ) := by exact_mod_cast hm
    rw [h2m]; ring
  linarith

private lemma card_edgeFinset_congr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : #G₁.edgeFinset = #G₂.edgeFinset := by
  classical
  refine card_bij (fun s _ ↦ s.map e)
    (fun s hs ↦ Sym2.ind (fun _ _ h ↦ (G₂.mem_edgeFinset).mpr
      (e.map_rel_iff.mpr ((G₁.mem_edgeFinset).mp h))) s hs)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) ?_
  intro t ht; induction t using Sym2.ind with | h u v => ?_
  exact ⟨s(e.symm u, e.symm v), (G₁.mem_edgeFinset).mpr
    (e.symm.map_rel_iff.mpr ((G₂.mem_edgeFinset).mp ht)), by simp⟩

private lemma card_orderOf_multiplicative_zmod {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    #{x : Multiplicative (ZMod n) | orderOf x = d} = d.totient := by
  have hd' : d ∣ Fintype.card (Multiplicative (ZMod n)) := by
    rwa [Fintype.card_multiplicative, ZMod.card]
  exact IsCyclic.card_orderOf_eq_totient hd'

/-- **Exact edge count of `cyclicKPowerGraph n k` (`ℕ` form)**: for `n ≠ 0` and `1 ≤ k`,
with `k₁ = Nat.gcd (k - 1) n` and `k₂ = Nat.gcd (k ^ 2 - 1) n`, the edge count is given in terms
of Euler's totient `Nat.totient`. -/
theorem card_edgeFinset_cyclicKPowerGraph {n k : ℕ} [NeZero n] (hk : 1 ≤ k) :
    #(cyclicKPowerGraph n k).edgeFinset =
      n - ∑ d ∈ (Nat.gcd (k - 1) n).divisors, d.totient -
        (∑ d ∈ (Nat.gcd (k ^ 2 - 1) n).divisors.filter
          (fun d ↦ ¬ d ∣ Nat.gcd (k - 1) n), d.totient) / 2 := by
  rw [card_edgeFinset_congr (cyclicKPowerGraphIsoMultiplicative n k),
    card_edgeFinset_kPowerGraph hk, Fintype.card_multiplicative, ZMod.card]
  have htot₁ :
      ∑ d ∈ (Nat.gcd (k - 1) n).divisors, #{x : Multiplicative (ZMod n) | orderOf x = d} =
        ∑ d ∈ (Nat.gcd (k - 1) n).divisors, d.totient :=
    sum_congr rfl fun _ hd ↦ card_orderOf_multiplicative_zmod
      ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right _ _))
  have htot₂ :
      ∑ d ∈ (Nat.gcd (k ^ 2 - 1) n).divisors.filter (fun d ↦ ¬ d ∣ Nat.gcd (k - 1) n),
          #{x : Multiplicative (ZMod n) | orderOf x = d} =
        ∑ d ∈ (Nat.gcd (k ^ 2 - 1) n).divisors.filter (fun d ↦ ¬ d ∣ Nat.gcd (k - 1) n),
          d.totient :=
    sum_congr rfl fun _ hd ↦ card_orderOf_multiplicative_zmod
      ((Nat.dvd_of_mem_divisors (mem_filter.mp hd).1).trans (Nat.gcd_dvd_right _ _))
  rw [htot₁, htot₂]

/-- **Exact edge count of `cyclicKPowerGraph n k` (`ℚ` form)**: termwise rational formulation in
terms of `Nat.totient`. -/
theorem card_edgeFinset_cyclicKPowerGraph_rat {n k : ℕ} [NeZero n] (hk : 1 ≤ k) :
    (#(cyclicKPowerGraph n k).edgeFinset : ℚ) =
      (n : ℚ) - ∑ d ∈ (Nat.gcd (k - 1) n).divisors, (d.totient : ℚ) -
        ∑ d ∈ (Nat.gcd (k ^ 2 - 1) n).divisors.filter
          (fun d ↦ ¬ d ∣ Nat.gcd (k - 1) n), (d.totient : ℚ) / 2 := by
  rw [card_edgeFinset_congr (cyclicKPowerGraphIsoMultiplicative n k),
    card_edgeFinset_kPowerGraph_rat hk, Fintype.card_multiplicative, ZMod.card]
  have htot₁ :
      ∑ d ∈ (Nat.gcd (k - 1) n).divisors,
          (#{x : Multiplicative (ZMod n) | orderOf x = d} : ℚ) =
        ∑ d ∈ (Nat.gcd (k - 1) n).divisors, (d.totient : ℚ) :=
    sum_congr rfl fun _ hd ↦ by
      exact_mod_cast card_orderOf_multiplicative_zmod
        ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right _ _))
  have htot₂ :
      ∑ d ∈ (Nat.gcd (k ^ 2 - 1) n).divisors.filter (fun d ↦ ¬ d ∣ Nat.gcd (k - 1) n),
          (#{x : Multiplicative (ZMod n) | orderOf x = d} : ℚ) / 2 =
        ∑ d ∈ (Nat.gcd (k ^ 2 - 1) n).divisors.filter (fun d ↦ ¬ d ∣ Nat.gcd (k - 1) n),
          (d.totient : ℚ) / 2 :=
    sum_congr rfl fun _ hd ↦ by
      rw [card_orderOf_multiplicative_zmod
        ((Nat.dvd_of_mem_divisors (mem_filter.mp hd).1).trans (Nat.gcd_dvd_right _ _))]
  rw [htot₁, htot₂]

end ExactEdgeCount

/-! ### Concrete Examples: `Equiv.Perm (Fin 3)` for $k = 2, 3, 4, 5$ and `ZMod 4` for $k = 2$ -/

section ConcreteExamples

private lemma orderOf_eq_prime_iff {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (x : G) :
    orderOf x = p ↔ x ^ p = 1 ∧ x ≠ 1 := by
  refine ⟨fun h ↦ ⟨h ▸ pow_orderOf_eq_one x, ?_⟩, fun ⟨hpow, hne⟩ ↦ ?_⟩
  · rintro rfl; exact hp.ne_one (orderOf_one.symm.trans h).symm
  · exact (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hpow)).resolve_left
      fun h1 ↦ hne (orderOf_eq_one_iff.mp h1)

private lemma not_connected_perm_fin_three_of_edges_lt {k : ℕ}
    (hlt : #(kPowerGraph (Equiv.Perm (Fin 3)) k).edgeFinset < 5) :
    ¬ (kPowerGraph (Equiv.Perm (Fin 3)) k).Connected := by
  intro hconn; have hle := hconn.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hle
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  omega

/-- The $2$-power graph of `Equiv.Perm (Fin 3)` has exactly `4` edges. -/
theorem card_edgeFinset_kPowerGraph_perm_fin_three_two :
    #(kPowerGraph (Equiv.Perm (Fin 3)) 2).edgeFinset = 4 := by decide

/-- Adjacency characterization of `kPowerGraph (Equiv.Perm (Fin 3)) 2`: the three transpositions
are adjacent to `1`, and the two $3$-cycles are adjacent to each other. -/
theorem kPowerGraph_perm_fin_three_two_adj_iff (x y : Equiv.Perm (Fin 3)) :
    (kPowerGraph (Equiv.Perm (Fin 3)) 2).Adj x y ↔
      (x = 1 ∧ orderOf y = 2) ∨ (orderOf x = 2 ∧ y = 1) ∨
        (x ≠ y ∧ orderOf x = 3 ∧ orderOf y = 3) := by
  simp only [orderOf_eq_prime_iff Nat.prime_two, orderOf_eq_prime_iff (by decide : Nat.Prime 3)]
  revert x y; decide

/-- `kPowerGraph (Equiv.Perm (Fin 3)) 2` is disconnected. -/
theorem not_connected_kPowerGraph_perm_fin_three_two :
    ¬ (kPowerGraph (Equiv.Perm (Fin 3)) 2).Connected :=
  not_connected_perm_fin_three_of_edges_lt
    (by rw [card_edgeFinset_kPowerGraph_perm_fin_three_two]; omega)

/-- The $3$-power graph of `Equiv.Perm (Fin 3)` has exactly `2` edges. -/
theorem card_edgeFinset_kPowerGraph_perm_fin_three_three :
    #(kPowerGraph (Equiv.Perm (Fin 3)) 3).edgeFinset = 2 := by decide

/-- Adjacency characterization of `kPowerGraph (Equiv.Perm (Fin 3)) 3`: the two $3$-cycles are
adjacent to `1`, while all three transpositions are isolated. -/
theorem kPowerGraph_perm_fin_three_three_adj_iff (x y : Equiv.Perm (Fin 3)) :
    (kPowerGraph (Equiv.Perm (Fin 3)) 3).Adj x y ↔
      (x = 1 ∧ orderOf y = 3) ∨ (orderOf x = 3 ∧ y = 1) := by
  simp only [orderOf_eq_prime_iff (by decide : Nat.Prime 3)]; revert x y; decide

/-- `kPowerGraph (Equiv.Perm (Fin 3)) 3` is disconnected. -/
theorem not_connected_kPowerGraph_perm_fin_three_three :
    ¬ (kPowerGraph (Equiv.Perm (Fin 3)) 3).Connected :=
  not_connected_perm_fin_three_of_edges_lt
    (by rw [card_edgeFinset_kPowerGraph_perm_fin_three_three]; omega)

/-- The $4$-power graph of `Equiv.Perm (Fin 3)` has exactly `3` edges. -/
theorem card_edgeFinset_kPowerGraph_perm_fin_three_four :
    #(kPowerGraph (Equiv.Perm (Fin 3)) 4).edgeFinset = 3 := by decide

/-- Adjacency characterization of `kPowerGraph (Equiv.Perm (Fin 3)) 4`: the three transpositions
are adjacent to `1`, while both $3$-cycles are isolated. -/
theorem kPowerGraph_perm_fin_three_four_adj_iff (x y : Equiv.Perm (Fin 3)) :
    (kPowerGraph (Equiv.Perm (Fin 3)) 4).Adj x y ↔
      (x = 1 ∧ orderOf y = 2) ∨ (orderOf x = 2 ∧ y = 1) := by
  simp only [orderOf_eq_prime_iff Nat.prime_two]; revert x y; decide

/-- `kPowerGraph (Equiv.Perm (Fin 3)) 4` is disconnected. -/
theorem not_connected_kPowerGraph_perm_fin_three_four :
    ¬ (kPowerGraph (Equiv.Perm (Fin 3)) 4).Connected :=
  not_connected_perm_fin_three_of_edges_lt
    (by rw [card_edgeFinset_kPowerGraph_perm_fin_three_four]; omega)

/-- The $5$-power graph of `Equiv.Perm (Fin 3)` has exactly `1` edge. -/
theorem card_edgeFinset_kPowerGraph_perm_fin_three_five :
    #(kPowerGraph (Equiv.Perm (Fin 3)) 5).edgeFinset = 1 := by decide

/-- Adjacency characterization of `kPowerGraph (Equiv.Perm (Fin 3)) 5`: the sole edge joins the
two $3$-cycles, while `1` and all three transpositions are isolated. -/
theorem kPowerGraph_perm_fin_three_five_adj_iff (x y : Equiv.Perm (Fin 3)) :
    (kPowerGraph (Equiv.Perm (Fin 3)) 5).Adj x y ↔
      x ≠ y ∧ orderOf x = 3 ∧ orderOf y = 3 := by
  simp only [orderOf_eq_prime_iff (by decide : Nat.Prime 3)]; revert x y; decide

/-- `kPowerGraph (Equiv.Perm (Fin 3)) 5` is disconnected. -/
theorem not_connected_kPowerGraph_perm_fin_three_five :
    ¬ (kPowerGraph (Equiv.Perm (Fin 3)) 5).Connected :=
  not_connected_perm_fin_three_of_edges_lt
    (by rw [card_edgeFinset_kPowerGraph_perm_fin_three_five]; omega)

/-- The $2$-power graph of `ZMod 4` coincides with the star graph centered at `(2 : ZMod 4)`
(adjacent to `0`, `1`, and `3`). -/
theorem cyclicKPowerGraph_four_two_eq_starGraph :
    cyclicKPowerGraph 4 2 = SimpleGraph.starGraph (2 : ZMod 4) := by
  ext x y; revert x y; decide

/-- `cyclicKPowerGraph 4 2` is a tree. -/
theorem isTree_cyclicKPowerGraph_four_two : (cyclicKPowerGraph 4 2).IsTree := by
  rw [cyclicKPowerGraph_four_two_eq_starGraph]; exact SimpleGraph.isTree_starGraph (2 : ZMod 4)

/-- `cyclicKPowerGraph 4 2` has exactly `3` edges. -/
theorem card_edgeFinset_cyclicKPowerGraph_four_two :
    #(cyclicKPowerGraph 4 2).edgeFinset = 3 := by decide

end ConcreteExamples

/-! ### Connectedness, Tree Property, and Diameter Bound -/

section ConnectivityAndDiameter

/-- Whenever the $k$-power graph of a finite group `G` is connected, it is a tree. -/
theorem isTree_kPowerGraph_of_connected {G : Type*} [Group G] [Finite G] {k : ℕ}
    (hconn : (kPowerGraph G k).Connected) : (kPowerGraph G k).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
  have hlow : Nat.card G ≤ Nat.card (kPowerGraph G k).edgeSet + 1 :=
    hconn.card_vert_le_card_edgeSet_add_one
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcard_pos : 1 ≤ Nat.card G := Nat.card_pos
  have hedge_le : Nat.card (kPowerGraph G k).edgeSet ≤ Nat.card G - 1 := by
    simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact card_edgeFinset_kPowerGraph_le_card_sub_one k
  omega

/-- Whenever `cyclicKPowerGraph n k` (for `n ≠ 0`) is connected, it is a tree. -/
theorem isTree_cyclicKPowerGraph_of_connected {n k : ℕ} [NeZero n]
    (h : (cyclicKPowerGraph n k).Connected) : (cyclicKPowerGraph n k).IsTree := by
  have hconn_mul : (kPowerGraph (Multiplicative (ZMod n)) k).Connected :=
    (cyclicKPowerGraphIsoMultiplicative n k).connected_iff.mp h
  exact (cyclicKPowerGraphIsoMultiplicative n k).isTree_iff.mpr
    (isTree_kPowerGraph_of_connected hconn_mul)

private lemma edist_one_le_of_orderOf_dvd_pow {G : Type*} [Group G] {k : ℕ} :
    ∀ {n : ℕ} {x : G}, orderOf x ∣ k ^ n → (kPowerGraph G k).edist x 1 ≤ n
  | 0, x, h => by
    obtain rfl : x = 1 := by simpa using orderOf_dvd_iff_pow_eq_one.mp h
    simp
  | n + 1, x, h => by
    have hpow : (x ^ k) ^ (k ^ n) = 1 := by
      rw [← pow_mul, ← pow_succ']; exact orderOf_dvd_iff_pow_eq_one.mp h
    have ih := edist_one_le_of_orderOf_dvd_pow (orderOf_dvd_iff_pow_eq_one.mpr hpow)
    by_cases hxk : x ^ k = x
    · rw [hxk] at ih; exact ih.trans (Nat.cast_le.mpr (Nat.le_succ n))
    · have hadj : (kPowerGraph G k).Adj x (x ^ k) := kPowerGraph_adj_pow_self hxk
      calc
        (kPowerGraph G k).edist x 1
            ≤ (kPowerGraph G k).edist x (x ^ k) + (kPowerGraph G k).edist (x ^ k) 1 :=
          SimpleGraph.edist_triangle
        _ ≤ 1 + (n : ℕ∞) := add_le_add (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl hadj)) ih
        _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma exists_orderOf_dvd_pow_of_walk {G : Type*} [Group G] {k : ℕ} {x y : G}
    (w : (kPowerGraph G k).Walk x y) (hy : ∃ n : ℕ, orderOf y ∣ k ^ n) :
    ∃ n : ℕ, orderOf x ∣ k ^ n := by
  induction w with
  | nil => exact hy
  | @cons u v _ hadj _ ih =>
    obtain ⟨n, hn⟩ := ih hy
    have hv : v ^ (k ^ n) = 1 := orderOf_dvd_iff_pow_eq_one.mp hn
    rcases hadj.2 with rfl | rfl
    · exact ⟨n + 1, orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_succ', pow_mul, hv])⟩
    · exact ⟨n, orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_right_comm, hv, one_pow])⟩

/-- **Connectedness characterization of `kPowerGraph G k`**: for any group `G`,
`kPowerGraph G k` is connected if and only if for every `x : G`, `orderOf x` divides `k ^ n` for
some `n : ℕ`. -/
theorem connected_kPowerGraph_iff {G : Type*} [Group G] {k : ℕ} :
    (kPowerGraph G k).Connected ↔ ∀ x : G, ∃ n : ℕ, orderOf x ∣ k ^ n := by
  refine ⟨fun hconn x ↦ let ⟨w⟩ := hconn x 1; exists_orderOf_dvd_pow_of_walk w ⟨0, by simp⟩,
    fun hall ↦ ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨1, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := hall x
  have hed : (kPowerGraph G k).edist x 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (edist_one_le_of_orderOf_dvd_pow hn)
  exact ((SimpleGraph.edist_ne_top_iff_reachable).mp hed).symm

/-- **Chattopadhyay–Panigrahi connectedness characterization of `cyclicKPowerGraph n k`**: for
`n ≠ 0`, `cyclicKPowerGraph n k` is connected if and only if `n ∣ k ^ m` for some `m : ℕ`. -/
theorem connected_cyclicKPowerGraph_iff_exists_dvd_pow {n k : ℕ} [NeZero n] :
    (cyclicKPowerGraph n k).Connected ↔ ∃ m : ℕ, n ∣ k ^ m := by
  rw [(cyclicKPowerGraphIsoMultiplicative n k).connected_iff, connected_kPowerGraph_iff]
  refine ⟨fun hall ↦ ?_, fun ⟨m, hm⟩ x ↦ ⟨m, ?_⟩⟩
  · obtain ⟨m, hm⟩ := hall (Multiplicative.ofAdd (1 : ZMod n))
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at hm
    exact ⟨m, hm⟩
  · have hdvd_card : orderOf x ∣ Fintype.card (Multiplicative (ZMod n)) := orderOf_dvd_card
    rw [Fintype.card_multiplicative, ZMod.card] at hdvd_card
    exact hdvd_card.trans hm

/-- For `x : G` and `k : ℕ`, `minPowOrderDiv k x` is the least natural number `n` such that
`orderOf x ∣ k ^ n` (taking value `0` via `sInf ∅ = 0` when no such `n` exists). -/
noncomputable def minPowOrderDiv {G : Type*} [Group G] (k : ℕ) (x : G) : ℕ :=
  sInf {n : ℕ | orderOf x ∣ k ^ n}

/-- Definitional expansion of `minPowOrderDiv`. -/
lemma minPowOrderDiv_def {G : Type*} [Group G] (k : ℕ) (x : G) :
    minPowOrderDiv k x = sInf {n : ℕ | orderOf x ∣ k ^ n} := rfl

@[simp]
theorem minPowOrderDiv_one {G : Type*} [Group G] (k : ℕ) :
    minPowOrderDiv k (1 : G) = 0 := by
  rw [minPowOrderDiv_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show orderOf (1 : G) ∣ k ^ 0 by simp))

/-- When `∃ n, orderOf x ∣ k ^ n`, `orderOf x` divides `k ^ minPowOrderDiv k x`. -/
theorem orderOf_dvd_pow_minPowOrderDiv {G : Type*} [Group G] {k : ℕ} {x : G}
    (h : ∃ n : ℕ, orderOf x ∣ k ^ n) : orderOf x ∣ k ^ minPowOrderDiv k x :=
  let ⟨n, hn⟩ := h; Nat.sInf_mem (s := {n : ℕ | orderOf x ∣ k ^ n}) ⟨n, hn⟩

/-- Minimality of `minPowOrderDiv k x`: if `orderOf x ∣ k ^ n`, then `minPowOrderDiv k x ≤ n`. -/
theorem minPowOrderDiv_le_of_dvd {G : Type*} [Group G] {k n : ℕ} {x : G}
    (h : orderOf x ∣ k ^ n) : minPowOrderDiv k x ≤ n := Nat.sInf_le h

/-- Extended graph distance from `x` to `1` in `kPowerGraph G k` is at most
`minPowOrderDiv k x` whenever `∃ n, orderOf x ∣ k ^ n`. -/
theorem edist_one_le_minPowOrderDiv {G : Type*} [Group G] {k : ℕ} {x : G}
    (h : ∃ n : ℕ, orderOf x ∣ k ^ n) :
    (kPowerGraph G k).edist x 1 ≤ minPowOrderDiv k x :=
  edist_one_le_of_orderOf_dvd_pow (orderOf_dvd_pow_minPowOrderDiv h)

/-- Graph distance from `x` to `1` in `kPowerGraph G k` is at most `minPowOrderDiv k x` whenever
`∃ n, orderOf x ∣ k ^ n`. -/
theorem dist_one_le_minPowOrderDiv {G : Type*} [Group G] {k : ℕ} {x : G}
    (h : ∃ n : ℕ, orderOf x ∣ k ^ n) :
    (kPowerGraph G k).dist x 1 ≤ minPowOrderDiv k x := by
  rw [SimpleGraph.dist]
  simpa using ENat.toNat_le_toNat (edist_one_le_minPowOrderDiv h) (ENat.natCast_ne_top _)

/-- **Extended diameter upper bound of `kPowerGraph G k`**: when `kPowerGraph G k` is connected,
its extended diameter is at most `2 * Finset.univ.sup (minPowOrderDiv k)`. -/
theorem ediam_kPowerGraph_le_two_mul_sup {G : Type*} [Group G] [Fintype G] {k : ℕ}
    (hconn : (kPowerGraph G k).Connected) :
    (kPowerGraph G k).ediam ≤ 2 * (((Finset.univ : Finset G).sup (minPowOrderDiv k) : ℕ) : ℕ∞) := by
  have hall := connected_kPowerGraph_iff.mp hconn
  refine (SimpleGraph.ediam_le_two_mul_eccent (1 : G)).trans ?_; gcongr
  rw [SimpleGraph.eccent_le_iff]; intro x; rw [SimpleGraph.edist_comm]
  exact (edist_one_le_minPowOrderDiv (hall x)).trans
    (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ x)))

/-- **Diameter upper bound of `kPowerGraph G k`**: when `kPowerGraph G k` is connected, its
diameter is at most `2 * Finset.univ.sup (minPowOrderDiv k)`. -/
theorem diam_kPowerGraph_le_two_mul_sup {G : Type*} [Group G] [Fintype G] {k : ℕ}
    (hconn : (kPowerGraph G k).Connected) :
    (kPowerGraph G k).diam ≤ 2 * (Finset.univ : Finset G).sup (minPowOrderDiv k) := by
  rw [SimpleGraph.diam]
  set M := (Finset.univ : Finset G).sup (minPowOrderDiv k)
  have hed : (kPowerGraph G k).ediam ≤ ((2 * M : ℕ) : ℕ∞) := by
    simpa [Nat.cast_mul] using ediam_kPowerGraph_le_two_mul_sup hconn
  simpa using ENat.toNat_le_toNat hed (ENat.natCast_ne_top (2 * M))

/-- Non-degenerate benchmark on `Multiplicative (ZMod 8)` with `k = 2`: the $2$-power graph is a
connected tree (not a star), `minPowOrderDiv 2 (Multiplicative.ofAdd (1 : ZMod 8)) = 3`, and
`diam ≤ 6` via `diam_kPowerGraph_le_two_mul_sup`. -/
theorem kPowerGraph_zmod_eight_two_benchmark :
    (kPowerGraph (Multiplicative (ZMod 8)) 2).Connected ∧
      (kPowerGraph (Multiplicative (ZMod 8)) 2).IsTree ∧
      minPowOrderDiv 2 (Multiplicative.ofAdd (1 : ZMod 8)) = 3 ∧
      (kPowerGraph (Multiplicative (ZMod 8)) 2).diam ≤ 6 := by
  have hord_dvd (x : Multiplicative (ZMod 8)) : orderOf x ∣ 2 ^ 3 := by
    have hdvd : orderOf x ∣ Fintype.card (Multiplicative (ZMod 8)) := orderOf_dvd_card
    simpa [Fintype.card_multiplicative, ZMod.card] using hdvd
  have hconn : (kPowerGraph (Multiplicative (ZMod 8)) 2).Connected :=
    connected_kPowerGraph_iff.mpr fun x ↦ ⟨3, hord_dvd x⟩
  have htree : (kPowerGraph (Multiplicative (ZMod 8)) 2).IsTree :=
    isTree_kPowerGraph_of_connected hconn
  have hmin : minPowOrderDiv 2 (Multiplicative.ofAdd (1 : ZMod 8)) = 3 := by
    refine le_antisymm (minPowOrderDiv_le_of_dvd (hord_dvd _)) ?_
    have hdvd :=
      orderOf_dvd_pow_minPowOrderDiv ⟨3, hord_dvd (Multiplicative.ofAdd (1 : ZMod 8))⟩
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at hdvd
    by_contra hlt
    have hle : minPowOrderDiv 2 (Multiplicative.ofAdd (1 : ZMod 8)) ≤ 2 := by omega
    have hpow_le : 2 ^ minPowOrderDiv 2 (Multiplicative.ofAdd (1 : ZMod 8)) ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) hle
    have h8le : 8 ≤ 2 ^ minPowOrderDiv 2 (Multiplicative.ofAdd (1 : ZMod 8)) :=
      Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd
    omega
  have hdiam : (kPowerGraph (Multiplicative (ZMod 8)) 2).diam ≤ 6 := by
    have hsup : (Finset.univ : Finset (Multiplicative (ZMod 8))).sup (minPowOrderDiv 2) ≤ 3 :=
      Finset.sup_le fun x _ ↦ minPowOrderDiv_le_of_dvd (hord_dvd x)
    exact (diam_kPowerGraph_le_two_mul_sup hconn).trans (by omega)
  exact ⟨hconn, htree, hmin, hdiam⟩

end ConnectivityAndDiameter

end Papers.arxiv_2301_10425
