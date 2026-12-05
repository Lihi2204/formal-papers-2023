module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Arras, Felix Joos, "Independent
   Sets in Discrete Tori of Odd Sidelength", arXiv:2310.02747, https://arxiv.org/abs/2310.02747,
   DOI: https://doi.org/10.1137/24m1703288. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SimpleGraph.IndepHitting
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation

/-!
# Preliminaries: Discrete Tori, External Neighborhoods, Vertex Classes, and Harris Inequality

This module establishes the foundational graph-theoretic and probabilistic definitions and lemmas
from Section 2 of Patrick Arras and Felix Joos, *Independent Sets in Discrete Tori of Odd
Sidelength* (`arXiv:2310.02747`), proved under standard Lean axioms.

## Main declarations

- **Discrete torus $\mathbb{Z}_m^n$**: `discreteTorus`, `discreteTorus_def`, `discreteTorus_adj`,
  `discreteTorus_adj_iff`, `instDecidableRelDiscreteTorusAdj`, `torusOneIso`, `torusOneIso_def`,
  `torusOneIso_apply`, `torusOneIso_symm_apply`, `torusSliceIso`, `torusSliceIso_def`,
  `torusSliceIso_apply`, `torusSliceIso_symm_apply`, `discreteTorus_neighborFinset_eq`,
  `discreteTorus_neighborFinset_card`, `discreteTorus_isRegularOfDegree`.
- **External vertex neighborhoods**: `extNeighborSet`, `extNeighborSet_def`, `mem_extNeighborSet`,
  `extNeighborSet_empty`, `relNeighborSet`, `relNeighborSet_def`, `mem_relNeighborSet`,
  `relNeighborSet_mono_right`, `extNeighborFinset`, `extNeighborFinset_def`,
  `coe_extNeighborFinset`, `mem_extNeighborFinset`, `extNeighborFinset_empty`,
  `relNeighborFinset`, `relNeighborFinset_def`, `coe_relNeighborFinset`,
  `mem_relNeighborFinset`, `relNeighborFinset_subset_right`, `relNeighborFinset_empty_left`,
  `relNeighborFinset_empty_right`, `relNeighborFinset_mono_right`,
  `relNeighborFinset_union_left`, `relNeighborFinset_biUnion_left`,
  `card_relNeighborFinset_le_mul`, `indepFinsets_induce_equiv`,
  `indepFinsets_induce_equiv_apply`, `indepFinsets_induce_equiv_symm_apply`,
  `merrifieldSimmonsIndex_eq_sum_indep_compl`, `merrifieldSimmonsIndex_eq_sum_indep_compl_real`.
- **Vertex classes and slices**: `vertexClass`, `vertexClass_def`, `vertexClass_snoc`,
  `vertexClass_neg`, `vertexClass_update`, `classSet`, `classSet_def`, `mem_classSet`,
  `pairwiseDisjoint_classSet`, `biUnion_classSet_eq_univ`, `card_classSet`,
  `isIndepSet_classSet`, `sliceFinset`, `sliceFinset_def`, `mem_sliceFinset`,
  `card_eq_sum_card_sliceFinset`, `sliceFinset_classSet`, `sliceFinset_inter_classSet`,
  `isIndepSet_sliceFinset`.
- **Harris / FKG inequality and counterexample**: `harris_pi_decreasing`,
  `harris_pi_decreasing_ennreal`, `exists_measure_not_fkg_decreasing`.

## Source correspondence

Corresponds to `indepsets_odd_tori.tex` (`arXiv:2310.02747`),
Section 2 (`Preliminaries`):
- `\label{sec:nota}` (discrete torus $\mathbb{Z}_m^n$, independent sets $\mathcal{I}(G)$, external
  neighborhoods $N_G(X)$ and $N_G(X, Y)$): `discreteTorus`, `extNeighborSet`, `relNeighborSet`,
  `extNeighborFinset`, `relNeighborFinset`, `vertexClass`, `classSet`, `sliceFinset`.
- `\label{lem: FKG}` (Harris / FKG inequality for decreasing events on $\{0, 1\}^k$):
  `harris_pi_decreasing`, `harris_pi_decreasing_ennreal`.

## Formalization Notes

In `\label{lem: FKG}` of `indepsets_odd_tori.tex`
(`arXiv:2310.02747`, lines 294–299), the statement considers an arbitrary probability space
$(\{0, 1\}^k, \mathcal{F}, \mathbb{P})$ without stating an independence (product measure) or
FKG/log-supermodularity hypothesis on $\mathbb{P}$. Without such an assumption, the inequality
$\mathbb{P}[A \cap B] \ge \mathbb{P}[A]\mathbb{P}[B]$ for decreasing events $A, B$ need not hold:
`exists_measure_not_fkg_decreasing` exhibits an explicit counterexample on $\{0, 1\}^2$. The
product-measure version used in the paper is formalized as `harris_pi_decreasing`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02747

/-! ### 1. Discrete Torus $\mathbb{Z}_m^n$ -/

section DiscreteTorus

/-- The $n$-dimensional discrete torus $\mathbb{Z}_m^n$, modeled as the $n$-fold Cartesian box
power of the cycle graph $C_m$ on vertex set `Fin n → Fin m`. -/
def discreteTorus (m n : ℕ) : SimpleGraph (Fin n → Fin m) :=
  SimpleGraph.boxPower n (SimpleGraph.cycleGraph m)

/-- Definitional unfolding of `discreteTorus`. -/
lemma discreteTorus_def (m n : ℕ) :
    discreteTorus m n = SimpleGraph.boxPower n (SimpleGraph.cycleGraph m) := rfl

/-- Adjacency characterization in `discreteTorus m n`. -/
@[simp, grind =]
lemma discreteTorus_adj {m n : ℕ} {u v : Fin n → Fin m} :
    (discreteTorus m n).Adj u v ↔
      ∃ j : Fin n, (SimpleGraph.cycleGraph m).Adj (u j) (v j) ∧ ∀ i : Fin n, i ≠ j → u i = v i :=
  Iff.rfl

/-- Coordinatewise adjacency characterization in `discreteTorus m n` for `2 ≤ m`. -/
lemma discreteTorus_adj_iff {m n : ℕ} [NeZero m] (hm : 2 ≤ m) {u v : Fin n → Fin m} :
    (discreteTorus m n).Adj u v ↔
      ∃ j : Fin n, (u j - v j = 1 ∨ v j - u j = 1) ∧ ∀ i : Fin n, i ≠ j → u i = v i := by
  rcases m with _ | _ | k
  · omega
  · omega
  · simp only [discreteTorus_adj, SimpleGraph.cycleGraph_adj]

/-- Decidable adjacency relation for `discreteTorus m n`. -/
instance instDecidableRelDiscreteTorusAdj (m n : ℕ) :
    DecidableRel (discreteTorus m n).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.boxPower n (SimpleGraph.cycleGraph m)).Adj)

/-- Canonical graph isomorphism between the $1$-dimensional torus $\mathbb{Z}_m^1$ and
`cycleGraph m`. -/
def torusOneIso (m : ℕ) : discreteTorus m 1 ≃g SimpleGraph.cycleGraph m :=
  SimpleGraph.boxPowerOneIso (SimpleGraph.cycleGraph m)

/-- Definitional unfolding of the forward map of `torusOneIso`. -/
lemma torusOneIso_def (m : ℕ) :
    (torusOneIso m : (Fin 1 → Fin m) → Fin m) = fun x ↦ x 0 := rfl

@[simp, grind =]
lemma torusOneIso_apply (m : ℕ) (x : Fin 1 → Fin m) :
    torusOneIso m x = x 0 := rfl

@[simp, grind =]
lemma torusOneIso_symm_apply (m : ℕ) (a : Fin m) (i : Fin 1) :
    (torusOneIso m).symm a i = a := rfl

/-- Canonical graph isomorphism between the slice `{v | v (Fin.last n) = q}` of
$\mathbb{Z}_m^{n+1}$ and $\mathbb{Z}_m^n$. -/
def torusSliceIso (m n : ℕ) (q : Fin m) :
    (discreteTorus m (n + 1)).induce {v : Fin (n + 1) → Fin m | v (Fin.last n) = q} ≃g
      discreteTorus m n where
  toFun v := Fin.init v.1
  invFun u := ⟨Fin.snoc u q, by simp⟩
  left_inv v := Subtype.ext <| by
    conv_rhs => rw [← Fin.snoc_init_self v.1]
    rw [v.2]
  right_inv _ := by simp
  map_rel_iff' {v w} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, discreteTorus_adj]
    constructor
    · rintro ⟨j, hj, heq⟩
      refine ⟨j.castSucc, hj, fun i hi ↦ ?_⟩
      cases i using Fin.lastCases with
      | last => exact v.2.trans w.2.symm
      | cast i' => exact heq i' (fun h ↦ hi (congrArg Fin.castSucc h))
    · rintro ⟨j, hj, heq⟩
      cases j using Fin.lastCases with
      | last =>
        exfalso
        rw [v.2, w.2] at hj
        exact (SimpleGraph.cycleGraph m).loopless.irrefl q hj
      | cast j' =>
        refine ⟨j', hj, fun i' hi' ↦ ?_⟩
        exact heq i'.castSucc (fun h ↦ hi' (Fin.castSucc_injective n h))

/-- Definitional unfolding of the forward map of `torusSliceIso`. -/
lemma torusSliceIso_def (m n : ℕ) (q : Fin m)
    (v : {v : Fin (n + 1) → Fin m | v (Fin.last n) = q}) :
    torusSliceIso m n q v = Fin.init v.1 := rfl

@[simp, grind =]
lemma torusSliceIso_apply (m n : ℕ) (q : Fin m)
    (v : {v : Fin (n + 1) → Fin m | v (Fin.last n) = q}) :
    torusSliceIso m n q v = Fin.init v.1 := rfl

@[simp, grind =]
lemma torusSliceIso_symm_apply (m n : ℕ) (q : Fin m) (u : Fin n → Fin m) :
    ((torusSliceIso m n q).symm u : Fin (n + 1) → Fin m) = Fin.snoc u q := rfl

private lemma fin_add_one_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) :
    a + 1 ≠ a := by
  intro h
  have h1 : (1 : Fin m) = 0 := by
    calc (1 : Fin m) = (a + 1) - a := (add_sub_cancel_left a 1).symm
      _ = a - a := by rw [h]
      _ = 0 := sub_self a
  have hv := congrArg Fin.val h1
  change 1 % m = 0 % m at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hv
  omega

private lemma fin_sub_one_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) :
    a - 1 ≠ a := by
  intro h
  exact fin_add_one_ne_self hm (a - 1) (by simpa using h.symm)

private lemma fin_add_one_ne_sub_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) :
    a + 1 ≠ a - 1 := by
  intro h
  have h11 : (1 : Fin m) + 1 = 0 := by
    calc (1 : Fin m) + 1 = (a + 1) - (a - 1) := by abel
      _ = (a - 1) - (a - 1) := by rw [h]
      _ = 0 := sub_self (a - 1)
  have hv := congrArg Fin.val h11
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
    Nat.mod_eq_of_lt (by omega : 2 < m)] at hv

private lemma fin_sub_eq_one_iff {m : ℕ} [NeZero m] (a b : Fin m) : a - b = 1 ↔ b = a - 1 := by
  constructor <;> intro h
  · rw [← h, sub_sub_cancel]
  · rw [h, sub_sub_cancel]

private lemma fin_sub_eq_one_iff' {m : ℕ} [NeZero m] (a b : Fin m) : b - a = 1 ↔ b = a + 1 := by
  constructor <;> intro h
  · rw [sub_eq_iff_eq_add.mp h, add_comm]
  · rw [h, add_sub_cancel_left]

private def torusNeighborMap {m n : ℕ} [NeZero m] (v : Fin n → Fin m) (p : Fin n × Bool) :
    Fin n → Fin m :=
  Function.update v p.1 (if p.2 then v p.1 + 1 else v p.1 - 1)

private lemma torusNeighborMap_injective {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Fin n → Fin m) : Function.Injective (torusNeighborMap v) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
  have hj : j₁ = j₂ := by
    by_contra hne
    have hval := congrFun h j₁
    simp only [torusNeighborMap, Function.update_self, Function.update_of_ne hne] at hval
    cases b₁
    · exact fin_sub_one_ne_self hm (v j₁) hval
    · exact fin_add_one_ne_self hm (v j₁) hval
  subst hj
  have hval := congrFun h j₁
  simp only [torusNeighborMap, Function.update_self] at hval
  cases b₁ <;> cases b₂
  · rfl
  · exact False.elim (fin_add_one_ne_sub_one hm (v j₁) hval.symm)
  · exact False.elim (fin_add_one_ne_sub_one hm (v j₁) hval)
  · rfl

private lemma mem_neighborFinset_discreteTorus_iff {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v w : Fin n → Fin m) [Fintype ((discreteTorus m n).neighborSet v)] :
    w ∈ (discreteTorus m n).neighborFinset v ↔ ∃ p : Fin n × Bool, torusNeighborMap v p = w := by
  rw [SimpleGraph.mem_neighborFinset, discreteTorus_adj_iff (by omega)]
  constructor
  · rintro ⟨j, hadj, heq⟩
    have hupd : ∀ a : Fin m, w j = a → Function.update v j a = w := fun a ha ↦ by
      ext i
      by_cases hi : i = j
      · subst hi; simp [ha]
      · simp [Function.update_of_ne hi, heq i hi]
    rcases hadj with hsub | hadd
    · exact ⟨(j, false), hupd (v j - 1) ((fin_sub_eq_one_iff (v j) (w j)).mp hsub)⟩
    · exact ⟨(j, true), hupd (v j + 1) ((fin_sub_eq_one_iff' (v j) (w j)).mp hadd)⟩
  · rintro ⟨⟨j, b⟩, rfl⟩
    refine ⟨j, ?_, fun i hi ↦ (Function.update_of_ne hi _ v).symm⟩
    cases b
    · left; simp [torusNeighborMap]
    · right; simp [torusNeighborMap]

/-- Explicit description of the neighbor finset of a vertex in $\mathbb{Z}_m^n$ for $m \ge 3$. -/
lemma discreteTorus_neighborFinset_eq {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (v : Fin n → Fin m)
    [Fintype ((discreteTorus m n).neighborSet v)] :
    (discreteTorus m n).neighborFinset v =
      Finset.univ.biUnion fun j : Fin n ↦
        {Function.update v j (v j - 1), Function.update v j (v j + 1)} := by
  ext w
  rw [mem_neighborFinset_discreteTorus_iff hm]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists, Bool.exists_bool, torusNeighborMap]
  constructor
  · rintro ⟨j, h | h⟩
    · exact ⟨j, Or.inl h.symm⟩
    · exact ⟨j, Or.inr h.symm⟩
  · rintro ⟨j, h | h⟩
    · exact ⟨j, Or.inl h.symm⟩
    · exact ⟨j, Or.inr h.symm⟩

/-- Every vertex in $\mathbb{Z}_m^n$ ($m \ge 3$) has exactly $2n$ neighbors. -/
lemma discreteTorus_neighborFinset_card {m n : ℕ} (hm : 3 ≤ m) (v : Fin n → Fin m)
    [Fintype ((discreteTorus m n).neighborSet v)] :
    ((discreteTorus m n).neighborFinset v).card = 2 * n := by
  have : NeZero m := ⟨by omega⟩
  have himg : (discreteTorus m n).neighborFinset v =
      Finset.univ.map ⟨torusNeighborMap v, torusNeighborMap_injective hm v⟩ := by
    ext w
    rw [mem_neighborFinset_discreteTorus_iff hm]
    simp
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- For $m \ge 3$, the discrete torus $\mathbb{Z}_m^n$ is $2n$-regular. -/
theorem discreteTorus_isRegularOfDegree {m n : ℕ} (hm : 3 ≤ m) :
    (discreteTorus m n).IsRegularOfDegree (2 * n) := fun v ↦ by
  rw [SimpleGraph.degree, discreteTorus_neighborFinset_card hm v]

end DiscreteTorus

/-! ### 2. External Vertex Neighborhoods and Independent Set Decomposition -/

section ExternalNeighborhoods

variable {V : Type*}

/-- The external neighborhood $N_G(X) = \bigcup_{x \in X} N_G(x) \setminus X$ of a vertex set
`X` in `G`. -/
def extNeighborSet (G : SimpleGraph V) (X : Set V) : Set V :=
  G.setNeighborSet X \ X

/-- Definitional unfolding of `extNeighborSet`. -/
lemma extNeighborSet_def (G : SimpleGraph V) (X : Set V) :
    extNeighborSet G X = G.setNeighborSet X \ X := rfl

@[simp, grind =]
lemma mem_extNeighborSet (G : SimpleGraph V) (X : Set V) (u : V) :
    u ∈ extNeighborSet G X ↔ (∃ v ∈ X, G.Adj v u) ∧ u ∉ X := by
  simp [extNeighborSet]

@[simp]
lemma extNeighborSet_empty (G : SimpleGraph V) :
    extNeighborSet G ∅ = ∅ := by
  ext; simp

/-- The relative external neighborhood $N_G(X, Y) = N_G(X) \cap Y$ of `X` in `Y`. -/
def relNeighborSet (G : SimpleGraph V) (X Y : Set V) : Set V :=
  extNeighborSet G X ∩ Y

/-- Definitional unfolding of `relNeighborSet`. -/
lemma relNeighborSet_def (G : SimpleGraph V) (X Y : Set V) :
    relNeighborSet G X Y = extNeighborSet G X ∩ Y := rfl

@[simp, grind =]
lemma mem_relNeighborSet (G : SimpleGraph V) (X Y : Set V) (u : V) :
    u ∈ relNeighborSet G X Y ↔ (∃ v ∈ X, G.Adj v u) ∧ u ∉ X ∧ u ∈ Y := by
  simp [relNeighborSet, and_assoc]

lemma relNeighborSet_mono_right (G : SimpleGraph V) (X : Set V) {Y₁ Y₂ : Set V}
    (h : Y₁ ⊆ Y₂) : relNeighborSet G X Y₁ ⊆ relNeighborSet G X Y₂ :=
  Set.inter_subset_inter_right _ h

/-- The external neighborhood $N_G(X)$ as a `Finset V`. -/
noncomputable def extNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X : Finset V) : Finset V := by
  classical
  exact G.finsetNeighborFinset X \ X

/-- Definitional unfolding of `extNeighborFinset`. -/
lemma extNeighborFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V) :
    extNeighborFinset G X = G.finsetNeighborFinset X \ X := rfl

@[simp, norm_cast]
lemma coe_extNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V) :
    (extNeighborFinset G X : Set V) = extNeighborSet G X := by
  ext u
  simp [extNeighborFinset, extNeighborSet]

@[simp, grind =]
lemma mem_extNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (u : V) : u ∈ extNeighborFinset G X ↔ (∃ v ∈ X, G.Adj v u) ∧ u ∉ X := by
  simp [extNeighborFinset]

@[simp]
lemma extNeighborFinset_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    extNeighborFinset G ∅ = ∅ := by
  ext; simp

/-- The relative external neighborhood $N_G(X, Y) = N_G(X) \cap Y$ as a `Finset V`. -/
noncomputable def relNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) : Finset V :=
  extNeighborFinset G X ∩ Y

/-- Definitional unfolding of `relNeighborFinset`. -/
lemma relNeighborFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X Y : Finset V) :
    relNeighborFinset G X Y = extNeighborFinset G X ∩ Y := rfl

@[simp, norm_cast]
lemma coe_relNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X Y : Finset V) :
    (relNeighborFinset G X Y : Set V) = relNeighborSet G X Y := by
  ext u
  simp [relNeighborFinset, relNeighborSet]

@[simp, grind =]
lemma mem_relNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X Y : Finset V)
    (u : V) : u ∈ relNeighborFinset G X Y ↔ (∃ v ∈ X, G.Adj v u) ∧ u ∉ X ∧ u ∈ Y := by
  simp [relNeighborFinset, and_assoc]

lemma relNeighborFinset_subset_right [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) : relNeighborFinset G X Y ⊆ Y :=
  Finset.inter_subset_right

@[simp]
lemma relNeighborFinset_empty_left [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (Y : Finset V) : relNeighborFinset G ∅ Y = ∅ := by
  ext; simp

@[simp]
lemma relNeighborFinset_empty_right [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X : Finset V) : relNeighborFinset G X ∅ = ∅ := by
  ext; simp

lemma relNeighborFinset_mono_right [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    {Y₁ Y₂ : Finset V} (h : Y₁ ⊆ Y₂) :
    relNeighborFinset G X Y₁ ⊆ relNeighborFinset G X Y₂ :=
  Finset.inter_subset_inter_left h

lemma mem_relNeighborFinset_of_disjoint [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {X Y : Finset V} (hXY : Disjoint X Y) {u : V} :
    u ∈ relNeighborFinset G X Y ↔ (∃ v ∈ X, G.Adj v u) ∧ u ∈ Y := by
  rw [mem_relNeighborFinset]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
    fun ⟨h1, h3⟩ ↦ ⟨h1, Finset.disjoint_right.mp hXY h3, h3⟩⟩

/-- Relative neighborhood distributes over unions on the left when both parts are disjoint from
the target set `Y`. -/
lemma relNeighborFinset_union_left [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {X₁ X₂ Y : Finset V} (h₁ : Disjoint X₁ Y) (h₂ : Disjoint X₂ Y) :
    relNeighborFinset G (X₁ ∪ X₂) Y =
      relNeighborFinset G X₁ Y ∪ relNeighborFinset G X₂ Y := by
  ext u
  rw [mem_relNeighborFinset_of_disjoint G (Finset.disjoint_union_left.mpr ⟨h₁, h₂⟩),
    Finset.mem_union, mem_relNeighborFinset_of_disjoint G h₁,
    mem_relNeighborFinset_of_disjoint G h₂]
  aesop

/-- Relative neighborhood distributes over `biUnion` on the left when all component finsets are
disjoint from `Y`. -/
lemma relNeighborFinset_biUnion_left [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ℱ : Finset (Finset V)) (Y : Finset V) (hdisj : ∀ S ∈ ℱ, Disjoint S Y) :
    relNeighborFinset G (ℱ.biUnion id) Y = ℱ.biUnion fun S ↦ relNeighborFinset G S Y := by
  ext u
  have hdisjU : Disjoint (ℱ.biUnion id) Y := Finset.disjoint_left.mpr fun x hx hy ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨S, hS, hxS⟩
    exact Finset.disjoint_left.mp (hdisj S hS) hxS hy
  rw [mem_relNeighborFinset_of_disjoint G hdisjU, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v, hv, hadj⟩, huY⟩
    rcases Finset.mem_biUnion.mp hv with ⟨S, hS, hvS⟩
    exact ⟨S, hS, (mem_relNeighborFinset_of_disjoint G (hdisj S hS)).mpr ⟨⟨v, hvS, hadj⟩, huY⟩⟩
  · rintro ⟨S, hS, hu⟩
    obtain ⟨⟨v, hvS, hadj⟩, huY⟩ := (mem_relNeighborFinset_of_disjoint G (hdisj S hS)).mp hu
    exact ⟨⟨v, Finset.mem_biUnion.mpr ⟨S, hS, hvS⟩, hadj⟩, huY⟩

/-- Degree-bounded upper bound on the cardinality of a relative neighborhood. -/
lemma card_relNeighborFinset_le_mul [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Finset V} {d : ℕ}
    (hdeg : ∀ x ∈ X, (G.neighborFinset x ∩ Y).card ≤ d) :
    (relNeighborFinset G X Y).card ≤ d * X.card := by
  have hsub : relNeighborFinset G X Y ⊆ X.biUnion fun x ↦ G.neighborFinset x ∩ Y := by
    intro u hu
    obtain ⟨⟨x, hx, hadj⟩, _, huY⟩ := (mem_relNeighborFinset G X Y u).mp hu
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset x u).mpr hadj, huY⟩⟩
  calc (relNeighborFinset G X Y).card
      ≤ (X.biUnion fun x ↦ G.neighborFinset x ∩ Y).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ X, (G.neighborFinset x ∩ Y).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ X, d := Finset.sum_le_sum hdeg
    _ = d * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Bijection decomposing all independent sets of `G` with respect to a fixed independent set `I`
into pairs `(A, B)` where `A` is an independent set in `G[Iᶜ]` and
`B ⊆ I \ N_G(A, I)`. -/
noncomputable def indepFinsets_induce_equiv [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (Σ A : (G.induce (Iᶜ : Set V)).indepFinsets,
      {B : Finset V //
        B ⊆ I \ relNeighborFinset G (A.1.map ⟨Subtype.val, Subtype.val_injective⟩) I}) ≃
      G.indepFinsets where
  toFun p :=
    ⟨p.1.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ p.2.1, by
      rw [SimpleGraph.mem_indepFinsets]
      intro u hu v hv huv hadj
      simp only [Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_union,
        Set.mem_image, Finset.mem_coe, Subtype.exists, exists_and_right, exists_eq_right] at hu hv
      have hAind := (SimpleGraph.mem_indepFinsets _ _).mp p.1.2
      have hBsub := p.2.2
      rcases hu with ⟨huIc, huA⟩ | huB <;> rcases hv with ⟨hvIc, hvA⟩ | hvB
      · exact hAind huA hvA (fun h ↦ huv (congrArg Subtype.val h)) hadj
      · have hB := hBsub hvB
        rw [Finset.mem_sdiff, mem_relNeighborFinset] at hB
        apply hB.2
        refine ⟨⟨u, Finset.mem_map.mpr ⟨⟨u, huIc⟩, huA, rfl⟩, hadj⟩, ?_, hB.1⟩
        intro hvA_mem
        rcases Finset.mem_map.mp hvA_mem with ⟨v', _, hv'⟩
        change v'.1 = v at hv'
        exact v'.2 (Finset.mem_coe.mpr (hv' ▸ hB.1))
      · have hB := hBsub huB
        rw [Finset.mem_sdiff, mem_relNeighborFinset] at hB
        apply hB.2
        refine ⟨⟨v, Finset.mem_map.mpr ⟨⟨v, hvIc⟩, hvA, rfl⟩, hadj.symm⟩, ?_, hB.1⟩
        intro huA_mem
        rcases Finset.mem_map.mp huA_mem with ⟨u', _, hu'⟩
        change u'.1 = u at hu'
        exact u'.2 (Finset.mem_coe.mpr (hu' ▸ hB.1))
      · exact hI (Finset.mem_sdiff.mp (hBsub huB)).1 (Finset.mem_sdiff.mp (hBsub hvB)).1 huv hadj⟩
  invFun S :=
    ⟨⟨S.1.subtype (· ∈ (Iᶜ : Set V)), by
        rw [SimpleGraph.mem_indepFinsets]
        intro a ha b hb hab hadj
        simp only [Finset.mem_coe, Finset.mem_subtype] at ha hb
        exact (SimpleGraph.mem_indepFinsets G S.1).mp S.2 ha hb
          (fun h ↦ hab (Subtype.ext h)) hadj⟩,
      ⟨S.1 ∩ I, by
        intro b hb
        obtain ⟨hbS, hbI⟩ := Finset.mem_inter.mp hb
        refine Finset.mem_sdiff.mpr ⟨hbI, fun hrel ↦ ?_⟩
        obtain ⟨⟨a, ha, hadj⟩, _, _⟩ := (mem_relNeighborFinset G _ I b).mp hrel
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rw [Finset.mem_subtype] at ha'
        have haS : a'.1 ∈ S.1 := ha'
        have hne : a'.1 ≠ b := fun h ↦ a'.2 (Finset.mem_coe.mpr (h ▸ hbI))
        exact (SimpleGraph.mem_indepFinsets G S.1).mp S.2 haS hbS hne hadj⟩⟩
  left_inv p := by
    rcases p with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    ext1
    · ext x
      simp only [Finset.mem_subtype, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro (⟨_, hxA⟩ | hxB)
        · exact hxA
        · exact False.elim (x.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp (hB hxB)).1))
      · intro hxA
        exact Or.inl ⟨x.2, hxA⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨⟨hxIc, _⟩ | hxB, hxI⟩
        · exact False.elim (hxIc (Finset.mem_coe.mpr hxI))
        · exact hxB
      · intro hxB
        exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hB hxB)).1⟩
  right_inv S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_subtype,
      Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right,
      Finset.mem_inter, Set.mem_compl_iff, Finset.mem_coe]
    by_cases hxI : x ∈ I
    · simp [hxI]
    · simp [hxI]

@[simp]
lemma indepFinsets_induce_equiv_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (p : Σ A : (G.induce (Iᶜ : Set V)).indepFinsets,
      {B : Finset V //
        B ⊆ I \ relNeighborFinset G (A.1.map ⟨Subtype.val, Subtype.val_injective⟩) I}) :
    (indepFinsets_induce_equiv G hI p : Finset V) =
      p.1.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ p.2.1 := rfl

@[simp]
lemma indepFinsets_induce_equiv_symm_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (S : G.indepFinsets) :
    ((indepFinsets_induce_equiv G hI).symm S).2.1 = S.1 ∩ I := rfl

/-- Decomposition of the Merrifield–Simmons index $i(G)$ over independent sets $A$ in $G[I^c]$
for any independent set $I$. -/
theorem merrifieldSimmonsIndex_eq_sum_indep_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.merrifieldSimmonsIndex =
      ∑ A ∈ (G.induce (Iᶜ : Set V)).indepFinsets,
        2 ^ (I.card -
          (relNeighborFinset G (A.map ⟨Subtype.val, Subtype.val_injective⟩) I).card) := by
  classical
  rw [SimpleGraph.merrifieldSimmonsIndex_def, ← Fintype.card_coe,
    ← Fintype.card_congr (indepFinsets_induce_equiv G hI), Fintype.card_sigma,
    ← Finset.sum_coe_sort ((G.induce (Iᶜ : Set V)).indepFinsets)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  let S : Finset V := I \ relNeighborFinset G (A.1.map ⟨Subtype.val, Subtype.val_injective⟩) I
  have heq : Fintype.card {B : Finset V // B ⊆ S} = Fintype.card ↥(Finset.powerset S) :=
    Fintype.card_congr
      { toFun := fun B ↦ ⟨B.1, Finset.mem_powerset.mpr B.2⟩
        invFun := fun B ↦ ⟨B.1, Finset.mem_powerset.mp B.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Fintype.card_coe, Finset.card_powerset,
    Finset.card_sdiff_of_subset (relNeighborFinset_subset_right G _ I)]

/-- Real-valued form of `merrifieldSimmonsIndex_eq_sum_indep_compl`. -/
theorem merrifieldSimmonsIndex_eq_sum_indep_compl_real [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (G.merrifieldSimmonsIndex : ℝ) =
      ∑ A ∈ (G.induce (Iᶜ : Set V)).indepFinsets,
        (2 : ℝ) ^ ((I.card : ℤ) -
          (relNeighborFinset G (A.map ⟨Subtype.val, Subtype.val_injective⟩) I).card) := by
  rw [merrifieldSimmonsIndex_eq_sum_indep_compl G hI, Nat.cast_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hle : (relNeighborFinset G (A.map ⟨Subtype.val, Subtype.val_injective⟩) I).card ≤ I.card :=
    Finset.card_le_card (relNeighborFinset_subset_right G _ I)
  have hcast :
      ((I.card : ℤ) -
        (relNeighborFinset G (A.map ⟨Subtype.val, Subtype.val_injective⟩) I).card) =
      (((I.card -
        (relNeighborFinset G (A.map ⟨Subtype.val, Subtype.val_injective⟩) I).card) : ℕ) : ℤ) := by
    omega
  rw [hcast, zpow_natCast]
  norm_cast

end ExternalNeighborhoods

/-! ### 3. Vertex Classes $\mathcal{E}_m^n(p)$ and Slices $A_q$ -/

section VertexClasses

/-- The coordinate sum $\sum_{i=1}^n v_i \pmod m$ of a vertex $v \in \mathbb{Z}_m^n$. -/
def vertexClass {m n : ℕ} [NeZero m] (v : Fin n → Fin m) : Fin m :=
  ∑ i : Fin n, v i

/-- Definitional unfolding of `vertexClass`. -/
lemma vertexClass_def {m n : ℕ} [NeZero m] (v : Fin n → Fin m) :
    vertexClass v = ∑ i : Fin n, v i := rfl

@[simp]
lemma vertexClass_snoc {m n : ℕ} [NeZero m] (u : Fin n → Fin m) (q : Fin m) :
    vertexClass (Fin.snoc u q) = vertexClass u + q := by
  simp [vertexClass, Fin.sum_univ_castSucc]

@[simp]
lemma vertexClass_neg {m n : ℕ} [NeZero m] (v : Fin n → Fin m) :
    vertexClass (-v) = -vertexClass v := by
  simp [vertexClass, Finset.sum_neg_distrib]

@[simp]
lemma vertexClass_update {m n : ℕ} [NeZero m] (v : Fin n → Fin m) (j : Fin n) (a : Fin m) :
    vertexClass (Function.update v j a) = vertexClass v - v j + a := by
  simp [vertexClass, Finset.sum_update_of_mem, add_comm]

/-- The vertex class $\mathcal{E}_m^n(p) = \{v \in \mathbb{Z}_m^n \mid \sum_i v_i = p\}$. -/
def classSet (m n : ℕ) [NeZero m] (p : Fin m) : Finset (Fin n → Fin m) :=
  Finset.univ.filter fun v ↦ vertexClass v = p

/-- Definitional unfolding of `classSet`. -/
lemma classSet_def (m n : ℕ) [NeZero m] (p : Fin m) :
    classSet m n p = Finset.univ.filter fun v ↦ vertexClass v = p := rfl

@[simp, grind =]
lemma mem_classSet {m n : ℕ} [NeZero m] {p : Fin m} {v : Fin n → Fin m} :
    v ∈ classSet m n p ↔ vertexClass v = p := by
  simp [classSet]

lemma pairwiseDisjoint_classSet (m n : ℕ) [NeZero m] :
    Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (classSet m n) := by
  intro p _ q _ hpq
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hvp hvq
  exact hpq ((mem_classSet.mp hvp).symm.trans (mem_classSet.mp hvq))

lemma biUnion_classSet_eq_univ (m n : ℕ) [NeZero m] :
    (Finset.univ : Finset (Fin m)).biUnion (classSet m n) = Finset.univ := by
  ext v
  simp [mem_classSet]

/-- For $n \ge 1$, each vertex class $\mathcal{E}_m^n(p)$ has cardinality $m^{n-1}$. -/
theorem card_classSet {m n : ℕ} [NeZero m] (hn : 1 ≤ n) (p : Fin m) :
    (classSet m n p).card = m ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    have heq : Fintype.card (classSet m (k + 1) p) = Fintype.card (Fin k → Fin m) := by
      refine Fintype.card_congr
        { toFun := fun v ↦ Fin.init v.1
          invFun := fun u ↦ ⟨Fin.snoc u (p - vertexClass u), mem_classSet.mpr (by simp)⟩
          left_inv := fun v ↦ Subtype.ext <| by
            have hv : vertexClass v.1 = p := mem_classSet.mp v.2
            have hlast : v.1 (Fin.last k) = p - vertexClass (Fin.init v.1) := by
              have hsnoc := congrArg vertexClass (Fin.snoc_init_self v.1)
              rw [vertexClass_snoc, hv] at hsnoc
              exact eq_sub_of_add_eq' hsnoc
            calc Fin.snoc (Fin.init v.1) (p - vertexClass (Fin.init v.1))
                = Fin.snoc (Fin.init v.1) (v.1 (Fin.last k)) := by rw [← hlast]
              _ = v.1 := Fin.snoc_init_self v.1
          right_inv := fun _ ↦ by simp }
    rw [← Fintype.card_coe (classSet m (k + 1) p), heq]
    simp

/-- For $m \ge 3$, every vertex class $\mathcal{E}_m^n(p)$ is an independent set in
$\mathbb{Z}_m^n$. -/
theorem isIndepSet_classSet {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (p : Fin m) :
    (discreteTorus m n).IsIndepSet (classSet m n p : Set (Fin n → Fin m)) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_classSet] at hu hv
  rw [discreteTorus_adj_iff (by omega)] at hadj
  rcases hadj with ⟨j, hdiff, heq⟩
  have hsum : vertexClass u - vertexClass v = u j - v j := by
    have hfin : ∑ i ∈ Finset.univ.erase j, u i = ∑ i ∈ Finset.univ.erase j, v i :=
      Finset.sum_congr rfl fun i hi ↦ heq i (Finset.ne_of_mem_erase hi)
    have hu' := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)
    have hv' := Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)
    calc vertexClass u - vertexClass v
        = (u j + ∑ i ∈ Finset.univ.erase j, u i) -
            (v j + ∑ i ∈ Finset.univ.erase j, v i) := by
          rw [vertexClass_def, vertexClass_def, ← hu', ← hv']
      _ = u j - v j := by rw [hfin]; exact add_sub_add_right_eq_sub (u j) (v j) _
  rw [hu, hv, sub_self] at hsum
  rcases hdiff with h1 | h1
  · have h0 : (1 : Fin m) = 0 := h1.symm.trans hsum.symm
    have hval := congrArg Fin.val h0
    change 1 % m = 0 % m at hval
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hval
    omega
  · have h0 : (1 : Fin m) = 0 := by
      calc (1 : Fin m) = v j - u j := h1.symm
        _ = -(u j - v j) := (neg_sub (u j) (v j)).symm
        _ = -0 := by rw [← hsum]
        _ = 0 := neg_zero
    have hval := congrArg Fin.val h0
    change 1 % m = 0 % m at hval
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hval
    omega

/-- The $q$-slice $\{u \in \mathbb{Z}_m^n \mid (u, q) \in A\}$ of a subset
$A \subseteq V(\mathbb{Z}_m^{n+1})$. -/
def sliceFinset {m n : ℕ} (A : Finset (Fin (n + 1) → Fin m)) (q : Fin m) :
    Finset (Fin n → Fin m) :=
  Finset.univ.filter fun u ↦ Fin.snoc u q ∈ A

/-- Definitional unfolding of `sliceFinset`. -/
lemma sliceFinset_def {m n : ℕ} (A : Finset (Fin (n + 1) → Fin m)) (q : Fin m) :
    sliceFinset A q = Finset.univ.filter fun u ↦ Fin.snoc u q ∈ A := rfl

@[simp, grind =]
lemma mem_sliceFinset {m n : ℕ} {A : Finset (Fin (n + 1) → Fin m)} {q : Fin m}
    {u : Fin n → Fin m} : u ∈ sliceFinset A q ↔ Fin.snoc u q ∈ A := by
  simp [sliceFinset]

/-- Partitioning a subset $A \subseteq V(\mathbb{Z}_m^{n+1})$ along the last coordinate sums its
slice cardinalities. -/
theorem card_eq_sum_card_sliceFinset {m n : ℕ} (A : Finset (Fin (n + 1) → Fin m)) :
    A.card = ∑ q : Fin m, (sliceFinset A q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v ↦ v (Fin.last n)) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  refine Finset.card_bij (fun v _ ↦ Fin.init v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvA, hvq⟩ := Finset.mem_filter.mp hv
    rw [mem_sliceFinset, ← hvq, Fin.snoc_init_self]
    exact hvA
  · intro v₁ hv₁ v₂ hv₂ hinit
    obtain ⟨_, hv₁q⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨_, hv₂q⟩ := Finset.mem_filter.mp hv₂
    calc v₁ = Fin.snoc (Fin.init v₁) (v₁ (Fin.last n)) := (Fin.snoc_init_self v₁).symm
      _ = Fin.snoc (Fin.init v₂) (v₂ (Fin.last n)) := by rw [hinit, hv₁q, hv₂q]
      _ = v₂ := Fin.snoc_init_self v₂
  · intro u hu
    refine ⟨Fin.snoc u q, Finset.mem_filter.mpr ⟨mem_sliceFinset.mp hu, by simp⟩, by simp⟩

@[simp]
lemma sliceFinset_classSet {m n : ℕ} [NeZero m] (p q : Fin m) :
    sliceFinset (classSet m (n + 1) p) q = classSet m n (p - q) := by
  ext u
  simp only [mem_sliceFinset, mem_classSet, vertexClass_snoc]
  exact ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩

lemma sliceFinset_inter_classSet {m n : ℕ} [NeZero m] (A : Finset (Fin (n + 1) → Fin m))
    (p q : Fin m) :
    sliceFinset (A ∩ classSet m (n + 1) p) q = sliceFinset A q ∩ classSet m n (p - q) := by
  ext u
  simp only [mem_sliceFinset, Finset.mem_inter, mem_classSet, vertexClass_snoc]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩

/-- Every $q$-slice of an independent set in $\mathbb{Z}_m^{n+1}$ is an independent set in
$\mathbb{Z}_m^n$. -/
lemma isIndepSet_sliceFinset {m n : ℕ} {A : Finset (Fin (n + 1) → Fin m)}
    (hA : (discreteTorus m (n + 1)).IsIndepSet (A : Set (Fin (n + 1) → Fin m))) (q : Fin m) :
    (discreteTorus m n).IsIndepSet (sliceFinset A q : Set (Fin n → Fin m)) := by
  intro u hu v hv huv hadj
  rw [Finset.mem_coe, mem_sliceFinset] at hu hv
  have hne : ((torusSliceIso m n q).symm u : Fin (n + 1) → Fin m) ≠
      ((torusSliceIso m n q).symm v : Fin (n + 1) → Fin m) :=
    Subtype.coe_ne_coe.mpr ((torusSliceIso m n q).symm.injective.ne huv)
  have hadj' : (discreteTorus m (n + 1)).Adj
      ((torusSliceIso m n q).symm u : Fin (n + 1) → Fin m)
      ((torusSliceIso m n q).symm v : Fin (n + 1) → Fin m) :=
    ((torusSliceIso m n q).symm.map_adj_iff).mpr hadj
  exact hA hu hv hne hadj'

end VertexClasses

/-! ### 4. Harris / FKG Inequality on $\{0, 1\}^k$ and Counterexample -/

section HarrisFKG

open MeasureTheory

/-- **Harris / FKG inequality for decreasing events on $\{0, 1\}^k$** under any product
probability measure $\mathbb{P} = \bigotimes_{i=1}^k \mu_i$. -/
theorem harris_pi_decreasing {k : ℕ} (μ : Fin k → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] {A B : Set (Fin k → Bool)}
    (hA : IsLowerSet A) (hB : IsLowerSet B) :
    (Measure.pi μ).real A * (Measure.pi μ).real B ≤ (Measure.pi μ).real (A ∩ B) := by
  classical
  let w : (Fin k → Bool)ᵒᵈ → ℝ := fun z ↦ ∏ i : Fin k, (μ i).real {OrderDual.ofDual z i}
  have hw_nonneg : ∀ z, 0 ≤ w z := fun z ↦
    Finset.prod_nonneg fun i _ ↦ measureReal_nonneg
  have hw_lsm : ProbabilityTheory.IsLogSupermodular w := by
    refine ⟨hw_nonneg, fun a b ↦ le_of_eq ?_⟩
    simp only [w, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsup : OrderDual.ofDual (a ⊔ b) i = OrderDual.ofDual a i ⊓ OrderDual.ofDual b i := rfl
    have hinf : OrderDual.ofDual (a ⊓ b) i = OrderDual.ofDual a i ⊔ OrderDual.ofDual b i := rfl
    rw [hsup, hinf]
    cases OrderDual.ofDual a i <;> cases OrderDual.ofDual b i <;> simp [mul_comm]
  have hpi_single : ∀ x : Fin k → Bool,
      (Measure.pi μ).real {x} = w (OrderDual.toDual x) := fun x ↦ by
    simp only [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, w, OrderDual.ofDual_toDual]
  have hpi_set : ∀ S : Set (Fin k → Bool),
      (Measure.pi μ).real S = ∑ z : (Fin k → Bool)ᵒᵈ,
        (OrderDual.ofDual ⁻¹' S).indicator w z := fun S ↦ by
    have hsum : (Measure.pi μ) S = ∑ x ∈ S.toFinset, (Measure.pi μ) {x} := by
      conv_lhs => rw [← Set.coe_toFinset S, ← sum_measure_singleton]
    rw [Measure.real, hsum, ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ _)]
    have hcongr' : (∑ x ∈ S.toFinset, ((Measure.pi μ) {x}).toReal) =
        ∑ x : Fin k → Bool, S.indicator (fun y ↦ w (OrderDual.toDual y)) x := by
      change (∑ x ∈ S.toFinset, (Measure.pi μ).real {x}) = _
      rw [Finset.sum_congr rfl fun x _ ↦ hpi_single x]
      rw [← Finset.sum_indicator_subset (fun y ↦ w (OrderDual.toDual y)) S.toFinset.subset_univ]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx]
    rw [hcongr']
    exact Fintype.sum_equiv OrderDual.ofDual _ _ fun _ ↦ rfl
  have hw_sum : ∑ z : (Fin k → Bool)ᵒᵈ, w z = 1 := by
    have hu := hpi_set Set.univ
    simp only [Set.preimage_univ, Set.indicator_univ] at hu
    rw [← hu]
    simp [Measure.real]
  have hfkg := ProbabilityTheory.fkg_sum_monotone hw_lsm
    (f := (OrderDual.ofDual ⁻¹' A).indicator (1 : (Fin k → Bool)ᵒᵈ → ℝ))
    (g := (OrderDual.ofDual ⁻¹' B).indicator (1 : (Fin k → Bool)ᵒᵈ → ℝ))
    (fun z₁ z₂ hz ↦ by
      by_cases h1 : OrderDual.ofDual z₁ ∈ A
      · have h2 : OrderDual.ofDual z₂ ∈ A := hA hz h1
        simp [h1, h2]
      · by_cases h2 : OrderDual.ofDual z₂ ∈ A <;> simp [h1, h2])
    (fun z₁ z₂ hz ↦ by
      by_cases h1 : OrderDual.ofDual z₁ ∈ B
      · have h2 : OrderDual.ofDual z₂ ∈ B := hB hz h1
        simp [h1, h2]
      · by_cases h2 : OrderDual.ofDual z₂ ∈ B <;> simp [h1, h2])
  have hmul : ∀ (S : Set (Fin k → Bool)) (z : (Fin k → Bool)ᵒᵈ),
      w z * (OrderDual.ofDual ⁻¹' S).indicator 1 z =
        (OrderDual.ofDual ⁻¹' S).indicator w z := fun S z ↦ by
    by_cases hz : OrderDual.ofDual z ∈ S <;> simp [hz]
  have hmul_inter : ∀ z : (Fin k → Bool)ᵒᵈ,
      w z * ((OrderDual.ofDual ⁻¹' A).indicator 1 z * (OrderDual.ofDual ⁻¹' B).indicator 1 z) =
        (OrderDual.ofDual ⁻¹' (A ∩ B)).indicator w z := fun z ↦ by
    by_cases ha : OrderDual.ofDual z ∈ A <;> by_cases hb : OrderDual.ofDual z ∈ B <;>
      simp [ha, hb]
  simp_rw [hmul A, hmul B, hmul_inter, hw_sum, one_mul] at hfkg
  rw [hpi_set A, hpi_set B, hpi_set (A ∩ B)]
  exact hfkg

/-- `ENNReal` form of `harris_pi_decreasing`. -/
theorem harris_pi_decreasing_ennreal {k : ℕ} (μ : Fin k → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] {A B : Set (Fin k → Bool)}
    (hA : IsLowerSet A) (hB : IsLowerSet B) :
    Measure.pi μ A * Measure.pi μ B ≤ Measure.pi μ (A ∩ B) := by
  have hreal := harris_pi_decreasing μ hA hB
  rw [← ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact hreal

/-- Counterexample showing that without a product-measure or FKG hypothesis, the Harris / FKG
inequality for decreasing events on $\{0, 1\}^2$ fails for a general probability measure. -/
theorem exists_measure_not_fkg_decreasing :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (A B : Set (Fin 2 → Bool)), IsLowerSet A ∧ IsLowerSet B ∧
        P.real (A ∩ B) < P.real A * P.real B := by
  let x₁ : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let x₂ : Fin 2 → Bool := fun i ↦ decide (i = 1)
  let P : Measure (Fin 2 → Bool) :=
    ((1 / 2 : ENNReal) • Measure.dirac x₁) + ((1 / 2 : ENNReal) • Measure.dirac x₂)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let A : Set (Fin 2 → Bool) := {x | x 0 = false}
  let B : Set (Fin 2 → Bool) := {x | x 1 = false}
  have hA : IsLowerSet A := fun a b hab ha ↦
    Bool.eq_false_of_le_false ((hab 0).trans_eq ha)
  have hB : IsLowerSet B := fun a b hab ha ↦
    Bool.eq_false_of_le_false ((hab 1).trans_eq ha)
  have hx1A : x₁ ∉ A := by simp [A, x₁]
  have hx2A : x₂ ∈ A := by simp [A, x₂]
  have hx1B : x₁ ∈ B := by simp [B, x₁]
  have hx2B : x₂ ∉ B := by simp [B, x₂]
  have hPA : P.real A = 1 / 2 := by
    simp [P, Measure.real, hx1A, hx2A]
  have hPB : P.real B = 1 / 2 := by
    simp [P, Measure.real, hx1B, hx2B]
  have hPAB : P.real (A ∩ B) = 0 := by
    have hx1 : x₁ ∉ A ∩ B := fun h ↦ hx1A h.1
    have hx2 : x₂ ∉ A ∩ B := fun h ↦ hx2B h.2
    simp [P, Measure.real, hx1, hx2]
  refine ⟨P, hP, A, B, hA, hB, ?_⟩
  rw [hPA, hPB, hPAB]
  norm_num

end HarrisFKG

end Papers.arxiv_2310_02747
