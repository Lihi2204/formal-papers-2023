module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Beame and Sajin Koroth, "On
   Disperser／Lifting Properties of the Index and Inner－Product Functions", lipics-itcs-2023-14,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.14. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_14.SemiStructuredLifting
public import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity Decision Trees, Tree-Like `Res(⊕)`, and Constant-Size Index Lifting

This module formalizes Proposition 2.8 and Theorem 4.4 of `lipics-itcs-2023-14`:

## Main definitions

* `ParityDecisionTree`: decision trees whose internal nodes query `𝔽₂`-parities of input bits.
* `IsAffineSubset`: affine subsets of `V → Bool` over `𝔽₂` (`x + y + z ∈ S` for `x, y, z ∈ S`).
* `ResXor.TreeDerivation`: semantic tree-like `Res(⊕)` derivations whose leaves are clauses of `φ`
  and whose internal nodes derive a linear clause `C` semantically implied by two premises `A, B`
  (`C ⊆ A ∪ B` on falsifying affine sets).
* `evalLiftInput`: packs Alice's bits `Fin N × Fin ℓ → Bool` and Bob's bits
  `Fin N × Fin (2 ^ ℓ) → Bool` into a single Boolean input to a parity decision tree.

## Main results

* `isAffineSubset_subset_union_iff`: over `𝔽₂`, if an affine subset `C` is covered by the union of
  two affine subsets `A ∪ B`, then either `C ⊆ A`, `C ⊆ B`, or some parity function separates
  `C ∩ A` and `C ∩ B`.
* `proposition_2_8_toParityDecisionTree`, `proposition_2_8_toResXor`: bidirectional conversion
  between tree-like `Res(⊕)` refutations of `φ` and parity decision trees finding falsified clauses
  of `φ`, preserving leaf count, node count, and depth (Itsykson--Sokolov).
* `theorem_4_4_rel`, `theorem_4_4_fun`: for every `ℓ ≥ 2` (`m = 2^ℓ ≥ 4`), any parity decision
  tree `T_⊕` solving `R ∘ IND_m^N` yields a standard decision tree `T` solving `R` with
  `T.depth ≤ T_⊕.depth`, `2 ^ T.depth ≤ T_⊕.leafCount`, `T.leafCount ≤ T_⊕.leafCount`, and
  `T.nodeCount ≤ T_⊕.nodeCount`.
-/

open Finset

namespace Papers.lipics_itcs_2023_14

public section

/-! ### Parity decision trees -/

/-- A parity decision tree over Boolean variables indexed by `ι` with outputs in `O`:
each internal node queries `parityOn S w` and branches to `ifFalse` or `ifTrue`. -/
inductive ParityDecisionTree (ι : Type*) (O : Type*) where
  /-- Output `o`. -/
  | leaf (o : O)
  /-- Query `parityOn S w`, continuing with `ifFalse` or `ifTrue`. -/
  | node (S : Finset ι) (ifFalse ifTrue : ParityDecisionTree ι O)

namespace ParityDecisionTree

variable {ι O : Type*}

/-- Evaluate a parity decision tree on a Boolean assignment `w : ι → Bool`. -/
def eval : ParityDecisionTree ι O → (ι → Bool) → O
  | leaf o, _ => o
  | node S t₀ t₁, w => cond (Cslib.parityOn S w) (t₁.eval w) (t₀.eval w)

/-- Depth (longest root-to-leaf path) of a parity decision tree. -/
def depth : ParityDecisionTree ι O → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- Number of leaves of a parity decision tree. -/
def leafCount : ParityDecisionTree ι O → ℕ
  | leaf _ => 1
  | node _ t₀ t₁ => t₀.leafCount + t₁.leafCount

/-- Total number of nodes (leaves + internal nodes) of a parity decision tree. -/
def nodeCount : ParityDecisionTree ι O → ℕ
  | leaf _ => 1
  | node _ t₀ t₁ => t₀.nodeCount + t₁.nodeCount + 1

@[simp] theorem eval_leaf (o : O) (w : ι → Bool) : (leaf o).eval w = o := by rfl

@[simp] theorem eval_node (S : Finset ι) (t₀ t₁ : ParityDecisionTree ι O) (w : ι → Bool) :
    (node S t₀ t₁).eval w = cond (Cslib.parityOn S w) (t₁.eval w) (t₀.eval w) := by rfl

@[simp] theorem depth_leaf (o : O) : (leaf o : ParityDecisionTree ι O).depth = 0 := by rfl

@[simp] theorem depth_node (S : Finset ι) (t₀ t₁ : ParityDecisionTree ι O) :
    (node S t₀ t₁).depth = max t₀.depth t₁.depth + 1 := by rfl

@[simp] theorem leafCount_leaf (o : O) : (leaf o : ParityDecisionTree ι O).leafCount = 1 := by rfl

@[simp] theorem leafCount_node (S : Finset ι) (t₀ t₁ : ParityDecisionTree ι O) :
    (node S t₀ t₁).leafCount = t₀.leafCount + t₁.leafCount := by rfl

@[simp] theorem nodeCount_leaf (o : O) : (leaf o : ParityDecisionTree ι O).nodeCount = 1 := by rfl

@[simp] theorem nodeCount_node (S : Finset ι) (t₀ t₁ : ParityDecisionTree ι O) :
    (node S t₀ t₁).nodeCount = t₀.nodeCount + t₁.nodeCount + 1 := by rfl

/-- Every parity decision tree has at least one leaf. -/
theorem leafCount_pos : (t : ParityDecisionTree ι O) → 0 < t.leafCount
  | leaf _ => Nat.one_pos
  | node _ t₀ _ => Nat.add_pos_left t₀.leafCount_pos _

/-- A full binary tree satisfies `nodeCount + 1 = 2 * leafCount`. -/
theorem nodeCount_add_one_eq_two_mul_leafCount :
    (t : ParityDecisionTree ι O) → t.nodeCount + 1 = 2 * t.leafCount
  | leaf _ => rfl
  | node _ t₀ t₁ => by
    have h0 := t₀.nodeCount_add_one_eq_two_mul_leafCount
    have h1 := t₁.nodeCount_add_one_eq_two_mul_leafCount
    simp only [nodeCount_node, leafCount_node]
    omega

/-- A parity decision tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth :
    (t : ParityDecisionTree ι O) → t.leafCount ≤ 2 ^ t.depth
  | leaf _ => le_rfl
  | node _ t₀ t₁ => by
    have h0 := t₀.leafCount_le_two_pow_depth
    have h1 := t₁.leafCount_le_two_pow_depth
    have hm0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hm1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leafCount_node, depth_node, pow_succ]
    omega

/-- Map a function over the leaves of a parity decision tree. -/
def map {O' : Type*} (f : O → O') : ParityDecisionTree ι O → ParityDecisionTree ι O'
  | leaf o => leaf (f o)
  | node S t₀ t₁ => node S (t₀.map f) (t₁.map f)

@[simp] theorem eval_map {O' : Type*} (f : O → O') (t : ParityDecisionTree ι O) (w : ι → Bool) :
    (t.map f).eval w = f (t.eval w) := by
  induction t with
  | leaf o => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
    simp only [map, eval_node]
    cases Cslib.parityOn S w <;> simp [ih₀, ih₁]

@[simp] theorem leafCount_map {O' : Type*} (f : O → O') (t : ParityDecisionTree ι O) :
    (t.map f).leafCount = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [map, ih₀, ih₁]

@[simp] theorem nodeCount_map {O' : Type*} (f : O → O') (t : ParityDecisionTree ι O) :
    (t.map f).nodeCount = t.nodeCount := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [map, ih₀, ih₁]

@[simp] theorem depth_map {O' : Type*} (f : O → O') (t : ParityDecisionTree ι O) :
    (t.map f).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [map, ih₀, ih₁]

/-- A parity decision tree solves a relation `R : (ι → Bool) → O → Prop`. -/
def Solves (t : ParityDecisionTree ι O) (R : (ι → Bool) → O → Prop) : Prop :=
  ∀ w : ι → Bool, R w (t.eval w)

/-- A parity decision tree computes a function `f : (ι → Bool) → O`. -/
def Computes (t : ParityDecisionTree ι O) (f : (ι → Bool) → O) : Prop :=
  ∀ w : ι → Bool, t.eval w = f w

/-- A parity decision tree finds a falsified clause of CNF `φ` on every Boolean assignment. -/
def FindsFalsifiedClause (t : ParityDecisionTree ι (Cslib.Logic.PL.Clause ι))
    (φ : Cslib.Logic.PL.CNF ι) : Prop :=
  ∀ w : ι → Bool, t.eval w ∈ φ ∧ (t.eval w).eval w = false

theorem findsFalsifiedClause_mk {t : ParityDecisionTree ι (Cslib.Logic.PL.Clause ι)}
    {φ : Cslib.Logic.PL.CNF ι}
    (h : ∀ w : ι → Bool, t.eval w ∈ φ ∧ (t.eval w).eval w = false) :
    t.FindsFalsifiedClause φ := h

end ParityDecisionTree

/-! ### Affine subsets over `𝔽₂` and the Affine Union Lemma -/

/-- A subset `S ⊆ (V → Bool)` is *affine over `𝔽₂`* if it is closed under 3-point sums
`x + y + z` (equivalently, it is empty or a coset of a linear subspace of `𝔽₂^V`). -/
def IsAffineSubset {V : Type*} (S : Set (V → Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z ∈ S

theorem isAffineSubset_univ {V : Type*} : IsAffineSubset (Set.univ : Set (V → Bool)) :=
  fun _ _ _ _ _ _ => Set.mem_univ _

theorem isAffineSubset_inter_parity {V : Type*} (S : Set (V → Bool)) (hS : IsAffineSubset S)
    (T : Finset V) (b : Bool) :
    IsAffineSubset (S ∩ {z : V → Bool | Cslib.parityOn T z = b}) := by
  rintro x ⟨hxS, hxP⟩ y ⟨hyS, hyP⟩ z ⟨hzS, hzP⟩
  refine ⟨hS x hxS y hyS z hzS, ?_⟩
  simp only [Set.mem_ofPred_eq] at hxP hyP hzP ⊢
  rw [Cslib.parityOn_add, Cslib.parityOn_add, hxP, hyP, hzP]
  cases b <;> rfl

/-- The set of assignments falsifying a propositional clause `c` is an affine subset (a subcube). -/
theorem isAffineSubset_clauseFalsifying {V : Type*} (c : Cslib.Logic.PL.Clause V) :
    IsAffineSubset {z : V → Bool | c.eval z = false} := by
  intro x hx y hy z hz
  simp only [Set.mem_ofPred_eq, Cslib.Logic.PL.Clause.eval_eq_false_iff] at hx hy hz ⊢
  intro l hl
  have h1 := hx l hl
  have h2 := hy l hl
  have h3 := hz l hl
  simp only [Pi.add_apply]
  cases hxl : x l.1 <;> cases hyl : y l.1 <;> cases hzl : z l.1 <;>
    cases hl2 : l.2 <;> simp_all [Bool.add_eq_xor]

private theorem pi_bool_add_self {V : Type*} (x : V → Bool) : x + x = 0 :=
  funext fun v => by simp [Pi.add_apply, Bool.add_eq_xor, Bool.zero_eq_false]

/-- Helper: every additive homomorphism `(V → Bool) →+ Bool` is `Cslib.parityOn S` for a
unique `S : Finset V`. -/
private theorem exists_parityOn_of_addMonoidHom {V : Type*} [Finite V]
    (G : (V → Bool) →+ Bool) :
    ∃ S : Finset V, ∀ z : V → Bool, G z = Cslib.parityOn S z := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun v => G (Pi.single v true) = true
  refine ⟨S, fun z => ?_⟩
  let supp : Finset V := Finset.univ.filter fun v => z v = true
  have hz : z = ∑ v ∈ supp, Pi.single v true := by
    funext u
    rw [Finset.sum_apply]
    by_cases hu : z u = true
    · have hum : u ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
      rw [Finset.sum_eq_single u]
      · simp [hu]
      · intro b _ hbu; simp [Pi.single_eq_of_ne (Ne.symm hbu), Bool.zero_eq_false]
      · intro h; exact absurd hum h
    · have huF : z u = false := by cases h : z u <;> simp_all
      rw [Finset.sum_eq_zero]
      · exact huF
      · intro b hb
        have hbu : u ≠ b := fun h => hu (h ▸ (Finset.mem_filter.1 hb).2)
        simp [Pi.single_eq_of_ne hbu]
  rw [hz, map_sum, Cslib.parityOn_eq_sum]
  have hL : ∑ v ∈ supp, G (Pi.single v true) = ∑ v ∈ supp ∩ S, (true : Bool) := by
    rw [← Finset.sum_subset Finset.inter_subset_left]
    · refine Finset.sum_congr rfl fun v hv => ?_
      exact (Finset.mem_filter.1 (Finset.mem_inter.1 hv).2).2
    · intro v hv hvS
      have hne : G (Pi.single v true) ≠ true := fun h =>
        hvS (Finset.mem_inter.2 ⟨hv, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
      cases h : G (Pi.single v true) <;> simp_all [Bool.zero_eq_false]
  have hR : ∑ v ∈ S, (∑ u ∈ supp, (Pi.single u true : V → Bool)) v =
      ∑ v ∈ supp ∩ S, (true : Bool) := by
    rw [Finset.sum_congr rfl (fun v _ => by
      have : (∑ u ∈ supp, (Pi.single u true : V → Bool)) v = z v := congrFun hz.symm v
      exact this)]
    rw [Finset.inter_comm, ← Finset.sum_subset Finset.inter_subset_left]
    · refine Finset.sum_congr rfl fun v hv => ?_
      exact (Finset.mem_filter.1 (Finset.mem_inter.1 hv).2).2
    · intro v hv hvsupp
      have hne : z v ≠ true := fun h =>
        hvsupp (Finset.mem_inter.2 ⟨hv, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
      cases h : z v <;> simp_all [Bool.zero_eq_false]
  rw [hL, hR]

/-- Helper: extend an additive map `g` defined on an `𝔽₂`-subspace `U ⊆ (V → Bool)` to an
additive homomorphism `G : (V → Bool) →+ Bool`. -/
private theorem exists_extend_addMonoidHom {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (k : ℕ) (U : Finset (V → Bool)),
      (Finset.univ \ U).card ≤ k →
      (0 : V → Bool) ∈ U →
      (∀ u ∈ U, ∀ v ∈ U, u + v ∈ U) →
      ∀ g : (V → Bool) → Bool,
      g 0 = false →
      (∀ u ∈ U, ∀ v ∈ U, g (u + v) = (g u ^^ g v)) →
      ∃ G : (V → Bool) →+ Bool, ∀ u ∈ U, G u = g u := by
  intro k
  induction k with
  | zero =>
    intro U hk _ _ g hg0 hgadd
    have hU : U = Finset.univ := by
      have h0 : (Finset.univ \ U).card = 0 := Nat.eq_zero_of_le_zero hk
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      exact Finset.Subset.antisymm (Finset.subset_univ _) h0
    refine ⟨AddMonoidHom.mk ⟨g, hg0⟩
      (fun u v => hgadd u (hU ▸ Finset.mem_univ _) v (hU ▸ Finset.mem_univ _)),
      fun _ _ => rfl⟩
  | succ k ih =>
    intro U hk h0 hadd g hg0 hgadd
    by_cases hfull : (Finset.univ \ U).Nonempty
    · obtain ⟨e, he⟩ := hfull
      have heU : e ∉ U := (Finset.mem_sdiff.1 he).2
      let U' : Finset (V → Bool) := Finset.univ.filter fun u => u ∈ U ∨ u + e ∈ U
      have hUsub : U ⊆ U' := fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl hu⟩
      have heU' : e ∈ U' := Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (by
        rw [pi_bool_add_self e]; exact h0)⟩
      have hcard' : (Finset.univ \ U').card ≤ k := by
        have hss : Finset.univ \ U' ⊂ Finset.univ \ U := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hUsub, fun hEq => ?_⟩
          have : e ∈ Finset.univ \ U' := hEq ▸ he
          exact (Finset.mem_sdiff.1 this).2 heU'
        have hlt := Finset.card_lt_card hss
        omega
      have hadd' : ∀ u ∈ U', ∀ v ∈ U', u + v ∈ U' := by
        intro u hu v hv
        rw [Finset.mem_filter] at hu hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hu.2 with huU | hueU <;> rcases hv.2 with hvU | hveU
        · exact Or.inl (hadd u huU v hvU)
        · refine Or.inr ?_
          have := hadd u huU (v + e) hveU
          rwa [← add_assoc] at this
        · refine Or.inr ?_
          have := hadd (u + e) hueU v hvU
          have hcomm : u + e + v = u + v + e := by abel
          rwa [hcomm] at this
        · refine Or.inl ?_
          have := hadd (u + e) hueU (v + e) hveU
          have hcan : (u + e) + (v + e) = u + v := by
            calc (u + e) + (v + e) = (u + v) + (e + e) := by abel
              _ = u + v + 0 := by rw [pi_bool_add_self e]
              _ = u + v := add_zero _
          rwa [hcan] at this
      have hdisj : ∀ u : V → Bool, u ∈ U → u + e ∉ U := by
        intro u hu hue
        have : u + (u + e) ∈ U := hadd u hu (u + e) hue
        have hcan : u + (u + e) = e := by
          rw [← add_assoc, pi_bool_add_self u, zero_add]
        exact heU (hcan ▸ this)
      let g' : (V → Bool) → Bool := fun u => if u ∈ U then g u else g (u + e)
      have hg'0 : g' 0 = false := by simp [g', h0, hg0]
      have hg'add : ∀ u ∈ U', ∀ v ∈ U', g' (u + v) = (g' u ^^ g' v) := by
        intro u hu v hv
        rcases (Finset.mem_filter.1 hu).2 with huU | hueU <;>
          rcases (Finset.mem_filter.1 hv).2 with hvU | hveU
        · have huv : u + v ∈ U := hadd u huU v hvU
          simp [g', huU, hvU, huv, hgadd u huU v hvU]
        · have hvnot : v ∉ U := fun hvU => hdisj v hvU hveU
          have huv_e : (u + v) + e ∈ U := by
            have := hadd u huU (v + e) hveU
            rwa [← add_assoc] at this
          have huv_not : u + v ∉ U := fun huvU => hdisj (u + v) huvU huv_e
          simp only [g', huU, hvnot, huv_not, ↓reduceIte]
          have := hgadd u huU (v + e) hveU
          rwa [← add_assoc] at this
        · have hunot : u ∉ U := fun huU => hdisj u huU hueU
          have huv_e : (u + v) + e ∈ U := by
            have := hadd (u + e) hueU v hvU
            have hcomm : u + e + v = u + v + e := by abel
            rwa [hcomm] at this
          have huv_not : u + v ∉ U := fun huvU => hdisj (u + v) huvU huv_e
          simp only [g', hunot, hvU, huv_not, ↓reduceIte]
          have := hgadd (u + e) hueU v hvU
          have hcomm : u + e + v = u + v + e := by abel
          rwa [hcomm] at this
        · have hunot : u ∉ U := fun huU => hdisj u huU hueU
          have hvnot : v ∉ U := fun hvU => hdisj v hvU hveU
          have huv : u + v ∈ U := by
            have := hadd (u + e) hueU (v + e) hveU
            have hcan : (u + e) + (v + e) = u + v := by
              calc (u + e) + (v + e) = (u + v) + (e + e) := by abel
                _ = u + v + 0 := by rw [pi_bool_add_self e]
                _ = u + v := add_zero _
            rwa [hcan] at this
          simp only [g', hunot, hvnot, huv, ↓reduceIte]
          have := hgadd (u + e) hueU (v + e) hveU
          have hcan : (u + e) + (v + e) = u + v := by
            calc (u + e) + (v + e) = (u + v) + (e + e) := by abel
              _ = u + v + 0 := by rw [pi_bool_add_self e]
              _ = u + v := add_zero _
          rwa [hcan] at this
      obtain ⟨G, hG⟩ := ih U' hcard' (hUsub h0) hadd' g' hg'0 hg'add
      refine ⟨G, fun u hu => ?_⟩
      rw [hG u (hUsub hu)]
      simp [g', hu]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hfull
      have hU : U = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hfull
      refine ⟨AddMonoidHom.mk ⟨g, hg0⟩
        (fun u v => hgadd u (hU ▸ Finset.mem_univ _) v (hU ▸ Finset.mem_univ _)),
        fun _ _ => rfl⟩

/-- **Affine union lemma over `𝔽₂`**:
If an affine subset `C` is covered by the union of two affine subsets `A ∪ B`, then either
`C ⊆ A`, `C ⊆ B`, or there exists a parity function `parityOn S` separating `C ∩ A` and `C ∩ B`. -/
theorem isAffineSubset_subset_union_iff {V : Type*} [Finite V]
    {C A B : Set (V → Bool)}
    (hC : IsAffineSubset C) (hA : IsAffineSubset A) (hB : IsAffineSubset B)
    (hsub : C ⊆ A ∪ B) :
    C ⊆ A ∨ C ⊆ B ∨
      ∃ (S : Finset V) (c : Bool),
        (∀ z ∈ C, z ∈ A ↔ Cslib.parityOn S z = c) ∧
        (∀ z ∈ C, z ∈ B ↔ Cslib.parityOn S z = !c) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hCA : C ⊆ A
  · exact Or.inl hCA
  by_cases hCB : C ⊆ B
  · exact Or.inr (Or.inl hCB)
  right; right
  rw [Set.not_subset] at hCA hCB
  obtain ⟨y₀, hy₀C, hy₀A⟩ := hCA
  obtain ⟨x₀, hx₀C, hx₀B⟩ := hCB
  have hx₀A : x₀ ∈ A := (hsub hx₀C).resolve_right hx₀B
  have hy₀B : y₀ ∈ B := (hsub hy₀C).resolve_left hy₀A
  have hdisj : ∀ w ∈ C, ¬(w ∈ A ∧ w ∈ B) := by
    intro w hwC ⟨hwA, hwB⟩
    have huC : x₀ + y₀ + w ∈ C := hC x₀ hx₀C y₀ hy₀C w hwC
    rcases hsub huC with huA | huB
    · have : y₀ ∈ A := by
        have h := hA x₀ hx₀A w hwA (x₀ + y₀ + w) huA
        have hcan : x₀ + w + (x₀ + y₀ + w) = y₀ := by
          calc x₀ + w + (x₀ + y₀ + w) = (x₀ + x₀) + (w + w) + y₀ := by abel
            _ = 0 + 0 + y₀ := by rw [pi_bool_add_self x₀, pi_bool_add_self w]
            _ = y₀ := by simp
        rwa [hcan] at h
      exact hy₀A this
    · have : x₀ ∈ B := by
        have h := hB y₀ hy₀B w hwB (x₀ + y₀ + w) huB
        have hcan : y₀ + w + (x₀ + y₀ + w) = x₀ := by
          calc y₀ + w + (x₀ + y₀ + w) = (y₀ + y₀) + (w + w) + x₀ := by abel
            _ = 0 + 0 + x₀ := by rw [pi_bool_add_self y₀, pi_bool_add_self w]
            _ = x₀ := by simp
        rwa [hcan] at h
      exact hx₀B this
  let U : Finset (V → Bool) := Finset.univ.filter fun v => x₀ + v ∈ C
  have h0U : (0 : V → Bool) ∈ U := by simp [U, hx₀C]
  have haddU : ∀ u ∈ U, ∀ v ∈ U, u + v ∈ U := by
    intro u hu v hv
    have huC : x₀ + u ∈ C := (Finset.mem_filter.1 hu).2
    have hvC : x₀ + v ∈ C := (Finset.mem_filter.1 hv).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h := hC (x₀ + u) huC (x₀ + v) hvC x₀ hx₀C
    have hcan : (x₀ + u) + (x₀ + v) + x₀ = x₀ + (u + v) := by
      calc (x₀ + u) + (x₀ + v) + x₀ = (x₀ + x₀) + x₀ + (u + v) := by abel
        _ = 0 + x₀ + (u + v) := by rw [pi_bool_add_self x₀]
        _ = x₀ + (u + v) := by rw [zero_add]
    rwa [hcan] at h
  have hWadd : ∀ u v, x₀ + u ∈ A → x₀ + v ∈ A → x₀ + (u + v) ∈ A := by
    intro u v huA hvA
    have h := hA (x₀ + u) huA (x₀ + v) hvA x₀ hx₀A
    have hcan : (x₀ + u) + (x₀ + v) + x₀ = x₀ + (u + v) := by
      calc (x₀ + u) + (x₀ + v) + x₀ = (x₀ + x₀) + x₀ + (u + v) := by abel
        _ = 0 + x₀ + (u + v) := by rw [pi_bool_add_self x₀]
        _ = x₀ + (u + v) := by rw [zero_add]
    rwa [hcan] at h
  have hBsum : ∀ u ∈ U, ∀ v ∈ U, x₀ + u ∉ A → x₀ + v ∉ A → x₀ + (u + v) ∈ A := by
    intro u hu v hv huA hvA
    have huB : x₀ + u ∈ B := (hsub (Finset.mem_filter.1 hu).2).resolve_left huA
    have hvB : x₀ + v ∈ B := (hsub (Finset.mem_filter.1 hv).2).resolve_left hvA
    have huvC : x₀ + (u + v) ∈ C := (Finset.mem_filter.1 (haddU u hu v hv)).2
    refine (hsub huvC).resolve_right fun huvB => hx₀B ?_
    have h := hB (x₀ + u) huB (x₀ + v) hvB (x₀ + (u + v)) huvB
    have hcan : (x₀ + u) + (x₀ + v) + (x₀ + (u + v)) = x₀ := by
      calc (x₀ + u) + (x₀ + v) + (x₀ + (u + v))
          = (x₀ + x₀) + (u + u) + (v + v) + x₀ := by abel
        _ = 0 + 0 + 0 + x₀ := by rw [pi_bool_add_self x₀, pi_bool_add_self u, pi_bool_add_self v]
        _ = x₀ := by simp
    rwa [hcan] at h
  let g : (V → Bool) → Bool := fun v => decide (x₀ + v ∉ A)
  have hg0 : g 0 = false := by simp [g, hx₀A]
  have hgadd : ∀ u ∈ U, ∀ v ∈ U, g (u + v) = (g u ^^ g v) := by
    intro u hu v hv
    by_cases huA : x₀ + u ∈ A <;> by_cases hvA : x₀ + v ∈ A
    · have huvA : x₀ + (u + v) ∈ A := hWadd u v huA hvA
      simp [g, huA, hvA, huvA]
    · have huvNotA : x₀ + (u + v) ∉ A := fun huvA => hvA (by
        have h := hWadd u (u + v) huA huvA
        have hcan : u + (u + v) = v := by rw [← add_assoc, pi_bool_add_self u, zero_add]
        rwa [hcan] at h)
      simp [g, huA, hvA, huvNotA]
    · have huvNotA : x₀ + (u + v) ∉ A := fun huvA => huA (by
        have h := hWadd v (u + v) hvA huvA
        have hcan : v + (u + v) = u := by
          calc v + (u + v) = (v + v) + u := by abel
            _ = 0 + u := by rw [pi_bool_add_self v]
            _ = u := zero_add _
        rwa [hcan] at h)
      simp [g, huA, hvA, huvNotA]
    · have huvA : x₀ + (u + v) ∈ A := hBsum u hu v hv huA hvA
      simp [g, huA, hvA, huvA]
  obtain ⟨G, hG⟩ := exists_extend_addMonoidHom (Finset.univ \ U).card U le_rfl h0U haddU g hg0 hgadd
  obtain ⟨S, hS⟩ := exists_parityOn_of_addMonoidHom G
  refine ⟨S, Cslib.parityOn S x₀, fun z hz => ?_, fun z hz => ?_⟩
  · have hvU : x₀ + z ∈ U := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hcan : x₀ + (x₀ + z) = z := by rw [← add_assoc, pi_bool_add_self x₀, zero_add]
      rwa [hcan]
    have hGz := hG (x₀ + z) hvU
    rw [hS, Cslib.parityOn_add] at hGz
    have hcan : x₀ + (x₀ + z) = z := by rw [← add_assoc, pi_bool_add_self x₀, zero_add]
    simp only [g, hcan] at hGz
    by_cases hzA : z ∈ A
    · simp only [hzA, true_iff]
      simp only [hzA, not_true_eq_false, decide_false] at hGz
      revert hGz
      cases Cslib.parityOn S x₀ <;> cases Cslib.parityOn S z <;> decide
    · simp only [hzA, false_iff]
      simp only [hzA, not_false_eq_true, decide_true] at hGz
      revert hGz
      cases Cslib.parityOn S x₀ <;> cases Cslib.parityOn S z <;> decide
  · have hvU : x₀ + z ∈ U := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hcan : x₀ + (x₀ + z) = z := by rw [← add_assoc, pi_bool_add_self x₀, zero_add]
      rwa [hcan]
    have hGz := hG (x₀ + z) hvU
    rw [hS, Cslib.parityOn_add] at hGz
    have hcan : x₀ + (x₀ + z) = z := by rw [← add_assoc, pi_bool_add_self x₀, zero_add]
    simp only [g, hcan] at hGz
    have hzB_iff : z ∈ B ↔ z ∉ A :=
      ⟨fun hzB hzA => hdisj z hz ⟨hzA, hzB⟩, fun hzA => (hsub hz).resolve_left hzA⟩
    rw [hzB_iff]
    by_cases hzA : z ∈ A
    · simp only [hzA, not_true_eq_false, false_iff]
      simp only [hzA, not_true_eq_false, decide_false] at hGz
      revert hGz
      cases Cslib.parityOn S x₀ <;> cases Cslib.parityOn S z <;> decide
    · simp only [hzA, not_false_eq_true, true_iff]
      simp only [hzA, not_false_eq_true, decide_true] at hGz
      revert hGz
      cases Cslib.parityOn S x₀ <;> cases Cslib.parityOn S z <;> decide

/-! ### Semantic tree-like `Res(⊕)` derivations and Proposition 2.8 -/

namespace ResXor

/-- A semantic tree-like `Res(⊕)` derivation from CNF `φ`, indexed by the affine set `C` of
assignments falsifying the derived linear clause. A refutation is a derivation of `Set.univ`
(the empty clause `⊥`). -/
inductive TreeDerivation {V : Type*} (φ : Cslib.Logic.PL.CNF V) : Set (V → Bool) → Type _
  /-- An axiom clause `c ∈ φ`, falsified on `{z | c.eval z = false}`. -/
  | axiom_ (c : Cslib.Logic.PL.Clause V) (hc : c ∈ φ) :
      TreeDerivation φ {z : V → Bool | c.eval z = false}
  /-- Semantic binary inference: `A ∧ B ⊨ C` (`C ⊆ A ∪ B` on falsifying affine sets). -/
  | infer {A B C : Set (V → Bool)} (hC : IsAffineSubset C) (hsub : C ⊆ A ∪ B)
      (d₁ : TreeDerivation φ A) (d₂ : TreeDerivation φ B) : TreeDerivation φ C

namespace TreeDerivation

variable {V : Type*} {φ : Cslib.Logic.PL.CNF V}

/-- Number of leaves of a tree-like `Res(⊕)` derivation. -/
def leafCount : {C : Set (V → Bool)} → TreeDerivation φ C → ℕ
  | _, axiom_ _ _ => 1
  | _, infer _ _ d₁ d₂ => d₁.leafCount + d₂.leafCount

/-- Total number of nodes (leaves + internal nodes) of a tree-like `Res(⊕)` derivation. -/
def nodeCount : {C : Set (V → Bool)} → TreeDerivation φ C → ℕ
  | _, axiom_ _ _ => 1
  | _, infer _ _ d₁ d₂ => d₁.nodeCount + d₂.nodeCount + 1

/-- Depth of a tree-like `Res(⊕)` derivation. -/
def depth : {C : Set (V → Bool)} → TreeDerivation φ C → ℕ
  | _, axiom_ _ _ => 0
  | _, infer _ _ d₁ d₂ => max d₁.depth d₂.depth + 1

/-- Every derivable falsifying set is an affine subset of `V → Bool`. -/
theorem isAffineSubset : {C : Set (V → Bool)} → TreeDerivation φ C → IsAffineSubset C
  | _, axiom_ c _ => isAffineSubset_clauseFalsifying c
  | _, infer hC _ _ _ => hC

theorem leafCount_pos : {C : Set (V → Bool)} → (d : TreeDerivation φ C) → 0 < d.leafCount
  | _, axiom_ _ _ => Nat.one_pos
  | _, infer _ _ d₁ _ => Nat.add_pos_left d₁.leafCount_pos _

theorem nodeCount_add_one_eq_two_mul_leafCount :
    {C : Set (V → Bool)} → (d : TreeDerivation φ C) → d.nodeCount + 1 = 2 * d.leafCount
  | _, axiom_ _ _ => rfl
  | _, infer _ _ d₁ d₂ => by
    have h1 := d₁.nodeCount_add_one_eq_two_mul_leafCount
    have h2 := d₂.nodeCount_add_one_eq_two_mul_leafCount
    simp only [nodeCount, leafCount]
    omega

/-- **Proposition 2.8 (forward direction)**:
Every tree-like `Res(⊕)` derivation of `C` from `φ` yields a parity decision tree finding a
falsified clause of `φ` on every assignment in `C`, with no larger leaf count, node count, or
depth. -/
theorem toParityDecisionTree [Finite V] {C : Set (V → Bool)}
    (d : TreeDerivation φ C) :
    ∃ T : ParityDecisionTree V (Cslib.Logic.PL.Clause V),
      (∀ z ∈ C, T.eval z ∈ φ ∧ (T.eval z).eval z = false) ∧
      T.leafCount ≤ d.leafCount ∧
      T.nodeCount ≤ d.nodeCount ∧
      T.depth ≤ d.depth := by
  induction d with
  | axiom_ c hc =>
    exact ⟨.leaf c, fun z hz => ⟨hc, hz⟩, le_rfl, le_rfl, le_rfl⟩
  | @infer A B C hC hsub d₁ d₂ ih₁ ih₂ =>
    obtain ⟨T₁, hT₁, hl₁, hn₁, hd₁⟩ := ih₁
    obtain ⟨T₂, hT₂, hl₂, hn₂, hd₂⟩ := ih₂
    rcases isAffineSubset_subset_union_iff hC d₁.isAffineSubset d₂.isAffineSubset hsub with
      hCA | hCB | ⟨S, c, hAiff, hBiff⟩
    · refine ⟨T₁, fun z hz => hT₁ z (hCA hz), ?_, ?_, ?_⟩
      · simp only [leafCount]; omega
      · simp only [nodeCount]; omega
      · simp only [depth]; omega
    · refine ⟨T₂, fun z hz => hT₂ z (hCB hz), ?_, ?_, ?_⟩
      · simp only [leafCount]; omega
      · simp only [nodeCount]; omega
      · simp only [depth]; omega
    · cases c
      · refine ⟨.node S T₁ T₂, fun z hz => ?_, ?_, ?_, ?_⟩
        · simp only [ParityDecisionTree.eval_node]
          cases hp : Cslib.parityOn S z
          · exact hT₁ z ((hAiff z hz).2 hp)
          · exact hT₂ z ((hBiff z hz).2 hp)
        · simp only [ParityDecisionTree.leafCount_node, leafCount]; omega
        · simp only [ParityDecisionTree.nodeCount_node, nodeCount]; omega
        · simp only [ParityDecisionTree.depth_node, depth]; omega
      · refine ⟨.node S T₂ T₁, fun z hz => ?_, ?_, ?_, ?_⟩
        · simp only [ParityDecisionTree.eval_node]
          cases hp : Cslib.parityOn S z
          · exact hT₂ z ((hBiff z hz).2 hp)
          · exact hT₁ z ((hAiff z hz).2 hp)
        · simp only [ParityDecisionTree.leafCount_node, leafCount]; omega
        · simp only [ParityDecisionTree.nodeCount_node, nodeCount]; omega
        · simp only [ParityDecisionTree.depth_node, depth]; omega

end TreeDerivation

/-- **Proposition 2.8 (reverse direction, helper on any nonempty affine subset)**:
Any parity decision tree finding a falsified clause of `φ` on a nonempty affine subset `C` yields
a tree-like `Res(⊕)` derivation of some affine `C' ⊇ C` with no larger leaf count, node count, or
depth. -/
theorem exists_derivation_of_parityDecisionTree {V : Type*} {φ : Cslib.Logic.PL.CNF V}
    (T : ParityDecisionTree V (Cslib.Logic.PL.Clause V)) :
    ∀ {C : Set (V → Bool)}, IsAffineSubset C → C.Nonempty →
      (∀ z ∈ C, T.eval z ∈ φ ∧ (T.eval z).eval z = false) →
      ∃ (C' : Set (V → Bool)) (d : TreeDerivation φ C'),
        C ⊆ C' ∧ d.leafCount ≤ T.leafCount ∧ d.nodeCount ≤ T.nodeCount ∧ d.depth ≤ T.depth := by
  induction T with
  | leaf c =>
    intro C _ ⟨z₀, hz₀⟩ hT
    have hcφ : c ∈ φ := (hT z₀ hz₀).1
    refine ⟨{z | c.eval z = false}, .axiom_ c hcφ, fun z hz => (hT z hz).2, le_rfl, le_rfl, le_rfl⟩
  | node S t₀ t₁ ih₀ ih₁ =>
    intro C hC hCne hT
    let C₀ : Set (V → Bool) := C ∩ {z | Cslib.parityOn S z = false}
    let C₁ : Set (V → Bool) := C ∩ {z | Cslib.parityOn S z = true}
    have hC₀ : IsAffineSubset C₀ := isAffineSubset_inter_parity C hC S false
    have hC₁ : IsAffineSubset C₁ := isAffineSubset_inter_parity C hC S true
    by_cases h0 : C₀.Nonempty
    · by_cases h1 : C₁.Nonempty
      · obtain ⟨A, d₀, hA, hl₀, hn₀, hd₀⟩ := ih₀ hC₀ h0 fun z ⟨hzC, hzP⟩ => by
          have := hT z hzC
          simp only [Set.mem_ofPred_eq] at hzP
          simpa [ParityDecisionTree.eval_node, hzP] using this
        obtain ⟨B, d₁, hB, hl₁, hn₁, hd₁⟩ := ih₁ hC₁ h1 fun z ⟨hzC, hzP⟩ => by
          have := hT z hzC
          simp only [Set.mem_ofPred_eq] at hzP
          simpa [ParityDecisionTree.eval_node, hzP] using this
        have hsub : C ⊆ A ∪ B := by
          intro z hz
          cases hp : Cslib.parityOn S z
          · exact Or.inl (hA ⟨hz, hp⟩)
          · exact Or.inr (hB ⟨hz, hp⟩)
        refine ⟨C, .infer hC hsub d₀ d₁, Set.Subset.refl _, ?_, ?_, ?_⟩
        · simp only [TreeDerivation.leafCount, ParityDecisionTree.leafCount_node]; omega
        · simp only [TreeDerivation.nodeCount, ParityDecisionTree.nodeCount_node]; omega
        · simp only [TreeDerivation.depth, ParityDecisionTree.depth_node]; omega
      · rw [Set.not_nonempty_iff_eq_empty] at h1
        have hCsub : C ⊆ C₀ := fun z hz => by
          cases hp : Cslib.parityOn S z
          · exact ⟨hz, hp⟩
          · have : z ∈ C₁ := ⟨hz, hp⟩
            rw [h1] at this
            exact absurd this (Set.notMem_empty z)
        obtain ⟨A, d₀, hA, hl₀, hn₀, hd₀⟩ := ih₀ hC₀ h0 fun z ⟨hzC, hzP⟩ => by
          have := hT z hzC
          simp only [Set.mem_ofPred_eq] at hzP
          simpa [ParityDecisionTree.eval_node, hzP] using this
        refine ⟨A, d₀, hCsub.trans hA, ?_, ?_, ?_⟩
        · simp only [ParityDecisionTree.leafCount_node]; omega
        · simp only [ParityDecisionTree.nodeCount_node]; omega
        · simp only [ParityDecisionTree.depth_node]; omega
    · rw [Set.not_nonempty_iff_eq_empty] at h0
      have hCsub : C ⊆ C₁ := fun z hz => by
        cases hp : Cslib.parityOn S z
        · have : z ∈ C₀ := ⟨hz, hp⟩
          rw [h0] at this
          exact absurd this (Set.notMem_empty z)
        · exact ⟨hz, hp⟩
      have h1 : C₁.Nonempty := hCne.mono hCsub
      obtain ⟨B, d₁, hB, hl₁, hn₁, hd₁⟩ := ih₁ hC₁ h1 fun z ⟨hzC, hzP⟩ => by
        have := hT z hzC
        simp only [Set.mem_ofPred_eq] at hzP
        simpa [ParityDecisionTree.eval_node, hzP] using this
      refine ⟨B, d₁, hCsub.trans hB, ?_, ?_, ?_⟩
      · simp only [ParityDecisionTree.leafCount_node]; omega
      · simp only [ParityDecisionTree.nodeCount_node]; omega
      · simp only [ParityDecisionTree.depth_node]; omega

/-- **Proposition 2.8 (Itsykson--Sokolov equivalence)** (`lipics-itcs-2023-14`, Proposition 2.8):
For any CNF `φ` over a finite variable set `V`, there is a tree-like `Res(⊕)` refutation of `φ`
with at most `s` leaves (equivalently `2s - 1` nodes) and depth at most `d` if and only if there is
a parity decision tree finding a falsified clause of `φ` with at most `s` leaves (equivalently
`2s - 1` nodes) and depth at most `d`. -/
theorem proposition_2_8 {V : Type*} [Finite V] (φ : Cslib.Logic.PL.CNF V)
    (s d : ℕ) :
    (∃ π : TreeDerivation φ Set.univ, π.leafCount ≤ s ∧ π.depth ≤ d) ↔
      (∃ T : ParityDecisionTree V (Cslib.Logic.PL.Clause V),
        T.FindsFalsifiedClause φ ∧ T.leafCount ≤ s ∧ T.depth ≤ d) := by
  constructor
  · rintro ⟨π, hs, hd⟩
    obtain ⟨T, hT, hl, _, hdep⟩ := π.toParityDecisionTree
    exact ⟨T, fun w => hT w (Set.mem_univ _), hl.trans hs, hdep.trans hd⟩
  · rintro ⟨T, hT, hs, hd⟩
    obtain ⟨C', π, hsub, hl, _, hdep⟩ := exists_derivation_of_parityDecisionTree T
      isAffineSubset_univ ⟨fun _ => false, Set.mem_univ _⟩ (fun z _ => hT z)
    have hC' : C' = Set.univ := Set.univ_subset_iff.1 hsub
    subst hC'
    exact ⟨π, hl.trans hs, hdep.trans hd⟩

end ResXor

/-! ### Theorem 4.4: Constant-size index lifting for parity decision trees -/

/-- Variable type for the index-lifted problem with `N` blocks of size `m = 2^ℓ`:
Alice's `N * ℓ` pointer bits on the left, Bob's `N * 2^ℓ` table bits on the right. -/
abbrev LiftVar (N ℓ : ℕ) : Type := (Fin N × Fin ℓ) ⊕ (Fin N × Fin (2 ^ ℓ))

/-- Pack Alice's pointers `x : Fin N → Fin (2 ^ ℓ)` and Bob's blocks
`y : Fin N → Fin (2 ^ ℓ) → Bool` into a Boolean assignment on `LiftVar N ℓ`. -/
def evalLiftInput {N ℓ : ℕ} (x : Fin N → Fin (2 ^ ℓ)) (y : Fin N → Fin (2 ^ ℓ) → Bool) :
    LiftVar N ℓ → Bool :=
  Sum.elim (aliceBitsEquiv N ℓ x) (Function.uncurry y)

@[simp] theorem evalLiftInput_inl {N ℓ : ℕ} (x : Fin N → Fin (2 ^ ℓ))
    (y : Fin N → Fin (2 ^ ℓ) → Bool) (p : Fin N × Fin ℓ) :
    evalLiftInput x y (Sum.inl p) = aliceBitsEquiv N ℓ x p := by rfl

@[simp] theorem evalLiftInput_inr {N ℓ : ℕ} (x : Fin N → Fin (2 ^ ℓ))
    (y : Fin N → Fin (2 ^ ℓ) → Bool) (q : Fin N × Fin (2 ^ ℓ)) :
    evalLiftInput x y (Sum.inr q) = y q.1 q.2 := by rfl

/-- Splitting a parity on `LiftVar N ℓ` into its `x`-part and `y`-part. -/
theorem parityOn_evalLiftInput {N ℓ : ℕ} (S : Finset (LiftVar N ℓ))
    (x : Fin N → Fin (2 ^ ℓ)) (y : Fin N → Fin (2 ^ ℓ) → Bool) :
    Cslib.parityOn S (evalLiftInput x y) =
      (Cslib.parityOn (S.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h))
          (aliceBitsEquiv N ℓ x) ^^
        Cslib.parityOn (S.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h))
          (Function.uncurry y)) := by
  classical
  have hpart : S = (S.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)).image Sum.inl ∪
      (S.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)).image Sum.inr := by
    ext v
    cases v with
    | inl a => simp
    | inr b => simp
  have hdisj : Disjoint
      ((S.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)).image Sum.inl)
      ((S.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv1
    obtain ⟨b, _, hEq⟩ := Finset.mem_image.1 hv2
    cases hEq
  conv_lhs => rw [hpart]
  rw [Cslib.parityOn_eq_sum, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
    Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h),
    ← Cslib.parityOn_eq_sum, ← Cslib.parityOn_eq_sum, Bool.add_eq_xor]
  rfl

/-- Simulation state invariant for Theorem 4.4 (lifting parity decision trees via `IND_{2^ℓ}^N`). -/
structure ParityDTState {N ℓ : ℕ} {O : Type*}
    (R : (Fin N → Bool) → O → Prop)
    (t : ParityDecisionTree (LiftVar N ℓ) O)
    (E_X : RowReducedSystem Empty (Fin N × Fin ℓ)) (I : Finset (Fin N))
    (a : Fin N → Fin (2 ^ ℓ)) (z₀ : Fin N → Bool)
    (E_Y : RowReducedSystem (Fin N × Fin ℓ) (Fin N × Fin (2 ^ ℓ))) : Prop where
  /-- All `x ∈ aliceSubspace E_X` agree with `a` on queried coordinates `I`. -/
  fixed : ∀ x ∈ aliceSubspace E_X, ∀ i ∈ I, x i = a i
  /-- `aliceSubspace E_X` is `√(2^ℓ)`-dense on the unqueried coordinates `univ \ I`. -/
  dense : Cslib.Communication.Lifting.IsDense (Real.sqrt ((2 ^ ℓ : ℕ) : ℝ))
    (Finset.univ \ I) (aliceSubspace E_X)
  /-- Every queried coordinate `(i, a i)` is a pivot of `E_Y`. -/
  queried_pivot : ∀ i ∈ I, (i, a i) ∈ E_Y.pivots
  /-- No pivot of `E_Y` in an unqueried block `i ∉ I` collides with any `x ∈ aliceSubspace E_X`. -/
  no_collision : ∀ q ∈ E_Y.pivots, q.1 ∉ I → ∀ x ∈ aliceSubspace E_X, x q.1 ≠ q.2
  /-- On `aliceSubspace E_X` and `E_Y`, every queried gadget bit equals `z₀ i`. -/
  gadget_eq : ∀ x ∈ aliceSubspace E_X, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
    E_Y.Satisfies (aliceBitsEquiv N ℓ x) (Function.uncurry y) → ∀ i ∈ I, y i (x i) = z₀ i
  /-- Parity decision tree `t` solves `R ∘ IND_{2^ℓ}^N` on `aliceSubspace E_X` and `E_Y`. -/
  sound : ∀ x ∈ aliceSubspace E_X, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
    E_Y.Satisfies (aliceBitsEquiv N ℓ x) (Function.uncurry y) →
      R (Cslib.Communication.Lifting.ind x y) (t.eval (evalLiftInput x y))

/-- Density-restoration step for Theorem 4.4. -/
private theorem parityDT_restore_step {N ℓ : ℕ} {O : Type*}
    {R : (Fin N → Bool) → O → Prop}
    {t' : ParityDecisionTree (LiftVar N ℓ) O}
    {E_X₁ : RowReducedSystem Empty (Fin N × Fin ℓ)} {I : Finset (Fin N)}
    {a : Fin N → Fin (2 ^ ℓ)} {z₀ : Fin N → Bool}
    {E_mid : RowReducedSystem (Fin N × Fin ℓ) (Fin N × Fin (2 ^ ℓ))}
    (hfix : ∀ x ∈ aliceSubspace E_X₁, ∀ i ∈ I, x i = a i)
    (hqpiv : ∀ i ∈ I, (i, a i) ∈ E_mid.pivots)
    (hnocoll : ∀ q ∈ E_mid.pivots, q.1 ∉ I → ∀ x ∈ aliceSubspace E_X₁, x q.1 ≠ q.2)
    (hgad : ∀ x ∈ aliceSubspace E_X₁, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
      E_mid.Satisfies (aliceBitsEquiv N ℓ x) (Function.uncurry y) → ∀ i ∈ I, y i (x i) = z₀ i)
    (hsound : ∀ x ∈ aliceSubspace E_X₁, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
      E_mid.Satisfies (aliceBitsEquiv N ℓ x) (Function.uncurry y) →
        R (Cslib.Communication.Lifting.ind x y) (t'.eval (evalLiftInput x y)))
    (ih : ∀ (E_X' : RowReducedSystem Empty (Fin N × Fin ℓ)) (I' : Finset (Fin N))
        (a' : Fin N → Fin (2 ^ ℓ)) (z' : Fin N → Bool)
        (E_Y' : RowReducedSystem (Fin N × Fin ℓ) (Fin N × Fin (2 ^ ℓ))),
      ParityDTState R t' E_X' I' a' z' E_Y' →
      ∃ T : Cslib.DecisionTree (Fin N) O,
        (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (T.eval z)) ∧
        ((aliceSubspace E_X').card : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ (I'.card + T.depth) ≤
          (t'.leafCount : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ N *
            (Real.sqrt ((2 ^ ℓ : ℕ) : ℝ)) ^ T.depth) :
    ∃ T : Cslib.DecisionTree (Fin N) O,
      (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (T.eval z)) ∧
      ((aliceSubspace E_X₁).card : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ (I.card + T.depth) ≤
        (t'.leafCount : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ N *
          (Real.sqrt ((2 ^ ℓ : ℕ) : ℝ)) ^ T.depth := by
  classical
  let m : ℕ := 2 ^ ℓ
  have hmpos : 0 < m := Nat.two_pow_pos ℓ
  have hτpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hmpos)
  obtain ⟨J, α, hJsub, hX'ne, hX'sub, hX'fix, hX'dense, hX'card⟩ :=
    Cslib.Communication.Lifting.exists_dense_agreeOn hτpos (Finset.univ \ I)
      (aliceSubspace_nonempty E_X₁)
  obtain ⟨E_X', hEX'⟩ := exists_rowReduced_agreeOn E_X₁ J α hX'ne
  let I' : Finset (Fin N) := I ∪ J
  have hdisj : Disjoint I J := Finset.disjoint_left.2 fun i hiI hiJ =>
    (Finset.mem_sdiff.1 (hJsub hiJ)).2 hiI
  have hI'card : I'.card = I.card + J.card := Finset.card_union_of_disjoint hdisj
  have hF : Finset.univ \ I' = (Finset.univ \ I) \ J := by
    ext i; simp [I', Finset.mem_sdiff, Finset.mem_union]
  let a' : Fin N → Fin (2 ^ ℓ) := fun i => if i ∈ I then a i else α i
  have hfix' : ∀ x ∈ aliceSubspace E_X', ∀ i ∈ I', x i = a' i := by
    intro x hx i hi
    rw [hEX'] at hx
    rcases Finset.mem_union.1 hi with hiI | hiJ
    · simp only [a', hiI, ↓reduceIte]
      exact hfix x (hX'sub hx) i hiI
    · have hiI : i ∉ I := Finset.disjoint_right.1 hdisj hiJ
      simp only [a', hiI, ↓reduceIte]
      exact hX'fix x hx i hiJ
  let L : List (Fin N) := J.toList
  have hLnd : L.Nodup := Finset.nodup_toList J
  have hLlen : L.length = J.card := Finset.length_toList J
  have hLfresh : ∀ i ∈ L, (i, a' i) ∉ E_mid.pivots := by
    intro i hiL hpiv
    have hiJ : i ∈ J := Finset.mem_toList.1 hiL
    have hiI : i ∉ I := Finset.disjoint_right.1 hdisj hiJ
    obtain ⟨x₀, hx₀⟩ := aliceSubspace_nonempty E_X'
    have hxeq : x₀ i = a' i := hfix' x₀ hx₀ i (Finset.mem_union_right I hiJ)
    exact hnocoll (i, a' i) hpiv hiI x₀ (hX'sub (hEX' ▸ hx₀)) hxeq
  have hbranch : ∀ z' : Fin N → Bool, (∀ i ∈ I, z' i = z₀ i) →
      ∃ T : Cslib.DecisionTree (Fin N) O,
        (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (T.eval z)) ∧
        ((aliceSubspace E_X').card : ℝ) * (m : ℝ) ^ (I'.card + T.depth) ≤
          (t'.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ T.depth := by
    intro z' hz'I
    let E' := insertIndexList E_mid a' z' L hLnd hLfresh
    have hst' : ParityDTState R t' E_X' I' a' z' E' :=
      { fixed := hfix'
        dense := hF ▸ (hEX'.symm ▸ hX'dense)
        queried_pivot := fun i hi => by
          rw [pivots_insertIndexList]
          rcases Finset.mem_union.1 hi with hiI | hiJ
          · simp only [a', hiI, ↓reduceIte]
            exact Finset.mem_union_left _ (hqpiv i hiI)
          · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, ?_, rfl⟩)
            simp [L, hiJ]
        no_collision := fun q hq hqI' x hx => by
          rw [pivots_insertIndexList] at hq
          rcases Finset.mem_union.1 hq with hqOld | hqNew
          · have hqI : q.1 ∉ I := fun h => hqI' (Finset.mem_union_left J h)
            exact hnocoll q hqOld hqI x (hX'sub (hEX' ▸ hx))
          · obtain ⟨i, hiL, rfl⟩ := Finset.mem_image.1 hqNew
            have hiJ : i ∈ J := by simpa [L] using hiL
            exact absurd (Finset.mem_union_right I hiJ) hqI'
        gadget_eq := fun x hx y hEsat i hi => by
          have hsat := (satisfies_insertIndexList_iff E_mid a' z' L hLnd hLfresh
            (aliceBitsEquiv N ℓ x) (Function.uncurry y)).1 hEsat
          rcases Finset.mem_union.1 hi with hiI | hiJ
          · rw [hgad x (hX'sub (hEX' ▸ hx)) y hsat.1 i hiI, hz'I i hiI]
          · have hxi : x i = a' i := hfix' x hx i (Finset.mem_union_right I hiJ)
            rw [hxi]
            exact hsat.2 i (Finset.mem_toList.2 hiJ)
        sound := fun x hx y hEsat => by
          have hsat := (satisfies_insertIndexList_iff E_mid a' z' L hLnd hLfresh
            (aliceBitsEquiv N ℓ x) (Function.uncurry y)).1 hEsat
          exact hsound x (hX'sub (hEX' ▸ hx)) y hsat.1 }
    exact ih E_X' I' a' z' E' hst'
  let cont : (Fin N → Bool) → Cslib.DecisionTree (Fin N) O := fun z' =>
    if h : ∀ i ∈ I, z' i = z₀ i then (hbranch z' h).choose
    else .leaf (t'.eval (evalLiftInput a' (fun _ _ => false)))
  refine ⟨queryList L cont z₀, ?_, ?_⟩
  · intro z hzI
    rw [eval_queryList]
    let z' : Fin N → Bool := fun k => if k ∈ L then z k else z₀ k
    have hz'I : ∀ i ∈ I, z' i = z₀ i := by
      intro i hiI
      have hiL : i ∉ L := fun h => Finset.disjoint_left.1 hdisj hiI (Finset.mem_toList.1 h)
      simp [z', hiL]
    have hcont : cont z' = (hbranch z' hz'I).choose := dite_eq_left hz'I
    rw [hcont]
    refine (hbranch z' hz'I).choose_spec.1 z fun i hiI' => ?_
    rcases Finset.mem_union.1 hiI' with hiI | hiJ
    · rw [hz'I i hiI, hzI i hiI]
    · simp [z', L, hiJ]
  · obtain ⟨z', hz'out, hdepth⟩ := depth_queryList L cont z₀
    have hz'I : ∀ i ∈ I, z' i = z₀ i := by
      intro i hiI
      exact hz'out i fun h => Finset.disjoint_left.1 hdisj hiI (Finset.mem_toList.1 h)
    have hcont : cont z' = (hbranch z' hz'I).choose := dite_eq_left hz'I
    have hbound := (hbranch z' hz'I).choose_spec.2
    rw [← hcont] at hbound
    rw [hdepth, hLlen]
    have hadd : I.card + (J.card + (cont z').depth) = I'.card + (cont z').depth := by omega
    rw [← hEX'] at hX'card
    rw [hadd, pow_add (Real.sqrt m)]
    calc ((aliceSubspace E_X₁).card : ℝ) * (m : ℝ) ^ (I'.card + (cont z').depth)
        ≤ (((aliceSubspace E_X').card : ℝ) * (Real.sqrt m) ^ J.card) *
            (m : ℝ) ^ (I'.card + (cont z').depth) :=
          mul_le_mul_of_nonneg_right hX'card (by positivity)
      _ = (Real.sqrt m) ^ J.card *
            (((aliceSubspace E_X').card : ℝ) * (m : ℝ) ^ (I'.card + (cont z').depth)) := by
          ring
      _ ≤ (Real.sqrt m) ^ J.card *
            ((t'.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ (cont z').depth) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (t'.leafCount : ℝ) * (m : ℝ) ^ N *
            ((Real.sqrt m) ^ J.card * (Real.sqrt m) ^ (cont z').depth) := by ring

/-- **Main recursive simulation for Theorem 4.4**:
For every `ℓ ≥ 1` (`m = 2^ℓ`), any parity decision tree `t` in a valid `ParityDTState` yields a
decision tree `T` solving `R` on inputs extending `(I, z₀)` with
`|X| * m^(|I| + T.depth) ≤ t.leafCount * m^N * (√m)^T.depth`. -/
theorem parityDT_simulation {N ℓ : ℕ} {O : Type*} (hℓ : 1 ≤ ℓ)
    {R : (Fin N → Bool) → O → Prop}
    (t : ParityDecisionTree (LiftVar N ℓ) O) :
    ∀ (E_X : RowReducedSystem Empty (Fin N × Fin ℓ)) (I : Finset (Fin N))
      (a : Fin N → Fin (2 ^ ℓ)) (z₀ : Fin N → Bool)
      (E_Y : RowReducedSystem (Fin N × Fin ℓ) (Fin N × Fin (2 ^ ℓ))),
    ParityDTState R t E_X I a z₀ E_Y →
    ∃ T : Cslib.DecisionTree (Fin N) O,
      (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (T.eval z)) ∧
      ((aliceSubspace E_X).card : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ (I.card + T.depth) ≤
        (t.leafCount : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ N *
          (Real.sqrt ((2 ^ ℓ : ℕ) : ℝ)) ^ T.depth := by
  classical
  let m : ℕ := 2 ^ ℓ
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  have hτgt1 : (1 : ℝ) < Real.sqrt (m : ℝ) := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (m : ℝ) := Real.sqrt_lt_sqrt (by norm_num) hm1
  induction t with
  | leaf o =>
    intro E_X I a z₀ E_Y st
    refine ⟨.leaf o, fun z hz => ?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := aliceSubspace_nonempty E_X
      let y_free : Fin N × Fin (2 ^ ℓ) → Bool := fun q => z q.1
      let y_flat : Fin N × Fin (2 ^ ℓ) → Bool := E_Y.extend (aliceBitsEquiv N ℓ x₀) y_free
      let y : Fin N → Fin (2 ^ ℓ) → Bool := Function.curry y_flat
      have hEsat : E_Y.Satisfies (aliceBitsEquiv N ℓ x₀) (Function.uncurry y) := by
        simpa [y, Function.uncurry_curry] using
          E_Y.satisfies_extend (aliceBitsEquiv N ℓ x₀) y_free
      have hind : Cslib.Communication.Lifting.ind x₀ y = z := by
        funext i
        simp only [Cslib.Communication.Lifting.ind_apply]
        by_cases hi : i ∈ I
        · rw [st.gadget_eq x₀ hx₀ y hEsat i hi, hz i hi]
        · have hnotpiv : (i, x₀ i) ∉ E_Y.pivots := fun hpiv =>
            st.no_collision (i, x₀ i) hpiv hi x₀ hx₀ rfl
          change y_flat (i, x₀ i) = z i
          exact E_Y.extend_eq_of_not_mem (aliceBitsEquiv N ℓ x₀) y_free hnotpiv
      have hR := st.sound x₀ hx₀ y hEsat
      simpa [hind] using hR
    · simp only [Cslib.DecisionTree.depth_leaf, add_zero, ParityDecisionTree.leafCount_leaf,
        Nat.cast_one, one_mul, pow_zero, mul_one]
      have hcard := card_le_pow_of_fixed (aliceSubspace E_X) I a st.fixed
      exact hcard
  | node S t₀ t₁ ih₀ ih₁ =>
    intro E_X I a z₀ E_Y st
    let S_X : Finset (Fin N × Fin ℓ) := S.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let S_Y : Finset (Fin N × Fin (2 ^ ℓ)) := S.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    let e0 : LinEq (Fin N × Fin ℓ) (Fin N × Fin (2 ^ ℓ)) := ⟨S_X, S_Y, false⟩
    have hpar_eq : ∀ (x : Fin N → Fin (2 ^ ℓ)) (y : Fin N → Fin (2 ^ ℓ) → Bool),
        Cslib.parityOn S (evalLiftInput x y) =
          e0.eval (aliceBitsEquiv N ℓ x) (Function.uncurry y) := fun x y => by
      rw [LinEq.eval_def]; exact parityOn_evalLiftInput S x y
    by_cases hredY : (E_Y.reduce e0).yCoef.Nonempty
    · -- Case 1: query depends nontrivially on Bob's bits modulo `E_Y`
      obtain ⟨q, hq⟩ := hredY
      have hYbranch : ∀ (b : Bool) (tb : ParityDecisionTree (LiftVar N ℓ) O)
          (eb : LinEq (Fin N × Fin ℓ) (Fin N × Fin (2 ^ ℓ)))
          (hqb : q ∈ (E_Y.reduce eb).yCoef),
          (∀ x y, eb.Satisfies (aliceBitsEquiv N ℓ x) (Function.uncurry y) →
            Cslib.parityOn S (evalLiftInput x y) = b) →
          2 * tb.leafCount ≤ (ParityDecisionTree.node S t₀ t₁).leafCount →
          (∀ w, Cslib.parityOn S w = b →
            (ParityDecisionTree.node S t₀ t₁).eval w = tb.eval w) →
          (∀ (E_X' : RowReducedSystem Empty (Fin N × Fin ℓ)) (I' : Finset (Fin N))
              (a' : Fin N → Fin (2 ^ ℓ)) (z' : Fin N → Bool)
              (E_Y' : RowReducedSystem (Fin N × Fin ℓ) (Fin N × Fin (2 ^ ℓ))),
            ParityDTState R tb E_X' I' a' z' E_Y' →
            ∃ T : Cslib.DecisionTree (Fin N) O,
              (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (T.eval z)) ∧
              ((aliceSubspace E_X').card : ℝ) * (m : ℝ) ^ (I'.card + T.depth) ≤
                (tb.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ T.depth) →
          ∃ T : Cslib.DecisionTree (Fin N) O,
            (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (T.eval z)) ∧
            ((aliceSubspace E_X).card : ℝ) * (m : ℝ) ^ (I.card + T.depth) ≤
              ((ParityDecisionTree.node S t₀ t₁).leafCount : ℝ) * (m : ℝ) ^ N *
                (Real.sqrt m) ^ T.depth := by
        intro b tb eb hqb heb hleaf hrun ihb
        let E_Y₁ := E_Y.insertEq eb q hqb
        have hsound₁ : ∀ x ∈ aliceSubspace E_X, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
            E_Y₁.Satisfies (aliceBitsEquiv N ℓ x) (Function.uncurry y) →
              R (Cslib.Communication.Lifting.ind x y) (tb.eval (evalLiftInput x y)) := by
          intro x hx y hEsat
          have ⟨hE, heb_sat⟩ :=
            (E_Y.satisfies_insertEq_iff eb q hqb (aliceBitsEquiv N ℓ x)
              (Function.uncurry y)).1 hEsat
          have h := st.sound x hx y hE
          rwa [hrun (evalLiftInput x y) (heb x y heb_sat)] at h
        have hleafR : (2 : ℝ) * (tb.leafCount : ℝ) ≤
            ((ParityDecisionTree.node S t₀ t₁).leafCount : ℝ) := by
          exact_mod_cast hleaf
        by_cases hqI : q.1 ∈ I
        · have hst₁ : ParityDTState R tb E_X I a z₀ E_Y₁ :=
            { fixed := st.fixed
              dense := st.dense
              queried_pivot := fun i hi =>
                E_Y.pivots_subset_insertEq eb q hqb (st.queried_pivot i hi)
              no_collision := fun r hr hrI x hx => by
                rw [RowReducedSystem.pivots_insertEq] at hr
                rcases Finset.mem_insert.1 hr with rfl | hrOld
                · exact absurd hqI hrI
                · exact st.no_collision r hrOld hrI x hx
              gadget_eq := fun x hx y hEsat =>
                st.gadget_eq x hx y
                  ((E_Y.satisfies_insertEq_iff eb q hqb (aliceBitsEquiv N ℓ x)
                    (Function.uncurry y)).1 hEsat).1
              sound := hsound₁ }
          obtain ⟨T, hsol, hbd⟩ := ihb E_X I a z₀ E_Y₁ hst₁
          refine ⟨T, hsol, hbd.trans ?_⟩
          have hle1 : (tb.leafCount : ℝ) ≤
              ((ParityDecisionTree.node S t₀ t₁).leafCount : ℝ) := by linarith
          gcongr
        · have hex : ∃ x₀ ∈ aliceSubspace E_X, x₀ q.1 ≠ q.2 := by
            by_contra hall
            push Not at hall
            have hsub : ({q.1} : Finset (Fin N)) ⊆ Finset.univ \ I :=
              Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hqI⟩)
            have hdense := st.dense {q.1} hsub (Finset.singleton_nonempty q.1) (fun _ => q.2)
            have hfilt : ((aliceSubspace E_X).filter fun x => ∀ i ∈ ({q.1} : Finset (Fin N)),
                x i = q.2) = aliceSubspace E_X := by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq]
              exact ⟨fun h => h.1, fun hx => ⟨hx, hall x hx⟩⟩
            rw [hfilt, Finset.card_singleton, pow_one] at hdense
            have hXpos : (0 : ℝ) < (aliceSubspace E_X).card :=
              Nat.cast_pos.2 (aliceSubspace_nonempty E_X).card_pos
            nlinarith
          obtain ⟨x₀, hx₀, hx₀ne⟩ := hex
          have hex_bit : ∃ r : Fin ℓ, indexBit (x₀ q.1) r ≠ indexBit q.2 r := by
            by_contra hEq
            push Not at hEq
            exact hx₀ne (eq_of_forall_indexBit_eq hEq)
          obtain ⟨r, hrne⟩ := hex_bit
          let ebit : LinEq Empty (Fin N × Fin ℓ) := LinEq.singleY (q.1, r) (!indexBit q.2 r)
          have hx₀bit : ebit.Satisfies Empty.elim (aliceBitsEquiv N ℓ x₀) := by
            rw [LinEq.satisfies_singleY, aliceBitsEquiv_apply]
            cases h1 : indexBit (x₀ q.1) r <;> cases h2 : indexBit q.2 r <;> simp_all
          have hstep_EX : ∃ E_X₁ : RowReducedSystem Empty (Fin N × Fin ℓ),
              aliceSubspace E_X₁ ⊆ aliceSubspace E_X ∧
              ((aliceSubspace E_X).card : ℝ) ≤ 2 * ((aliceSubspace E_X₁).card : ℝ) ∧
              ∀ x ∈ aliceSubspace E_X₁, x q.1 ≠ q.2 := by
            by_cases hredX : (E_X.reduce ebit).yCoef.Nonempty
            · obtain ⟨pbit, hpbit⟩ := hredX
              let E_X₁ := E_X.insertEq ebit pbit hpbit
              refine ⟨E_X₁, ?_, ?_, ?_⟩
              · intro x hx
                rw [mem_aliceSubspace_iff] at hx ⊢
                exact ((E_X.satisfies_insertEq_iff ebit pbit hpbit Empty.elim _).1 hx).1
              · exact_mod_cast (card_aliceSubspace_insertEq E_X ebit pbit hpbit).le
              · intro x hx hxq
                have hsat := ((E_X.satisfies_insertEq_iff ebit pbit hpbit Empty.elim _).1
                  ((mem_aliceSubspace_iff _ _).1 hx)).2
                rw [LinEq.satisfies_singleY, aliceBitsEquiv_apply, hxq] at hsat
                cases indexBit q.2 r <;> simp at hsat
            · rw [Finset.not_nonempty_iff_eq_empty] at hredX
              have hnn : (0 : ℝ) ≤ (aliceSubspace E_X).card := by positivity
              refine ⟨E_X, Finset.Subset.refl _, by linarith, fun x hx hxq => ?_⟩
              have hE₀ : E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x₀) :=
                (mem_aliceSubspace_iff _ _).1 hx₀
              have hEx : E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x) :=
                (mem_aliceSubspace_iff _ _).1 hx
              have h1 := E_X.eval_eq_of_yCoef_reduce_eq_empty ebit hredX hE₀
              have h2 := E_X.eval_eq_of_yCoef_reduce_eq_empty ebit hredX hEx
              have hsatx : ebit.Satisfies Empty.elim (aliceBitsEquiv N ℓ x) := by
                rw [LinEq.satisfies_iff] at hx₀bit ⊢
                rw [h2, ← h1, hx₀bit]
              rw [LinEq.satisfies_singleY, aliceBitsEquiv_apply, hxq] at hsatx
              cases indexBit q.2 r <;> simp at hsatx
          obtain ⟨E_X₁, hsubX, hcardX, havoid⟩ := hstep_EX
          obtain ⟨T, hsol, hbd⟩ := parityDT_restore_step (t' := tb) (E_X₁ := E_X₁) (E_mid := E_Y₁)
            (fun x hx => st.fixed x (hsubX hx))
            (fun i hi => E_Y.pivots_subset_insertEq eb q hqb (st.queried_pivot i hi))
            (fun r' hr' hr'I x hx => by
              rw [RowReducedSystem.pivots_insertEq] at hr'
              rcases Finset.mem_insert.1 hr' with rfl | hrOld
              · exact havoid x hx
              · exact st.no_collision r' hrOld hr'I x (hsubX hx))
            (fun x hx y hEsat =>
              st.gadget_eq x (hsubX hx) y
                ((E_Y.satisfies_insertEq_iff eb q hqb (aliceBitsEquiv N ℓ x)
                  (Function.uncurry y)).1 hEsat).1)
            (fun x hx => hsound₁ x (hsubX hx))
            ihb
          refine ⟨T, hsol, ?_⟩
          calc ((aliceSubspace E_X).card : ℝ) * (m : ℝ) ^ (I.card + T.depth)
              ≤ (2 * ((aliceSubspace E_X₁).card : ℝ)) * (m : ℝ) ^ (I.card + T.depth) :=
                mul_le_mul_of_nonneg_right hcardX (by positivity)
            _ = 2 * (((aliceSubspace E_X₁).card : ℝ) * (m : ℝ) ^ (I.card + T.depth)) := by ring
            _ ≤ 2 * ((tb.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ T.depth) :=
                mul_le_mul_of_nonneg_left hbd (by norm_num)
            _ = (2 * (tb.leafCount : ℝ)) * (m : ℝ) ^ N * (Real.sqrt m) ^ T.depth := by ring
            _ ≤ ((ParityDecisionTree.node S t₀ t₁).leafCount : ℝ) * (m : ℝ) ^ N *
                  (Real.sqrt m) ^ T.depth := by
                gcongr
      rcases le_total t₀.leafCount t₁.leafCount with hle | hle
      · refine hYbranch false t₀ e0 hq
          (fun x y hy => by
            rw [hpar_eq x y]
            rw [LinEq.satisfies_iff] at hy
            exact hy)
          (by simp [ParityDecisionTree.leafCount_node]; omega)
          (fun w hw => by simp [hw])
          ih₀
      · have hq_neg : q ∈ (E_Y.reduce e0.neg).yCoef := by simpa using hq
        refine hYbranch true t₁ e0.neg hq_neg
          (fun x y hy => by
            rw [hpar_eq x y]
            rw [LinEq.satisfies_iff, LinEq.eval_neg, LinEq.rhs_neg] at hy
            exact hy)
          (by simp [ParityDecisionTree.leafCount_node]; omega)
          (fun w hw => by simp [hw])
          ih₁
    · -- Case 2: query reduces modulo `E_Y` to a pure Alice parity `parityOn S_X' x ^^ c'`
      rw [Finset.not_nonempty_iff_eq_empty] at hredY
      let S_X' : Finset (Fin N × Fin ℓ) := (E_Y.reduce e0).xCoef
      let c' : Bool := (E_Y.reduce e0).rhs
      have hpureX : ∀ (x : Fin N → Fin (2 ^ ℓ)) (y : Fin N → Fin (2 ^ ℓ) → Bool),
          E_Y.Satisfies (aliceBitsEquiv N ℓ x) (Function.uncurry y) →
            Cslib.parityOn S (evalLiftInput x y) =
              (Cslib.parityOn S_X' (aliceBitsEquiv N ℓ x) ^^ c') := by
        intro x y hEsat
        rw [hpar_eq x y, E_Y.eval_eq_of_yCoef_reduce_eq_empty e0 hredY hEsat]
        simp [e0, S_X', c']
      let eX0 : LinEq Empty (Fin N × Fin ℓ) := ⟨∅, S_X', c'⟩
      by_cases hredX : (E_X.reduce eX0).yCoef.Nonempty
      · obtain ⟨r, hr⟩ := hredX
        have hXbranch : ∀ (b : Bool) (tb : ParityDecisionTree (LiftVar N ℓ) O)
            (eXb : LinEq Empty (Fin N × Fin ℓ))
            (hrb : r ∈ (E_X.reduce eXb).yCoef),
            (∀ x, eXb.Satisfies Empty.elim (aliceBitsEquiv N ℓ x) →
              (Cslib.parityOn S_X' (aliceBitsEquiv N ℓ x) ^^ c') = b) →
            2 * tb.leafCount ≤ (ParityDecisionTree.node S t₀ t₁).leafCount →
            (∀ w, Cslib.parityOn S w = b →
              (ParityDecisionTree.node S t₀ t₁).eval w = tb.eval w) →
            (∀ (E_X' : RowReducedSystem Empty (Fin N × Fin ℓ)) (I' : Finset (Fin N))
                (a' : Fin N → Fin (2 ^ ℓ)) (z' : Fin N → Bool)
                (E_Y' : RowReducedSystem (Fin N × Fin ℓ) (Fin N × Fin (2 ^ ℓ))),
              ParityDTState R tb E_X' I' a' z' E_Y' →
              ∃ T : Cslib.DecisionTree (Fin N) O,
                (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (T.eval z)) ∧
                ((aliceSubspace E_X').card : ℝ) * (m : ℝ) ^ (I'.card + T.depth) ≤
                  (tb.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ T.depth) →
            ∃ T : Cslib.DecisionTree (Fin N) O,
              (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (T.eval z)) ∧
              ((aliceSubspace E_X).card : ℝ) * (m : ℝ) ^ (I.card + T.depth) ≤
                ((ParityDecisionTree.node S t₀ t₁).leafCount : ℝ) * (m : ℝ) ^ N *
                  (Real.sqrt m) ^ T.depth := by
          intro b tb eXb hrb heXb hleaf hrun ihb
          let E_X₁ := E_X.insertEq eXb r hrb
          have hsub : aliceSubspace E_X₁ ⊆ aliceSubspace E_X := by
            intro x hx
            rw [mem_aliceSubspace_iff] at hx ⊢
            exact ((E_X.satisfies_insertEq_iff eXb r hrb Empty.elim _).1 hx).1
          have hcard : ((aliceSubspace E_X).card : ℝ) = 2 * ((aliceSubspace E_X₁).card : ℝ) := by
            exact_mod_cast card_aliceSubspace_insertEq E_X eXb r hrb
          obtain ⟨T, hsol, hbd⟩ := parityDT_restore_step (t' := tb) (E_X₁ := E_X₁) (E_mid := E_Y)
            (fun x hx => st.fixed x (hsub hx))
            st.queried_pivot
            (fun q hq hqI x hx => st.no_collision q hq hqI x (hsub hx))
            (fun x hx => st.gadget_eq x (hsub hx))
            (fun x hx y hEsat => by
              have hsat := ((E_X.satisfies_insertEq_iff eXb r hrb Empty.elim _).1
                ((mem_aliceSubspace_iff _ _).1 hx)).2
              have hpar : Cslib.parityOn S (evalLiftInput x y) = b :=
                (hpureX x y hEsat).trans (heXb x hsat)
              have h := st.sound x (hsub hx) y hEsat
              rwa [hrun (evalLiftInput x y) hpar] at h)
            ihb
          refine ⟨T, hsol, ?_⟩
          have hleafR : (2 : ℝ) * (tb.leafCount : ℝ) ≤
              ((ParityDecisionTree.node S t₀ t₁).leafCount : ℝ) := by
            exact_mod_cast hleaf
          calc ((aliceSubspace E_X).card : ℝ) * (m : ℝ) ^ (I.card + T.depth)
              = 2 * (((aliceSubspace E_X₁).card : ℝ) * (m : ℝ) ^ (I.card + T.depth)) := by
                rw [hcard]; ring
            _ ≤ 2 * ((tb.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ T.depth) :=
                mul_le_mul_of_nonneg_left hbd (by norm_num)
            _ = (2 * (tb.leafCount : ℝ)) * (m : ℝ) ^ N * (Real.sqrt m) ^ T.depth := by ring
            _ ≤ ((ParityDecisionTree.node S t₀ t₁).leafCount : ℝ) * (m : ℝ) ^ N *
                  (Real.sqrt m) ^ T.depth := by
                gcongr
        rcases le_total t₀.leafCount t₁.leafCount with hle | hle
        · refine hXbranch false t₀ eX0 hr
            (fun x hx => by
              simp only [eX0, LinEq.satisfies_iff, LinEq.eval_def, Cslib.parityOn_empty,
                Bool.false_xor] at hx
              rw [hx]; cases c' <;> rfl)
            (by simp [ParityDecisionTree.leafCount_node]; omega)
            (fun w hw => by simp [hw])
            ih₀
        · have hr_neg : r ∈ (E_X.reduce eX0.neg).yCoef := by simpa using hr
          refine hXbranch true t₁ eX0.neg hr_neg
            (fun x hx => by
              rw [LinEq.satisfies_iff, LinEq.eval_neg, LinEq.rhs_neg] at hx
              simp only [eX0, LinEq.eval_def, Cslib.parityOn_empty, Bool.false_xor] at hx
              rw [hx]; cases c' <;> rfl)
            (by simp [ParityDecisionTree.leafCount_node]; omega)
            (fun w hw => by simp [hw])
            ih₁
      · rw [Finset.not_nonempty_iff_eq_empty] at hredX
        let b₀ : Bool := (E_X.reduce eX0).rhs
        have hconst : ∀ x ∈ aliceSubspace E_X, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
            E_Y.Satisfies (aliceBitsEquiv N ℓ x) (Function.uncurry y) →
              Cslib.parityOn S (evalLiftInput x y) = b₀ := by
          intro x hx y hEsat
          rw [hpureX x y hEsat]
          have hEx : E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x) :=
            (mem_aliceSubspace_iff _ _).1 hx
          have hev := E_X.eval_eq_of_yCoef_reduce_eq_empty eX0 hredX hEx
          have hx0 : (E_X.reduce eX0).xCoef = ∅ := Finset.eq_empty_of_isEmpty _
          rw [hx0, Cslib.parityOn_empty, Bool.false_xor] at hev
          simp only [eX0, LinEq.eval_def, Cslib.parityOn_empty, Bool.false_xor] at hev
          rw [hev]
          change ((E_X.reduce eX0).rhs ^^ c' ^^ c') = (E_X.reduce eX0).rhs
          cases (E_X.reduce eX0).rhs <;> cases c' <;> rfl
        cases hb₀ : b₀
        · have hst₀ : ParityDTState R t₀ E_X I a z₀ E_Y :=
            { fixed := st.fixed
              dense := st.dense
              queried_pivot := st.queried_pivot
              no_collision := st.no_collision
              gadget_eq := st.gadget_eq
              sound := fun x hx y hEsat => by
                have h := st.sound x hx y hEsat
                have hpar : Cslib.parityOn S (evalLiftInput x y) = false :=
                  (hconst x hx y hEsat).trans hb₀
                simpa [hpar] using h }
          obtain ⟨T, hsol, hbd⟩ := ih₀ E_X I a z₀ E_Y hst₀
          refine ⟨T, hsol, hbd.trans ?_⟩
          have hleaf : (t₀.leafCount : ℝ) ≤
              ((ParityDecisionTree.node S t₀ t₁).leafCount : ℝ) := by
            exact_mod_cast (by simp : t₀.leafCount ≤ t₀.leafCount + t₁.leafCount)
          gcongr
        · have hst₁ : ParityDTState R t₁ E_X I a z₀ E_Y :=
            { fixed := st.fixed
              dense := st.dense
              queried_pivot := st.queried_pivot
              no_collision := st.no_collision
              gadget_eq := st.gadget_eq
              sound := fun x hx y hEsat => by
                have h := st.sound x hx y hEsat
                have hpar : Cslib.parityOn S (evalLiftInput x y) = true :=
                  (hconst x hx y hEsat).trans hb₀
                simpa [hpar] using h }
          obtain ⟨T, hsol, hbd⟩ := ih₁ E_X I a z₀ E_Y hst₁
          refine ⟨T, hsol, hbd.trans ?_⟩
          have hleaf : (t₁.leafCount : ℝ) ≤
              ((ParityDecisionTree.node S t₀ t₁).leafCount : ℝ) := by
            exact_mod_cast (by simp : t₁.leafCount ≤ t₀.leafCount + t₁.leafCount)
          gcongr

/-- **Theorem 4.4 (relation form, general `ℓ ≥ 1` and sharp `ℓ ≥ 2` bounds)**
(`lipics-itcs-2023-14`, Theorem 4.4):
For every `ℓ ≥ 2` (`m = 2^ℓ ≥ 4`), any parity decision tree `t` solving `R ∘ IND_m^N` yields a
standard decision tree `T` solving `R` with:
* `T.depth ≤ t.depth`,
* `2 ^ T.depth ≤ t.leafCount`,
* `T.leafCount ≤ t.leafCount`, and
* `T.nodeCount ≤ t.nodeCount`. -/
theorem theorem_4_4_rel {N ℓ : ℕ} {O : Type*} (hℓ : 2 ≤ ℓ)
    (R : (Fin N → Bool) → O → Prop)
    (t : ParityDecisionTree (LiftVar N ℓ) O)
    (hsolve : ∀ (x : Fin N → Fin (2 ^ ℓ)) (y : Fin N → Fin (2 ^ ℓ) → Bool),
      R (Cslib.Communication.Lifting.ind x y) (t.eval (evalLiftInput x y))) :
    ∃ T : Cslib.DecisionTree (Fin N) O,
      DecisionTreeSolves T R ∧
      T.depth ≤ t.depth ∧
      2 ^ T.depth ≤ t.leafCount ∧
      T.leafCount ≤ t.leafCount ∧
      T.nodeCount ≤ t.nodeCount := by
  let m : ℕ := 2 ^ ℓ
  have hmpos : 0 < m := Nat.two_pow_pos ℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  have hsub_univ : aliceSubspace (N := N) (ℓ := ℓ) RowReducedSystem.empty = Finset.univ := by
    ext x; simp
  have hst0 : ParityDTState R t RowReducedSystem.empty ∅ (fun _ => ⟨0, hmpos⟩) (fun _ => false)
      RowReducedSystem.empty :=
    { fixed := fun _ _ _ hi => absurd hi (Finset.notMem_empty _)
      dense := by
        rw [hsub_univ]
        exact isDense_univ_sqrt (by omega) (Finset.univ \ ∅)
      queried_pivot := fun _ hi => absurd hi (Finset.notMem_empty _)
      no_collision := fun _ hq => by simp at hq
      gadget_eq := fun _ _ _ _ _ hi => absurd hi (Finset.notMem_empty _)
      sound := fun x _ y _ => hsolve x y }
  obtain ⟨T, hsol, hbd⟩ := parityDT_simulation hℓ1 t _ ∅ _ _ _ hst0
  have hcard_univ : ((aliceSubspace (N := N) (ℓ := ℓ) RowReducedSystem.empty).card : ℝ) =
      (m : ℝ) ^ N := by
    rw [hsub_univ]; simp [m]
  rw [hcard_univ, Finset.card_empty, zero_add] at hbd
  have hmN_pos : (0 : ℝ) < (m : ℝ) ^ N := by positivity
  have h1 : (m : ℝ) ^ T.depth ≤ (t.leafCount : ℝ) * (Real.sqrt m) ^ T.depth := by
    have hbd' : (m : ℝ) ^ N * (m : ℝ) ^ T.depth ≤
        (m : ℝ) ^ N * ((t.leafCount : ℝ) * (Real.sqrt m) ^ T.depth) := by linarith
    exact le_of_mul_le_mul_left hbd' hmN_pos
  have hsqrt_pos : (0 : ℝ) < (Real.sqrt m) ^ T.depth :=
    pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hmpos)) _
  have h2 : (Real.sqrt m) ^ T.depth ≤ (t.leafCount : ℝ) := by
    have hsq : (Real.sqrt m) ^ T.depth * (Real.sqrt m) ^ T.depth = (m : ℝ) ^ T.depth := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
    nlinarith
  have hm4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt m := by
    have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt h4
  have h2pow_real : (2 : ℝ) ^ T.depth ≤ (t.leafCount : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) hsqrt_ge2 _).trans h2
  have h2pow : 2 ^ T.depth ≤ t.leafCount := by exact_mod_cast h2pow_real
  have hdepth : T.depth ≤ t.depth := by
    have hle : 2 ^ T.depth ≤ 2 ^ t.depth := h2pow.trans t.leafCount_le_two_pow_depth
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hle
  have hleaf : T.leafCount ≤ t.leafCount :=
    (Cslib.DecisionTree.leafCount_le_two_pow_depth T).trans h2pow
  have hnode : T.nodeCount ≤ t.nodeCount := by
    have hT := Cslib.DecisionTree.leafCount_eq_nodeCount_add_one T
    have ht := t.nodeCount_add_one_eq_two_mul_leafCount
    omega
  exact ⟨T,
    (decisionTreeSolves_iff T R).2 fun z => hsol z (fun _ hi => absurd hi (Finset.notMem_empty _)),
    hdepth, h2pow, hleaf, hnode⟩

/-- **Theorem 4.4 (function form)** (`lipics-itcs-2023-14`, Theorem 4.4):
For every `ℓ ≥ 2` (`m = 2^ℓ ≥ 4`) and function `f : (Fin N → Bool) → O`, every parity decision
tree `t` computing `f ∘ IND_m^N` satisfies `C^{dt}(f) ≤ t.depth` and
`2 ^ C^{dt}(f) ≤ t.leafCount`. -/
theorem theorem_4_4_fun {N ℓ : ℕ} {O : Type*} (hℓ : 2 ≤ ℓ)
    (f : (Fin N → Bool) → O)
    (t : ParityDecisionTree (LiftVar N ℓ) O)
    (hcomp : ∀ (x : Fin N → Fin (2 ^ ℓ)) (y : Fin N → Fin (2 ^ ℓ) → Bool),
      t.eval (evalLiftInput x y) = f (Cslib.Communication.Lifting.ind x y)) :
    Cslib.DecisionTree.complexity f ≤ t.depth ∧
      2 ^ Cslib.DecisionTree.complexity f ≤ t.leafCount := by
  obtain ⟨T, hsol, hdepth, h2pow, _, _⟩ :=
    theorem_4_4_rel hℓ (fun z o => o = f z) t hcomp
  have hle : Cslib.DecisionTree.complexity f ≤ T.depth :=
    Cslib.DecisionTree.complexity_le_depth ((decisionTreeSolves_iff T _).1 hsol)
  exact ⟨hle.trans hdepth, (Nat.pow_le_pow_right (by norm_num) hle).trans h2pow⟩

end

end Papers.lipics_itcs_2023_14
