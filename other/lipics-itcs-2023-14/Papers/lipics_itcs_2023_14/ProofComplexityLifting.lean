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

public import Papers.lipics_itcs_2023_14.ParityDecisionTree
public import Papers.lipics_itcs_2023_14.DisperserCounterexample
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof Complexity Lifting: Propositions 2.6–2.7, CNF Index Lifting, and Corollary 4.5

This module completes the formalization of `lipics-itcs-2023-14` by proving:

* **Proposition 2.6** (`proposition_2_6`): sharpened leaf-count Ben-Sasson--Wigderson theorem for
  tree-like resolution: if every clause of `φ` has width at most `k` and `φ` requires resolution
  refutation width at least `W`, then every tree-like resolution refutation `d` of `φ` has at least
  `2 ^ (W - k)` leaves (and hence at least `2 ^ (W - k)` nodes).
* **Proposition 2.7** (`proposition_2_7`): exact leaf-count equivalence between tree-like
  resolution refutations of `φ` and decision trees finding a falsified clause of `φ`.
* **CNF Index Lifting** (`liftCNF`): lifting any CNF `φ` on `Fin N` with the constant-size gadget
  `IND_{2^ℓ}^N` produces a CNF on `N * (ℓ + 2^ℓ)` variables whose clauses have length
  `(ℓ + 1) * c.length` and count `(2^ℓ) ^ c.length` per clause `c ∈ φ`.
* **Corollary 4.5** (`corollary_4_5`, `corollary_4_5_bound`): for every `ℓ ≥ 2` (`m = 2^ℓ ≥ 4`),
  every tree-like `Res(⊕)` refutation `π` of `liftCNF ℓ φ` yields a tree-like resolution refutation
  `d` of `φ` with `2 ^ (W - k) ≤ d.toDecisionTree.leafCount ≤ π.leafCount` and
  `d.size ≤ π.nodeCount`.
* Concrete joint non-vacuity witnesses instantiating the paper's headline theorems on genuine
  intended-domain objects.
-/

namespace Papers.lipics_itcs_2023_14

public section

/-! ### Proposition 2.6: Tree-like resolution size/leaf-count vs. width -/

/-- **Sharpened leaf-count Ben-Sasson--Wigderson theorem**:
If every clause of `φ` has width at most `k` and `φ` has a tree-like resolution refutation `d`
with fewer than `2 ^ (b + 1)` leaves, then `φ` is refutable in resolution width `k + b`. -/
theorem refutableInWidth_of_derivation_leafCount_lt {V : Type*} [DecidableEq V]
    {φ : Cslib.Logic.PL.CNF V} {k b : ℕ} (hk : ∀ c ∈ φ, c.width ≤ k)
    {c : Cslib.Logic.PL.Clause V} (d : φ.Derivation c) (hc : c = [])
    (hd : d.toDecisionTree.leafCount < 2 ^ (b + 1)) :
    φ.RefutableInWidth (k + b) := by
  induction hn : d.size using Nat.strong_induction_on generalizing φ c b with
  | _ n ih =>
  cases d with
  | mem hmem =>
    subst hc
    exact ⟨[[]], Cslib.Logic.PL.CNF.IsProof.nil.mem hmem, List.mem_singleton_self _, by simp⟩
  | @resolvent c₁ c₂ v d₁ d₂ hv₁ hv₂ =>
    simp only [Cslib.Logic.PL.CNF.Derivation.size_resolvent] at hn
    have hleaf :
        d₁.toDecisionTree.leafCount + d₂.toDecisionTree.leafCount =
          (Cslib.Logic.PL.CNF.Derivation.resolvent v d₁ d₂ hv₁ hv₂).toDecisionTree.leafCount := rfl
    have hpos₁ : 1 ≤ d₁.toDecisionTree.leafCount := by
      have h1 := d₁.two_mul_leafCount_toDecisionTree
      have h2 := d₁.size_pos
      omega
    have hpos₂ : 1 ≤ d₂.toDecisionTree.leafCount := by
      have h1 := d₂.two_mul_leafCount_toDecisionTree
      have h2 := d₂.size_pos
      omega
    have hnil : ∀ l, l ∉ c₁.resolvent c₂ v := fun l => by simp [hc]
    have hl₁ (l) (hl : l ∈ c₁) :=
      Cslib.Logic.PL.Clause.eq_of_mem_of_notMem_resolvent_left hl (hnil l)
    have hl₂ (l) (hl : l ∈ c₂) :=
      Cslib.Logic.PL.Clause.eq_of_mem_of_notMem_resolvent_right hl (hnil l)
    obtain ⟨c₁', d₁', hsub₁, hsize₁⟩ := d₁.restrict v false fun h => by simpa using hl₁ _ h
    obtain ⟨c₂', d₂', hsub₂, hsize₂⟩ := d₂.restrict v true fun h => by simpa using hl₂ _ h
    obtain rfl : c₁' = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
      d₁'.fst_ne_of_restrict hl (by rw [hl₁ l (hsub₁ l hl)])
    obtain rfl : c₂' = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
      d₂'.fst_ne_of_restrict hl (by rw [hl₂ l (hsub₂ l hl)])
    have hleaf₁ : d₁'.toDecisionTree.leafCount ≤ d₁.toDecisionTree.leafCount := by
      have ha := d₁'.two_mul_leafCount_toDecisionTree
      have hb := d₁.two_mul_leafCount_toDecisionTree
      omega
    have hleaf₂ : d₂'.toDecisionTree.leafCount ≤ d₂.toDecisionTree.leafCount := by
      have ha := d₂'.two_mul_leafCount_toDecisionTree
      have hb := d₂.two_mul_leafCount_toDecisionTree
      omega
    rcases b with _ | b
    · simp only [zero_add, pow_one] at hd
      omega
    have hφ : ∀ c ∈ φ, c.width ≤ k + b + 1 := fun c hc => (hk c hc).trans (by omega)
    have hdsum : d₁.toDecisionTree.leafCount + d₂.toDecisionTree.leafCount <
        2 ^ (b + 1) + 2 ^ (b + 1) := by
      rw [hleaf]
      simpa [pow_succ, Nat.mul_two] using hd
    have ih' (γ : Bool) (d' : (φ.restrict v γ).Derivation []) (b' : ℕ) (h₁ : d'.size < n)
        (h₂ : d'.toDecisionTree.leafCount < 2 ^ (b' + 1)) :
        (φ.restrict v γ).RefutableInWidth (k + b') :=
      ih _ h₁ (fun _ hc => Cslib.Logic.PL.CNF.width_le_of_mem_restrict hk hc) d' rfl h₂ rfl
    rcases lt_or_ge d₁.toDecisionTree.leafCount (2 ^ (b + 1)) with h₁ | h₁
    · exact .of_restrict (w := k + b) (b := false) hφ
        (ih' _ d₁' b (by omega) (by omega))
        (ih' _ d₂' (b + 1) (by omega) (by rw [pow_succ]; omega))
    · exact .of_restrict (w := k + b) (b := true) hφ
        (ih' _ d₂' b (by omega) (by omega))
        (ih' _ d₁' (b + 1) (by omega) (by rw [pow_succ]; omega))

/-- **Proposition 2.6** (`lipics-itcs-2023-14`, Proposition 2.6; Ben-Sasson--Wigderson):
If every clause of `φ` has width at most `k` and `φ` has no resolution refutation of width strictly
less than `W`, then every tree-like resolution refutation `d` of `φ` has at least `2 ^ (W - k)`
leaves and at least `2 ^ (W - k)` nodes. -/
theorem proposition_2_6 {V : Type*} [DecidableEq V] {φ : Cslib.Logic.PL.CNF V} {k W : ℕ}
    (hk : ∀ c ∈ φ, c.width ≤ k) (hW : ∀ w < W, ¬φ.RefutableInWidth w)
    (d : φ.Derivation []) :
    2 ^ (W - k) ≤ d.toDecisionTree.leafCount ∧ 2 ^ (W - k) ≤ d.size := by
  have hleaf : 2 ^ (W - k) ≤ d.toDecisionTree.leafCount := by
    by_cases hWk : W ≤ k
    · have hsub : W - k = 0 := Nat.sub_eq_zero_of_le hWk
      rw [hsub, pow_zero]
      have h1 := d.two_mul_leafCount_toDecisionTree
      have h2 := d.size_pos
      omega
    · have hlt : k < W := Nat.lt_of_not_ge hWk
      by_contra hcontr
      push Not at hcontr
      let b : ℕ := W - k - 1
      have hb1 : b + 1 = W - k := by omega
      have hkb : k + b < W := by omega
      rw [← hb1] at hcontr
      exact hW (k + b) hkb (refutableInWidth_of_derivation_leafCount_lt hk d rfl hcontr)
  exact ⟨hleaf, hleaf.trans d.leafCount_toDecisionTree_le_size⟩

/-! ### Proposition 2.7: Tree-like resolution refutations and DPLL decision trees -/

/-- **Proposition 2.7** (`lipics-itcs-2023-14`, Proposition 2.7):
A CNF formula `φ` has a tree-like resolution refutation with at most `s` leaves (equivalently
`2s - 1` nodes) if and only if there is a decision tree finding a falsified clause of `φ` with at
most `s` leaves. -/
theorem proposition_2_7 {V : Type*} [DecidableEq V] (φ : Cslib.Logic.PL.CNF V) (s : ℕ) :
    (∃ d : φ.Derivation [], d.toDecisionTree.leafCount ≤ s) ↔
      (∃ T : Cslib.DecisionTree V (Cslib.Logic.PL.Clause V),
        T.FindsFalsifiedClause φ ∧ T.leafCount ≤ s) := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d.toDecisionTree, d.findsFalsifiedClause_toDecisionTree, hd⟩
  · rintro ⟨T, hT, hs⟩
    obtain ⟨d, hd⟩ := hT.exists_derivation_leafCount_le
    exact ⟨d, hd.trans hs⟩

/-! ### Lifting a CNF formula with the index gadget `IND_{2^ℓ}^N` -/

/-- The `(ℓ + 1)`-literal gadget clause representing literal `l` when pointer `x l.1` equals `j`:
`bigvee_{r < ℓ} (x_{l.1, r} ≠ bit_r(j)) ∨ (y_{l.1, j} = l.2)`.
It is falsified on `evalLiftInput x y` iff `x l.1 = j` and `l` is falsified by `ind x y`. -/
def litGadget {N : ℕ} (ℓ : ℕ) (l : Cslib.Logic.PL.Literal (Fin N)) (j : Fin (2 ^ ℓ)) :
    Cslib.Logic.PL.Clause (LiftVar N ℓ) :=
  ((List.finRange ℓ).map fun r => (Sum.inl (l.1, r), !indexBit j r)) ++ [(Sum.inr (l.1, j), l.2)]

/-- Lift a single clause `c` on `Fin N` by expanding each literal `l ∈ c` over all `j : Fin (2^ℓ)`
and distributing disjunction over conjunction. -/
def liftClause {N : ℕ} (ℓ : ℕ) :
    Cslib.Logic.PL.Clause (Fin N) → List (Cslib.Logic.PL.Clause (LiftVar N ℓ))
  | [] => [[]]
  | l :: c =>
    (List.finRange (2 ^ ℓ)).flatMap fun j => (liftClause ℓ c).map (litGadget ℓ l j ++ ·)

/-- Lift a CNF formula `φ` on `Fin N` by the index gadget `IND_{2^ℓ}^N`, producing a CNF formula
`φ ∘ IND_{2^ℓ}^N` on `LiftVar N ℓ = (Fin N × Fin ℓ) ⊕ (Fin N × Fin (2 ^ ℓ))`. -/
def liftCNF {N : ℕ} (ℓ : ℕ) (φ : Cslib.Logic.PL.CNF (Fin N)) :
    Cslib.Logic.PL.CNF (LiftVar N ℓ) :=
  φ.flatMap (liftClause ℓ)

/-- Decode a lifted clause back to the original clause of `φ` by keeping the `Sum.inr` data
literals and dropping the `Sum.inl` pointer-selector literals. -/
def decodeClause {N ℓ : ℕ} (d : Cslib.Logic.PL.Clause (LiftVar N ℓ)) :
    Cslib.Logic.PL.Clause (Fin N) :=
  d.filterMap fun l =>
    match l with
    | (Sum.inl _, _) => none
    | (Sum.inr (i, _), b) => some (i, b)

@[simp]
theorem eval_litGadget_eq_false_iff {N ℓ : ℕ} (l : Cslib.Logic.PL.Literal (Fin N))
    (j : Fin (2 ^ ℓ)) (x : Fin N → Fin (2 ^ ℓ)) (y : Fin N → Fin (2 ^ ℓ) → Bool) :
    (litGadget ℓ l j).eval (evalLiftInput x y) = false ↔
      x l.1 = j ∧ Cslib.Logic.PL.Literal.eval (Cslib.Communication.Lifting.ind x y) l = false := by
  rw [Cslib.Logic.PL.Clause.eval_eq_false_iff]
  simp only [litGadget, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton]
  constructor
  · intro h
    have hbits : ∀ r : Fin ℓ, indexBit (x l.1) r = indexBit j r := by
      intro r
      have hr := h (Sum.inl (l.1, r), !indexBit j r) (Or.inl ⟨r, rfl⟩)
      simpa [evalLiftInput_inl, aliceBitsEquiv_apply] using hr
    have hxj : x l.1 = j := eq_of_forall_indexBit_eq hbits
    have hlit := h (Sum.inr (l.1, j), l.2) (Or.inr rfl)
    simp only [evalLiftInput_inr] at hlit
    refine ⟨hxj, ?_⟩
    simp only [Cslib.Logic.PL.Literal.eval, Cslib.Communication.Lifting.ind_apply, hxj, hlit]
    cases l.2 <;> rfl
  · rintro ⟨hxj, hlit⟩ u hu
    rcases hu with ⟨r, rfl⟩ | rfl
    · simp [evalLiftInput_inl, aliceBitsEquiv_apply, hxj]
    · simp only [evalLiftInput_inr]
      simp only [Cslib.Logic.PL.Literal.eval, Cslib.Communication.Lifting.ind_apply, hxj] at hlit
      cases hy : y l.1 j <;> cases hl : l.2 <;> simp_all

@[simp]
theorem decodeClause_append {N ℓ : ℕ} (d₁ d₂ : Cslib.Logic.PL.Clause (LiftVar N ℓ)) :
    decodeClause (d₁ ++ d₂) = decodeClause d₁ ++ decodeClause d₂ := by
  simp [decodeClause, List.filterMap_append]

@[simp]
theorem decodeClause_litGadget {N ℓ : ℕ} (l : Cslib.Logic.PL.Literal (Fin N)) (j : Fin (2 ^ ℓ)) :
    decodeClause (litGadget ℓ l j) = [l] := by
  rcases l with ⟨i, b⟩
  have hnil : ((List.finRange ℓ).map fun r => (Sum.inl (i, r), !indexBit j r)).filterMap
      (fun u : Cslib.Logic.PL.Literal (LiftVar N ℓ) =>
        match u with
        | (Sum.inl _, _) => none
        | (Sum.inr (k, _), c) => some (k, c)) = [] := by
    induction (List.finRange ℓ) with
    | nil => rfl
    | cons r rs ih => simp [ih]
  simp [litGadget, decodeClause, List.filterMap_append, hnil]

/-- Every lifted clause `d ∈ liftClause ℓ c` decodes back to `c`. -/
theorem decodeClause_of_mem_liftClause {N ℓ : ℕ} {c : Cslib.Logic.PL.Clause (Fin N)}
    {d : Cslib.Logic.PL.Clause (LiftVar N ℓ)} (hd : d ∈ liftClause ℓ c) :
    decodeClause d = c := by
  induction c generalizing d with
  | nil =>
    simp only [liftClause, List.mem_singleton] at hd
    subst hd; rfl
  | cons l c ih =>
    simp only [liftClause, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hd
    obtain ⟨j, d', hd', rfl⟩ := hd
    simp [ih hd']

/-- If a lifted clause `d ∈ liftClause ℓ c` is falsified by `evalLiftInput x y`, then the original
clause `c` is falsified by `ind x y`. -/
theorem eval_eq_false_of_mem_liftClause {N ℓ : ℕ} {c : Cslib.Logic.PL.Clause (Fin N)}
    {d : Cslib.Logic.PL.Clause (LiftVar N ℓ)} (hd : d ∈ liftClause ℓ c)
    {x : Fin N → Fin (2 ^ ℓ)} {y : Fin N → Fin (2 ^ ℓ) → Bool}
    (hf : d.eval (evalLiftInput x y) = false) :
    c.eval (Cslib.Communication.Lifting.ind x y) = false := by
  induction c generalizing d with
  | nil => rfl
  | cons l c ih =>
    simp only [liftClause, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hd
    obtain ⟨j, d', hd', rfl⟩ := hd
    rw [Cslib.Logic.PL.Clause.eval_eq_false_iff] at hf
    have h1 : (litGadget ℓ l j).eval (evalLiftInput x y) = false :=
      (Cslib.Logic.PL.Clause.eval_eq_false_iff _ _).2 fun u hu => hf u (List.mem_append_left _ hu)
    have h2 : d'.eval (evalLiftInput x y) = false :=
      (Cslib.Logic.PL.Clause.eval_eq_false_iff _ _).2 fun u hu => hf u (List.mem_append_right _ hu)
    have hl : Cslib.Logic.PL.Literal.eval (Cslib.Communication.Lifting.ind x y) l = false :=
      ((eval_litGadget_eq_false_iff l j x y).1 h1).2
    have hc : Cslib.Logic.PL.Clause.eval (Cslib.Communication.Lifting.ind x y) c = false :=
      ih hd' h2
    simp [hl, hc]

/-- Conversely, if `c` is falsified by `ind x y`, then some lifted clause `d ∈ liftClause ℓ c` is
falsified by `evalLiftInput x y`. -/
theorem exists_mem_liftClause_eval_false {N ℓ : ℕ} {c : Cslib.Logic.PL.Clause (Fin N)}
    {x : Fin N → Fin (2 ^ ℓ)} {y : Fin N → Fin (2 ^ ℓ) → Bool}
    (hf : c.eval (Cslib.Communication.Lifting.ind x y) = false) :
    ∃ d ∈ liftClause ℓ c, d.eval (evalLiftInput x y) = false := by
  induction c with
  | nil => exact ⟨[], by simp [liftClause], rfl⟩
  | cons l c ih =>
    simp only [Cslib.Logic.PL.Clause.eval_cons, Bool.or_eq_false_iff] at hf
    obtain ⟨d', hd', hd'f⟩ := ih hf.2
    refine ⟨litGadget ℓ l (x l.1) ++ d', ?_, ?_⟩
    · simp only [liftClause, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨x l.1, d', hd', rfl⟩
    · have h1 : (litGadget ℓ l (x l.1)).eval (evalLiftInput x y) = false :=
        (eval_litGadget_eq_false_iff l (x l.1) x y).2 ⟨rfl, hf.1⟩
      rw [Cslib.Logic.PL.Clause.eval_eq_false_iff] at h1 hd'f ⊢
      intro u hu
      rcases List.mem_append.1 hu with h | h
      · exact h1 u h
      · exact hd'f u h

/-- Exact semantic preservation on lifted assignments: `liftCNF ℓ φ` evaluates identically to `φ`
composed with `IND_{2^ℓ}^N`. -/
theorem eval_liftCNF_evalLiftInput {N ℓ : ℕ} (φ : Cslib.Logic.PL.CNF (Fin N))
    (x : Fin N → Fin (2 ^ ℓ)) (y : Fin N → Fin (2 ^ ℓ) → Bool) :
    (liftCNF ℓ φ).eval (evalLiftInput x y) = φ.eval (Cslib.Communication.Lifting.ind x y) := by
  rw [Bool.eq_iff_iff, Cslib.Logic.PL.CNF.eval_eq_true_iff, Cslib.Logic.PL.CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    by_contra hne
    have hf : c.eval (Cslib.Communication.Lifting.ind x y) = false := by
      cases hval : c.eval (Cslib.Communication.Lifting.ind x y) <;> simp_all
    obtain ⟨d, hd, hdf⟩ := exists_mem_liftClause_eval_false (ℓ := ℓ) hf
    have hmem : d ∈ liftCNF ℓ φ := List.mem_flatMap.2 ⟨c, hc, hd⟩
    have ht := h d hmem
    rw [hdf] at ht
    exact Bool.noConfusion ht
  · intro h d hd
    obtain ⟨c, hc, hdc⟩ := List.mem_flatMap.1 hd
    by_contra hne
    have hdf : d.eval (evalLiftInput x y) = false := by
      cases hval : d.eval (evalLiftInput x y) <;> simp_all
    have hcf := eval_eq_false_of_mem_liftClause hdc hdf
    have hct := h c hc
    rw [hcf] at hct
    exact Bool.noConfusion hct

/-- Number of variables of `liftCNF ℓ φ` (`N * (ℓ + 2 ^ ℓ)`). -/
theorem card_liftVar (N ℓ : ℕ) : Fintype.card (LiftVar N ℓ) = N * (ℓ + 2 ^ ℓ) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Length of a single literal gadget `litGadget ℓ l j` is `ℓ + 1`. -/
theorem length_litGadget {N ℓ : ℕ} (l : Cslib.Logic.PL.Literal (Fin N)) (j : Fin (2 ^ ℓ)) :
    (litGadget ℓ l j).length = ℓ + 1 := by
  simp [litGadget]

/-- Every clause `d ∈ liftClause ℓ c` has exact length `c.length * (ℓ + 1)`. -/
theorem length_of_mem_liftClause {N ℓ : ℕ} {c : Cslib.Logic.PL.Clause (Fin N)}
    {d : Cslib.Logic.PL.Clause (LiftVar N ℓ)} (hd : d ∈ liftClause ℓ c) :
    d.length = c.length * (ℓ + 1) := by
  induction c generalizing d with
  | nil =>
    simp only [liftClause, List.mem_singleton] at hd
    subst hd; simp
  | cons l c ih =>
    simp only [liftClause, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hd
    obtain ⟨j, d', hd', rfl⟩ := hd
    simp only [List.length_append, length_litGadget, ih hd', List.length_cons]
    ring

/-- Every clause `d ∈ liftClause ℓ c` has width at most `c.length * (ℓ + 1)`. -/
theorem width_of_mem_liftClause_le {N ℓ : ℕ} {c : Cslib.Logic.PL.Clause (Fin N)}
    {d : Cslib.Logic.PL.Clause (LiftVar N ℓ)} (hd : d ∈ liftClause ℓ c) :
    d.width ≤ c.length * (ℓ + 1) := by
  rw [← length_of_mem_liftClause hd]
  exact List.toFinset_card_le d

/-- Number of clauses in `liftClause ℓ c` is `(2 ^ ℓ) ^ c.length`. -/
theorem length_liftClause {N ℓ : ℕ} (c : Cslib.Logic.PL.Clause (Fin N)) :
    (liftClause ℓ c).length = (2 ^ ℓ) ^ c.length := by
  induction c with
  | nil => simp [liftClause]
  | cons l c ih =>
    simp only [liftClause, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, List.length_finRange, smul_eq_mul, List.length_cons, pow_succ']

/-- Number of clauses in `liftCNF ℓ φ` when every clause of `φ` has length at most `k`. -/
theorem length_liftCNF_le {N ℓ k : ℕ} {φ : Cslib.Logic.PL.CNF (Fin N)}
    (hk : ∀ c ∈ φ, c.length ≤ k) :
    (liftCNF ℓ φ).length ≤ (2 ^ ℓ) ^ k * φ.length := by
  induction φ with
  | nil => simp [liftCNF]
  | cons c φ ih =>
    have hc : c.length ≤ k := hk c List.mem_cons_self
    have hφ := ih fun c' hc' => hk c' (List.mem_cons_of_mem _ hc')
    have hpow : (2 ^ ℓ) ^ c.length ≤ (2 ^ ℓ) ^ k :=
      Nat.pow_le_pow_right (Nat.two_pow_pos ℓ) hc
    simp only [liftCNF, List.flatMap_cons, List.length_append, length_liftClause,
      List.length_cons, Nat.mul_succ] at hφ ⊢
    omega

/-! ### Corollary 4.5: Tree-like `Res(⊕)` lower bounds via constant-size index lifting -/

/-- **Corollary 4.5 (refutation translation & lower bound)** (`lipics-itcs-2023-14`, Corollary 4.5):
For every `ℓ ≥ 2` (`m = 2^ℓ ≥ 4`), CNF `φ` on `Fin N` with clause width at most `k` and
resolution refutation width lower bound `W` (`∀ w < W, ¬φ.RefutableInWidth w`), every tree-like
`Res(⊕)` refutation `π` of `liftCNF ℓ φ` yields a tree-like resolution refutation `d` of `φ`
satisfying `2 ^ (W - k) ≤ d.toDecisionTree.leafCount ≤ π.leafCount` and `d.size ≤ π.nodeCount`. -/
theorem corollary_4_5 {N ℓ k W : ℕ} (hℓ : 2 ≤ ℓ)
    (φ : Cslib.Logic.PL.CNF (Fin N))
    (hk : ∀ c ∈ φ, c.width ≤ k)
    (hW : ∀ w < W, ¬φ.RefutableInWidth w)
    (π : ResXor.TreeDerivation (liftCNF ℓ φ) Set.univ) :
    ∃ d : φ.Derivation [],
      2 ^ (W - k) ≤ d.toDecisionTree.leafCount ∧
      d.toDecisionTree.leafCount ≤ π.leafCount ∧
      d.size ≤ π.nodeCount := by
  obtain ⟨T_xor, hTxor, hleaf_xor, _, _⟩ := π.toParityDecisionTree
  let T_mapped : ParityDecisionTree (LiftVar N ℓ) (Cslib.Logic.PL.Clause (Fin N)) :=
    T_xor.map decodeClause
  have hsolve : ∀ (x : Fin N → Fin (2 ^ ℓ)) (y : Fin N → Fin (2 ^ ℓ) → Bool),
      let c := T_mapped.eval (evalLiftInput x y)
      c ∈ φ ∧ c.eval (Cslib.Communication.Lifting.ind x y) = false := by
    intro x y
    obtain ⟨hmem, hfalse⟩ := hTxor (evalLiftInput x y) (Set.mem_univ _)
    obtain ⟨c, hcφ, hdc⟩ := List.mem_flatMap.1 hmem
    have hdec : decodeClause (T_xor.eval (evalLiftInput x y)) = c :=
      decodeClause_of_mem_liftClause hdc
    simp only [T_mapped, ParityDecisionTree.eval_map, hdec]
    exact ⟨hcφ, eval_eq_false_of_mem_liftClause hdc hfalse⟩
  obtain ⟨T, hTsol, _, _, hTleaf, _⟩ := theorem_4_4_rel hℓ
    (fun z c => c ∈ φ ∧ c.eval z = false) T_mapped hsolve
  have hTfinds : T.FindsFalsifiedClause φ := (decisionTreeSolves_iff T _).1 hTsol
  obtain ⟨d, hdleaf⟩ := hTfinds.exists_derivation_leafCount_le
  have hleaf_le : d.toDecisionTree.leafCount ≤ π.leafCount :=
    hdleaf.trans (hTleaf.trans (by simpa [T_mapped] using hleaf_xor))
  have hsize_le : d.size ≤ π.nodeCount := by
    have h1 := d.two_mul_leafCount_toDecisionTree
    have h2 := π.nodeCount_add_one_eq_two_mul_leafCount
    omega
  have hlb := (proposition_2_6 hk hW d).1
  exact ⟨d, hlb, hleaf_le, hsize_le⟩

/-- **Corollary 4.5 (direct size lower bound)** (`lipics-itcs-2023-14`, Corollary 4.5):
Under the hypotheses of `corollary_4_5`, every tree-like `Res(⊕)` refutation `π` of `liftCNF ℓ φ`
has at least `2 ^ (W - k)` leaves and at least `2 ^ (W - k)` nodes. -/
theorem corollary_4_5_bound {N ℓ k W : ℕ} (hℓ : 2 ≤ ℓ)
    (φ : Cslib.Logic.PL.CNF (Fin N))
    (hk : ∀ c ∈ φ, c.width ≤ k)
    (hW : ∀ w < W, ¬φ.RefutableInWidth w)
    (π : ResXor.TreeDerivation (liftCNF ℓ φ) Set.univ) :
    2 ^ (W - k) ≤ π.leafCount ∧ 2 ^ (W - k) ≤ π.nodeCount := by
  obtain ⟨d, hlb, hleaf, hsize⟩ := corollary_4_5 hℓ φ hk hW π
  exact ⟨hlb.trans hleaf, (hlb.trans d.leafCount_toDecisionTree_le_size).trans hsize⟩

/-! ### Concrete Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Proposition 2.4 (`n = 4, p = 1/2`, unique median `m = 2`). -/
theorem witness_proposition_2_4 :
    ∃ m : ℕ, IsBinomialMedian 4 ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ m ∧
      (⌊(4 : ℝ) * (1 / 2 : ℝ)⌋₊ ≤ m ∧ m ≤ ⌈(4 : ℝ) * (1 / 2 : ℝ)⌉₊) := by
  let p : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  obtain ⟨m, hm⟩ := exists_isBinomialMedian 4 p
  exact ⟨m, hm, proposition_2_4 hm⟩

/-- Non-vacuity witness for Theorem 1.2 on `N = 8, m = 2, Δ = 1, K = 2`. -/
theorem witness_theorem_1_2 :
    ∃ (Y : Finset (Fin 8 → Cslib.BitString 2)) (hY : Y.Nonempty),
      subsetDeficiency Y hY ≤ 1 ∧
      HasMinEntropyRate (Cslib.Probability.PMF.uniformOfFinset Y hY) (1 - 1 / (2 : ℝ)) ∧
      ∀ I : Finset (Fin 8), (I.card : ℝ) ≤ (2 - 1) * 1 →
        ¬∃ x : Fin 8 → Fin 2, ∃ y ∈ Y,
          ∀ i ∉ I, Cslib.Communication.Lifting.ind x y i = false :=
  theorem_1_2 (N := 8) (m := 2) (Δ := 1) (K := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity witness for Theorem 1.4 on `N = 16, b = 1, Δ = 1, K = 2`. -/
theorem witness_theorem_1_4 :
    ∃ (Y : Finset (Fin 16 → Cslib.BitString 1)) (hY : Y.Nonempty),
      Y ⊂ Finset.univ ∧
      subsetDeficiency Y hY ≤ 1 ∧
      (∃ τ : ℝ, 1 - 1 / ((1 : ℕ) : ℝ) < τ ∧
        HasMinEntropyRate (Cslib.Probability.PMF.uniformOfFinset Y hY) τ) ∧
      ∀ I : Finset (Fin 16), (I.card : ℝ) ≤ (2 - 1) * 1 →
        ¬∃ x : Fin 16 → Cslib.BitString 1, ∃ y ∈ Y,
          ∀ i ∉ I, ipN x y i = true := by
  refine theorem_1_4 (N := 16) (b := 1) (Δ := 1) (K := 2)
    (by norm_num) (by norm_num) (by norm_num) ?_
  have h16 : ((16 : ℕ) : ℝ) / ((2 : ℝ) * (1 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Non-vacuity witness for Theorem 4.1 (`N = 1, m = 4`, `f z = z 0`, concrete `(∗, ⊕)`-protocol
of depth `3`). -/
theorem witness_theorem_4_1 :
    ∃ (P : Cslib.Communication.Protocol (Fin 1 → Fin 4) (Fin 1 → Fin 4 → Bool) Bool),
      IsBobParity P ∧
      (∀ x y, P.run x y = (fun z : Fin 1 → Bool => z 0) (Cslib.Communication.Lifting.ind x y)) ∧
      (1 / 2 : ℝ) * (Cslib.DecisionTree.complexity (fun z : Fin 1 → Bool => z 0) : ℝ) *
        Real.logb 2 4 ≤ (P.depth : ℝ) := by
  let bobBit (j : Fin 4) :
      Cslib.Communication.Protocol (Fin 1 → Fin 4) (Fin 1 → Fin 4 → Bool) Bool :=
    .bob (fun y => y 0 j) (.output false) (.output true)
  let P : Cslib.Communication.Protocol (Fin 1 → Fin 4) (Fin 1 → Fin 4 → Bool) Bool :=
    .alice (fun x => decide (2 ≤ (x 0).val))
      (.alice (fun x => decide ((x 0).val = 1)) (bobBit 0) (bobBit 1))
      (.alice (fun x => decide ((x 0).val = 3)) (bobBit 2) (bobBit 3))
  have hbobBit : ∀ j : Fin 4, IsBobParity (bobBit j) := fun j =>
    isBobParity_bob _
      (isParityFn_of_eq {(0, j)} false (funext fun w => by simp [Cslib.parityOn_singleton]))
      (isBobParity_output false) (isBobParity_output true)
  have hP : IsBobParity P :=
    isBobParity_alice _
      (isBobParity_alice _ (hbobBit 0) (hbobBit 1))
      (isBobParity_alice _ (hbobBit 2) (hbobBit 3))
  have hcomp : ∀ x y,
      P.run x y = (fun z : Fin 1 → Bool => z 0) (Cslib.Communication.Lifting.ind x y) := by
    intro x y
    change P.run x y = y 0 (x 0)
    match h : x 0 with
    | ⟨0, _⟩ => simp [P, bobBit, h]
    | ⟨1, _⟩ => simp [P, bobBit, h]
    | ⟨2, _⟩ => simp [P, bobBit, h]
    | ⟨3, _⟩ => simp [P, bobBit, h]
  exact ⟨P, hP, hcomp, theorem_4_1_fun (by norm_num) (fun z : Fin 1 → Bool => z 0) P hP hcomp⟩

/-- Non-vacuity witness for Theorem 4.3 (`N = 1, ℓ = 2`, `f z = z 0`, concrete `(⊕, ⊕)`-protocol
with `8` leaves). -/
theorem witness_theorem_4_3 :
    ∃ (P : Cslib.Communication.Protocol (Fin 1 → Fin (2 ^ 2))
        (Fin 1 → Fin (2 ^ 2) → Bool) Bool),
      IsBothParity (ℓ := 2) P ∧
      (∀ x y, P.run x y = (fun z : Fin 1 → Bool => z 0) (Cslib.Communication.Lifting.ind x y)) ∧
      (Cslib.DecisionTree.complexity (fun z : Fin 1 → Bool => z 0) : ℝ) ≤
        2 * Real.logb ((2 ^ 2 : ℕ) : ℝ) (P.leafCount : ℝ) := by
  let bobBit (j : Fin (2 ^ 2)) :
      Cslib.Communication.Protocol (Fin 1 → Fin (2 ^ 2)) (Fin 1 → Fin (2 ^ 2) → Bool) Bool :=
    .bob (fun y => y 0 j) (.output false) (.output true)
  let jOf (b0 b1 : Bool) : Fin (2 ^ 2) :=
    Cslib.BitString.equivFin 2 fun r => if r.val = 0 then b0 else b1
  let P : Cslib.Communication.Protocol (Fin 1 → Fin (2 ^ 2))
      (Fin 1 → Fin (2 ^ 2) → Bool) Bool :=
    .alice (fun x => indexBit (x 0) 0)
      (.alice (fun x => indexBit (x 0) 1) (bobBit (jOf false false)) (bobBit (jOf false true)))
      (.alice (fun x => indexBit (x 0) 1) (bobBit (jOf true false)) (bobBit (jOf true true)))
  have hbobBit : ∀ j : Fin (2 ^ 2), IsBothParity (ℓ := 2) (bobBit j) := fun j =>
    isBothParity_bob _
      (isParityFn_of_eq {(0, j)} false (funext fun w => by simp [Cslib.parityOn_singleton]))
      (isBothParity_output false) (isBothParity_output true)
  have haliceBit : ∀ r : Fin 2, IsParityFn (fun w : Fin 1 × Fin 2 → Bool =>
      indexBit ((aliceBitsEquiv 1 2).symm w 0) r) := fun r =>
    isParityFn_of_eq {(0, r)} false (funext fun w => by
      have hr := congrFun ((aliceBitsEquiv 1 2).apply_symm_apply w) (0, r)
      simpa [aliceBitsEquiv_apply, Cslib.parityOn_singleton] using hr)
  have hP : IsBothParity (ℓ := 2) P :=
    isBothParity_alice _ (haliceBit 0)
      (isBothParity_alice _ (haliceBit 1) (hbobBit _) (hbobBit _))
      (isBothParity_alice _ (haliceBit 1) (hbobBit _) (hbobBit _))
  have hcomp : ∀ x y,
      P.run x y = (fun z : Fin 1 → Bool => z 0) (Cslib.Communication.Lifting.ind x y) := by
    intro x y
    change P.run x y = y 0 (x 0)
    have hrec : ∀ b0 b1 : Bool,
        indexBit (x 0) 0 = b0 → indexBit (x 0) 1 = b1 → x 0 = jOf b0 b1 := by
      intro b0 b1 h0 h1
      apply eq_of_forall_indexBit_eq
      intro r
      fin_cases r
      · simp [h0, jOf, indexBit_eq]
      · simp [h1, jOf, indexBit_eq]
    cases h0 : indexBit (x 0) 0 <;> cases h1 : indexBit (x 0) 1
    all_goals
      have hx := hrec _ _ h0 h1
      simp only [P, bobBit, Cslib.Communication.Protocol.run, h0, h1, Bool.cond_true,
        Bool.cond_false, ← hx]
      cases y 0 (x 0) <;> rfl
  exact ⟨P, hP, hcomp, theorem_4_3_fun (by norm_num) (fun z : Fin 1 → Bool => z 0) P hP hcomp⟩

/-- Non-vacuity witness for Theorem 4.4 (`N = 1, ℓ = 2`, `f z = z 0`, concrete parity decision
tree computing `f ∘ IND_4^1`). -/
theorem witness_theorem_4_4 :
    ∃ (t : ParityDecisionTree (LiftVar 1 2) Bool),
      (∀ (x : Fin 1 → Fin (2 ^ 2)) (y : Fin 1 → Fin (2 ^ 2) → Bool),
        t.eval (evalLiftInput x y) = y 0 (x 0)) ∧
      Cslib.DecisionTree.complexity (fun z : Fin 1 → Bool => z 0) ≤ t.depth ∧
      2 ^ Cslib.DecisionTree.complexity (fun z : Fin 1 → Bool => z 0) ≤ t.leafCount := by
  let jOf (b0 b1 : Bool) : Fin (2 ^ 2) :=
    Cslib.BitString.equivFin 2 fun r => if r.val = 0 then b0 else b1
  let qY (j : Fin (2 ^ 2)) : ParityDecisionTree (LiftVar 1 2) Bool :=
    .node {Sum.inr (0, j)} (.leaf false) (.leaf true)
  let t : ParityDecisionTree (LiftVar 1 2) Bool :=
    .node {Sum.inl (0, 0)}
      (.node {Sum.inl (0, 1)} (qY (jOf false false)) (qY (jOf false true)))
      (.node {Sum.inl (0, 1)} (qY (jOf true false)) (qY (jOf true true)))
  have hcomp : ∀ (x : Fin 1 → Fin (2 ^ 2)) (y : Fin 1 → Fin (2 ^ 2) → Bool),
      t.eval (evalLiftInput x y) = y 0 (x 0) := by
    intro x y
    have hrec : ∀ b0 b1 : Bool,
        indexBit (x 0) 0 = b0 → indexBit (x 0) 1 = b1 → x 0 = jOf b0 b1 := by
      intro b0 b1 h0 h1
      apply eq_of_forall_indexBit_eq
      intro r
      fin_cases r
      · simp [h0, jOf, indexBit_eq]
      · simp [h1, jOf, indexBit_eq]
    have hinl : ∀ r : Fin 2, evalLiftInput x y (Sum.inl (0, r)) = indexBit (x 0) r := fun r => by
      rw [evalLiftInput_inl, aliceBitsEquiv_apply]
    have hinr : ∀ j : Fin (2 ^ 2), evalLiftInput x y (Sum.inr (0, j)) = y 0 j := fun j =>
      evalLiftInput_inr x y (0, j)
    cases h0 : indexBit (x 0) 0 <;> cases h1 : indexBit (x 0) 1
    all_goals
      have hx := hrec _ _ h0 h1
      simp only [t, qY, ParityDecisionTree.eval_node, ParityDecisionTree.eval_leaf,
        Cslib.parityOn_singleton, hinl, hinr, h0, h1, Bool.cond_true, Bool.cond_false, ← hx]
      cases y 0 (x 0) <;> rfl
  have hres := theorem_4_4_fun (by norm_num : 2 ≤ 2) (fun z : Fin 1 → Bool => z 0) t hcomp
  exact ⟨t, hcomp, hres.1, hres.2⟩

/-- Non-vacuity witness for Corollary 4.5 on the 1-variable unsatisfiable CNF
`φ = [[(0, true)], [(0, false)]]` lifted with `IND_4^1` (`ℓ = 2`, `k = 1`, `W = 1`). -/
theorem witness_corollary_4_5 :
    let φ : Cslib.Logic.PL.CNF (Fin 1) := [[(0, true)], [(0, false)]]
    ∃ (π : ResXor.TreeDerivation (liftCNF 2 φ) Set.univ) (d : φ.Derivation []),
      2 ^ (1 - 1) ≤ d.toDecisionTree.leafCount ∧
      d.toDecisionTree.leafCount ≤ π.leafCount ∧
      d.size ≤ π.nodeCount := by
  intro φ
  have hk : ∀ c ∈ φ, c.width ≤ 1 := by
    intro c hc
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  have hno_nil : ∀ ls, φ.IsProof ls → (∀ c ∈ ls, c.width ≤ 0) → ∀ c ∈ ls, c ≠ [] := by
    intro ls hproof
    induction hproof with
    | nil => intro _ _ hc; exact absurd hc List.not_mem_nil
    | mem _ hc ih =>
      intro hwidth c' hc'
      rcases List.mem_cons.1 hc' with rfl | hrest
      · simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp
      · exact ih (fun c hc => hwidth c (List.mem_cons_of_mem _ hc)) c' hrest
    | @resolvent ls' c₁ c₂ u _ hc₁ _ hu₁ _ _ =>
      intro hwidth _ _
      have hc₁0 : c₁.width = 0 :=
        Nat.eq_zero_of_le_zero (hwidth c₁ (List.mem_cons_of_mem _ hc₁))
      have hc₁nil : c₁ = [] := Cslib.Logic.PL.Clause.eq_nil_of_width_eq_zero hc₁0
      subst hc₁nil
      exact absurd hu₁ List.not_mem_nil
  have hW : ∀ w < 1, ¬φ.RefutableInWidth w := by
    intro w hw ⟨ls, hproof, hnil, hwidth⟩
    have hw0 : w = 0 := by omega
    subst hw0
    exact hno_nil ls hproof hwidth [] hnil rfl
  let jOf (b0 b1 : Bool) : Fin (2 ^ 2) :=
    Cslib.BitString.equivFin 2 fun r => if r.val = 0 then b0 else b1
  let cTrue (j : Fin (2 ^ 2)) : Cslib.Logic.PL.Clause (LiftVar 1 2) := litGadget 2 (0, true) j
  let cFalse (j : Fin (2 ^ 2)) : Cslib.Logic.PL.Clause (LiftVar 1 2) := litGadget 2 (0, false) j
  let leafY (j : Fin (2 ^ 2)) :
      ParityDecisionTree (LiftVar 1 2) (Cslib.Logic.PL.Clause (LiftVar 1 2)) :=
    .node {Sum.inr (0, j)} (.leaf (cTrue j)) (.leaf (cFalse j))
  let T : ParityDecisionTree (LiftVar 1 2) (Cslib.Logic.PL.Clause (LiftVar 1 2)) :=
    .node {Sum.inl (0, 0)}
      (.node {Sum.inl (0, 1)} (leafY (jOf false false)) (leafY (jOf false true)))
      (.node {Sum.inl (0, 1)} (leafY (jOf true false)) (leafY (jOf true true)))
  have hcT : ∀ j, cTrue j ∈ liftCNF 2 φ := fun j => by
    refine List.mem_flatMap.2 ⟨[(0, true)], by simp [φ], ?_⟩
    simp only [liftClause, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_singleton]
    exact ⟨j, [], rfl, by simp [cTrue]⟩
  have hcF : ∀ j, cFalse j ∈ liftCNF 2 φ := fun j => by
    refine List.mem_flatMap.2 ⟨[(0, false)], by simp [φ], ?_⟩
    simp only [liftClause, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_singleton]
    exact ⟨j, [], rfl, by simp [cFalse]⟩
  have hTfinds : T.FindsFalsifiedClause (liftCNF 2 φ) :=
    ParityDecisionTree.findsFalsifiedClause_mk fun w => by
      let b0 := w (Sum.inl (0, 0))
      let b1 := w (Sum.inl (0, 1))
      let j := jOf b0 b1
      have hbit : ∀ r : Fin 2, indexBit j r = w (Sum.inl (0, r)) := fun r => by
        fin_cases r <;> simp [j, jOf, b0, b1, indexBit_eq]
      have hEvalT : w (Sum.inr (0, j)) = false → (cTrue j).eval w = false := fun hy => by
        rw [Cslib.Logic.PL.Clause.eval_eq_false_iff]
        intro u hu
        simp only [cTrue, litGadget, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hu
        rcases hu with ⟨r, rfl⟩ | rfl
        · simp [hbit r]
        · simp [hy]
      have hEvalF : w (Sum.inr (0, j)) = true → (cFalse j).eval w = false := fun hy => by
        rw [Cslib.Logic.PL.Clause.eval_eq_false_iff]
        intro u hu
        simp only [cFalse, litGadget, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hu
        rcases hu with ⟨r, rfl⟩ | rfl
        · simp [hbit r]
        · simp [hy]
      have hj_eq : j = jOf (w (Sum.inl (0, 0))) (w (Sum.inl (0, 1))) := rfl
      cases hb0 : w (Sum.inl (0, 0)) <;> cases hb1 : w (Sum.inl (0, 1)) <;>
        cases hby : w (Sum.inr (0, j))
      all_goals
        rw [hb0, hb1] at hj_eq
        simp only [T, leafY, ParityDecisionTree.eval_node, ParityDecisionTree.eval_leaf,
          Cslib.parityOn_singleton, hb0, hb1, ← hj_eq, hby]
        first
        | exact ⟨hcT j, hEvalT hby⟩
        | exact ⟨hcF j, hEvalF hby⟩
  obtain ⟨π, _, _⟩ :=
    (ResXor.proposition_2_8 (liftCNF 2 φ) T.leafCount T.depth).2 ⟨T, hTfinds, le_rfl, le_rfl⟩
  obtain ⟨d, h1, h2, h3⟩ := corollary_4_5 (by norm_num : 2 ≤ 2) φ hk hW π
  exact ⟨π, d, h1, h2, h3⟩

end

end Papers.lipics_itcs_2023_14
