module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Nikhil S. Mande,
   Swagato Sanyal, and Suhail Sherif, "Lifting to Parity Decision Trees via Stifling",
   lipics-itcs-2023-33, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import CslibFrontier.Foundations.Data.BitString.AffineSubspace
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Lifting to Parity Decision Trees via Stifling

This module introduces the core complexity measures, gadgets, and stifling predicate from
"Lifting to Parity Decision Trees via Stifling" (`lipics-itcs-2023-33`, DOI:
`10.4230/LIPIcs.ITCS.2023.33`).

## Main definitions

* `Papers.lipics_itcs_2023_33.Stifled`: a Boolean function is `k`-stifled when any set of at
  most `k` variables can be made irrelevant to the output (`Definition 1`).
* `Papers.lipics_itcs_2023_33.stifle`: canonical partial assignment forcing `g` to `b` while
  leaving `S` free (`Definition 12`).
* `Papers.lipics_itcs_2023_33.dtDepth`, `Papers.lipics_itcs_2023_33.dtSize`: deterministic
  decision tree depth and size complexity of a relation (`Section 2.1.1`).
* `Papers.lipics_itcs_2023_33.ParityDecisionTree`,
  `Papers.lipics_itcs_2023_33.pdtDepth`, `Papers.lipics_itcs_2023_33.pdtSize`: parity decision
  trees and their depth and size complexities (`Section 2.1.1`).
* `Papers.lipics_itcs_2023_33.SubspaceDecisionTree`,
  `Papers.lipics_itcs_2023_33.sdtDepth`: affine subspace decision trees and complexity
  (`Section 2.1.1`).
* `Papers.lipics_itcs_2023_33.NonAdaptiveDT`, `Papers.lipics_itcs_2023_33.NonAdaptivePDT`,
  `Papers.lipics_itcs_2023_33.nadtDepth`, `Papers.lipics_itcs_2023_33.napdtDepth`:
  non-adaptive decision trees and parity decision trees (`Section 2.7`).
* `Papers.lipics_itcs_2023_33.composeRel`, `Papers.lipics_itcs_2023_33.composeRelFin`:
  lifting / gadget composition of relations (`Section 2.1.2`).
* `Papers.lipics_itcs_2023_33.indGadget`, `Papers.lipics_itcs_2023_33.ipGadget`,
  `Papers.lipics_itcs_2023_33.majGadget`: Indexing (`Definition 5`), Inner Product modulo 2
  (`Definition 6`), and Majority gadgets.
-/

public section

namespace Papers.lipics_itcs_2023_33

open Cslib Cslib.BitString Finset

/-! ### Stifling (Definitions 1 and 12) -/

/-- A Boolean function `g : (κ → Bool) → Bool` is `k`-stifled (`Definition 1`) if for every
subset `S` of at most `k` variables and every `b : Bool`, there is an assignment to the variables
outside `S` that forces `g` to evaluate to `b` on every completion. -/
@[expose] def Stifled {κ : Type*} (k : ℕ) (g : (κ → Bool) → Bool) : Prop :=
  ∀ (S : Finset κ), S.card ≤ k → ∀ b : Bool,
    ∃ z : κ → Bool, ∀ x : κ → Bool, (∀ i ∉ S, x i = z i) → g x = b

/-- Equivalent formulation of `Stifled` using `Cslib.BitString.PartialAssignment`. -/
theorem stifled_iff_partialAssignment {κ : Type*} [Fintype κ]
    {k : ℕ} {g : (κ → Bool) → Bool} :
    Stifled k g ↔ ∀ (S : Finset κ), S.card ≤ k → ∀ b : Bool,
      ∃ ρ : PartialAssignment κ, ρ.free = S ∧ ∀ x : κ → Bool, ρ.Agrees x → g x = b := by
  classical
  constructor
  · intro hg S hS b
    obtain ⟨z, hz⟩ := hg S hS b
    refine ⟨fun i => if i ∈ S then none else some (z i), ?_, ?_⟩
    · ext i
      simp
    · intro x hx
      refine hz x fun i hi => ?_
      exact hx i (z i) (by simp [hi])
  · intro hg S hS b
    obtain ⟨ρ, hfree, hρ⟩ := hg S hS b
    refine ⟨fun i => (ρ i).getD false, fun x hx => ?_⟩
    refine hρ x fun i c hic => ?_
    have hi : i ∉ S := by
      rw [← hfree, PartialAssignment.mem_free, hic]
      simp
    simp [hx i hi, hic]

/-- Decreasing the stifling parameter preserves the stifling property. -/
theorem Stifled.mono {κ : Type*} {k₁ k₂ : ℕ} {g : (κ → Bool) → Bool}
    (hk : k₁ ≤ k₂) (hg : Stifled k₂ g) : Stifled k₁ g :=
  fun S hS b => hg S (hS.trans hk) b

/-- Any `k`-stifled Boolean function is surjective onto `Bool`. -/
theorem Stifled.surjective {κ : Type*} {k : ℕ} {g : (κ → Bool) → Bool}
    (hg : Stifled k g) : Function.Surjective g := fun b => by
  obtain ⟨z, hz⟩ := hg ∅ (Nat.zero_le k) b
  exact ⟨z, hz z fun _ _ => rfl⟩

/-- Negation characterization of `Stifled`. -/
theorem not_stifled_iff {κ : Type*} {k : ℕ} {g : (κ → Bool) → Bool} :
    ¬ Stifled k g ↔
      ∃ S : Finset κ, S.card ≤ k ∧ ∃ b : Bool, ∀ z : κ → Bool,
        ∃ x : κ → Bool, (∀ i ∉ S, x i = z i) ∧ g x ≠ b := by
  simp only [Stifled, not_forall, not_exists, exists_prop]

/-- Canonical partial assignment `STIFLE_g(S, b)` (`Definition 12`) leaving `S` free and forcing
all completions to evaluate `g` to `b`. -/
noncomputable def stifle {κ : Type*} [DecidableEq κ] {k : ℕ} {g : (κ → Bool) → Bool}
    (hg : Stifled k g) {S : Finset κ} (hS : S.card ≤ k) (b : Bool) : PartialAssignment κ :=
  let z := Classical.choose (hg S hS b)
  fun i => if i ∈ S then none else some (z i)

theorem stifle_apply_of_mem {κ : Type*} [DecidableEq κ] {k : ℕ} {g : (κ → Bool) → Bool}
    (hg : Stifled k g) {S : Finset κ} (hS : S.card ≤ k) (b : Bool) {i : κ} (hi : i ∈ S) :
    stifle hg hS b i = none := by
  simp [stifle, hi]

theorem stifle_apply_of_notMem {κ : Type*} [DecidableEq κ] {k : ℕ} {g : (κ → Bool) → Bool}
    (hg : Stifled k g) {S : Finset κ} (hS : S.card ≤ k) (b : Bool) {i : κ} (hi : i ∉ S) :
    stifle hg hS b i = some ((Classical.choose (hg S hS b)) i) := by
  simp [stifle, hi]

/-- The free coordinates of `stifle hg hS b` are exactly `S`. -/
theorem free_stifle {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ} {g : (κ → Bool) → Bool}
    (hg : Stifled k g) {S : Finset κ} (hS : S.card ≤ k) (b : Bool) :
    (stifle hg hS b).free = S := by
  ext i
  simp [stifle]

/-- Any completion of `stifle hg hS b` evaluates `g` to `b`. -/
theorem eval_eq_of_agrees_stifle {κ : Type*} [DecidableEq κ] {k : ℕ} {g : (κ → Bool) → Bool}
    (hg : Stifled k g) {S : Finset κ} (hS : S.card ≤ k) (b : Bool)
    {x : κ → Bool} (hx : (stifle hg hS b).Agrees x) : g x = b := by
  refine (Classical.choose_spec (hg S hS b)) x fun i hi => ?_
  exact hx i _ (stifle_apply_of_notMem hg hS b hi)

/-- Filling `stifle hg hS b` with any string forces `g` to `b`. -/
theorem eval_fill_stifle {κ : Type*} [DecidableEq κ] {k : ℕ} {g : (κ → Bool) → Bool}
    (hg : Stifled k g) {S : Finset κ} (hS : S.card ≤ k) (b : Bool) (x : κ → Bool) :
    g ((stifle hg hS b).fill x) = b :=
  eval_eq_of_agrees_stifle hg hS b (PartialAssignment.agrees_fill _ x)

/-! ### Decision Trees for Relations (`Section 2.1.1`) -/

/-- A decision tree `t` computes a relation `f : (ι → Bool) → R → Prop` if on every input `x`,
`(x, t.eval x)` belongs to `f`. -/
@[expose] def DTComputesRel {ι R : Type*} (t : DecisionTree ι R) (f : (ι → Bool) → R → Prop) :
    Prop :=
  ∀ x : ι → Bool, f x (t.eval x)

/-- Every total relation on finitely many Boolean variables is computed by some decision tree of
depth at most `Fintype.card ι`. -/
theorem exists_dt_computesRel {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) :
    ∃ t : DecisionTree ι R, DTComputesRel t f ∧ t.depth ≤ Fintype.card ι := by
  classical
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes (fun x => (hf x).choose)
  refine ⟨t, fun x => ?_, hd⟩
  rw [ht x]
  exact (hf x).choose_spec

/-- Deterministic decision tree depth complexity `DT(f)` of a relation `f`. -/
noncomputable def dtDepth {ι R : Type*} (f : (ι → Bool) → R → Prop) : ℕ :=
  sInf {d : ℕ | ∃ t : DecisionTree ι R, DTComputesRel t f ∧ t.depth ≤ d}

/-- Deterministic decision tree size complexity `DTsize(f)` (minimum leaf count) of `f`. -/
noncomputable def dtSize {ι R : Type*} (f : (ι → Bool) → R → Prop) : ℕ :=
  sInf {s : ℕ | ∃ t : DecisionTree ι R, DTComputesRel t f ∧ t.leafCount ≤ s}

/-- Upper bound on `dtDepth` from a witness tree. -/
theorem dtDepth_le_depth {ι R : Type*} {f : (ι → Bool) → R → Prop}
    {t : DecisionTree ι R} (ht : DTComputesRel t f) : dtDepth f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Upper bound on `dtSize` from a witness tree. -/
theorem dtSize_le_leafCount {ι R : Type*} {f : (ι → Bool) → R → Prop}
    {t : DecisionTree ι R} (ht : DTComputesRel t f) : dtSize f ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Attainment of `dtDepth` for a total relation. -/
theorem exists_dt_depth_eq {ι R : Type*} [Finite ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) :
    ∃ t : DecisionTree ι R, DTComputesRel t f ∧ t.depth = dtDepth f := by
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := exists_dt_computesRel hf
  have hne : {d : ℕ | ∃ t : DecisionTree ι R, DTComputesRel t f ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, t₀, ht₀, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (dtDepth_le_depth ht)⟩

/-- `dtDepth f` agrees with `Cslib.DecisionTree.complexity f` for total functions. -/
theorem dtDepth_eq_complexity {ι R : Type*} [Finite ι] (f : (ι → Bool) → R) :
    dtDepth (fun x r => r = f x) = DecisionTree.complexity f := by
  simp only [dtDepth, DecisionTree.complexity, DTComputesRel, DecisionTree.Computes, eq_comm]

/-! ### Parity Decision Trees (`Section 2.1.1`) -/

/-- A parity decision tree over Boolean variables indexed by `ι` with outputs in `R`: each
internal node queries the inner product `⟨P, x⟩` over `𝔽₂` for a parity vector `P : ι → Bool`. -/
abbrev ParityDecisionTree (ι R : Type*) : Type _ :=
  DecisionTree (ι → Bool) R

/-- Evaluation of a parity decision tree on input `x : ι → Bool`. -/
@[expose] def pdtEval {ι R : Type*} [Fintype ι] (t : ParityDecisionTree ι R)
    (x : ι → Bool) : R :=
  t.eval (fun P => P ⬝ᵥ x)

@[simp] theorem pdtEval_leaf {ι R : Type*} [Fintype ι] (r : R) (x : ι → Bool) :
    pdtEval (.leaf r : ParityDecisionTree ι R) x = r :=
  rfl

@[simp] theorem pdtEval_node {ι R : Type*} [Fintype ι] (P : ι → Bool)
    (t₀ t₁ : ParityDecisionTree ι R) (x : ι → Bool) :
    pdtEval (.node P t₀ t₁) x = cond (P ⬝ᵥ x) (pdtEval t₁ x) (pdtEval t₀ x) :=
  rfl

@[simp] theorem pdtEval_map {ι R R' : Type*} [Fintype ι] (t : ParityDecisionTree ι R)
    (φ : R → R') (x : ι → Bool) : pdtEval (t.map φ) x = φ (pdtEval t x) :=
  DecisionTree.eval_map φ t _

theorem pdtEval_mapQueries {ι ι' R : Type*} [Fintype ι']
    (t : ParityDecisionTree ι R) (φ : (ι → Bool) → (ι' → Bool)) (x : ι' → Bool) :
    pdtEval (t.mapQueries φ) x = t.eval (fun P => φ P ⬝ᵥ x) :=
  DecisionTree.eval_mapQueries φ t _

theorem pdtEval_congr_queries {ι ι' R : Type*} [Fintype ι] [Fintype ι']
    (t : ParityDecisionTree ι R) (φ : (ι → Bool) → (ι' → Bool))
    (x : ι' → Bool) (x₀ : ι → Bool) (h : ∀ P, φ P ⬝ᵥ x = P ⬝ᵥ x₀) :
    pdtEval (t.mapQueries φ) x = pdtEval t x₀ := by
  rw [pdtEval_mapQueries]
  change t.eval (fun P => φ P ⬝ᵥ x) = t.eval (fun P => P ⬝ᵥ x₀)
  congr 1
  exact funext h

/-- A parity decision tree `t` computes a relation `f` if `(x, pdtEval t x) ∈ f` for all `x`. -/
@[expose] def PDTComputesRel {ι R : Type*} [Fintype ι] (t : ParityDecisionTree ι R)
    (f : (ι → Bool) → R → Prop) : Prop :=
  ∀ x : ι → Bool, f x (pdtEval t x)

/-- Embedding an ordinary decision tree as a parity decision tree querying singleton parities. -/
def dtToPDT {ι R : Type*} [DecidableEq ι] (t : DecisionTree ι R) : ParityDecisionTree ι R :=
  t.mapQueries (fun i j => decide (j = i))

/-- The embedded decision tree evaluates identically as a parity decision tree. -/
theorem pdtEval_dtToPDT {ι R : Type*} [Fintype ι] [DecidableEq ι]
    (t : DecisionTree ι R) (x : ι → Bool) :
    pdtEval (dtToPDT t) x = t.eval x := by
  have hsingle (i : ι) : (fun j => decide (j = i)) ⬝ᵥ x = x i := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp [Bool.mul_eq_and]
    · intro j _ hj
      simp [hj, Bool.mul_eq_and, Bool.zero_eq_false]
    · simp
  simp only [pdtEval, dtToPDT, DecisionTree.eval_mapQueries]
  congr 1
  ext i
  exact hsingle i

/-- Every total relation on finitely many bits is computed by a parity decision tree. -/
theorem exists_pdt_computesRel {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) :
    ∃ t : ParityDecisionTree ι R, PDTComputesRel t f ∧ t.depth ≤ Fintype.card ι := by
  classical
  obtain ⟨t, ht, hd⟩ := exists_dt_computesRel hf
  refine ⟨dtToPDT t, fun x => ?_, by simpa [dtToPDT] using hd⟩
  rw [pdtEval_dtToPDT]
  exact ht x

/-- Parity decision tree depth complexity `PDT(f)` of a relation `f`. -/
noncomputable def pdtDepth {ι R : Type*} [Fintype ι] (f : (ι → Bool) → R → Prop) : ℕ :=
  sInf {d : ℕ | ∃ t : ParityDecisionTree ι R, PDTComputesRel t f ∧ t.depth ≤ d}

/-- Parity decision tree size complexity `PDTsize(f)` (minimum leaf count) of `f`. -/
noncomputable def pdtSize {ι R : Type*} [Fintype ι] (f : (ι → Bool) → R → Prop) : ℕ :=
  sInf {s : ℕ | ∃ t : ParityDecisionTree ι R, PDTComputesRel t f ∧ t.leafCount ≤ s}

/-- Upper bound on `pdtDepth` from a witness tree. -/
theorem pdtDepth_le_depth {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    {t : ParityDecisionTree ι R} (ht : PDTComputesRel t f) : pdtDepth f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Upper bound on `pdtSize` from a witness tree. -/
theorem pdtSize_le_leafCount {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    {t : ParityDecisionTree ι R} (ht : PDTComputesRel t f) : pdtSize f ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Attainment of `pdtDepth` for a total relation. -/
theorem exists_pdt_depth_eq {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) :
    ∃ t : ParityDecisionTree ι R, PDTComputesRel t f ∧ t.depth = pdtDepth f := by
  obtain ⟨t₀, ht₀, _⟩ := exists_pdt_computesRel hf
  have hne : {d : ℕ | ∃ t : ParityDecisionTree ι R, PDTComputesRel t f ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, t₀, ht₀, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (pdtDepth_le_depth ht)⟩

/-- Attainment of `pdtSize` for a total relation. -/
theorem exists_pdt_size_eq {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) :
    ∃ t : ParityDecisionTree ι R, PDTComputesRel t f ∧ t.leafCount = pdtSize f := by
  obtain ⟨t₀, ht₀, _⟩ := exists_pdt_computesRel hf
  have hne :
      {s : ℕ | ∃ t : ParityDecisionTree ι R, PDTComputesRel t f ∧ t.leafCount ≤ s}.Nonempty :=
    ⟨t₀.leafCount, t₀, ht₀, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (pdtSize_le_leafCount ht)⟩

/-- Every parity decision tree has at least one leaf, so `1 ≤ pdtSize f` when `f` is total. -/
theorem one_le_pdtSize {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) : 1 ≤ pdtSize f := by
  obtain ⟨t, _, hs⟩ := exists_pdt_size_eq hf
  rw [← hs]
  exact t.leafCount_pos

/-! ### Subspace Decision Trees (`Section 2.1.1`) -/

/-- A subspace decision tree (`sDT`) over `𝔽₂^ι` with outputs in `R`: each internal node queries
membership in an affine subspace `A : AffineSubspace Bool (ι → Bool)`. -/
inductive SubspaceDecisionTree (ι R : Type*) where
  /-- Output `r`. -/
  | leaf (r : R)
  /-- Query whether `x ∈ A`, branching to `ifFalse` (`x ∉ A`) or `ifTrue` (`x ∈ A`). -/
  | node (A : AffineSubspace Bool (ι → Bool)) (ifFalse ifTrue : SubspaceDecisionTree ι R)

namespace SubspaceDecisionTree

variable {ι R : Type*}

/-- Evaluation of a subspace decision tree on input `x : ι → Bool`. -/
@[expose] noncomputable def eval : SubspaceDecisionTree ι R → (ι → Bool) → R
  | leaf r, _ => r
  | node A t₀ t₁, x => by
    classical
    exact if x ∈ A then t₁.eval x else t₀.eval x

/-- Structural depth of a subspace decision tree. -/
@[expose] def depth : SubspaceDecisionTree ι R → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- Number of structural leaves of a subspace decision tree. -/
@[expose] def leafCount : SubspaceDecisionTree ι R → ℕ
  | leaf _ => 1
  | node _ t₀ t₁ => t₀.leafCount + t₁.leafCount

@[simp] theorem eval_leaf (r : R) (x : ι → Bool) :
    (leaf r : SubspaceDecisionTree ι R).eval x = r :=
  rfl

theorem eval_node (A : AffineSubspace Bool (ι → Bool)) (t₀ t₁ : SubspaceDecisionTree ι R)
    (x : ι → Bool) [Decidable (x ∈ A)] :
    (node A t₀ t₁).eval x = if x ∈ A then t₁.eval x else t₀.eval x := by
  classical
  simp [eval]

@[simp] theorem depth_leaf (r : R) : (leaf r : SubspaceDecisionTree ι R).depth = 0 := rfl

@[simp] theorem depth_node (A : AffineSubspace Bool (ι → Bool))
    (t₀ t₁ : SubspaceDecisionTree ι R) :
    (node A t₀ t₁).depth = max t₀.depth t₁.depth + 1 := rfl

@[simp] theorem leafCount_leaf (r : R) :
    (leaf r : SubspaceDecisionTree ι R).leafCount = 1 := rfl

@[simp] theorem leafCount_node (A : AffineSubspace Bool (ι → Bool))
    (t₀ t₁ : SubspaceDecisionTree ι R) :
    (node A t₀ t₁).leafCount = t₀.leafCount + t₁.leafCount := rfl

/-- A subspace decision tree computes a relation `f` if `(x, t.eval x) ∈ f` for all `x`. -/
@[expose] def ComputesRel (t : SubspaceDecisionTree ι R) (f : (ι → Bool) → R → Prop) : Prop :=
  ∀ x : ι → Bool, f x (t.eval x)

end SubspaceDecisionTree

/-- Embedding a parity decision tree into a subspace decision tree: querying `⟨P, x⟩ = 1`
is querying membership in the affine hyperplane `{x | P ⬝ᵥ x = true}`. -/
def pdtToSDT {ι R : Type*} [Fintype ι] :
    ParityDecisionTree ι R → SubspaceDecisionTree ι R
  | .leaf r => .leaf r
  | .node P t₀ t₁ =>
    let H : AffineSubspace Bool (ι → Bool) :=
      { carrier := {x | P ⬝ᵥ x = true}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
          simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, dotProduct_add,
            dotProduct_sub, dotProduct_smul] at hp₁ hp₂ hp₃ ⊢
          rw [hp₁, hp₂, hp₃]
          cases c <;> decide }
    .node H (pdtToSDT t₀) (pdtToSDT t₁)

/-- `pdtToSDT` preserves evaluation. -/
theorem eval_pdtToSDT {ι R : Type*} [Fintype ι] (t : ParityDecisionTree ι R) (x : ι → Bool) :
    (pdtToSDT t).eval x = pdtEval t x := by
  induction t with
  | leaf r => rfl
  | node P t₀ t₁ ih₀ ih₁ =>
    classical
    simp only [pdtToSDT, SubspaceDecisionTree.eval_node, pdtEval_node]
    split_ifs with hmem
    · have hP : P ⬝ᵥ x = true := hmem
      simp [hP, ih₁]
    · have hP : P ⬝ᵥ x = false := Bool.eq_false_iff.mpr hmem
      simp [hP, ih₀]

/-- `pdtToSDT` preserves depth. -/
theorem depth_pdtToSDT {ι R : Type*} [Fintype ι] (t : ParityDecisionTree ι R) :
    (pdtToSDT t).depth = t.depth := by
  induction t with
  | leaf r => rfl
  | node P t₀ t₁ ih₀ ih₁ => simp [pdtToSDT, ih₀, ih₁]

/-- Subspace decision tree complexity `sDT(f)` of a relation `f`. -/
noncomputable def sdtDepth {ι R : Type*} (f : (ι → Bool) → R → Prop) : ℕ :=
  sInf {d : ℕ | ∃ t : SubspaceDecisionTree ι R, t.ComputesRel f ∧ t.depth ≤ d}

/-- Upper bound on `sdtDepth` from a witness subspace decision tree. -/
theorem sdtDepth_le_depth {ι R : Type*} {f : (ι → Bool) → R → Prop}
    {t : SubspaceDecisionTree ι R} (ht : t.ComputesRel f) : sdtDepth f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- `sDT(f) ≤ PDT(f)` for every relation `f`. -/
theorem sdtDepth_le_pdtDepth {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) : sdtDepth f ≤ pdtDepth f := by
  obtain ⟨t, ht, hd⟩ := exists_pdt_depth_eq hf
  rw [← hd, ← depth_pdtToSDT t]
  exact sdtDepth_le_depth fun x => by simpa [eval_pdtToSDT] using ht x

/-- Attainment of `sdtDepth` for a total relation. -/
theorem exists_sdt_depth_eq {ι R : Type*} [Finite ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) :
    ∃ t : SubspaceDecisionTree ι R, t.ComputesRel f ∧ t.depth = sdtDepth f := by
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := exists_pdt_computesRel hf
  have hne :
      {d : ℕ | ∃ t : SubspaceDecisionTree ι R, t.ComputesRel f ∧ t.depth ≤ d}.Nonempty :=
    ⟨(pdtToSDT t₀).depth, pdtToSDT t₀, fun x => by simpa [eval_pdtToSDT] using ht₀ x, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (sdtDepth_le_depth ht)⟩

/-! ### Non-Adaptive Decision Trees and Parity Decision Trees (`Section 2.7`) -/

/-- A non-adaptive decision tree queries a fixed finite set of coordinates `queries` and outputs
a value determined solely by their bits. -/
structure NonAdaptiveDT (ι R : Type*) where
  /-- The fixed set of queried coordinates. -/
  queries : Finset ι
  /-- The output map depending only on the queried coordinates. -/
  out : (queries → Bool) → R

/-- Evaluate a non-adaptive decision tree on `x : ι → Bool`. -/
@[expose] def NonAdaptiveDT.eval {ι R : Type*} (t : NonAdaptiveDT ι R) (x : ι → Bool) : R :=
  t.out (fun i => x i.1)

theorem NonAdaptiveDT.eval_def {ι R : Type*} (t : NonAdaptiveDT ι R) (x : ι → Bool) :
    t.eval x = t.out (fun i => x i.1) :=
  rfl

/-- Correctness of a non-adaptive decision tree for a relation `f`. -/
@[expose] def NonAdaptiveDT.ComputesRel {ι R : Type*} (t : NonAdaptiveDT ι R)
    (f : (ι → Bool) → R → Prop) : Prop :=
  ∀ x : ι → Bool, f x (t.eval x)

/-- Non-adaptive decision tree complexity `NADT(f)`. -/
noncomputable def nadtDepth {ι R : Type*} (f : (ι → Bool) → R → Prop) : ℕ :=
  sInf {d : ℕ | ∃ t : NonAdaptiveDT ι R, t.ComputesRel f ∧ t.queries.card ≤ d}

/-- Upper bound on `nadtDepth` from a witness non-adaptive decision tree. -/
theorem nadtDepth_le_card {ι R : Type*} {f : (ι → Bool) → R → Prop}
    {t : NonAdaptiveDT ι R} (ht : t.ComputesRel f) : nadtDepth f ≤ t.queries.card :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Attainment of `nadtDepth` for a total relation. -/
theorem exists_nadt_depth_eq {ι R : Type*} [Finite ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) :
    ∃ t : NonAdaptiveDT ι R, t.ComputesRel f ∧ t.queries.card = nadtDepth f := by
  classical
  have := Fintype.ofFinite ι
  let t₀ : NonAdaptiveDT ι R :=
    { queries := Finset.univ
      out := fun v => (hf (fun i => v ⟨i, Finset.mem_univ i⟩)).choose }
  have ht₀ : t₀.ComputesRel f := fun x => (hf x).choose_spec
  have hne : {d : ℕ | ∃ t : NonAdaptiveDT ι R, t.ComputesRel f ∧ t.queries.card ≤ d}.Nonempty :=
    ⟨t₀.queries.card, t₀, ht₀, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (nadtDepth_le_card ht)⟩

/-- A non-adaptive parity decision tree queries a fixed finite set of parity vectors `queries`
and outputs a value determined solely by their answers. -/
structure NonAdaptivePDT (ι R : Type*) where
  /-- The fixed set of queried parity vectors. -/
  queries : Finset (ι → Bool)
  /-- The output map depending only on the parity answers. -/
  out : (queries → Bool) → R

/-- Evaluate a non-adaptive parity decision tree on `x : ι → Bool`. -/
@[expose] def NonAdaptivePDT.eval {ι R : Type*} [Fintype ι] (t : NonAdaptivePDT ι R)
    (x : ι → Bool) : R :=
  t.out (fun P => P.1 ⬝ᵥ x)

theorem NonAdaptivePDT.eval_def {ι R : Type*} [Fintype ι] (t : NonAdaptivePDT ι R)
    (x : ι → Bool) : t.eval x = t.out (fun P => P.1 ⬝ᵥ x) :=
  rfl

/-- Correctness of a non-adaptive parity decision tree for a relation `f`. -/
@[expose] def NonAdaptivePDT.ComputesRel {ι R : Type*} [Fintype ι] (t : NonAdaptivePDT ι R)
    (f : (ι → Bool) → R → Prop) : Prop :=
  ∀ x : ι → Bool, f x (t.eval x)

/-- Non-adaptive parity decision tree complexity `NAPDT(f)`. -/
noncomputable def napdtDepth {ι R : Type*} [Fintype ι] (f : (ι → Bool) → R → Prop) : ℕ :=
  sInf {d : ℕ | ∃ t : NonAdaptivePDT ι R, t.ComputesRel f ∧ t.queries.card ≤ d}

/-- Upper bound on `napdtDepth` from a witness non-adaptive parity decision tree. -/
theorem napdtDepth_le_card {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    {t : NonAdaptivePDT ι R} (ht : t.ComputesRel f) : napdtDepth f ≤ t.queries.card :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Every total relation on finitely many bits has a non-adaptive decision tree querying all
variables. -/
theorem exists_nadt_computesRel {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) :
    ∃ t : NonAdaptiveDT ι R, t.ComputesRel f ∧ t.queries.card ≤ Fintype.card ι := by
  classical
  refine ⟨⟨Finset.univ, fun v => (hf (fun i => v ⟨i, Finset.mem_univ i⟩)).choose⟩, ?_, ?_⟩
  · intro x
    exact (hf x).choose_spec
  · simp

/-- Attainment of `napdtDepth` for a total relation. -/
theorem exists_napdt_depth_eq {ι R : Type*} [Fintype ι] {f : (ι → Bool) → R → Prop}
    (hf : ∀ x, ∃ r, f x r) :
    ∃ t : NonAdaptivePDT ι R, t.ComputesRel f ∧ t.queries.card = napdtDepth f := by
  classical
  obtain ⟨t₀, ht₀, _⟩ := exists_nadt_computesRel hf
  let toPDT : NonAdaptivePDT ι R :=
    { queries := t₀.queries.image (fun i j => decide (j = i))
      out := fun ans => t₀.out fun i =>
        ans ⟨(fun j => decide (j = i.1)), Finset.mem_image_of_mem _ i.2⟩ }
  have ht₀' : toPDT.ComputesRel f := by
    intro x
    have hsingle (i : ι) : (fun j => decide (j = i)) ⬝ᵥ x = x i := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp [Bool.mul_eq_and]
      · intro j _ hj
        simp [hj, Bool.mul_eq_and, Bool.zero_eq_false]
      · simp
    have hev : toPDT.eval x = t₀.eval x := by
      simp only [NonAdaptivePDT.eval, NonAdaptiveDT.eval, toPDT]
      congr 1
      ext i
      exact hsingle i.1
    rw [hev]
    exact ht₀ x
  have hne : {d : ℕ | ∃ t : NonAdaptivePDT ι R, t.ComputesRel f ∧ t.queries.card ≤ d}.Nonempty :=
    ⟨toPDT.queries.card, toPDT, ht₀', le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (napdtDepth_le_card ht)⟩

/-! ### Composed Relations (`Section 2.1.2`) and Gadgets (`Definitions 5 and 6`) -/

/-- The composed relation `f ∘ g` on `ι × κ → Bool` where block `i` is fed to `g`. -/
@[expose] def composeRel {ι κ R : Type*} (f : (ι → Bool) → R → Prop)
    (g : (κ → Bool) → Bool) : (ι × κ → Bool) → R → Prop :=
  fun y r => f (fun i => g (fun j => y (i, j))) r

theorem composeRel_iff {ι κ R : Type*} (f : (ι → Bool) → R → Prop)
    (g : (κ → Bool) → Bool) (y : ι × κ → Bool) (r : R) :
    composeRel f g y r ↔ f (fun i => g (fun j => y (i, j))) r :=
  Iff.rfl

/-- The composed relation `f ∘ g` on `BitString (n * m)` (`Section 2.1.2`). -/
@[expose] def composeRelFin {n m : ℕ} {R : Type*} (f : BitString n → R → Prop)
    (g : BitString m → Bool) : BitString (n * m) → R → Prop :=
  fun y r => f (fun i => g (BitString.block y i)) r

/-- Equivalence between `composeRel` on `Fin n × Fin m → Bool` and `composeRelFin` on
`BitString (n * m)`. -/
theorem composeRelFin_iff {n m : ℕ} {R : Type*} (f : BitString n → R → Prop)
    (g : BitString m → Bool) (y : BitString (n * m)) (r : R) :
    composeRelFin f g y r ↔ composeRel f g (fun p => y (finProdFinEquiv p)) r :=
  Iff.rfl

/-- Converting a parity decision tree over `Fin (n * m)` to one over `Fin n × Fin m`. -/
def pdtFinToProd {n m : ℕ} {R : Type*} (t : ParityDecisionTree (Fin (n * m)) R) :
    ParityDecisionTree (Fin n × Fin m) R :=
  t.mapQueries (fun P k => P (finProdFinEquiv k))

/-- `pdtFinToProd` preserves evaluation when composed with `finProdFinEquiv`. -/
theorem pdtEval_pdtFinToProd {n m : ℕ} {R : Type*}
    (t : ParityDecisionTree (Fin (n * m)) R) (y : BitString (n * m)) :
    pdtEval (pdtFinToProd t) (fun p => y (finProdFinEquiv p)) = pdtEval t y := by
  simp only [pdtEval, pdtFinToProd, DecisionTree.eval_mapQueries]
  congr 1
  ext P
  change (fun k => P (finProdFinEquiv k)) ⬝ᵥ (fun p => y (finProdFinEquiv p)) = P ⬝ᵥ y
  simp only [dotProduct]
  exact Equiv.sum_comp finProdFinEquiv fun x => P x * y x

/-- The Indexing gadget `IND_m : {0,1}^m × {0,1}^{2^m} → {0,1}` (`Definition 5`). -/
@[expose] def indGadget (m : ℕ) : (Fin m ⊕ Fin (2 ^ m) → Bool) → Bool :=
  fun v => v (Sum.inr (BitString.equivFin m (fun i => v (Sum.inl i))))

theorem indGadget_apply (m : ℕ) (v : Fin m ⊕ Fin (2 ^ m) → Bool) :
    indGadget m v = v (Sum.inr (BitString.equivFin m (fun i => v (Sum.inl i)))) :=
  rfl

/-- The Inner Product Modulo 2 gadget `IP_m : {0,1}^{2m} → {0,1}` (`Definition 6`). -/
@[expose] def ipGadget (m : ℕ) : (Fin m ⊕ Fin m → Bool) → Bool :=
  fun v => (fun i => v (Sum.inl i)) ⬝ᵥ (fun i => v (Sum.inr i))

theorem ipGadget_apply (m : ℕ) (v : Fin m ⊕ Fin m → Bool) :
    ipGadget m v = (fun i => v (Sum.inl i)) ⬝ᵥ (fun i => v (Sum.inr i)) :=
  rfl

/-- The Majority gadget `MAJ_m : {0,1}^m → {0,1}` (`Section 1`). -/
@[expose] def majGadget (m : ℕ) : BitString m → Bool :=
  Cslib.majority m

theorem majGadget_apply (m : ℕ) (x : BitString m) : majGadget m x = Cslib.majority m x :=
  rfl

end Papers.lipics_itcs_2023_33
