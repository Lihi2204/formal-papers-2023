module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Gustavson and Sarah Rosen,
   "A Reduction Algorithm for Volterra Integral Equations", arXiv:2301.08308 (v1),
   https://arxiv.org/abs/2301.08308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2301_08308.IntegralEquation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Chain Evaluation and Arbitrary-Length Iterated Wye Reduction (Theorem 5)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of chain
evaluation and the arbitrary-length iterated wye reduction identity (Theorem 5, Eq.
`\label{eq:iteratedlemma}`) from Gustavson and Rosen, *"A Reduction
Algorithm for Volterra Integral Equations"* (`arXiv:2301.08308v1`, Section 5):

1. **Chain evaluation**: `iteratedOpWrap`, `iteratedOpSeq`, `DecoratedTree.evalWith_chainOfList`,
   and `DecoratedTree.evalWith_chainOfList_ofFn`.
2. **Iterated wye trees and operator-linear forests**: `iteratedWyeTreeOfSteps`, `iteratedWyeTree`,
   `iteratedWyeFirstChain`, `iteratedWyeMidChain`, `iteratedWyeLastChain`, `iteratedWyeForestRHS`,
   branchlessness (`isBranchless_of_mem_iteratedWyeForestRHS`), edge-count invariance
   (`edgeCount_iteratedWyeTree`, `edgeCount_of_mem_iteratedWyeForestRHS`), and forest cardinality
   (`card_iteratedWyeForestRHS`).
3. **Theorem 5 and intended-domain witness**:
   `evalWith_iteratedWyeTree_eq`, `eval_iteratedWyeTree_eq`, `iteratedWye_operator_eq`,
   `forestEquivalent_iteratedWyeTree`, and the unconditional non-degenerate witness
   `theorem5_iteratedWye_witness`.
-/

public section

namespace Papers.arxiv_2301_08308

open DecoratedTree (chainOfList)

/-! ### 1. Chain Evaluation -/

section ChainEval

section
variable {R A Ω : Type*} [CommSemiring R] [Semiring A] [Module R A]

/-- Wrap `u : A` by a list of `(ω, x)` integral steps from outside in:
`[(ω₁, x₁), ..., (ω_k, x_k)]` maps `u` to `P ω₁ (x₁ * P ω₂ (... * P ω_k (x_k * u)))`. -/
def iteratedOpWrap (P : Ω → A →ₗ[R] A) : List (Ω × A) → A → A
  | [], u => u
  | (ω, x) :: rest, u => P ω (x * iteratedOpWrap P rest u)

@[simp, grind =] theorem iteratedOpWrap_nil (P : Ω → A →ₗ[R] A) (u : A) :
    iteratedOpWrap P [] u = u := by rfl

@[simp, grind =] theorem iteratedOpWrap_cons (P : Ω → A →ₗ[R] A) (ω : Ω) (x : A)
    (rest : List (Ω × A)) (u : A) :
    iteratedOpWrap P ((ω, x) :: rest) u = P ω (x * iteratedOpWrap P rest u) := by rfl

@[simp, grind =] theorem iteratedOpWrap_append (P : Ω → A →ₗ[R] A) (l₁ l₂ : List (Ω × A))
    (u : A) : iteratedOpWrap P (l₁ ++ l₂) u = iteratedOpWrap P l₁ (iteratedOpWrap P l₂ u) := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨ω, x⟩; simp only [List.cons_append, iteratedOpWrap_cons, ih]

/-- Evaluate a non-empty sequence of `(β i, g i)` steps into an iterated operator expression
`P (β 0) (g 0 * P (β 1) (... * P (β (m - 1)) (g (m - 1))))`. -/
def iteratedOpSeq (P : Ω → A →ₗ[R] A) {m : ℕ} (_hm : 1 ≤ m) (β : Fin m → Ω) (g : Fin m → A) :
    A :=
  iteratedOpWrap P (List.ofFn fun i : Fin m ↦ (β i, g i)) 1

/-- Definitional equation for `iteratedOpSeq`. -/
theorem iteratedOpSeq_def (P : Ω → A →ₗ[R] A) {m : ℕ} (hm : 1 ≤ m) (β : Fin m → Ω)
    (g : Fin m → A) :
    iteratedOpSeq P hm β g = iteratedOpWrap P (List.ofFn fun i : Fin m ↦ (β i, g i)) 1 := by rfl

@[simp, grind =] theorem iteratedOpSeq_one (P : Ω → A →ₗ[R] A) (β : Fin 1 → Ω) (g : Fin 1 → A) :
    iteratedOpSeq P (le_refl 1) β g = P (β 0) (g 0) := by
  simp only [iteratedOpSeq_def, List.ofFn_succ, Fin.isValue, List.ofFn_zero, iteratedOpWrap_cons,
    iteratedOpWrap_nil, mul_one]

/-- Inductive recurrence unfolding the first operator step of `iteratedOpSeq`. -/
theorem iteratedOpSeq_succ (P : Ω → A →ₗ[R] A) {m : ℕ} (hm : 1 ≤ m) (β : Fin (m + 1) → Ω)
    (g : Fin (m + 1) → A) :
    iteratedOpSeq P (Nat.le_add_left 1 m) β g =
      P (β 0) (g 0 * iteratedOpSeq P hm (fun j ↦ β j.succ) (fun j ↦ g j.succ)) := by
  simp only [iteratedOpSeq_def, List.ofFn_succ, iteratedOpWrap_cons]

end

/-- Evaluate any chain tree `DecoratedTree.chainOfList b steps` in terms of `iteratedOpWrap`. -/
@[simp, grind =] theorem DecoratedTree.evalWith_chainOfList {R A B Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] [CommRing B]
    (φ : B →+* A) (P : Ω → A →ₗ[R] A) (b : B) (steps : List (Ω × B)) :
    (chainOfList b steps).evalWith φ P =
      φ b * iteratedOpWrap P (steps.map fun x ↦ (x.1, φ x.2)) 1 := by
  induction steps generalizing b with
  | nil => simp only [DecoratedTree.chainOfList_nil, DecoratedTree.evalWith_node, List.map_nil,
      List.prod_nil, mul_one, iteratedOpWrap_nil]
  | cons step rest ih =>
    rcases step with ⟨ω, c⟩
    simp only [DecoratedTree.chainOfList_cons, DecoratedTree.evalWith_node, List.map_cons,
      List.prod_cons, List.map_nil, List.prod_nil, mul_one, iteratedOpWrap_cons, ih c]

/-- Evaluate a non-empty `Fin m`-indexed chain tree in terms of `iteratedOpSeq`. -/
theorem DecoratedTree.evalWith_chainOfList_ofFn {R A B Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] [CommRing B]
    (φ : B →+* A) (P : Ω → A →ₗ[R] A) (b : B) {m : ℕ} (hm : 1 ≤ m)
    (β : Fin m → Ω) (g : Fin m → B) :
    (chainOfList b (List.ofFn fun i : Fin m ↦ (β i, g i))).evalWith φ P =
      φ b * iteratedOpSeq P hm β (fun i ↦ φ (g i)) := by
  rw [DecoratedTree.evalWith_chainOfList, iteratedOpSeq_def, List.map_ofFn]; rfl

end ChainEval

/-! ### 2. Iterated Wye Trees and Output Forests -/

section IteratedWyeDefs

/-- List-parameterized wye tree with root `a`, leaf branch `(α, f)`, and non-empty chain branch
`(β₀, g₀) :: rest`. -/
def iteratedWyeTreeOfSteps {B Ω : Type*} (a f : B) (α β₀ : Ω) (g₀ : B)
    (rest : List (Ω × B)) : DecoratedTree B Ω :=
  .node a [(α, .single f), (β₀, chainOfList g₀ rest)]

/-- Definitional equation for `iteratedWyeTreeOfSteps`. -/
theorem iteratedWyeTreeOfSteps_def {B Ω : Type*} (a f : B) (α β₀ : Ω) (g₀ : B)
    (rest : List (Ω × B)) :
    iteratedWyeTreeOfSteps a f α β₀ g₀ rest =
      .node a [(α, .single f), (β₀, chainOfList g₀ rest)] := by rfl

/-- The iterated wye decorated tree with root `a`, leaf branch `(α, f)`, and `m`-edge chain
branch `(β₀, g₀), ..., (β_{m-1}, g_{m-1})`. -/
def iteratedWyeTree {B Ω : Type*} (m : ℕ) (hm : 1 ≤ m) (a f : B) (g : Fin m → B)
    (α : Ω) (β : Fin m → Ω) : DecoratedTree B Ω :=
  iteratedWyeTreeOfSteps a f α (β ⟨0, hm⟩) (g ⟨0, hm⟩)
    (List.ofFn fun j : Fin (m - 1) ↦ (β ⟨j.1 + 1, by omega⟩, g ⟨j.1 + 1, by omega⟩))

/-- Definitional equation for `iteratedWyeTree`. -/
theorem iteratedWyeTree_def {B Ω : Type*} (m : ℕ) (hm : 1 ≤ m) (a f : B) (g : Fin m → B)
    (α : Ω) (β : Fin m → Ω) :
    iteratedWyeTree m hm a f g α β =
      .node a [(α, .single f), (β ⟨0, hm⟩, chainOfList (g ⟨0, hm⟩)
        (List.ofFn fun j : Fin (m - 1) ↦ (β ⟨j.1 + 1, by omega⟩, g ⟨j.1 + 1, by omega⟩)))] := by
  rfl

@[simp, grind =] theorem edgeCount_iteratedWyeTree {B Ω : Type*} (m : ℕ) (hm : 1 ≤ m) (a f : B)
    (g : Fin m → B) (α : Ω) (β : Fin m → Ω) :
    (iteratedWyeTree m hm a f g α β).edgeCount = m + 1 := by
  simp only [iteratedWyeTree_def, DecoratedTree.edgeCount_node, List.map_cons, List.sum_cons,
    DecoratedTree.edgeCount_single, add_zero, DecoratedTree.edgeCount_chainOfList,
    List.length_ofFn, List.map_nil, List.sum_nil]
  omega

@[simp, grind =] theorem evalWith_iteratedWyeTree {R A B Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] [CommRing B]
    (φ : B →+* A) (P : Ω → A →ₗ[R] A) {m : ℕ} (hm : 1 ≤ m) (a f : B) (g : Fin m → B)
    (α : Ω) (β : Fin m → Ω) :
    (iteratedWyeTree m hm a f g α β).evalWith φ P =
      φ a * (P α (φ f) * iteratedOpSeq P hm β (fun i ↦ φ (g i))) := by
  have hofFn : (β ⟨0, hm⟩, φ (g ⟨0, hm⟩)) ::
        (List.ofFn fun j : Fin (m - 1) ↦
          (β ⟨j.1 + 1, by omega⟩, φ (g ⟨j.1 + 1, by omega⟩))) =
      List.ofFn fun i : Fin m ↦ (β i, φ (g i)) := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    cases i <;> simp
  simp only [iteratedWyeTree_def, DecoratedTree.evalWith_node, List.map_cons, List.prod_cons,
    DecoratedTree.single_def, List.map_nil, List.prod_nil, mul_one,
    DecoratedTree.evalWith_chainOfList, List.map_ofFn, iteratedOpSeq_def]
  congr 2
  change iteratedOpWrap P ((β ⟨0, hm⟩, φ (g ⟨0, hm⟩)) ::
      List.ofFn fun j : Fin (m - 1) ↦ (β ⟨j.1 + 1, by omega⟩, φ (g ⟨j.1 + 1, by omega⟩))) 1 =
    iteratedOpWrap P (List.ofFn fun i : Fin m ↦ (β i, φ (g i))) 1
  rw [hofFn]

/-- At chain length `m = 1`, `iteratedWyeTree` reduces to `wyeTree`. -/
theorem iteratedWyeTree_one {B Ω : Type*} (a f : B) (g : Fin 1 → B) (α : Ω) (β : Fin 1 → Ω) :
    iteratedWyeTree 1 (le_refl 1) a f g α β = wyeTree a f (g 0) α (β 0) := by
  simp only [iteratedWyeTree_def, Nat.sub_self, List.ofFn_zero, DecoratedTree.chainOfList_nil,
    wyeTree_def, DecoratedTree.single_def]; rfl

section
variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- First chain tree on the right-hand side of the iterated wye identity. -/
def iteratedWyeFirstChain (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B) (g : Fin m → B)
    (α : Ω) (β : Fin m → Ω) : DecoratedTree B Ω :=
  chainOfList ((↑(τ (β ⟨0, hm⟩)) : A) • a)
    ((α, (↑(τ (β ⟨0, hm⟩))⁻¹ : A) • f) :: List.ofFn fun j : Fin m ↦ (β j, g j))

/-- Definitional equation for `iteratedWyeFirstChain`. -/
theorem iteratedWyeFirstChain_def (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B)
    (g : Fin m → B) (α : Ω) (β : Fin m → Ω) :
    iteratedWyeFirstChain τ m hm a f g α β =
      chainOfList ((↑(τ (β ⟨0, hm⟩)) : A) • a)
        ((α, (↑(τ (β ⟨0, hm⟩))⁻¹ : A) • f) :: List.ofFn fun j : Fin m ↦ (β j, g j)) := by rfl

/-- Middle chain tree at index `i : Fin (m - 1)` on the right-hand side of the iterated wye
identity. -/
def iteratedWyeMidChain (τ : Ω → Aˣ) (m : ℕ) (a f : B) (g : Fin m → B) (α : Ω) (β : Fin m → Ω)
    (i : Fin (m - 1)) : DecoratedTree B Ω :=
  chainOfList ((↑(τ α) : A) • a)
    ((List.ofFn fun j : Fin i.1 ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩)) ++
      [(β ⟨i.1, by omega⟩,
          ((↑(τ α)⁻¹ : A) * (↑(τ (β ⟨i.1 + 1, by omega⟩)) : A)) • g ⟨i.1, by omega⟩),
       (α, (↑(τ (β ⟨i.1 + 1, by omega⟩))⁻¹ : A) • f)] ++
      (List.ofFn fun j : Fin (m - 1 - i.1) ↦
        (β ⟨i.1 + 1 + j.1, by omega⟩, g ⟨i.1 + 1 + j.1, by omega⟩)))

/-- Definitional equation for `iteratedWyeMidChain`. -/
theorem iteratedWyeMidChain_def (τ : Ω → Aˣ) (m : ℕ) (a f : B) (g : Fin m → B)
    (α : Ω) (β : Fin m → Ω) (i : Fin (m - 1)) :
    iteratedWyeMidChain τ m a f g α β i =
      chainOfList ((↑(τ α) : A) • a)
        ((List.ofFn fun j : Fin i.1 ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩)) ++
          [(β ⟨i.1, by omega⟩,
              ((↑(τ α)⁻¹ : A) * (↑(τ (β ⟨i.1 + 1, by omega⟩)) : A)) • g ⟨i.1, by omega⟩),
           (α, (↑(τ (β ⟨i.1 + 1, by omega⟩))⁻¹ : A) • f)] ++
          (List.ofFn fun j : Fin (m - 1 - i.1) ↦
            (β ⟨i.1 + 1 + j.1, by omega⟩, g ⟨i.1 + 1 + j.1, by omega⟩))) := by rfl

/-- Last chain tree on the right-hand side of the iterated wye identity. -/
def iteratedWyeLastChain (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B) (g : Fin m → B)
    (α : Ω) (β : Fin m → Ω) : DecoratedTree B Ω :=
  chainOfList ((↑(τ α) : A) • a)
    ((List.ofFn fun j : Fin (m - 1) ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩)) ++
      [(β ⟨m - 1, by omega⟩, (↑(τ α)⁻¹ : A) • g ⟨m - 1, by omega⟩), (α, f)])

/-- Definitional equation for `iteratedWyeLastChain`. -/
theorem iteratedWyeLastChain_def (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B)
    (g : Fin m → B) (α : Ω) (β : Fin m → Ω) :
    iteratedWyeLastChain τ m hm a f g α β =
      chainOfList ((↑(τ α) : A) • a)
        ((List.ofFn fun j : Fin (m - 1) ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩)) ++
          [(β ⟨m - 1, by omega⟩, (↑(τ α)⁻¹ : A) • g ⟨m - 1, by omega⟩), (α, f)]) := by rfl

/-- The `(m + 1)`-chain operator-linear forest on the right-hand side of the iterated wye
identity. -/
def iteratedWyeForestRHS (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B) (g : Fin m → B)
    (α : Ω) (β : Fin m → Ω) : DecoratedForest B Ω :=
  Multiset.ofList (iteratedWyeFirstChain τ m hm a f g α β ::
    (List.ofFn (iteratedWyeMidChain τ m a f g α β) ++ [iteratedWyeLastChain τ m hm a f g α β]))

/-- Definitional equation for `iteratedWyeForestRHS`. -/
theorem iteratedWyeForestRHS_def (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B) (g : Fin m → B)
    (α : Ω) (β : Fin m → Ω) :
    iteratedWyeForestRHS τ m hm a f g α β =
      Multiset.ofList (iteratedWyeFirstChain τ m hm a f g α β ::
        (List.ofFn (iteratedWyeMidChain τ m a f g α β) ++
          [iteratedWyeLastChain τ m hm a f g α β])) := by rfl

/-- At chain length `m = 1`, `iteratedWyeForestRHS` reduces to `wyeForestRHS`. -/
theorem iteratedWyeForestRHS_one (τ : Ω → Aˣ) (a f : B) (g : Fin 1 → B) (α : Ω)
    (β : Fin 1 → Ω) :
    iteratedWyeForestRHS τ 1 (le_refl 1) a f g α β = wyeForestRHS τ a f (g 0) α (β 0) := by
  simp only [iteratedWyeForestRHS_def, iteratedWyeFirstChain_def, iteratedWyeLastChain_def,
    Nat.sub_self, List.ofFn_zero, List.nil_append, List.ofFn_succ, Fin.isValue,
    wyeForestRHS_def]; rfl

/-- Every tree in `iteratedWyeForestRHS` is branchless. -/
theorem isBranchless_of_mem_iteratedWyeForestRHS (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B)
    (g : Fin m → B) (α : Ω) (β : Fin m → Ω) {T : DecoratedTree B Ω}
    (hT : T ∈ iteratedWyeForestRHS τ m hm a f g α β) : T.IsBranchless := by
  rw [iteratedWyeForestRHS_def, Multiset.mem_coe, List.mem_cons, List.mem_append,
    List.mem_ofFn, List.mem_singleton] at hT
  rcases hT with rfl | ⟨_, rfl⟩ | rfl
  · rw [iteratedWyeFirstChain_def]; exact DecoratedTree.isBranchless_chainOfList _ _
  · rw [iteratedWyeMidChain_def]; exact DecoratedTree.isBranchless_chainOfList _ _
  · rw [iteratedWyeLastChain_def]; exact DecoratedTree.isBranchless_chainOfList _ _

/-- Every tree in `iteratedWyeForestRHS` has exactly `m + 1` edges, matching `iteratedWyeTree`. -/
theorem edgeCount_of_mem_iteratedWyeForestRHS (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B)
    (g : Fin m → B) (α : Ω) (β : Fin m → Ω) {T : DecoratedTree B Ω}
    (hT : T ∈ iteratedWyeForestRHS τ m hm a f g α β) : T.edgeCount = m + 1 := by
  rw [iteratedWyeForestRHS_def, Multiset.mem_coe, List.mem_cons, List.mem_append,
    List.mem_ofFn, List.mem_singleton] at hT
  rcases hT with rfl | ⟨_, rfl⟩ | rfl
  · simp only [iteratedWyeFirstChain_def, DecoratedTree.edgeCount_chainOfList, List.length_cons,
      List.length_ofFn]
  · simp only [iteratedWyeMidChain_def, DecoratedTree.edgeCount_chainOfList, List.length_append,
      List.length_ofFn, List.length_cons, List.length_nil]; omega
  · simp only [iteratedWyeLastChain_def, DecoratedTree.edgeCount_chainOfList, List.length_append,
      List.length_ofFn, List.length_cons, List.length_nil]; omega

/-- The right-hand side forest `iteratedWyeForestRHS` consists of exactly `m + 1` trees. -/
theorem card_iteratedWyeForestRHS (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B) (g : Fin m → B)
    (α : Ω) (β : Fin m → Ω) :
    Multiset.card (iteratedWyeForestRHS τ m hm a f g α β) = m + 1 := by
  rw [iteratedWyeForestRHS_def, Multiset.coe_card, List.length_cons, List.length_append,
    List.length_ofFn, List.length_singleton]; omega

end

end IteratedWyeDefs

/-! ### 3. Theorem 5: Arbitrary-Length Iterated Wye Reduction -/

section IteratedWyeProof

private def iteratedWyeTailList {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]
    (τ : Ω → Aˣ) (a f : B) (α : Ω) :
    List (Ω × B) → Ω → B → List (Ω × B) → List (DecoratedTree B Ω)
  | pre, β₀, g₀, [] =>
    [chainOfList ((↑(τ α) : A) • a) (pre ++ [(β₀, (↑(τ α)⁻¹ : A) • g₀), (α, f)])]
  | pre, β₀, g₀, (β₁, g₁) :: tail =>
    chainOfList ((↑(τ α) : A) • a)
        (pre ++ [(β₀, ((↑(τ α)⁻¹ : A) * (↑(τ β₁) : A)) • g₀),
          (α, (↑(τ β₁)⁻¹ : A) • f), (β₁, g₁)] ++ tail) ::
      iteratedWyeTailList τ a f α (pre ++ [(β₀, g₀)]) β₁ g₁ tail

private lemma map_prepend_iteratedWyeTailList {A B Ω : Type*}
    [CommSemiring A] [Semiring B] [Algebra A B]
    (τ : Ω → Aˣ) (a f : B) (α β₀ : Ω) (g₀ : B) (pre : List (Ω × B))
    (β₁ : Ω) (g₁ : B) (tail : List (Ω × B)) :
    (iteratedWyeTailList τ ((↑(τ α)⁻¹ : A) • g₀) f α pre β₁ g₁ tail).map
        (fun T ↦ DecoratedTree.node ((↑(τ α) : A) • a) [(β₀, T)]) =
      iteratedWyeTailList τ a f α ((β₀, g₀) :: pre) β₁ g₁ tail := by
  induction tail generalizing pre β₁ g₁ with
  | nil =>
    simp only [iteratedWyeTailList, List.map_cons, List.map_nil, ← mul_smul, Units.mul_inv,
      one_smul, DecoratedTree.chainOfList_cons, List.cons_append]
  | cons p rest ih =>
    rcases p with ⟨β₂, g₂⟩
    simp only [iteratedWyeTailList, List.map_cons, ← mul_smul, Units.mul_inv, one_smul,
      DecoratedTree.chainOfList_cons, List.cons_append]
    exact congrArg _ (ih (pre ++ [(β₁, g₁)]) β₂ g₂)

private lemma mul_list_sum_map {M α : Type*} [NonUnitalNonAssocSemiring M]
    (c : M) (l : List α) (f : α → M) :
    c * (l.map f).sum = (l.map fun x ↦ c * f x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma evalWith_iteratedWyeTreeOfSteps_eq {R A B Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] [CommRing B] [Algebra A B]
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f : B) (α β₀ : Ω) (g₀ : B) (rest : List (Ω × B)) :
    (iteratedWyeTreeOfSteps a f α β₀ g₀ rest).evalWith φ.toRingHom P =
      (chainOfList ((↑(τ β₀) : A) • a)
          ((α, (↑(τ β₀)⁻¹ : A) • f) :: (β₀, g₀) :: rest)).evalWith φ.toRingHom P +
        ((iteratedWyeTailList τ a f α [] β₀ g₀ rest).map
          (DecoratedTree.evalWith φ.toRingHom P)).sum := by
  induction rest generalizing a β₀ g₀ with
  | nil =>
    have hwye := evalWith_wyeTree_eq hM φ a f g₀ α β₀
    simpa only [iteratedWyeTreeOfSteps_def, wyeTree_def, DecoratedTree.chainOfList_nil,
      DecoratedTree.single_def, wyeForestRHS_def, Multiset.insert_eq_cons,
      DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton, iteratedWyeTailList,
      List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      using hwye
  | cons p tail ih =>
    rcases p with ⟨β₁, g₁⟩
    have hstep := evalWith_node_eq_add_rewriteBranchPair hM φ a α (.single f) β₀
      (chainOfList g₀ ((β₁, g₁) :: tail)) []
    have hleft :
        rewriteBranchPairLeft τ a α (.single f) β₀ (chainOfList g₀ ((β₁, g₁) :: tail)) [] =
          chainOfList ((↑(τ β₀) : A) • a)
            ((α, (↑(τ β₀)⁻¹ : A) • f) :: (β₀, g₀) :: (β₁, g₁) :: tail) := by
      simp only [rewriteBranchPairLeft_def, DecoratedTree.label_single,
        DecoratedTree.branches_single, List.nil_append, DecoratedTree.chainOfList_cons]
    have hright :
        rewriteBranchPairRight τ a α (.single f) β₀ (chainOfList g₀ ((β₁, g₁) :: tail)) [] =
          .node ((↑(τ α) : A) • a)
            [(β₀, iteratedWyeTreeOfSteps ((↑(τ α)⁻¹ : A) • g₀) f α β₁ g₁ tail)] := by
      simp only [rewriteBranchPairRight_def, DecoratedTree.chainOfList_cons,
        DecoratedTree.label_node, DecoratedTree.branches_node, List.cons_append,
        List.nil_append, iteratedWyeTreeOfSteps_def]
    rw [iteratedWyeTreeOfSteps_def, hstep, hleft, hright, DecoratedTree.evalWith_node,
      List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one,
      ih ((↑(τ α)⁻¹ : A) • g₀) β₁ g₁, map_add, mul_add]
    have hmidHead :
        φ.toRingHom ((↑(τ α) : A) • a) *
            P β₀ ((chainOfList ((↑(τ β₁) : A) • ((↑(τ α)⁻¹ : A) • g₀))
              ((α, (↑(τ β₁)⁻¹ : A) • f) :: (β₁, g₁) :: tail)).evalWith φ.toRingHom P) =
          (chainOfList ((↑(τ α) : A) • a)
            ([(β₀, ((↑(τ α)⁻¹ : A) * (↑(τ β₁) : A)) • g₀),
              (α, (↑(τ β₁)⁻¹ : A) • f), (β₁, g₁)] ++ tail)).evalWith φ.toRingHom P := by
      simp only [DecoratedTree.chainOfList_cons, DecoratedTree.evalWith_node, List.map_cons,
        List.prod_cons, List.map_nil, List.prod_nil, mul_one, ← mul_smul,
        mul_comm (↑(τ β₁) : A) (↑(τ α)⁻¹ : A), List.cons_append, List.nil_append]
    have hmidTail :
        φ.toRingHom ((↑(τ α) : A) • a) *
            P β₀ ((iteratedWyeTailList τ ((↑(τ α)⁻¹ : A) • g₀) f α [] β₁ g₁ tail).map
              (DecoratedTree.evalWith φ.toRingHom P)).sum =
          ((iteratedWyeTailList τ a f α [(β₀, g₀)] β₁ g₁ tail).map
            (DecoratedTree.evalWith φ.toRingHom P)).sum := by
      rw [map_list_sum, mul_list_sum_map, ← map_prepend_iteratedWyeTailList τ a f α β₀ g₀ []]
      simp only [List.map_map, Function.comp_def, DecoratedTree.evalWith_node, List.map_cons,
        List.prod_cons, List.map_nil, List.prod_nil, mul_one]
    rw [hmidHead, hmidTail]
    simp only [iteratedWyeTailList, List.nil_append, List.map_cons, List.sum_cons]

private lemma list_ofFn_shift {α : Type*} {m : ℕ} (F : Fin m → α) (k d d' : ℕ)
    (hd : d = d' + 1) (hkd : k + 1 + d' < m) :
    (List.ofFn fun j : Fin d ↦ F ⟨k + 1 + j.1, by omega⟩) =
      F ⟨k + 1, by omega⟩ :: List.ofFn fun j : Fin d' ↦ F ⟨k + 1 + 1 + j.1, by omega⟩ := by
  subst hd
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  cases i with
  | zero => simp
  | succ r =>
    simp only [List.getElem_cons_succ, List.getElem_ofFn]
    exact congrArg F (Fin.ext (by dsimp only; omega))

private lemma iteratedWyeTailList_eq_ofFn {A B Ω : Type*}
    [CommSemiring A] [Semiring B] [Algebra A B]
    (τ : Ω → Aˣ) (m : ℕ) (hm : 1 ≤ m) (a f : B) (g : Fin m → B) (α : Ω) (β : Fin m → Ω)
    (d k : ℕ) (hk : k < m) (hdk : d = m - 1 - k) :
    iteratedWyeTailList τ a f α
        (List.ofFn fun j : Fin k ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩))
        (β ⟨k, hk⟩) (g ⟨k, hk⟩)
        (List.ofFn fun j : Fin d ↦ (β ⟨k + 1 + j.1, by omega⟩, g ⟨k + 1 + j.1, by omega⟩)) =
      (List.ofFn fun i : Fin d ↦ iteratedWyeMidChain τ m a f g α β ⟨k + i.1, by omega⟩) ++
        [iteratedWyeLastChain τ m hm a f g α β] := by
  induction d generalizing k with
  | zero =>
    obtain rfl : k = m - 1 := by omega
    simp only [iteratedWyeTailList, List.ofFn_zero, List.nil_append, iteratedWyeLastChain_def]
  | succ d' ih =>
    have hk1 : k + 1 < m := by omega
    have hcons := list_ofFn_shift (fun j ↦ (β j, g j)) k (d' + 1) d' rfl (by omega)
    have hpre :
        (List.ofFn fun j : Fin k ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩)) ++
          [(β ⟨k, hk⟩, g ⟨k, hk⟩)] =
        List.ofFn fun j : Fin (k + 1) ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_ofFn]
      by_cases hik : i < k
      · simp [List.getElem_append_left, hik]
      · have hieq : i = k := by
          simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi₁; omega
        subst hieq; simp
    have hsuf := (list_ofFn_shift (fun j ↦ (β j, g j)) k (m - 1 - k) d' hdk.symm (by omega)).symm
    have hmid :
        chainOfList ((↑(τ α) : A) • a)
            ((List.ofFn fun j : Fin k ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩)) ++
              [(β ⟨k, hk⟩, ((↑(τ α)⁻¹ : A) * (↑(τ (β ⟨k + 1, hk1⟩)) : A)) • g ⟨k, hk⟩),
               (α, (↑(τ (β ⟨k + 1, hk1⟩))⁻¹ : A) • f), (β ⟨k + 1, hk1⟩, g ⟨k + 1, hk1⟩)] ++
              (List.ofFn fun j : Fin d' ↦
                (β ⟨k + 1 + 1 + j.1, by omega⟩, g ⟨k + 1 + 1 + j.1, by omega⟩))) =
          iteratedWyeMidChain τ m a f g α β ⟨k, by omega⟩ := by
      simp only [iteratedWyeMidChain_def, List.append_assoc, List.cons_append, List.nil_append]
      rw [← hsuf]
    rw [hcons, iteratedWyeTailList, hpre, hmid, ih (k + 1) hk1 (by omega),
      List.ofFn_succ, List.cons_append]
    congr 2
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_ofFn] at hi₁
    simp only [List.getElem_ofFn, Fin.val_succ]
    exact congrArg (iteratedWyeMidChain τ m a f g α β) (Fin.ext (by dsimp only; omega))

/-- Evaluation identity for the arbitrary-length iterated wye tree along $\varphi : B \to_A A$:
under a matching twisted Rota–Baxter family $(P, \tau)$, `iteratedWyeTree` evaluates to the same
element of `A` as `iteratedWyeForestRHS`. -/
theorem evalWith_iteratedWyeTree_eq {R A B Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] [CommRing B] [Algebra A B]
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) {m : ℕ} (hm : 1 ≤ m) (a f : B) (g : Fin m → B) (α : Ω) (β : Fin m → Ω) :
    (iteratedWyeTree m hm a f g α β).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P (iteratedWyeForestRHS τ m hm a f g α β) := by
  have h := evalWith_iteratedWyeTreeOfSteps_eq hM φ a f α (β ⟨0, hm⟩) (g ⟨0, hm⟩)
    (List.ofFn fun j : Fin (m - 1) ↦ (β ⟨j.1 + 1, by omega⟩, g ⟨j.1 + 1, by omega⟩))
  have hfirst :
      chainOfList ((↑(τ (β ⟨0, hm⟩)) : A) • a)
          ((α, (↑(τ (β ⟨0, hm⟩))⁻¹ : A) • f) :: (β ⟨0, hm⟩, g ⟨0, hm⟩) ::
            List.ofFn fun j : Fin (m - 1) ↦
              (β ⟨j.1 + 1, by omega⟩, g ⟨j.1 + 1, by omega⟩)) =
        iteratedWyeFirstChain τ m hm a f g α β := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [iteratedWyeFirstChain_def, Nat.add_sub_cancel]; congr 2
    exact (List.ofFn_succ (f := fun j : Fin (k + 1) ↦ (β j, g j))).symm
  have hexp := iteratedWyeTailList_eq_ofFn τ m hm a f g α β (m - 1) 0 hm (by omega)
  simp only [List.ofFn_zero, Nat.zero_add] at hexp
  have htail :
      iteratedWyeTailList τ a f α [] (β ⟨0, hm⟩) (g ⟨0, hm⟩)
          (List.ofFn fun j : Fin (m - 1) ↦ (β ⟨j.1 + 1, by omega⟩, g ⟨j.1 + 1, by omega⟩)) =
        (List.ofFn (iteratedWyeMidChain τ m a f g α β)) ++
          [iteratedWyeLastChain τ m hm a f g α β] := by
    convert hexp using 2
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn]; congr 2 <;> exact Fin.ext (by dsimp only; omega)
  rw [← iteratedWyeTree] at h
  rw [h, hfirst, htail, iteratedWyeForestRHS_def, DecoratedForest.evalWith_def, Multiset.map_coe,
    Multiset.sum_coe, List.map_cons, List.sum_cons]

/-- Direct evaluation identity in `A` for the arbitrary-length iterated wye reduction. -/
theorem eval_iteratedWyeTree_eq {R A Ω : Type*} [CommSemiring R] [CommRing A] [Module R A]
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    {m : ℕ} (hm : 1 ≤ m) (a f : A) (g : Fin m → A) (α : Ω) (β : Fin m → Ω) :
    (iteratedWyeTree m hm a f g α β).eval P =
      DecoratedForest.eval P (iteratedWyeForestRHS τ m hm a f g α β) := by
  rw [DecoratedTree.eval_def, DecoratedForest.eval_def]
  exact evalWith_iteratedWyeTree_eq hM (AlgHom.id A A) hm a f g α β

private lemma list_map_eta {α β : Type*} (l : List (α × β)) :
    (l.map fun x ↦ (x.1, x.2)) = l := by simp

/-- Explicit algebraic operator identity in `A` corresponding to the iterated wye reduction
for chain length `m ≥ 1`. -/
theorem iteratedWye_operator_eq {R A Ω : Type*} [CommSemiring R] [CommRing A] [Module R A]
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    {m : ℕ} (hm : 1 ≤ m) (a f : A) (g : Fin m → A) (α : Ω) (β : Fin m → Ω) :
    a * P α f * iteratedOpSeq P hm β g =
      ↑(τ (β ⟨0, hm⟩)) * a * P α (↑(τ (β ⟨0, hm⟩))⁻¹ * f * iteratedOpSeq P hm β g) +
        (∑ i : Fin (m - 1),
          ↑(τ α) * a *
            iteratedOpWrap P (List.ofFn fun j : Fin i.1 ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩))
              (P (β ⟨i.1, by omega⟩)
                (↑(τ α)⁻¹ * g ⟨i.1, by omega⟩ * ↑(τ (β ⟨i.1 + 1, by omega⟩)) *
                  P α (↑(τ (β ⟨i.1 + 1, by omega⟩))⁻¹ * f *
                    iteratedOpSeq P (by omega : 1 ≤ m - 1 - i.1)
                      (fun j ↦ β ⟨i.1 + 1 + j.1, by omega⟩)
                      (fun j ↦ g ⟨i.1 + 1 + j.1, by omega⟩))))) +
        ↑(τ α) * a *
          iteratedOpWrap P (List.ofFn fun j : Fin (m - 1) ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩))
            (P (β ⟨m - 1, by omega⟩) (↑(τ α)⁻¹ * g ⟨m - 1, by omega⟩ * P α f)) := by
  have hev := eval_iteratedWyeTree_eq hM hm a f g α β
  rw [DecoratedTree.eval_def, evalWith_iteratedWyeTree] at hev
  simp only [RingHom.id_apply, ← mul_assoc] at hev
  rw [hev, DecoratedForest.eval_def, iteratedWyeForestRHS_def, DecoratedForest.evalWith_def,
    Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton, List.map_ofFn, List.sum_ofFn]
  have hfirst :
      (iteratedWyeFirstChain τ m hm a f g α β).evalWith (RingHom.id A) P =
        ↑(τ (β ⟨0, hm⟩)) * a * P α (↑(τ (β ⟨0, hm⟩))⁻¹ * f * iteratedOpSeq P hm β g) := by
    simp only [iteratedWyeFirstChain_def, DecoratedTree.chainOfList_cons,
      DecoratedTree.evalWith_node, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
      mul_one]
    rw [DecoratedTree.evalWith_chainOfList_ofFn (hm := hm)]
    simp only [RingHom.id_apply, smul_eq_mul, mul_assoc]
  have hmid : ∀ i : Fin (m - 1),
      (iteratedWyeMidChain τ m a f g α β i).evalWith (RingHom.id A) P =
        ↑(τ α) * a *
          iteratedOpWrap P (List.ofFn fun j : Fin i.1 ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩))
            (P (β ⟨i.1, by omega⟩)
              (↑(τ α)⁻¹ * g ⟨i.1, by omega⟩ * ↑(τ (β ⟨i.1 + 1, by omega⟩)) *
                P α (↑(τ (β ⟨i.1 + 1, by omega⟩))⁻¹ * f *
                  iteratedOpSeq P (by omega : 1 ≤ m - 1 - i.1)
                    (fun j ↦ β ⟨i.1 + 1 + j.1, by omega⟩)
                    (fun j ↦ g ⟨i.1 + 1 + j.1, by omega⟩)))) := by
    intro i
    simp only [iteratedWyeMidChain_def, DecoratedTree.evalWith_chainOfList, List.map_append,
      List.map_cons, List.map_nil, iteratedOpWrap_append, iteratedOpWrap_cons, iteratedOpWrap_nil,
      RingHom.id_apply, smul_eq_mul, iteratedOpSeq_def, List.map_ofFn, Function.comp_def]
    rw [show (↑(τ α)⁻¹ : A) * ↑(τ (β ⟨i.1 + 1, by omega⟩)) * g ⟨i.1, by omega⟩ =
        ↑(τ α)⁻¹ * g ⟨i.1, by omega⟩ * ↑(τ (β ⟨i.1 + 1, by omega⟩)) from by ring,
      mul_assoc, mul_assoc]
  have hlast :
      (iteratedWyeLastChain τ m hm a f g α β).evalWith (RingHom.id A) P =
        ↑(τ α) * a *
          iteratedOpWrap P (List.ofFn fun j : Fin (m - 1) ↦ (β ⟨j.1, by omega⟩, g ⟨j.1, by omega⟩))
            (P (β ⟨m - 1, by omega⟩) (↑(τ α)⁻¹ * g ⟨m - 1, by omega⟩ * P α f)) := by
    simp only [iteratedWyeLastChain_def, DecoratedTree.evalWith_chainOfList, List.map_append,
      List.map_cons, List.map_nil, iteratedOpWrap_append, iteratedOpWrap_cons, iteratedOpWrap_nil,
      RingHom.id_apply, smul_eq_mul, list_map_eta, mul_one, mul_assoc]
  rw [hfirst, hlast, ← add_assoc]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ hmid i

/-- Theorem 5 (`\label{iteratedlemma}`, Eq. `\label{eq:iteratedlemma}`): forest equivalence in
$\mathfrak{E}(\Omega)$ between `{iteratedWyeTree m hm a f g α β}` and `iteratedWyeForestRHS`
for separable Volterra kernels. -/
theorem forestEquivalent_iteratedWyeTree {Υ Ω : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (a f : MvPolynomial Υ C(ℝ, ℝ)) (g : Fin m → MvPolynomial Υ C(ℝ, ℝ))
    (α : Ω) (β : Fin m → Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
      {iteratedWyeTree m hm a f g α β}
      (iteratedWyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω))
        m hm a f g α β) :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    rw [DecoratedForest.evalWith_singleton]
    exact evalWith_iteratedWyeTree_eq
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
      (MvPolynomial.aeval u) hm a f g α β

/-- Unconditional non-degenerate intended-domain witness for Theorem 5 at
chain length $m = 2$ on `Ω = Bool` with $K_{\mathrm{false}}(x, t) = e^{-x + t}$,
$K_{\mathrm{true}}(x, t) = \cos t$, $a = 1$, $f = 1$, $g = (1, 1)$, $\alpha = \mathrm{false}$, and
$\beta = (\mathrm{true}, \mathrm{false})$. -/
theorem theorem5_iteratedWye_witness {Υ : Type*} :
    ∃ (k h : Bool → C(ℝ, ℝ)) (hk : ∀ (ω : Bool) (x : ℝ), k ω x ≠ 0)
      (a f : C(ℝ, ℝ)) (g : Fin 2 → C(ℝ, ℝ)) (α : Bool) (β : Fin 2 → Bool),
      separableKernel (k false) (h false) = expSubAddKernel ∧
      separableKernel (k true) (h true) = cosSndKernel ∧
      α ≠ β 0 ∧ β 0 ≠ β 1 ∧
      (iteratedWyeTree 2 (by omega) a f g α β).HasBranchingPoint ∧
      (∀ T ∈ iteratedWyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω))
        2 (by omega) a f g α β, T.IsBranchless) ∧
      Multiset.card (iteratedWyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω))
        2 (by omega) a f g α β) = 3 ∧
      (iteratedWyeTree 2 (by omega) a f g α β).eval
        (fun ω ↦ volterraOp (separableKernel (k ω) (h ω))) ≠ 0 ∧
      (iteratedWyeTree 2 (by omega) a f g α β).eval
        (fun ω ↦ volterraOp (separableKernel (k ω) (h ω))) =
        DecoratedForest.eval (fun ω ↦ volterraOp (separableKernel (k ω) (h ω)))
          (iteratedWyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω))
            2 (by omega) a f g α β) ∧
      DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
        {iteratedWyeTree 2 (by omega) (MvPolynomial.C a : MvPolynomial Υ C(ℝ, ℝ))
          (MvPolynomial.C f) (fun i ↦ MvPolynomial.C (g i)) α β}
        (iteratedWyeForestRHS (fun ω ↦ separableTwist (k ω) (hk ω))
          2 (by omega) (MvPolynomial.C a : MvPolynomial Υ C(ℝ, ℝ))
          (MvPolynomial.C f) (fun i ↦ MvPolynomial.C (g i)) α β) := by
  let k : Bool → C(ℝ, ℝ) := fun ω ↦ if ω then 1 else ⟨fun x ↦ Real.exp (-x), by fun_prop⟩
  let h : Bool → C(ℝ, ℝ) := fun ω ↦
    if ω then ⟨Real.cos, Real.continuous_cos⟩ else ⟨Real.exp, Real.continuous_exp⟩
  have hk : ∀ (ω : Bool) (x : ℝ), k ω x ≠ 0 := by
    rintro (_ | _) x
    · simp only [k, Bool.false_eq_true, ↓reduceIte, ContinuousMap.coe_mk]
      exact Real.exp_ne_zero (-x)
    · simp only [k, ↓reduceIte, ContinuousMap.one_apply, ne_eq, one_ne_zero, not_false_eq_true]
  let a : C(ℝ, ℝ) := 1
  let f : C(ℝ, ℝ) := 1
  let g : Fin 2 → C(ℝ, ℝ) := ![1, 1]
  let α : Bool := false
  let β : Fin 2 → Bool := ![true, false]
  have hKfalse : separableKernel (k false) (h false) = expSubAddKernel := by
    ext ⟨x, t⟩; simp only [k, h, Bool.false_eq_true, ↓reduceIte, separableKernel_apply,
      ContinuousMap.coe_mk, expSubAddKernel_apply, ← Real.exp_add]
  have hKtrue : separableKernel (k true) (h true) = cosSndKernel := by
    ext ⟨x, t⟩; simp only [k, h, ↓reduceIte, separableKernel_apply, ContinuousMap.one_apply,
      ContinuousMap.coe_mk, one_mul, cosSndKernel_apply]
  refine ⟨k, h, hk, a, f, g, α, β, hKfalse, hKtrue, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [iteratedWyeTree_def, DecoratedTree.hasBranchingPoint_node_iff]
  · exact fun _ hT ↦ isBranchless_of_mem_iteratedWyeForestRHS _ _ _ _ _ _ _ _ hT
  · exact card_iteratedWyeForestRHS _ 2 (by omega) a f g α β
  · intro hev0
    let P : Bool → C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) := fun ω ↦ volterraOp (separableKernel (k ω) (h ω))
    have hPf_eq : ∀ x : ℝ, P false 1 x = 1 - Real.exp (-x) := by
      intro x
      simp only [P, hKfalse, volterraOp_apply_apply, expSubAddKernel_apply, ContinuousMap.one_apply,
        mul_one]
      have hcongr : (fun t : ℝ ↦ Real.exp (-x + t)) = fun t : ℝ ↦ Real.exp (-x) * Real.exp t :=
        funext fun t ↦ Real.exp_add (-x) t
      rw [hcongr, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero, mul_sub,
        mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hPf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ P false 1 x := fun x hx ↦ by
      rw [hPf_eq x]
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
    have hPf_pos : ∀ x : ℝ, 0 < x → 0 < P false 1 x := fun x hx ↦ by
      rw [hPf_eq x]
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)]
    have hPtrue_pos : 0 < P true (P false 1) 1 := by
      have hcongr : P true (P false 1) 1 =
          ∫ t in (0 : ℝ)..1, Real.cos t * P false 1 t := by
        simp only [P, hKtrue, volterraOp_apply_apply, cosSndKernel_apply]
      rw [hcongr]
      refine intervalIntegral.integral_pos zero_lt_one
        (Real.continuous_cos.mul (P false 1).continuous).continuousOn
        (fun t ht ↦ mul_nonneg
          (Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.two_le_pi]⟩)
          (hPf_nonneg t ht.1.le))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩)
          (hPf_pos (1 / 2) (by norm_num))⟩
    have hev1 := DFunLike.congr_fun hev0 1
    change ((iteratedWyeTree 2 (by omega) a f g α β).eval P) 1 = 0 at hev1
    rw [DecoratedTree.eval_def, evalWith_iteratedWyeTree] at hev1
    simp only [RingHom.id_apply, iteratedOpSeq_def, List.ofFn_succ, Fin.isValue, List.ofFn_zero,
      iteratedOpWrap_cons, iteratedOpWrap_nil, mul_one, a, f, g, α, β, Matrix.cons_val_zero,
      one_mul, ContinuousMap.mul_apply] at hev1
    exact (mul_pos (hPf_pos 1 zero_lt_one) hPtrue_pos).ne' hev1
  · exact eval_iteratedWyeTree_eq
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk) (by omega) a f g α β
  · exact forestEquivalent_iteratedWyeTree k h hk (by omega)
      (MvPolynomial.C a) (MvPolynomial.C f) (fun i ↦ MvPolynomial.C (g i)) α β

end IteratedWyeProof

end Papers.arxiv_2301_08308
