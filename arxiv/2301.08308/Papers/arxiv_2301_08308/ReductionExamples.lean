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
public import Papers.arxiv_2301_08308.VolterraOperator

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Iterated Wye Reduction Examples (Examples 1 and 2)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
two concrete iterated wye reduction examples from Section 5 of Gustavson and Rosen, *"A Reduction
Algorithm for Volterra Integral Equations"* (`arXiv:2301.08308v1`):

1. **Length-$2$ iterated wye example (`\label{iterated2}`, `main.tex` lines 574–714)**:
   - Iteration trees `exampleIteratedTwoInput`, `exampleIteratedTwoStep1Left`,
     `exampleIteratedTwoStep1Right`, and output forest `exampleIteratedTwoOutput`.
   - Terminal-branch invariants $N(T) = 2$, $D(T) = 3$, $N(T_1) = 1$, $N(T_2) = 2$, $D(T_2) = 2$.
   - Forest equivalence in $\mathfrak{E}(\Omega)$ (`forestEquivalent_exampleIteratedTwo`), sharp
     first-step algebraic identity (`exampleIteratedTwo_step1_operator_eq`), Case-1 disproof of
     the misparenthesized second term at `main.tex:629`
     (`not_exampleIteratedTwo_step1_misparenthesized_eq`), and three-term operator identity
     (`exampleIteratedTwo_operator_eq`).
2. **Length-$3$ iterated wye example (`\label{iterated3}`, `main.tex` lines 716–866)**:
   - Iteration trees `exampleIteratedThreeInput`, `exampleIteratedThreeStep1Left`,
     `exampleIteratedThreeStep1Right`, `exampleIteratedThreeStep2Mid`,
     `exampleIteratedThreeStep2Right`, and four-chain output forest `exampleIteratedThreeOutput`.
   - Forest equivalence in $\mathfrak{E}(\Omega)$ (`forestEquivalent_exampleIteratedThree`), sharp
     four-term operator identity (`exampleIteratedThree_operator_eq`), and Case-1 disproof of the
     omitted factor $a$ in the fourth term at `main.tex:864`
     (`not_exampleIteratedThree_omitted_a_eq`).
-/

public section

namespace Papers.arxiv_2301_08308

open DecoratedTree (chainOfList)

private lemma standardVolterraOp_const_mul_pow (c : ℝ) (n : ℕ) (u : C(ℝ, ℝ))
    (hu : ∀ t : ℝ, u t = c * t ^ n) (x : ℝ) :
    standardVolterraOp u x = c / (n + 1 : ℝ) * x ^ (n + 1) := by
  rw [standardVolterraOp_apply_apply]
  have hcongr : (fun t : ℝ ↦ u t) = fun t : ℝ ↦ c * t ^ n := funext hu
  rw [hcongr, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero]
  ring

/-! ### 1. Length-2 Iterated Wye Reduction Example -/

section ExampleIteratedTwo

/-- Input decorated tree for the length-$2$ iterated wye reduction. -/
@[expose] def exampleIteratedTwoInput {B Ω : Type*} (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    DecoratedTree B Ω :=
  .node a [(α, .single f), (β₁, chainOfList g₁ [(β₂, g₂)])]

/-- Definitional equation for `exampleIteratedTwoInput`. -/
theorem exampleIteratedTwoInput_def {B Ω : Type*} (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    exampleIteratedTwoInput a f g₁ g₂ α β₁ β₂ =
      .node a [(α, .single f), (β₁, chainOfList g₁ [(β₂, g₂)])] := rfl

section
variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- First-iteration left output tree $T_1$ of the length-$2$ iterated wye reduction. -/
@[expose] def exampleIteratedTwoStep1Left (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    DecoratedTree B Ω :=
  chainOfList ((↑(τ β₁) : A) • a) [(α, (↑(τ β₁)⁻¹ : A) • f), (β₁, g₁), (β₂, g₂)]

/-- Definitional equation for `exampleIteratedTwoStep1Left`. -/
theorem exampleIteratedTwoStep1Left_def (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    exampleIteratedTwoStep1Left τ a f g₁ g₂ α β₁ β₂ =
      chainOfList ((↑(τ β₁) : A) • a) [(α, (↑(τ β₁)⁻¹ : A) • f), (β₁, g₁), (β₂, g₂)] := rfl

/-- First-iteration right output tree $T_2$ of the length-$2$ iterated wye reduction. -/
@[expose] def exampleIteratedTwoStep1Right (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    DecoratedTree B Ω :=
  .node ((↑(τ α) : A) • a)
    [(β₁, .node ((↑(τ α)⁻¹ : A) • g₁) [(α, .single f), (β₂, .single g₂)])]

/-- Definitional equation for `exampleIteratedTwoStep1Right`. -/
theorem exampleIteratedTwoStep1Right_def (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    exampleIteratedTwoStep1Right τ a f g₁ g₂ α β₁ β₂ =
      .node ((↑(τ α) : A) • a)
        [(β₁, .node ((↑(τ α)⁻¹ : A) • g₁) [(α, .single f), (β₂, .single g₂)])] := rfl

/-- Final three-chain operator-linear output forest of the length-$2$ iterated wye reduction. -/
@[expose] def exampleIteratedTwoOutput (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    DecoratedForest B Ω :=
  {chainOfList ((↑(τ β₁) : A) • a) [(α, (↑(τ β₁)⁻¹ : A) • f), (β₁, g₁), (β₂, g₂)],
   chainOfList ((↑(τ α) : A) • a)
     [(β₁, ((↑(τ α)⁻¹ : A) * (↑(τ β₂) : A)) • g₁), (α, (↑(τ β₂)⁻¹ : A) • f), (β₂, g₂)],
   chainOfList ((↑(τ α) : A) • a) [(β₁, g₁), (β₂, (↑(τ α)⁻¹ : A) • g₂), (α, f)]}

/-- Definitional equation for `exampleIteratedTwoOutput`. -/
theorem exampleIteratedTwoOutput_def (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    exampleIteratedTwoOutput τ a f g₁ g₂ α β₁ β₂ =
      {chainOfList ((↑(τ β₁) : A) • a) [(α, (↑(τ β₁)⁻¹ : A) • f), (β₁, g₁), (β₂, g₂)],
       chainOfList ((↑(τ α) : A) • a)
         [(β₁, ((↑(τ α)⁻¹ : A) * (↑(τ β₂) : A)) • g₁), (α, (↑(τ β₂)⁻¹ : A) • f), (β₂, g₂)],
       chainOfList ((↑(τ α) : A) • a) [(β₁, g₁), (β₂, (↑(τ α)⁻¹ : A) • g₂), (α, f)]} := rfl

end

/-- The length-$2$ input tree has $N(T) = 2$ terminal branches. -/
theorem terminalBranchCount_exampleIteratedTwoInput {B Ω : Type*} (a f g₁ g₂ : B)
    (α β₁ β₂ : Ω) : (exampleIteratedTwoInput a f g₁ g₂ α β₁ β₂).terminalBranchCount = 2 := by
  rw [exampleIteratedTwoInput_def, DecoratedTree.terminalBranchCount_node_of_two_le a (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    DecoratedTree.terminalBranchCount_single,
    DecoratedTree.terminalBranchCount_of_isBranchless (DecoratedTree.isBranchless_chainOfList _ _)]

/-- The length-$2$ input tree has terminal-branch edge sum $D(T) = 3$. -/
theorem terminalEdgeSum_exampleIteratedTwoInput {B Ω : Type*} (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    (exampleIteratedTwoInput a f g₁ g₂ α β₁ β₂).terminalEdgeSum = 3 := by
  have hf : (DecoratedTree.single f : DecoratedTree B Ω).hasBranchingBool = false :=
    DecoratedTree.isBranchless_iff_hasBranchingBool_eq_false.mp
      (DecoratedTree.isBranchless_single f)
  have hg : (chainOfList g₁ [(β₂, g₂)]).hasBranchingBool = false :=
    DecoratedTree.isBranchless_iff_hasBranchingBool_eq_false.mp
      (DecoratedTree.isBranchless_chainOfList _ _)
  rw [exampleIteratedTwoInput_def, DecoratedTree.terminalEdgeSum_node_of_two_le a (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf, hg,
    Bool.false_eq_true, ↓reduceIte, DecoratedTree.edgeCount_single,
    DecoratedTree.edgeCount_chainOfList, List.length_cons, List.length_nil]

/-- The first-iteration left tree $T_1$ is branchless with $N(T_1) = 1$. -/
theorem terminalBranchCount_exampleIteratedTwoStep1Left {A B Ω : Type*}
    [CommSemiring A] [Semiring B] [Algebra A B]
    (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    (exampleIteratedTwoStep1Left τ a f g₁ g₂ α β₁ β₂).terminalBranchCount = 1 :=
  DecoratedTree.terminalBranchCount_of_isBranchless (DecoratedTree.isBranchless_chainOfList _ _)

/-- The first-iteration right tree $T_2$ preserves $N(T_2) = 2$. -/
theorem terminalBranchCount_exampleIteratedTwoStep1Right {A B Ω : Type*}
    [CommSemiring A] [Semiring B] [Algebra A B]
    (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    (exampleIteratedTwoStep1Right τ a f g₁ g₂ α β₁ β₂).terminalBranchCount = 2 := by
  rw [exampleIteratedTwoStep1Right_def, DecoratedTree.terminalBranchCount_node_singleton,
    DecoratedTree.terminalBranchCount_node_of_two_le _ (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    DecoratedTree.terminalBranchCount_single]

/-- The first-iteration right tree $T_2$ drops terminal-branch edge sum to $D(T_2) = 2$. -/
theorem terminalEdgeSum_exampleIteratedTwoStep1Right {A B Ω : Type*}
    [CommSemiring A] [Semiring B] [Algebra A B]
    (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    (exampleIteratedTwoStep1Right τ a f g₁ g₂ α β₁ β₂).terminalEdgeSum = 2 := by
  have hc : (DecoratedTree.node ((↑(τ α)⁻¹ : A) • g₁)
      [(α, .single f), (β₂, .single g₂)]).HasBranchingPoint :=
    (DecoratedTree.hasBranchingPoint_node_iff _ _).mpr (Or.inl (by simp))
  have hf : (DecoratedTree.single f : DecoratedTree B Ω).hasBranchingBool = false :=
    DecoratedTree.isBranchless_iff_hasBranchingBool_eq_false.mp
      (DecoratedTree.isBranchless_single f)
  have hg : (DecoratedTree.single g₂ : DecoratedTree B Ω).hasBranchingBool = false :=
    DecoratedTree.isBranchless_iff_hasBranchingBool_eq_false.mp
      (DecoratedTree.isBranchless_single g₂)
  rw [exampleIteratedTwoStep1Right_def,
    DecoratedTree.terminalEdgeSum_node_singleton_of_hasBranchingPoint _ _ hc,
    DecoratedTree.terminalEdgeSum_node_of_two_le _ (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf, hg,
    Bool.false_eq_true, ↓reduceIte, DecoratedTree.edgeCount_single]

/-- Every tree in `exampleIteratedTwoOutput` is branchless. -/
theorem isBranchless_of_mem_exampleIteratedTwoOutput {A B Ω : Type*}
    [CommSemiring A] [Semiring B] [Algebra A B]
    (τ : Ω → Aˣ) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) {T : DecoratedTree B Ω}
    (hT : T ∈ exampleIteratedTwoOutput τ a f g₁ g₂ α β₁ β₂) : T.IsBranchless := by
  rw [exampleIteratedTwoOutput_def] at hT
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl <;> exact DecoratedTree.isBranchless_chainOfList _ _

section
variable {R A B Ω : Type*}
  [CommSemiring R] [CommRing A] [Module R A] [CommRing B] [Algebra A B]

/-- Iteration $1$ evaluation identity for the length-$2$ iterated wye reduction. -/
theorem evalWith_exampleIteratedTwoInput_eq_step1
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    (exampleIteratedTwoInput a f g₁ g₂ α β₁ β₂).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        {exampleIteratedTwoStep1Left τ a f g₁ g₂ α β₁ β₂,
         exampleIteratedTwoStep1Right τ a f g₁ g₂ α β₁ β₂} := by
  have h := evalWith_node_eq_add_rewriteBranchPair hM φ a α (.single f) β₁
    (chainOfList g₁ [(β₂, g₂)]) []
  simpa only [exampleIteratedTwoInput_def, exampleIteratedTwoStep1Left_def,
    exampleIteratedTwoStep1Right_def, rewriteBranchPairLeft_def, rewriteBranchPairRight_def,
    DecoratedTree.label_single, DecoratedTree.branches_single, List.nil_append,
    DecoratedTree.chainOfList_cons, DecoratedTree.chainOfList_nil, DecoratedTree.label_node,
    DecoratedTree.branches_node, List.cons_append, DecoratedTree.single_def,
    Multiset.insert_eq_cons, DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton]
    using h

/-- Iteration $2$ evaluation identity reducing `exampleIteratedTwoStep1Right` at position `[0]`. -/
theorem evalWith_exampleIteratedTwoStep1Right_eq
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    (exampleIteratedTwoStep1Right τ a f g₁ g₂ α β₁ β₂).evalWith φ.toRingHom P =
      (chainOfList ((↑(τ α) : A) • a)
          [(β₁, ((↑(τ α)⁻¹ : A) * (↑(τ β₂) : A)) • g₁), (α, (↑(τ β₂)⁻¹ : A) • f),
           (β₂, g₂)]).evalWith φ.toRingHom P +
        (chainOfList ((↑(τ α) : A) • a)
          [(β₁, g₁), (β₂, (↑(τ α)⁻¹ : A) • g₂), (α, f)]).evalWith φ.toRingHom P := by
  have h := evalWith_replaceAt_rewriteBranchPair hM φ
    (T := exampleIteratedTwoStep1Right τ a f g₁ g₂ α β₁ β₂) (p := [0])
    (x := (↑(τ α)⁻¹ : A) • g₁) (α₁ := α) (c₁ := .single f) (α₂ := β₂) (c₂ := .single g₂)
    (rest := []) rfl
  simpa only [exampleIteratedTwoStep1Right_def, DecoratedTree.replaceAt_cons,
    List.getElem?_cons_zero, DecoratedTree.replaceAt_nil, List.set_cons_zero,
    rewriteBranchPairLeft_def, rewriteBranchPairRight_def, DecoratedTree.label_single,
    DecoratedTree.branches_single, DecoratedTree.label_node, DecoratedTree.branches_node,
    List.nil_append, List.cons_append, DecoratedTree.single_def, DecoratedTree.chainOfList_cons,
    DecoratedTree.chainOfList_nil, ← mul_smul, mul_comm (↑(τ β₂) : A) (↑(τ α)⁻¹ : A),
    Units.mul_inv, one_smul] using h

/-- End-to-end evaluation identity for the length-$2$ iterated wye reduction. -/
theorem evalWith_exampleIteratedTwoInput_eq_output
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g₁ g₂ : B) (α β₁ β₂ : Ω) :
    (exampleIteratedTwoInput a f g₁ g₂ α β₁ β₂).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P (exampleIteratedTwoOutput τ a f g₁ g₂ α β₁ β₂) := by
  rw [evalWith_exampleIteratedTwoInput_eq_step1 hM φ, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton,
    evalWith_exampleIteratedTwoStep1Right_eq hM φ, exampleIteratedTwoStep1Left_def,
    exampleIteratedTwoOutput_def, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_cons,
    DecoratedForest.evalWith_singleton]

end

section
variable {Υ Ω : Type*}

/-- Forest equivalence for iteration $1$ of the length-$2$ iterated wye reduction. -/
theorem forestEquivalent_exampleIteratedTwo_step1 (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (a f g₁ g₂ : MvPolynomial Υ C(ℝ, ℝ)) (α β₁ β₂ : Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
      {exampleIteratedTwoInput a f g₁ g₂ α β₁ β₂}
      {exampleIteratedTwoStep1Left (fun ω ↦ separableTwist (k ω) (hk ω)) a f g₁ g₂ α β₁ β₂,
       exampleIteratedTwoStep1Right (fun ω ↦ separableTwist (k ω) (hk ω)) a f g₁ g₂ α β₁ β₂} :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    rw [DecoratedForest.evalWith_singleton]
    exact evalWith_exampleIteratedTwoInput_eq_step1
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
      (MvPolynomial.aeval u) a f g₁ g₂ α β₁ β₂

/-- Forest equivalence from iteration $1$ to the output forest of the length-$2$ reduction. -/
theorem forestEquivalent_exampleIteratedTwo_step1_to_output (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (a f g₁ g₂ : MvPolynomial Υ C(ℝ, ℝ)) (α β₁ β₂ : Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
      {exampleIteratedTwoStep1Left (fun ω ↦ separableTwist (k ω) (hk ω)) a f g₁ g₂ α β₁ β₂,
       exampleIteratedTwoStep1Right (fun ω ↦ separableTwist (k ω) (hk ω)) a f g₁ g₂ α β₁ β₂}
      (exampleIteratedTwoOutput (fun ω ↦ separableTwist (k ω) (hk ω)) a f g₁ g₂ α β₁ β₂) :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    have hM := isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk
    rw [← evalWith_exampleIteratedTwoInput_eq_step1 hM,
      evalWith_exampleIteratedTwoInput_eq_output hM]

/-- End-to-end forest equivalence in $\mathfrak{E}(\Omega)$ for the length-$2$ reduction. -/
theorem forestEquivalent_exampleIteratedTwo (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (a f g₁ g₂ : MvPolynomial Υ C(ℝ, ℝ)) (α β₁ β₂ : Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
      {exampleIteratedTwoInput a f g₁ g₂ α β₁ β₂}
      (exampleIteratedTwoOutput (fun ω ↦ separableTwist (k ω) (hk ω)) a f g₁ g₂ α β₁ β₂) :=
  (forestEquivalent_exampleIteratedTwo_step1 k h hk a f g₁ g₂ α β₁ β₂).trans
    (forestEquivalent_exampleIteratedTwo_step1_to_output k h hk a f g₁ g₂ α β₁ β₂)

end

/-- Sharp algebraic repair of the first-step identity in Example 1 (`main.tex:629`), where the
factor $P_{\beta_2}(g_2)$ stays inside $P_{\beta_1}(\cdots)$. -/
theorem exampleIteratedTwo_step1_operator_eq {R A Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A}
    (hM : IsMatchingTwistedRotaBaxter τ P) (a f g₁ g₂ : A) (α β₁ β₂ : Ω) :
    a * P α f * P β₁ (g₁ * P β₂ g₂) =
      ↑(τ β₁) * a * P α (↑(τ β₁)⁻¹ * f * P β₁ (g₁ * P β₂ g₂)) +
        ↑(τ α) * a * P β₁ (↑(τ α)⁻¹ * g₁ * P α f * P β₂ g₂) := by
  rw [mul_assoc a (P α f), hM.map_mul_map_comm α β₁ f (g₁ * P β₂ g₂), mul_add]
  have harg : ↑(τ α)⁻¹ * (g₁ * P β₂ g₂) * P α f = ↑(τ α)⁻¹ * g₁ * P α f * P β₂ g₂ := by ring
  rw [harg]
  ring

/-- Case-1 disproof of the misparenthesized first-step equation at `main.tex:629` under all
standing paper hypotheses: evaluating at $k = 1$, $h = 1$, $a = f = g_1 = g_2 = 1$, $x = 1$ yields
$\frac{1}{2} = \frac{2}{3}$, contradiction. -/
theorem not_exampleIteratedTwo_step1_misparenthesized_eq :
    ¬ ∀ (k h : Unit → C(ℝ, ℝ)) (hk : ∀ (ω : Unit) (x : ℝ), k ω x ≠ 0)
        (a f g₁ g₂ : C(ℝ, ℝ)) (α β₁ β₂ : Unit),
        let P := fun ω ↦ volterraOp (separableKernel (k ω) (h ω))
        let τ := fun ω ↦ separableTwist (k ω) (hk ω)
        a * P α f * P β₁ (g₁ * P β₂ g₂) =
          ↑(τ β₁) * a * P α (↑(τ β₁)⁻¹ * f * P β₁ (g₁ * P β₂ g₂)) +
            ↑(τ α) * a * P β₁ (↑(τ α)⁻¹ * g₁ * P α f) * P β₂ g₂ := by
  intro hEq
  let k : Unit → C(ℝ, ℝ) := fun _ ↦ 1
  let h : Unit → C(ℝ, ℝ) := fun _ ↦ 1
  let hk : ∀ (ω : Unit) (x : ℝ), k ω x ≠ 0 := fun _ _ ↦ one_ne_zero
  have hinst := DFunLike.congr_fun (hEq k h hk 1 1 1 1 () () ()) 1
  let P : Unit → C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) := fun ω ↦ volterraOp (separableKernel (k ω) (h ω))
  have hP_eq : ∀ u : C(ℝ, ℝ), P () u = standardVolterraOp u := fun u ↦ by
    simp only [P, volterraOp_separableKernel, k, h, one_mul]
  have hp1 : ∀ t : ℝ, P () 1 t = t := fun t ↦ by
    rw [hP_eq, standardVolterraOp_const_mul_pow 1 0 1 (fun _ ↦ by simp)]
    norm_num
  have hp2 : ∀ t : ℝ, P () (P () 1) t = (1 / 2 : ℝ) * t ^ 2 := fun t ↦ by
    rw [hP_eq, standardVolterraOp_const_mul_pow 1 1 (P () 1)
      (fun s ↦ by rw [hp1 s, one_mul, pow_one])]
    norm_num
  have hp3 : ∀ t : ℝ, P () (P () (P () 1)) t = (1 / 6 : ℝ) * t ^ 3 := fun t ↦ by
    rw [hP_eq, standardVolterraOp_const_mul_pow (1 / 2) 2 (P () (P () 1)) (fun s ↦ hp2 s)]
    norm_num
  have hτ : (↑(separableTwist (k ()) (hk ())) : C(ℝ, ℝ)) = 1 := by
    ext t; simp [k]
  have hτinv : (↑(separableTwist (k ()) (hk ()))⁻¹ : C(ℝ, ℝ)) = 1 := by
    ext t; simp [k]
  dsimp only at hinst
  change (1 * P () 1 * P () (1 * P () 1)) 1 =
    (↑(separableTwist (k ()) (hk ())) * 1 *
        P () (↑(separableTwist (k ()) (hk ()))⁻¹ * 1 * P () (1 * P () 1)) +
      ↑(separableTwist (k ()) (hk ())) * 1 *
        P () (↑(separableTwist (k ()) (hk ()))⁻¹ * 1 * P () 1) * P () 1) 1 at hinst
  rw [hτ, hτinv] at hinst
  simp only [one_mul, ContinuousMap.mul_apply, ContinuousMap.add_apply] at hinst
  rw [hp1 1, hp2 1, hp3 1] at hinst
  norm_num at hinst

/-- Explicit three-term operator identity in `A` for the length-$2$ iterated wye reduction. -/
theorem exampleIteratedTwo_operator_eq {R A Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A}
    (hM : IsMatchingTwistedRotaBaxter τ P) (a f g₁ g₂ : A) (α β₁ β₂ : Ω) :
    a * P α f * P β₁ (g₁ * P β₂ g₂) =
      ↑(τ β₁) * a * P α (↑(τ β₁)⁻¹ * f * P β₁ (g₁ * P β₂ g₂)) +
        ↑(τ α) * a * P β₁ (↑(τ α)⁻¹ * g₁ * ↑(τ β₂) * P α (↑(τ β₂)⁻¹ * f * P β₂ g₂)) +
        ↑(τ α) * a * P β₁ (g₁ * P β₂ (↑(τ α)⁻¹ * g₂ * P α f)) := by
  have hev := evalWith_exampleIteratedTwoInput_eq_output hM (AlgHom.id A A) a f g₁ g₂ α β₁ β₂
  simp only [exampleIteratedTwoInput_def, exampleIteratedTwoOutput_def, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton,
      DecoratedTree.chainOfList_cons,
    DecoratedTree.chainOfList_nil, DecoratedTree.evalWith_node, DecoratedTree.single_def,
    List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.id_apply, smul_eq_mul, mul_one] at hev
  rw [mul_assoc a (P α f), hev, mul_right_comm (↑(τ α)⁻¹ : A) (↑(τ β₂) : A) g₁, add_assoc]

end ExampleIteratedTwo

/-! ### 2. Length-3 Iterated Wye Reduction Example -/

section ExampleIteratedThree

/-- Input decorated tree for the length-$3$ iterated wye reduction. -/
@[expose] def exampleIteratedThreeInput {B Ω : Type*} (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    DecoratedTree B Ω :=
  .node a [(α, .single f), (β₁, chainOfList g₁ [(β₂, g₂), (β₃, g₃)])]

/-- Definitional equation for `exampleIteratedThreeInput`. -/
theorem exampleIteratedThreeInput_def {B Ω : Type*} (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    exampleIteratedThreeInput a f g₁ g₂ g₃ α β₁ β₂ β₃ =
      .node a [(α, .single f), (β₁, chainOfList g₁ [(β₂, g₂), (β₃, g₃)])] := rfl

section
variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- First-iteration left branchless chain of the length-$3$ iterated wye reduction. -/
@[expose] def exampleIteratedThreeStep1Left (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    DecoratedTree B Ω :=
  chainOfList ((↑(τ β₁) : A) • a) [(α, (↑(τ β₁)⁻¹ : A) • f), (β₁, g₁), (β₂, g₂), (β₃, g₃)]

/-- Definitional equation for `exampleIteratedThreeStep1Left`. -/
theorem exampleIteratedThreeStep1Left_def (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    exampleIteratedThreeStep1Left τ a f g₁ g₂ g₃ α β₁ β₂ β₃ =
      chainOfList ((↑(τ β₁) : A) • a)
        [(α, (↑(τ β₁)⁻¹ : A) • f), (β₁, g₁), (β₂, g₂), (β₃, g₃)] := rfl

/-- First-iteration right branching tree of the length-$3$ iterated wye reduction. -/
@[expose] def exampleIteratedThreeStep1Right (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    DecoratedTree B Ω :=
  .node ((↑(τ α) : A) • a)
    [(β₁, .node ((↑(τ α)⁻¹ : A) • g₁) [(α, .single f), (β₂, chainOfList g₂ [(β₃, g₃)])])]

/-- Definitional equation for `exampleIteratedThreeStep1Right`. -/
theorem exampleIteratedThreeStep1Right_def (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    exampleIteratedThreeStep1Right τ a f g₁ g₂ g₃ α β₁ β₂ β₃ =
      .node ((↑(τ α) : A) • a)
        [(β₁, .node ((↑(τ α)⁻¹ : A) • g₁)
          [(α, .single f), (β₂, chainOfList g₂ [(β₃, g₃)])])] := rfl

/-- Second-iteration middle branchless chain of the length-$3$ iterated wye reduction. -/
@[expose] def exampleIteratedThreeStep2Mid (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    DecoratedTree B Ω :=
  chainOfList ((↑(τ α) : A) • a)
    [(β₁, ((↑(τ α)⁻¹ : A) * (↑(τ β₂) : A)) • g₁), (α, (↑(τ β₂)⁻¹ : A) • f), (β₂, g₂), (β₃, g₃)]

/-- Definitional equation for `exampleIteratedThreeStep2Mid`. -/
theorem exampleIteratedThreeStep2Mid_def (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    exampleIteratedThreeStep2Mid τ a f g₁ g₂ g₃ α β₁ β₂ β₃ =
      chainOfList ((↑(τ α) : A) • a)
        [(β₁, ((↑(τ α)⁻¹ : A) * (↑(τ β₂) : A)) • g₁), (α, (↑(τ β₂)⁻¹ : A) • f),
         (β₂, g₂), (β₃, g₃)] := rfl

/-- Second-iteration right branching tree of the length-$3$ iterated wye reduction. -/
@[expose] def exampleIteratedThreeStep2Right (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    DecoratedTree B Ω :=
  .node ((↑(τ α) : A) • a)
    [(β₁, .node g₁ [(β₂, .node ((↑(τ α)⁻¹ : A) • g₂) [(α, .single f), (β₃, .single g₃)])])]

/-- Definitional equation for `exampleIteratedThreeStep2Right`. -/
theorem exampleIteratedThreeStep2Right_def (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    exampleIteratedThreeStep2Right τ a f g₁ g₂ g₃ α β₁ β₂ β₃ =
      .node ((↑(τ α) : A) • a)
        [(β₁, .node g₁
          [(β₂, .node ((↑(τ α)⁻¹ : A) • g₂) [(α, .single f), (β₃, .single g₃)])])] := rfl

/-- Final four-chain operator-linear output forest of the length-$3$ iterated wye reduction. -/
@[expose] def exampleIteratedThreeOutput (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    DecoratedForest B Ω :=
  {exampleIteratedThreeStep1Left τ a f g₁ g₂ g₃ α β₁ β₂ β₃,
   exampleIteratedThreeStep2Mid τ a f g₁ g₂ g₃ α β₁ β₂ β₃,
   chainOfList ((↑(τ α) : A) • a)
     [(β₁, g₁), (β₂, ((↑(τ α)⁻¹ : A) * (↑(τ β₃) : A)) • g₂), (α, (↑(τ β₃)⁻¹ : A) • f),
      (β₃, g₃)],
   chainOfList ((↑(τ α) : A) • a) [(β₁, g₁), (β₂, g₂), (β₃, (↑(τ α)⁻¹ : A) • g₃), (α, f)]}

/-- Definitional equation for `exampleIteratedThreeOutput`. -/
theorem exampleIteratedThreeOutput_def (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    exampleIteratedThreeOutput τ a f g₁ g₂ g₃ α β₁ β₂ β₃ =
      {exampleIteratedThreeStep1Left τ a f g₁ g₂ g₃ α β₁ β₂ β₃,
       exampleIteratedThreeStep2Mid τ a f g₁ g₂ g₃ α β₁ β₂ β₃,
       chainOfList ((↑(τ α) : A) • a)
         [(β₁, g₁), (β₂, ((↑(τ α)⁻¹ : A) * (↑(τ β₃) : A)) • g₂), (α, (↑(τ β₃)⁻¹ : A) • f),
          (β₃, g₃)],
       chainOfList ((↑(τ α) : A) • a) [(β₁, g₁), (β₂, g₂), (β₃, (↑(τ α)⁻¹ : A) • g₃), (α, f)]} :=
  rfl

/-- Every tree in `exampleIteratedThreeOutput` is branchless. -/
theorem isBranchless_of_mem_exampleIteratedThreeOutput (τ : Ω → Aˣ) (a f g₁ g₂ g₃ : B)
    (α β₁ β₂ β₃ : Ω) {T : DecoratedTree B Ω}
    (hT : T ∈ exampleIteratedThreeOutput τ a f g₁ g₂ g₃ α β₁ β₂ β₃) : T.IsBranchless := by
  rw [exampleIteratedThreeOutput_def, exampleIteratedThreeStep1Left_def,
    exampleIteratedThreeStep2Mid_def] at hT
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> exact DecoratedTree.isBranchless_chainOfList _ _

end

section
variable {R A B Ω : Type*}
  [CommSemiring R] [CommRing A] [Module R A] [CommRing B] [Algebra A B]

/-- Iteration $1$ evaluation identity for the length-$3$ iterated wye reduction. -/
theorem evalWith_exampleIteratedThreeInput_eq_step1
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    (exampleIteratedThreeInput a f g₁ g₂ g₃ α β₁ β₂ β₃).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        {exampleIteratedThreeStep1Left τ a f g₁ g₂ g₃ α β₁ β₂ β₃,
         exampleIteratedThreeStep1Right τ a f g₁ g₂ g₃ α β₁ β₂ β₃} := by
  have h := evalWith_node_eq_add_rewriteBranchPair hM φ a α (.single f) β₁
    (chainOfList g₁ [(β₂, g₂), (β₃, g₃)]) []
  simpa only [exampleIteratedThreeInput_def, exampleIteratedThreeStep1Left_def,
    exampleIteratedThreeStep1Right_def, rewriteBranchPairLeft_def, rewriteBranchPairRight_def,
    DecoratedTree.label_single, DecoratedTree.branches_single, List.nil_append,
    DecoratedTree.chainOfList_cons, DecoratedTree.label_node, DecoratedTree.branches_node,
    List.cons_append, Multiset.insert_eq_cons, DecoratedForest.evalWith_cons,
    DecoratedForest.evalWith_singleton] using h

/-- Iteration $2$ evaluation identity reducing `exampleIteratedThreeStep1Right` at `[0]`. -/
theorem evalWith_exampleIteratedThreeStep1Right_eq_step2
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    (exampleIteratedThreeStep1Right τ a f g₁ g₂ g₃ α β₁ β₂ β₃).evalWith φ.toRingHom P =
      (exampleIteratedThreeStep2Mid τ a f g₁ g₂ g₃ α β₁ β₂ β₃).evalWith φ.toRingHom P +
        (exampleIteratedThreeStep2Right τ a f g₁ g₂ g₃ α β₁ β₂ β₃).evalWith φ.toRingHom P := by
  have h := evalWith_replaceAt_rewriteBranchPair hM φ
    (T := exampleIteratedThreeStep1Right τ a f g₁ g₂ g₃ α β₁ β₂ β₃) (p := [0])
    (x := (↑(τ α)⁻¹ : A) • g₁) (α₁ := α) (c₁ := .single f) (α₂ := β₂)
    (c₂ := chainOfList g₂ [(β₃, g₃)]) (rest := []) rfl
  simpa only [exampleIteratedThreeStep1Right_def, exampleIteratedThreeStep2Mid_def,
    exampleIteratedThreeStep2Right_def, DecoratedTree.replaceAt_cons, List.getElem?_cons_zero,
    DecoratedTree.replaceAt_nil, List.set_cons_zero, rewriteBranchPairLeft_def,
    rewriteBranchPairRight_def, DecoratedTree.label_single, DecoratedTree.branches_single,
    List.nil_append, DecoratedTree.chainOfList_cons, DecoratedTree.chainOfList_nil,
    DecoratedTree.single_def, DecoratedTree.label_node, DecoratedTree.branches_node,
    List.cons_append, ← mul_smul, mul_comm (↑(τ β₂) : A) (↑(τ α)⁻¹ : A), Units.mul_inv,
    one_smul] using h

/-- Iteration $3$ evaluation identity reducing `exampleIteratedThreeStep2Right` at `[0, 0]`. -/
theorem evalWith_exampleIteratedThreeStep2Right_eq
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    (exampleIteratedThreeStep2Right τ a f g₁ g₂ g₃ α β₁ β₂ β₃).evalWith φ.toRingHom P =
      (chainOfList ((↑(τ α) : A) • a)
          [(β₁, g₁), (β₂, ((↑(τ α)⁻¹ : A) * (↑(τ β₃) : A)) • g₂), (α, (↑(τ β₃)⁻¹ : A) • f),
           (β₃, g₃)]).evalWith φ.toRingHom P +
        (chainOfList ((↑(τ α) : A) • a)
          [(β₁, g₁), (β₂, g₂), (β₃, (↑(τ α)⁻¹ : A) • g₃), (α, f)]).evalWith φ.toRingHom P := by
  have h := evalWith_replaceAt_rewriteBranchPair hM φ
    (T := exampleIteratedThreeStep2Right τ a f g₁ g₂ g₃ α β₁ β₂ β₃) (p := [0, 0])
    (x := (↑(τ α)⁻¹ : A) • g₂) (α₁ := α) (c₁ := .single f) (α₂ := β₃) (c₂ := .single g₃)
    (rest := []) rfl
  simpa only [exampleIteratedThreeStep2Right_def, DecoratedTree.replaceAt_cons,
    List.getElem?_cons_zero, DecoratedTree.replaceAt_nil, List.set_cons_zero,
    rewriteBranchPairLeft_def, rewriteBranchPairRight_def, DecoratedTree.label_single,
    DecoratedTree.branches_single, DecoratedTree.label_node, DecoratedTree.branches_node,
    List.nil_append, List.cons_append, DecoratedTree.single_def, DecoratedTree.chainOfList_cons,
    DecoratedTree.chainOfList_nil, ← mul_smul, mul_comm (↑(τ β₃) : A) (↑(τ α)⁻¹ : A),
    Units.mul_inv, one_smul] using h

/-- End-to-end evaluation identity for the length-$3$ iterated wye reduction. -/
theorem evalWith_exampleIteratedThreeInput_eq_output
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g₁ g₂ g₃ : B) (α β₁ β₂ β₃ : Ω) :
    (exampleIteratedThreeInput a f g₁ g₂ g₃ α β₁ β₂ β₃).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        (exampleIteratedThreeOutput τ a f g₁ g₂ g₃ α β₁ β₂ β₃) := by
  rw [evalWith_exampleIteratedThreeInput_eq_step1 hM φ, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton,
    evalWith_exampleIteratedThreeStep1Right_eq_step2 hM φ,
    evalWith_exampleIteratedThreeStep2Right_eq hM φ, exampleIteratedThreeOutput_def,
    Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton]

end

section
variable {Υ Ω : Type*}

/-- Forest equivalence for iteration $1$ of the length-$3$ iterated wye reduction. -/
theorem forestEquivalent_exampleIteratedThree_step1 (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (a f g₁ g₂ g₃ : MvPolynomial Υ C(ℝ, ℝ))
    (α β₁ β₂ β₃ : Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
      {exampleIteratedThreeInput a f g₁ g₂ g₃ α β₁ β₂ β₃}
      {exampleIteratedThreeStep1Left (fun ω ↦ separableTwist (k ω) (hk ω))
          a f g₁ g₂ g₃ α β₁ β₂ β₃,
       exampleIteratedThreeStep1Right (fun ω ↦ separableTwist (k ω) (hk ω))
          a f g₁ g₂ g₃ α β₁ β₂ β₃} :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    rw [DecoratedForest.evalWith_singleton]
    exact evalWith_exampleIteratedThreeInput_eq_step1
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
      (MvPolynomial.aeval u) a f g₁ g₂ g₃ α β₁ β₂ β₃

/-- Forest equivalence for iteration $2$ of the length-$3$ iterated wye reduction. -/
theorem forestEquivalent_exampleIteratedThree_step2 (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (a f g₁ g₂ g₃ : MvPolynomial Υ C(ℝ, ℝ))
    (α β₁ β₂ β₃ : Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
      {exampleIteratedThreeStep1Left (fun ω ↦ separableTwist (k ω) (hk ω))
          a f g₁ g₂ g₃ α β₁ β₂ β₃,
       exampleIteratedThreeStep1Right (fun ω ↦ separableTwist (k ω) (hk ω))
          a f g₁ g₂ g₃ α β₁ β₂ β₃}
      {exampleIteratedThreeStep1Left (fun ω ↦ separableTwist (k ω) (hk ω))
          a f g₁ g₂ g₃ α β₁ β₂ β₃,
       exampleIteratedThreeStep2Mid (fun ω ↦ separableTwist (k ω) (hk ω))
          a f g₁ g₂ g₃ α β₁ β₂ β₃,
       exampleIteratedThreeStep2Right (fun ω ↦ separableTwist (k ω) (hk ω))
          a f g₁ g₂ g₃ α β₁ β₂ β₃} :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    simp only [Multiset.insert_eq_cons, DecoratedForest.evalWith_cons,
      DecoratedForest.evalWith_singleton]
    rw [evalWith_exampleIteratedThreeStep1Right_eq_step2
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)]

/-- End-to-end forest equivalence in $\mathfrak{E}(\Omega)$ for the length-$3$ reduction. -/
theorem forestEquivalent_exampleIteratedThree (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (a f g₁ g₂ g₃ : MvPolynomial Υ C(ℝ, ℝ))
    (α β₁ β₂ β₃ : Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω))
      {exampleIteratedThreeInput a f g₁ g₂ g₃ α β₁ β₂ β₃}
      (exampleIteratedThreeOutput (fun ω ↦ separableTwist (k ω) (hk ω))
        a f g₁ g₂ g₃ α β₁ β₂ β₃) :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    rw [DecoratedForest.evalWith_singleton]
    exact evalWith_exampleIteratedThreeInput_eq_output
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
      (MvPolynomial.aeval u) a f g₁ g₂ g₃ α β₁ β₂ β₃

end

/-- Sharp algebraic repair of the four-term identity in Example 2 (`main.tex:864`), retaining the
factor $a$ in the fourth term. -/
theorem exampleIteratedThree_operator_eq {R A Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A}
    (hM : IsMatchingTwistedRotaBaxter τ P) (a f g₁ g₂ g₃ : A) (α β₁ β₂ β₃ : Ω) :
    a * P α f * P β₁ (g₁ * P β₂ (g₂ * P β₃ g₃)) =
      ↑(τ β₁) * a * P α (↑(τ β₁)⁻¹ * f * P β₁ (g₁ * P β₂ (g₂ * P β₃ g₃))) +
        ↑(τ α) * a *
          P β₁ (↑(τ α)⁻¹ * g₁ * ↑(τ β₂) * P α (↑(τ β₂)⁻¹ * f * P β₂ (g₂ * P β₃ g₃))) +
        ↑(τ α) * a *
          P β₁ (g₁ * P β₂ (↑(τ α)⁻¹ * g₂ * ↑(τ β₃) * P α (↑(τ β₃)⁻¹ * f * P β₃ g₃))) +
        ↑(τ α) * a * P β₁ (g₁ * P β₂ (g₂ * P β₃ (↑(τ α)⁻¹ * g₃ * P α f))) := by
  have hev := evalWith_exampleIteratedThreeInput_eq_output hM (AlgHom.id A A) a f g₁ g₂ g₃
    α β₁ β₂ β₃
  simp only [exampleIteratedThreeInput_def, exampleIteratedThreeOutput_def,
    exampleIteratedThreeStep1Left_def, exampleIteratedThreeStep2Mid_def, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton,
    DecoratedTree.chainOfList_cons, DecoratedTree.chainOfList_nil, DecoratedTree.evalWith_node,
    DecoratedTree.single_def, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.id_apply, smul_eq_mul, mul_one] at hev
  rw [mul_assoc a (P α f), hev, mul_right_comm (↑(τ α)⁻¹ : A) (↑(τ β₂) : A) g₁,
    mul_right_comm (↑(τ α)⁻¹ : A) (↑(τ β₃) : A) g₂, add_assoc, add_assoc]

/-- Case-1 disproof of the four-term identity at `main.tex:864` omitting the factor $a$ from the
fourth term, under all standing paper hypotheses: subtracting the first three terms via
`exampleIteratedThree_operator_eq` at $k = 1$, $h = 1$, $a = 2$, $f = g_1 = g_2 = g_3 = 1$, $x = 1$
yields $\frac{2}{24} = \frac{1}{24}$, contradiction. -/
theorem not_exampleIteratedThree_omitted_a_eq :
    ¬ ∀ (k h : Unit → C(ℝ, ℝ)) (hk : ∀ (ω : Unit) (x : ℝ), k ω x ≠ 0)
        (a f g₁ g₂ g₃ : C(ℝ, ℝ)) (α β₁ β₂ β₃ : Unit),
        let P := fun ω ↦ volterraOp (separableKernel (k ω) (h ω))
        let τ := fun ω ↦ separableTwist (k ω) (hk ω)
        a * P α f * P β₁ (g₁ * P β₂ (g₂ * P β₃ g₃)) =
          ↑(τ β₁) * a * P α (↑(τ β₁)⁻¹ * f * P β₁ (g₁ * P β₂ (g₂ * P β₃ g₃))) +
            ↑(τ α) * a *
              P β₁ (↑(τ α)⁻¹ * g₁ * ↑(τ β₂) * P α (↑(τ β₂)⁻¹ * f * P β₂ (g₂ * P β₃ g₃))) +
            ↑(τ α) * a *
              P β₁ (g₁ * P β₂ (↑(τ α)⁻¹ * g₂ * ↑(τ β₃) * P α (↑(τ β₃)⁻¹ * f * P β₃ g₃))) +
            ↑(τ α) * P β₁ (g₁ * P β₂ (g₂ * P β₃ (↑(τ α)⁻¹ * g₃ * P α f))) := by
  intro hEq
  let k : Unit → C(ℝ, ℝ) := fun _ ↦ 1
  let h : Unit → C(ℝ, ℝ) := fun _ ↦ 1
  let hk : ∀ (ω : Unit) (x : ℝ), k ω x ≠ 0 := fun _ _ ↦ one_ne_zero
  let P : Unit → C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) := fun ω ↦ volterraOp (separableKernel (k ω) (h ω))
  have hM := isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk
  have htrue := exampleIteratedThree_operator_eq hM (2 : C(ℝ, ℝ)) 1 1 1 1 () () () ()
  have hfalse := hEq k h hk 2 1 1 1 1 () () () ()
  dsimp only at hfalse
  have hfourth :
      (↑(separableTwist (k ()) (hk ())) : C(ℝ, ℝ)) * (2 : C(ℝ, ℝ)) *
          P () (1 * P () (1 * P () (↑(separableTwist (k ()) (hk ()))⁻¹ * 1 * P () 1))) =
        (↑(separableTwist (k ()) (hk ())) : C(ℝ, ℝ)) *
          P () (1 * P () (1 * P () (↑(separableTwist (k ()) (hk ()))⁻¹ * 1 * P () 1))) :=
    add_left_cancel (htrue.symm.trans hfalse)
  have hP_eq : ∀ u : C(ℝ, ℝ), P () u = standardVolterraOp u := fun u ↦ by
    simp only [P, volterraOp_separableKernel, k, h, one_mul]
  have hp1 : ∀ t : ℝ, P () 1 t = t := fun t ↦ by
    rw [hP_eq, standardVolterraOp_const_mul_pow 1 0 1 (fun _ ↦ by simp)]
    norm_num
  have hp2 : ∀ t : ℝ, P () (P () 1) t = (1 / 2 : ℝ) * t ^ 2 := fun t ↦ by
    rw [hP_eq, standardVolterraOp_const_mul_pow 1 1 (P () 1)
      (fun s ↦ by rw [hp1 s, one_mul, pow_one])]
    norm_num
  have hp3 : ∀ t : ℝ, P () (P () (P () 1)) t = (1 / 6 : ℝ) * t ^ 3 := fun t ↦ by
    rw [hP_eq, standardVolterraOp_const_mul_pow (1 / 2) 2 (P () (P () 1)) (fun s ↦ hp2 s)]
    norm_num
  have hp4 : ∀ t : ℝ, P () (P () (P () (P () 1))) t = (1 / 24 : ℝ) * t ^ 4 := fun t ↦ by
    rw [hP_eq, standardVolterraOp_const_mul_pow (1 / 6) 3 (P () (P () (P () 1))) (fun s ↦ hp3 s)]
    norm_num
  have hτ : (↑(separableTwist (k ()) (hk ())) : C(ℝ, ℝ)) = 1 := by
    ext t; simp [k]
  have hτinv : (↑(separableTwist (k ()) (hk ()))⁻¹ : C(ℝ, ℝ)) = 1 := by
    ext t; simp [k]
  rw [hτ, hτinv] at hfourth
  simp only [one_mul] at hfourth
  have hpt := DFunLike.congr_fun hfourth 1
  change (2 : ℝ) * P () (P () (P () (P () 1))) 1 = P () (P () (P () (P () 1))) 1 at hpt
  rw [hp4 1] at hpt
  norm_num at hpt

end ExampleIteratedThree

end Papers.arxiv_2301_08308
