module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Gustavson and Sarah Rosen,
   "A Reduction Algorithm for Volterra Integral Equations", arXiv:2301.08308 (v1),
   https://arxiv.org/abs/2301.08308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2301_08308.ReductionExamples

/-!
# Multi-Branch and Nested Branching Reduction Examples (Examples 3 and 4)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
two remaining concrete operator-linear reduction examples from Section 5 of Gustavson and Rosen,
*"A Reduction Algorithm for Volterra Integral Equations"* (`arXiv:2301.08308v1`):

1. **Three-branch star tree reduction (`main.tex` lines 870–985)**:
   - Input tree `exampleThreeBranchInput`, first-iteration trees `exampleThreeBranchStep1Left`
     and `exampleThreeBranchStep1Right`, and six-chain operator-linear output forest
     `exampleThreeBranchOutput`.
   - Branchlessness (`isBranchless_of_mem_exampleThreeBranchOutput`), step-1 and end-to-end
     evaluation identities (`evalWith_exampleThreeBranchInput_eq_step1`,
     `evalWith_exampleThreeBranchInput_eq_output`), forest equivalences in $\mathfrak{E}(\Omega)$
     (`forestEquivalent_exampleThreeBranch_step1`, `forestEquivalent_exampleThreeBranch`), and
     the explicit six-term operator identity (`exampleThreeBranch_operator_eq`).
2. **Five-vertex nested branching tree reduction (`main.tex` lines 987–1138)**:
   - Input tree `exampleNestedFiveInput`, first-iteration trees `exampleNestedFiveStep1Left`
     and `exampleNestedFiveStep1Right`, and eight-chain operator-linear output forest
     `exampleNestedFiveOutput`.
   - Branchlessness (`isBranchless_of_mem_exampleNestedFiveOutput`), step-1 and end-to-end
     evaluation identities (`evalWith_exampleNestedFiveInput_eq_step1`,
     `evalWith_exampleNestedFiveInput_eq_output`, `eval_exampleNestedFiveInput_eq_output`),
     forest equivalences in $\mathfrak{E}(\Omega)$ (`forestEquivalent_exampleNestedFive_step1`,
     `forestEquivalent_exampleNestedFive`), and the explicit eight-term operator identity
     (`exampleNestedFive_operator_eq`).
-/

public section

namespace Papers.arxiv_2301_08308

open DecoratedTree (chainOfList)

private lemma evalWith_node_two_swap {R A B Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] [CommRing B]
    (φ : B →+* A) (P : Ω → A →ₗ[R] A) (b : B) (ω₁ ω₂ : Ω) (c₁ c₂ : DecoratedTree B Ω) :
    (DecoratedTree.node b [(ω₁, c₁), (ω₂, c₂)]).evalWith φ P =
      (DecoratedTree.node b [(ω₂, c₂), (ω₁, c₁)]).evalWith φ P := by
  simp only [DecoratedTree.evalWith_node, List.map_cons, List.prod_cons, List.map_nil,
    List.prod_nil]
  ring

/-! ### 1. Three-Branch Star Tree Reduction Example (`main.tex` lines 870–985) -/

section ExampleThreeBranch

/-- Input three-branch star tree representing $a P_\alpha(f) P_\beta(g) P_\gamma(h)$. -/
@[expose] def exampleThreeBranchInput {B Ω : Type*} (a f g h : B) (α β γ : Ω) :
    DecoratedTree B Ω :=
  .node a [(α, .single f), (β, .single g), (γ, .single h)]

/-- Definitional equation for `exampleThreeBranchInput`. -/
theorem exampleThreeBranchInput_def {B Ω : Type*} (a f g h : B) (α β γ : Ω) :
    exampleThreeBranchInput a f g h α β γ =
      .node a [(α, .single f), (β, .single g), (γ, .single h)] := rfl

section
variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- First-iteration left output tree of the three-branch star reduction. -/
@[expose] def exampleThreeBranchStep1Left (τ : Ω → Aˣ) (a f g h : B) (α β γ : Ω) :
    DecoratedTree B Ω :=
  .node ((↑(τ β) : A) • a) [(α, chainOfList ((↑(τ β)⁻¹ : A) • f) [(β, g)]), (γ, .single h)]

/-- Definitional equation for `exampleThreeBranchStep1Left`. -/
theorem exampleThreeBranchStep1Left_def (τ : Ω → Aˣ) (a f g h : B) (α β γ : Ω) :
    exampleThreeBranchStep1Left τ a f g h α β γ =
      .node ((↑(τ β) : A) • a)
        [(α, chainOfList ((↑(τ β)⁻¹ : A) • f) [(β, g)]), (γ, .single h)] := rfl

/-- First-iteration right output tree of the three-branch star reduction. -/
@[expose] def exampleThreeBranchStep1Right (τ : Ω → Aˣ) (a f g h : B) (α β γ : Ω) :
    DecoratedTree B Ω :=
  .node ((↑(τ α) : A) • a) [(β, chainOfList ((↑(τ α)⁻¹ : A) • g) [(α, f)]), (γ, .single h)]

/-- Definitional equation for `exampleThreeBranchStep1Right`. -/
theorem exampleThreeBranchStep1Right_def (τ : Ω → Aˣ) (a f g h : B) (α β γ : Ω) :
    exampleThreeBranchStep1Right τ a f g h α β γ =
      .node ((↑(τ α) : A) • a)
        [(β, chainOfList ((↑(τ α)⁻¹ : A) • g) [(α, f)]), (γ, .single h)] := rfl

/-- Six-chain operator-linear output forest of the three-branch star reduction. -/
@[expose] def exampleThreeBranchOutput (τ : Ω → Aˣ) (a f g h : B) (α β γ : Ω) :
    DecoratedForest B Ω :=
  {chainOfList (((↑(τ α) : A) * (↑(τ β) : A)) • a)
     [(γ, (↑(τ α)⁻¹ : A) • h), (α, (↑(τ β)⁻¹ : A) • f), (β, g)],
   chainOfList (((↑(τ γ) : A) * (↑(τ β) : A)) • a)
     [(α, (↑(τ γ)⁻¹ : A) • f), (γ, (↑(τ β)⁻¹ : A) • h), (β, g)],
   chainOfList (((↑(τ γ) : A) * (↑(τ β) : A)) • a)
     [(α, (↑(τ β)⁻¹ : A) • f), (β, (↑(τ γ)⁻¹ : A) • g), (γ, h)],
   chainOfList (((↑(τ β) : A) * (↑(τ α) : A)) • a)
     [(γ, (↑(τ β)⁻¹ : A) • h), (β, (↑(τ α)⁻¹ : A) • g), (α, f)],
   chainOfList (((↑(τ γ) : A) * (↑(τ α) : A)) • a)
     [(β, (↑(τ γ)⁻¹ : A) • g), (γ, (↑(τ α)⁻¹ : A) • h), (α, f)],
   chainOfList (((↑(τ γ) : A) * (↑(τ α) : A)) • a)
     [(β, (↑(τ α)⁻¹ : A) • g), (α, (↑(τ γ)⁻¹ : A) • f), (γ, h)]}

/-- Definitional equation for `exampleThreeBranchOutput`. -/
theorem exampleThreeBranchOutput_def (τ : Ω → Aˣ) (a f g h : B) (α β γ : Ω) :
    exampleThreeBranchOutput τ a f g h α β γ =
      {chainOfList (((↑(τ α) : A) * (↑(τ β) : A)) • a)
         [(γ, (↑(τ α)⁻¹ : A) • h), (α, (↑(τ β)⁻¹ : A) • f), (β, g)],
       chainOfList (((↑(τ γ) : A) * (↑(τ β) : A)) • a)
         [(α, (↑(τ γ)⁻¹ : A) • f), (γ, (↑(τ β)⁻¹ : A) • h), (β, g)],
       chainOfList (((↑(τ γ) : A) * (↑(τ β) : A)) • a)
         [(α, (↑(τ β)⁻¹ : A) • f), (β, (↑(τ γ)⁻¹ : A) • g), (γ, h)],
       chainOfList (((↑(τ β) : A) * (↑(τ α) : A)) • a)
         [(γ, (↑(τ β)⁻¹ : A) • h), (β, (↑(τ α)⁻¹ : A) • g), (α, f)],
       chainOfList (((↑(τ γ) : A) * (↑(τ α) : A)) • a)
         [(β, (↑(τ γ)⁻¹ : A) • g), (γ, (↑(τ α)⁻¹ : A) • h), (α, f)],
       chainOfList (((↑(τ γ) : A) * (↑(τ α) : A)) • a)
         [(β, (↑(τ α)⁻¹ : A) • g), (α, (↑(τ γ)⁻¹ : A) • f), (γ, h)]} := rfl

/-- Every tree in `exampleThreeBranchOutput` is branchless. -/
theorem isBranchless_of_mem_exampleThreeBranchOutput (τ : Ω → Aˣ) (a f g h : B) (α β γ : Ω)
    {T : DecoratedTree B Ω} (hT : T ∈ exampleThreeBranchOutput τ a f g h α β γ) :
    T.IsBranchless := by
  rw [exampleThreeBranchOutput_def] at hT
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact DecoratedTree.isBranchless_chainOfList _ _

end

section
variable {R A B Ω : Type*}
  [CommSemiring R] [CommRing A] [Module R A] [CommRing B] [Algebra A B]

/-- Iteration $1$ evaluation identity for the three-branch star reduction. -/
theorem evalWith_exampleThreeBranchInput_eq_step1
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g h : B) (α β γ : Ω) :
    (exampleThreeBranchInput a f g h α β γ).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        {exampleThreeBranchStep1Left τ a f g h α β γ,
         exampleThreeBranchStep1Right τ a f g h α β γ} := by
  have heq := evalWith_node_eq_add_rewriteBranchPair hM φ a α (.single f) β (.single g)
    [(γ, .single h)]
  simpa only [exampleThreeBranchInput_def, exampleThreeBranchStep1Left_def,
    exampleThreeBranchStep1Right_def, rewriteBranchPairLeft_def, rewriteBranchPairRight_def,
    DecoratedTree.label_single, DecoratedTree.branches_single, List.nil_append, List.cons_append,
    DecoratedTree.chainOfList_cons, DecoratedTree.chainOfList_nil, DecoratedTree.single_def,
    DecoratedTree.label_node, DecoratedTree.branches_node, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton] using heq

/-- End-to-end evaluation identity for the three-branch star reduction. -/
theorem evalWith_exampleThreeBranchInput_eq_output
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (a f g h : B) (α β γ : Ω) :
    (exampleThreeBranchInput a f g h α β γ).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P (exampleThreeBranchOutput τ a f g h α β γ) := by
  have hL : (exampleThreeBranchStep1Left τ a f g h α β γ).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        (exampleIteratedTwoOutput τ ((↑(τ β) : A) • a) h ((↑(τ β)⁻¹ : A) • f) g γ α β) := by
    rw [exampleThreeBranchStep1Left_def, evalWith_node_two_swap, ← exampleIteratedTwoInput_def]
    exact evalWith_exampleIteratedTwoInput_eq_output hM φ _ _ _ _ _ _ _
  have hR : (exampleThreeBranchStep1Right τ a f g h α β γ).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        (exampleIteratedTwoOutput τ ((↑(τ α) : A) • a) h ((↑(τ α)⁻¹ : A) • g) f γ β α) := by
    rw [exampleThreeBranchStep1Right_def, evalWith_node_two_swap, ← exampleIteratedTwoInput_def]
    exact evalWith_exampleIteratedTwoInput_eq_output hM φ _ _ _ _ _ _ _
  rw [evalWith_exampleThreeBranchInput_eq_step1 hM φ, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton, hL, hR,
    exampleThreeBranchOutput_def]
  simp only [exampleIteratedTwoOutput_def, Multiset.insert_eq_cons, DecoratedForest.evalWith_cons,
    DecoratedForest.evalWith_singleton, ← mul_smul, mul_assoc, Units.mul_inv, mul_one, add_assoc]

end

section
variable {Υ Ω : Type*}

/-- Forest equivalence for iteration $1$ of the three-branch star reduction. -/
theorem forestEquivalent_exampleThreeBranch_step1 (k h0 : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (a f g h : MvPolynomial Υ C(ℝ, ℝ)) (α β γ : Ω) :
    DecoratedForest.ForestEquivalent
      (fun ω ↦ separableKernel (k ω) (h0 ω))
      {exampleThreeBranchInput a f g h α β γ}
      {exampleThreeBranchStep1Left (fun ω ↦ separableTwist (k ω) (hk ω))
          a f g h α β γ,
       exampleThreeBranchStep1Right (fun ω ↦ separableTwist (k ω) (hk ω))
          a f g h α β γ} :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    rw [DecoratedForest.evalWith_singleton]
    exact evalWith_exampleThreeBranchInput_eq_step1
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h0 hk)
      (MvPolynomial.aeval u) a f g h α β γ

/-- End-to-end forest equivalence in $\mathfrak{E}(\Omega)$ for the three-branch star
reduction. -/
theorem forestEquivalent_exampleThreeBranch (k h0 : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (a f g h : MvPolynomial Υ C(ℝ, ℝ)) (α β γ : Ω) :
    DecoratedForest.ForestEquivalent
      (fun ω ↦ separableKernel (k ω) (h0 ω))
      {exampleThreeBranchInput a f g h α β γ}
      (exampleThreeBranchOutput (fun ω ↦ separableTwist (k ω) (hk ω))
        a f g h α β γ) :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    rw [DecoratedForest.evalWith_singleton]
    exact evalWith_exampleThreeBranchInput_eq_output
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h0 hk)
      (MvPolynomial.aeval u) a f g h α β γ

end

/-- Explicit six-term operator identity in `A` for the three-branch star reduction. -/
theorem exampleThreeBranch_operator_eq {R A Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A}
    (hM : IsMatchingTwistedRotaBaxter τ P) (a f g h : A) (α β γ : Ω) :
    a * P α f * P β g * P γ h =
      ↑(τ α) * ↑(τ β) * a * P γ (↑(τ α)⁻¹ * h * P α (↑(τ β)⁻¹ * f * P β g)) +
        ↑(τ γ) * ↑(τ β) * a * P α (↑(τ γ)⁻¹ * f * P γ (↑(τ β)⁻¹ * h * P β g)) +
        ↑(τ γ) * ↑(τ β) * a * P α (↑(τ β)⁻¹ * f * P β (↑(τ γ)⁻¹ * g * P γ h)) +
        ↑(τ β) * ↑(τ α) * a * P γ (↑(τ β)⁻¹ * h * P β (↑(τ α)⁻¹ * g * P α f)) +
        ↑(τ γ) * ↑(τ α) * a * P β (↑(τ γ)⁻¹ * g * P γ (↑(τ α)⁻¹ * h * P α f)) +
        ↑(τ γ) * ↑(τ α) * a * P β (↑(τ α)⁻¹ * g * P α (↑(τ γ)⁻¹ * f * P γ h)) := by
  have hev := evalWith_exampleThreeBranchInput_eq_output hM (AlgHom.id A A) a f g h α β γ
  simp only [exampleThreeBranchInput_def, exampleThreeBranchOutput_def, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton,
    DecoratedTree.chainOfList_cons, DecoratedTree.chainOfList_nil, DecoratedTree.evalWith_node,
    DecoratedTree.single_def, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.id_apply, smul_eq_mul, mul_one] at hev
  calc a * P α f * P β g * P γ h
      = a * (P α f * (P β g * P γ h)) := by ring
    _ = _ := by rw [hev]; ring

end ExampleThreeBranch

/-! ### 2. Five-Vertex Nested Branching Tree Reduction Example (`main.tex` lines 987–1138) -/

section ExampleNestedFive

/-- Input five-vertex nested branching tree representing
$f_1 P_\alpha(f_2 P_\gamma(f_4) P_\delta(f_5)) P_\beta(f_3)$. -/
@[expose] def exampleNestedFiveInput {B Ω : Type*} (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    DecoratedTree B Ω :=
  .node f₁ [(α, .node f₂ [(γ, .single f₄), (δ, .single f₅)]), (β, .single f₃)]

/-- Definitional equation for `exampleNestedFiveInput`. -/
theorem exampleNestedFiveInput_def {B Ω : Type*} (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    exampleNestedFiveInput f₁ f₂ f₃ f₄ f₅ α β γ δ =
      .node f₁ [(α, .node f₂ [(γ, .single f₄), (δ, .single f₅)]), (β, .single f₃)] := rfl

section
variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- First-iteration left output tree reducing the deepest branching point `f₂`. -/
@[expose] def exampleNestedFiveStep1Left (τ : Ω → Aˣ) (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    DecoratedTree B Ω :=
  .node f₁ [(α, chainOfList ((↑(τ δ) : A) • f₂) [(γ, (↑(τ δ)⁻¹ : A) • f₄), (δ, f₅)]),
    (β, .single f₃)]

/-- Definitional equation for `exampleNestedFiveStep1Left`. -/
theorem exampleNestedFiveStep1Left_def (τ : Ω → Aˣ) (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    exampleNestedFiveStep1Left τ f₁ f₂ f₃ f₄ f₅ α β γ δ =
      .node f₁ [(α, chainOfList ((↑(τ δ) : A) • f₂) [(γ, (↑(τ δ)⁻¹ : A) • f₄), (δ, f₅)]),
        (β, .single f₃)] := rfl

/-- First-iteration right output tree reducing the deepest branching point `f₂`. -/
@[expose] def exampleNestedFiveStep1Right (τ : Ω → Aˣ) (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    DecoratedTree B Ω :=
  .node f₁ [(α, chainOfList ((↑(τ γ) : A) • f₂) [(δ, (↑(τ γ)⁻¹ : A) • f₅), (γ, f₄)]),
    (β, .single f₃)]

/-- Definitional equation for `exampleNestedFiveStep1Right`. -/
theorem exampleNestedFiveStep1Right_def (τ : Ω → Aˣ) (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    exampleNestedFiveStep1Right τ f₁ f₂ f₃ f₄ f₅ α β γ δ =
      .node f₁ [(α, chainOfList ((↑(τ γ) : A) • f₂) [(δ, (↑(τ γ)⁻¹ : A) • f₅), (γ, f₄)]),
        (β, .single f₃)] := rfl

/-- Eight-chain operator-linear output forest of the five-vertex nested branching reduction. -/
@[expose] def exampleNestedFiveOutput (τ : Ω → Aˣ) (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    DecoratedForest B Ω :=
  {chainOfList ((↑(τ α) : A) • f₁)
     [(β, (↑(τ α)⁻¹ : A) • f₃), (α, (↑(τ δ) : A) • f₂), (γ, (↑(τ δ)⁻¹ : A) • f₄), (δ, f₅)],
   chainOfList ((↑(τ β) : A) • f₁)
     [(α, ((↑(τ β)⁻¹ : A) * (↑(τ δ) : A) * (↑(τ γ) : A)) • f₂),
      (β, (↑(τ γ)⁻¹ : A) • f₃), (γ, (↑(τ δ)⁻¹ : A) • f₄), (δ, f₅)],
   chainOfList ((↑(τ β) : A) • f₁)
     [(α, (↑(τ δ) : A) • f₂), (γ, (↑(τ β)⁻¹ : A) • f₄), (β, (↑(τ δ)⁻¹ : A) • f₃), (δ, f₅)],
   chainOfList ((↑(τ β) : A) • f₁)
     [(α, (↑(τ δ) : A) • f₂), (γ, (↑(τ δ)⁻¹ : A) • f₄), (δ, (↑(τ β)⁻¹ : A) • f₅), (β, f₃)],
   chainOfList ((↑(τ α) : A) • f₁)
     [(β, (↑(τ α)⁻¹ : A) • f₃), (α, (↑(τ γ) : A) • f₂), (δ, (↑(τ γ)⁻¹ : A) • f₅), (γ, f₄)],
   chainOfList ((↑(τ β) : A) • f₁)
     [(α, ((↑(τ β)⁻¹ : A) * (↑(τ γ) : A) * (↑(τ δ) : A)) • f₂),
      (β, (↑(τ δ)⁻¹ : A) • f₃), (δ, (↑(τ γ)⁻¹ : A) • f₅), (γ, f₄)],
   chainOfList ((↑(τ β) : A) • f₁)
     [(α, (↑(τ γ) : A) • f₂), (δ, (↑(τ β)⁻¹ : A) • f₅), (β, (↑(τ γ)⁻¹ : A) • f₃), (γ, f₄)],
   chainOfList ((↑(τ β) : A) • f₁)
     [(α, (↑(τ γ) : A) • f₂), (δ, (↑(τ γ)⁻¹ : A) • f₅), (γ, (↑(τ β)⁻¹ : A) • f₄), (β, f₃)]}

/-- Definitional equation for `exampleNestedFiveOutput`. -/
theorem exampleNestedFiveOutput_def (τ : Ω → Aˣ) (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    exampleNestedFiveOutput τ f₁ f₂ f₃ f₄ f₅ α β γ δ =
      {chainOfList ((↑(τ α) : A) • f₁)
         [(β, (↑(τ α)⁻¹ : A) • f₃), (α, (↑(τ δ) : A) • f₂), (γ, (↑(τ δ)⁻¹ : A) • f₄), (δ, f₅)],
       chainOfList ((↑(τ β) : A) • f₁)
         [(α, ((↑(τ β)⁻¹ : A) * (↑(τ δ) : A) * (↑(τ γ) : A)) • f₂),
          (β, (↑(τ γ)⁻¹ : A) • f₃), (γ, (↑(τ δ)⁻¹ : A) • f₄), (δ, f₅)],
       chainOfList ((↑(τ β) : A) • f₁)
         [(α, (↑(τ δ) : A) • f₂), (γ, (↑(τ β)⁻¹ : A) • f₄), (β, (↑(τ δ)⁻¹ : A) • f₃), (δ, f₅)],
       chainOfList ((↑(τ β) : A) • f₁)
         [(α, (↑(τ δ) : A) • f₂), (γ, (↑(τ δ)⁻¹ : A) • f₄), (δ, (↑(τ β)⁻¹ : A) • f₅), (β, f₃)],
       chainOfList ((↑(τ α) : A) • f₁)
         [(β, (↑(τ α)⁻¹ : A) • f₃), (α, (↑(τ γ) : A) • f₂), (δ, (↑(τ γ)⁻¹ : A) • f₅), (γ, f₄)],
       chainOfList ((↑(τ β) : A) • f₁)
         [(α, ((↑(τ β)⁻¹ : A) * (↑(τ γ) : A) * (↑(τ δ) : A)) • f₂),
          (β, (↑(τ δ)⁻¹ : A) • f₃), (δ, (↑(τ γ)⁻¹ : A) • f₅), (γ, f₄)],
       chainOfList ((↑(τ β) : A) • f₁)
         [(α, (↑(τ γ) : A) • f₂), (δ, (↑(τ β)⁻¹ : A) • f₅), (β, (↑(τ γ)⁻¹ : A) • f₃), (γ, f₄)],
       chainOfList ((↑(τ β) : A) • f₁)
         [(α, (↑(τ γ) : A) • f₂), (δ, (↑(τ γ)⁻¹ : A) • f₅), (γ, (↑(τ β)⁻¹ : A) • f₄),
          (β, f₃)]} := rfl

/-- Every tree in `exampleNestedFiveOutput` is branchless. -/
theorem isBranchless_of_mem_exampleNestedFiveOutput (τ : Ω → Aˣ) (f₁ f₂ f₃ f₄ f₅ : B)
    (α β γ δ : Ω) {T : DecoratedTree B Ω}
    (hT : T ∈ exampleNestedFiveOutput τ f₁ f₂ f₃ f₄ f₅ α β γ δ) : T.IsBranchless := by
  rw [exampleNestedFiveOutput_def] at hT
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact DecoratedTree.isBranchless_chainOfList _ _

end

section
variable {R A B Ω : Type*}
  [CommSemiring R] [CommRing A] [Module R A] [CommRing B] [Algebra A B]

/-- Iteration $1$ evaluation identity for the five-vertex nested branching reduction. -/
theorem evalWith_exampleNestedFiveInput_eq_step1
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    (exampleNestedFiveInput f₁ f₂ f₃ f₄ f₅ α β γ δ).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        {exampleNestedFiveStep1Left τ f₁ f₂ f₃ f₄ f₅ α β γ δ,
         exampleNestedFiveStep1Right τ f₁ f₂ f₃ f₄ f₅ α β γ δ} := by
  have h := evalWith_replaceAt_rewriteBranchPair hM φ
    (T := exampleNestedFiveInput f₁ f₂ f₃ f₄ f₅ α β γ δ) (p := [0])
    (x := f₂) (α₁ := γ) (c₁ := .single f₄) (α₂ := δ) (c₂ := .single f₅) (rest := []) rfl
  simpa only [exampleNestedFiveInput_def, exampleNestedFiveStep1Left_def,
    exampleNestedFiveStep1Right_def, DecoratedTree.replaceAt_cons, List.getElem?_cons_zero,
    DecoratedTree.replaceAt_nil, List.set_cons_zero, rewriteBranchPairLeft_def,
    rewriteBranchPairRight_def, DecoratedTree.label_single, DecoratedTree.branches_single,
    DecoratedTree.label_node, DecoratedTree.branches_node, List.nil_append, List.cons_append,
    DecoratedTree.chainOfList_cons, DecoratedTree.chainOfList_nil, DecoratedTree.single_def,
    Multiset.insert_eq_cons, DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton]
    using h

/-- End-to-end evaluation identity for the five-vertex nested branching reduction along
$\varphi : B \to_A A$. -/
theorem evalWith_exampleNestedFiveInput_eq_output
    {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B →ₐ[A] A) (f₁ f₂ f₃ f₄ f₅ : B) (α β γ δ : Ω) :
    (exampleNestedFiveInput f₁ f₂ f₃ f₄ f₅ α β γ δ).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        (exampleNestedFiveOutput τ f₁ f₂ f₃ f₄ f₅ α β γ δ) := by
  have hL : (exampleNestedFiveStep1Left τ f₁ f₂ f₃ f₄ f₅ α β γ δ).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        (exampleIteratedThreeOutput τ f₁ f₃ ((↑(τ δ) : A) • f₂) ((↑(τ δ)⁻¹ : A) • f₄) f₅
          β α γ δ) := by
    rw [exampleNestedFiveStep1Left_def, evalWith_node_two_swap, ← exampleIteratedThreeInput_def]
    exact evalWith_exampleIteratedThreeInput_eq_output hM φ _ _ _ _ _ _ _ _ _
  have hR : (exampleNestedFiveStep1Right τ f₁ f₂ f₃ f₄ f₅ α β γ δ).evalWith φ.toRingHom P =
      DecoratedForest.evalWith φ.toRingHom P
        (exampleIteratedThreeOutput τ f₁ f₃ ((↑(τ γ) : A) • f₂) ((↑(τ γ)⁻¹ : A) • f₅) f₄
          β α δ γ) := by
    rw [exampleNestedFiveStep1Right_def, evalWith_node_two_swap, ← exampleIteratedThreeInput_def]
    exact evalWith_exampleIteratedThreeInput_eq_output hM φ _ _ _ _ _ _ _ _ _
  rw [evalWith_exampleNestedFiveInput_eq_step1 hM φ, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton, hL, hR,
    exampleNestedFiveOutput_def]
  simp only [exampleIteratedThreeOutput_def, exampleIteratedThreeStep1Left_def,
    exampleIteratedThreeStep2Mid_def, Multiset.insert_eq_cons, DecoratedForest.evalWith_cons,
    DecoratedForest.evalWith_singleton, ← mul_smul, mul_assoc, Units.mul_inv, mul_one,
    mul_comm (↑(τ γ) : A) (↑(τ δ) : A), add_assoc]

end

/-- Direct evaluation identity in `A` for the five-vertex nested branching reduction. -/
theorem eval_exampleNestedFiveInput_eq_output {R A Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A}
    (hM : IsMatchingTwistedRotaBaxter τ P) (f₁ f₂ f₃ f₄ f₅ : A) (α β γ δ : Ω) :
    (exampleNestedFiveInput f₁ f₂ f₃ f₄ f₅ α β γ δ).eval P =
      DecoratedForest.eval P (exampleNestedFiveOutput τ f₁ f₂ f₃ f₄ f₅ α β γ δ) := by
  rw [DecoratedTree.eval_def, DecoratedForest.eval_def]
  exact evalWith_exampleNestedFiveInput_eq_output hM (AlgHom.id A A) f₁ f₂ f₃ f₄ f₅ α β γ δ

/-- Explicit eight-term operator identity in `A` for the five-vertex nested branching reduction. -/
theorem exampleNestedFive_operator_eq {R A Ω : Type*}
    [CommSemiring R] [CommRing A] [Module R A] {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A}
    (hM : IsMatchingTwistedRotaBaxter τ P) (f₁ f₂ f₃ f₄ f₅ : A) (α β γ δ : Ω) :
    f₁ * P α (f₂ * P γ f₄ * P δ f₅) * P β f₃ =
      ↑(τ α) * f₁ * P β (↑(τ α)⁻¹ * f₃ * P α (↑(τ δ) * f₂ * P γ (↑(τ δ)⁻¹ * f₄ * P δ f₅))) +
        ↑(τ β) * f₁ *
          P α (↑(τ β)⁻¹ * ↑(τ δ) * ↑(τ γ) * f₂ *
            P β (↑(τ γ)⁻¹ * f₃ * P γ (↑(τ δ)⁻¹ * f₄ * P δ f₅))) +
        ↑(τ β) * f₁ * P α (↑(τ δ) * f₂ * P γ (↑(τ β)⁻¹ * f₄ * P β (↑(τ δ)⁻¹ * f₃ * P δ f₅))) +
        ↑(τ β) * f₁ * P α (↑(τ δ) * f₂ * P γ (↑(τ δ)⁻¹ * f₄ * P δ (↑(τ β)⁻¹ * f₅ * P β f₃))) +
        ↑(τ α) * f₁ * P β (↑(τ α)⁻¹ * f₃ * P α (↑(τ γ) * f₂ * P δ (↑(τ γ)⁻¹ * f₅ * P γ f₄))) +
        ↑(τ β) * f₁ *
          P α (↑(τ β)⁻¹ * ↑(τ γ) * ↑(τ δ) * f₂ *
            P β (↑(τ δ)⁻¹ * f₃ * P δ (↑(τ γ)⁻¹ * f₅ * P γ f₄))) +
        ↑(τ β) * f₁ * P α (↑(τ γ) * f₂ * P δ (↑(τ β)⁻¹ * f₅ * P β (↑(τ γ)⁻¹ * f₃ * P γ f₄))) +
        ↑(τ β) * f₁ * P α (↑(τ γ) * f₂ * P δ (↑(τ γ)⁻¹ * f₅ * P γ (↑(τ β)⁻¹ * f₄ * P β f₃))) := by
  have hev := evalWith_exampleNestedFiveInput_eq_output hM (AlgHom.id A A) f₁ f₂ f₃ f₄ f₅ α β γ δ
  simp only [exampleNestedFiveInput_def, exampleNestedFiveOutput_def, Multiset.insert_eq_cons,
    DecoratedForest.evalWith_cons, DecoratedForest.evalWith_singleton,
    DecoratedTree.chainOfList_cons, DecoratedTree.chainOfList_nil, DecoratedTree.evalWith_node,
    DecoratedTree.single_def, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.id_apply, smul_eq_mul, mul_one] at hev
  calc f₁ * P α (f₂ * P γ f₄ * P δ f₅) * P β f₃
      = f₁ * (P α (f₂ * (P γ f₄ * P δ f₅)) * P β f₃) := by rw [mul_assoc f₂, mul_assoc f₁]
    _ = _ := by rw [hev]; ring

section
variable {Υ Ω : Type*}

/-- Forest equivalence for iteration $1$ of the five-vertex nested branching reduction. -/
theorem forestEquivalent_exampleNestedFive_step1 (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (f₁ f₂ f₃ f₄ f₅ : MvPolynomial Υ C(ℝ, ℝ))
    (α β γ δ : Ω) :
    DecoratedForest.ForestEquivalent
      (fun ω ↦ separableKernel (k ω) (h ω))
      {exampleNestedFiveInput f₁ f₂ f₃ f₄ f₅ α β γ δ}
      {exampleNestedFiveStep1Left (fun ω ↦ separableTwist (k ω) (hk ω))
          f₁ f₂ f₃ f₄ f₅ α β γ δ,
       exampleNestedFiveStep1Right (fun ω ↦ separableTwist (k ω) (hk ω))
          f₁ f₂ f₃ f₄ f₅ α β γ δ} :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    rw [DecoratedForest.evalWith_singleton]
    exact evalWith_exampleNestedFiveInput_eq_step1
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
      (MvPolynomial.aeval u) f₁ f₂ f₃ f₄ f₅ α β γ δ

/-- End-to-end forest equivalence in $\mathfrak{E}(\Omega)$ for the five-vertex nested branching
reduction. -/
theorem forestEquivalent_exampleNestedFive (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (f₁ f₂ f₃ f₄ f₅ : MvPolynomial Υ C(ℝ, ℝ))
    (α β γ δ : Ω) :
    DecoratedForest.ForestEquivalent
      (fun ω ↦ separableKernel (k ω) (h ω))
      {exampleNestedFiveInput f₁ f₂ f₃ f₄ f₅ α β γ δ}
      (exampleNestedFiveOutput (fun ω ↦ separableTwist (k ω) (hk ω))
        f₁ f₂ f₃ f₄ f₅ α β γ δ) :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦ by
    rw [DecoratedForest.evalWith_singleton]
    exact evalWith_exampleNestedFiveInput_eq_output
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
      (MvPolynomial.aeval u) f₁ f₂ f₃ f₄ f₅ α β γ δ

end

end ExampleNestedFive

end Papers.arxiv_2301_08308
