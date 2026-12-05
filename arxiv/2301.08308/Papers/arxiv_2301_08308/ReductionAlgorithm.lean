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
public import Papers.arxiv_2301_08308.ReductionInvariants

/-!
# Reduction Algorithm and Constructive Operator-Linear Equivalence

Formalizes Algorithm 1, Theorem 4, and Theorem 2 for separable Volterra integral equations
(`arXiv:2301.08308v1`, Sections 2 and 4) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Nondeterministic reduction relation and strong normalization**: `ReductionStep`,
   `treePotential`, `forestPotential`, `treePotential_step_pair_lt`,
   `forestPotential_lt_of_reductionStep`, `wellFounded_flip_reductionStep`,
   `not_exists_reductionStep_iff`, `not_exists_reductionStep_iff_terminalBranchCount`,
   `edgeCount_le_of_reflTransGen_reductionStep`, `terminalEdgeSum_le_of_reflTransGen_reductionStep`,
   and the forest-level counterexample `not_forall_terminalEdgeSum_lt_forest_edgeCount` for the
   strict inequality `$D(T) < E(F_0)$` in `main.tex` line 553.
2. **Semantic invariance and deterministic reduction (`reduceTree`, `reduceForest`)**:
   `evalWith_eq_of_reductionStep`, `evalWith_eq_of_reflTransGen_reductionStep`,
   `forestEquivalent_of_reflTransGen_reductionStep`, `forestEquivalent_of_normalForm_reductionStep`,
   `reduceTree`, `reduceForest`, `reflTransGen_reductionStep_reduceForest`,
   `isBranchless_of_mem_reduceForest`, `terminalBranchCount_eq_one_of_mem_reduceForest`,
   `edgeCount_le_of_mem_reduceForest`, `terminalEdgeSum_le_of_mem_reduceForest`,
   `evalWith_reduceForest`, `eval_reduceForest`, `forestEquivalent_reduceForest`, and the
   non-degenerate intended-domain witness `theorem4_reductionAlgorithm_witness`.
3. **Constructive operator-linear equivalence (Theorem 2)**:
   `VolterraEquation.reduceSeparableOfNeZero`,
   `VolterraEquation.exists_sameKernel_equivalent_isOperatorLinear`,
   `VolterraEquation.exists_equivalent_isOperatorLinear_of_isSeparable`,
   `VolterraEquation.nolExampleEquation_reduces_to_operatorLinear`, and the vanishing-factor witness
   `VolterraEquation.theorem2_vanishingFactor_witness`.
-/

public section

namespace Papers.arxiv_2301_08308

open ContinuousMap

/-! ### 1. Reduction algorithm, termination potential, and strong normalization -/

section ReductionAlgorithm

/-- One nondeterministic step of the reduction algorithm on a decorated forest `F`: pick `T` with
`F = T ::ₘ G`, pick a maximum-height branching position `p` in `T`, and replace `T` by the two
trees obtained via `rewriteBranchPairLeft` and `rewriteBranchPairRight` at `p`. -/
inductive ReductionStep {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]
    (τ : Ω → Aˣ) : DecoratedForest B Ω → DecoratedForest B Ω → Prop
  | step (T : DecoratedTree B Ω) (G : DecoratedForest B Ω) (p : List ℕ) (x : B) (α₁ : Ω)
      (c₁ : DecoratedTree B Ω) (α₂ : Ω) (c₂ : DecoratedTree B Ω)
      (rest : List (Ω × DecoratedTree B Ω)) :
      T.IsMaxBranchingPos p →
      T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)) →
      ReductionStep τ (T ::ₘ G)
        (((T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)) ::ₘ
         ((T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)) ::ₘ G)

section Potential

variable {B Ω : Type*}

/-- Elementary `ℕ`-valued termination potential on `T`: `0` when branchless, and
$3^{(N(T) - 2)(E(T) + 1) + D(T)}$ when `T` has a branching point. -/
@[expose] def treePotential (T : DecoratedTree B Ω) : ℕ :=
  if T.hasBranchingBool then
    3 ^ ((T.terminalBranchCount - 2) * (T.edgeCount + 1) + T.terminalEdgeSum)
  else 0

/-- Definitional equation for `treePotential`. -/
theorem treePotential_def (T : DecoratedTree B Ω) :
    treePotential T = if T.hasBranchingBool then
      3 ^ ((T.terminalBranchCount - 2) * (T.edgeCount + 1) + T.terminalEdgeSum) else 0 := rfl

@[simp]
theorem treePotential_of_isBranchless {T : DecoratedTree B Ω} (hT : T.IsBranchless) :
    treePotential T = 0 := by
  simp [treePotential_def, DecoratedTree.isBranchless_iff_hasBranchingBool_eq_false.mp hT]

/-- Explicit potential formula on a decorated tree containing a branching point. -/
theorem treePotential_of_hasBranchingPoint {T : DecoratedTree B Ω} (hT : T.HasBranchingPoint) :
    treePotential T =
      3 ^ ((T.terminalBranchCount - 2) * (T.edgeCount + 1) + T.terminalEdgeSum) := by
  have hB : T.hasBranchingBool = true := hT
  simp [treePotential_def, hB]

/-- Elementary `ℕ`-valued termination potential on a forest `F`: sum of `treePotential`. -/
@[expose] def forestPotential (F : DecoratedForest B Ω) : ℕ := (F.map treePotential).sum

/-- Definitional equation for `forestPotential`. -/
theorem forestPotential_def (F : DecoratedForest B Ω) :
    forestPotential F = (F.map treePotential).sum := rfl

@[simp, grind =] theorem forestPotential_zero :
    forestPotential (0 : DecoratedForest B Ω) = 0 := by simp [forestPotential_def]
@[simp, grind =] theorem forestPotential_add (F₁ F₂ : DecoratedForest B Ω) :
    forestPotential (F₁ + F₂) = forestPotential F₁ + forestPotential F₂ := by
  simp [forestPotential_def]
@[simp, grind =] theorem forestPotential_cons (T : DecoratedTree B Ω) (F : DecoratedForest B Ω) :
    forestPotential (T ::ₘ F) = treePotential T + forestPotential F := by simp [forestPotential_def]
@[simp, grind =] theorem forestPotential_singleton (T : DecoratedTree B Ω) :
    forestPotential ({T} : DecoratedForest B Ω) = treePotential T := by simp [forestPotential_def]

private lemma treePotential_le_of_step {T T' : DecoratedTree B Ω} (hB : T.HasBranchingPoint)
    (hE : T'.edgeCount = T.edgeCount)
    (hlt : T'.terminalBranchCount < T.terminalBranchCount ∨
      (T'.terminalBranchCount = T.terminalBranchCount ∧ T'.terminalEdgeSum < T.terminalEdgeSum)) :
    treePotential T' ≤
      3 ^ ((T.terminalBranchCount - 2) * (T.edgeCount + 1) + T.terminalEdgeSum - 1) := by
  by_cases hB' : T'.HasBranchingPoint
  · rw [treePotential_of_hasBranchingPoint hB']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hD_pos : 0 < T.terminalEdgeSum := DecoratedTree.pos_terminalEdgeSum_of_hasBranchingPoint hB
    suffices hlt_exp :
        (T'.terminalBranchCount - 2) * (T'.edgeCount + 1) + T'.terminalEdgeSum <
          (T.terminalBranchCount - 2) * (T.edgeCount + 1) + T.terminalEdgeSum by omega
    rcases hlt with hN | ⟨hN, hD⟩
    · have h2 : 2 ≤ T'.terminalBranchCount :=
        (DecoratedTree.two_le_terminalBranchCount_iff T').mpr hB'
      have hmul : (T'.terminalBranchCount - 2) * (T.edgeCount + 1) + (T.edgeCount + 1) ≤
          (T.terminalBranchCount - 2) * (T.edgeCount + 1) := by
        rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have hD' : T'.terminalEdgeSum ≤ T'.edgeCount := DecoratedTree.terminalEdgeSum_le_edgeCount T'
      rw [hE]; omega
    · rw [hE, hN]; omega
  · rw [treePotential_of_isBranchless hB']; exact Nat.zero_le _

/-- Rewriting a maximum-height branching subtree decreases the sum of `treePotential` strictly
below `treePotential T`. -/
theorem treePotential_step_pair_lt {A B Ω : Type*} [CommSemiring A] [Semiring B]
    [Algebra A B] (τ : Ω → Aˣ) {T : DecoratedTree B Ω} {p : List ℕ} {x : B} {α₁ α₂ : Ω}
    {c₁ c₂ : DecoratedTree B Ω} {rest : List (Ω × DecoratedTree B Ω)}
    (hmax : T.IsMaxBranchingPos p)
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest))) :
    let T₁ := (T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)
    let T₂ := (T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)
    treePotential T₁ + treePotential T₂ < treePotential T := by
  intro T₁ T₂
  have hB : T.HasBranchingPoint :=
    (DecoratedTree.hasBranchingPoint_iff_exists_isBranchingPos T).mpr ⟨p, hmax.1⟩
  have hch := DecoratedTree.children_isBranchless_of_isMaxBranchingPos hmax hSub
  have h1 := treePotential_le_of_step hB (edgeCount_stepLeft τ hSub)
    (invariant_lt_stepLeft τ hSub (hch (α₁, c₁) List.mem_cons_self))
  have h2 := treePotential_le_of_step hB (edgeCount_stepRight τ hSub)
    (invariant_lt_stepRight τ hSub (hch (α₂, c₂) (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hD_pos : 0 < T.terminalEdgeSum := DecoratedTree.pos_terminalEdgeSum_of_hasBranchingPoint hB
  let r := (T.terminalBranchCount - 2) * (T.edgeCount + 1) + T.terminalEdgeSum
  have hr_pos : 1 ≤ r := by simp only [r]; omega
  have hpow : 0 < 3 ^ (r - 1) := Nat.pow_pos (by norm_num)
  rw [treePotential_of_hasBranchingPoint hB]
  calc treePotential T₁ + treePotential T₂
      ≤ 3 ^ (r - 1) + 3 ^ (r - 1) := Nat.add_le_add h1 h2
    _ < 3 * 3 ^ (r - 1) := by omega
    _ = 3 ^ (r - 1 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 3 ^ r := by rw [Nat.sub_add_cancel hr_pos]

end Potential

section ReductionProperties

variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- Every step of `ReductionStep τ` strictly decreases `forestPotential`. -/
theorem forestPotential_lt_of_reductionStep {τ : Ω → Aˣ} {F₁ F₂ : DecoratedForest B Ω}
    (h : ReductionStep τ F₁ F₂) : forestPotential F₂ < forestPotential F₁ := by
  cases h with
  | step T G p x α₁ c₁ α₂ c₂ rest hmax hSub =>
    have hlt := treePotential_step_pair_lt τ hmax hSub; simp only [forestPotential_cons]; omega

/-- Strong normalization: the reverse of `ReductionStep τ` is well-founded, so every execution of
the reduction algorithm terminates in at most `forestPotential F₀` steps. -/
theorem wellFounded_flip_reductionStep (τ : Ω → Aˣ) :
    WellFounded (fun F₂ F₁ : DecoratedForest B Ω ↦ ReductionStep τ F₁ F₂) :=
  Subrelation.wf (fun h ↦ forestPotential_lt_of_reductionStep h) (measure forestPotential).wf

/-- Normal-form characterization: `F` admits no `ReductionStep` iff every tree in `F` is
branchless. -/
theorem not_exists_reductionStep_iff (τ : Ω → Aˣ) (F : DecoratedForest B Ω) :
    (¬ ∃ F', ReductionStep τ F F') ↔ ∀ T ∈ F, T.IsBranchless := by
  constructor
  · intro hno T hT; by_contra hB
    obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hT
    rw [DecoratedTree.isBranchless_def, not_not] at hB
    obtain ⟨p, hmax⟩ := DecoratedTree.exists_isMaxBranchingPos_of_hasBranchingPoint hB
    obtain ⟨S, hSub, h2⟩ := hmax.1
    rcases S with ⟨x, _ | ⟨⟨α₁, c₁⟩, _ | ⟨⟨α₂, c₂⟩, rest⟩⟩⟩
    · simp at h2
    · simp at h2
    · exact hno ⟨_, ReductionStep.step T G p x α₁ c₁ α₂ c₂ rest hmax hSub⟩
  · rintro hbl ⟨F', hstep⟩
    cases hstep with
    | step T G p x α₁ c₁ α₂ c₂ rest hmax hSub =>
      exact hbl T (Multiset.mem_cons_self T G)
        ((DecoratedTree.hasBranchingPoint_iff_exists_isBranchingPos T).mpr ⟨p, hmax.1⟩)

/-- Normal-form characterization in terms of terminal-branch counts ($N(T) = 1$). -/
theorem not_exists_reductionStep_iff_terminalBranchCount (τ : Ω → Aˣ) (F : DecoratedForest B Ω) :
    (¬ ∃ F', ReductionStep τ F F') ↔ ∀ T ∈ F, T.terminalBranchCount = 1 := by
  rw [not_exists_reductionStep_iff]
  exact forall₂_congr fun T _ ↦ (DecoratedTree.terminalBranchCount_eq_one_iff T).symm

private lemma forall_edgeCount_le_of_reductionStep {τ : Ω → Aˣ} {M : ℕ}
    {F₁ F₂ : DecoratedForest B Ω} (hstep : ReductionStep τ F₁ F₂)
    (hM : ∀ T ∈ F₁, T.edgeCount ≤ M) : ∀ T ∈ F₂, T.edgeCount ≤ M := by
  cases hstep with
  | step T G p x α₁ c₁ α₂ c₂ rest hmax hSub =>
    have hT : T.edgeCount ≤ M := hM T (Multiset.mem_cons_self T G)
    intro U hU
    rcases Multiset.mem_cons.mp hU with rfl | hU'
    · rw [edgeCount_stepLeft τ hSub]; exact hT
    · rcases Multiset.mem_cons.mp hU' with rfl | hU''
      · rw [edgeCount_stepRight τ hSub]; exact hT
      · exact hM U (Multiset.mem_cons_of_mem hU'')

/-- Along any multi-step reduction from `F₀` to `F`, every tree `T ∈ F` satisfies
$E(T) \le E(F_0)$. -/
theorem edgeCount_le_of_reflTransGen_reductionStep {τ : Ω → Aˣ} {F₀ F : DecoratedForest B Ω}
    (h : Relation.ReflTransGen (ReductionStep τ) F₀ F) :
    ∀ T ∈ F, T.edgeCount ≤ DecoratedForest.edgeCount F₀ := by
  induction h with
  | refl =>
    intro T hT; obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hT
    rw [DecoratedForest.edgeCount_cons]; exact Nat.le_add_right _ _
  | tail _ hstep ih => exact forall_edgeCount_le_of_reductionStep hstep ih

/-- Along any multi-step reduction from `F₀` to `F`, every tree `T ∈ F` satisfies
$D(T) \le E(F_0)$. -/
theorem terminalEdgeSum_le_of_reflTransGen_reductionStep {τ : Ω → Aˣ} {F₀ F : DecoratedForest B Ω}
    (h : Relation.ReflTransGen (ReductionStep τ) F₀ F) :
    ∀ T ∈ F, T.terminalEdgeSum ≤ DecoratedForest.edgeCount F₀ := fun T hT ↦
  (DecoratedTree.terminalEdgeSum_le_edgeCount T).trans
    (edgeCount_le_of_reflTransGen_reductionStep h T hT)

/-- Counterexample to the strict-inequality typo `$D(T) < E(F_0)$` in the proof of Theorem 4
(`arXiv:2301.08308v1`, `main.tex` line 553) at the forest-reduction level: for `F₀ = {T}` with
`T = wyeTree (0 : ℕ) 0 0 () ()` and `F = F₀` (reached in zero `ReductionStep` steps), `T ∈ F`
has a branching point yet `D(T) = 2 = E(F₀)`, refuting `D(T) < E(F₀)`. -/
theorem not_forall_terminalEdgeSum_lt_forest_edgeCount :
    ¬ ∀ (F₀ F : DecoratedForest ℕ Unit) (T : DecoratedTree ℕ Unit),
      Relation.ReflTransGen (ReductionStep (fun _ : Unit ↦ (1 : ℕˣ))) F₀ F →
      T ∈ F → T.HasBranchingPoint → T.terminalEdgeSum < DecoratedForest.edgeCount F₀ := by
  intro h
  let T : DecoratedTree ℕ Unit := wyeTree (0 : ℕ) 0 0 () ()
  have hB : T.HasBranchingPoint := by
    simp [T, wyeTree_def, DecoratedTree.hasBranchingPoint_node_iff]
  have hlt := h {T} {T} T Relation.ReflTransGen.refl (Multiset.mem_singleton_self T) hB
  have hD : T.terminalEdgeSum = 2 := by
    simp [T, wyeTree_def, DecoratedTree.single_def]
  have hE : DecoratedForest.edgeCount ({T} : DecoratedForest ℕ Unit) = 2 := by
    simp [T, wyeTree_def, DecoratedTree.single_def]
  omega

/-- A single `ReductionStep` preserves `DecoratedForest.evalWith` under a matching twisted
Rota–Baxter family `(P, τ)`. -/
theorem evalWith_eq_of_reductionStep {R : Type*} [CommSemiring R] {A' B' : Type*}
    [CommRing A'] [Module R A'] [CommRing B'] [Algebra A' B']
    {τ : Ω → A'ˣ} {P : Ω → A' →ₗ[R] A'} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B' →ₐ[A'] A') {F₁ F₂ : DecoratedForest B' Ω} (hstep : ReductionStep τ F₁ F₂) :
    DecoratedForest.evalWith φ.toRingHom P F₂ = DecoratedForest.evalWith φ.toRingHom P F₁ := by
  cases hstep with
  | step T G p x α₁ c₁ α₂ c₂ rest hmax hSub =>
    have hp : T.ValidPos p := (T.validPos_iff_exists_subtreeAt p).mpr ⟨_, hSub⟩
    simp only [DecoratedForest.evalWith_cons, DecoratedTree.trunkAt_replaceAt_eq _ hp, ← add_assoc]
    rw [(evalWith_replaceAt_rewriteBranchPair hM φ hSub).symm]

/-- Any multi-step reduction preserves `DecoratedForest.evalWith` under a matching twisted
Rota–Baxter family `(P, τ)`. -/
theorem evalWith_eq_of_reflTransGen_reductionStep {R : Type*} [CommSemiring R] {A' B' : Type*}
    [CommRing A'] [Module R A'] [CommRing B'] [Algebra A' B']
    {τ : Ω → A'ˣ} {P : Ω → A' →ₗ[R] A'} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B' →ₐ[A'] A') {F₀ F : DecoratedForest B' Ω}
    (h : Relation.ReflTransGen (ReductionStep τ) F₀ F) :
    DecoratedForest.evalWith φ.toRingHom P F = DecoratedForest.evalWith φ.toRingHom P F₀ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [evalWith_eq_of_reductionStep hM φ hstep, ih]

/-- Any multi-step reduction for separable Volterra kernels produces an equivalent forest in
$\mathfrak{E}(\Omega)$. -/
theorem forestEquivalent_of_reflTransGen_reductionStep {Υ : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) {F₀ F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω}
    (hred : Relation.ReflTransGen
      (ReductionStep (fun ω ↦ separableTwist (k ω) (hk ω))) F₀ F) :
    DecoratedForest.ForestEquivalent
      (fun ω ↦ separableKernel (k ω) (h ω)) F₀ F :=
  DecoratedForest.forestEquivalent_of_evalWith_eq fun u ↦
    (evalWith_eq_of_reflTransGen_reductionStep
      (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
      (MvPolynomial.aeval u) hred).symm

/-- Any normal-form multi-step reduction for separable Volterra kernels produces a branchless
forest equivalent in $\mathfrak{E}(\Omega)$ to the initial forest `F₀`. -/
theorem forestEquivalent_of_normalForm_reductionStep {Υ : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) {F₀ F : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω}
    (hred : Relation.ReflTransGen
      (ReductionStep (fun ω ↦ separableTwist (k ω) (hk ω))) F₀ F)
    (hnf : ¬ ∃ F', ReductionStep (fun ω ↦ separableTwist (k ω) (hk ω)) F F') :
    (∀ T ∈ F, T.IsBranchless) ∧
      DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω)) F₀ F :=
  ⟨(not_exists_reductionStep_iff (fun ω ↦ separableTwist (k ω) (hk ω)) F).mp hnf,
    forestEquivalent_of_reflTransGen_reductionStep k h hk hred⟩

private lemma reductionStep_add_right {τ : Ω → Aˣ} {F₁ F₂ H : DecoratedForest B Ω}
    (h : ReductionStep τ F₁ F₂) : ReductionStep τ (F₁ + H) (F₂ + H) := by
  cases h with
  | step T G p x α₁ c₁ α₂ c₂ rest hmax hSub =>
    simpa only [Multiset.cons_add] using
      ReductionStep.step T (G + H) p x α₁ c₁ α₂ c₂ rest hmax hSub

private lemma reflTransGen_reductionStep_add {τ : Ω → Aˣ} {F₁ F₂ G₁ G₂ : DecoratedForest B Ω}
    (hF : Relation.ReflTransGen (ReductionStep τ) F₁ F₂)
    (hG : Relation.ReflTransGen (ReductionStep τ) G₁ G₂) :
    Relation.ReflTransGen (ReductionStep τ) (F₁ + G₁) (F₂ + G₂) := by
  have h1 : Relation.ReflTransGen (ReductionStep τ) (F₁ + G₁) (F₂ + G₁) := by
    induction hF with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail (reductionStep_add_right hs)
  have h2 : Relation.ReflTransGen (ReductionStep τ) (F₂ + G₁) (F₂ + G₂) := by
    induction hG with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      have hs' := reductionStep_add_right (H := F₂) hs
      rw [add_comm _ F₂, add_comm _ F₂] at hs'; exact ih.tail hs'
  exact h1.trans h2

end ReductionProperties

section ComputableReduction

variable {A B Ω : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- Deterministically reduce `T` to a forest of branchless chains by repeatedly selecting
`T.maxBranchingPos` and applying `rewriteBranchPairLeft` and `rewriteBranchPairRight`. -/
@[expose] def reduceTree (τ : Ω → Aˣ) (T : DecoratedTree B Ω) : DecoratedForest B Ω :=
  match hmax : T.maxBranchingPos with
  | none => {T}
  | some p =>
    match hSub : T.subtreeAt p with
    | some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest)) =>
      have hlt := treePotential_step_pair_lt τ
        (DecoratedTree.isMaxBranchingPos_of_maxBranchingPos_eq_some hmax) hSub
      let T₁ := (T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)
      let T₂ := (T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)
      have h₁ : treePotential T₁ < treePotential T := by dsimp only [T₁]; omega
      have h₂ : treePotential T₂ < treePotential T := by dsimp only [T₂]; omega
      reduceTree τ T₁ + reduceTree τ T₂
    | _ => {T}
termination_by treePotential T
decreasing_by
  · exact h₁
  · exact h₂

/-- Deterministically reduce every tree in a decorated forest `F` to a branchless chain forest. -/
@[expose] def reduceForest (τ : Ω → Aˣ) (F : DecoratedForest B Ω) : DecoratedForest B Ω :=
  F.bind (reduceTree τ)

/-- Definitional equation for `reduceForest`. -/
theorem reduceForest_def (τ : Ω → Aˣ) (F : DecoratedForest B Ω) :
    reduceForest τ F = F.bind (reduceTree τ) := rfl

@[simp, grind =] theorem reduceForest_zero (τ : Ω → Aˣ) :
    reduceForest τ (0 : DecoratedForest B Ω) = 0 := by simp [reduceForest_def]
@[simp, grind =] theorem reduceForest_add (τ : Ω → Aˣ) (F₁ F₂ : DecoratedForest B Ω) :
    reduceForest τ (F₁ + F₂) = reduceForest τ F₁ + reduceForest τ F₂ := by simp [reduceForest_def]
@[simp, grind =] theorem reduceForest_cons (τ : Ω → Aˣ) (T : DecoratedTree B Ω)
    (F : DecoratedForest B Ω) :
    reduceForest τ (T ::ₘ F) = reduceTree τ T + reduceForest τ F := by simp [reduceForest_def]
@[simp, grind =] theorem reduceForest_singleton (τ : Ω → Aˣ) (T : DecoratedTree B Ω) :
    reduceForest τ ({T} : DecoratedForest B Ω) = reduceTree τ T := by simp [reduceForest_def]

private lemma reduceTree_of_none (τ : Ω → Aˣ) {T : DecoratedTree B Ω}
    (hmax : T.maxBranchingPos = none) : reduceTree τ T = {T} := by
  conv_lhs => rw [reduceTree]
  split
  · rfl
  · next heq => rw [hmax] at heq; contradiction

private lemma reduceTree_step (τ : Ω → Aˣ) {T : DecoratedTree B Ω} {p : List ℕ} {x : B}
    {α₁ α₂ : Ω} {c₁ c₂ : DecoratedTree B Ω} {rest : List (Ω × DecoratedTree B Ω)}
    (hmax : T.maxBranchingPos = some p)
    (hSub : T.subtreeAt p = some (.node x ((α₁, c₁) :: (α₂, c₂) :: rest))) :
    reduceTree τ T =
      reduceTree τ ((T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)) +
        reduceTree τ
          ((T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)) := by
  conv_lhs => rw [reduceTree]
  split
  · next heq => rw [hmax] at heq; contradiction
  · next p' heq =>
    rw [hmax] at heq; obtain rfl := Option.some.inj heq
    split
    · next heq' => rw [hSub] at heq'; cases Option.some.inj heq'; rfl
    · next hne => exact (hne _ _ _ _ _ _ hSub).elim

private lemma reduceTree_spec (τ : Ω → Aˣ) (T : DecoratedTree B Ω) :
    Relation.ReflTransGen (ReductionStep τ) {T} (reduceTree τ T) ∧
      ∀ U ∈ reduceTree τ T, U.IsBranchless := by
  induction hn : treePotential T using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    subst hn
    cases hmax : T.maxBranchingPos with
    | none =>
      rw [reduceTree_of_none τ hmax]
      refine ⟨Relation.ReflTransGen.refl, fun U hU ↦ ?_⟩
      rw [Multiset.mem_singleton.mp hU]; exact (DecoratedTree.maxBranchingPos_eq_none_iff T).mp hmax
    | some p =>
      have hmp := DecoratedTree.isMaxBranchingPos_of_maxBranchingPos_eq_some hmax
      obtain ⟨S, hSub, h2⟩ := hmp.1
      rcases S with ⟨x, _ | ⟨⟨α₁, c₁⟩, _ | ⟨⟨α₂, c₂⟩, rest⟩⟩⟩
      · simp at h2
      · simp at h2
      · have hpair := treePotential_step_pair_lt τ hmp hSub
        let T₁ := (T.trunkAt p).replaceAt p (rewriteBranchPairLeft τ x α₁ c₁ α₂ c₂ rest)
        let T₂ := (T.trunkAt p).replaceAt p (rewriteBranchPairRight τ x α₁ c₁ α₂ c₂ rest)
        obtain ⟨hred₁, hbl₁⟩ := ih (treePotential T₁) (by dsimp only [T₁]; omega) T₁ rfl
        obtain ⟨hred₂, hbl₂⟩ := ih (treePotential T₂) (by dsimp only [T₂]; omega) T₂ rfl
        have hstep : ReductionStep τ {T} ({T₁} + {T₂}) := by
          rw [Multiset.singleton_add]; change ReductionStep τ (T ::ₘ 0) (T₁ ::ₘ T₂ ::ₘ 0)
          exact ReductionStep.step T 0 p x α₁ c₁ α₂ c₂ rest hmp hSub
        rw [reduceTree_step τ hmax hSub]
        refine ⟨Relation.ReflTransGen.head hstep (reflTransGen_reductionStep_add hred₁ hred₂),
          fun U hU ↦ (Multiset.mem_add.mp hU).elim (hbl₁ U) (hbl₂ U)⟩

/-- The computable reduction `reduceForest τ F` is reachable from `F` by a finite sequence of
`ReductionStep τ` steps. -/
theorem reflTransGen_reductionStep_reduceForest (τ : Ω → Aˣ) (F : DecoratedForest B Ω) :
    Relation.ReflTransGen (ReductionStep τ) F (reduceForest τ F) := by
  induction F using Multiset.induction_on with
  | empty => rw [reduceForest_zero]
  | cons T F ih =>
    rw [reduceForest_cons, ← Multiset.singleton_add]
    exact reflTransGen_reductionStep_add (reduceTree_spec τ T).1 ih

/-- Every decorated tree in `reduceForest τ F` is branchless (a chain). -/
theorem isBranchless_of_mem_reduceForest (τ : Ω → Aˣ) {F : DecoratedForest B Ω} :
    ∀ T ∈ reduceForest τ F, T.IsBranchless := by
  intro T hT; rw [reduceForest_def, Multiset.mem_bind] at hT
  obtain ⟨U, -, hTU⟩ := hT; exact (reduceTree_spec τ U).2 T hTU

/-- Every decorated tree in `reduceForest τ F` has terminal-branch count $N(T) = 1$. -/
theorem terminalBranchCount_eq_one_of_mem_reduceForest (τ : Ω → Aˣ) {F : DecoratedForest B Ω} :
    ∀ T ∈ reduceForest τ F, T.terminalBranchCount = 1 := fun T hT ↦
  (DecoratedTree.terminalBranchCount_eq_one_iff T).mpr (isBranchless_of_mem_reduceForest τ T hT)

/-- Every decorated tree in `reduceForest τ F` has edge count $E(T) \le E(F)$. -/
theorem edgeCount_le_of_mem_reduceForest (τ : Ω → Aˣ) {F : DecoratedForest B Ω} :
    ∀ T ∈ reduceForest τ F, T.edgeCount ≤ DecoratedForest.edgeCount F :=
  edgeCount_le_of_reflTransGen_reductionStep (reflTransGen_reductionStep_reduceForest τ F)

/-- Every decorated tree in `reduceForest τ F` has terminal-edge sum $D(T) \le E(F)$. -/
theorem terminalEdgeSum_le_of_mem_reduceForest (τ : Ω → Aˣ) {F : DecoratedForest B Ω} :
    ∀ T ∈ reduceForest τ F, T.terminalEdgeSum ≤ DecoratedForest.edgeCount F :=
  terminalEdgeSum_le_of_reflTransGen_reductionStep (reflTransGen_reductionStep_reduceForest τ F)

/-- Algebraic evaluation of `reduceForest τ F` agrees with `F` under any matching twisted
Rota–Baxter family `(P, τ)` and `A'`-algebra homomorphism `φ : B' →ₐ[A'] A'`. -/
theorem evalWith_reduceForest {R : Type*} [CommSemiring R] {A' B' : Type*}
    [CommRing A'] [Module R A'] [CommRing B'] [Algebra A' B']
    {τ : Ω → A'ˣ} {P : Ω → A' →ₗ[R] A'} (hM : IsMatchingTwistedRotaBaxter τ P)
    (φ : B' →ₐ[A'] A') (F : DecoratedForest B' Ω) :
    DecoratedForest.evalWith φ.toRingHom P (reduceForest τ F) =
      DecoratedForest.evalWith φ.toRingHom P F :=
  evalWith_eq_of_reflTransGen_reductionStep hM φ (reflTransGen_reductionStep_reduceForest τ F)

/-- Direct evaluation of `reduceForest τ F` in `A'` agrees with `F` under any matching twisted
Rota–Baxter family `(P, τ)`. -/
theorem eval_reduceForest {R : Type*} [CommSemiring R] {A' : Type*}
    [CommRing A'] [Module R A'] {τ : Ω → A'ˣ} {P : Ω → A' →ₗ[R] A'}
    (hM : IsMatchingTwistedRotaBaxter τ P) (F : DecoratedForest A' Ω) :
    DecoratedForest.eval P (reduceForest τ F) = DecoratedForest.eval P F := by
  rw [DecoratedForest.eval_def, DecoratedForest.eval_def]
  exact evalWith_reduceForest hM (AlgHom.id A' A') F

/-- The forest `reduceForest` is equivalent in $\mathfrak{E}(\Omega)$ to the input forest `F₀`
for any separable Volterra kernel family with nowhere-vanishing first factors `k`. -/
theorem forestEquivalent_reduceForest {Υ : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (F₀ : DecoratedForest (MvPolynomial Υ C(ℝ, ℝ)) Ω) :
    DecoratedForest.ForestEquivalent (fun ω ↦ separableKernel (k ω) (h ω)) F₀
      (reduceForest (fun ω ↦ separableTwist (k ω) (hk ω)) F₀) :=
  forestEquivalent_of_reflTransGen_reductionStep k h hk
    (reflTransGen_reductionStep_reduceForest _ F₀)

/-- Unconditional non-degenerate intended-domain witness for Algorithm 1 and
Theorem 4 on `Ω = Bool` with $K_{\mathrm{false}}(x, t) = e^{-x + t}$,
$K_{\mathrm{true}}(x, t) = \cos t$, and branching input tree
$T_0 = \mathrm{wyeTree}(1, X_0, 1, \mathrm{false}, \mathrm{true})$. -/
theorem theorem4_reductionAlgorithm_witness :
    ∃ (k h : Bool → C(ℝ, ℝ)) (hk : ∀ (ω : Bool) (x : ℝ), k ω x ≠ 0),
      let K : Bool → C(ℝ × ℝ, ℝ) := fun ω ↦ separableKernel (k ω) (h ω)
      let τ : Bool → C(ℝ, ℝ)ˣ := fun ω ↦ separableTwist (k ω) (hk ω)
      let T₀ : DecoratedTree (MvPolynomial Unit C(ℝ, ℝ)) Bool :=
        wyeTree (1 : MvPolynomial Unit C(ℝ, ℝ)) (MvPolynomial.X ()) (MvPolynomial.C 1) false true
      K false = expSubAddKernel ∧
      K true = cosSndKernel ∧
      T₀.HasBranchingPoint ∧
      (∃ F₁, ReductionStep τ {T₀} F₁) ∧
      (∀ T ∈ reduceForest τ {T₀},
        T.IsBranchless ∧ T.edgeCount ≤ T₀.edgeCount ∧ T.terminalEdgeSum ≤ T₀.edgeCount) ∧
      DecoratedForest.ForestEquivalent K {T₀} (reduceForest τ {T₀}) := by
  let k : Bool → C(ℝ, ℝ) := fun ω ↦ if ω then 1 else ⟨fun x ↦ Real.exp (-x), by fun_prop⟩
  let h : Bool → C(ℝ, ℝ) := fun ω ↦
    if ω then ⟨Real.cos, Real.continuous_cos⟩ else ⟨Real.exp, Real.continuous_exp⟩
  have hk : ∀ (ω : Bool) (x : ℝ), k ω x ≠ 0 := by
    rintro (_ | _) x
    · simp only [k, Bool.false_eq_true, ↓reduceIte, ContinuousMap.coe_mk]
      exact Real.exp_ne_zero (-x)
    · simp only [k, ↓reduceIte, ContinuousMap.one_apply, ne_eq, one_ne_zero, not_false_eq_true]
  refine ⟨k, h, hk, ?_⟩
  intro K τ T₀
  have hKfalse : K false = expSubAddKernel := by
    ext ⟨x, t⟩
    simp only [K, k, h, Bool.false_eq_true, ↓reduceIte, separableKernel_apply,
      ContinuousMap.coe_mk, expSubAddKernel_apply, ← Real.exp_add]
  have hKtrue : K true = cosSndKernel := by
    ext ⟨x, t⟩
    simp only [K, k, h, ↓reduceIte, separableKernel_apply, ContinuousMap.one_apply,
      ContinuousMap.coe_mk, one_mul, cosSndKernel_apply]
  have hB : T₀.HasBranchingPoint := by
    simp [T₀, wyeTree_def, DecoratedTree.hasBranchingPoint_node_iff]
  refine ⟨hKfalse, hKtrue, hB, ?_, ?_, ?_⟩
  · by_contra hno
    exact (not_exists_reductionStep_iff τ {T₀}).mp hno T₀ (Multiset.mem_singleton_self T₀) hB
  · intro T hT
    refine ⟨isBranchless_of_mem_reduceForest τ T hT, ?_, ?_⟩
    · simpa only [DecoratedForest.edgeCount_singleton] using
        edgeCount_le_of_mem_reduceForest τ T hT
    · simpa only [DecoratedForest.edgeCount_singleton] using
        terminalEdgeSum_le_of_mem_reduceForest τ T hT
  · exact forestEquivalent_reduceForest k h hk {T₀}

end ComputableReduction
end ReductionAlgorithm

/-! ### 2. Constructive operator-linear reduction for separable Volterra equations -/

namespace VolterraEquation
section SeparableReduction

/-- Constructively reduce a Volterra integral equation `E` over separable kernels with
nowhere-vanishing first factors `k : Ω → C(ℝ, ℝ)` to an operator-linear equation over `E.kernel`. -/
@[expose] noncomputable def reduceSeparableOfNeZero {Υ Ω : Type*} (k : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (E : VolterraEquation Υ Ω) : VolterraEquation Υ Ω :=
  DecoratedForest.toVolterraEquation E.kernel
    (reduceForest (fun ω ↦ separableTwist (k ω) (hk ω)) E.poly.toForest)

/-- Definitional equation for `VolterraEquation.reduceSeparableOfNeZero`. -/
theorem reduceSeparableOfNeZero_def {Υ Ω : Type*} (k : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (E : VolterraEquation Υ Ω) :
    reduceSeparableOfNeZero k hk E = DecoratedForest.toVolterraEquation E.kernel
      (reduceForest (fun ω ↦ separableTwist (k ω) (hk ω)) E.poly.toForest) := rfl

@[simp, grind =]
theorem reduceSeparableOfNeZero_kernel {Υ Ω : Type*} (k : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (E : VolterraEquation Υ Ω) :
    (reduceSeparableOfNeZero k hk E).kernel = E.kernel := rfl

/-- `reduceSeparableOfNeZero k hk E` preserves kernel separability whenever `E` is separable. -/
theorem isSeparable_reduceSeparableOfNeZero {Υ Ω : Type*} (k : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) {E : VolterraEquation Υ Ω} (hE : E.IsSeparable) :
    (reduceSeparableOfNeZero k hk E).IsSeparable := by
  rw [isSeparable_iff, reduceSeparableOfNeZero_kernel]; exact (isSeparable_iff E).mp hE

/-- `reduceSeparableOfNeZero k hk E` is always operator linear. -/
theorem isOperatorLinear_reduceSeparableOfNeZero {Υ Ω : Type*} (k : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (E : VolterraEquation Υ Ω) :
    (reduceSeparableOfNeZero k hk E).IsOperatorLinear := by
  rw [reduceSeparableOfNeZero_def]
  exact DecoratedForest.isOperatorLinear_toVolterraEquation_of_isBranchless E.kernel
    (isBranchless_of_mem_reduceForest _)

/-- When `E.kernel = fun ω ↦ separableKernel (k ω) (h ω)`, `reduceSeparableOfNeZero k hk E`
evaluates identically to `E` on every unknown assignment `u`. -/
theorem reduceSeparableOfNeZero_eval {Υ Ω : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (E : VolterraEquation Υ Ω)
    (hKer : E.kernel = fun ω ↦ separableKernel (k ω) (h ω)) (u : Υ → C(ℝ, ℝ)) :
    (reduceSeparableOfNeZero k hk E).eval u = E.eval u := by
  have hK : (fun ω ↦ volterraOp (E.kernel ω)) =
      fun ω ↦ volterraOp (separableKernel (k ω) (h ω)) := funext fun ω ↦ by rw [hKer]
  rw [reduceSeparableOfNeZero_def, DecoratedForest.toVolterraEquation_eval, hK,
    evalWith_reduceForest (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk)
      (MvPolynomial.aeval u) E.poly.toForest,
    IntegralExpr.evalWith_toForest, ← hK, ← eval_def]

/-- When `E.kernel = fun ω ↦ separableKernel (k ω) (h ω)`, `E` and `reduceSeparableOfNeZero k hk E`
are equivalent Volterra integral equations. -/
theorem equivalent_reduceSeparableOfNeZero {Υ Ω : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (E : VolterraEquation Υ Ω)
    (hKer : E.kernel = fun ω ↦ separableKernel (k ω) (h ω)) :
    E.Equivalent (reduceSeparableOfNeZero k hk E) :=
  equivalent_of_eval_eq fun u ↦ (reduceSeparableOfNeZero_eval k h hk E hKer u).symm

/-- Same-kernel constructive reduction: any Volterra equation whose kernels factor as
`separableKernel (k ω) (h ω)` with `k ω` nowhere vanishing is equivalent to an operator-linear
equation over the exact same kernel family `E.kernel`. -/
theorem exists_sameKernel_equivalent_isOperatorLinear {Υ Ω : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (E : VolterraEquation Υ Ω)
    (hKer : E.kernel = fun ω ↦ separableKernel (k ω) (h ω)) :
    ∃ E' : VolterraEquation Υ Ω, E'.kernel = E.kernel ∧ E'.IsOperatorLinear ∧
      (∀ u : Υ → C(ℝ, ℝ), E'.eval u = E.eval u) ∧ E.Equivalent E' :=
  ⟨reduceSeparableOfNeZero k hk E, reduceSeparableOfNeZero_kernel k hk E,
    isOperatorLinear_reduceSeparableOfNeZero k hk E,
    fun u ↦ reduceSeparableOfNeZero_eval k h hk E hKer u,
    equivalent_reduceSeparableOfNeZero k h hk E hKer⟩

private noncomputable def factorExprToUnit {Υ Ω : Type*} (k h : Ω → C(ℝ, ℝ)) :
    IntegralExpr (MvPolynomial Υ C(ℝ, ℝ)) Ω →
      IntegralExpr (MvPolynomial Υ C(ℝ, ℝ)) Unit
  | .coeff b => .coeff b
  | .zero => .zero
  | .add e₁ e₂ => .add (factorExprToUnit k h e₁) (factorExprToUnit k h e₂)
  | .neg e => .neg (factorExprToUnit k h e)
  | .mul e₁ e₂ => .mul (factorExprToUnit k h e₁) (factorExprToUnit k h e₂)
  | .intOp ω e =>
    .mul (.coeff (MvPolynomial.C (k ω)))
      (.intOp () (.mul (.coeff (MvPolynomial.C (h ω))) (factorExprToUnit k h e)))

private lemma evalWith_factorExprToUnit {Υ Ω : Type*} (k h : Ω → C(ℝ, ℝ))
    (K : Ω → C(ℝ × ℝ, ℝ)) (hK : ∀ ω, K ω = separableKernel (k ω) (h ω))
    (e : IntegralExpr (MvPolynomial Υ C(ℝ, ℝ)) Ω) (u : Υ → C(ℝ, ℝ)) :
    (factorExprToUnit k h e).evalWith (MvPolynomial.aeval u).toRingHom
        (fun _ : Unit ↦ volterraOp (separableKernel (1 : C(ℝ, ℝ)) (1 : C(ℝ, ℝ)))) =
      e.evalWith (MvPolynomial.aeval u).toRingHom (fun ω ↦ volterraOp (K ω)) := by
  induction e with
  | coeff b => rfl
  | zero => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [factorExprToUnit, IntegralExpr.evalWith_add, ih₁, ih₂]
  | neg e ih => simp only [factorExprToUnit, IntegralExpr.evalWith_neg, ih]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [factorExprToUnit, IntegralExpr.evalWith_mul, ih₁, ih₂]
  | intOp ω e ih =>
    simp only [factorExprToUnit, IntegralExpr.evalWith_mul,
      IntegralExpr.evalWith_coeff, IntegralExpr.evalWith_intOp, ih]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [volterraOp_separableKernel, one_mul, one_mul, ← volterraOp_separableKernel, ← hK ω]

/-- Every separable Volterra integral equation is equivalent to a separable Volterra integral
equation in operator-linear form. -/
theorem exists_equivalent_isOperatorLinear_of_isSeparable {Υ Ω : Type*}
    (E : VolterraEquation Υ Ω) (hE : E.IsSeparable) :
    ∃ E' : VolterraEquation Υ Unit, E'.IsOperatorLinear ∧ E'.IsSeparable ∧ E.Equivalent E' := by
  have hsep : ∀ ω, ∃ k h : C(ℝ, ℝ), E.kernel ω = separableKernel k h :=
    fun ω ↦ (isSeparableKernel_iff (E.kernel ω)).mp ((isSeparable_iff E).mp hE ω)
  let k : Ω → C(ℝ, ℝ) := fun ω ↦ Classical.choose (hsep ω)
  let h : Ω → C(ℝ, ℝ) := fun ω ↦ Classical.choose (Classical.choose_spec (hsep ω))
  have hK : ∀ ω, E.kernel ω = separableKernel (k ω) (h ω) :=
    fun ω ↦ Classical.choose_spec (Classical.choose_spec (hsep ω))
  let E₁ : VolterraEquation Υ Unit :=
    ⟨fun _ ↦ separableKernel (1 : C(ℝ, ℝ)) (1 : C(ℝ, ℝ)), factorExprToUnit k h E.poly⟩
  have hE₁_eval : ∀ u : Υ → C(ℝ, ℝ), E₁.eval u = E.eval u := fun u ↦ by
    rw [mk_eval, eval_def]; exact evalWith_factorExprToUnit k h E.kernel hK E.poly u
  obtain ⟨E', hKer', hOL', heval', -⟩ :=
    exists_sameKernel_equivalent_isOperatorLinear (fun _ : Unit ↦ (1 : C(ℝ, ℝ)))
      (fun _ : Unit ↦ (1 : C(ℝ, ℝ))) (fun _ _ ↦ by simp) E₁ rfl
  refine ⟨E', hOL', ?_, equivalent_of_eval_eq fun u ↦ (by rw [heval' u, hE₁_eval u])⟩
  rw [isSeparable_iff, hKer']; intro _; exact isSeparableKernel_separableKernel 1 1

/-- Non-degenerate intended-domain witness: `nolExampleEquation g` ($P_{K_1}(f) P_{K_2}(g) - f = 0$)
is separable and not operator linear, and its constructive reduction over the same kernel family is
operator linear and equivalent to `nolExampleEquation g`. -/
theorem nolExampleEquation_reduces_to_operatorLinear (g : C(ℝ, ℝ)) :
    (nolExampleEquation g).IsSeparable ∧ ¬ (nolExampleEquation g).IsOperatorLinear ∧
      ∃ E' : VolterraEquation Unit Bool, E'.kernel = (nolExampleEquation g).kernel ∧
        E'.IsOperatorLinear ∧ (nolExampleEquation g).Equivalent E' := by
  let kNol : Bool → C(ℝ, ℝ)
    | false => ⟨fun x ↦ Real.exp (-x), by fun_prop⟩
    | true => 1
  let hNol : Bool → C(ℝ, ℝ)
    | false => ⟨Real.exp, Real.continuous_exp⟩
    | true => ⟨Real.cos, Real.continuous_cos⟩
  have hkNol : ∀ (b : Bool) (x : ℝ), kNol b x ≠ 0 := by
    rintro (_ | _) x <;> [exact Real.exp_ne_zero (-x); exact one_ne_zero]
  have hKer : (nolExampleEquation g).kernel = fun b ↦ separableKernel (kNol b) (hNol b) := by
    rw [nolExampleEquation_def]; funext b
    cases b <;> ext ⟨x, t⟩ <;> simp [kNol, hNol, Real.exp_add]
  obtain ⟨E', hKer', hOL', -, hEqv'⟩ :=
    exists_sameKernel_equivalent_isOperatorLinear kNol hNol hkNol (nolExampleEquation g) hKer
  exact ⟨isSeparable_nolExampleEquation g, not_isOperatorLinear_nolExampleEquation g,
    E', hKer', hOL', hEqv'⟩

/-- Non-degenerate vanishing-factor witness for Theorem 2:
for the separable kernel $K(x, t) = x \cdot 1$ (`fstKernel`, whose first factor $k(x) = x$
vanishes at $x = 0$), the equation $P_K(f) P_K(g) - f = 0$ is separable and not operator
linear, yet admits an equivalent separable operator-linear equation via
`exists_equivalent_isOperatorLinear_of_isSeparable`. -/
theorem theorem2_vanishingFactor_witness (g : C(ℝ, ℝ)) :
    let E : VolterraEquation Unit Unit :=
      ⟨fun _ ↦ fstKernel,
        .add (.mul (.intOp () (.coeff (MvPolynomial.X ())))
          (.intOp () (.coeff (MvPolynomial.C g))))
          (.neg (.coeff (MvPolynomial.X ())))⟩
    E.IsSeparable ∧ ¬ E.IsOperatorLinear ∧
      ∃ E' : VolterraEquation Unit Unit,
        E'.IsOperatorLinear ∧ E'.IsSeparable ∧ E.Equivalent E' := by
  intro E
  have hSep : E.IsSeparable := by
    rw [isSeparable_iff]
    intro _
    rw [isSeparableKernel_iff]
    refine ⟨ContinuousMap.id ℝ, 1, ?_⟩
    ext ⟨x, t⟩
    simp [E]
  have hNotOL : ¬ E.IsOperatorLinear := by
    rw [isOperatorLinear_iff]
    intro h
    cases h with
    | of_chain hc => nomatch hc
    | add hprod _ => cases hprod with | of_chain hm => nomatch hm
  exact ⟨hSep, hNotOL, exists_equivalent_isOperatorLinear_of_isSeparable E hSep⟩

end SeparableReduction
end VolterraEquation

end Papers.arxiv_2301_08308
