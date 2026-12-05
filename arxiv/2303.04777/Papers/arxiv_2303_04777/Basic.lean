module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Hai Nguyen, Maurice Friedel, Rolf
   Findeisen, "LMI-based Data-Driven Robust Model Predictive Control", arXiv:2303.04777 (v1),
   https://arxiv.org/abs/2303.04777. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.EllipsoidContainment
public import PaperLib.Optimization.Conic.MatrixFinsler
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.InvariantSet
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Data Informativity, State-Input Constraints, and Ellipsoid Bounds for LMI-Based Data-Driven MPC

This module formalizes the foundational definitions, data-consistency quadratic equations, linear
state-input constraint geometry, infinite-horizon quadratic cost functional, and ellipsoid
containment bridge for *LMI-based Data-Driven Robust Model Predictive Control*
(`arXiv:2303.04777v1`, Sections 2 and 3). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04777.IsInformativeFor`: abstract data informativity predicate for control
  design (Definition 1).
- `Papers.arxiv_2303_04777.ltiConsistentSystems`: set $\Sigma_{\mathcal{D}}$ of linear systems
  $(A, B)$ consistent with shifted input-state data $(U_-, X_-, X_+)$.
- `Papers.arxiv_2303_04777.stabilizingFeedbackSystems`: set $\Sigma_{\mathrm{stab}}(K)$ of linear
  systems $(A, B)$ Schur-stabilized by linear state feedback $u = K x$.
- `Papers.arxiv_2303_04777.IsInformativeForStabilization`: informativity of data $(U_-, X_-, X_+)$
  for stabilization by state feedback.
- `Papers.arxiv_2303_04777.lemma_waarde`: van Waarde--Camlibel matrix Finsler lemma in the block
  form of Section 2 (Lemma 2.3).
- `Papers.arxiv_2303_04777.ltiDataStack`, `Papers.arxiv_2303_04777.ltiSystemStack`,
  `Papers.arxiv_2303_04777.mem_ltiConsistentSystems_iff_quad_eq_zero`: quadratic matrix equation
  characterizing $(A, B) \in \Sigma_{\mathcal{D}}$.
- `Papers.arxiv_2303_04777.stateConstraintSet`, `Papers.arxiv_2303_04777.inputConstraintSet`,
  `Papers.arxiv_2303_04777.coupledConstraintSet`,
  `Papers.arxiv_2303_04777.mem_coupledConstraintSet_iff`: polyhedral state and input constraint
  sets $\mathcal{X}$, $\mathcal{U}$ and stacked representation $\mathcal{W}$ (Assumption 1).
- `Papers.arxiv_2303_04777.ltiClosedLoopTrajectory`,
  `Papers.arxiv_2303_04777.infiniteHorizonCost`,
  `Papers.arxiv_2303_04777.IsInformativeForNominalMPC`: closed-loop LTI state rollout, infinite
  horizon quadratic cost $J(x(\cdot), u(\cdot))$, and informativity for nominal LMI-based MPC.
- `Papers.arxiv_2303_04777.costWeightPsi`,
  `Papers.arxiv_2303_04777.costWeightPsi_transpose_mul_self`: stacked square-root weight matrix
  $\Psi = \hat{Q} N + \hat{R} L$ and exact identity $\Psi^\top \Psi = N^\top Q N + L^\top R L$.
- `Papers.arxiv_2303_04777.lemma_ellipsoid`,
  `Papers.arxiv_2303_04777.closedLoop_constraints_of_lmi`: ellipsoid-in-polyhedron containment
  (Lemma 3.1) and closed-loop state/input constraint satisfaction from strict block Schur LMIs.

## Source correspondence

- `Sections/Sec2.tex`:
  - Definition 1 (`\label{def1}`, lines 10--12): `IsInformativeFor`, `isInformativeFor_iff`.
  - `\label{eq:plant}`, `\label{eq:data}`, `\label{eq:dataX}`, `\label{eq:data_setD}` (lines
    15--43): `shiftedStatesMinus`, `shiftedStatesPlus`, `ltiConsistentSystems`,
    `stabilizingFeedbackSystems`, `IsInformativeForStabilization`.
  - Lemma 2.3 (`\label{lemma_waarde}`, lines 56--93): `lemma_waarde`.
- `Sections/Sec3.tex`:
  - Assumption 1 (`\label{assumption_constraints}`, `\label{eq:constraintslinear}`, lines 3--13):
    `stateConstraintSet`, `inputConstraintSet`.
  - `\label{eq:control}`, `\label{eq:cost_FunctionJ}` (lines 15--23): `ltiClosedLoopTrajectory`,
    `stageCost`, `infiniteHorizonCost`.
  - Definition 2 (lines 26--29): `IsInformativeForNominalMPC`.
  - `\label{eq:constraintsetW}` (lines 30--34): `coupledConstraintStateCoeff`,
    `coupledConstraintInputCoeff`, `coupledConstraintSet`, `mem_coupledConstraintSet_iff`.
  - Lemma 3.1 (`\label{lemma:eplipsoid}`, `\label{eq:ellipsoidE}`, lines 42--51):
    `lyapunovEllipsoid`, `lemma_ellipsoid`.
  - `\label{eq:proof1_f2}` (lines 182--199): `ltiDataStack`, `ltiSystemStack`,
    `mem_ltiConsistentSystems_iff_quad_eq_zero`.
-/

public section

namespace Papers.arxiv_2303_04777

open Filter Matrix Set Topology
open scoped Matrix MatrixOrder

/-! ### 1. Abstract Data Informativity Framework (Section 2) -/

section AbstractInformativity

/-- Abstract data informativity for control design: given a set of data-consistent models
`consistentModels : Set Sys` ($\Sigma_{\mathcal{D}} \subseteq \Sigma$) and a controller-indexed
family of target system sets `propertyModels : Ctrl → Set Sys`
($\Sigma_{\mathcal{P}(\mathcal{K})}$), the data are informative for the property
$\mathcal{P}(\cdot)$ if there exists a controller `K` such that every data-consistent system
satisfies $\mathcal{P}(K)$. -/
def IsInformativeFor {Sys Ctrl : Type*} (consistentModels : Set Sys)
    (propertyModels : Ctrl → Set Sys) : Prop :=
  ∃ K : Ctrl, consistentModels ⊆ propertyModels K

theorem isInformativeFor_def {Sys Ctrl : Type*} (consistentModels : Set Sys)
    (propertyModels : Ctrl → Set Sys) :
    IsInformativeFor consistentModels propertyModels =
      ∃ K : Ctrl, consistentModels ⊆ propertyModels K := by rfl

@[simp, grind =]
theorem isInformativeFor_iff {Sys Ctrl : Type*} {consistentModels : Set Sys}
    {propertyModels : Ctrl → Set Sys} :
    IsInformativeFor consistentModels propertyModels ↔
      ∃ K : Ctrl, consistentModels ⊆ propertyModels K := by rfl

/-- Monotonicity of data informativity under shrinking the data-consistent model set (more
informative experiments) and enlarging the target property set. -/
theorem IsInformativeFor.mono {Sys Ctrl : Type*} {S₁ S₂ : Set Sys} {P₁ P₂ : Ctrl → Set Sys}
    (hS : S₂ ⊆ S₁) (hP : ∀ K, P₁ K ⊆ P₂ K) (h : IsInformativeFor S₁ P₁) :
    IsInformativeFor S₂ P₂ := by
  rcases h with ⟨K, hK⟩
  exact ⟨K, hS.trans (hK.trans (hP K))⟩

end AbstractInformativity

/-! ### 2. Shifted Data Matrices, Consistent LTI Systems, and Matrix Finsler Bridge -/

section LTIDataAndFinsler

variable {n m T : Type*}

/-- Left-shifted state matrix $X_- = [x(0)\ \cdots\ x(T-1)]$ built from a trajectory
`x : ℕ → n → ℝ` of horizon `T : ℕ`. -/
def shiftedStatesMinus (T : ℕ) (x : ℕ → n → ℝ) : Matrix n (Fin T) ℝ :=
  Matrix.of fun i t ↦ x t.val i

theorem shiftedStatesMinus_def (T : ℕ) (x : ℕ → n → ℝ) :
    shiftedStatesMinus T x = Matrix.of fun i t ↦ x t.val i := by rfl

@[simp, grind =]
theorem shiftedStatesMinus_apply (T : ℕ) (x : ℕ → n → ℝ) (i : n) (t : Fin T) :
    shiftedStatesMinus T x i t = x t.val i := by rfl

/-- Right-shifted state matrix $X_+ = [x(1)\ \cdots\ x(T)]$ built from a trajectory
`x : ℕ → n → ℝ` of horizon `T : ℕ`. -/
def shiftedStatesPlus (T : ℕ) (x : ℕ → n → ℝ) : Matrix n (Fin T) ℝ :=
  Matrix.of fun i t ↦ x (t.val + 1) i

theorem shiftedStatesPlus_def (T : ℕ) (x : ℕ → n → ℝ) :
    shiftedStatesPlus T x = Matrix.of fun i t ↦ x (t.val + 1) i := by rfl

@[simp, grind =]
theorem shiftedStatesPlus_apply (T : ℕ) (x : ℕ → n → ℝ) (i : n) (t : Fin T) :
    shiftedStatesPlus T x i t = x (t.val + 1) i := by rfl

/-- Input data matrix $U_- = [u(0)\ \cdots\ u(T-1)]$ built from an input sequence
`u : ℕ → m → ℝ` of horizon `T : ℕ`. -/
def inputDataMatrix (T : ℕ) (u : ℕ → m → ℝ) : Matrix m (Fin T) ℝ :=
  Matrix.of fun i t ↦ u t.val i

theorem inputDataMatrix_def (T : ℕ) (u : ℕ → m → ℝ) :
    inputDataMatrix T u = Matrix.of fun i t ↦ u t.val i := by rfl

@[simp, grind =]
theorem inputDataMatrix_apply (T : ℕ) (u : ℕ → m → ℝ) (i : m) (t : Fin T) :
    inputDataMatrix T u i t = u t.val i := by rfl

/-- Set $\Sigma_{\mathcal{D}} = \{(A, B) \mid X_+ = A X_- + B U_-\}$ of discrete-time linear
systems consistent with input-state data matrices $(U_-, X_-, X_+)$. -/
def ltiConsistentSystems [Fintype n] [Fintype m]
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) : Set (Matrix n n ℝ × Matrix n m ℝ) :=
  {AB | Xp = AB.1 * Xm + AB.2 * Um}

theorem ltiConsistentSystems_def [Fintype n] [Fintype m]
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) :
    ltiConsistentSystems Um Xm Xp = {AB | Xp = AB.1 * Xm + AB.2 * Um} := by rfl

@[simp, grind =]
theorem mem_ltiConsistentSystems_iff [Fintype n] [Fintype m]
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {AB : Matrix n n ℝ × Matrix n m ℝ} :
    AB ∈ ltiConsistentSystems Um Xm Xp ↔ Xp = AB.1 * Xm + AB.2 * Um := by rfl

/-- Any true LTI trajectory `Matrix.controlTrajectory A B x₀ u` belongs to the consistent system
set $\Sigma_{\mathcal{D}}$ of its recorded data matrices $(U_-, X_-, X_+)$. -/
theorem mem_ltiConsistentSystems_of_controlTrajectory [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (N : ℕ) :
    (A, B) ∈ ltiConsistentSystems (inputDataMatrix N u)
      (shiftedStatesMinus N (Matrix.controlTrajectory A B x₀ u))
      (shiftedStatesPlus N (Matrix.controlTrajectory A B x₀ u)) := by
  rw [mem_ltiConsistentSystems_iff]
  ext i t
  simp [Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct]

/-- Set $\Sigma_{\mathrm{stab}}(K) = \{(A, B) \mid A + B K \text{ is Schur stable}\}$ of linear
systems stabilized by state feedback $u = K x$. -/
def stabilizingFeedbackSystems [Fintype n] [Fintype m] [DecidableEq n] (K : Matrix m n ℝ) :
    Set (Matrix n n ℝ × Matrix n m ℝ) :=
  {AB | (AB.1 + AB.2 * K).IsSchurStable}

theorem stabilizingFeedbackSystems_def [Fintype n] [Fintype m] [DecidableEq n]
    (K : Matrix m n ℝ) :
    stabilizingFeedbackSystems K = {AB | (AB.1 + AB.2 * K).IsSchurStable} := by rfl

@[simp, grind =]
theorem mem_stabilizingFeedbackSystems_iff [Fintype n] [Fintype m] [DecidableEq n]
    {K : Matrix m n ℝ} {AB : Matrix n n ℝ × Matrix n m ℝ} :
    AB ∈ stabilizingFeedbackSystems K ↔ (AB.1 + AB.2 * K).IsSchurStable := by rfl

/-- Data informativity for stabilization by state feedback: there exists
$K \in \mathbb{R}^{m \times n}$ such that
$\Sigma_{\mathcal{D}} \subseteq \Sigma_{\mathrm{stab}}(K)$. -/
def IsInformativeForStabilization [Fintype n] [Fintype m] [DecidableEq n]
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) : Prop :=
  IsInformativeFor (ltiConsistentSystems Um Xm Xp) stabilizingFeedbackSystems

theorem isInformativeForStabilization_def [Fintype n] [Fintype m] [DecidableEq n]
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) :
    IsInformativeForStabilization Um Xm Xp =
      IsInformativeFor (ltiConsistentSystems Um Xm Xp) stabilizingFeedbackSystems := by rfl

@[simp, grind =]
theorem isInformativeForStabilization_iff [Fintype n] [Fintype m] [DecidableEq n]
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} :
    IsInformativeForStabilization Um Xm Xp ↔
      ∃ K : Matrix m n ℝ, ∀ AB ∈ ltiConsistentSystems Um Xm Xp,
        (AB.1 + AB.2 * K).IsSchurStable := by rfl

/-- **van Waarde--Camlibel Matrix Finsler's Lemma** (Section 2, Lemma 2.3): for partitioned
symmetric
matrices $M = \mathrm{diag}(M_{11}, M_{22})$ and $\Xi = \begin{bmatrix} \Xi_{11} & \Xi_{12} \\
\Xi_{12}^\top & \Xi_{22} \end{bmatrix}$ over $\mathbb{R}^{(k + l) \times (k + l)}$ with nonempty
block index $\kappa$, if $M_{22} \preceq 0$, $\Xi_{22} \preceq 0$,
$\Xi_{11} - \Xi_{12} \Xi_{22}^\dagger \Xi_{12}^\top = 0$, and there exists $G$ with
$M_{11} + G^\top M_{22} G \succ 0$ and $\Xi_{22} G = \Xi_{12}^\top$, then
$[I\ Z^\top] M [I;\ Z] \succeq 0$ for all $Z$ satisfying $[I\ Z^\top] \Xi [I;\ Z] = 0$ if and only
if there exists $\varepsilon \in \mathbb{R}$ such that $M - \varepsilon \Xi \succeq 0$. -/
theorem lemma_waarde {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [Nonempty κ]
    {M₁₁ : Matrix κ κ ℝ} {M₂₂ : Matrix ι ι ℝ}
    {Ξ₁₁ : Matrix κ κ ℝ} {Ξ₁₂ : Matrix κ ι ℝ} {Ξ₂₂ : Matrix ι ι ℝ}
    (hM₁₁ : M₁₁.IsSymm) (hM₂₂ : (-M₂₂).PosSemidef) (hΞ₂₂ : (-Ξ₂₂).PosSemidef)
    (hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0)
    (hG : ∃ G : Matrix ι κ ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ) :
    (∀ Z : Matrix ι κ ℝ,
      (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z = 0 →
        ((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef) ↔
      ∃ ε : ℝ, (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef :=
  Matrix.matrixFinsler_iff hM₁₁ hM₂₂ hΞ₂₂ hΞ₁₁ hG

/-- Stacked LTI data matrix $[X_+;\ -X_-;\ -U_-]$ of size $(n \oplus (n \oplus m)) \times T$. -/
def ltiDataStack (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) :
    Matrix (n ⊕ (n ⊕ m)) T ℝ :=
  fromRows Xp (fromRows (-Xm) (-Um))

theorem ltiDataStack_def (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) :
    ltiDataStack Um Xm Xp = fromRows Xp (fromRows (-Xm) (-Um)) := by rfl

/-- Stacked LTI system-parameter matrix $[I;\ A^\top;\ B^\top]$ of size
$(n \oplus (n \oplus m)) \times n$. -/
def ltiSystemStack [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Matrix (n ⊕ (n ⊕ m)) n ℝ :=
  fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ)

theorem ltiSystemStack_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    ltiSystemStack A B = fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ) := by rfl

/-- Exact transpose-product identity
$[I;\ A^\top;\ B^\top]^\top [X_+;\ -X_-;\ -U_-] = X_+ - A X_- - B U_-$. -/
theorem ltiSystemStack_transpose_mul_ltiDataStack [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) :
    (ltiSystemStack A B)ᵀ * ltiDataStack Um Xm Xp = Xp - A * Xm - B * Um := by
  simp only [ltiSystemStack, ltiDataStack, transpose_fromRows, fromCols_mul_fromRows,
    transpose_one, transpose_transpose, Matrix.one_mul, Matrix.mul_neg]
  abel

/-- A real matrix $M$ over finite indices satisfies $M * M^\top = 0$ if and only if $M = 0$. -/
theorem mul_transpose_self_eq_zero_iff {ι₁ ι₂ : Type*} [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) : M * Mᵀ = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hii := congrFun (congrFun h i) i
    simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply, ← sq] at hii
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (M i k)).mp hii
    exact sq_eq_zero_iff.mp (hsq j (Finset.mem_univ j))
  · rintro rfl
    simp

/-- A real matrix $M$ over finite indices satisfies $M^\top * M = 0$ if and only if $M = 0$. -/
theorem transpose_mul_self_eq_zero_iff {ι₁ ι₂ : Type*} [Fintype ι₁]
    (M : Matrix ι₁ ι₂ ℝ) : Mᵀ * M = 0 ↔ M = 0 := by
  have h := mul_transpose_self_eq_zero_iff Mᵀ
  rwa [transpose_transpose, transpose_eq_zero] at h

/-- **Quadratic data-consistency characterization** (`\label{eq:proof1_f2}`): a system pair $(A, B)$
belongs to $\Sigma_{\mathcal{D}}$ if and only if
$[I;\ A^\top;\ B^\top]^\top D D^\top [I;\ A^\top;\ B^\top] = 0$, where
$D = [X_+;\ -X_-;\ -U_-]$. -/
theorem mem_ltiConsistentSystems_iff_quad_eq_zero [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    (A, B) ∈ ltiConsistentSystems Um Xm Xp ↔
      (ltiSystemStack A B)ᵀ *
          (ltiDataStack Um Xm Xp * (ltiDataStack Um Xm Xp)ᵀ) *
          ltiSystemStack A B = 0 := by
  have hprod :
      (ltiSystemStack A B)ᵀ *
          (ltiDataStack Um Xm Xp * (ltiDataStack Um Xm Xp)ᵀ) *
          ltiSystemStack A B =
        ((ltiSystemStack A B)ᵀ * ltiDataStack Um Xm Xp) *
          ((ltiSystemStack A B)ᵀ * ltiDataStack Um Xm Xp)ᵀ := by
    simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose]
  rw [hprod, mul_transpose_self_eq_zero_iff, ltiSystemStack_transpose_mul_ltiDataStack,
    mem_ltiConsistentSystems_iff]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    have h' : Xp - (A * Xm + B * Um) = 0 := by
      calc Xp - (A * Xm + B * Um) = Xp - A * Xm - B * Um := sub_add_eq_sub_sub _ _ _
        _ = 0 := h
    exact sub_eq_zero.mp h'

end LTIDataAndFinsler

/-! ### 3. Polyhedral State/Input Constraints, Cost Functional, and Ellipsoid Containment -/

section ConstraintsAndCost

variable {n m ι_x ι_u : Type*}

/-- Polyhedral state constraint set
$\mathcal{X} = \{x \in \mathbb{R}^n \mid \forall i_x,\ c_{i_x} x \le 1\}$ from Assumption 1
(`\label{eq:constraintslinear}`). -/
def stateConstraintSet [Fintype n] (c : ι_x → n → ℝ) : Set (n → ℝ) :=
  {x | ∀ i, c i ⬝ᵥ x ≤ 1}

theorem stateConstraintSet_def [Fintype n] (c : ι_x → n → ℝ) :
    stateConstraintSet c = {x | ∀ i, c i ⬝ᵥ x ≤ 1} := by rfl

@[simp, grind =]
theorem mem_stateConstraintSet_iff [Fintype n] {c : ι_x → n → ℝ} {x : n → ℝ} :
    x ∈ stateConstraintSet c ↔ ∀ i, c i ⬝ᵥ x ≤ 1 := by rfl

/-- Polyhedral input constraint set
$\mathcal{U} = \{u \in \mathbb{R}^m \mid \forall i_u,\ d_{i_u} u \le 1\}$ from Assumption 1
(`\label{eq:constraintslinear}`). -/
def inputConstraintSet [Fintype m] (d : ι_u → m → ℝ) : Set (m → ℝ) :=
  {u | ∀ j, d j ⬝ᵥ u ≤ 1}

theorem inputConstraintSet_def [Fintype m] (d : ι_u → m → ℝ) :
    inputConstraintSet d = {u | ∀ j, d j ⬝ᵥ u ≤ 1} := by rfl

@[simp, grind =]
theorem mem_inputConstraintSet_iff [Fintype m] {d : ι_u → m → ℝ} {u : m → ℝ} :
    u ∈ inputConstraintSet d ↔ ∀ j, d j ⬝ᵥ u ≤ 1 := by rfl

/-- State halfspace normal $c_i \in \mathbb{R}^n$ for the combined index
$i \in \iota_x \oplus \iota_u$ in the coupled constraint representation $\mathcal{W}$
(`\label{eq:constraintsetW}`). -/
def coupledConstraintStateCoeff (c : ι_x → n → ℝ) : ι_x ⊕ ι_u → n → ℝ
  | Sum.inl i => c i
  | Sum.inr _ => 0

theorem coupledConstraintStateCoeff_def (c : ι_x → n → ℝ) :
    coupledConstraintStateCoeff (ι_u := ι_u) c = Sum.elim c (fun _ : ι_u ↦ 0) := by
  funext i; cases i <;> rfl

@[simp, grind =]
theorem coupledConstraintStateCoeff_inl (c : ι_x → n → ℝ) (i : ι_x) :
    coupledConstraintStateCoeff (ι_u := ι_u) c (Sum.inl i) = c i := by rfl

@[simp, grind =]
theorem coupledConstraintStateCoeff_inr (c : ι_x → n → ℝ) (j : ι_u) :
    coupledConstraintStateCoeff (ι_u := ι_u) c (Sum.inr j) = 0 := by rfl

/-- Input halfspace normal $d_i \in \mathbb{R}^m$ for the combined index
$i \in \iota_x \oplus \iota_u$ in the coupled constraint representation $\mathcal{W}$
(`\label{eq:constraintsetW}`). -/
def coupledConstraintInputCoeff (d : ι_u → m → ℝ) : ι_x ⊕ ι_u → m → ℝ
  | Sum.inl _ => 0
  | Sum.inr j => d j

theorem coupledConstraintInputCoeff_def (d : ι_u → m → ℝ) :
    coupledConstraintInputCoeff (ι_x := ι_x) d = Sum.elim (fun _ : ι_x ↦ 0) d := by
  funext i; cases i <;> rfl

@[simp, grind =]
theorem coupledConstraintInputCoeff_inl (d : ι_u → m → ℝ) (i : ι_x) :
    coupledConstraintInputCoeff (ι_x := ι_x) d (Sum.inl i) = 0 := by rfl

@[simp, grind =]
theorem coupledConstraintInputCoeff_inr (d : ι_u → m → ℝ) (j : ι_u) :
    coupledConstraintInputCoeff (ι_x := ι_x) d (Sum.inr j) = d j := by rfl

/-- Coupled state-input polyhedron
$\mathcal{W} = \{(x, u) \in \mathbb{R}^n \times \mathbb{R}^m \mid \forall i,\ c_i x + d_i u \le 1\}$
(`Section 3`, equation `\eqref{eq:constraintsetW}`). -/
def coupledConstraintSet [Fintype n] [Fintype m]
    (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) : Set ((n → ℝ) × (m → ℝ)) :=
  {xu | ∀ i : ι_x ⊕ ι_u,
    coupledConstraintStateCoeff c i ⬝ᵥ xu.1 + coupledConstraintInputCoeff d i ⬝ᵥ xu.2 ≤ 1}

theorem coupledConstraintSet_def [Fintype n] [Fintype m]
    (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) :
    coupledConstraintSet c d =
      {xu | ∀ i : ι_x ⊕ ι_u,
        coupledConstraintStateCoeff c i ⬝ᵥ xu.1 +
          coupledConstraintInputCoeff d i ⬝ᵥ xu.2 ≤ 1} := by rfl

/-- Exact equivalence between separate polyhedral constraints
$(x \in \mathcal{X} \wedge u \in \mathcal{U})$ and membership in the stacked constraint set
$\mathcal{W}$ (`\label{eq:constraintsetW}`). -/
@[simp, grind =]
theorem mem_coupledConstraintSet_iff [Fintype n] [Fintype m]
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x : n → ℝ} {u : m → ℝ} :
    (x, u) ∈ coupledConstraintSet c d ↔
      x ∈ stateConstraintSet c ∧ u ∈ inputConstraintSet d := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [coupledConstraintSet] using h (Sum.inl i)
    · simpa [coupledConstraintSet] using h (Sum.inr j)
  · rintro ⟨hx, hu⟩ (i | j)
    · simpa [coupledConstraintSet] using hx i
    · simpa [coupledConstraintSet] using hu j

/-- Closed-loop state trajectory $x(k + 1) = (A + B K) x(k)$ from $x(0) = x_0$ under linear state
feedback $u(k) = K x(k)$. -/
def ltiClosedLoopTrajectory [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => (A + B * K) *ᵥ ltiClosedLoopTrajectory A B K x₀ k

theorem ltiClosedLoopTrajectory_def [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    ltiClosedLoopTrajectory A B K x₀ =
      Nat.rec x₀ (fun _ xk ↦ (A + B * K) *ᵥ xk) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [ltiClosedLoopTrajectory, ih]

@[simp, grind =]
theorem ltiClosedLoopTrajectory_zero [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    ltiClosedLoopTrajectory A B K x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem ltiClosedLoopTrajectory_succ [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    ltiClosedLoopTrajectory A B K x₀ (k + 1) =
      (A + B * K) *ᵥ ltiClosedLoopTrajectory A B K x₀ k := by rfl

/-- Closed-form matrix-power representation $x(k) = (A + B K)^k x_0$ of the LTI closed-loop
trajectory. -/
theorem ltiClosedLoopTrajectory_eq_pow_mulVec [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    ltiClosedLoopTrajectory A B K x₀ k = ((A + B * K) ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ltiClosedLoopTrajectory_succ, ih, pow_succ', mulVec_mulVec]

/-- Exact agreement between `ltiClosedLoopTrajectory` and `Matrix.controlTrajectory` driven by the
feedback control sequence $u(k) = K x(k)$. -/
theorem ltiClosedLoopTrajectory_eq_controlTrajectory [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    ltiClosedLoopTrajectory A B K x₀ k =
      Matrix.controlTrajectory A B x₀ (fun t ↦ K *ᵥ ltiClosedLoopTrajectory A B K x₀ t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ltiClosedLoopTrajectory_succ, Matrix.controlTrajectory_succ, ← ih, add_mulVec,
      mulVec_mulVec]

/-- Quadratic stage cost $\ell(x, u) = x^\top Q x + u^\top R u$. -/
noncomputable def stageCost [Fintype n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  x ⬝ᵥ Q *ᵥ x + u ⬝ᵥ R *ᵥ u

theorem stageCost_def [Fintype n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    stageCost Q R x u = x ⬝ᵥ Q *ᵥ x + u ⬝ᵥ R *ᵥ u := by rfl

@[simp, grind =]
theorem stageCost_apply [Fintype n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    stageCost Q R x u = x ⬝ᵥ Q *ᵥ x + u ⬝ᵥ R *ᵥ u := by rfl

theorem stageCost_nonneg [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : n → ℝ) (u : m → ℝ) : 0 ≤ stageCost Q R x u := by
  have hx : 0 ≤ x ⬝ᵥ Q *ᵥ x := by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x
  have hu : 0 ≤ u ⬝ᵥ R *ᵥ u := by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u
  rw [stageCost_apply]
  exact add_nonneg hx hu

theorem stageCost_pos_of_ne_zero [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef)
    {x : n → ℝ} (hx : x ≠ 0) (u : m → ℝ) : 0 < stageCost Q R x u := by
  have hQx : 0 < x ⬝ᵥ Q *ᵥ x := by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hx
  have hRu : 0 ≤ u ⬝ᵥ R *ᵥ u := by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u
  linarith [stageCost_apply Q R x u]

/-- Infinite-horizon quadratic cost functional
$J(x(\cdot), u(\cdot)) = \sum_{k=0}^{\infty} (x(k)^\top Q x(k) + u(k)^\top R u(k))$
(`\label{eq:cost_FunctionJ}`). Guarded in theorem statements by explicit `Summable` proofs. -/
noncomputable def infiniteHorizonCost [Fintype n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  ∑' k : ℕ, stageCost Q R (x k) (u k)

theorem infiniteHorizonCost_def [Fintype n] [Fintype m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    infiniteHorizonCost Q R x u = ∑' k : ℕ, stageCost Q R (x k) (u k) := by rfl

/-- Set of LTI systems $(A, B)$ for which state feedback $K$ asymptotically stabilizes the
closed-loop system, satisfies state and input constraints at all times $k \ge 0$ from $x_0$, makes
the stage-cost series summable, and achieves certified infinite-horizon cost $\le \alpha$. -/
def mpcCertifiedSystems [Fintype n] [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (α : ℝ) (K : Matrix m n ℝ) : Set (Matrix n n ℝ × Matrix n m ℝ) :=
  {AB | (AB.1 + AB.2 * K).IsSchurStable ∧
    (∀ k : ℕ, ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ stateConstraintSet c ∧
      K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ inputConstraintSet d) ∧
    Summable (fun k : ℕ ↦ stageCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)
      (K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)) ∧
    infiniteHorizonCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀)
      (fun k ↦ K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k) ≤ α}

theorem mpcCertifiedSystems_def [Fintype n] [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (α : ℝ) (K : Matrix m n ℝ) :
    mpcCertifiedSystems Q R c d x₀ α K =
      {AB | (AB.1 + AB.2 * K).IsSchurStable ∧
        (∀ k : ℕ, ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ stateConstraintSet c ∧
          K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ inputConstraintSet d) ∧
        Summable (fun k : ℕ ↦ stageCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)
          (K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)) ∧
        infiniteHorizonCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀)
          (fun k ↦ K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k) ≤ α} := by rfl

@[simp, grind =]
theorem mem_mpcCertifiedSystems_iff [Fintype n] [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ}
    {x₀ : n → ℝ} {α : ℝ} {K : Matrix m n ℝ} {AB : Matrix n n ℝ × Matrix n m ℝ} :
    AB ∈ mpcCertifiedSystems Q R c d x₀ α K ↔
      (AB.1 + AB.2 * K).IsSchurStable ∧
      (∀ k : ℕ, ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ stateConstraintSet c ∧
        K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ inputConstraintSet d) ∧
      Summable (fun k : ℕ ↦ stageCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)
        (K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)) ∧
      infiniteHorizonCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀)
        (fun k ↦ K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k) ≤ α := by rfl

/-- **Data informativity for nominal LMI-based data-driven MPC** (Section 3, Definition 2): aligned
with `IsInformativeFor`, the data $(U_-, X_-, X_+)$ are informative with cost bound $\alpha > 0$
if there exists a feedback gain $K \in \mathbb{R}^{m \times n}$ such that
$\Sigma_{\mathcal{D}} \subseteq \Sigma_{\mathrm{MPC}}(K; Q, R, c, d, x_0, \alpha)$. -/
def IsInformativeForNominalMPC {T : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (α : ℝ) : Prop :=
  0 < α ∧ IsInformativeFor (ltiConsistentSystems Um Xm Xp) (mpcCertifiedSystems Q R c d x₀ α)

theorem isInformativeForNominalMPC_def {T : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (α : ℝ) :
    IsInformativeForNominalMPC Q R c d x₀ Um Xm Xp α =
      (0 < α ∧ IsInformativeFor (ltiConsistentSystems Um Xm Xp)
        (mpcCertifiedSystems Q R c d x₀ α)) := by rfl

@[simp, grind =]
theorem isInformativeForNominalMPC_iff {T : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ}
    {x₀ : n → ℝ} {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {α : ℝ} :
    IsInformativeForNominalMPC Q R c d x₀ Um Xm Xp α ↔
      0 < α ∧ ∃ K : Matrix m n ℝ,
        ltiConsistentSystems Um Xm Xp ⊆ mpcCertifiedSystems Q R c d x₀ α K := by rfl

/-- Stacked state-weight matrix $\hat{Q} = [Q^{1/2};\ 0]$ of size $(n \oplus m) \times n$. -/
noncomputable def hatQ [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) : Matrix (n ⊕ m) n ℝ :=
  fromRows (CFC.sqrt Q) 0

theorem hatQ_def [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) :
    hatQ (m := m) Q = fromRows (CFC.sqrt Q) 0 := by rfl

/-- Stacked input-weight matrix $\hat{R} = [0;\ R^{1/2}]$ of size $(n \oplus m) \times m$. -/
noncomputable def hatR [Fintype m] [DecidableEq m] (R : Matrix m m ℝ) : Matrix (n ⊕ m) m ℝ :=
  fromRows 0 (CFC.sqrt R)

theorem hatR_def [Fintype m] [DecidableEq m] (R : Matrix m m ℝ) :
    hatR (n := n) R = fromRows 0 (CFC.sqrt R) := by rfl

/-- Combined cost factor $\Psi = \hat{Q} N + \hat{R} L$ appearing in Theorems 3.2, 4.1, and 5.1. -/
noncomputable def costWeightPsi [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N : Matrix n n ℝ) (L : Matrix m n ℝ) :
    Matrix (n ⊕ m) n ℝ :=
  hatQ Q * N + hatR R * L

theorem costWeightPsi_def [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N : Matrix n n ℝ) (L : Matrix m n ℝ) :
    costWeightPsi Q R N L = hatQ Q * N + hatR R * L := by rfl

/-- Block-row form $\Psi = [Q^{1/2} N;\ R^{1/2} L]$. -/
theorem costWeightPsi_eq_fromRows [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N : Matrix n n ℝ) (L : Matrix m n ℝ) :
    costWeightPsi Q R N L = fromRows (CFC.sqrt Q * N) (CFC.sqrt R * L) := by
  ext (i | j) k <;> simp [costWeightPsi, hatQ, hatR]

/-- For positive semidefinite weights $Q, R \succeq 0$, the matrix square-root factor
$\Psi = \hat{Q} N + \hat{R} L$ satisfies $\Psi^\top \Psi = N^\top Q N + L^\top R L$. -/
theorem costWeightPsi_transpose_mul_self [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) :
    (costWeightPsi Q R N L)ᵀ * costWeightPsi Q R N L = Nᵀ * Q * N + Lᵀ * R * L := by
  have hQsqrt_symm : (CFC.sqrt Q).IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hRsqrt_symm : (CFC.sqrt R).IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hQsq : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    have h := hQ.sqrt_mul_transpose_sqrt
    rw [hQsqrt_symm.eq] at h ⊢
    exact h
  have hRsq : (CFC.sqrt R)ᵀ * CFC.sqrt R = R := by
    have h := hR.sqrt_mul_transpose_sqrt
    rw [hRsqrt_symm.eq] at h ⊢
    exact h
  rw [costWeightPsi_eq_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp only [transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt Q)ᵀ, hQsq, ← Matrix.mul_assoc (CFC.sqrt R)ᵀ, hRsq]

/-- Feedback-gain cost factor $\Psi_K = \hat{Q} + \hat{R} K$ satisfying
$\Psi_K^\top \Psi_K = Q + K^\top R K$. -/
noncomputable def feedbackCostPsi [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (K : Matrix m n ℝ) : Matrix (n ⊕ m) n ℝ :=
  hatQ Q + hatR R * K

theorem feedbackCostPsi_def [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (K : Matrix m n ℝ) :
    feedbackCostPsi Q R K = hatQ Q + hatR R * K := by rfl

theorem feedbackCostPsi_transpose_mul_self [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (K : Matrix m n ℝ) :
    (feedbackCostPsi Q R K)ᵀ * feedbackCostPsi Q R K = Q + Kᵀ * R * K := by
  have h1 : feedbackCostPsi Q R K = costWeightPsi Q R 1 K := by
    simp [feedbackCostPsi, costWeightPsi]
  rw [h1, costWeightPsi_transpose_mul_self hQ hR, transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem dotProduct_feedbackCostPsi_eq_stageCost [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (K : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((feedbackCostPsi Q R K)ᵀ * feedbackCostPsi Q R K) *ᵥ x =
      stageCost Q R x (K *ᵥ x) := by
  rw [feedbackCostPsi_transpose_mul_self hQ hR, add_mulVec, dotProduct_add,
    Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Kᵀ, vecMul_transpose, stageCost_apply]

/-- Coordinate Lyapunov sublevel ellipsoid $\mathcal{E}(P, \alpha) = \{x \in \mathbb{R}^n \mid
x^\top P x \le \alpha\}$ (`\label{eq:ellipsoidE}`). -/
def lyapunovEllipsoid [Fintype n] (P : Matrix n n ℝ) (α : ℝ) : Set (n → ℝ) :=
  {x | x ⬝ᵥ P *ᵥ x ≤ α}

theorem lyapunovEllipsoid_def [Fintype n] (P : Matrix n n ℝ) (α : ℝ) :
    lyapunovEllipsoid P α = {x | x ⬝ᵥ P *ᵥ x ≤ α} := by rfl

@[simp, grind =]
theorem mem_lyapunovEllipsoid_iff [Fintype n] {P : Matrix n n ℝ} {α : ℝ} {x : n → ℝ} :
    x ∈ lyapunovEllipsoid P α ↔ x ⬝ᵥ P *ᵥ x ≤ α := by rfl

private lemma inv_smul_inv_eq [Fintype n] [DecidableEq n] {N : Matrix n n ℝ} (hN : N.PosDef)
    {α : ℝ} (hα : 0 < α) : (α • N⁻¹)⁻¹ = α⁻¹ • N := by
  let _ : Invertible N := hN.isUnit.invertible
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hα.ne', one_smul, Matrix.inv_mul_of_invertible]

/-- Bridge to `Matrix.quadraticEllipsoid` on `EuclideanSpace ℝ n`: for $\alpha > 0$ and positive
definite $P$, $x \in \mathcal{E}(P, \alpha)$ iff
`WithLp.toLp 2 x ∈ Matrix.quadraticEllipsoid 0 (α • P⁻¹)`. -/
theorem mem_lyapunovEllipsoid_iff_mem_quadraticEllipsoid [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) (x : n → ℝ) :
    x ∈ lyapunovEllipsoid P α ↔
      WithLp.toLp 2 x ∈ Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ n) (α • P⁻¹) := by
  rw [mem_lyapunovEllipsoid_iff, Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero,
    WithLp.ofLp_toLp, inv_smul_inv_eq hP hα, smul_mulVec, dotProduct_smul, smul_eq_mul,
    inv_mul_le_iff₀ hα, mul_one]

/-- **Ellipsoid-in-polyhedron containment** (Section 3, Lemma 3.1): for
positive definite $P \in \mathbb{R}^{n \times n}$ and $\alpha > 0$, the ellipsoid
$\mathcal{E}(P, \alpha) = \{x \mid x^\top P x \le \alpha\}$ is contained in the polyhedron
$\mathcal{W} = \{x \mid \forall i,\ w_i x \le 1\}$ if and only if
$\forall i,\ w_i (\alpha P^{-1}) w_i^\top \le 1$. -/
theorem lemma_ellipsoid {ι : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) (w : ι → n → ℝ) :
    lyapunovEllipsoid P α ⊆ {x : n → ℝ | ∀ i : ι, w i ⬝ᵥ x ≤ 1} ↔
      ∀ i : ι, w i ⬝ᵥ (α • P⁻¹) *ᵥ w i ≤ 1 :=
  Matrix.ellipsoid_subset_halfspaces_iff hP hα w

/-- `(1 ⊕ n)` constraint LMI block matrix
$\begin{bmatrix} 1 & d_i L + c_i N \\ (d_i L + c_i N)^\top & N \end{bmatrix}$ appearing in
equations `\eqref{eq:theorem1_constraints}`, `\eqref{eq:theorem2_constraints}`, and
`\eqref{eq:theorem3_constraints}`. -/
def constraintLMIBlock [Fintype n] [Fintype m]
    (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) (N : Matrix n n ℝ) (L : Matrix m n ℝ)
    (i : ι_x ⊕ ι_u) : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  let v : n → ℝ := vecMul (coupledConstraintInputCoeff d i) L +
    vecMul (coupledConstraintStateCoeff c i) N
  fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit v) (replicateCol Unit v) N

theorem constraintLMIBlock_def [Fintype n] [Fintype m]
    (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) (N : Matrix n n ℝ) (L : Matrix m n ℝ)
    (i : ι_x ⊕ ι_u) :
    constraintLMIBlock c d N L i =
      fromBlocks (1 : Matrix Unit Unit ℝ)
        (replicateRow Unit (vecMul (coupledConstraintInputCoeff d i) L +
          vecMul (coupledConstraintStateCoeff c i) N))
        (replicateCol Unit (vecMul (coupledConstraintInputCoeff d i) L +
          vecMul (coupledConstraintStateCoeff c i) N))
        N := by rfl

/-- `(1 ⊕ n)` initial-state ellipsoid LMI block matrix
$\begin{bmatrix} 1 & x_0^\top \\ x_0 & N \end{bmatrix}$ appearing in equations
`\eqref{eq:theorem1_ellip}`, `\eqref{eq:theorem2_ellip}`, and `\eqref{eq:theorem3_ellip}`. -/
def initialEllipsoidLMIBlock (x₀ : n → ℝ) (N : Matrix n n ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit x₀) (replicateCol Unit x₀) N

theorem initialEllipsoidLMIBlock_def (x₀ : n → ℝ) (N : Matrix n n ℝ) :
    initialEllipsoidLMIBlock x₀ N =
      fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit x₀) (replicateCol Unit x₀) N := by rfl

/-- Schur characterization of the initial-state ellipsoid LMI: for $\alpha > 0$,
$\begin{bmatrix} 1 & x_0^\top \\ x_0 & N \end{bmatrix} \succ 0$ if and only if $N \succ 0$ and
$x_0^\top (\alpha N^{-1}) x_0 < \alpha$. -/
theorem initialEllipsoidLMIBlock_posDef_iff [Fintype n] [DecidableEq n]
    {x₀ : n → ℝ} {N : Matrix n n ℝ} {α : ℝ} (hα : 0 < α) :
    (initialEllipsoidLMIBlock x₀ N).PosDef ↔ N.PosDef ∧ x₀ ⬝ᵥ (α • N⁻¹) *ᵥ x₀ < α := by
  rw [initialEllipsoidLMIBlock_def, Matrix.fromBlocks_one_replicateRow_posDef_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact ⟨fun h ↦ by simpa only [mul_one] using mul_lt_mul_of_pos_left h hα,
    fun h ↦ lt_of_mul_lt_mul_left (by simpa only [mul_one] using h) hα.le⟩

/-- Shared constraint-satisfaction bridge for Theorems 3.2, 4.1, and 5.1: if $N \succ 0$,
$\alpha > 0$,
$K = L N^{-1}$, $P = \alpha N^{-1}$, and `constraintLMIBlock c d N L i` is positive definite for
every $i \in \iota_x \oplus \iota_u$, then every state $x \in \mathcal{E}(P, \alpha)$ satisfies
$x \in \mathcal{X}$ and $K x \in \mathcal{U}$. -/
theorem closedLoop_constraints_of_lmi [Fintype n] [Fintype m] [DecidableEq n]
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {N : Matrix n n ℝ} (hN : N.PosDef)
    {L : Matrix m n ℝ} {α : ℝ} (hα : 0 < α)
    (hLMI : ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef)
    {x : n → ℝ} (hx : x ∈ lyapunovEllipsoid (α • N⁻¹) α) :
    x ∈ stateConstraintSet c ∧ (L * N⁻¹) *ᵥ x ∈ inputConstraintSet d := by
  let _ : Invertible N := hN.isUnit.invertible
  have hP : (α • N⁻¹).PosDef := hN.inv.smul hα
  have hPinv : α • (α • N⁻¹)⁻¹ = N := by
    rw [inv_smul_inv_eq hN hα, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  let w : ι_x ⊕ ι_u → n → ℝ := fun i ↦
    coupledConstraintStateCoeff c i + vecMul (coupledConstraintInputCoeff d i) (L * N⁻¹)
  have hw_mul : ∀ i : ι_x ⊕ ι_u,
      N *ᵥ w i = vecMul (coupledConstraintInputCoeff d i) L +
        vecMul (coupledConstraintStateCoeff c i) N := by
    intro i
    have hNs : N.IsSymm := isHermitian_iff_isSymm.mp hN.isHermitian
    have hLN : L * N⁻¹ * N = L := by
      rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    calc N *ᵥ w i
        = vecMul (w i) Nᵀ := (vecMul_transpose N (w i)).symm
      _ = vecMul (w i) N := by rw [hNs.eq]
      _ = vecMul (coupledConstraintStateCoeff c i) N +
            vecMul (coupledConstraintInputCoeff d i) (L * N⁻¹ * N) := by
          simp only [w, add_vecMul, vecMul_vecMul]
      _ = vecMul (coupledConstraintInputCoeff d i) L +
            vecMul (coupledConstraintStateCoeff c i) N := by
          rw [hLN, add_comm]
  have hw_bound : ∀ i : ι_x ⊕ ι_u, w i ⬝ᵥ (α • (α • N⁻¹)⁻¹) *ᵥ w i ≤ 1 := by
    intro i
    rw [hPinv]
    have hi := hLMI i
    rw [constraintLMIBlock_def, ← hw_mul i,
      Matrix.fromBlocks_one_replicateRow_mulVec_posDef_iff] at hi
    exact hi.2.le
  have hsub := (lemma_ellipsoid hP hα w).mpr hw_bound hx
  rw [← mem_coupledConstraintSet_iff]
  intro i
  have hi := hsub i
  simpa only [w, add_dotProduct, dotProduct_mulVec] using hi

/-- Shared Lyapunov cost-summability and strict infinite-horizon bound for Theorems 3.2, 4.1,
and 5.1:
given $P \succ 0$, $Q \succeq 0$, $R \succeq 0$, $V(0) < \alpha$, and step decay
$V(k + 1) - V(k) \le -\ell(x(k), u(k))$ for all $k : \mathbb{N}$ along a trajectory $(x, u)$, then
(1) $x(k) \in \mathcal{E}(P, \alpha)$ for all $k : \mathbb{N}$, (2) the stage cost is summable, and
(3) $\sum_{k=0}^\infty \ell(x(k), u(k)) \le x(0)^\top P x(0) < \alpha$. -/
theorem infiniteHorizonCost_lt_of_lyapunov_decay [Fintype n] [Fintype m]
    {P Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {x : ℕ → n → ℝ} {u : ℕ → m → ℝ} {α : ℝ}
    (hV0 : x 0 ⬝ᵥ P *ᵥ x 0 < α)
    (hstep : ∀ k : ℕ,
      x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k ≤ -stageCost Q R (x k) (u k)) :
    (∀ k : ℕ, x k ∈ lyapunovEllipsoid P α) ∧
      Summable (fun k : ℕ ↦ stageCost Q R (x k) (u k)) ∧
      infiniteHorizonCost Q R x u ≤ x 0 ⬝ᵥ P *ᵥ x 0 ∧
      infiniteHorizonCost Q R x u < α := by
  have hnonneg : ∀ k : ℕ, 0 ≤ stageCost Q R (x k) (u k) := fun k ↦
    stageCost_nonneg hQ hR (x k) (u k)
  have hV_nonneg : ∀ k : ℕ, 0 ≤ x k ⬝ᵥ P *ᵥ x k := fun k ↦ by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (x k)
  have hV_mono : ∀ k : ℕ, x k ⬝ᵥ P *ᵥ x k ≤ x 0 ⬝ᵥ P *ᵥ x 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hk := hstep k
      have hsc := hnonneg k
      linarith
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, stageCost Q R (x k) (u k)) ≤ x 0 ⬝ᵥ P *ᵥ x 0 := by
    intro N
    have htel : ∀ M : ℕ,
        (∑ k ∈ Finset.range M, stageCost Q R (x k) (u k)) ≤
          x 0 ⬝ᵥ P *ᵥ x 0 - x M ⬝ᵥ P *ᵥ x M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ]
        have hM := hstep M
        linarith
    linarith [htel N, hV_nonneg N]
  have hsum : Summable (fun k : ℕ ↦ stageCost Q R (x k) (u k)) :=
    summable_of_sum_range_le hnonneg hpart
  have htsum : infiniteHorizonCost Q R x u ≤ x 0 ⬝ᵥ P *ᵥ x 0 :=
    hsum.tsum_le_of_sum_range_le hpart
  exact ⟨fun k ↦ (hV_mono k).trans hV0.le, hsum, htsum, htsum.trans_lt hV0⟩

end ConstraintsAndCost

end Papers.arxiv_2303_04777
