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

public import Papers.arxiv_2303_04777.Basic
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Robust Data-Driven MPC for Uncertain Lur'e-Type Systems

This module formalizes Section 5 of *LMI-based Data-Driven Robust Model Predictive Control*
(`arXiv:2303.04777v1`): robust LMI-based data-driven model predictive control for discrete-time
Lur'e systems $x(k + 1) = A x(k) + B u(k) + E \gamma(H x(k))$ with unknown system matrices
$(A, B, E)$ and unknown sector-bounded static nonlinearity $\gamma$. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04777.IsSectorBounded`, `Papers.arxiv_2303_04777.IsScalarSectorBounded`,
  `Papers.arxiv_2303_04777.liftScalarNonlinearity`: multi-channel and scalar $[0, \beta]$
  sector-bound conditions.
- `Papers.arxiv_2303_04777.sectorBoundMatrix`,
  `Papers.arxiv_2303_04777.dotProduct_sectorBoundMatrix_mulVec`: symmetric block quadratic form
  encoding the sector-bound condition.
- `Papers.arxiv_2303_04777.lureTrajectory`, `Papers.arxiv_2303_04777.lureClosedLoopTrajectory`,
  `Papers.arxiv_2303_04777.nonlinearityDataMatrix`,
  `Papers.arxiv_2303_04777.lureConsistentSystems`: Lur'e trajectories, measured nonlinearity
  matrix $W_-$, and consistent Lur'e system set $\Sigma_{\mathcal{D}_W}$.
- `Papers.arxiv_2303_04777.lureDataStack`, `Papers.arxiv_2303_04777.lureSystemStack`,
  `Papers.arxiv_2303_04777.mem_lureConsistentSystems_iff_quad_eq_zero`: quadratic matrix
  equation characterizing $(A, B, E) \in \Sigma_{\mathcal{D}_W}$.
- `Papers.arxiv_2303_04777.lureStabLMIBlock`, `Papers.arxiv_2303_04777.lureStab2LMIBlock`,
  `Papers.arxiv_2303_04777.IsLureSdpFeasible`,
  `Papers.arxiv_2303_04777.IsInformativeForLureMPC`: block LMIs, SDP feasibility predicate, and
  data informativity for Lur'e MPC.
- `Papers.arxiv_2303_04777.lureStab2LMIBlock_posDef_iff`,
  `Papers.arxiv_2303_04777.lureStabLMIBlock_posDef_iff`,
  `Papers.arxiv_2303_04777.lure_sProcedure_matrix_posDef`,
  `Papers.arxiv_2303_04777.lure_finsler_iff`,
  `Papers.arxiv_2303_04777.exists_eps_lureStabLMIBlock_posDef`: Schur-complement reductions,
  scaling identity, S-procedure matrix positivity, and van Waarde--Camlibel matrix Finsler bridge.
- `Papers.arxiv_2303_04777.theorem3_lure`, `Papers.arxiv_2303_04777.theorem3_lure_scalar`:
  main data-driven Lur'e MPC theorem (Theorem 5.1).

## Source correspondence

- `Sections/Sec4B.tex`:
  - `\label{eq:luresys}`, `\label{eq:sectorbound}`, `\label{eq:datalure}` (lines 1--19):
    `IsSectorBounded`, `IsScalarSectorBounded`, `liftScalarNonlinearity`, `lureTrajectory`,
    `lureClosedLoopTrajectory`, `nonlinearityDataMatrix`, `lureConsistentSystems`.
  - Theorem 5.1 (`\label{eq:theorem3_lure}`,
    `\label{eq:theorem3_prob}`--`\label{eq:theorem3_constraints}`,
    lines 21--84): `lureStabLMIBlock`, `lureStab2LMIBlock`, `IsLureSdpFeasible`,
    `lureCertifiedSystems`, `IsInformativeForLureMPC`, `theorem3_lure`, `theorem3_lure_scalar`.
  - `\label{eq:sectorbound2}`, `\label{eq:proof_Lyapunovlure}`, `\label{eq:lureprf1}`,
    `\label{eq:lureprf2}` (lines 86--215): `sectorBoundMatrix`, `lureDataStack`, `lureSystemStack`,
    `mem_lureConsistentSystems_iff_quad_eq_zero`, `lureStab2LMIBlock_posDef_iff`,
    `lureStabLMIBlock_posDef_iff`, `lure_sProcedure_matrix_posDef`, `lure_finsler_iff`,
    `exists_eps_lureStabLMIBlock_posDef`.
-/

public section

namespace Papers.arxiv_2303_04777

open Filter Matrix Set Topology
open scoped Matrix MatrixOrder

/-! ### 1. Sector-Bounded Nonlinearities, Lur'e Trajectories, and Consistent Lur'e Systems -/

section LureDynamicsAndData

variable {n m p T : Type*}

/-- Multi-channel sector-bound condition on $[0, \beta]$:
$\gamma(z)^\top (\beta z - \gamma(z)) \ge 0$ for all $z \in \mathbb{R}^p$. -/
def IsSectorBounded [Fintype p] (β : ℝ) (γ : (p → ℝ) → (p → ℝ)) : Prop :=
  ∀ z : p → ℝ, 0 ≤ γ z ⬝ᵥ (β • z - γ z)

theorem isSectorBounded_def [Fintype p] (β : ℝ) (γ : (p → ℝ) → (p → ℝ)) :
    IsSectorBounded β γ = ∀ z : p → ℝ, 0 ≤ γ z ⬝ᵥ (β • z - γ z) := by rfl

@[simp, grind =]
theorem isSectorBounded_iff [Fintype p] {β : ℝ} {γ : (p → ℝ) → (p → ℝ)} :
    IsSectorBounded β γ ↔ ∀ z : p → ℝ, 0 ≤ γ z ⬝ᵥ (β • z - γ z) := by rfl

/-- Any sector-bounded nonlinearity vanishes at the origin: $\gamma(0) = 0$. -/
theorem IsSectorBounded.map_zero [Fintype p] {β : ℝ} {γ : (p → ℝ) → (p → ℝ)}
    (hγ : IsSectorBounded β γ) : γ 0 = 0 := by
  have h0 := hγ 0
  simp only [smul_zero, zero_sub, dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h0
  have hsum : ∑ i : p, γ 0 i * γ 0 i = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (γ 0 i))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (γ 0 i)).mp hsum
  ext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Scalar sector-bound condition $\gamma_0(z)(\beta z - \gamma_0(z)) \ge 0$ for all
$z \in \mathbb{R}$. -/
def IsScalarSectorBounded (β : ℝ) (γ₀ : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ γ₀ z * (β * z - γ₀ z)

theorem isScalarSectorBounded_def (β : ℝ) (γ₀ : ℝ → ℝ) :
    IsScalarSectorBounded β γ₀ = ∀ z : ℝ, 0 ≤ γ₀ z * (β * z - γ₀ z) := by rfl

@[simp, grind =]
theorem isScalarSectorBounded_iff {β : ℝ} {γ₀ : ℝ → ℝ} :
    IsScalarSectorBounded β γ₀ ↔ ∀ z : ℝ, 0 ≤ γ₀ z * (β * z - γ₀ z) := by rfl

theorem IsScalarSectorBounded.map_zero {β : ℝ} {γ₀ : ℝ → ℝ}
    (hγ : IsScalarSectorBounded β γ₀) : γ₀ 0 = 0 := by
  have h0 := hγ 0
  simp only [mul_zero, zero_sub, mul_neg] at h0
  exact mul_self_eq_zero.mp (le_antisymm (by linarith) (mul_self_nonneg (γ₀ 0)))

/-- Coordinatewise lift of a scalar nonlinearity $\gamma_0 : \mathbb{R} \to \mathbb{R}$ to
`Fin 1 → ℝ`. -/
def liftScalarNonlinearity (γ₀ : ℝ → ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z i ↦ γ₀ (z i)

theorem liftScalarNonlinearity_def (γ₀ : ℝ → ℝ) :
    liftScalarNonlinearity γ₀ = fun z i ↦ γ₀ (z i) := by rfl

@[simp, grind =]
theorem liftScalarNonlinearity_apply (γ₀ : ℝ → ℝ) (z : Fin 1 → ℝ) (i : Fin 1) :
    liftScalarNonlinearity γ₀ z i = γ₀ (z i) := by rfl

@[grind =]
theorem isSectorBounded_liftScalarNonlinearity_iff {β : ℝ} {γ₀ : ℝ → ℝ} :
    IsSectorBounded β (liftScalarNonlinearity γ₀) ↔ IsScalarSectorBounded β γ₀ := by
  rw [isSectorBounded_iff, isScalarSectorBounded_iff]
  exact ⟨fun h z ↦ by simpa [dotProduct] using h (fun _ ↦ z),
    fun h z ↦ by simpa [dotProduct] using h (z 0)⟩

/-- Symmetric `(n ⊕ p)` block matrix representing the $[0, \beta]$ sector-bound quadratic form. -/
noncomputable def sectorBoundMatrix [DecidableEq p] (H : Matrix p n ℝ) (β : ℝ) :
    Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  fromBlocks 0 ((2⁻¹ * β) • Hᵀ) ((2⁻¹ * β) • H) (-(1 : Matrix p p ℝ))

theorem sectorBoundMatrix_def [DecidableEq p] (H : Matrix p n ℝ) (β : ℝ) :
    sectorBoundMatrix H β =
      fromBlocks 0 ((2⁻¹ * β) • Hᵀ) ((2⁻¹ * β) • H) (-(1 : Matrix p p ℝ)) := by rfl

theorem isSymm_sectorBoundMatrix [DecidableEq p] (H : Matrix p n ℝ) (β : ℝ) :
    (sectorBoundMatrix H β).IsSymm := by simp [IsSymm, sectorBoundMatrix, fromBlocks_transpose]

/-- Quadratic-form identity
$[x;\ w]^\top M_{\mathrm{sec}}(H, \beta) [x;\ w] = w^\top (\beta H x - w)$. -/
theorem dotProduct_sectorBoundMatrix_mulVec [Fintype n] [Fintype p] [DecidableEq p]
    (H : Matrix p n ℝ) (β : ℝ) (x : n → ℝ) (w : p → ℝ) :
    (Sum.elim x w) ⬝ᵥ sectorBoundMatrix H β *ᵥ (Sum.elim x w) = w ⬝ᵥ (β • (H *ᵥ x) - w) := by
  simp only [sectorBoundMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, zero_add, sumElim_dotProduct_sumElim, smul_mulVec, dotProduct_smul, smul_eq_mul,
    neg_mulVec, one_mulVec, dotProduct_add, dotProduct_neg, dotProduct_sub]
  have htr : x ⬝ᵥ Hᵀ *ᵥ w = w ⬝ᵥ H *ᵥ x := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [htr]; ring

theorem IsSectorBounded.dotProduct_sectorBoundMatrix_nonneg [Fintype n] [Fintype p] [DecidableEq p]
    {β : ℝ} {γ : (p → ℝ) → (p → ℝ)} (hγ : IsSectorBounded β γ) (H : Matrix p n ℝ) (x : n → ℝ) :
    0 ≤ (Sum.elim x (γ (H *ᵥ x))) ⬝ᵥ sectorBoundMatrix H β *ᵥ (Sum.elim x (γ (H *ᵥ x))) := by
  rw [dotProduct_sectorBoundMatrix_mulVec]; exact hγ (H *ᵥ x)

/-- Open-loop Lur'e system state trajectory $x(k + 1) = A x(k) + B u(k) + E \gamma(H x(k))$. -/
def lureTrajectory [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
    A *ᵥ lureTrajectory A B E H γ x₀ u k + B *ᵥ u k +
      E *ᵥ γ (H *ᵥ lureTrajectory A B E H γ x₀ u k)

theorem lureTrajectory_def [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lureTrajectory A B E H γ x₀ u =
      Nat.rec x₀ (fun k xk ↦ A *ᵥ xk + B *ᵥ u k + E *ᵥ γ (H *ᵥ xk)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [lureTrajectory, ih]

@[simp, grind =]
theorem lureTrajectory_zero [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lureTrajectory A B E H γ x₀ u 0 = x₀ := by rfl

@[simp, grind =]
theorem lureTrajectory_succ [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    lureTrajectory A B E H γ x₀ u (k + 1) =
      A *ᵥ lureTrajectory A B E H γ x₀ u k + B *ᵥ u k +
        E *ᵥ γ (H *ᵥ lureTrajectory A B E H γ x₀ u k) := by rfl

/-- Closed-loop Lur'e state trajectory under linear state feedback $u(k) = K x(k)$. -/
def lureClosedLoopTrajectory [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (K : Matrix m n ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
    A *ᵥ lureClosedLoopTrajectory A B E H γ K x₀ k +
      B *ᵥ (K *ᵥ lureClosedLoopTrajectory A B E H γ K x₀ k) +
      E *ᵥ γ (H *ᵥ lureClosedLoopTrajectory A B E H γ K x₀ k)

theorem lureClosedLoopTrajectory_def [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    lureClosedLoopTrajectory A B E H γ K x₀ =
      Nat.rec x₀ (fun _ xk ↦ A *ᵥ xk + B *ᵥ (K *ᵥ xk) + E *ᵥ γ (H *ᵥ xk)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [lureClosedLoopTrajectory, ih]

@[simp, grind =]
theorem lureClosedLoopTrajectory_zero [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    lureClosedLoopTrajectory A B E H γ K x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem lureClosedLoopTrajectory_succ [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    lureClosedLoopTrajectory A B E H γ K x₀ (k + 1) =
      A *ᵥ lureClosedLoopTrajectory A B E H γ K x₀ k +
        B *ᵥ (K *ᵥ lureClosedLoopTrajectory A B E H γ K x₀ k) +
        E *ᵥ γ (H *ᵥ lureClosedLoopTrajectory A B E H γ K x₀ k) := by rfl

theorem lureClosedLoopTrajectory_succ_eq_closedLoop [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    lureClosedLoopTrajectory A B E H γ K x₀ (k + 1) =
      (A + B * K) *ᵥ lureClosedLoopTrajectory A B E H γ K x₀ k +
        E *ᵥ γ (H *ᵥ lureClosedLoopTrajectory A B E H γ K x₀ k) := by
  rw [lureClosedLoopTrajectory_succ, add_mulVec, mulVec_mulVec]

theorem lureClosedLoopTrajectory_eq_lureTrajectory [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    lureClosedLoopTrajectory A B E H γ K x₀ k =
      lureTrajectory A B E H γ x₀
        (fun t ↦ K *ᵥ lureClosedLoopTrajectory A B E H γ K x₀ t) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [lureClosedLoopTrajectory_succ, lureTrajectory_succ, ← ih]

/-- Measured nonlinearity matrix $W_- = [\gamma(H x(0))\ \cdots\ \gamma(H x(T - 1))]$. -/
def nonlinearityDataMatrix [Fintype n] (T : ℕ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (x : ℕ → n → ℝ) : Matrix p (Fin T) ℝ :=
  Matrix.of fun i t ↦ γ (H *ᵥ x t.val) i

theorem nonlinearityDataMatrix_def [Fintype n] (T : ℕ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (x : ℕ → n → ℝ) :
    nonlinearityDataMatrix T H γ x = Matrix.of fun i t ↦ γ (H *ᵥ x t.val) i := by rfl

@[simp, grind =]
theorem nonlinearityDataMatrix_apply [Fintype n] (T : ℕ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (x : ℕ → n → ℝ) (i : p) (t : Fin T) :
    nonlinearityDataMatrix T H γ x i t = γ (H *ᵥ x t.val) i := by rfl

/-- Set $\Sigma_{\mathcal{D}_W} = \{(A, B, E) \mid X_+ = A X_- + B U_- + E W_-\}$ of discrete-time
Lur'e systems consistent with recorded data $(U_-, X_-, X_+, W_-)$. -/
def lureConsistentSystems [Fintype n] [Fintype m] [Fintype p]
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ) :
    Set (Matrix n n ℝ × Matrix n m ℝ × Matrix n p ℝ) :=
  {ABE | Xp = ABE.1 * Xm + ABE.2.1 * Um + ABE.2.2 * Wm}

theorem lureConsistentSystems_def [Fintype n] [Fintype m] [Fintype p]
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ) :
    lureConsistentSystems Um Xm Xp Wm =
      {ABE | Xp = ABE.1 * Xm + ABE.2.1 * Um + ABE.2.2 * Wm} := by rfl

@[simp, grind =]
theorem mem_lureConsistentSystems_iff [Fintype n] [Fintype m] [Fintype p]
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix p T ℝ}
    {ABE : Matrix n n ℝ × Matrix n m ℝ × Matrix n p ℝ} :
    ABE ∈ lureConsistentSystems Um Xm Xp Wm ↔
      Xp = ABE.1 * Xm + ABE.2.1 * Um + ABE.2.2 * Wm := by rfl

theorem mem_lureConsistentSystems_of_lureTrajectory [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (T : ℕ) :
    (A, B, E) ∈ lureConsistentSystems (inputDataMatrix T u)
      (shiftedStatesMinus T (lureTrajectory A B E H γ x₀ u))
      (shiftedStatesPlus T (lureTrajectory A B E H γ x₀ u))
      (nonlinearityDataMatrix T H γ (lureTrajectory A B E H γ x₀ u)) := by
  rw [mem_lureConsistentSystems_iff]; ext i t
  simp [Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct]

/-- Stacked Lur'e data matrix $[X_+;\ -X_-;\ -U_-;\ -W_-]$ on `n ⊕ ((n ⊕ m) ⊕ p)`. -/
def lureDataStack (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ) :
    Matrix (n ⊕ ((n ⊕ m) ⊕ p)) T ℝ :=
  fromRows Xp (fromRows (fromRows (-Xm) (-Um)) (-Wm))

theorem lureDataStack_def (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ) :
    lureDataStack Um Xm Xp Wm = fromRows Xp (fromRows (fromRows (-Xm) (-Um)) (-Wm)) := by rfl

/-- Stacked Lur'e system matrix $[I;\ A^\top;\ B^\top;\ E^\top]$ on `n ⊕ ((n ⊕ m) ⊕ p)`. -/
def lureSystemStack [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) :
    Matrix (n ⊕ ((n ⊕ m) ⊕ p)) n ℝ :=
  fromRows (1 : Matrix n n ℝ) (fromRows (fromRows Aᵀ Bᵀ) Eᵀ)

theorem lureSystemStack_def [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) :
    lureSystemStack A B E = fromRows (1 : Matrix n n ℝ) (fromRows (fromRows Aᵀ Bᵀ) Eᵀ) := by rfl

theorem lureSystemStack_transpose_mul_lureDataStack
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ)
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ) :
    (lureSystemStack A B E)ᵀ * lureDataStack Um Xm Xp Wm =
      Xp - A * Xm - B * Um - E * Wm := by
  simp only [lureSystemStack, lureDataStack, transpose_fromRows, fromCols_mul_fromRows,
    transpose_one, transpose_transpose, Matrix.one_mul, Matrix.mul_neg]
  abel

/-- Quadratic matrix characterization of consistent Lur'e systems
$(A, B, E) \in \Sigma_{\mathcal{D}_W}$. -/
theorem mem_lureConsistentSystems_iff_quad_eq_zero
    [Fintype n] [Fintype m] [Fintype p] [Fintype T] [DecidableEq n]
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix p T ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {E : Matrix n p ℝ} :
    (A, B, E) ∈ lureConsistentSystems Um Xm Xp Wm ↔
      (lureSystemStack A B E)ᵀ *
          (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ) *
          lureSystemStack A B E = 0 := by
  have hprod :
      (lureSystemStack A B E)ᵀ * (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ) *
          lureSystemStack A B E =
        ((lureSystemStack A B E)ᵀ * lureDataStack Um Xm Xp Wm) *
          ((lureSystemStack A B E)ᵀ * lureDataStack Um Xm Xp Wm)ᵀ := by
    simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose]
  rw [hprod, mul_transpose_self_eq_zero_iff, lureSystemStack_transpose_mul_lureDataStack,
    mem_lureConsistentSystems_iff]
  refine ⟨fun h ↦ by rw [h]; abel, fun h ↦ sub_eq_zero.mp ?_⟩
  calc Xp - (A * Xm + B * Um + E * Wm) = Xp - A * Xm - B * Um - E * Wm := by abel
    _ = 0 := h

end LureDynamicsAndData

/-! ### 2. Block LMIs, Semidefinite Program Feasibility, and Data Informativity -/

section LureSDPDefinitions

variable {n m p T ι_x ι_u : Type*}

/-- Secondary `3 × 3` block LMI matrix coupling $N$, $-(2^{-1}\beta) N H^\top$,
$\Psi(Q, R, N, L)$, and $\alpha I$. -/
noncomputable def lureStab2LMIBlock [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) :
    Matrix (n ⊕ (p ⊕ (n ⊕ m))) (n ⊕ (p ⊕ (n ⊕ m))) ℝ :=
  fromBlocks N (fromCols (-(2⁻¹ * β) • (N * Hᵀ)) (costWeightPsi Q R N L)ᵀ)
    (fromRows (-(2⁻¹ * β) • (H * N)) (costWeightPsi Q R N L))
    (fromBlocks (α • (1 : Matrix p p ℝ)) 0 0 (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)))

theorem lureStab2LMIBlock_def [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) :
    lureStab2LMIBlock Q R H β N L α =
      fromBlocks N (fromCols (-(2⁻¹ * β) • (N * Hᵀ)) (costWeightPsi Q R N L)ᵀ)
        (fromRows (-(2⁻¹ * β) • (H * N)) (costWeightPsi Q R N L))
        (fromBlocks (α • (1 : Matrix p p ℝ)) 0 0 (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ))) := by rfl

/-- Primary `7 × 7` data-dependent Lur'e stability LMI matrix on
`(n ⊕ ((n ⊕ m) ⊕ p)) ⊕ (p ⊕ (n ⊕ (n ⊕ m)))`. -/
noncomputable def lureStabLMIBlock [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) :
    Matrix ((n ⊕ ((n ⊕ m) ⊕ p)) ⊕ (p ⊕ (n ⊕ (n ⊕ m))))
      ((n ⊕ ((n ⊕ m) ⊕ p)) ⊕ (p ⊕ (n ⊕ (n ⊕ m)))) ℝ :=
  fromBlocks (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 0)
    (fromRows 0 (fromRows (fromCols 0 (fromCols (fromRows N L) 0))
      (fromCols (α • (1 : Matrix p p ℝ)) 0)))
    (fromRows (fromCols 0 (fromCols 0 (α • (1 : Matrix p p ℝ))))
      (fromRows (fromCols 0 (fromCols (fromCols N Lᵀ) 0)) 0))
    (fromBlocks (α • (1 : Matrix p p ℝ)) (fromCols (-(2⁻¹ * β) • (H * N)) 0)
      (fromRows (-(2⁻¹ * β) • (N * Hᵀ)) 0)
      (fromBlocks N (costWeightPsi Q R N L)ᵀ
        (costWeightPsi Q R N L) (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)))) +
    ε • (fromRows (lureDataStack Um Xm Xp Wm) 0 * (fromRows (lureDataStack Um Xm Xp Wm) 0)ᵀ)

theorem lureStabLMIBlock_def [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) :
    lureStabLMIBlock Q R H β Um Xm Xp Wm N L α η ε =
      fromBlocks (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 0)
        (fromRows 0 (fromRows (fromCols 0 (fromCols (fromRows N L) 0))
          (fromCols (α • (1 : Matrix p p ℝ)) 0)))
        (fromRows (fromCols 0 (fromCols 0 (α • (1 : Matrix p p ℝ))))
          (fromRows (fromCols 0 (fromCols (fromCols N Lᵀ) 0)) 0))
        (fromBlocks (α • (1 : Matrix p p ℝ)) (fromCols (-(2⁻¹ * β) • (H * N)) 0)
          (fromRows (-(2⁻¹ * β) • (N * Hᵀ)) 0)
          (fromBlocks N (costWeightPsi Q R N L)ᵀ
            (costWeightPsi Q R N L) (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)))) +
        ε • (fromRows (lureDataStack Um Xm Xp Wm) 0 *
          (fromRows (lureDataStack Um Xm Xp Wm) 0)ᵀ) := by rfl

/-- Feasibility predicate for the Lur'e data-driven MPC semidefinite program. -/
def IsLureSdpFeasible [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) (x₀ : n → ℝ)
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) : Prop :=
  N.IsSymm ∧ N.PosDef ∧ 0 < α ∧ 0 < η ∧ 0 < ε ∧
    (initialEllipsoidLMIBlock x₀ N).PosDef ∧
    (lureStabLMIBlock Q R H β Um Xm Xp Wm N L α η ε).PosDef ∧
    (lureStab2LMIBlock Q R H β N L α).PosDef ∧
    ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef

theorem isLureSdpFeasible_def [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) (x₀ : n → ℝ)
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) :
    IsLureSdpFeasible Q R H β c d x₀ Um Xm Xp Wm N L α η ε =
      (N.IsSymm ∧ N.PosDef ∧ 0 < α ∧ 0 < η ∧ 0 < ε ∧
        (initialEllipsoidLMIBlock x₀ N).PosDef ∧
        (lureStabLMIBlock Q R H β Um Xm Xp Wm N L α η ε).PosDef ∧
        (lureStab2LMIBlock Q R H β N L α).PosDef ∧
        ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef) := by rfl

@[simp, grind =]
theorem isLureSdpFeasible_iff [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix p T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ} :
    IsLureSdpFeasible Q R H β c d x₀ Um Xm Xp Wm N L α η ε ↔
      N.IsSymm ∧ N.PosDef ∧ 0 < α ∧ 0 < η ∧ 0 < ε ∧
        (initialEllipsoidLMIBlock x₀ N).PosDef ∧
        (lureStabLMIBlock Q R H β Um Xm Xp Wm N L α η ε).PosDef ∧
        (lureStab2LMIBlock Q R H β N L α).PosDef ∧
        ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef := by rfl

/-- Set of Lur'e systems $(A, B, E)$ certified by state feedback $K$. -/
def lureCertifiedSystems [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (α : ℝ) (K : Matrix m n ℝ) :
    Set (Matrix n n ℝ × Matrix n m ℝ × Matrix n p ℝ) :=
  {ABE | (ABE.1 + ABE.2.1 * K).IsSchurStable ∧
    Tendsto (lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀) atTop (𝓝 0) ∧
    (∀ k : ℕ,
      lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k ∈ stateConstraintSet c ∧
        K *ᵥ lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k ∈ inputConstraintSet d) ∧
    Summable (fun k : ℕ ↦
      stageCost Q R (lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k)
        (K *ᵥ lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k)) ∧
    infiniteHorizonCost Q R (lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀)
      (fun k ↦ K *ᵥ lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k) ≤ α}

theorem lureCertifiedSystems_def [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (α : ℝ) (K : Matrix m n ℝ) :
    lureCertifiedSystems Q R H γ c d x₀ α K =
      {ABE | (ABE.1 + ABE.2.1 * K).IsSchurStable ∧
        Tendsto (lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀) atTop (𝓝 0) ∧
        (∀ k : ℕ,
          lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k ∈ stateConstraintSet c ∧
            K *ᵥ lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k ∈
              inputConstraintSet d) ∧
        Summable (fun k : ℕ ↦
          stageCost Q R (lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k)
            (K *ᵥ lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k)) ∧
        infiniteHorizonCost Q R (lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀)
          (fun k ↦ K *ᵥ lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k) ≤ α} := by rfl

@[simp, grind =]
theorem mem_lureCertifiedSystems_iff [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ}
    {γ : (p → ℝ) → (p → ℝ)} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ}
    {x₀ : n → ℝ} {α : ℝ} {K : Matrix m n ℝ}
    {ABE : Matrix n n ℝ × Matrix n m ℝ × Matrix n p ℝ} :
    ABE ∈ lureCertifiedSystems Q R H γ c d x₀ α K ↔
      (ABE.1 + ABE.2.1 * K).IsSchurStable ∧
        Tendsto (lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀) atTop (𝓝 0) ∧
        (∀ k : ℕ,
          lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k ∈ stateConstraintSet c ∧
            K *ᵥ lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k ∈
              inputConstraintSet d) ∧
        Summable (fun k : ℕ ↦
          stageCost Q R (lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k)
            (K *ᵥ lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k)) ∧
        infiniteHorizonCost Q R (lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀)
          (fun k ↦ K *ᵥ lureClosedLoopTrajectory ABE.1 ABE.2.1 ABE.2.2 H γ K x₀ k) ≤ α := by rfl

/-- Data informativity for robust LMI-based MPC of uncertain Lur'e systems. -/
def IsInformativeForLureMPC [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ)
    (α : ℝ) : Prop :=
  0 < α ∧ IsSectorBounded β γ ∧
    IsInformativeFor (lureConsistentSystems Um Xm Xp Wm)
      (lureCertifiedSystems Q R H γ c d x₀ α)

theorem isInformativeForLureMPC_def [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (γ : (p → ℝ) → (p → ℝ)) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ)
    (x₀ : n → ℝ) (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) (Wm : Matrix p T ℝ) (α : ℝ) :
    IsInformativeForLureMPC Q R H β γ c d x₀ Um Xm Xp Wm α =
      (0 < α ∧ IsSectorBounded β γ ∧
        IsInformativeFor (lureConsistentSystems Um Xm Xp Wm)
          (lureCertifiedSystems Q R H γ c d x₀ α)) := by rfl

@[simp, grind =]
theorem isInformativeForLureMPC_iff [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {γ : (p → ℝ) → (p → ℝ)} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ}
    {x₀ : n → ℝ} {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix p T ℝ} {α : ℝ} :
    IsInformativeForLureMPC Q R H β γ c d x₀ Um Xm Xp Wm α ↔
      0 < α ∧ IsSectorBounded β γ ∧
        ∃ K : Matrix m n ℝ,
          lureConsistentSystems Um Xm Xp Wm ⊆ lureCertifiedSystems Q R H γ c d x₀ α K := by
  rw [isInformativeForLureMPC_def, isInformativeFor_iff]

end LureSDPDefinitions

/-! ### 3. Exact Schur Complements, Scaling Identity, and Matrix Finsler Bridge -/

section SchurAndFinsler

variable {n m p T : Type*}

private lemma posDef_reindex {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (e : ι₁ ≃ ι₂) {M : Matrix ι₁ ι₁ ℝ} (hM : M.PosDef) : (M.reindex e e).PosDef := by
  cases nonempty_fintype ι₁; cases nonempty_fintype ι₂
  have hMs : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun y hy ↦ ?_
  · ext i j; simpa [reindex_apply] using congrFun (congrFun hMs (e.symm i)) (e.symm j)
  · have hne : y ∘ e ≠ 0 := fun h0 ↦ hy (by ext i; simpa using congrFun h0 (e.symm i))
    have hpos := hM.dotProduct_mulVec_pos hne
    have hq : star (y ∘ e) ⬝ᵥ M *ᵥ (y ∘ e) = star y ⬝ᵥ (M.reindex e e) *ᵥ y := by
      simp only [star_trivial, dotProduct, mulVec, reindex_apply, submatrix_apply,
        Function.comp_apply]
      symm
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.sum_comp]
      simp only [e.symm_apply_apply]
    rwa [hq] at hpos

private lemma posDef_reindex_iff {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (e : ι₁ ≃ ι₂) (M : Matrix ι₁ ι₁ ℝ) : (M.reindex e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa using posDef_reindex e.symm h, posDef_reindex e⟩

private lemma posDef_congr_injective {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {M : Matrix ι₁ ι₁ ℝ} (S : Matrix ι₁ ι₂ ℝ)
    (hinj : Function.Injective S.mulVec) (hM : M.PosDef) : (Sᵀ * M * S).PosDef := by
  have hMs : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun x hx ↦ ?_
  · change (Sᵀ * M * S)ᵀ = Sᵀ * M * S
    rw [transpose_mul, transpose_mul, transpose_transpose, hMs.eq, Matrix.mul_assoc]
  · have hSx : S *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (h0.trans (mulVec_zero S).symm))
    simpa only [star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose] using hM.dotProduct_mulVec_pos hSx

private lemma posDef_congr_invertible_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M S : Matrix ι ι ℝ) [Invertible S] : (Sᵀ * M * S).PosDef ↔ M.PosDef := by
  have hinjS : Function.Injective S.mulVec := fun x y h ↦ by
    calc x = ⅟S *ᵥ (S *ᵥ x) := by simp [mulVec_mulVec]
      _ = ⅟S *ᵥ (S *ᵥ y) := by rw [h]
      _ = y := by simp [mulVec_mulVec]
  have hinjInv : Function.Injective (⅟S).mulVec := fun x y h ↦ by
    calc x = S *ᵥ (⅟S *ᵥ x) := by simp [mulVec_mulVec]
      _ = S *ᵥ (⅟S *ᵥ y) := by rw [h]
      _ = y := by simp [mulVec_mulVec]
  refine ⟨fun h ↦ ?_, posDef_congr_injective S hinjS⟩
  have h' := posDef_congr_injective (⅟S) hinjInv h
  have heq : (⅟S)ᵀ * (Sᵀ * M * S) * ⅟S = M := by
    calc (⅟S)ᵀ * (Sᵀ * M * S) * ⅟S
        = (S * ⅟S)ᵀ * M * (S * ⅟S) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = M := by simp
  rwa [heq] at h'

private lemma posSemidef_transpose_mul_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Finite ι₂]
    {M : Matrix ι₁ ι₁ ℝ} (S : Matrix ι₁ ι₂ ℝ) (hM : M.PosSemidef) : (Sᵀ * M * S).PosSemidef := by
  cases nonempty_fintype ι₂
  have hMs : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ?_) fun x ↦ ?_
  · change (Sᵀ * M * S)ᵀ = Sᵀ * M * S
    rw [transpose_mul, transpose_mul, transpose_transpose, hMs.eq, Matrix.mul_assoc]
  · simpa only [star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose] using hM.dotProduct_mulVec_nonneg (S *ᵥ x)

private lemma inv_smul_one (ι : Type*) [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix ι ι ℝ))⁻¹ = α⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hα.ne', Matrix.mul_one, one_smul]

/-- Square-root-free Schur characterization of positive definiteness for `lureStab2LMIBlock`. -/
theorem lureStab2LMIBlock_posDef_iff [Fintype n] [Fintype m] [Finite p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α : ℝ}
    (hα : 0 < α) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (lureStab2LMIBlock Q R H β N L α).PosDef ↔
      (fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
        (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ))).PosDef := by
  let e := (Equiv.sumAssoc n p (n ⊕ m)).symm
  let P₁₁ : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
    fromBlocks N (-(2⁻¹ * β) • (N * Hᵀ)) (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ))
  let Y : Matrix (n ⊕ p) (n ⊕ m) ℝ := fromRows (costWeightPsi Q R N L)ᵀ 0
  have hre : (lureStab2LMIBlock Q R H β N L α).reindex e e =
      fromBlocks P₁₁ Y Yᵀ (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) := by
    ext ((i | j) | k) ((i' | j') | k') <;> simp [e, lureStab2LMIBlock, P₁₁, Y]
  rw [← posDef_reindex_iff e, hre,
    Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₂₂ P₁₁ Y (Matrix.PosDef.one.smul hα),
    inv_smul_one (n ⊕ m) hα]
  have hsub :
      P₁₁ - Y * (α⁻¹ • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) * Yᵀ =
        fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
          (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ)) := by
    have hYY : Y * (α⁻¹ • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) * Yᵀ =
        fromBlocks (α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) 0 0 0 := by
      simp only [Y, Matrix.mul_smul, smul_mul, Matrix.mul_one, transpose_fromRows,
        transpose_transpose, transpose_zero, fromRows_mul_fromCols, Matrix.mul_zero,
        Matrix.zero_mul, fromBlocks_smul, smul_zero, costWeightPsi_transpose_mul_self hQ hR N L]
    rw [hYY]; ext (i | j) (i' | j') <;> simp [P₁₁]
  rw [hsub]

/-- Swapped `(p ⊕ n)` permutation form of `lureStab2LMIBlock_posDef_iff`. -/
theorem lureStab2LMIBlock_posDef_iff_swapped [Fintype n] [Fintype m] [Finite p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α : ℝ}
    (hα : 0 < α) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (lureStab2LMIBlock Q R H β N L α).PosDef ↔
      (fromBlocks (α • (1 : Matrix p p ℝ)) (-(2⁻¹ * β) • (H * N))
        (-(2⁻¹ * β) • (N * Hᵀ)) (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L))).PosDef := by
  rw [lureStab2LMIBlock_posDef_iff hα hQ hR, ← posDef_reindex_iff (Equiv.sumComm n p)]
  have hre :
      (fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
          (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ))).reindex
        (Equiv.sumComm n p) (Equiv.sumComm n p) =
      fromBlocks (α • (1 : Matrix p p ℝ)) (-(2⁻¹ * β) • (H * N))
        (-(2⁻¹ * β) • (N * Hᵀ)) (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) := by
    ext (j | i) (j' | i') <;> simp [Equiv.sumComm]
  rw [hre]

/-- Inner `(n ⊕ p)` Schur kernel matrix $M_0$ associated with `lureStab2LMIBlock`. -/
noncomputable def lureThetaKernel [Fintype n] [Fintype m] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  fromBlocks (α • N - (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
    (-(2⁻¹ * β) • (H * N)) (1 : Matrix p p ℝ)

theorem lureThetaKernel_def [Fintype n] [Fintype m] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) :
    lureThetaKernel Q R H β N L α =
      fromBlocks (α • N - (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
        (-(2⁻¹ * β) • (H * N)) (1 : Matrix p p ℝ) := by rfl

/-- Block-diagonal gain lift matrix $J_0 = \mathrm{diag}([N;\ L], I)$. -/
def lureGainLift [DecidableEq p] (N : Matrix n n ℝ) (L : Matrix m n ℝ) :
    Matrix ((n ⊕ m) ⊕ p) (n ⊕ p) ℝ :=
  fromBlocks (fromRows N L) 0 0 (1 : Matrix p p ℝ)

theorem lureGainLift_def [DecidableEq p] (N : Matrix n n ℝ) (L : Matrix m n ℝ) :
    lureGainLift N L = fromBlocks (fromRows N L) 0 0 (1 : Matrix p p ℝ) := by rfl

/-- Lower-right block $M_{22} = -J_0 (\alpha M_0^{-1}) J_0^\top$ of the Lur'e Finsler weight
matrix. -/
noncomputable def lureTheta₂₂ [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ :=
  -(lureGainLift N L * (α • (lureThetaKernel Q R H β N L α)⁻¹) * (lureGainLift N L)ᵀ)

theorem lureTheta₂₂_def [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) :
    lureTheta₂₂ Q R H β N L α =
      -(lureGainLift N L * (α • (lureThetaKernel Q R H β N L α)⁻¹) * (lureGainLift N L)ᵀ) := by
  rfl

/-- Full block-diagonal Finsler weight matrix $\Theta = \mathrm{diag}(N, M_{22})$ on
`n ⊕ ((n ⊕ m) ⊕ p)`. -/
noncomputable def lureThetaMatrix [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) :
    Matrix (n ⊕ ((n ⊕ m) ⊕ p)) (n ⊕ ((n ⊕ m) ⊕ p)) ℝ :=
  fromBlocks N 0 0 (lureTheta₂₂ Q R H β N L α)

theorem lureThetaMatrix_def [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) :
    lureThetaMatrix Q R H β N L α = fromBlocks N 0 0 (lureTheta₂₂ Q R H β N L α) := by rfl

/-- Exact scaling relation $S_\alpha M_0 S_\alpha = \alpha C_{65}$, positive-definiteness transfer
to `lureThetaKernel`, and inverse identity $S_\alpha C_{65}^{-1} S_\alpha = \alpha M_0^{-1}$. -/
theorem posDef_lureThetaKernel_and_scaling [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α : ℝ} (hα : 0 < α)
    (hC₆₅ : (fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
      (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ))).PosDef) :
    (lureThetaKernel Q R H β N L α).PosDef ∧
      fromBlocks (1 : Matrix n n ℝ) 0 0 (α • (1 : Matrix p p ℝ)) *
          (fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
            (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ)))⁻¹ *
          fromBlocks (1 : Matrix n n ℝ) 0 0 (α • (1 : Matrix p p ℝ)) =
        α • (lureThetaKernel Q R H β N L α)⁻¹ := by
  let C₆₅ : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
    fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
      (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ))
  let M₀ := lureThetaKernel Q R H β N L α
  let S_α : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks (1 : Matrix n n ℝ) 0 0 (α • 1)
  let S_inv : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks (1 : Matrix n n ℝ) 0 0 (α⁻¹ • 1)
  have hS_mul : S_α * S_inv = 1 := by
    simp only [S_α, S_inv, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_one, Matrix.mul_smul, smul_zero, smul_smul, inv_mul_cancel₀ hα.ne',
      one_smul, fromBlocks_one]
  have hS_mul' : S_inv * S_α = 1 := by
    simp only [S_α, S_inv, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_one, Matrix.mul_smul, smul_zero, smul_smul, mul_inv_cancel₀ hα.ne',
      one_smul, fromBlocks_one]
  let _ : Invertible S_α := ⟨S_inv, hS_mul', hS_mul⟩
  have hS_symm : S_αᵀ = S_α := by simp [S_α, fromBlocks_transpose]
  have hscale : S_αᵀ * M₀ * S_α = α • C₆₅ := by
    rw [hS_symm]
    simp only [S_α, M₀, lureThetaKernel, C₆₅, fromBlocks_multiply, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromBlocks_smul,
      Matrix.mul_smul, smul_mul, smul_zero, smul_sub, smul_smul, mul_inv_cancel₀ hα.ne',
      one_smul, mul_comm α]
  have hM₀ : M₀.PosDef := by
    rw [← posDef_congr_invertible_iff M₀ S_α, hscale]; exact hC₆₅.smul hα
  let _ : Invertible C₆₅ := hC₆₅.isUnit.invertible
  let _ : Invertible M₀ := hM₀.isUnit.invertible
  refine ⟨hM₀, ?_⟩
  have hSM : S_α * M₀ = α • (C₆₅ * S_inv) := by
    calc S_α * M₀ = (S_αᵀ * M₀ * S_α) * S_inv := by
          rw [hS_symm, Matrix.mul_assoc _ S_α S_inv, hS_mul, Matrix.mul_one]
      _ = α • (C₆₅ * S_inv) := by rw [hscale, smul_mul]
  have hprod : (S_α * C₆₅⁻¹ * S_α) * M₀ = α • (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ) := by
    calc (S_α * C₆₅⁻¹ * S_α) * M₀
        = S_α * (C₆₅⁻¹ * (S_α * M₀)) := by simp only [Matrix.mul_assoc]
      _ = α • (S_α * ((C₆₅⁻¹ * C₆₅) * S_inv)) := by
          rw [hSM]; simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = α • (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ) := by
          rw [Matrix.inv_mul_of_invertible, Matrix.one_mul, hS_mul]
  calc S_α * C₆₅⁻¹ * S_α
      = (S_α * C₆₅⁻¹ * S_α) * (M₀ * M₀⁻¹) := by
        rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = ((S_α * C₆₅⁻¹ * S_α) * M₀) * M₀⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = α • M₀⁻¹ := by rw [hprod, smul_mul, Matrix.one_mul]

/-- Exact Schur reduction of the `7 × 7` LMI `lureStabLMIBlock` to `lureStab2LMIBlock` and the
block-diagonal Finsler data inequality. -/
theorem lureStabLMIBlock_posDef_iff [Fintype n] [Fintype m] [Fintype p] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix p T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hNs : N.IsSymm) (hα : 0 < α) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (lureStabLMIBlock Q R H β Um Xm Xp Wm N L α η ε).PosDef ↔
      (lureStab2LMIBlock Q R H β N L α).PosDef ∧
        (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 (lureTheta₂₂ Q R H β N L α) +
          ε • (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ)).PosDef := by
  let κ₁ := n ⊕ ((n ⊕ m) ⊕ p)
  let σ₂ : p ⊕ (n ⊕ (n ⊕ m)) ≃ (n ⊕ p) ⊕ (n ⊕ m) :=
    (Equiv.sumAssoc p n (n ⊕ m)).symm.trans ((Equiv.sumComm p n).sumCongr (Equiv.refl (n ⊕ m)))
  let e : (κ₁ ⊕ (p ⊕ (n ⊕ (n ⊕ m)))) ≃ ((κ₁ ⊕ (n ⊕ p)) ⊕ (n ⊕ m)) :=
    ((Equiv.refl κ₁).sumCongr σ₂).trans (Equiv.sumAssoc κ₁ (n ⊕ p) (n ⊕ m)).symm
  let D_W := lureDataStack Um Xm Xp Wm
  let A₁₁ : Matrix κ₁ κ₁ ℝ := fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 0 + ε • (D_W * D_Wᵀ)
  let S_α : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks (1 : Matrix n n ℝ) 0 0 (α • 1)
  let J₂₃₄ : Matrix ((n ⊕ m) ⊕ p) (n ⊕ p) ℝ := lureGainLift N L * S_α
  let B₁₂ : Matrix κ₁ (n ⊕ p) ℝ := fromRows 0 J₂₃₄
  let P₂₂ : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
    fromBlocks N (-(2⁻¹ * β) • (N * Hᵀ)) (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ))
  let Y₇ : Matrix (κ₁ ⊕ (n ⊕ p)) (n ⊕ m) ℝ := fromRows 0 (fromRows (costWeightPsi Q R N L)ᵀ 0)
  have hdata :
      fromRows D_W (0 : Matrix (p ⊕ (n ⊕ (n ⊕ m))) T ℝ) *
          (fromRows D_W (0 : Matrix (p ⊕ (n ⊕ (n ⊕ m))) T ℝ))ᵀ =
        fromBlocks (D_W * D_Wᵀ) 0 0 0 := by
    simp only [transpose_fromRows, transpose_zero, fromRows_mul_fromCols, Matrix.mul_zero,
      Matrix.zero_mul]
  have hBt_eq : B₁₂ᵀ = fromCols 0 (fromBlocks (fromCols N Lᵀ) 0 0 (α • 1)) := by
    change (fromRows (0 : Matrix n (n ⊕ p) ℝ) J₂₃₄)ᵀ = _
    simp [J₂₃₄, lureGainLift, S_α, fromBlocks_multiply, fromBlocks_transpose,
      transpose_fromRows, hNs.eq]
  have hre :
      (lureStabLMIBlock Q R H β Um Xm Xp Wm N L α η ε).reindex e e =
        fromBlocks (fromBlocks A₁₁ B₁₂ B₁₂ᵀ P₂₂) Y₇ Y₇ᵀ
          (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) := by
    rw [lureStabLMIBlock_def, hdata, hBt_eq]
    ext (((i₁ | ((i₂ | i₃) | i₄)) | (i₆ | i₅)) | i₇)
        (((j₁ | ((j₂ | j₃) | j₄)) | (j₆ | j₅)) | j₇) <;>
      simp [e, σ₂, A₁₁, D_W, B₁₂, J₂₃₄, lureGainLift, S_α, P₂₂, Y₇, fromBlocks_multiply]
  rw [← posDef_reindex_iff e, hre,
    Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₂₂
      (fromBlocks A₁₁ B₁₂ B₁₂ᵀ P₂₂) Y₇ (Matrix.PosDef.one.smul hα),
    inv_smul_one (n ⊕ m) hα]
  let C₆₅ : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
    fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
      (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ))
  have hstep1 :
      fromBlocks A₁₁ B₁₂ B₁₂ᵀ P₂₂ - Y₇ * (α⁻¹ • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) * Y₇ᵀ =
        fromBlocks A₁₁ B₁₂ B₁₂ᵀ C₆₅ := by
    have hY₇ :
        Y₇ * (α⁻¹ • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) * Y₇ᵀ =
          fromBlocks 0 0 0 (fromBlocks (α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) 0 0 0) := by
      simp only [Y₇, Matrix.mul_smul, smul_mul, Matrix.mul_one, transpose_fromRows,
        transpose_transpose, transpose_zero, fromRows_mul_fromCols, Matrix.mul_zero,
        Matrix.zero_mul, fromBlocks_smul, smul_zero, costWeightPsi_transpose_mul_self hQ hR N L]
    rw [hY₇]; ext (x | (i | j)) (x' | (i' | j')) <;> simp [P₂₂, C₆₅]
  rw [hstep1, Matrix.posDef_fromBlocks_transpose_iff_of_posDef₂₂,
    ← lureStab2LMIBlock_posDef_iff hα hQ hR]
  refine and_congr_right fun hStab2 ↦ ?_
  have hC₆₅ : C₆₅.PosDef := (lureStab2LMIBlock_posDef_iff hα hQ hR).mp hStab2
  have hscale := (posDef_lureThetaKernel_and_scaling hα hC₆₅).2
  have hS_symm : S_αᵀ = S_α := by simp [S_α, fromBlocks_transpose]
  have hB₁₂ : B₁₂ * C₆₅⁻¹ * B₁₂ᵀ = fromBlocks 0 0 0 (-lureTheta₂₂ Q R H β N L α) := by
    have hJ : J₂₃₄ * C₆₅⁻¹ * J₂₃₄ᵀ = -lureTheta₂₂ Q R H β N L α := by
      calc J₂₃₄ * C₆₅⁻¹ * J₂₃₄ᵀ
          = lureGainLift N L * (S_α * C₆₅⁻¹ * S_α) * (lureGainLift N L)ᵀ := by
            simp only [J₂₃₄, transpose_mul, hS_symm, Matrix.mul_assoc]
        _ = lureGainLift N L * (α • (lureThetaKernel Q R H β N L α)⁻¹) *
              (lureGainLift N L)ᵀ := by rw [hscale]
        _ = -lureTheta₂₂ Q R H β N L α := by simp [lureTheta₂₂]
    calc B₁₂ * C₆₅⁻¹ * B₁₂ᵀ
        = fromRows 0 (J₂₃₄ * C₆₅⁻¹) * fromCols 0 J₂₃₄ᵀ := by
          change (fromRows 0 J₂₃₄ * C₆₅⁻¹) * (fromRows 0 J₂₃₄)ᵀ = _
          rw [fromRows_mul, Matrix.zero_mul, transpose_fromRows, transpose_zero]
      _ = fromBlocks 0 0 0 (-lureTheta₂₂ Q R H β N L α) := by
          rw [fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, hJ]
  have hfinal :
      A₁₁ - B₁₂ * C₆₅⁻¹ * B₁₂ᵀ =
        fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 (lureTheta₂₂ Q R H β N L α) +
          ε • (D_W * D_Wᵀ) := by
    rw [hB₁₂]
    calc A₁₁ - fromBlocks 0 0 0 (-lureTheta₂₂ Q R H β N L α)
        = (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 0 -
            fromBlocks 0 0 0 (-lureTheta₂₂ Q R H β N L α)) + ε • (D_W * D_Wᵀ) :=
          add_sub_right_comm _ _ _
      _ = fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 (lureTheta₂₂ Q R H β N L α) +
            ε • (D_W * D_Wᵀ) := by congr 1; ext (i | j) (i' | j') <;> simp
  rw [hfinal]

/-- Equivalence between the quadratic Finsler inequality and positive definiteness of the
`2 × 2` Lur'e S-procedure matrix. -/
theorem lure_sProcedure_posDef_iff_theta_quad [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α : ℝ}
    (hNs : N.IsSymm) (hN : N.PosDef) (hα : 0 < α)
    (hM₀ : (lureThetaKernel Q R H β N L α).PosDef)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix n p ℝ) :
    let P : Matrix n n ℝ := α • N⁻¹
    let K : Matrix m n ℝ := L * N⁻¹
    let A_K : Matrix n n ℝ := A + B * K
    (fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
        (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ)
        (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
        ((1 : Matrix p p ℝ) - Eᵀ * P * E)).PosDef ↔
      (N + (fromRows (fromRows Aᵀ Bᵀ) Eᵀ)ᵀ * lureTheta₂₂ Q R H β N L α *
        fromRows (fromRows Aᵀ Bᵀ) Eᵀ).PosDef := by
  intro P K A_K
  let _ : Invertible N := hN.isUnit.invertible
  let M₀ := lureThetaKernel Q R H β N L α
  let Z₀ : Matrix ((n ⊕ m) ⊕ p) n ℝ := fromRows (fromRows Aᵀ Bᵀ) Eᵀ
  let A_NL : Matrix n n ℝ := A * N + B * L
  let W : Matrix n (n ⊕ p) ℝ := fromCols A_NL E
  let J₀ : Matrix ((n ⊕ m) ⊕ p) (n ⊕ p) ℝ := lureGainLift N L
  have hJZ : J₀ᵀ * Z₀ = Wᵀ := by
    simp only [J₀, lureGainLift, Z₀, W, A_NL, fromBlocks_transpose, transpose_fromRows,
      transpose_zero, transpose_one, fromBlocks_mul_fromRows, fromCols_mul_fromRows,
      Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, transpose_fromCols, transpose_add,
      transpose_mul, hNs.eq]
  have hZΘZ : Z₀ᵀ * lureTheta₂₂ Q R H β N L α * Z₀ = -(W * (α • M₀⁻¹) * Wᵀ) := by
    have h1 : Z₀ᵀ * J₀ = W := by
      simpa only [transpose_mul, transpose_transpose] using congrArg transpose hJZ
    change Z₀ᵀ * -(J₀ * (α • M₀⁻¹) * J₀ᵀ) * Z₀ = -(W * (α • M₀⁻¹) * Wᵀ)
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    calc Z₀ᵀ * (J₀ * (α • M₀⁻¹) * J₀ᵀ) * Z₀
        = ((Z₀ᵀ * J₀) * (α • M₀⁻¹)) * (J₀ᵀ * Z₀) := by simp only [Matrix.mul_assoc]
      _ = W * (α • M₀⁻¹) * Wᵀ := by rw [h1, hJZ]
  rw [hZΘZ, ← sub_eq_add_neg]
  have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
  have hscale_N :
      (N - W * (α • M₀⁻¹) * Wᵀ).PosDef ↔ (α⁻¹ • N - W * M₀⁻¹ * Wᵀ).PosDef := by
    have heq : α⁻¹ • (N - W * (α • M₀⁻¹) * Wᵀ) = α⁻¹ • N - W * M₀⁻¹ * Wᵀ := by
      rw [smul_sub, Matrix.mul_smul, smul_mul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    rw [← heq]
    exact ⟨fun h ↦ h.smul hαinv, fun h ↦ by
      simpa only [smul_smul, mul_inv_cancel₀ hα.ne', one_smul] using h.smul hα⟩
  have hNα_inv : (α⁻¹ • N)⁻¹ = P := by
    refine Matrix.inv_eq_right_inv ?_; dsimp only [P]
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hα.ne', one_smul, Matrix.mul_inv_of_invertible]
  rw [hscale_N, ← Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₂₂ (α⁻¹ • N) W hM₀,
    Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₁₁ (hN.smul hαinv) W M₀, hNα_inv]
  let T_N : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks N⁻¹ 0 0 (1 : Matrix p p ℝ)
  let T_inv : Matrix (n ⊕ p) (n ⊕ p) ℝ := fromBlocks N 0 0 (1 : Matrix p p ℝ)
  have hT₁ : T_N * T_inv = 1 := by
    simp [T_N, T_inv, fromBlocks_multiply, Matrix.inv_mul_of_invertible, fromBlocks_one]
  have hT₂ : T_inv * T_N = 1 := by
    simp [T_N, T_inv, fromBlocks_multiply, Matrix.mul_inv_of_invertible, fromBlocks_one]
  let _ : Invertible T_N := ⟨T_inv, hT₂, hT₁⟩
  have hNinv_symm : (N⁻¹)ᵀ = N⁻¹ := by rw [transpose_nonsing_inv, hNs.eq]
  have hAK_N : A_K * N = A_NL := by
    dsimp only [A_K, K, A_NL]
    rw [Matrix.add_mul, Matrix.mul_assoc B, Matrix.mul_assoc L,
      Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hNinv_ANL : A_NL * N⁻¹ = A_K := by
    rw [← hAK_N, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hANL_t_Ninv : N⁻¹ * A_NLᵀ = A_Kᵀ := by
    have := congrArg transpose hNinv_ANL; rwa [transpose_mul, hNinv_symm] at this
  have hcongr :
      T_Nᵀ * (M₀ - Wᵀ * P * W) * T_N =
        fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
          (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ)
          (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
          ((1 : Matrix p p ℝ) - Eᵀ * P * E) := by
    have hTN_symm : T_Nᵀ = T_N := by simp [T_N, fromBlocks_transpose, hNinv_symm]
    have hsub_blocks :
        M₀ - Wᵀ * P * W =
          fromBlocks (α • N - (Nᵀ * Q * N + Lᵀ * R * L) - A_NLᵀ * P * A_NL)
            (-(2⁻¹ * β) • (N * Hᵀ) - A_NLᵀ * P * E)
            (-(2⁻¹ * β) • (H * N) - Eᵀ * P * A_NL)
            ((1 : Matrix p p ℝ) - Eᵀ * P * E) := by
      have hWPW : Wᵀ * P * W =
          fromBlocks (A_NLᵀ * P * A_NL) (A_NLᵀ * P * E) (Eᵀ * P * A_NL) (Eᵀ * P * E) := by
        simp [W, transpose_fromCols, Matrix.mul_assoc]
      rw [hWPW]; ext (i | j) (i' | j') <;> simp [M₀, lureThetaKernel]
    rw [hTN_symm, hsub_blocks]
    simp only [T_N, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, Matrix.one_mul]
    congr 1
    · have h1 : N⁻¹ * (α • N) * N⁻¹ = P := by
        dsimp only [P]; rw [Matrix.mul_smul, smul_mul, Matrix.inv_mul_of_invertible, Matrix.one_mul]
      have h2 : N⁻¹ * (Nᵀ * Q * N + Lᵀ * R * L) * N⁻¹ = Q + Kᵀ * R * K := by
        dsimp only [K]
        rw [hNs.eq, transpose_mul, hNinv_symm, Matrix.mul_add, Matrix.add_mul]
        congr 1
        · calc N⁻¹ * (N * Q * N) * N⁻¹
              = (N⁻¹ * N) * Q * (N * N⁻¹) := by simp [Matrix.mul_assoc]
            _ = Q := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
                Matrix.one_mul, Matrix.mul_one]
        · simp [Matrix.mul_assoc]
      have h3 : N⁻¹ * (A_NLᵀ * P * A_NL) * N⁻¹ = A_Kᵀ * P * A_K := by
        calc N⁻¹ * (A_NLᵀ * P * A_NL) * N⁻¹
            = (N⁻¹ * A_NLᵀ) * P * (A_NL * N⁻¹) := by simp [Matrix.mul_assoc]
          _ = A_Kᵀ * P * A_K := by rw [hANL_t_Ninv, hNinv_ANL]
      calc N⁻¹ * (α • N - (Nᵀ * Q * N + Lᵀ * R * L) - A_NLᵀ * P * A_NL) * N⁻¹
          = N⁻¹ * (α • N) * N⁻¹ - N⁻¹ * (Nᵀ * Q * N + Lᵀ * R * L) * N⁻¹ -
              N⁻¹ * (A_NLᵀ * P * A_NL) * N⁻¹ := by simp [Matrix.mul_sub, Matrix.sub_mul]
        _ = P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K) := by rw [h1, h2, h3]; abel
    · have h1 : N⁻¹ * (-(2⁻¹ * β) • (N * Hᵀ)) = -((2⁻¹ * β) • Hᵀ) := by
        rw [neg_smul, Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc,
          Matrix.inv_mul_of_invertible, Matrix.one_mul]
      have h2 : N⁻¹ * (A_NLᵀ * P * E) = A_Kᵀ * P * E := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hANL_t_Ninv]
      rw [Matrix.mul_sub, h1, h2, Matrix.neg_mul, Matrix.neg_mul]; abel
    · have h1 : (-(2⁻¹ * β) • (H * N)) * N⁻¹ = -((2⁻¹ * β) • H) := by
        rw [neg_smul, Matrix.neg_mul, smul_mul, Matrix.mul_assoc,
          Matrix.mul_inv_of_invertible, Matrix.mul_one]
      have h2 : (Eᵀ * P * A_NL) * N⁻¹ = Eᵀ * P * A_K := by rw [Matrix.mul_assoc, hNinv_ANL]
      rw [Matrix.sub_mul, h1, h2, Matrix.neg_mul, Matrix.neg_mul]; abel
  rw [← posDef_congr_invertible_iff (M₀ - Wᵀ * P * W) T_N, hcongr]

/-- Reverse Schur complement deriving positive definiteness of the `2 × 2` Lur'e S-procedure
matrix for every consistent system $(A, B, E) \in \Sigma_{\mathcal{D}_W}$. -/
theorem lure_sProcedure_matrix_posDef [Fintype n] [Fintype m] [Fintype p] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix p T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hNs : N.IsSymm) (hN : N.PosDef) (hα : 0 < α) (hη : 0 < η)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hStab : (lureStabLMIBlock Q R H β Um Xm Xp Wm N L α η ε).PosDef)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {E : Matrix n p ℝ}
    (hABE : (A, B, E) ∈ lureConsistentSystems Um Xm Xp Wm) :
    let P : Matrix n n ℝ := α • N⁻¹
    let K : Matrix m n ℝ := L * N⁻¹
    let A_K : Matrix n n ℝ := A + B * K
    (fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
      (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ)
      (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
      ((1 : Matrix p p ℝ) - Eᵀ * P * E)).PosDef := by
  rcases (lureStabLMIBlock_posDef_iff hNs hα hQ hR).mp hStab with ⟨hStab2, hΘ⟩
  have hC₆₅ := (lureStab2LMIBlock_posDef_iff hα hQ hR).mp hStab2
  have hM₀ := (posDef_lureThetaKernel_and_scaling hα hC₆₅).1
  refine (lure_sProcedure_posDef_iff_theta_quad hNs hN hα hM₀ A B E).mpr ?_
  let Z₀ : Matrix ((n ⊕ m) ⊕ p) n ℝ := fromRows (fromRows Aᵀ Bᵀ) Eᵀ
  let Sys := lureSystemStack A B E
  have hSys_inj : Function.Injective Sys.mulVec := fun x y hxy ↦ by
    ext i; simpa [Sys, lureSystemStack, fromRows_mulVec] using congrFun hxy (Sum.inl i)
  have hSysΘ := posDef_congr_injective Sys hSys_inj hΘ
  have hquad0 := mem_lureConsistentSystems_iff_quad_eq_zero.mp hABE
  have hexpand :
      Sysᵀ * (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 (lureTheta₂₂ Q R H β N L α) +
          ε • (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ)) * Sys =
        (N - η • (1 : Matrix n n ℝ)) + Z₀ᵀ * lureTheta₂₂ Q R H β N L α * Z₀ := by
    calc Sysᵀ * (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 (lureTheta₂₂ Q R H β N L α) +
            ε • (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ)) * Sys
        = Sysᵀ * fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 (lureTheta₂₂ Q R H β N L α) * Sys +
            ε • (Sysᵀ * (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ) * Sys) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, smul_mul]
      _ = (N - η • (1 : Matrix n n ℝ)) + Z₀ᵀ * lureTheta₂₂ Q R H β N L α * Z₀ := by
          rw [hquad0, smul_zero, add_zero]
          exact Matrix.fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows Z₀ _ _
  rw [hexpand] at hSysΘ
  have hsub :
      (N + Z₀ᵀ * lureTheta₂₂ Q R H β N L α * Z₀) -
        ((N - η • (1 : Matrix n n ℝ)) + Z₀ᵀ * lureTheta₂₂ Q R H β N L α * Z₀) =
          η • (1 : Matrix n n ℝ) := by abel
  exact Matrix.posDef_of_posDef_of_posSemidef_sub hSysΘ
    (by rw [hsub]; exact (Matrix.PosDef.one.smul hη).posSemidef)

/-- Matrix Finsler equivalence for uncertain Lur'e systems over $\Sigma_{\mathcal{D}_W}$. -/
theorem lure_finsler_iff [Fintype n] [Fintype m] [Fintype p] [Fintype T]
    [DecidableEq n] [DecidableEq p] [Nonempty n]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix p T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η : ℝ}
    {A₀ : Matrix n n ℝ} {B₀ : Matrix n m ℝ} {E₀ : Matrix n p ℝ}
    (hNs : N.IsSymm) (hα : 0 < α)
    (hC₆₅ : (fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
      (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ))).PosDef)
    (hABE₀ : (A₀, B₀, E₀) ∈ lureConsistentSystems Um Xm Xp Wm)
    (hSlater : ((N - η • (1 : Matrix n n ℝ)) +
      (fromRows (fromRows A₀ᵀ B₀ᵀ) E₀ᵀ)ᵀ * lureTheta₂₂ Q R H β N L α *
        fromRows (fromRows A₀ᵀ B₀ᵀ) E₀ᵀ).PosDef) :
    (∀ A : Matrix n n ℝ, ∀ B : Matrix n m ℝ, ∀ E : Matrix n p ℝ,
      (A, B, E) ∈ lureConsistentSystems Um Xm Xp Wm →
        ((N - η • (1 : Matrix n n ℝ)) +
          (fromRows (fromRows Aᵀ Bᵀ) Eᵀ)ᵀ * lureTheta₂₂ Q R H β N L α *
            fromRows (fromRows Aᵀ Bᵀ) Eᵀ).PosSemidef) ↔
      ∃ ε : ℝ,
        (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 (lureTheta₂₂ Q R H β N L α) +
          ε • (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ)).PosSemidef := by
  let M₁₁ : Matrix n n ℝ := N - η • (1 : Matrix n n ℝ)
  let M₂₂ := lureTheta₂₂ Q R H β N L α
  let V_W : Matrix ((n ⊕ m) ⊕ p) T ℝ := fromRows (fromRows (-Xm) (-Um)) (-Wm)
  let Ξ₁₁ : Matrix n n ℝ := -(Xp * Xpᵀ)
  let Ξ₁₂ : Matrix n ((n ⊕ m) ⊕ p) ℝ := -(Xp * V_Wᵀ)
  let Ξ₂₂ : Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ := -(V_W * V_Wᵀ)
  have hM₁₁ : M₁₁.IsSymm := by simp [M₁₁, IsSymm, transpose_sub, hNs.eq]
  have hM₀ : (lureThetaKernel Q R H β N L α).PosDef :=
    (posDef_lureThetaKernel_and_scaling hα hC₆₅).1
  have hM₂₂ : (-M₂₂).PosSemidef := by
    have hM₂₂_neg : -M₂₂ =
        (lureGainLift N L)ᵀᵀ * (α • (lureThetaKernel Q R H β N L α)⁻¹) *
          (lureGainLift N L)ᵀ := by
      simp [M₂₂, lureTheta₂₂, transpose_transpose]
    rw [hM₂₂_neg]
    exact posSemidef_transpose_mul_mul (lureGainLift N L)ᵀ (hM₀.inv.smul hα).posSemidef
  have hΞ₂₂ : (-Ξ₂₂).PosSemidef := by
    change (- -(V_W * V_Wᵀ)).PosSemidef
    rw [neg_neg]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by simp [IsSymm, transpose_mul])) fun x ↦ ?_
    have hq : star x ⬝ᵥ (V_W * V_Wᵀ) *ᵥ x = (V_Wᵀ *ᵥ x) ⬝ᵥ (V_Wᵀ *ᵥ x) := by
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose V_Wᵀ x,
        transpose_transpose]
    rw [hq]; exact Finset.sum_nonneg fun t _ ↦ mul_self_nonneg ((V_Wᵀ *ᵥ x) t)
  let Z₀ : Matrix ((n ⊕ m) ⊕ p) n ℝ := fromRows (fromRows A₀ᵀ B₀ᵀ) E₀ᵀ
  have hXp : Xp = -(Z₀ᵀ * V_W) := by
    have h₀ := mem_lureConsistentSystems_iff.mp hABE₀
    have hmul : Z₀ᵀ * V_W = -(A₀ * Xm + B₀ * Um + E₀ * Wm) := by
      dsimp only [Z₀, V_W]
      simp only [transpose_fromRows, transpose_transpose, fromCols_mul_fromRows, Matrix.mul_neg]
      abel
    rw [hmul, neg_neg, h₀]
  have hΞ₁₂_eq : Ξ₁₂ = -Z₀ᵀ * Ξ₂₂ := by
    simp only [Ξ₁₂, Ξ₂₂, hXp, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hΞ₁₂t_eq : Ξ₁₂ᵀ = Ξ₂₂ * (-Z₀) := by
    have hΞ₂₂s : Ξ₂₂ᵀ = Ξ₂₂ := by simp [Ξ₂₂, transpose_mul]
    calc Ξ₁₂ᵀ = (-Z₀ᵀ * Ξ₂₂)ᵀ := by rw [hΞ₁₂_eq]
      _ = Ξ₂₂ * (-Z₀) := by simp [transpose_mul, hΞ₂₂s]
  have hΞ₁₁_eq : Ξ₁₁ = Z₀ᵀ * Ξ₂₂ * Z₀ := by
    simp only [Ξ₁₁, Ξ₂₂, hXp, transpose_neg, transpose_mul, transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0 := by
    have hpinv : Ξ₂₂ * Ξ₂₂.pinv * Ξ₂₂ = Ξ₂₂ := (Matrix.isMoorePenroseInverse_pinv Ξ₂₂).1
    calc Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ
        = Z₀ᵀ * Ξ₂₂ * Z₀ - (-Z₀ᵀ * Ξ₂₂) * Ξ₂₂.pinv * (Ξ₂₂ * (-Z₀)) := by
          rw [hΞ₁₁_eq, hΞ₁₂t_eq, hΞ₁₂_eq]
      _ = Z₀ᵀ * Ξ₂₂ * Z₀ - Z₀ᵀ * (Ξ₂₂ * Ξ₂₂.pinv * Ξ₂₂) * Z₀ := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hpinv, sub_self]
  have hG : ∃ G : Matrix ((n ⊕ m) ⊕ p) n ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ :=
    ⟨-Z₀, by simpa only [M₁₁, M₂₂, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
      hSlater, hΞ₁₂t_eq.symm⟩
  have hDW : fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ =
      -(lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ) := by
    simp only [lureDataStack, V_W, Ξ₁₁, Ξ₁₂, Ξ₂₂, transpose_fromRows, transpose_fromCols,
      fromRows_mul_fromCols, fromBlocks_neg, transpose_neg, transpose_mul, transpose_transpose]
  have hw := lemma_waarde hM₁₁ hM₂₂ hΞ₂₂ hΞ₁₁ hG
  rw [hDW] at hw
  have hrhs :
      (∃ ε : ℝ, (fromBlocks M₁₁ 0 0 M₂₂ -
          ε • -(lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ)).PosSemidef) ↔
        ∃ ε : ℝ, (fromBlocks M₁₁ 0 0 M₂₂ +
          ε • (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ)).PosSemidef :=
    exists_congr fun ε ↦ by rw [smul_neg, sub_neg_eq_add]
  rw [hrhs] at hw; rw [← hw]
  constructor
  · intro h Z hZ
    let A : Matrix n n ℝ := (Z.submatrix (fun i ↦ Sum.inl (Sum.inl i)) id)ᵀ
    let B : Matrix n m ℝ := (Z.submatrix (fun j ↦ Sum.inl (Sum.inr j)) id)ᵀ
    let E : Matrix n p ℝ := (Z.submatrix (fun k ↦ Sum.inr k) id)ᵀ
    have hZ_eq : Z = fromRows (fromRows Aᵀ Bᵀ) Eᵀ := by ext ((i | j) | k) l <;> simp [A, B, E]
    have hABE : (A, B, E) ∈ lureConsistentSystems Um Xm Xp Wm := by
      rw [mem_lureConsistentSystems_iff_quad_eq_zero, lureSystemStack_def, ← hZ_eq]
      simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero] using hZ
    have hpsd := h A B E hABE
    rwa [← hZ_eq,
      ← Matrix.fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows Z M₁₁ M₂₂] at hpsd
  · intro h A B E hABE
    let Z : Matrix ((n ⊕ m) ⊕ p) n ℝ := fromRows (fromRows Aᵀ Bᵀ) Eᵀ
    have hZ0 :
        (fromRows (1 : Matrix n n ℝ) Z)ᵀ *
          -(lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ) *
            fromRows (1 : Matrix n n ℝ) Z = 0 := by
      simpa only [Z, lureSystemStack_def, Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero] using
        mem_lureConsistentSystems_iff_quad_eq_zero.mp hABE
    have hpsd := h Z hZ0
    rwa [Matrix.fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows Z M₁₁ M₂₂] at hpsd

/-- Constructive full-row-rank existence of a multiplier $\varepsilon > 0$ certifying
`lureStabLMIBlock`. -/
theorem exists_eps_lureStabLMIBlock_posDef [Fintype n] [Fintype m] [Fintype p] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix p T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η : ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {E : Matrix n p ℝ}
    (hNs : N.IsSymm) (hα : 0 < α) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hABE : (A, B, E) ∈ lureConsistentSystems Um Xm Xp Wm)
    (hVW : (fromRows (fromRows (-Xm) (-Um)) (-Wm) *
      (fromRows (fromRows (-Xm) (-Um)) (-Wm))ᵀ).PosDef)
    (hC₆₅ : (fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (-(2⁻¹ * β) • (N * Hᵀ))
      (-(2⁻¹ * β) • (H * N)) (α • (1 : Matrix p p ℝ))).PosDef)
    (hSlater : ((N - η • (1 : Matrix n n ℝ)) +
      (fromRows (fromRows Aᵀ Bᵀ) Eᵀ)ᵀ * lureTheta₂₂ Q R H β N L α *
        fromRows (fromRows Aᵀ Bᵀ) Eᵀ).PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ (lureStabLMIBlock Q R H β Um Xm Xp Wm N L α η ε).PosDef := by
  let M₁₁ : Matrix n n ℝ := N - η • (1 : Matrix n n ℝ)
  let M₂₂ : Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ := lureTheta₂₂ Q R H β N L α
  let Z₀ : Matrix ((n ⊕ m) ⊕ p) n ℝ := fromRows (fromRows Aᵀ Bᵀ) Eᵀ
  let V_W : Matrix ((n ⊕ m) ⊕ p) T ℝ := fromRows (fromRows (-Xm) (-Um)) (-Wm)
  let P₀ : Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ := V_W * V_Wᵀ
  let S₁₁ : Matrix n n ℝ := M₁₁ + Z₀ᵀ * M₂₂ * Z₀
  have hM₀ : (lureThetaKernel Q R H β N L α).PosDef :=
    (posDef_lureThetaKernel_and_scaling hα hC₆₅).1
  have hM₀_inv_symm : (lureThetaKernel Q R H β N L α)⁻¹.IsSymm :=
    isHermitian_iff_isSymm.mp hM₀.inv.isHermitian
  have hM₂₂_symm : M₂₂.IsSymm := by
    simp [M₂₂, lureTheta₂₂, IsSymm, transpose_mul, hM₀_inv_symm.eq, Matrix.mul_assoc]
  have hS₁₁_inv_symm : S₁₁⁻¹.IsSymm := isHermitian_iff_isSymm.mp hSlater.inv.isHermitian
  let W_rem : Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ := -M₂₂ + (Z₀ᵀ * M₂₂)ᵀ * S₁₁⁻¹ * (Z₀ᵀ * M₂₂)
  have hR₀_symm : (W_rem + 1).IsSymm := by
    have hW_symm : W_rem.IsSymm := by
      simp [W_rem, IsSymm, transpose_add, transpose_neg, transpose_mul, hM₂₂_symm.eq,
        hS₁₁_inv_symm.eq, Matrix.mul_assoc]
    exact hW_symm.add isSymm_one
  have hker : ∀ v : (n ⊕ m) ⊕ p → ℝ, P₀ *ᵥ v = 0 → (W_rem + 1) *ᵥ v = 0 := by
    intro v hv
    have hv0 : v = 0 := by
      by_contra hne
      have hpos := hVW.dotProduct_mulVec_pos hne
      rw [hv, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    rw [hv0, mulVec_zero]
  obtain ⟨ε, hε, hpsd⟩ :=
    hVW.posSemidef.exists_pos_smul_sub_posSemidef_of_ker_subset hR₀_symm hker
  refine ⟨ε, hε, (lureStabLMIBlock_posDef_iff hNs hα hQ hR).mpr
    ⟨(lureStab2LMIBlock_posDef_iff hα hQ hR).mpr hC₆₅, ?_⟩⟩
  have hschur : ((M₂₂ + ε • P₀) - (Z₀ᵀ * M₂₂)ᵀ * S₁₁⁻¹ * (Z₀ᵀ * M₂₂)).PosDef := by
    have hsub : ((M₂₂ + ε • P₀) - (Z₀ᵀ * M₂₂)ᵀ * S₁₁⁻¹ * (Z₀ᵀ * M₂₂)) - 1 =
        ε • P₀ - (W_rem + 1) := by dsimp only [W_rem]; abel
    exact Matrix.posDef_of_posDef_of_posSemidef_sub Matrix.PosDef.one (by rwa [hsub])
  have hblock :=
    (Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₁₁ hSlater (Z₀ᵀ * M₂₂)
      (M₂₂ + ε • P₀)).mpr hschur
  let U : Matrix (n ⊕ ((n ⊕ m) ⊕ p)) (n ⊕ ((n ⊕ m) ⊕ p)) ℝ := fromBlocks 1 0 Z₀ 1
  let U_inv : Matrix (n ⊕ ((n ⊕ m) ⊕ p)) (n ⊕ ((n ⊕ m) ⊕ p)) ℝ := fromBlocks 1 0 (-Z₀) 1
  have hU₁ : U * U_inv = 1 := by simp [U, U_inv, fromBlocks_multiply, fromBlocks_one]
  have hU₂ : U_inv * U = 1 := by simp [U, U_inv, fromBlocks_multiply, fromBlocks_one]
  let _ : Invertible U := ⟨U_inv, hU₂, hU₁⟩
  have hUD : Uᵀ * lureDataStack Um Xm Xp Wm = fromRows 0 V_W := by
    have hXp : Xp + Z₀ᵀ * V_W = 0 := by
      have h₀ : Xp = A * Xm + B * Um + E * Wm := mem_lureConsistentSystems_iff.mp hABE
      have hmul : Z₀ᵀ * V_W = -(A * Xm + B * Um + E * Wm) := by
        dsimp only [Z₀, V_W]
        simp only [transpose_fromRows, transpose_transpose, fromCols_mul_fromRows, Matrix.mul_neg]
        abel
      rw [h₀, hmul, add_neg_cancel]
    simp only [U, lureDataStack, V_W, fromBlocks_transpose, transpose_one, transpose_zero,
      fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, zero_add, hXp]
  have hcongr :
      Uᵀ * (fromBlocks M₁₁ 0 0 M₂₂ +
          ε • (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ)) * U =
        fromBlocks S₁₁ (Z₀ᵀ * M₂₂) (Z₀ᵀ * M₂₂)ᵀ (M₂₂ + ε • P₀) := by
    have h1 : Uᵀ * fromBlocks M₁₁ 0 0 M₂₂ * U =
        fromBlocks S₁₁ (Z₀ᵀ * M₂₂) (Z₀ᵀ * M₂₂)ᵀ M₂₂ := by
      simp [U, S₁₁, fromBlocks_transpose, fromBlocks_multiply, transpose_mul, hM₂₂_symm.eq,
        Matrix.mul_assoc]
    have h2 :
        Uᵀ * (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ) * U =
          fromBlocks 0 0 0 P₀ := by
      calc Uᵀ * (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ) * U
          = (Uᵀ * lureDataStack Um Xm Xp Wm) * (Uᵀ * lureDataStack Um Xm Xp Wm)ᵀ := by
            simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose]
        _ = fromRows 0 V_W * (fromRows 0 V_W)ᵀ := by rw [hUD]
        _ = fromBlocks 0 0 0 P₀ := by
          simp only [P₀, transpose_fromRows, transpose_zero, fromRows_mul_fromCols,
            Matrix.zero_mul, Matrix.mul_zero]
    calc Uᵀ * (fromBlocks M₁₁ 0 0 M₂₂ +
            ε • (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ)) * U
        = Uᵀ * fromBlocks M₁₁ 0 0 M₂₂ * U +
            ε • (Uᵀ * (lureDataStack Um Xm Xp Wm * (lureDataStack Um Xm Xp Wm)ᵀ) * U) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, smul_mul]
      _ = fromBlocks S₁₁ (Z₀ᵀ * M₂₂) (Z₀ᵀ * M₂₂)ᵀ (M₂₂ + ε • P₀) := by
          rw [h1, h2]; ext (i | j) (i' | j') <;> simp
  rwa [← posDef_congr_invertible_iff _ U, hcongr]

end SchurAndFinsler

/-! ### 4. Robust Data-Driven MPC for Uncertain Lur'e Systems -/

section MainTheorem

private lemma tendsto_zero_of_summable_stageCost {n m : Type*} [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef)
    {x : ℕ → n → ℝ} {u : ℕ → m → ℝ}
    (hsum : Summable (fun k : ℕ ↦ stageCost Q R (x k) (u k))) :
    Tendsto x atTop (𝓝 0) := by
  classical
  obtain ⟨a, _, ha, _, hbounds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q) continuous_const
      (fun _ ↦ hQ)
  have hnorm_sq : Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2 (x k)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using (hsum.tendsto_atTop_zero.const_mul a⁻¹))
    have hlo := (hbounds () (WithLp.toLp 2 (x k))).1
    rw [Matrix.toQuadraticForm'_apply, WithLp.ofLp_toLp] at hlo
    have hRu : 0 ≤ u k ⬝ᵥ R *ᵥ u k := by
      simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u k)
    have hle : a * ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ stageCost Q R (x k) (u k) := by
      linarith [stageCost_apply Q R (x k) (u k)]
    calc ‖WithLp.toLp 2 (x k)‖ ^ 2
        = a⁻¹ * (a * ‖WithLp.toLp 2 (x k)‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ a⁻¹ * stageCost Q R (x k) (u k) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr ha).le
  have hnorm : Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2 (x k)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Function.comp_def, Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [tendsto_pi_nhds]
  intro i
  rw [Pi.zero_apply]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ PiLp.norm_apply_le (WithLp.toLp 2 (x k)) i) hnorm)

private lemma lure_lyapunov_step_identity {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq p]
    {P Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (A_K : Matrix n n ℝ) (E : Matrix n p ℝ) (H : Matrix p n ℝ) (β : ℝ)
    (K : Matrix m n ℝ) (x : n → ℝ) (w : p → ℝ) :
    (A_K *ᵥ x + E *ᵥ w) ⬝ᵥ P *ᵥ (A_K *ᵥ x + E *ᵥ w) - x ⬝ᵥ P *ᵥ x +
        stageCost Q R x (K *ᵥ x) =
      -((Sum.elim x w) ⬝ᵥ
          fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
            (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ)
            (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
            ((1 : Matrix p p ℝ) - Eᵀ * P * E) *ᵥ (Sum.elim x w)) -
        ((Sum.elim x w) ⬝ᵥ sectorBoundMatrix H β *ᵥ (Sum.elim x w)) := by
  have hsum_mat :
      fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
          (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ)
          (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
          ((1 : Matrix p p ℝ) - Eᵀ * P * E) + sectorBoundMatrix H β =
        fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
          (-(A_Kᵀ * P * E)) (-(Eᵀ * P * A_K)) (-(Eᵀ * P * E)) := by
    simp only [sectorBoundMatrix, fromBlocks_add]
    congr 1
    · exact add_zero _
    · simp [sub_eq_add_neg]
    · simp [sub_eq_add_neg]
    · abel
  have hneg_sub :
      -((Sum.elim x w) ⬝ᵥ
          fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
            (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ)
            (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
            ((1 : Matrix p p ℝ) - Eᵀ * P * E) *ᵥ (Sum.elim x w)) -
        ((Sum.elim x w) ⬝ᵥ sectorBoundMatrix H β *ᵥ (Sum.elim x w)) =
      -((Sum.elim x w) ⬝ᵥ
          (fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
            (-(A_Kᵀ * P * E)) (-(Eᵀ * P * A_K)) (-(Eᵀ * P * E))) *ᵥ (Sum.elim x w)) := by
    rw [← hsum_mat, add_mulVec, dotProduct_add]; ring
  rw [hneg_sub]
  have hxAK : x ⬝ᵥ (A_Kᵀ * P * A_K) *ᵥ x = (A_K *ᵥ x) ⬝ᵥ P *ᵥ (A_K *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hxE : x ⬝ᵥ (A_Kᵀ * P * E) *ᵥ w = (A_K *ᵥ x) ⬝ᵥ P *ᵥ (E *ᵥ w) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hwAK : w ⬝ᵥ (Eᵀ * P * A_K) *ᵥ x = (E *ᵥ w) ⬝ᵥ P *ᵥ (A_K *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hwE : w ⬝ᵥ (Eᵀ * P * E) *ᵥ w = (E *ᵥ w) ⬝ᵥ P *ᵥ (E *ᵥ w) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hKRK : x ⬝ᵥ (Kᵀ * R * K) *ᵥ x = (K *ᵥ x) ⬝ᵥ R *ᵥ (K *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim,
    sub_mulVec, add_mulVec, mulVec_add, neg_mulVec, add_dotProduct, dotProduct_add,
    dotProduct_sub, dotProduct_neg, stageCost_apply, hxAK, hxE, hwAK, hwE, hKRK]
  ring

/-- **Theorem 5.1**: robust LMI-based data-driven MPC guarantees for uncertain discrete-time Lur'e
systems with multi-channel $[0, \beta]$ sector-bounded nonlinearity. -/
theorem theorem3_lure {n m p T ι_x ι_u : Type*}
    [Fintype n] [Fintype m] [Fintype p] [Fintype T]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix p n ℝ} {β : ℝ}
    {γ : (p → ℝ) → (p → ℝ)} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ}
    {x₀ : n → ℝ} {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix p T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hγ : IsSectorBounded β γ)
    (hFeas : IsLureSdpFeasible Q R H β c d x₀ Um Xm Xp Wm N L α η ε) :
    let K : Matrix m n ℝ := L * N⁻¹
    let P : Matrix n n ℝ := α • N⁻¹
    IsInformativeForLureMPC Q R H β γ c d x₀ Um Xm Xp Wm α ∧
      ∀ A : Matrix n n ℝ, ∀ B : Matrix n m ℝ, ∀ E : Matrix n p ℝ,
        (A, B, E) ∈ lureConsistentSystems Um Xm Xp Wm →
          let x : ℕ → n → ℝ := lureClosedLoopTrajectory A B E H γ K x₀
          (A + B * K).IsSchurStable ∧
            Tendsto x atTop (𝓝 0) ∧
            (∀ k : ℕ,
              x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k ≤
                -stageCost Q R (x k) (K *ᵥ x k)) ∧
            (∀ k : ℕ, x k ≠ 0 →
              x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k <
                -stageCost Q R (x k) (K *ᵥ x k)) ∧
            (∀ k : ℕ, x k ∈ stateConstraintSet c ∧ K *ᵥ x k ∈ inputConstraintSet d) ∧
            Summable (fun k : ℕ ↦ stageCost Q R (x k) (K *ᵥ x k)) ∧
            infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) ≤ x₀ ⬝ᵥ P *ᵥ x₀ ∧
            infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) < α := by
  rcases hFeas with ⟨hNs, hN, hα, hη, _, hEllip, hStab, _, hConstr⟩
  dsimp only
  let K : Matrix m n ℝ := L * N⁻¹
  let P : Matrix n n ℝ := α • N⁻¹
  have hP : P.PosDef := hN.inv.smul hα
  have hV0 : x₀ ⬝ᵥ P *ᵥ x₀ < α := ((initialEllipsoidLMIBlock_posDef_iff hα).mp hEllip).2
  have hand {P₀ Q₀ : Prop} (hq : Q₀) (hp : Q₀ → P₀) : P₀ ∧ Q₀ := ⟨hp hq, hq⟩
  refine hand (fun A B E hABE ↦ ?_) fun hmain ↦
    isInformativeForLureMPC_iff.mpr ⟨hα, hγ, K, fun ABE hABE ↦ ?_⟩
  · let A_K : Matrix n n ℝ := A + B * K
    let x : ℕ → n → ℝ := lureClosedLoopTrajectory A B E H γ K x₀
    have hSPK : (fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
        (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ) (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
        ((1 : Matrix p p ℝ) - Eᵀ * P * E)).PosDef :=
      lure_sProcedure_matrix_posDef hNs hN hα hη hQ.posSemidef hR.posSemidef hStab hABE
    have hSchur : A_K.IsSchurStable := by
      let J₁ : Matrix (n ⊕ p) n ℝ := fromRows 1 0
      have hJ₁_inj : Function.Injective J₁.mulVec := fun u v huv ↦ by
        ext i; simpa [J₁, fromRows_mulVec] using congrFun huv (Sum.inl i)
      have h11 := posDef_congr_injective J₁ hJ₁_inj hSPK
      have hJ₁_eq :
          J₁ᵀ * fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
            (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ) (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
            ((1 : Matrix p p ℝ) - Eᵀ * P * E) * J₁ =
              P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K) := by
        simp [J₁, Matrix.fromRows_one_transpose_mul_fromBlocks_mul_fromRows]
      rw [hJ₁_eq] at h11
      have hQKR : (Q + Kᵀ * R * K).PosSemidef :=
        hQ.posSemidef.add (posSemidef_transpose_mul_mul K hR.posSemidef)
      have hStein : (P - A_Kᵀ * P * A_K).PosDef :=
        Matrix.posDef_of_posDef_of_posSemidef_sub h11 (by simpa only [sub_sub_cancel] using hQKR)
      exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
        ⟨P, P - A_Kᵀ * P * A_K, hP, hStein, rfl⟩
    have hstep_le : ∀ k : ℕ,
        x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k ≤
          -stageCost Q R (x k) (K *ᵥ x k) := by
      intro k
      let z := Sum.elim (x k) (γ (H *ᵥ x k))
      have hid := lure_lyapunov_step_identity (P := P) (Q := Q) (R := R) A_K E H β K (x k)
        (γ (H *ᵥ x k))
      rw [← lureClosedLoopTrajectory_succ_eq_closedLoop] at hid
      have hz_spk : 0 ≤ z ⬝ᵥ
          fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
            (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ) (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
            ((1 : Matrix p p ℝ) - Eᵀ * P * E) *ᵥ z := by
        simpa only [star_trivial] using hSPK.posSemidef.dotProduct_mulVec_nonneg z
      have hz_sec := hγ.dotProduct_sectorBoundMatrix_nonneg H (x k)
      linarith
    have hstep_lt : ∀ k : ℕ, x k ≠ 0 →
        x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k <
          -stageCost Q R (x k) (K *ᵥ x k) := by
      intro k hxk
      let z := Sum.elim (x k) (γ (H *ᵥ x k))
      have hz_ne : z ≠ 0 := fun h0 ↦ hxk (by ext i; exact congrFun h0 (Sum.inl i))
      have hid := lure_lyapunov_step_identity (P := P) (Q := Q) (R := R) A_K E H β K (x k)
        (γ (H *ᵥ x k))
      rw [← lureClosedLoopTrajectory_succ_eq_closedLoop] at hid
      have hz_spk : 0 < z ⬝ᵥ
          fromBlocks (P - A_Kᵀ * P * A_K - (Q + Kᵀ * R * K))
            (-A_Kᵀ * P * E - (2⁻¹ * β) • Hᵀ) (-Eᵀ * P * A_K - (2⁻¹ * β) • H)
            ((1 : Matrix p p ℝ) - Eᵀ * P * E) *ᵥ z := by
        simpa only [star_trivial] using hSPK.dotProduct_mulVec_pos hz_ne
      have hz_sec := hγ.dotProduct_sectorBoundMatrix_nonneg H (x k)
      linarith
    have hV0_x : x 0 ⬝ᵥ P *ᵥ x 0 < α := hV0
    rcases infiniteHorizonCost_lt_of_lyapunov_decay hP hQ.posSemidef hR.posSemidef hV0_x
      hstep_le with ⟨hEllip_k, hSum, hCost_le, hCost_lt⟩
    exact ⟨hSchur, tendsto_zero_of_summable_stageCost hQ hR.posSemidef hSum,
      hstep_le, hstep_lt,
      fun k ↦ closedLoop_constraints_of_lmi hN hα hConstr (hEllip_k k),
      hSum, hCost_le, hCost_lt⟩
  · rcases hmain ABE.1 ABE.2.1 ABE.2.2 hABE with
      ⟨hSchur, hTendsto, _, _, hXU, hSum, _, hCost_lt⟩
    exact ⟨hSchur, hTendsto, hXU, hSum, hCost_lt.le⟩

/-- Specialization of `theorem3_lure` to single-channel ($p = \mathrm{Fin}\ 1$) Lur'e systems
with scalar sector-bounded nonlinearity $\gamma_0 : \mathbb{R} \to \mathbb{R}$. -/
theorem theorem3_lure_scalar {n m T ι_x ι_u : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {H : Matrix (Fin 1) n ℝ} {β : ℝ}
    {γ₀ : ℝ → ℝ} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ}
    {x₀ : n → ℝ} {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ} {Wm : Matrix (Fin 1) T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hγ₀ : IsScalarSectorBounded β γ₀)
    (hFeas : IsLureSdpFeasible Q R H β c d x₀ Um Xm Xp Wm N L α η ε) :
    let K : Matrix m n ℝ := L * N⁻¹
    let P : Matrix n n ℝ := α • N⁻¹
    let γ := liftScalarNonlinearity γ₀
    IsInformativeForLureMPC Q R H β γ c d x₀ Um Xm Xp Wm α ∧
      ∀ A : Matrix n n ℝ, ∀ B : Matrix n m ℝ, ∀ E : Matrix n (Fin 1) ℝ,
        (A, B, E) ∈ lureConsistentSystems Um Xm Xp Wm →
          let x : ℕ → n → ℝ := lureClosedLoopTrajectory A B E H γ K x₀
          (A + B * K).IsSchurStable ∧
            Tendsto x atTop (𝓝 0) ∧
            (∀ k : ℕ,
              x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k ≤
                -stageCost Q R (x k) (K *ᵥ x k)) ∧
            (∀ k : ℕ, x k ≠ 0 →
              x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k <
                -stageCost Q R (x k) (K *ᵥ x k)) ∧
            (∀ k : ℕ, x k ∈ stateConstraintSet c ∧ K *ᵥ x k ∈ inputConstraintSet d) ∧
            Summable (fun k : ℕ ↦ stageCost Q R (x k) (K *ᵥ x k)) ∧
            infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) ≤ x₀ ⬝ᵥ P *ᵥ x₀ ∧
            infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) < α :=
  theorem3_lure hQ hR (isSectorBounded_liftScalarNonlinearity_iff.mpr hγ₀) hFeas

end MainTheorem

end Papers.arxiv_2303_04777
