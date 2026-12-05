module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiushan Jiang, Li Wang, Dongya Zhao, Ling
   Shi, "Model-free Reinforcement Learning for ${H_{2}/H_{\infty}}$ Control of Stochastic
   Discrete-time Systems", arXiv:2311.14992 (v1), https://arxiv.org/abs/2311.14992. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StochasticH2HInfty.Basic
public import PaperLib.Optimization.Control.StochasticH2HInfty.Stability
public import PaperLib.Optimization.Control.StochasticH2HInfty.CoupledGARE

import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Problem Formulation for Infinite-Horizon Stochastic $H_2/H_\infty$ Control

Formalizes the SDLTI system output, stage costs, infinite-horizon performance indices, closed-loop
feedback trajectories, worst-case disturbance, and Problem 1 from Section II of Jiang, Wang, Zhao,
and Shi (`arXiv:2311.14992v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_14992.sdltiOutput`, `Papers.arxiv_2311_14992.sdltiOutput_dotProduct_self`.
- `Papers.arxiv_2311_14992.stageCost1`, `Papers.arxiv_2311_14992.stageCost2`,
  `Papers.arxiv_2311_14992.stageCost1_add_stageCost2`.
- `Papers.arxiv_2311_14992.perfIndex1`, `Papers.arxiv_2311_14992.perfIndex2`,
  `Papers.arxiv_2311_14992.feedbackStateTraj`, `Papers.arxiv_2311_14992.feedbackDistRespTraj`.
- `Papers.arxiv_2311_14992.IsWorstCaseDisturbance`,
  `Papers.arxiv_2311_14992.IsStochasticH2HInftySolution`.

## Source correspondence

- Section II, `\eqref{system}` (`final_version.tex:173-189`): `sdltiOutput`,
  `sdltiOutput_dotProduct_self`.
- Section II, Eq. (2) & Definition 5 (`final_version.tex:239-256`): `stageCost1`, `stageCost2`,
  `perfIndex1`, `perfIndex2`, `IsWorstCaseDisturbance`.
- Section II, Problem 1 `\label{problem}` (`final_version.tex:259-269`):
  `IsStochasticH2HInftySolution`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2311_14992

section PrivateHelpers

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_quad_conj {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (S : Matrix r r ℝ) (x : s → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma integrable_dotProduct_of_memLp {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} {X Y : Ω → r → ℝ}
    (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ) (hY : ∀ i, MemLp (fun a ↦ Y a i) 2 μ) :
    Integrable (fun a ↦ X a ⬝ᵥ Y a) μ := by
  simp_rw [dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_mul (hY i)

private lemma memLp_mulVec_coord {Ω r s : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} (M : Matrix s r ℝ) {X : Ω → r → ℝ}
    (hX : ∀ j, MemLp (fun a ↦ X a j) 2 μ) (i : s) :
    MemLp (fun a ↦ (M *ᵥ X a) i) 2 μ := by
  classical
  have hsum : ∀ t : Finset r, MemLp (fun a ↦ ∑ j ∈ t, M i j * X a j) 2 μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((hX j).const_mul (M i j)).add ih
  simpa only [Matrix.mulVec, dotProduct] using hsum Finset.univ

end PrivateHelpers

/-! ### Regulated output, stage costs, and performance indices -/

section StageCostsAndIndices

variable {n m₁ m₂ p q : Type*}

/-- Controlled output vector $y_k = \begin{bmatrix} C x_k \\ D u_k \end{bmatrix}$ in
$\mathbb{R}^{p \oplus q}$ for the SDLTI system (`\eqref{system}`). -/
def sdltiOutput [Fintype n] [Fintype m₁] (C : Matrix p n ℝ) (D : Matrix q m₁ ℝ)
    (x : n → ℝ) (u : m₁ → ℝ) : p ⊕ q → ℝ :=
  Sum.elim (C *ᵥ x) (D *ᵥ u)

/-- Definitional formula for `sdltiOutput`. -/
theorem sdltiOutput_def [Fintype n] [Fintype m₁] (C : Matrix p n ℝ) (D : Matrix q m₁ ℝ)
    (x : n → ℝ) (u : m₁ → ℝ) :
    sdltiOutput C D x u = Sum.elim (C *ᵥ x) (D *ᵥ u) := rfl

/-- Squared Euclidean norm identity $\|y_k\|^2 = \|C x_k\|^2 + \|u_k\|^2$ whenever
$D^\top D = I_{m_1}$ (`\eqref{system}`). -/
theorem sdltiOutput_dotProduct_self [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype p] [Fintype q]
    (C : Matrix p n ℝ) {D : Matrix q m₁ ℝ}
    (hD : Dᵀ * D = 1) (x : n → ℝ) (u : m₁ → ℝ) :
    sdltiOutput C D x u ⬝ᵥ sdltiOutput C D x u =
      (C *ᵥ x) ⬝ᵥ (C *ᵥ x) + u ⬝ᵥ u := by
  rw [sdltiOutput_def, dotProduct]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hDu : (∑ i : q, (D *ᵥ u) i * (D *ᵥ u) i) = u ⬝ᵥ u := by
    calc (∑ i : q, (D *ᵥ u) i * (D *ᵥ u) i)
        = (D *ᵥ u) ⬝ᵥ (D *ᵥ u) := rfl
      _ = (Dᵀ *ᵥ (D *ᵥ u)) ⬝ᵥ u := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ((Dᵀ * D) *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ u := by rw [hD, Matrix.one_mulVec]
  rw [hDu]
  rfl

/-- Stage cost $r_1(x_k, u_k, v_k) = \mathbb{E}[\gamma^2 \|v_k\|^2 - \|C x_k\|^2 - \|u_k\|^2]$
for the $H_\infty$ disturbance player. -/
noncomputable def stageCost1 [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Matrix p n ℝ) (γ : ℝ)
    (x : Ω → n → ℝ) (u : Ω → m₁ → ℝ) (v : Ω → m₂ → ℝ) : ℝ :=
  ∫ a, γ ^ 2 * (v a ⬝ᵥ v a) - (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) - (u a ⬝ᵥ u a) ∂μ

/-- Definitional formula for `stageCost1`. -/
theorem stageCost1_def [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Matrix p n ℝ) (γ : ℝ)
    (x : Ω → n → ℝ) (u : Ω → m₁ → ℝ) (v : Ω → m₂ → ℝ) :
    stageCost1 μ C γ x u v =
      ∫ a, γ ^ 2 * (v a ⬝ᵥ v a) - (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) - (u a ⬝ᵥ u a) ∂μ := rfl

/-- Stage cost $r_2(x_k, u_k, v_k) = \mathbb{E}[\|C x_k\|^2 + \|u_k\|^2]$ for the $H_2$
control player. -/
noncomputable def stageCost2 [Fintype n] [Fintype m₁] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Matrix p n ℝ) (x : Ω → n → ℝ) (u : Ω → m₁ → ℝ) (_v : Ω → m₂ → ℝ) : ℝ :=
  ∫ a, (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) + (u a ⬝ᵥ u a) ∂μ

/-- Definitional formula for `stageCost2`. -/
theorem stageCost2_def [Fintype n] [Fintype m₁] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Matrix p n ℝ) (x : Ω → n → ℝ) (u : Ω → m₁ → ℝ) (v : Ω → m₂ → ℝ) :
    stageCost2 μ C x u v = ∫ a, (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) + (u a ⬝ᵥ u a) ∂μ := rfl

/-- Non-negativity of `stageCost2`. -/
theorem stageCost2_nonneg [Fintype n] [Fintype m₁] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Matrix p n ℝ) (x : Ω → n → ℝ) (u : Ω → m₁ → ℝ) (v : Ω → m₂ → ℝ) :
    0 ≤ stageCost2 μ C x u v :=
  integral_nonneg fun a ↦ add_nonneg
    (dotProduct_self_nonneg' (C *ᵥ x a)) (dotProduct_self_nonneg' (u a))

/-- Stage cost sum identity
$r_1(x_k, u_k, v_k) + r_2(x_k, u_k, v_k) = \gamma^2 \mathbb{E}[\|v_k\|^2]$
used in Lemma `\label{LemV1+V2>0}`. -/
theorem stageCost1_add_stageCost2 [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : Matrix p n ℝ) (γ : ℝ)
    {x : Ω → n → ℝ} {u : Ω → m₁ → ℝ} {v : Ω → m₂ → ℝ}
    (hx : ∀ i, MemLp (fun a ↦ x a i) 2 μ)
    (hu : ∀ i, MemLp (fun a ↦ u a i) 2 μ)
    (hv : ∀ i, MemLp (fun a ↦ v a i) 2 μ) :
    stageCost1 μ C γ x u v + stageCost2 μ C x u v =
      γ ^ 2 * ∫ a, v a ⬝ᵥ v a ∂μ := by
  have hint_v : Integrable (fun a ↦ γ ^ 2 * (v a ⬝ᵥ v a)) μ :=
    (integrable_dotProduct_of_memLp hv hv).const_mul (γ ^ 2)
  have hint_cx : Integrable (fun a ↦ (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a)) μ := by
    have hcx : ∀ i, MemLp (fun a ↦ (C *ᵥ x a) i) 2 μ := memLp_mulVec_coord C hx
    exact integrable_dotProduct_of_memLp hcx hcx
  have hint_u : Integrable (fun a ↦ u a ⬝ᵥ u a) μ :=
    integrable_dotProduct_of_memLp hu hu
  have h1 : Integrable (fun a ↦
      γ ^ 2 * (v a ⬝ᵥ v a) - (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) - (u a ⬝ᵥ u a)) μ :=
    (hint_v.sub hint_cx).sub hint_u
  have h2 : Integrable (fun a ↦ (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) + (u a ⬝ᵥ u a)) μ :=
    hint_cx.add hint_u
  rw [stageCost1_def, stageCost2_def, ← integral_add h1 h2]
  have hpt : (fun a ↦ (γ ^ 2 * (v a ⬝ᵥ v a) - (C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) - (u a ⬝ᵥ u a)) +
      ((C *ᵥ x a) ⬝ᵥ (C *ᵥ x a) + (u a ⬝ᵥ u a))) =
      fun a ↦ γ ^ 2 * (v a ⬝ᵥ v a) := by
    ext a; ring
  rw [hpt, integral_const_mul]

/-- Infinite-horizon performance index $J_1(x_0, u, v) = \sum_{k=0}^\infty r_1(x_k, u_k, v_k)$
along the controlled SDLTI state trajectory. -/
noncomputable def perfIndex1 [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ)
    (x₀ : n → ℝ) (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) : ℝ :=
  let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
  ∑' k : ℕ, stageCost1 μ C γ (x k) (u k) (v k)

/-- Definitional formula for `perfIndex1`. -/
theorem perfIndex1_def [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ)
    (x₀ : n → ℝ) (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) :
    perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ u v =
      let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
      ∑' k : ℕ, stageCost1 μ C γ (x k) (u k) (v k) := rfl

/-- Infinite-horizon performance index $J_2(x_0, u, v) = \sum_{k=0}^\infty r_2(x_k, u_k, v_k)$
along the controlled SDLTI state trajectory. -/
noncomputable def perfIndex2 [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ)
    (x₀ : n → ℝ) (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) : ℝ :=
  let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
  ∑' k : ℕ, stageCost2 μ C (x k) (u k) (v k)

/-- Definitional formula for `perfIndex2`. -/
theorem perfIndex2_def [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ)
    (x₀ : n → ℝ) (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) :
    perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ u v =
      let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
      ∑' k : ℕ, stageCost2 μ C (x k) (u k) (v k) := rfl

/-- Bellman one-step split `\eqref{J1:k}` for `perfIndex1` whenever the stage cost series is
summable. -/
theorem perfIndex1_eq_stageCost1_add_tail [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ)
    (x₀ : n → ℝ) (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ)
    (hsum : Summable (fun k : ℕ ↦
      stageCost1 μ C γ (Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k) (u k) (v k))) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ u v =
      stageCost1 μ C γ (x 0) (u 0) (v 0) +
        ∑' k : ℕ, stageCost1 μ C γ (x (k + 1)) (u (k + 1)) (v (k + 1)) := by
  rw [perfIndex1_def]
  exact hsum.tsum_eq_zero_add

/-- Bellman one-step split `\eqref{J2:k}` for `perfIndex2` whenever the stage cost series is
summable. -/
theorem perfIndex2_eq_stageCost2_add_tail [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    {Ω : Type*} [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (μ : Measure Ω) (ω : ℕ → Ω → ℝ)
    (x₀ : n → ℝ) (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ)
    (hsum : Summable (fun k : ℕ ↦
      stageCost2 μ C (Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k) (u k) (v k))) :
    let x := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ u v =
      stageCost2 μ C (x 0) (u 0) (v 0) +
        ∑' k : ℕ, stageCost2 μ C (x (k + 1)) (u (k + 1)) (v (k + 1)) := by
  rw [perfIndex2_def]
  exact hsum.tsum_eq_zero_add

/-- Closed-loop state trajectory under linear feedback policies $u_k = K_2 x_k$ and
$v_k = K_1 x_k$. -/
def feedbackStateTraj [Fintype n] [Fintype m₁] [Fintype m₂] {Ω : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) : ℕ → Ω → n → ℝ :=
  Matrix.stochAutTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) ω x₀

/-- Definitional formula for `feedbackStateTraj`. -/
theorem feedbackStateTraj_def [Fintype n] [Fintype m₁] [Fintype m₂] {Ω : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) :
    feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ =
      Matrix.stochAutTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) ω x₀ := rfl

/-- `feedbackStateTraj` coincides with `stochStateTrajectory` under linear feedback inputs
$u_k = K_2 x_k$ and $v_k = K_1 x_k$. -/
theorem feedbackStateTraj_eq_stochStateTrajectory [Fintype n] [Fintype m₁] [Fintype m₂] {Ω : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) :
    let x := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀
    x = Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀
      (fun k a ↦ K₂ *ᵥ x k a) (fun k a ↦ K₁ *ᵥ x k a) := by
  intro x
  have hpt : ∀ k a, x k a = Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀
      (fun k a ↦ K₂ *ᵥ x k a) (fun k a ↦ K₁ *ᵥ x k a) k a := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      dsimp only [x, feedbackStateTraj_def] at ih ⊢
      rw [Matrix.stochAutTrajectory_succ, Matrix.stochStateTrajectory_succ, ← ih a]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.add_mulVec, Matrix.mulVec_mulVec]
  funext k a
  exact hpt k a

/-- Closed-loop state trajectory when the disturbance commits to $v_k = K_1 x_k$ while the
control player applies an arbitrary input process `u`. -/
def feedbackDistRespTraj [Fintype n] [Fintype m₁] [Fintype m₂] {Ω : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) : ℕ → Ω → n → ℝ :=
  Matrix.stochStateTrajectory (A₁ + C₁ * K₁) (A₂ + C₂ * K₁) B₁
    (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) ω x₀ u 0

/-- Definitional formula for `feedbackDistRespTraj`. -/
theorem feedbackDistRespTraj_def [Fintype n] [Fintype m₁] [Fintype m₂] {Ω : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) :
    feedbackDistRespTraj A₁ A₂ B₁ C₁ C₂ ω K₁ x₀ u =
      Matrix.stochStateTrajectory (A₁ + C₁ * K₁) (A₂ + C₂ * K₁) B₁
        (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) ω x₀ u 0 := rfl

/-- `feedbackDistRespTraj` coincides with `stochStateTrajectory` under $v_k = K_1 x_k$. -/
theorem feedbackDistRespTraj_eq_stochStateTrajectory [Fintype n] [Fintype m₁] [Fintype m₂]
    {Ω : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) :
    let x := feedbackDistRespTraj A₁ A₂ B₁ C₁ C₂ ω K₁ x₀ u
    x = Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u (fun k a ↦ K₁ *ᵥ x k a) := by
  intro x
  have hpt : ∀ k a, x k a =
      Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u (fun k a ↦ K₁ *ᵥ x k a) k a := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      dsimp only [x, feedbackDistRespTraj_def] at ih ⊢
      rw [Matrix.stochStateTrajectory_succ, Matrix.stochStateTrajectory_succ]
      dsimp only
      rw [← ih a, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec,
        Matrix.zero_mulVec, add_zero, add_zero]
      abel
  funext k a
  exact hpt k a

end StageCostsAndIndices

section NashDefinitions

/-- Worst-case disturbance property (Definition 5): for fixed feedback control $u_k = K_2^* x_k$,
$v_k^* = K_1^* x_k^*$ minimizes $J_1(x_0, u^*, v)$ over all $v \in l_\omega^2$ in universe `u`,
with both candidate and perturbed performance-index series summable. -/
def IsWorstCaseDisturbance.{u₁, u₂, u₃, u₄, u}
    {n : Type u₁} {m₁ : Type u₂} {m₂ : Type u₃} {p : Type u₄}
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ)
    (K₁s : Matrix m₂ n ℝ) (K₂s : Matrix m₁ n ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
    IsIndependentWhiteNoise μ ω →
    ∀ x₀ : n → ℝ,
      let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
      let us := fun k a ↦ K₂s *ᵥ xs k a
      let vs := fun k a ↦ K₁s *ᵥ xs k a
      IsL2Process μ ω vs ∧
        Summable (fun k : ℕ ↦ stageCost1 μ C γ (xs k) (us k) (vs k)) ∧
        ∀ v : ℕ → Ω → m₂ → ℝ, IsL2Process μ ω v →
          let xv := Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂s x₀ v
          Summable (fun k : ℕ ↦ stageCost1 μ C γ (xv k) (fun a ↦ K₂s *ᵥ xv k a) (v k)) ∧
          perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ us vs ≤
            perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ (fun k a ↦ K₂s *ᵥ xv k a) v

/-- Definitional formula for `IsWorstCaseDisturbance`. -/
theorem isWorstCaseDisturbance_def.{u₁, u₂, u₃, u₄, u}
    {n : Type u₁} {m₁ : Type u₂} {m₂ : Type u₃} {p : Type u₄}
    [Fintype n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ)
    (K₁s : Matrix m₂ n ℝ) (K₂s : Matrix m₁ n ℝ) :
    IsWorstCaseDisturbance.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s =
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
        IsIndependentWhiteNoise μ ω →
        ∀ x₀ : n → ℝ,
          let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
          let us := fun k a ↦ K₂s *ᵥ xs k a
          let vs := fun k a ↦ K₁s *ᵥ xs k a
          IsL2Process μ ω vs ∧
            Summable (fun k : ℕ ↦ stageCost1 μ C γ (xs k) (us k) (vs k)) ∧
            ∀ v : ℕ → Ω → m₂ → ℝ, IsL2Process μ ω v →
              let xv := Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂s x₀ v
              Summable (fun k : ℕ ↦ stageCost1 μ C γ (xv k) (fun a ↦ K₂s *ᵥ xv k a) (v k)) ∧
              perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ us vs ≤
                perfIndex1 A₁ A₂ B₁ C₁ C₂ C γ μ ω x₀ (fun k a ↦ K₂s *ᵥ xv k a) v) := rfl

/-- Infinite-horizon stochastic $H_2/H_\infty$ solution predicate (Problem 1):
`(K₁*, K₂*)` solves Problem 1 in universe `u` if:
1. $u_k^* = K_2^* x_k$ is an admissible control policy (`IsAdmissibleCtrl A₁ A₂ B₁ K₂*`);
2. the closed-loop perturbation operator satisfies $\|\mathcal{L}\| < \gamma$
   (`PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂* γ`);
3. `(K₁*, K₂*)` forms a feedback Nash saddle point where $v_k^* = K_1^* x_k$ minimizes $J_1$
   and $u_k^* = K_2^* x_k$ minimizes $J_2$ over all mean-square stabilizing $u \in l_\omega^2$ with
   summable stage costs. -/
def IsStochasticH2HInftySolution.{u₁, u₂, u₃, u₄, u}
    {n : Type u₁} {m₁ : Type u₂} {m₂ : Type u₃} {p : Type u₄}
    [Fintype n] [DecidableEq n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ)
    (K₁s : Matrix m₂ n ℝ) (K₂s : Matrix m₁ n ℝ) : Prop :=
  Matrix.IsAdmissibleCtrl A₁ A₂ B₁ K₂s ∧
    Matrix.PerturbationNormLt.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C K₂s γ ∧
    IsWorstCaseDisturbance.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
      IsIndependentWhiteNoise μ ω →
      ∀ x₀ : n → ℝ,
        let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
        let us := fun k a ↦ K₂s *ᵥ xs k a
        let vs := fun k a ↦ K₁s *ᵥ xs k a
        IsL2Process μ ω us ∧
          Summable (fun k : ℕ ↦ stageCost2 μ C (xs k) (us k) (vs k)) ∧
          ∀ u : ℕ → Ω → m₁ → ℝ, IsL2Process μ ω u →
            let xu := feedbackDistRespTraj A₁ A₂ B₁ C₁ C₂ ω K₁s x₀ u
            Tendsto (fun k : ℕ ↦ ∫ a, xu k a ⬝ᵥ xu k a ∂μ) atTop (𝓝 0) →
            Summable (fun k : ℕ ↦
              stageCost2 μ C (xu k) (u k) (fun a ↦ K₁s *ᵥ xu k a)) →
            perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ us vs ≤
              perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ u
                (fun k a ↦ K₁s *ᵥ xu k a)

/-- Definitional formula for `IsStochasticH2HInftySolution`. -/
theorem isStochasticH2HInftySolution_def.{u₁, u₂, u₃, u₄, u}
    {n : Type u₁} {m₁ : Type u₂} {m₂ : Type u₃} {p : Type u₄}
    [Fintype n] [DecidableEq n] [Fintype m₁] [Fintype m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ)
    (K₁s : Matrix m₂ n ℝ) (K₂s : Matrix m₁ n ℝ) :
    IsStochasticH2HInftySolution.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s =
      (Matrix.IsAdmissibleCtrl A₁ A₂ B₁ K₂s ∧
        Matrix.PerturbationNormLt.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C K₂s γ ∧
        IsWorstCaseDisturbance.{u₁, u₂, u₃, u₄, u} A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
          IsIndependentWhiteNoise μ ω →
          ∀ x₀ : n → ℝ,
            let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁s K₂s x₀
            let us := fun k a ↦ K₂s *ᵥ xs k a
            let vs := fun k a ↦ K₁s *ᵥ xs k a
            IsL2Process μ ω us ∧
              Summable (fun k : ℕ ↦ stageCost2 μ C (xs k) (us k) (vs k)) ∧
              ∀ u : ℕ → Ω → m₁ → ℝ, IsL2Process μ ω u →
                let xu := feedbackDistRespTraj A₁ A₂ B₁ C₁ C₂ ω K₁s x₀ u
                Tendsto (fun k : ℕ ↦ ∫ a, xu k a ⬝ᵥ xu k a ∂μ) atTop (𝓝 0) →
                Summable (fun k : ℕ ↦
                  stageCost2 μ C (xu k) (u k) (fun a ↦ K₁s *ᵥ xu k a)) →
                perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ us vs ≤
                  perfIndex2 A₁ A₂ B₁ C₁ C₂ C μ ω x₀ u
                    (fun k a ↦ K₁s *ᵥ xu k a)) := rfl

end NashDefinitions

end Papers.arxiv_2311_14992
