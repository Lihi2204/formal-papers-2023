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

public import Papers.arxiv_2311_14992.QLearningAlgorithm
public import Papers.arxiv_2311_14992.ValueIteration

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Convergence and Stability Analysis of Model-Free Q-Learning

Formalizes Section III-C and Appendix A of Jiang, Wang, Zhao, and Shi (`arXiv:2311.14992v1`,
lines 643–753, 811–812, 855–915, and 1457–1598) under standard Lean axioms: Lemma 2
(`\label{LemQ-P}`, Appendix A), Theorem 1, Algorithm 1 ↔ Algorithm 2
equivalence (`L811-812`), pure-LQR and general limit-point forms of Theorem 2, and repaired
Theorem 3 (`\label{Thmstable}`, Remark 4).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2311_14992

section PrivateHelpers
private lemma isSymm_ctMul {n p : Type*} [Fintype p] (C : Matrix p n ℝ) : (Cᵀ * C).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
private lemma dotProduct_transpose_mul_self {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (x : s → ℝ) : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
private lemma posDef_of_isSymm_of_forall_pos {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) : S.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by
    simpa using h x hx
private lemma quad_add_expand {n : Type*} [Fintype n] (P : Matrix n n ℝ) (a b : n → ℝ) :
    (a + b) ⬝ᵥ (P *ᵥ (a + b)) =
      a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ a) + a ⬝ᵥ (P *ᵥ b) + b ⬝ᵥ (P *ᵥ b) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
private lemma mulVec_dotProduct_mulVec_le {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (x : s → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (∑ i : r, ∑ j : s, M i j ^ 2) * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) x
private lemma memLp_mulVec_coord {Ω r s : Type*} [MeasurableSpace Ω] [Fintype r] {μ : Measure Ω}
    (M : Matrix s r ℝ) {X : Ω → r → ℝ} (hX : ∀ j, MemLp (fun a ↦ X a j) 2 μ) (i : s) :
    MemLp (fun a ↦ (M *ᵥ X a) i) 2 μ := by
  classical
  have hsum : ∀ t : Finset r, MemLp (fun a ↦ ∑ j ∈ t, M i j * X a j) 2 μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => simp_rw [Finset.sum_insert hj]; exact ((hX j).const_mul _).add ih
  simpa only [Matrix.mulVec, dotProduct] using hsum Finset.univ
private lemma integrable_dotProduct_of_memLp {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    {μ : Measure Ω} {X Y : Ω → r → ℝ} (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ)
    (hY : ∀ i, MemLp (fun a ↦ Y a i) 2 μ) : Integrable (fun a ↦ X a ⬝ᵥ Y a) μ := by
  simp_rw [dotProduct]; refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact (hX i).integrable_mul (hY i)
private lemma summable_linMap_traj {Ω r n : Type*} [MeasurableSpace Ω] [Fintype r] [Fintype n]
    {μ : Measure Ω} (M : Matrix r n ℝ) {xs : ℕ → Ω → n → ℝ}
    (hxs_lp : ∀ k i, MemLp (fun a ↦ xs k a i) 2 μ)
    (hxs_summ : Summable (fun k : ℕ ↦ ∫ a, xs k a ⬝ᵥ xs k a ∂μ)) :
    Summable (fun k : ℕ ↦ ∫ a, (M *ᵥ xs k a) ⬝ᵥ (M *ᵥ xs k a) ∂μ) := by
  let cM : ℝ := ∑ i : r, ∑ j : n, M i j ^ 2
  refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun a ↦ dotProduct_self_nonneg' _)
    (fun k ↦ ?_) (hxs_summ.mul_left cM)
  rw [← integral_const_mul]; exact integral_mono
    (integrable_dotProduct_of_memLp (memLp_mulVec_coord M (hxs_lp k))
      (memLp_mulVec_coord M (hxs_lp k)))
    ((integrable_dotProduct_of_memLp (hxs_lp k) (hxs_lp k)).const_mul cM)
    fun a ↦ mulVec_dotProduct_mulVec_le M (xs k a)
private lemma memLp_augVec {Ω n m₁ m₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Ω → n → ℝ} {u : Ω → m₁ → ℝ} {v : Ω → m₂ → ℝ} (hx : ∀ j, MemLp (fun a ↦ x a j) 2 μ)
    (hu : ∀ j, MemLp (fun a ↦ u a j) 2 μ) (hv : ∀ j, MemLp (fun a ↦ v a j) 2 μ)
    (j : n ⊕ m₁ ⊕ m₂) : MemLp (fun a ↦ augVec (x a) (u a) (v a) j) 2 μ := by
  rcases j with j | j | j <;> [exact hx j; exact hu j; exact hv j]
private lemma qFuncFromMat_add_pert {Ω n m₁ m₂ : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m₁] [Fintype m₂] {μ : Measure Ω}
    (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) {x : Ω → n → ℝ} {u eu : Ω → m₁ → ℝ}
    {v ev : Ω → m₂ → ℝ} (hx : ∀ j, MemLp (fun a ↦ x a j) 2 μ)
    (hu : ∀ j, MemLp (fun a ↦ u a j) 2 μ) (heu : ∀ j, MemLp (fun a ↦ eu a j) 2 μ)
    (hv : ∀ j, MemLp (fun a ↦ v a j) 2 μ) (hev : ∀ j, MemLp (fun a ↦ ev a j) 2 μ) (pert : Ω → ℝ)
    (hpt : ∀ a, augVec (x a) (u a + eu a) (v a + ev a) ⬝ᵥ
        (H *ᵥ augVec (x a) (u a + eu a) (v a + ev a)) =
      augVec (x a) (u a) (v a) ⬝ᵥ (H *ᵥ augVec (x a) (u a) (v a)) + pert a) :
    qFuncFromMat μ H x (fun a ↦ u a + eu a) (fun a ↦ v a + ev a) =
      qFuncFromMat μ H x u v + ∫ a, pert a ∂μ := by
  have hz1 := memLp_augVec hx (fun j ↦ (hu j).add (heu j)) (fun j ↦ (hv j).add (hev j))
  have hz0 := memLp_augVec hx hu hv
  have h1 := integrable_dotProduct_of_memLp hz1 (memLp_mulVec_coord H hz1)
  have h0 := integrable_dotProduct_of_memLp hz0 (memLp_mulVec_coord H hz0)
  have hp := (h1.sub h0).congr (ae_of_all μ fun a ↦ sub_eq_of_eq_add' (hpt a))
  rw [qFuncFromMat_def, qFuncFromMat_def, funext hpt, integral_add h0 hp]
private lemma isNoiseNonAnticipative_mulVec {Ω r s : Type*} [Fintype r] {ω : ℕ → Ω → ℝ}
    (M : Matrix s r ℝ) {X : ℕ → Ω → r → ℝ} (hX : IsNoiseNonAnticipative ω X) :
    IsNoiseNonAnticipative ω (fun k a ↦ M *ᵥ X k a) := by
  rw [isNoiseNonAnticipative_iff] at hX ⊢
  refine fun k i ↦ @Finset.measurable_fun_sum ℝ r Ω _ _ _ (pastNoiseSigma ω k) _ Finset.univ
    fun j _ ↦ @Measurable.const_mul ℝ Ω _ _ (pastNoiseSigma ω k) _ _ (hX k j) (M i j)
private lemma isNoiseNonAnticipative_add {Ω r : Type*} {ω : ℕ → Ω → ℝ} {X Y : ℕ → Ω → r → ℝ}
    (hX : IsNoiseNonAnticipative ω X) (hY : IsNoiseNonAnticipative ω Y) :
    IsNoiseNonAnticipative ω (fun k a ↦ X k a + Y k a) := by
  rw [isNoiseNonAnticipative_iff] at hX hY ⊢; exact fun k i ↦ (hX k i).add (hY k i)
private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun i ↦ ∑ x ∈ s, f x i) atTop (𝓝 (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
private lemma tendsto_matrix_add {α β : Type*} {f g : ℕ → Matrix α β ℝ} {A B : Matrix α β ℝ}
    (hf : Tendsto f atTop (𝓝 A)) (hg : Tendsto g atTop (𝓝 B)) :
    Tendsto (fun i ↦ f i + g i) atTop (𝓝 (A + B)) :=
  tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf r) s).add
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg r) s)
private lemma tendsto_transpose_mul_mul {r c : Type*} [Fintype r] (M : Matrix r c ℝ)
    {P : ℕ → Matrix r r ℝ} {Ps : Matrix r r ℝ} (hP : Tendsto P atTop (𝓝 Ps)) :
    Tendsto (fun i ↦ Mᵀ * P i * M) atTop (𝓝 (Mᵀ * Ps * M)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact tendsto_sum_finset Finset.univ fun y _ ↦ (tendsto_sum_finset Finset.univ fun x _ ↦
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP x) y).const_mul (M x a)).mul_const (M y b)
private lemma tendsto_mulVec_const {r c : Type*} [Fintype c]
    {K : ℕ → Matrix r c ℝ} {Ks : Matrix r c ℝ} (hK : Tendsto K atTop (𝓝 Ks)) (x : c → ℝ) :
    Tendsto (fun i ↦ K i *ᵥ x) atTop (𝓝 (Ks *ᵥ x)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  exact tendsto_sum_finset Finset.univ fun b _ ↦
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hK a) b).mul_const (x b)
end PrivateHelpers

/-! ### Section 1: Lemma 2 (`\label{LemQ-P}`, Appendix A) -/

section Lemma2
variable {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
  [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
  (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)

/-- **Value-matrix evaluation along `qBellmanIter` (`\eqref{Pi:Hi}`, Appendix A)**. -/
theorem qEvalMat_qBellmanIter_eq_viMat {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ) (i : ℕ) :
    let H := qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ i
    qEvalMat H.1 (qGain1 H.1 H.2) (qGain2 H.1 H.2) = viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i ∧
      qEvalMat H.2 (qGain1 H.1 H.2) (qGain2 H.1 H.2) = viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i := by
  induction i with
  | zero => simp [qEvalMat_def]
  | succ i ih =>
    have hsymm := Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ γ i
    have hH : qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
        (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i),
         qMat2 A₁ A₂ B₁ C₁ C₂ Q (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i)) := by
      rw [qBellmanIter_succ, qBellmanStep_def]; dsimp only; rw [ih.1, ih.2]
    dsimp only; rw [hH]; dsimp only [viMat1_def, viMat2_def]
    rw [qGain1_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2,
      qGain2_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2, qEvalMat_qMat1, qEvalMat_qMat2]
    exact ⟨rfl, rfl⟩

/-- **Recursive Q-matrix, gain, and value-matrix identities** (`\eqref{Q1-Hi+1-Pi}`,
`\eqref{Q2-Hi+1-Pi}`, `\eqref{LammaP1i-Hi}`–`\eqref{LammaP2i-Hi}`, `\eqref{QlearnPiteration:A}`). -/
theorem qBellmanIter_eq_viMat_and_qMat {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ) (i : ℕ) :
    let H_next := qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)
    let K₁_next := qGain1 H_next.1 H_next.2; let K₂_next := qGain2 H_next.1 H_next.2
    let P₁_curr := viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i; let P₂_curr := viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i
    H_next = (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁_curr, qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂_curr) ∧
      (K₁_next = viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i ∧ K₂_next = viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i) ∧
      (qEvalMat H_next.1 K₁_next K₂_next = viMat1 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) ∧
        qEvalMat H_next.2 K₁_next K₂_next = viMat2 A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)) ∧
      (qEvalMat H_next.1 K₁_next K₂_next = Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁_curr
          K₁_next K₂_next - Q - K₂_nextᵀ * K₂_next + (γ ^ 2) • (K₁_nextᵀ * K₁_next) ∧
        qEvalMat H_next.2 K₁_next K₂_next = Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂_curr
          K₁_next K₂_next + Q + K₂_nextᵀ * K₂_next) := by
  intro H_next K₁_next K₂_next P₁_curr P₂_curr
  have hev_curr := qEvalMat_qBellmanIter_eq_viMat A₁ A₂ B₁ C₁ C₂ hQ γ i
  have hev_next := qEvalMat_qBellmanIter_eq_viMat A₁ A₂ B₁ C₁ C₂ hQ γ (i + 1)
  have hsymm := Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ γ i
  have hH : H_next = (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁_curr, qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂_curr) := by
    dsimp only [H_next, P₁_curr, P₂_curr]
    rw [qBellmanIter_succ, qBellmanStep_def]; dsimp only; rw [hev_curr.1, hev_curr.2]
  have hK₁ : K₁_next = viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i := by
    dsimp only [K₁_next, P₁_curr, P₂_curr] at hH ⊢; rw [hH, viGain1_def, viMat1_def, viMat2_def]
    exact qGain1_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2
  have hK₂ : K₂_next = viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i := by
    dsimp only [K₂_next, P₁_curr, P₂_curr] at hH ⊢; rw [hH, viGain2_def, viMat1_def, viMat2_def]
    exact qGain2_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2
  refine ⟨hH, ⟨hK₁, hK₂⟩, ⟨hev_next.1, hev_next.2⟩, ?_, ?_⟩
  · dsimp only [P₁_curr] at hH ⊢; rw [hH, qEvalMat_qMat1]
  · dsimp only [P₂_curr] at hH ⊢; rw [hH, qEvalMat_qMat2]

/-- **Lemma 2 (`\label{LemQ-P}`, Appendix A)**: decoupled Riccati form of Q-learning. -/
theorem lem_q_p_riccati {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ) (i : ℕ)
    (hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i)) :
    let H_curr := qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ i
    let H_next := qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)
    let P₁ := qEvalMat H_curr.1 (qGain1 H_curr.1 H_curr.2) (qGain2 H_curr.1 H_curr.2)
    let P₂ := qEvalMat H_curr.2 (qGain1 H_curr.1 H_curr.2) (qGain2 H_curr.1 H_curr.2)
    let K₁ := qGain1 H_next.1 H_next.2; let K₂ := qGain2 H_next.1 H_next.2
    let P₁_next := qEvalMat H_next.1 K₁ K₂; let P₂_next := qEvalMat H_next.2 K₁ K₂
    let Δ₁ := Matrix.gareDelta1 C₁ C₂ γ P₁; let Δ₂ := Matrix.gareDelta2 B₁ P₂
    let M₁ := (A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂; let M₂ := (A₁ + C₁ * K₁)ᵀ * P₂ * B₁
    (P₁_next = Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ +
        (γ ^ 2) • (K₁ᵀ * K₁)) ∧
      (P₂_next = Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂) ∧
      (K₁ = -Δ₁⁻¹ * M₁ᵀ ∧ K₂ = -Δ₂⁻¹ * M₂ᵀ) ∧
      (P₁_next = (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ - Q - K₂ᵀ * K₂ -
        M₁ * Δ₁⁻¹ * M₁ᵀ) ∧
      (P₂_next = (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) +
        (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) + Q - M₂ * Δ₂⁻¹ * M₂ᵀ) := by
  intro H_curr H_next P₁ P₂ K₁ K₂ P₁_next P₂_next Δ₁ Δ₂ M₁ M₂
  obtain ⟨hP₁, hP₂⟩ := qEvalMat_qBellmanIter_eq_viMat A₁ A₂ B₁ C₁ C₂ hQ γ i
  obtain ⟨_, ⟨hK₁, hK₂⟩, ⟨hP₁_next, hP₂_next⟩, _⟩ :=
    qBellmanIter_eq_viMat_and_qMat A₁ A₂ B₁ C₁ C₂ hQ γ i
  have hvi := lem_vi_p_riccati A₁ A₂ B₁ C₁ C₂ hQ γ i hwd
  dsimp only [H_curr, H_next, P₁, P₂, K₁, K₂, P₁_next, P₂_next, Δ₁, Δ₂, M₁, M₂]
  rw [hP₁, hP₂, hP₁_next, hP₂_next, hK₁, hK₂]; exact hvi
end Lemma2

/-! ### Section 2: Theorem 1 — Probing-Noise Unbiasedness -/

section Theorem1ProbingUnbiasedness
section PerturbationAndTraj
variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
  (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)

/-- Cross plus quadratic probing-noise terms in `(eu, ev)` for $Q_1$ / $d_1$ (`L706-739`). -/
def probingPerturb1 (γ : ℝ) (P₁ : Matrix n n ℝ) (x : n → ℝ) (u eu : m₁ → ℝ) (v ev : m₂ → ℝ) : ℝ :=
  (-(eu ⬝ᵥ u) + γ ^ 2 * (ev ⬝ᵥ v) + (C₂ *ᵥ ev) ⬝ᵥ (P₁ *ᵥ (A₂ *ᵥ x + C₂ *ᵥ v)) +
      (B₁ *ᵥ eu + C₁ *ᵥ ev) ⬝ᵥ (P₁ *ᵥ (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v))) +
    (-(u ⬝ᵥ eu) + γ ^ 2 * (v ⬝ᵥ ev) + (A₂ *ᵥ x + C₂ *ᵥ v) ⬝ᵥ (P₁ *ᵥ (C₂ *ᵥ ev)) +
      (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v) ⬝ᵥ (P₁ *ᵥ (B₁ *ᵥ eu + C₁ *ᵥ ev))) +
    (-(eu ⬝ᵥ eu) + γ ^ 2 * (ev ⬝ᵥ ev) + (C₂ *ᵥ ev) ⬝ᵥ (P₁ *ᵥ (C₂ *ᵥ ev)) +
      (B₁ *ᵥ eu + C₁ *ᵥ ev) ⬝ᵥ (P₁ *ᵥ (B₁ *ᵥ eu + C₁ *ᵥ ev)))

/-- Cross plus quadratic probing-noise terms in `(eu, ev)` for $Q_2$ / $d_2$ (`L753`). -/
def probingPerturb2 (P₂ : Matrix n n ℝ) (x : n → ℝ) (u eu : m₁ → ℝ) (v ev : m₂ → ℝ) : ℝ :=
  (eu ⬝ᵥ u + (C₂ *ᵥ ev) ⬝ᵥ (P₂ *ᵥ (A₂ *ᵥ x + C₂ *ᵥ v)) +
      (B₁ *ᵥ eu + C₁ *ᵥ ev) ⬝ᵥ (P₂ *ᵥ (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v))) +
    (u ⬝ᵥ eu + (A₂ *ᵥ x + C₂ *ᵥ v) ⬝ᵥ (P₂ *ᵥ (C₂ *ᵥ ev)) +
      (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v) ⬝ᵥ (P₂ *ᵥ (B₁ *ᵥ eu + C₁ *ᵥ ev))) +
    (eu ⬝ᵥ eu + (C₂ *ᵥ ev) ⬝ᵥ (P₂ *ᵥ (C₂ *ᵥ ev)) +
      (B₁ *ᵥ eu + C₁ *ᵥ ev) ⬝ᵥ (P₂ *ᵥ (B₁ *ᵥ eu + C₁ *ᵥ ev)))

/-- Pointwise quadratic expansion of `qMat1` on perturbed inputs `(u + eu, v + ev)` (`L699-716`). -/
theorem dotProduct_qMat1_add_probing [DecidableEq m₁] [DecidableEq m₂]
    (Q : Matrix n n ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) (x : n → ℝ) (u eu : m₁ → ℝ) (v ev : m₂ → ℝ) :
    augVec x (u + eu) (v + ev) ⬝ᵥ (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁ *ᵥ augVec x (u + eu) (v + ev)) =
      augVec x u v ⬝ᵥ (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁ *ᵥ augVec x u v) +
        probingPerturb1 A₁ A₂ B₁ C₁ C₂ γ P₁ x u eu v ev := by
  rw [dotProduct_qMat1_mulVec_augVec, dotProduct_qMat1_mulVec_augVec, probingPerturb1]
  have hd1 : A₁ *ᵥ x + B₁ *ᵥ (u + eu) + C₁ *ᵥ (v + ev) =
      (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v) + (B₁ *ᵥ eu + C₁ *ᵥ ev) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add]; abel
  have hd2 : A₂ *ᵥ x + C₂ *ᵥ (v + ev) = (A₂ *ᵥ x + C₂ *ᵥ v) + C₂ *ᵥ ev := by
    rw [Matrix.mulVec_add]; abel
  rw [hd1, hd2, quad_add_expand P₁ (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v) (B₁ *ᵥ eu + C₁ *ᵥ ev),
    quad_add_expand P₁ (A₂ *ᵥ x + C₂ *ᵥ v) (C₂ *ᵥ ev), add_dotProduct, dotProduct_add,
    dotProduct_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring

/-- Pointwise quadratic expansion of `qMat2` on perturbed inputs `(u + eu, v + ev)` (`L753`). -/
theorem dotProduct_qMat2_add_probing [DecidableEq m₁]
    (Q P₂ : Matrix n n ℝ) (x : n → ℝ) (u eu : m₁ → ℝ) (v ev : m₂ → ℝ) :
    augVec x (u + eu) (v + ev) ⬝ᵥ (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂ *ᵥ augVec x (u + eu) (v + ev)) =
      augVec x u v ⬝ᵥ (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂ *ᵥ augVec x u v) +
        probingPerturb2 A₁ A₂ B₁ C₁ C₂ P₂ x u eu v ev := by
  rw [dotProduct_qMat2_mulVec_augVec, dotProduct_qMat2_mulVec_augVec, probingPerturb2]
  have hd1 : A₁ *ᵥ x + B₁ *ᵥ (u + eu) + C₁ *ᵥ (v + ev) =
      (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v) + (B₁ *ᵥ eu + C₁ *ᵥ ev) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add]; abel
  have hd2 : A₂ *ᵥ x + C₂ *ᵥ (v + ev) = (A₂ *ᵥ x + C₂ *ᵥ v) + C₂ *ᵥ ev := by
    rw [Matrix.mulVec_add]; abel
  rw [hd1, hd2, quad_add_expand P₂ (A₁ *ᵥ x + B₁ *ᵥ u + C₁ *ᵥ v) (B₁ *ᵥ eu + C₁ *ᵥ ev),
    quad_add_expand P₂ (A₂ *ᵥ x + C₂ *ᵥ v) (C₂ *ᵥ ev), add_dotProduct, dotProduct_add,
    dotProduct_add]; ring

/-- Closed-loop SDLTI trajectory under state-feedback gains `(K₁, K₂)` with additive probing noises
`(eu, ev)` ($\hat{u}_k = K_2 x_k + e_{uk}$, $\hat{v}_k = K_1 x_k + e_{vk}$, `L697`). -/
def probedStateTraj {Ω : Type*} (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) (eu : ℕ → Ω → m₁ → ℝ) (ev : ℕ → Ω → m₂ → ℝ) : ℕ → Ω → n → ℝ
  | 0, _ => x₀
  | k + 1, a =>
      let xk := probedStateTraj ω K₁ K₂ x₀ eu ev k a
      A₁ *ᵥ xk + B₁ *ᵥ probedCtrl K₂ xk (eu k a) + C₁ *ᵥ probedDist K₁ xk (ev k a) +
        ω k a • (A₂ *ᵥ xk + C₂ *ᵥ probedDist K₁ xk (ev k a))

/-- Initial state of `probedStateTraj`. -/
@[simp] lemma probedStateTraj_zero {Ω : Type*} (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ)
    (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) (eu : ℕ → Ω → m₁ → ℝ) (ev : ℕ → Ω → m₂ → ℝ) (a : Ω) :
    probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ eu ev 0 a = x₀ := rfl

/-- Step relation of `probedStateTraj`. -/
theorem probedStateTraj_succ {Ω : Type*} (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) (eu : ℕ → Ω → m₁ → ℝ) (ev : ℕ → Ω → m₂ → ℝ) (k : ℕ) (a : Ω) :
    probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ eu ev (k + 1) a =
      let xk := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ eu ev k a
      A₁ *ᵥ xk + B₁ *ᵥ probedCtrl K₂ xk (eu k a) + C₁ *ᵥ probedDist K₁ xk (ev k a) +
        ω k a • (A₂ *ᵥ xk + C₂ *ᵥ probedDist K₁ xk (ev k a)) := rfl

private lemma probedStateTraj_eq_closedLoopDriven {Ω : Type*} (ω : ℕ → Ω → ℝ) (K₁ : Matrix m₂ n ℝ)
    (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) (eu : ℕ → Ω → m₁ → ℝ) (ev : ℕ → Ω → m₂ → ℝ) :
    probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ eu ev =
      Matrix.stochStateTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) B₁ C₁ C₂ ω x₀ eu ev := by
  funext k a; induction k with
  | zero => rfl
  | succ k ih =>
    rw [probedStateTraj_succ, Matrix.stochStateTrajectory_succ]
    dsimp only [probedCtrl_def, probedDist_def]; rw [ih]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, smul_add]; abel

private lemma probedStateTraj_eq_stochStateTrajectory {Ω : Type*} (ω : ℕ → Ω → ℝ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ)
    (eu : ℕ → Ω → m₁ → ℝ) (ev : ℕ → Ω → m₂ → ℝ) :
    let x := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ eu ev
    x = Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀
      (fun t a ↦ probedCtrl K₂ (x t a) (eu t a)) (fun t a ↦ probedDist K₁ (x t a) (ev t a)) := by
  intro x; funext k a; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [x] at ih ⊢; rw [probedStateTraj_succ, Matrix.stochStateTrajectory_succ]
    dsimp only; rw [← ih]

private lemma probedStateTraj_na_and_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) {eu : ℕ → Ω → m₁ → ℝ} {ev : ℕ → Ω → m₂ → ℝ}
    (heu_na : IsNoiseNonAnticipative ω eu) (hev_na : IsNoiseNonAnticipative ω ev)
    (heu_lp : ∀ t j, MemLp (fun a ↦ eu t a j) 2 μ) (hev_lp : ∀ t j, MemLp (fun a ↦ ev t a j) 2 μ) :
    let x := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ eu ev
    IsNoiseNonAnticipative ω x ∧ (∀ t j, MemLp (fun a ↦ x t a j) 2 μ) ∧
      IsNoiseNonAnticipative ω (fun t a ↦ probedCtrl K₂ (x t a) (eu t a)) ∧
      IsNoiseNonAnticipative ω (fun t a ↦ probedDist K₁ (x t a) (ev t a)) ∧
      (∀ t j, MemLp (fun a ↦ probedCtrl K₂ (x t a) (eu t a) j) 2 μ) ∧
      (∀ t j, MemLp (fun a ↦ probedDist K₁ (x t a) (ev t a) j) 2 μ) := by
  intro x; have hx_eq := probedStateTraj_eq_closedLoopDriven A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ eu ev
  have hx_na : IsNoiseNonAnticipative ω x := by
    dsimp only [x]; rw [hx_eq]
    exact Matrix.isNoiseNonAnticipative_stochStateTrajectory _ _ B₁ C₁ C₂ ω x₀ heu_na hev_na
  have hx_lp : ∀ t j, MemLp (fun a ↦ x t a j) 2 μ := fun t j ↦
    (Matrix.memLp_stochStateTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁)
      B₁ C₁ C₂ hω x₀ heu_na hev_na heu_lp hev_lp t j).ae_eq
      (ae_of_all μ fun a ↦ (congrFun (congrFun (congrFun hx_eq t) a) j).symm)
  exact ⟨hx_na, hx_lp, isNoiseNonAnticipative_add (isNoiseNonAnticipative_mulVec K₂ hx_na) heu_na,
    isNoiseNonAnticipative_add (isNoiseNonAnticipative_mulVec K₁ hx_na) hev_na,
    fun t j ↦ (memLp_mulVec_coord K₂ (hx_lp t) j).add (heu_lp t j),
    fun t j ↦ (memLp_mulVec_coord K₁ (hx_lp t) j).add (hev_lp t j)⟩
end PerturbationAndTraj

section BellmanCancellation
variable {Ω n m₁ m₂ p : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
  [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
  (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ)

/-- **Probing-noise Bellman expansion and cancellation for $Q_1$ (`L699-753`, Theorem 1)**. -/
theorem probingNoise_bellman_cancellation_1 (γ : ℝ) (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (H₁ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ) {u eu : ℕ → Ω → m₁ → ℝ} {v ev : ℕ → Ω → m₂ → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u) (heu_na : IsNoiseNonAnticipative ω eu)
    (hv_na : IsNoiseNonAnticipative ω v) (hev_na : IsNoiseNonAnticipative ω ev)
    (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ) (heu_lp : ∀ k j, MemLp (fun a ↦ eu k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ) (hev_lp : ∀ k j, MemLp (fun a ↦ ev k a j) 2 μ)
    (k : ℕ) :
    let uh := fun t a ↦ u t a + eu t a; let vh := fun t a ↦ v t a + ev t a
    let xh := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ uh vh
    let P₁ := qEvalMat H₁ K₁ K₂; let H₁_next := qMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ P₁
    qFuncFromMat μ H₁_next (xh k) (uh k) (vh k) = qFuncFromMat μ H₁_next (xh k) (u k) (v k) +
        ∫ a, probingPerturb1 A₁ A₂ B₁ C₁ C₂ γ P₁ (xh k a) (u k a) (eu k a) (v k a) (ev k a) ∂μ ∧
      tdTarget1 μ C γ K₁ K₂ H₁ (xh k) (xh (k + 1)) (uh k) (vh k) =
        qFuncFromMat μ H₁_next (xh k) (u k) (v k) +
          ∫ a, probingPerturb1 A₁ A₂ B₁ C₁ C₂ γ P₁ (xh k a) (u k a) (eu k a) (v k a) (ev k a) ∂μ ∧
      qFuncFromMat μ H₁_next (xh k) (uh k) (vh k) =
        tdTarget1 μ C γ K₁ K₂ H₁ (xh k) (xh (k + 1)) (uh k) (vh k) ∧
      qFuncFromMat μ H₁_next (xh k) (uh k) (vh k) =
        stageCost1 μ C γ (xh k) (uh k) (vh k) + ∫ a, xh (k + 1) a ⬝ᵥ (P₁ *ᵥ xh (k + 1) a) ∂μ := by
  intro uh vh xh P₁ H₁_next
  have huh_na := isNoiseNonAnticipative_add hu_na heu_na
  have hvh_na := isNoiseNonAnticipative_add hv_na hev_na
  have huh_lp : ∀ t j, MemLp (fun a ↦ uh t a j) 2 μ := fun t j ↦ (hu_lp t j).add (heu_lp t j)
  have hvh_lp : ∀ t j, MemLp (fun a ↦ vh t a j) 2 μ := fun t j ↦ (hv_lp t j).add (hev_lp t j)
  have hxh_lp :=
    Matrix.memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω x₀ huh_na hvh_na huh_lp hvh_lp k
  have hexp := qFuncFromMat_add_pert H₁_next hxh_lp (hu_lp k) (heu_lp k) (hv_lp k) (hev_lp k) _
    fun a ↦ dotProduct_qMat1_add_probing A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ P₁
      (xh k a) (u k a) (eu k a) (v k a) (ev k a)
  have htd := tdTarget1_eq_qFuncFromMat_qMat1 A₁ A₂ B₁ C₁ C₂ C γ K₁ K₂ H₁
    hω x₀ huh_na hvh_na huh_lp hvh_lp k
  exact ⟨hexp, htd.trans hexp, htd.symm,
    qMat1_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C γ P₁ hω x₀ huh_na hvh_na huh_lp hvh_lp k⟩

omit [DecidableEq m₂] in
/-- **Probing-noise Bellman expansion and cancellation for $Q_2$ (`L753`, Theorem 1)**. -/
theorem probingNoise_bellman_cancellation_2 (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ)
    (H₂ : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ) {u eu : ℕ → Ω → m₁ → ℝ} {v ev : ℕ → Ω → m₂ → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u) (heu_na : IsNoiseNonAnticipative ω eu)
    (hv_na : IsNoiseNonAnticipative ω v) (hev_na : IsNoiseNonAnticipative ω ev)
    (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ) (heu_lp : ∀ k j, MemLp (fun a ↦ eu k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ) (hev_lp : ∀ k j, MemLp (fun a ↦ ev k a j) 2 μ)
    (k : ℕ) :
    let uh := fun t a ↦ u t a + eu t a; let vh := fun t a ↦ v t a + ev t a
    let xh := Matrix.stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ uh vh
    let P₂ := qEvalMat H₂ K₁ K₂; let H₂_next := qMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) P₂
    qFuncFromMat μ H₂_next (xh k) (uh k) (vh k) = qFuncFromMat μ H₂_next (xh k) (u k) (v k) +
        ∫ a, probingPerturb2 A₁ A₂ B₁ C₁ C₂ P₂ (xh k a) (u k a) (eu k a) (v k a) (ev k a) ∂μ ∧
      tdTarget2 μ C K₁ K₂ H₂ (xh k) (xh (k + 1)) (uh k) (vh k) =
        qFuncFromMat μ H₂_next (xh k) (u k) (v k) +
          ∫ a, probingPerturb2 A₁ A₂ B₁ C₁ C₂ P₂ (xh k a) (u k a) (eu k a) (v k a) (ev k a) ∂μ ∧
      qFuncFromMat μ H₂_next (xh k) (uh k) (vh k) =
        tdTarget2 μ C K₁ K₂ H₂ (xh k) (xh (k + 1)) (uh k) (vh k) ∧
      qFuncFromMat μ H₂_next (xh k) (uh k) (vh k) =
        stageCost2 μ C (xh k) (uh k) (vh k) + ∫ a, xh (k + 1) a ⬝ᵥ (P₂ *ᵥ xh (k + 1) a) ∂μ := by
  intro uh vh xh P₂ H₂_next
  have huh_na := isNoiseNonAnticipative_add hu_na heu_na
  have hvh_na := isNoiseNonAnticipative_add hv_na hev_na
  have huh_lp : ∀ t j, MemLp (fun a ↦ uh t a j) 2 μ := fun t j ↦ (hu_lp t j).add (heu_lp t j)
  have hvh_lp : ∀ t j, MemLp (fun a ↦ vh t a j) 2 μ := fun t j ↦ (hv_lp t j).add (hev_lp t j)
  have hxh_lp :=
    Matrix.memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω x₀ huh_na hvh_na huh_lp hvh_lp k
  have hexp := qFuncFromMat_add_pert H₂_next hxh_lp (hu_lp k) (heu_lp k) (hv_lp k) (hev_lp k) _
    fun a ↦ dotProduct_qMat2_add_probing A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) P₂
      (xh k a) (u k a) (eu k a) (v k a) (ev k a)
  have htd := tdTarget2_eq_qFuncFromMat_qMat2 A₁ A₂ B₁ C₁ C₂ C K₁ K₂ H₂
    hω x₀ huh_na hvh_na huh_lp hvh_lp k
  exact ⟨hexp, htd.trans hexp, htd.symm,
    qMat2_quad_expectation_eq A₁ A₂ B₁ C₁ C₂ C P₂ hω x₀ huh_na hvh_na huh_lp hvh_lp k⟩

/-- **Probing-noise Bellman cancellation along `probedStateTraj` (`L697-753`, Theorem 1)**. -/
theorem probingNoise_feedback_bellman_cancellation (γ : ℝ)
    (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {eu : ℕ → Ω → m₁ → ℝ} {ev : ℕ → Ω → m₂ → ℝ}
    (heu_na : IsNoiseNonAnticipative ω eu) (hev_na : IsNoiseNonAnticipative ω ev)
    (heu_lp : ∀ k j, MemLp (fun a ↦ eu k a j) 2 μ) (hev_lp : ∀ k j, MemLp (fun a ↦ ev k a j) 2 μ)
    (k : ℕ) :
    let K₁ := qGain1 H.1 H.2; let K₂ := qGain2 H.1 H.2
    let xh := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ eu ev
    let uh := fun t a ↦ probedCtrl K₂ (xh t a) (eu t a)
    let vh := fun t a ↦ probedDist K₁ (xh t a) (ev t a)
    let H_next := qBellmanStep A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ H
    (qFuncFromMat μ H_next.1 (xh k) (uh k) (vh k) =
        qFuncFromMat μ H_next.1 (xh k) (fun a ↦ K₂ *ᵥ xh k a) (fun a ↦ K₁ *ᵥ xh k a) +
          ∫ a, probingPerturb1 A₁ A₂ B₁ C₁ C₂ γ (qEvalMat H.1 K₁ K₂)
            (xh k a) (K₂ *ᵥ xh k a) (eu k a) (K₁ *ᵥ xh k a) (ev k a) ∂μ ∧
      qFuncFromMat μ H_next.1 (xh k) (uh k) (vh k) =
        tdTarget1 μ C γ K₁ K₂ H.1 (xh k) (xh (k + 1)) (uh k) (vh k)) ∧
    (qFuncFromMat μ H_next.2 (xh k) (uh k) (vh k) =
        qFuncFromMat μ H_next.2 (xh k) (fun a ↦ K₂ *ᵥ xh k a) (fun a ↦ K₁ *ᵥ xh k a) +
          ∫ a, probingPerturb2 A₁ A₂ B₁ C₁ C₂ (qEvalMat H.2 K₁ K₂)
            (xh k a) (K₂ *ᵥ xh k a) (eu k a) (K₁ *ᵥ xh k a) (ev k a) ∂μ ∧
      qFuncFromMat μ H_next.2 (xh k) (uh k) (vh k) =
        tdTarget2 μ C K₁ K₂ H.2 (xh k) (xh (k + 1)) (uh k) (vh k)) := by
  intro K₁ K₂ xh uh vh H_next
  obtain ⟨hx_na, hx_lp, _, _, _, _⟩ :=
    probedStateTraj_na_and_memLp A₁ A₂ B₁ C₁ C₂ hω K₁ K₂ x₀ heu_na hev_na heu_lp hev_lp
  have hx_eq := probedStateTraj_eq_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀ eu ev
  have hc1 := probingNoise_bellman_cancellation_1 A₁ A₂ B₁ C₁ C₂ C γ K₁ K₂ H.1 hω x₀
    (isNoiseNonAnticipative_mulVec K₂ hx_na) heu_na (isNoiseNonAnticipative_mulVec K₁ hx_na) hev_na
    (fun t j ↦ memLp_mulVec_coord K₂ (hx_lp t) j) heu_lp
    (fun t j ↦ memLp_mulVec_coord K₁ (hx_lp t) j) hev_lp k
  have hc2 := probingNoise_bellman_cancellation_2 A₁ A₂ B₁ C₁ C₂ C K₁ K₂ H.2 hω x₀
    (isNoiseNonAnticipative_mulVec K₂ hx_na) heu_na (isNoiseNonAnticipative_mulVec K₁ hx_na) hev_na
    (fun t j ↦ memLp_mulVec_coord K₂ (hx_lp t) j) heu_lp
    (fun t j ↦ memLp_mulVec_coord K₁ (hx_lp t) j) hev_lp k
  dsimp only [xh, uh, vh, H_next, qBellmanStep_def, probedCtrl_def, probedDist_def]
    at hx_eq hc1 hc2 ⊢
  rw [← hx_eq] at hc1 hc2; exact ⟨⟨hc1.1, hc1.2.2.1⟩, ⟨hc2.1, hc2.2.2.1⟩⟩
end BellmanCancellation

section ProbedBatchDefs
variable {Ω n m₁ m₂ p s : Type*} [MeasurableSpace Ω] [Fintype n]
  [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
  (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
  (μ : Measure Ω) (ω : ℕ → Ω → ℝ)
  (H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ)
  (x₀ : s → n → ℝ) (eu : s → ℕ → Ω → m₁ → ℝ) (ev : s → ℕ → Ω → m₂ → ℝ) (k : s → ℕ)

omit [Fintype p] in
/-- Sample regressor matrix $X \in \mathbb{R}^{s \times d(d+1)/2}$ along `s` probed trajectories. -/
noncomputable def probedRegressorMat {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d) :
    Matrix s (SymUpperIdx (Fin d)) ℝ :=
  let K₁ := qGain1 H.1 H.2; let K₂ := qGain2 H.1 H.2
  Matrix.of fun r ↦ let x := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ (x₀ r) (eu r) (ev r)
    vech ((secondMomentMat μ (fun a ↦ augVec (x (k r) a) (probedCtrl K₂ (x (k r) a) (eu r (k r) a))
      (probedDist K₁ (x (k r) a) (ev r (k r) a)))).reindex e e)

omit [Fintype p] in
/-- Row evaluation of `probedRegressorMat`. -/
@[simp] lemma probedRegressorMat_apply {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d) (r : s) :
    probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω H x₀ eu ev k e r =
      let K₁ := qGain1 H.1 H.2; let K₂ := qGain2 H.1 H.2
      let x := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ (x₀ r) (eu r) (ev r)
      vech ((secondMomentMat μ (fun a ↦ augVec (x (k r) a)
        (probedCtrl K₂ (x (k r) a) (eu r (k r) a))
        (probedDist K₁ (x (k r) a) (ev r (k r) a)))).reindex e e) := rfl

/-- Sample TD target vector $Y_1 \in \mathbb{R}^s$ for $H_1$ along probed trajectories. -/
noncomputable def probedTDVec1 (C : Matrix p n ℝ) (γ : ℝ) : s → ℝ :=
  let K₁ := qGain1 H.1 H.2; let K₂ := qGain2 H.1 H.2
  fun r ↦ let x := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ (x₀ r) (eu r) (ev r)
    tdTarget1 μ C γ K₁ K₂ H.1 (x (k r)) (x (k r + 1))
      (fun a ↦ probedCtrl K₂ (x (k r) a) (eu r (k r) a))
      (fun a ↦ probedDist K₁ (x (k r) a) (ev r (k r) a))

/-- Entry evaluation of `probedTDVec1`. -/
@[simp] lemma probedTDVec1_apply (C : Matrix p n ℝ) (γ : ℝ) (r : s) :
    probedTDVec1 A₁ A₂ B₁ C₁ C₂ μ ω H x₀ eu ev k C γ r =
      let K₁ := qGain1 H.1 H.2; let K₂ := qGain2 H.1 H.2
      let x := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ (x₀ r) (eu r) (ev r)
      tdTarget1 μ C γ K₁ K₂ H.1 (x (k r)) (x (k r + 1))
        (fun a ↦ probedCtrl K₂ (x (k r) a) (eu r (k r) a))
        (fun a ↦ probedDist K₁ (x (k r) a) (ev r (k r) a)) := rfl

/-- Sample TD target vector $Y_2 \in \mathbb{R}^s$ for $H_2$ along probed trajectories. -/
noncomputable def probedTDVec2 (C : Matrix p n ℝ) : s → ℝ :=
  let K₁ := qGain1 H.1 H.2; let K₂ := qGain2 H.1 H.2
  fun r ↦ let x := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ (x₀ r) (eu r) (ev r)
    tdTarget2 μ C K₁ K₂ H.2 (x (k r)) (x (k r + 1))
      (fun a ↦ probedCtrl K₂ (x (k r) a) (eu r (k r) a))
      (fun a ↦ probedDist K₁ (x (k r) a) (ev r (k r) a))

/-- Entry evaluation of `probedTDVec2`. -/
@[simp] lemma probedTDVec2_apply (C : Matrix p n ℝ) (r : s) :
    probedTDVec2 A₁ A₂ B₁ C₁ C₂ μ ω H x₀ eu ev k C r =
      let K₁ := qGain1 H.1 H.2; let K₂ := qGain2 H.1 H.2
      let x := probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ (x₀ r) (eu r) (ev r)
      tdTarget2 μ C K₁ K₂ H.2 (x (k r)) (x (k r + 1))
        (fun a ↦ probedCtrl K₂ (x (k r) a) (eu r (k r) a))
        (fun a ↦ probedDist K₁ (x (k r) a) (ev r (k r) a)) := rfl
end ProbedBatchDefs

/-- Online model-free data-driven Q-learning sequence $(\hat{H}_1^{(i)}, \hat{H}_2^{(i)})_{i \ge 0}$
of Algorithm 1, updated at step `i` from `(X i, Y₁ i, Y₂ i)` via `qDataStep`. -/
noncomputable def qDataIter {n m₁ m₂ s : Type*} {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d) [Fintype s]
    (X : ℕ → Matrix s (SymUpperIdx (Fin d)) ℝ) (Y₁ Y₂ : ℕ → s → ℝ) :
    ℕ → Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ
  | 0 => (0, 0)
  | i + 1 => qDataStep e (X i) (Y₁ i) (Y₂ i)

/-- Initial iterate `(0, 0)` of `qDataIter`. -/
@[simp] lemma qDataIter_zero {n m₁ m₂ s : Type*} {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d) [Fintype s]
    (X : ℕ → Matrix s (SymUpperIdx (Fin d)) ℝ) (Y₁ Y₂ : ℕ → s → ℝ) :
    qDataIter e X Y₁ Y₂ 0 = (0, 0) := rfl

/-- Step formula for `qDataIter`. -/
theorem qDataIter_succ {n m₁ m₂ s : Type*} {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d) [Fintype s]
    (X : ℕ → Matrix s (SymUpperIdx (Fin d)) ℝ) (Y₁ Y₂ : ℕ → s → ℝ) (i : ℕ) :
    qDataIter e X Y₁ Y₂ (i + 1) = qDataStep e (X i) (Y₁ i) (Y₂ i) := rfl

section LeastSquaresUnbiasedness
variable {Ω n m₁ m₂ p s : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
  [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p] [Fintype s]
  {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d)
  (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
  (C : Matrix p n ℝ) (γ : ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}

/-- **Theorem 1 (`\label{Thm-PEimpact}`, single-step least-squares unbiasedness)**. -/
theorem probingNoise_leastSquares_unbiased
    {H : Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ × Matrix (n ⊕ m₁ ⊕ m₂) (n ⊕ m₁ ⊕ m₂) ℝ}
    (hH₁ : H.1.IsSymm) (hH₂ : H.2.IsSymm) (hω : IsIndependentWhiteNoise μ ω) (x₀ : s → n → ℝ)
    (eu : s → ℕ → Ω → m₁ → ℝ) (ev : s → ℕ → Ω → m₂ → ℝ) (k : s → ℕ)
    (heu_na : ∀ r, IsNoiseNonAnticipative ω (eu r)) (hev_na : ∀ r, IsNoiseNonAnticipative ω (ev r))
    (heu_lp : ∀ r t j, MemLp (fun a ↦ eu r t a j) 2 μ)
    (hev_lp : ∀ r t j, MemLp (fun a ↦ ev r t a j) 2 μ)
    (hdet : IsUnit ((probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω H x₀ eu ev k e)ᵀ *
      probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω H x₀ eu ev k e).det) :
    qDataStep e (probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω H x₀ eu ev k e)
      (probedTDVec1 A₁ A₂ B₁ C₁ C₂ μ ω H x₀ eu ev k C γ)
      (probedTDVec2 A₁ A₂ B₁ C₁ C₂ μ ω H x₀ eu ev k C) =
      qBellmanStep A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ H := by
  let K₁ := qGain1 H.1 H.2; let K₂ := qGain2 H.1 H.2
  let x := fun r ↦ probedStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ (x₀ r) (eu r) (ev r)
  let uh := fun r t a ↦ probedCtrl K₂ (x r t a) (eu r t a)
  let vh := fun r t a ↦ probedDist K₁ (x r t a) (ev r t a)
  have hreg (r : s) := probedStateTraj_na_and_memLp A₁ A₂ B₁ C₁ C₂ hω K₁ K₂ (x₀ r)
    (heu_na r) (hev_na r) (heu_lp r) (hev_lp r)
  have hx_eq (r : s) := probedStateTraj_eq_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω K₁ K₂
    (x₀ r) (eu r) (ev r)
  exact qDataStep_eq_qBellmanStep e A₁ A₂ B₁ C₁ C₂ C γ hH₁ hH₂ hω x₀ uh vh k
    (fun r ↦ (hreg r).2.2.1) (fun r ↦ (hreg r).2.2.2.1)
    (fun r ↦ (hreg r).2.2.2.2.1) (fun r ↦ (hreg r).2.2.2.2.2) hdet
    (fun r ↦ by rw [probedRegressorMat_apply, ← hx_eq r])
    (fun r ↦ by rw [probedTDVec1_apply, ← hx_eq r])
    (fun r ↦ by rw [probedTDVec2_apply, ← hx_eq r])

variable (x₀ : ℕ → s → n → ℝ) (eu : ℕ → s → ℕ → Ω → m₁ → ℝ)
  (ev : ℕ → s → ℕ → Ω → m₂ → ℝ) (k : ℕ → s → ℕ)
  {X : ℕ → Matrix s (SymUpperIdx (Fin d)) ℝ} {Y₁ Y₂ : ℕ → s → ℝ}

private lemma qDataIter_eq_qBellmanIter_of_lt (hω : IsIndependentWhiteNoise μ ω) {i : ℕ}
    (heu_na : ∀ j < i, ∀ r, IsNoiseNonAnticipative ω (eu j r))
    (hev_na : ∀ j < i, ∀ r, IsNoiseNonAnticipative ω (ev j r))
    (heu_lp : ∀ j < i, ∀ r t l, MemLp (fun a ↦ eu j r t a l) 2 μ)
    (hev_lp : ∀ j < i, ∀ r t l, MemLp (fun a ↦ ev j r t a l) 2 μ)
    (hPE : ∀ j < i, IsUnit ((X j)ᵀ * X j).det)
    (hX : ∀ j < i, X j =
      probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) e)
    (hY₁ : ∀ j < i, Y₁ j =
      probedTDVec1 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C γ)
    (hY₂ : ∀ j < i, Y₂ j =
      probedTDVec2 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C) :
    qDataIter e X Y₁ Y₂ i = qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i := by
  induction i with
  | zero => rfl
  | succ m ih =>
    have hlt (j : ℕ) (hj : j < m) : j < m + 1 := Nat.lt_succ_of_lt hj
    have hm_lt : m < m + 1 := Nat.lt_succ_self m
    have ihm := ih (fun j hj ↦ heu_na j (hlt j hj)) (fun j hj ↦ hev_na j (hlt j hj))
      (fun j hj ↦ heu_lp j (hlt j hj)) (fun j hj ↦ hev_lp j (hlt j hj))
      (fun j hj ↦ hPE j (hlt j hj)) (fun j hj ↦ hX j (hlt j hj))
      (fun j hj ↦ hY₁ j (hlt j hj)) (fun j hj ↦ hY₂ j (hlt j hj))
    obtain ⟨hH₁, hH₂⟩ := isSymm_qBellmanIter A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) γ m
    rw [← ihm] at hH₁ hH₂; have hdet' := hPE m hm_lt; rw [hX m hm_lt] at hdet'
    rw [qDataIter_succ, hX m hm_lt, hY₁ m hm_lt, hY₂ m hm_lt,
      probingNoise_leastSquares_unbiased e A₁ A₂ B₁ C₁ C₂ C γ hH₁ hH₂ hω
        (x₀ m) (eu m) (ev m) (k m) (heu_na m hm_lt) (hev_na m hm_lt)
        (heu_lp m hm_lt) (hev_lp m hm_lt) hdet', ihm, qBellmanIter_succ]

/-- **Theorem 1 (`\label{Thm-PEimpact}`, multi-step unbiasedness of Algorithm 1)**:
under full-rank excitation `∀ j, IsUnit ((X j)ᵀ * X j).det` along online probed trajectories,
`qDataIter` equals the exact noise-free Bellman sequence `qBellmanIter` for all `i : ℕ`. -/
theorem qDataIter_eq_qBellmanIter (hω : IsIndependentWhiteNoise μ ω)
    (heu_na : ∀ j r, IsNoiseNonAnticipative ω (eu j r))
    (hev_na : ∀ j r, IsNoiseNonAnticipative ω (ev j r))
    (heu_lp : ∀ j r t l, MemLp (fun a ↦ eu j r t a l) 2 μ)
    (hev_lp : ∀ j r t l, MemLp (fun a ↦ ev j r t a l) 2 μ) (hPE : ∀ j, IsUnit ((X j)ᵀ * X j).det)
    (hX : ∀ j, X j =
      probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) e)
    (hY₁ : ∀ j, Y₁ j =
      probedTDVec1 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C γ)
    (hY₂ : ∀ j, Y₂ j =
      probedTDVec2 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C)
    (i : ℕ) : qDataIter e X Y₁ Y₂ i = qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i :=
  qDataIter_eq_qBellmanIter_of_lt e A₁ A₂ B₁ C₁ C₂ C γ x₀ eu ev k hω
    (fun j _ ↦ heu_na j) (fun j _ ↦ hev_na j) (fun j _ ↦ heu_lp j) (fun j _ ↦ hev_lp j)
    (fun j _ ↦ hPE j) (fun j _ ↦ hX j) (fun j _ ↦ hY₁ j) (fun j _ ↦ hY₂ j)
end LeastSquaresUnbiasedness
end Theorem1ProbingUnbiasedness

/-! ### Sections 3 & 4: Algorithm Equivalence (`L811-812`) and Theorem 2 -/

section EquivalenceAndConvergence
variable {Ω n m₁ m₂ p s : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
  [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p] [Fintype s]
  (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
  (C : Matrix p n ℝ) (γ : ℝ)

omit [MeasurableSpace Ω] [Fintype s] in
private lemma qLearning_tendsto_transfer {P₁s : Matrix n n ℝ} {K₁s : Matrix m₂ n ℝ}
    {P₂s : Matrix n n ℝ} {K₂s : Matrix m₁ n ℝ}
    (hP₁ : Tendsto (fun i ↦ viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) atTop (𝓝 P₁s))
    (hP₂ : Tendsto (fun i ↦ viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) atTop (𝓝 P₂s))
    (hK₁_vi : Tendsto (fun i ↦ viGain1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) atTop (𝓝 K₁s))
    (hK₂_vi : Tendsto (fun i ↦ viGain2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) atTop (𝓝 K₂s)) :
    let Q := Cᵀ * C; let H := fun i ↦ qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)
    let K₁ := fun i ↦ qGain1 (H i).1 (H i).2; let K₂ := fun i ↦ qGain2 (H i).1 (H i).2
    (Tendsto (fun i ↦ (H i).1) atTop (𝓝 (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁s)) ∧
      Tendsto (fun i ↦ (H i).2) atTop (𝓝 (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂s))) ∧
      (Tendsto K₁ atTop (𝓝 K₁s) ∧ Tendsto K₂ atTop (𝓝 K₂s)) ∧
      ∀ x : n → ℝ, Tendsto (fun i ↦ K₂ i *ᵥ x) atTop (𝓝 (K₂s *ᵥ x)) ∧
        Tendsto (fun i ↦ K₁ i *ᵥ x) atTop (𝓝 (K₁s *ᵥ x)) := by
  intro Q H K₁ K₂
  have hH_eq (i : ℕ) := qBellmanIter_eq_viMat_and_qMat A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) γ i
  have hH1_tend : Tendsto (fun i ↦ (H i).1) atTop (𝓝 (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁s)) :=
    (tendsto_matrix_add
      (tendsto_matrix_add tendsto_const_nhds (tendsto_transpose_mul_mul (qDynCol1 A₁ B₁ C₁) hP₁))
      (tendsto_transpose_mul_mul (qDynCol2 A₂ C₂) hP₁)).congr
      fun i ↦ (congrArg Prod.fst (hH_eq i).1).symm
  have hH2_tend : Tendsto (fun i ↦ (H i).2) atTop (𝓝 (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂s)) :=
    (tendsto_matrix_add
      (tendsto_matrix_add tendsto_const_nhds (tendsto_transpose_mul_mul (qDynCol1 A₁ B₁ C₁) hP₂))
      (tendsto_transpose_mul_mul (qDynCol2 A₂ C₂) hP₂)).congr
      fun i ↦ (congrArg Prod.snd (hH_eq i).1).symm
  have hK₁_tend : Tendsto K₁ atTop (𝓝 K₁s) := hK₁_vi.congr fun i ↦ (hH_eq i).2.1.1.symm
  have hK₂_tend : Tendsto K₂ atTop (𝓝 K₂s) := hK₂_vi.congr fun i ↦ (hH_eq i).2.1.2.symm
  exact ⟨⟨hH1_tend, hH2_tend⟩, ⟨hK₁_tend, hK₂_tend⟩,
    fun x ↦ ⟨tendsto_mulVec_const hK₂_tend x, tendsto_mulVec_const hK₁_tend x⟩⟩

omit [MeasurableSpace Ω] [Fintype s] in
/-- **Theorem 2 (`\label{Thmconverge}`, pure stochastic LQR `[IsEmpty m₂]`, Bellman Q-learning
form)**: under `0 < γ`, exact observability, and existence of an admissible control gain `K₂`,
`qBellmanIter`, `viMat1`, `viMat2`, `qGain1`, `qGain2`, and state-feedback actions converge
entrywise to a stabilizing coupled GARE solution (`P₁* = -P₂*`) solving Problem 1 under standard
Lean axioms. -/
theorem qLearning_converges_to_optimal_of_isEmpty_m2 [IsEmpty m₂]
    (hγ : 0 < γ) (hobs : Matrix.IsExactObservable A₁ A₂ C)
    (hadm : ∃ K₂ : Matrix m₁ n ℝ, Matrix.IsAdmissibleCtrl A₁ A₂ B₁ K₂) :
    let Q := Cᵀ * C; let H := fun i ↦ qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)
    let K₁ := fun i ↦ qGain1 (H i).1 (H i).2; let K₂ := fun i ↦ qGain2 (H i).1 (H i).2
    (∀ i : ℕ, Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
      (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i)) ∧
      ∃ P₁s : Matrix n n ℝ, ∃ K₁s : Matrix m₂ n ℝ, ∃ P₂s : Matrix n n ℝ, ∃ K₂s : Matrix m₁ n ℝ,
        P₁s = -P₂s ∧
        Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s ∧
        IsStochasticH2HInftySolution A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s ∧
        (Tendsto (fun i ↦ (H i).1) atTop (𝓝 (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁s)) ∧
          Tendsto (fun i ↦ (H i).2) atTop (𝓝 (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂s))) ∧
        (Tendsto (fun i ↦ viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i) atTop (𝓝 P₁s) ∧
          Tendsto (fun i ↦ viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i) atTop (𝓝 P₂s)) ∧
        (Tendsto K₁ atTop (𝓝 K₁s) ∧ Tendsto K₂ atTop (𝓝 K₂s)) ∧
        ∀ x : n → ℝ, Tendsto (fun i ↦ K₂ i *ᵥ x) atTop (𝓝 (K₂s *ᵥ x)) ∧
          Tendsto (fun i ↦ K₁ i *ᵥ x) atTop (𝓝 (K₁s *ᵥ x)) := by
  intro Q H K₁ K₂
  obtain ⟨hwd, P₁s, K₁s, P₂s, K₂s, hneg, hstab, hP₁, hP₂, hK₁_vi, hK₂_vi⟩ :=
    PaperLib.Matrix.stochH2HInftyIter_tendsto_of_isEmpty_m2 A₁ A₂ B₁ C₁ C₂ C γ hobs hadm
  have hsol :=
    (isStochasticH2HInftySolution_of_isStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C hγ hstab).1
  obtain ⟨hH, hK, hact⟩ :=
    qLearning_tendsto_transfer A₁ A₂ B₁ C₁ C₂ C γ hP₁ hP₂ hK₁_vi hK₂_vi
  exact ⟨hwd, P₁s, K₁s, P₂s, K₂s, hneg, hstab, hsol, hH, ⟨hP₁, hP₂⟩, hK, hact⟩

omit [MeasurableSpace Ω] [Fintype s] in
/-- **Theorem 2 (`\label{Thmconverge}`, general `m₂` convergent-iterate Bellman Q-learning form)**:
if `0 < γ`, `(A₁, A₂; C)` is exactly observable, and the zero-initialized Value Iteration matrices
`(viMat1, viMat2)` converge entrywise to a well-defined pair `(P₁*, P₂*)` whose limiting control
gain `K₂*` is admissible and whose coupled closed loop is ASMS, then `qBellmanIter`, `qGain1`,
`qGain2`, and state-feedback actions converge entrywise to `(P₁*, K₁*, P₂*, K₂*)` solving
Problem 1 under standard Lean axioms. -/
theorem qLearning_converges_to_optimal_of_tendsto
    (hγ : 0 < γ) (hobs : Matrix.IsExactObservable A₁ A₂ C)
    {P₁s P₂s : Matrix n n ℝ}
    (hP₁ : Tendsto (fun i ↦ viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) atTop (𝓝 P₁s))
    (hP₂ : Tendsto (fun i ↦ viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) atTop (𝓝 P₂s))
    (hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁s P₂s)
    (hadm : Matrix.IsAdmissibleCtrl A₁ A₂ B₁ (Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s))
    (hcl : Matrix.IsASMS
      (A₁ + B₁ * Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s +
        C₁ * Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s)
      (A₂ + C₂ * Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s)) :
    let Q := Cᵀ * C; let H := fun i ↦ qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)
    let K₁ := fun i ↦ qGain1 (H i).1 (H i).2; let K₂ := fun i ↦ qGain2 (H i).1 (H i).2
    let K₁s := Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    let K₂s := Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s ∧
      IsStochasticH2HInftySolution A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s ∧
      (Tendsto (fun i ↦ (H i).1) atTop (𝓝 (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁s)) ∧
        Tendsto (fun i ↦ (H i).2) atTop (𝓝 (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂s))) ∧
      (Tendsto K₁ atTop (𝓝 K₁s) ∧ Tendsto K₂ atTop (𝓝 K₂s)) ∧
      ∀ x : n → ℝ, Tendsto (fun i ↦ K₂ i *ᵥ x) atTop (𝓝 (K₂s *ᵥ x)) ∧
        Tendsto (fun i ↦ K₁ i *ᵥ x) atTop (𝓝 (K₁s *ᵥ x)) := by
  intro Q H K₁ K₂ K₁s K₂s
  obtain ⟨hK₁_vi, hK₂_vi, hstab⟩ :=
    PaperLib.Matrix.isStabilizingCoupledGARE_of_tendsto_stochH2HInftyIter
      A₁ A₂ B₁ C₁ C₂ C γ hobs hP₁ hP₂ hwd hadm hcl
  have hsol :=
    (isStochasticH2HInftySolution_of_isStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C hγ hstab).1
  obtain ⟨hH, hK, hact⟩ :=
    qLearning_tendsto_transfer A₁ A₂ B₁ C₁ C₂ C γ hP₁ hP₂ hK₁_vi hK₂_vi
  exact ⟨hstab, hsol, hH, hK, hact⟩

variable {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
  (x₀ : ℕ → s → n → ℝ) (eu : ℕ → s → ℕ → Ω → m₁ → ℝ)
  (ev : ℕ → s → ℕ → Ω → m₂ → ℝ) (k : ℕ → s → ℕ)
  {X : ℕ → Matrix s (SymUpperIdx (Fin d)) ℝ} {Y₁ Y₂ : ℕ → s → ℝ}

/-- **Equivalence of Algorithm 1 and Algorithm 2 (`L811-812`)**: under sufficient excitation,
`qDataIter` produces the exact same value matrices `(viMat1 ... i, viMat2 ... i)` and feedback
gains `(viGain1 ... i, viGain2 ... i)` as Value Iteration (Algorithm 2). -/
theorem qLearning_dataIter_eq_viIter (hω : IsIndependentWhiteNoise μ ω)
    (heu_na : ∀ j r, IsNoiseNonAnticipative ω (eu j r))
    (hev_na : ∀ j r, IsNoiseNonAnticipative ω (ev j r))
    (heu_lp : ∀ j r t l, MemLp (fun a ↦ eu j r t a l) 2 μ)
    (hev_lp : ∀ j r t l, MemLp (fun a ↦ ev j r t a l) 2 μ) (hPE : ∀ j, IsUnit ((X j)ᵀ * X j).det)
    (hX : ∀ j, X j =
      probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) e)
    (hY₁ : ∀ j, Y₁ j =
      probedTDVec1 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C γ)
    (hY₂ : ∀ j, Y₂ j =
      probedTDVec2 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C)
    (i : ℕ) :
    let H := qDataIter e X Y₁ Y₂ i; let H_next := qDataIter e X Y₁ Y₂ (i + 1); let Q := Cᵀ * C
    H_next = (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i),
              qMat2 A₁ A₂ B₁ C₁ C₂ Q (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i)) ∧
      qEvalMat H.1 (qGain1 H.1 H.2) (qGain2 H.1 H.2) = viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i ∧
      qEvalMat H.2 (qGain1 H.1 H.2) (qGain2 H.1 H.2) = viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i ∧
      qGain1 H_next.1 H_next.2 = viGain1 A₁ A₂ B₁ C₁ C₂ Q γ i ∧
      qGain2 H_next.1 H_next.2 = viGain2 A₁ A₂ B₁ C₁ C₂ Q γ i := by
  intro H H_next Q
  have h0 := qDataIter_eq_qBellmanIter e A₁ A₂ B₁ C₁ C₂ C γ x₀ eu ev k hω
    heu_na hev_na heu_lp hev_lp hPE hX hY₁ hY₂ i
  have h1 := qDataIter_eq_qBellmanIter e A₁ A₂ B₁ C₁ C₂ C γ x₀ eu ev k hω
    heu_na hev_na heu_lp hev_lp hPE hX hY₁ hY₂ (i + 1)
  have hev := qEvalMat_qBellmanIter_eq_viMat A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) γ i
  obtain ⟨hqm, ⟨hg1, hg2⟩, _, _⟩ :=
    qBellmanIter_eq_viMat_and_qMat A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) γ i
  dsimp only [H, H_next, Q]; rw [h0, h1]; exact ⟨hqm, hev.1, hev.2, hg1, hg2⟩

/-- **Theorem 2 (`\label{Thmconverge}`, pure stochastic LQR `[IsEmpty m₂]`, online data-driven
Algorithm 1 form)**: under `0 < γ`, exact observability, admissibility, and sufficient excitation
along online probed trajectories, `qDataIter` and its induced value matrices, gains, and
state-feedback actions converge to a stabilizing coupled GARE solution (`P₁* = -P₂*`) solving
Problem 1 under standard Lean axioms. -/
theorem qDataIter_converges_to_optimal_of_isEmpty_m2 [IsEmpty m₂]
    (hγ : 0 < γ) (hobs : Matrix.IsExactObservable A₁ A₂ C)
    (hadm : ∃ K₂ : Matrix m₁ n ℝ, Matrix.IsAdmissibleCtrl A₁ A₂ B₁ K₂)
    (hω : IsIndependentWhiteNoise μ ω)
    (heu_na : ∀ j r, IsNoiseNonAnticipative ω (eu j r))
    (hev_na : ∀ j r, IsNoiseNonAnticipative ω (ev j r))
    (heu_lp : ∀ j r t l, MemLp (fun a ↦ eu j r t a l) 2 μ)
    (hev_lp : ∀ j r t l, MemLp (fun a ↦ ev j r t a l) 2 μ) (hPE : ∀ j, IsUnit ((X j)ᵀ * X j).det)
    (hX : ∀ j, X j =
      probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) e)
    (hY₁ : ∀ j, Y₁ j =
      probedTDVec1 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C γ)
    (hY₂ : ∀ j, Y₂ j =
      probedTDVec2 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C) :
    let Q := Cᵀ * C; let H_curr := fun i ↦ qDataIter e X Y₁ Y₂ i
    let H_next := fun i ↦ qDataIter e X Y₁ Y₂ (i + 1)
    let P₁ := fun i ↦ qEvalMat (H_curr i).1
      (qGain1 (H_curr i).1 (H_curr i).2) (qGain2 (H_curr i).1 (H_curr i).2)
    let P₂ := fun i ↦ qEvalMat (H_curr i).2
      (qGain1 (H_curr i).1 (H_curr i).2) (qGain2 (H_curr i).1 (H_curr i).2)
    let K₁ := fun i ↦ qGain1 (H_next i).1 (H_next i).2
    let K₂ := fun i ↦ qGain2 (H_next i).1 (H_next i).2
    ∃ P₁s : Matrix n n ℝ, ∃ K₁s : Matrix m₂ n ℝ, ∃ P₂s : Matrix n n ℝ, ∃ K₂s : Matrix m₁ n ℝ,
      P₁s = -P₂s ∧
      Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s ∧
      IsStochasticH2HInftySolution A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s ∧
      (Tendsto (fun i ↦ (H_next i).1) atTop (𝓝 (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁s)) ∧
        Tendsto (fun i ↦ (H_next i).2) atTop (𝓝 (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂s))) ∧
      (Tendsto P₁ atTop (𝓝 P₁s) ∧ Tendsto P₂ atTop (𝓝 P₂s)) ∧
      (Tendsto K₁ atTop (𝓝 K₁s) ∧ Tendsto K₂ atTop (𝓝 K₂s)) ∧
      ∀ x : n → ℝ, Tendsto (fun i ↦ K₂ i *ᵥ x) atTop (𝓝 (K₂s *ᵥ x)) ∧
        Tendsto (fun i ↦ K₁ i *ᵥ x) atTop (𝓝 (K₁s *ᵥ x)) := by
  intro Q H_curr H_next P₁ P₂ K₁ K₂
  have h_eq := qDataIter_eq_qBellmanIter e A₁ A₂ B₁ C₁ C₂ C γ x₀ eu ev k hω
    heu_na hev_na heu_lp hev_lp hPE hX hY₁ hY₂
  have hev (i : ℕ) := qEvalMat_qBellmanIter_eq_viMat A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) γ i
  obtain ⟨_, P₁s, K₁s, P₂s, K₂s, hneg, hstab, hsol, ⟨hH1, hH2⟩, ⟨hP₁_vi, hP₂_vi⟩,
    ⟨hK₁_b, hK₂_b⟩, hact⟩ := qLearning_converges_to_optimal_of_isEmpty_m2 A₁ A₂ B₁ C₁ C₂ C γ
      hγ hobs hadm
  refine ⟨P₁s, K₁s, P₂s, K₂s, hneg, hstab, hsol, ?_, ?_, ?_, ?_⟩
  · exact ⟨hH1.congr fun i ↦ congrArg Prod.fst (h_eq (i + 1)).symm,
      hH2.congr fun i ↦ congrArg Prod.snd (h_eq (i + 1)).symm⟩
  · exact ⟨hP₁_vi.congr fun i ↦ by dsimp only [P₁, H_curr]; rw [h_eq i]; exact (hev i).1.symm,
      hP₂_vi.congr fun i ↦ by dsimp only [P₂, H_curr]; rw [h_eq i]; exact (hev i).2.symm⟩
  · exact ⟨hK₁_b.congr fun i ↦ by dsimp only [K₁, H_next]; rw [h_eq (i + 1)],
      hK₂_b.congr fun i ↦ by dsimp only [K₂, H_next]; rw [h_eq (i + 1)]⟩
  · exact fun x ↦ ⟨(hact x).1.congr fun i ↦ by dsimp only [K₂, H_next]; rw [h_eq (i + 1)],
      (hact x).2.congr fun i ↦ by dsimp only [K₁, H_next]; rw [h_eq (i + 1)]⟩

/-- **Theorem 2 (`\label{Thmconverge}`, general `m₂` convergent-iterate online data-driven
Algorithm 1 form)**: under `0 < γ`, exact observability, sufficient excitation along online probed
trajectories, and entrywise convergence of the induced value matrices `(viMat1, viMat2)` to a
well-defined limit pair `(P₁*, P₂*)` whose limiting control gain `K₂*` is admissible and whose
coupled closed loop is ASMS, `qDataIter` and its induced Q-matrices, value matrices, gains, and
state-feedback actions converge to `(P₁*, K₁*, P₂*, K₂*)` solving Problem 1 under standard Lean
axioms. -/
theorem qDataIter_converges_to_optimal_of_tendsto
    (hγ : 0 < γ) (hobs : Matrix.IsExactObservable A₁ A₂ C)
    {P₁s P₂s : Matrix n n ℝ}
    (hP₁ : Tendsto (fun i ↦ viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) atTop (𝓝 P₁s))
    (hP₂ : Tendsto (fun i ↦ viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) atTop (𝓝 P₂s))
    (hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁s P₂s)
    (hadm : Matrix.IsAdmissibleCtrl A₁ A₂ B₁ (Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s))
    (hcl : Matrix.IsASMS
      (A₁ + B₁ * Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s +
        C₁ * Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s)
      (A₂ + C₂ * Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s))
    (hω : IsIndependentWhiteNoise μ ω)
    (heu_na : ∀ j r, IsNoiseNonAnticipative ω (eu j r))
    (hev_na : ∀ j r, IsNoiseNonAnticipative ω (ev j r))
    (heu_lp : ∀ j r t l, MemLp (fun a ↦ eu j r t a l) 2 μ)
    (hev_lp : ∀ j r t l, MemLp (fun a ↦ ev j r t a l) 2 μ) (hPE : ∀ j, IsUnit ((X j)ᵀ * X j).det)
    (hX : ∀ j, X j =
      probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) e)
    (hY₁ : ∀ j, Y₁ j =
      probedTDVec1 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C γ)
    (hY₂ : ∀ j, Y₂ j =
      probedTDVec2 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C) :
    let Q := Cᵀ * C; let H_curr := fun i ↦ qDataIter e X Y₁ Y₂ i
    let H_next := fun i ↦ qDataIter e X Y₁ Y₂ (i + 1)
    let P₁ := fun i ↦ qEvalMat (H_curr i).1
      (qGain1 (H_curr i).1 (H_curr i).2) (qGain2 (H_curr i).1 (H_curr i).2)
    let P₂ := fun i ↦ qEvalMat (H_curr i).2
      (qGain1 (H_curr i).1 (H_curr i).2) (qGain2 (H_curr i).1 (H_curr i).2)
    let K₁ := fun i ↦ qGain1 (H_next i).1 (H_next i).2
    let K₂ := fun i ↦ qGain2 (H_next i).1 (H_next i).2
    let K₁s := Matrix.gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    let K₂s := Matrix.gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁s P₂s
    Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s ∧
      IsStochasticH2HInftySolution A₁ A₂ B₁ C₁ C₂ C γ K₁s K₂s ∧
      (Tendsto (fun i ↦ (H_next i).1) atTop (𝓝 (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ P₁s)) ∧
        Tendsto (fun i ↦ (H_next i).2) atTop (𝓝 (qMat2 A₁ A₂ B₁ C₁ C₂ Q P₂s))) ∧
      (Tendsto P₁ atTop (𝓝 P₁s) ∧ Tendsto P₂ atTop (𝓝 P₂s)) ∧
      (Tendsto K₁ atTop (𝓝 K₁s) ∧ Tendsto K₂ atTop (𝓝 K₂s)) ∧
      ∀ x : n → ℝ, Tendsto (fun i ↦ K₂ i *ᵥ x) atTop (𝓝 (K₂s *ᵥ x)) ∧
        Tendsto (fun i ↦ K₁ i *ᵥ x) atTop (𝓝 (K₁s *ᵥ x)) := by
  intro Q H_curr H_next P₁ P₂ K₁ K₂ K₁s K₂s
  have h_eq := qDataIter_eq_qBellmanIter e A₁ A₂ B₁ C₁ C₂ C γ x₀ eu ev k hω
    heu_na hev_na heu_lp hev_lp hPE hX hY₁ hY₂
  have hev (i : ℕ) := qEvalMat_qBellmanIter_eq_viMat A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul C) γ i
  obtain ⟨hstab, hsol, ⟨hH1, hH2⟩, ⟨hK₁_b, hK₂_b⟩, hact⟩ :=
    qLearning_converges_to_optimal_of_tendsto A₁ A₂ B₁ C₁ C₂ C γ hγ hobs hP₁ hP₂ hwd hadm hcl
  refine ⟨hstab, hsol, ?_, ?_, ?_, ?_⟩
  · exact ⟨hH1.congr fun i ↦ congrArg Prod.fst (h_eq (i + 1)).symm,
      hH2.congr fun i ↦ congrArg Prod.snd (h_eq (i + 1)).symm⟩
  · exact ⟨hP₁.congr fun i ↦ by dsimp only [P₁, H_curr]; rw [h_eq i]; exact (hev i).1.symm,
      hP₂.congr fun i ↦ by dsimp only [P₂, H_curr]; rw [h_eq i]; exact (hev i).2.symm⟩
  · exact ⟨hK₁_b.congr fun i ↦ by dsimp only [K₁, H_next]; rw [h_eq (i + 1)],
      hK₂_b.congr fun i ↦ by dsimp only [K₂, H_next]; rw [h_eq (i + 1)]⟩
  · exact fun x ↦ ⟨(hact x).1.congr fun i ↦ by dsimp only [K₂, H_next]; rw [h_eq (i + 1)],
      (hact x).2.congr fun i ↦ by dsimp only [K₁, H_next]; rw [h_eq (i + 1)]⟩
end EquivalenceAndConvergence

/-! ### Section 5: Repaired Theorem 3 & Stopping Criterion (`\label{Thmstable}`, Remark 4) -/

section Theorem3StoppingStability
variable {n m₁ m₂ p : Type*} [Fintype n] [DecidableEq n]
  [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
  (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)

omit [DecidableEq m₁] [DecidableEq m₂] in
/-- Closed-loop ASMS under gains `(K₁, K₂)` implies that `xs`, $u_k = K_2 x_k$, and
$v_k = K_1 x_k$ all belong to $l_\omega^2$ (`L862`, Remark 4 `L912-914`). -/
theorem isL2Process_feedback_of_isASMS {Ω : Type*} [MeasurableSpace Ω]
    {K₁ : Matrix m₂ n ℝ} {K₂ : Matrix m₁ n ℝ}
    (hasms : Matrix.IsASMS (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁))
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ) :
    let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁ K₂ x₀
    IsL2Process μ ω xs ∧ IsL2Process μ ω (fun k a ↦ K₂ *ᵥ xs k a) ∧
      IsL2Process μ ω (fun k a ↦ K₁ *ᵥ xs k a) := by
  intro xs; have := hω.1
  obtain ⟨Ω₀, _, μ₀, ω₀, hω₀⟩ := ProbabilityTheory.exists_isIndependentWhiteNoise.{0}
  have := hω₀.1
  obtain ⟨_, _, _, _, hxb⟩ := exists_l2_state_bound_of_isASMS.{_, 0, 0}
    (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) hasms
  have hres₀ := hxb μ₀ ω₀ hω₀ x₀ (0 : ℕ → Ω₀ → Empty → ℝ) (isL2Process_zero μ₀ ω₀)
  dsimp only at hres₀
  have heq₀ := Matrix.stochAutTrajectory_eq_stochStateTrajectory (m₁ := Empty) (m₂ := Empty)
    (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) 0 0 0 ω₀ x₀
  rw [← heq₀] at hres₀
  have hxs_summ : Summable (fun k : ℕ ↦ ∫ a, xs k a ⬝ᵥ xs k a ∂μ) := by
    refine hres₀.1.congr fun k ↦ ?_; dsimp only [xs]; rw [feedbackStateTraj_def]
    let y := Matrix.stochAutTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) ω x₀ k
    let y₀ := Matrix.stochAutTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) ω₀ x₀ k
    have hy : (∫ a, y a ⬝ᵥ y a ∂μ) = ∫ a, y a ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ y a) ∂μ :=
      congrArg (fun f : Ω → ℝ ↦ ∫ a, f a ∂μ)
        (funext fun a ↦ congrArg (y a ⬝ᵥ ·) (Matrix.one_mulVec (y a)).symm)
    have hy₀ : (∫ a, y₀ a ⬝ᵥ y₀ a ∂μ₀) = ∫ a, y₀ a ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ y₀ a) ∂μ₀ :=
      congrArg (fun f : Ω₀ → ℝ ↦ ∫ a, f a ∂μ₀)
        (funext fun a ↦ congrArg (y₀ a ⬝ᵥ ·) (Matrix.one_mulVec (y₀ a)).symm)
    have h1 := Matrix.integral_dotProduct_mulVec_stochAutTrajectory
      (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) hω x₀ 1 k
    have h2 := Matrix.integral_dotProduct_mulVec_stochAutTrajectory
      (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) hω₀ x₀ 1 k
    exact (hy₀.trans h2).trans (hy.trans h1).symm
  have hxs_eq : xs = Matrix.stochStateTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁)
      (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) 0 ω x₀ 0 0 := by
    dsimp only [xs]; rw [feedbackStateTraj_def]
    exact Matrix.stochAutTrajectory_eq_stochStateTrajectory _ _ 0 0 0 ω x₀
  have hxs_na : IsNoiseNonAnticipative ω xs := by
    rw [hxs_eq]; exact Matrix.isNoiseNonAnticipative_stochStateTrajectory _ _ 0 0 0 ω x₀
      (isNoiseNonAnticipative_const ω 0) (isNoiseNonAnticipative_const ω 0)
  have hxs_lp : ∀ k i, MemLp (fun a ↦ xs k a i) 2 μ := fun k i ↦
    (Matrix.memLp_stochStateTrajectory (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁)
      (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) 0 hω x₀ (u := 0) (v := 0)
      (isNoiseNonAnticipative_const ω 0) (isNoiseNonAnticipative_const ω 0)
      (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ MemLp.zero) k i).ae_eq
      (ae_of_all μ fun a ↦ (congrFun (congrFun (congrFun hxs_eq k) a) i).symm)
  exact ⟨⟨hxs_na, hxs_lp, hxs_summ⟩,
    ⟨isNoiseNonAnticipative_mulVec K₂ hxs_na,
      fun k i ↦ memLp_mulVec_coord K₂ (hxs_lp k) i, summable_linMap_traj K₂ hxs_lp hxs_summ⟩,
    ⟨isNoiseNonAnticipative_mulVec K₁ hxs_na,
      fun k i ↦ memLp_mulVec_coord K₁ (hxs_lp k) i, summable_linMap_traj K₁ hxs_lp hxs_summ⟩⟩

/-- **Repaired Theorem 3 (`\label{Thmstable}`, Remark 4, `L875-914`)**:
if `qStoppingCond` holds at step `i` and `(viMat2 ... i).PosDef`, then `P₂ := viMat2 ... i`
is a strict stochastic Lyapunov matrix, the closed-loop system under `(K₁^{(i+1)}, K₂^{(i+1)})`
is ASMS, and its closed-loop feedback trajectories belong to $l_\omega^2$. -/
theorem isASMS_of_qStoppingCond (C : Matrix p n ℝ) (γ : ℝ) (i : ℕ)
    (hstop : qStoppingCond C
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1 (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1)).1
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1)).2)
    (hP₂ : (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).PosDef) :
    let Q := Cᵀ * C; let H_next := qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)
    let K₁_next := qGain1 H_next.1 H_next.2; let K₂_next := qGain2 H_next.1 H_next.2
    let P₂ := viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i
    (P₂ - Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁_next K₂_next).PosDef ∧
      Matrix.IsASMS (A₁ + B₁ * K₂_next + C₁ * K₁_next) (A₂ + C₂ * K₁_next) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
        IsIndependentWhiteNoise μ ω → ∀ x₀ : n → ℝ,
          let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁_next K₂_next x₀
          IsL2Process μ ω xs ∧ IsL2Process μ ω (fun k a ↦ K₂_next *ᵥ xs k a) ∧
            IsL2Process μ ω (fun k a ↦ K₁_next *ᵥ xs k a) := by
  intro Q H_next K₁_next K₂_next P₂; have hQ : Q.IsSymm := isSymm_ctMul C
  have hev_curr := qEvalMat_qBellmanIter_eq_viMat A₁ A₂ B₁ C₁ C₂ hQ γ i
  obtain ⟨_, _, _, _, hP₂_step⟩ := qBellmanIter_eq_viMat_and_qMat A₁ A₂ B₁ C₁ C₂ hQ γ i
  have hP₂_symm : P₂.IsSymm := hP₂.isHermitian.isSymm
  have hdiff_symm : (P₂ - Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁_next K₂_next).IsSymm :=
    hP₂_symm.sub (Matrix.isSymm_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ hP₂_symm K₁_next K₂_next)
  have hlyap : (P₂ - Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁_next K₂_next).PosDef := by
    refine posDef_of_isSymm_of_forall_pos hdiff_symm fun x hx ↦ ?_
    have hs := hstop x hx; dsimp only [Q, H_next, K₁_next, K₂_next, P₂] at hev_curr hP₂_step ⊢
    rw [hev_curr.2, hP₂_step, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_add, dotProduct_transpose_mul_self C x,
      dotProduct_transpose_mul_self (qGain2 _ _) x] at hs
    rw [Matrix.sub_mulVec, dotProduct_sub]; linarith
  have hasms : Matrix.IsASMS (A₁ + B₁ * K₂_next + C₁ * K₁_next) (A₂ + C₂ * K₁_next) :=
    (Matrix.isASMS_iff_exists_posDef_lyapunov _ _).mpr ⟨P₂, hP₂, hlyap⟩
  exact ⟨hlyap, hasms, fun μ ω hω x₀ ↦
    isL2Process_feedback_of_isASMS A₁ A₂ B₁ C₁ C₂ hasms hω x₀⟩

/-- **Repaired Theorem 3 under `(Cᵀ * C).PosDef` and `1 ≤ i`**:
when $C^\top C > 0$ and $i \ge 1$, $P_2^{(i)} > 0$ holds automatically, so `qStoppingCond` alone
guarantees strict Lyapunov decrease, closed-loop ASMS, and $l_\omega^2$ feedback trajectories. -/
theorem isASMS_of_qStoppingCond_posDef_obs {C : Matrix p n ℝ} (hC : (Cᵀ * C).PosDef)
    (γ : ℝ) {i : ℕ} (hi : 1 ≤ i)
    (hstop : qStoppingCond C
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1 (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1)).1
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1)).2) :
    let Q := Cᵀ * C; let H_next := qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1)
    let K₁_next := qGain1 H_next.1 H_next.2; let K₂_next := qGain2 H_next.1 H_next.2
    let P₂ := viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i
    P₂.PosDef ∧
      (P₂ - Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁_next K₂_next).PosDef ∧
      Matrix.IsASMS (A₁ + B₁ * K₂_next + C₁ * K₁_next) (A₂ + C₂ * K₁_next) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
        IsIndependentWhiteNoise μ ω → ∀ x₀ : n → ℝ,
          let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁_next K₂_next x₀
          IsL2Process μ ω xs ∧ IsL2Process μ ω (fun k a ↦ K₂_next *ᵥ xs k a) ∧
            IsL2Process μ ω (fun k a ↦ K₁_next *ᵥ xs k a) := by
  have hP₂ := viMat2_posDef_of_posDef A₁ A₂ B₁ C₁ C₂ hC γ hi
  exact ⟨hP₂, isASMS_of_qStoppingCond A₁ A₂ B₁ C₁ C₂ C γ i hstop hP₂⟩

section DataIterStopping
variable {Ω s : Type*} [MeasurableSpace Ω] [Fintype s] {d : ℕ} (e : (n ⊕ m₁ ⊕ m₂) ≃ Fin d)
  {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (x₀ : ℕ → s → n → ℝ)
  (eu : ℕ → s → ℕ → Ω → m₁ → ℝ) (ev : ℕ → s → ℕ → Ω → m₂ → ℝ) (k : ℕ → s → ℕ)
  {X : ℕ → Matrix s (SymUpperIdx (Fin d)) ℝ} {Y₁ Y₂ : ℕ → s → ℝ}

/-- **Online data-driven stopping stability (`qDataIter` transfer of Repaired Theorem 3)**. -/
theorem isASMS_of_qStoppingCond_dataIter (C : Matrix p n ℝ) (γ : ℝ) (i : ℕ)
    (hω : IsIndependentWhiteNoise μ ω)
    (heu_na : ∀ j ≤ i, ∀ r, IsNoiseNonAnticipative ω (eu j r))
    (hev_na : ∀ j ≤ i, ∀ r, IsNoiseNonAnticipative ω (ev j r))
    (heu_lp : ∀ j ≤ i, ∀ r t l, MemLp (fun a ↦ eu j r t a l) 2 μ)
    (hev_lp : ∀ j ≤ i, ∀ r t l, MemLp (fun a ↦ ev j r t a l) 2 μ)
    (hPE : ∀ j ≤ i, IsUnit ((X j)ᵀ * X j).det)
    (hX : ∀ j ≤ i, X j =
      probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) e)
    (hY₁ : ∀ j ≤ i, Y₁ j =
      probedTDVec1 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C γ)
    (hY₂ : ∀ j ≤ i, Y₂ j =
      probedTDVec2 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C)
    (hstop : qStoppingCond C (qDataIter e X Y₁ Y₂ i).1 (qDataIter e X Y₁ Y₂ i).2
      (qDataIter e X Y₁ Y₂ (i + 1)).1 (qDataIter e X Y₁ Y₂ (i + 1)).2)
    (hP₂ : (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).PosDef) :
    let H_next := qDataIter e X Y₁ Y₂ (i + 1)
    let K₁_next := qGain1 H_next.1 H_next.2; let K₂_next := qGain2 H_next.1 H_next.2
    Matrix.IsASMS (A₁ + B₁ * K₂_next + C₁ * K₁_next) (A₂ + C₂ * K₁_next) ∧
      ∀ x₀' : n → ℝ, let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁_next K₂_next x₀'
        IsL2Process μ ω xs ∧ IsL2Process μ ω (fun t a ↦ K₂_next *ᵥ xs t a) ∧
          IsL2Process μ ω (fun t a ↦ K₁_next *ᵥ xs t a) := by
  intro H_next K₁_next K₂_next
  have hle_lt {j : ℕ} (hj : j < i) : j ≤ i := Nat.le_of_lt hj
  have hle_succ {j : ℕ} (hj : j < i + 1) : j ≤ i := Nat.lt_succ_iff.mp hj
  have h0 := qDataIter_eq_qBellmanIter_of_lt e A₁ A₂ B₁ C₁ C₂ C γ x₀ eu ev k hω
    (fun j hj ↦ heu_na j (hle_lt hj)) (fun j hj ↦ hev_na j (hle_lt hj))
    (fun j hj ↦ heu_lp j (hle_lt hj)) (fun j hj ↦ hev_lp j (hle_lt hj))
    (fun j hj ↦ hPE j (hle_lt hj)) (fun j hj ↦ hX j (hle_lt hj))
    (fun j hj ↦ hY₁ j (hle_lt hj)) (fun j hj ↦ hY₂ j (hle_lt hj))
  have h1 := qDataIter_eq_qBellmanIter_of_lt e A₁ A₂ B₁ C₁ C₂ C γ x₀ eu ev k hω
    (fun j hj ↦ heu_na j (hle_succ hj)) (fun j hj ↦ hev_na j (hle_succ hj))
    (fun j hj ↦ heu_lp j (hle_succ hj)) (fun j hj ↦ hev_lp j (hle_succ hj))
    (fun j hj ↦ hPE j (hle_succ hj)) (fun j hj ↦ hX j (hle_succ hj))
    (fun j hj ↦ hY₁ j (hle_succ hj)) (fun j hj ↦ hY₂ j (hle_succ hj))
  rw [h0, h1] at hstop
  obtain ⟨_, hasms, hl2⟩ := isASMS_of_qStoppingCond A₁ A₂ B₁ C₁ C₂ C γ i hstop hP₂
  dsimp only [H_next, K₁_next, K₂_next]; refine ⟨?_, fun x₀' ↦ ?_⟩
  · rw [h1]; exact hasms
  · rw [h1]; exact hl2 μ ω hω x₀'

/-- **Online data-driven stopping stability under `(Cᵀ * C).PosDef` and `1 ≤ i`**. -/
theorem isASMS_of_qStoppingCond_dataIter_posDef_obs {C : Matrix p n ℝ} (hC : (Cᵀ * C).PosDef)
    (γ : ℝ) {i : ℕ} (hi : 1 ≤ i) (hω : IsIndependentWhiteNoise μ ω)
    (heu_na : ∀ j ≤ i, ∀ r, IsNoiseNonAnticipative ω (eu j r))
    (hev_na : ∀ j ≤ i, ∀ r, IsNoiseNonAnticipative ω (ev j r))
    (heu_lp : ∀ j ≤ i, ∀ r t l, MemLp (fun a ↦ eu j r t a l) 2 μ)
    (hev_lp : ∀ j ≤ i, ∀ r t l, MemLp (fun a ↦ ev j r t a l) 2 μ)
    (hPE : ∀ j ≤ i, IsUnit ((X j)ᵀ * X j).det)
    (hX : ∀ j ≤ i, X j =
      probedRegressorMat A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) e)
    (hY₁ : ∀ j ≤ i, Y₁ j =
      probedTDVec1 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C γ)
    (hY₂ : ∀ j ≤ i, Y₂ j =
      probedTDVec2 A₁ A₂ B₁ C₁ C₂ μ ω (qDataIter e X Y₁ Y₂ j) (x₀ j) (eu j) (ev j) (k j) C)
    (hstop : qStoppingCond C (qDataIter e X Y₁ Y₂ i).1 (qDataIter e X Y₁ Y₂ i).2
      (qDataIter e X Y₁ Y₂ (i + 1)).1 (qDataIter e X Y₁ Y₂ (i + 1)).2) :
    let H_next := qDataIter e X Y₁ Y₂ (i + 1)
    let K₁_next := qGain1 H_next.1 H_next.2; let K₂_next := qGain2 H_next.1 H_next.2
    Matrix.IsASMS (A₁ + B₁ * K₂_next + C₁ * K₁_next) (A₂ + C₂ * K₁_next) ∧
      ∀ x₀' : n → ℝ, let xs := feedbackStateTraj A₁ A₂ B₁ C₁ C₂ ω K₁_next K₂_next x₀'
        IsL2Process μ ω xs ∧ IsL2Process μ ω (fun t a ↦ K₂_next *ᵥ xs t a) ∧
          IsL2Process μ ω (fun t a ↦ K₁_next *ᵥ xs t a) :=
  isASMS_of_qStoppingCond_dataIter A₁ A₂ B₁ C₁ C₂ e x₀ eu ev k C γ i hω heu_na hev_na heu_lp hev_lp
    hPE hX hY₁ hY₂ hstop (viMat2_posDef_of_posDef A₁ A₂ B₁ C₁ C₂ hC γ hi)
end DataIterStopping
end Theorem3StoppingStability
end Papers.arxiv_2311_14992
