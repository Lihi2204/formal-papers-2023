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
public import PaperLib.Optimization.Control.StochasticH2HInfty.Sharpness

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Counterexample Witnesses for Source Discrepancies in `arXiv:2311.14992v1`

Constructs concrete stochastic discrete-time linear time-invariant (SDLTI) counterexamples under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) satisfying the paper's standing
exact-observability and admissibility assumptions for the five mathematical discrepancies recorded
in `README.md#formalization-notes`:

1. **Unconstrained auxiliary comparison in `\label{Lemfai>Vi}`**:
   `Papers.arxiv_2311_14992.erratum1_lemfai_unconstrained_counterexample` exhibits a scalar
   exact-observable, $H_\infty$-feasible SDLTI system where unconstrained policies violate both
   $\Psi_1^{(1)}(e_0) \ge V_1^{(1)}(e_0)$ and $\Psi_2^{(2)}(e_0) \ge V_2^{(2)}(e_0)$.
2. **Non-monotonicity of $V_2^{(i)}$ in `\label{LemV1V2dandiao}`**:
   `Papers.arxiv_2311_14992.erratum2_lemv1v2_not_monotone_counterexample` exhibits a $2 \times 2$
   exact-observable, $H_\infty$-feasible SDLTI system where $P_2^{(i+1)} - P_2^{(i)} \not\ge 0$ and
   $V_2^{(i+1)}(x) < V_2^{(i)}(x)$ for a nonzero state $x \in \mathbb{R}^2$.
3. **Unboundedness of $V_2^{(i)}$ without strict $H_\infty$ feasibility in `\label{LemV2youjie}`**:
   `Papers.arxiv_2311_14992.erratum3_lemv2youjie_unbounded_without_feasibility` exhibits a scalar
   exact-observable, open-loop ASMS SDLTI system at $\gamma = 2 = \|\mathcal{L}\|$ where every
   coupled GARE iterate is well-defined and
   $P_2^{(i)} = \frac{2 i^3 + 9 i^2 + 13 i}{6 (i + 1)^2} \ge \frac{i}{3} \to \infty$.
4. **Printed stopping inequality `\eqref{stable-stopping}` and positive-definiteness gap in
   `\label{Thmstable}`**: `Papers.arxiv_2311_14992.not_qStoppingCondPrinted_of_qBellmanIter` and
   `Papers.arxiv_2311_14992.erratum4_stopping_printed_and_posdef_counterexample`.
5. **Non-existence of stabilizing coupled GAREs under single-player $H_\infty$ feasibility in
   `\label{LemV2youjie}` / `\label{Thmconverge}`**:
   `Papers.arxiv_2311_14992.erratum5_singlePlayer_feasible_no_coupled_gare` exhibits a
   $1 \times 1$ exactly observable SDLTI system with admissible $H_\infty$-attenuating control
   $K_2$ ($\|\mathcal{L}_{K_2}\| < \gamma$) that admits no stabilizing coupled GARE solution.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2311_14992

private abbrev mat1 (s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := s • 1
private lemma fin1_eq (i : Fin 1) : i = 0 := Fin.eq_zero i
private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | ⟨_ | _, _⟩, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
private lemma toRows1_zero {m₁ m₂ n : Type*} : Matrix.toRows₁ (0 : Matrix (m₂ ⊕ m₁) n ℝ) = 0 := rfl
private lemma toRows2_zero {m₁ m₂ n : Type*} : Matrix.toRows₂ (0 : Matrix (m₂ ⊕ m₁) n ℝ) = 0 := rfl

private lemma posSemidef_quad_nonneg' {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x
private lemma posDef_quad_pos' {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (P *ᵥ x) := by
  simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx
private lemma dotProduct_transpose_mul_self' {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (x : s → ℝ) : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
private lemma isSymm_ctMul' {n p : Type*} [Fintype p] (C : Matrix p n ℝ) : (Cᵀ * C).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma isASMS_of_mul_self_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℝ} (hN : N * N = 0) : Matrix.IsASMS N 0 := by
  rw [Matrix.isASMS_def]; intro x₀
  have hstep2 : (Matrix.stochLyapunovMap N 0)^[2] (1 : Matrix n n ℝ) = 0 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      Matrix.stochLyapunovMap_def, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, Matrix.mul_one]
    rw [Matrix.mul_assoc Nᵀ (Nᵀ * N) N, Matrix.mul_assoc Nᵀ N N, hN,
      Matrix.mul_zero, Matrix.mul_zero]
  have hev : ∀ k ≥ 2, x₀ ⬝ᵥ ((Matrix.stochLyapunovMap N 0)^[k] 1 *ᵥ x₀) = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm : (Matrix.stochLyapunovMap N 0)^[m + 2] (1 : Matrix n n ℝ) = 0 := by
      rw [Function.iterate_add_apply, hstep2]; clear hk
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, Matrix.stochLyapunovMap_zero]
    rw [hm, Matrix.zero_mulVec, dotProduct_zero]
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun k hk ↦ (hev k hk).symm⟩)

private lemma perturbationNormLt_of_zero_dist {n m₁ m₂ p : Type*} [Fintype n] [Fintype m₁]
    [Fintype m₂] [Fintype p] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C : Matrix p n ℝ)
    (K₂ : Matrix m₁ n ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Matrix.PerturbationNormLt A₁ A₂ B₁ (0 : Matrix n m₂ ℝ) 0 C K₂ γ := by
  rw [Matrix.perturbationNormLt_def]
  refine ⟨0, ⟨le_rfl, hγ⟩, fun {Ω} _ μ ω _ v _ ↦ ?_⟩
  have hx_zero : ∀ k a,
      Matrix.closedLoopDistTraj A₁ A₂ B₁ (0 : Matrix n m₂ ℝ) 0 ω K₂ 0 v k a = 0 := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro a; simp [Matrix.closedLoopDistTraj_succ, ih a]
  exact ⟨by simp [hx_zero], by rw [Matrix.perturbationOutEnergySq_def]; simp [hx_zero]⟩

private lemma scalar_coupled_gare_step {a b c q γ p₁ p₂ : ℝ}
    (hd₁ : 0 < γ ^ 2 + c ^ 2 * p₁) (hd₂ : 0 < 1 + b ^ 2 * p₂)
    (hdet : (γ ^ 2 + c ^ 2 * p₁) * (1 + b ^ 2 * p₂) - b ^ 2 * c ^ 2 * p₁ * p₂ ≠ 0) :
    let d₁ := γ ^ 2 + c ^ 2 * p₁; let d₂ := 1 + b ^ 2 * p₂
    let det := d₁ * d₂ - b ^ 2 * c ^ 2 * p₁ * p₂
    let k₁ := -(c * p₁ * a) / det; let k₂ := -(γ ^ 2 * b * p₂ * a) / det
    let acl := a + b * k₂ + c * k₁
    Matrix.IsWellDefinedCoupledGARE (mat1 b) (mat1 c) 0 γ (mat1 p₁) (mat1 p₂) ∧
      Matrix.stochH2HInftyStep (mat1 a) 0 (mat1 b) (mat1 c) 0 (mat1 q) γ (mat1 p₁) (mat1 p₂) =
        (mat1 (acl ^ 2 * p₁ - q - k₂ ^ 2 + γ ^ 2 * k₁ ^ 2), mat1 (acl ^ 2 * p₂ + q + k₂ ^ 2)) := by
  intro d₁ d₂ det k₁ k₂ acl
  have hΔ₁_eq : Matrix.gareDelta1 (mat1 c) 0 γ (mat1 p₁) = mat1 d₁ := by
    ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl; simp [mat1, d₁]; ring
  have hΔ₂_eq : Matrix.gareDelta2 (mat1 b) (mat1 p₂) = mat1 d₂ := by
    ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl; simp [mat1, d₂]; ring
  let blk := Matrix.gareCoupledBlock (mat1 b) (mat1 c) 0 γ (mat1 p₁) (mat1 p₂)
  let blkInv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (mat1 (d₂ / det)) (mat1 (-(c * p₁ * b) / det))
      (mat1 (-(b * p₂ * c) / det)) (mat1 (d₁ / det))
  have hblk_mul : blk * blkInv = 1 := by
    dsimp only [blk, blkInv]
    rw [Matrix.gareCoupledBlock_def, hΔ₁_eq, hΔ₂_eq, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one]
    congr 1 <;>
    · ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl
      simp [mat1]; field_simp [det, d₁, d₂, hdet]; ring
  have hdet_unit : IsUnit blk.det :=
    IsUnit.of_mul_eq_one blkInv.det (by rw [← Matrix.det_mul, hblk_mul, Matrix.det_one])
  have hinv : blk⁻¹ = blkInv := Matrix.inv_eq_right_inv hblk_mul
  have hwd : Matrix.IsWellDefinedCoupledGARE (mat1 b) (mat1 c) 0 γ (mat1 p₁) (mat1 p₂) := by
    rw [Matrix.isWellDefinedCoupledGARE_def, hΔ₁_eq, hΔ₂_eq]
    exact ⟨Matrix.PosDef.one.smul hd₁, Matrix.PosDef.one.smul hd₂, hdet_unit⟩
  have hrhs : Matrix.gareCoupledRHS (mat1 a) 0 (mat1 b) (mat1 c) 0 (mat1 p₁) (mat1 p₂) =
      Matrix.fromRows (mat1 (c * p₁ * a)) (mat1 (b * p₂ * a)) := by
    rw [Matrix.gareCoupledRHS_def]
    ext (i | i) j <;> rcases fin1_eq i with rfl <;> rcases fin1_eq j with rfl <;> simp [mat1] <;>
      ring
  have hpair : Matrix.gareGainPair (mat1 a) 0 (mat1 b) (mat1 c) 0 γ (mat1 p₁) (mat1 p₂) =
      Matrix.fromRows (mat1 k₁) (mat1 k₂) := by
    rw [Matrix.gareGainPair_def]
    change -(blk⁻¹ * Matrix.gareCoupledRHS (mat1 a) 0 (mat1 b) (mat1 c) 0 (mat1 p₁) (mat1 p₂)) = _
    rw [hinv, hrhs]; dsimp only [blkInv]; rw [Matrix.fromBlocks_mul_fromRows]
    ext (i | i) j <;> rcases fin1_eq i with rfl <;> rcases fin1_eq j with rfl
    · simp [mat1, k₁]; field_simp [d₂, hdet]; ring
    · simp [mat1, k₂]; field_simp [d₁, hdet]; ring
  have hK₁ : Matrix.gareGain1 (mat1 a) 0 (mat1 b) (mat1 c) 0 γ (mat1 p₁) (mat1 p₂) = mat1 k₁ := by
    rw [Matrix.gareGain1_def, hpair, Matrix.toRows₁_fromRows]
  have hK₂ : Matrix.gareGain2 (mat1 a) 0 (mat1 b) (mat1 c) 0 γ (mat1 p₁) (mat1 p₂) = mat1 k₂ := by
    rw [Matrix.gareGain2_def, hpair, Matrix.toRows₂_fromRows]
  refine ⟨hwd, ?_⟩; rw [Matrix.stochH2HInftyStep_def]; dsimp only; rw [hK₁, hK₂]
  ext1 <;>
  · ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl
    simp [Matrix.stochClosedLoopOp_def, Matrix.mul_apply, mat1, acl]; ring

private lemma qBellmanIter_eval_eq_viMat {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ) (i : ℕ) :
    let Hi := qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ i
    qEvalMat Hi.1 (qGain1 Hi.1 Hi.2) (qGain2 Hi.1 Hi.2) = viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i ∧
      qEvalMat Hi.2 (qGain1 Hi.1 Hi.2) (qGain2 Hi.1 Hi.2) = viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i := by
  induction i with
  | zero => simp [qEvalMat_def]
  | succ i ih =>
    have hsymm := Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ γ i
    have hH_succ : qBellmanIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
        (qMat1 A₁ A₂ B₁ C₁ C₂ Q γ (viMat1 A₁ A₂ B₁ C₁ C₂ Q γ i),
         qMat2 A₁ A₂ B₁ C₁ C₂ Q (viMat2 A₁ A₂ B₁ C₁ C₂ Q γ i)) := by
      rw [qBellmanIter_succ, qBellmanStep_def]; dsimp only at ih ⊢; rw [ih.1, ih.2]
    dsimp only; rw [hH_succ]; dsimp only; simp only [viMat1_def, viMat2_def]
    rw [qGain1_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2,
      qGain2_qMat A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2,
      qEvalMat_qMat1, qEvalMat_qMat2, Matrix.stochH2HInftyIter_succ, Matrix.stochH2HInftyStep_def]
    exact ⟨rfl, rfl⟩

/-! ### 1. Counterexample to Unconstrained Auxiliary Comparison -/

/-- **Counterexample to unconstrained `\label{Lemfai>Vi}`**: on the scalar SDLTI system
$A_1 = 2, A_2 = 0, B_1 = 1, C_1 = 1, C_2 = 0, C = 1, \gamma = 3$ (satisfying $\gamma > 0$,
exact observability, admissibility under $K_2 = -2$, strict disturbance attenuation
$\|\mathcal{L}_{-2}\| \le 5 / 2 < 3$, and coupled GARE regularity at steps $j < 2$), unconstrained
policies violate both inequalities of `\eqref{eq.fai>V}`:
$\Psi_1^{(1)}(e_0) = -2 < -1 = V_1^{(1)}(e_0)$ and
$\Psi_2^{(2)}(e_0) = 1 < \frac{937}{289} = V_2^{(2)}(e_0)$. -/
theorem erratum1_lemfai_unconstrained_counterexample :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1; let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let C₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C₂ : Matrix (Fin 1) (Fin 1) ℝ := 0; let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let γ : ℝ := 3; let K₂ : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
    let e₀ : Fin 1 → ℝ := fun _ ↦ 1; let η₁ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let η₂ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let η₁' : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 1 then (-2 : ℝ) • 1 else 0
    let η₂' : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    0 < γ ∧ Matrix.IsExactObservable A₁ A₂ C ∧ Matrix.IsAdmissibleCtrl A₁ A₂ B₁ K₂ ∧
      Matrix.PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂ γ ∧
      (∀ j < 2, Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
        (viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ j) (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ j)) ∧
      psiVal1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ η₁ η₂ 1 e₀ < viVal1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ 1 e₀ ∧
      psiVal2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) η₁' η₂' 2 e₀ < viVal2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ 2 e₀ := by
  intro A₁ A₂ B₁ C₁ C₂ C γ K₂ e₀ η₁ η₂ η₁' η₂'
  have hQ : Cᵀ * C = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [C]
  have hcl_zero : A₁ + B₁ * K₂ = 0 := by
    ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl; simp [A₁, B₁, K₂]
  have hs0 := scalar_coupled_gare_step (a := 2) (b := 1) (c := 1) (q := 1) (γ := 3)
    (p₁ := 0) (p₂ := 0) (by norm_num) (by norm_num) (by norm_num)
  have hs1 := scalar_coupled_gare_step (a := 2) (b := 1) (c := 1) (q := 1) (γ := 3)
    (p₁ := -1) (p₂ := 1) (by norm_num) (by norm_num) (by norm_num)
  have hs0_step := hs0.2; dsimp only [mat1] at hs0_step; simp only [one_smul, zero_smul] at hs0_step
  have hiter1 : Matrix.stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ 1 γ 1 = (mat1 (-1), 1) := by
    rw [Matrix.stochH2HInftyIter_succ, Matrix.stochH2HInftyIter_zero]; refine hs0_step.trans ?_
    ext1 <;> (ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl; simp [mat1])
  have hs1_step := congrArg Prod.snd hs1.2; dsimp only [mat1] at hs1_step
  simp only [one_smul] at hs1_step
  have hiter2_snd : (Matrix.stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ 1 γ 2).2 = mat1 (937 / 289) := by
    rw [Matrix.stochH2HInftyIter_succ, hiter1]; refine hs1_step.trans ?_
    ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl; simp [mat1]; norm_num
  refine ⟨by norm_num [γ],
    Matrix.isExactObservable_of_posDef_transpose_mul_self A₁ A₂ (hQ ▸ Matrix.PosDef.one), ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [Matrix.isAdmissibleCtrl_iff, hcl_zero]; exact isASMS_of_mul_self_eq_zero (Matrix.mul_zero 0)
  · rw [Matrix.perturbationNormLt_def]
    refine ⟨5 / 2, ⟨by norm_num, by norm_num [γ]⟩, fun {Ω} _ μ ω hω v hv ↦ ?_⟩
    let x := Matrix.closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
    let g : ℕ → ℝ := fun k ↦ ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ
    have hg0 : g 0 = 0 := by simp [g, x, Matrix.closedLoopDistTraj_zero]
    have hg_succ : ∀ k : ℕ, g (k + 1) = 5 * ∫ a, v k a ⬝ᵥ v k a ∂μ := fun k ↦ by
      have hx_succ : ∀ a, x (k + 1) a = v k a := fun a ↦ by
        simp [x, Matrix.closedLoopDistTraj_succ, hcl_zero, C₁, A₂, C₂]
      have hpt : (fun a ↦ (C *ᵥ x (k + 1) a) ⬝ᵥ (C *ᵥ x (k + 1) a) +
          (K₂ *ᵥ x (k + 1) a) ⬝ᵥ (K₂ *ᵥ x (k + 1) a)) = fun a ↦ 5 * (v k a ⬝ᵥ v k a) := by
        ext a; simp only [hx_succ a, C, K₂, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct,
          Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]; ring
      dsimp only [g]; rw [hpt, integral_const_mul]
    have hvv (w : Fin 1 → ℝ) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hg_nn (k : ℕ) : 0 ≤ g k := integral_nonneg fun a ↦ add_nonneg (hvv _) (hvv _)
    have hrange (N : ℕ) : ∑ k ∈ Finset.range (N + 1), g k ≤
        (5 / 2 : ℝ) ^ 2 * l2ProcessNormSq μ v := by
      rw [Finset.sum_range_succ', hg0, add_zero]; simp_rw [hg_succ, ← Finset.mul_sum]
      have hv_le : ∑ k ∈ Finset.range N, ∫ a, v k a ⬝ᵥ v k a ∂μ ≤ l2ProcessNormSq μ v := by
        rw [ProbabilityTheory.l2ProcessNormSq_def]
        exact hv.2.2.sum_le_tsum (Finset.range N) fun k _ ↦ integral_nonneg fun a ↦ hvv _
      nlinarith [l2ProcessNormSq_nonneg μ v]
    exact Matrix.perturbationOutEnergySq_le_ofReal_of_sum_range_le hω hv
      (mul_nonneg (by norm_num) (l2ProcessNormSq_nonneg μ v)) fun N ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun _ _ _ ↦ hg_nn _).trans (hrange N)
  · intro j hj; rw [hQ, viMat1_def, viMat2_def]; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [Matrix.stochH2HInftyIter_zero]; simpa [mat1, B₁, C₁, C₂, γ] using hs0.1
    · rw [hiter1]; simpa [mat1, B₁, C₁, C₂, γ] using hs1.1
  · rw [hQ, psiVal1_def, viVal1_def, viMat1_def, hiter1]
    simp [psiMat1_succ, psiMat1_zero, η₁, η₂, e₀, mat1, dotProduct, Matrix.mulVec]
  · rw [hQ, psiVal2_def, viVal2_def, viMat2_def, hiter2_snd]
    have hcl1 : A₁ + B₁ * η₂' 1 + C₁ * η₁' 1 = 0 := by
      ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl; simp [A₁, B₁, C₁, η₁', η₂']
    simp only [psiMat2_succ, psiMat2_zero, Matrix.stochClosedLoopOp_def, hcl1]
    simp [η₁', η₂', A₂, C₂, e₀, mat1, dotProduct, Matrix.mulVec]; norm_num

/-! ### 2. Counterexample to Monotonicity of $V_2^{(i)}$ -/

/-- **Counterexample to monotonicity of $V_2^{(i)}$ in `\label{LemV1V2dandiao}`**: there exists a
$2 \times 2$ SDLTI system satisfying $\gamma > 0$, exact observability, and strict $H_\infty$
feasibility together with $i \in \mathbb{N}$ and a nonzero state $x \in \mathbb{R}^2$ such that
$P_2^{(i+1)} - P_2^{(i)} \not\ge 0$ and $V_2^{(i+1)}(x) < V_2^{(i)}(x)$. -/
theorem erratum2_lemv1v2_not_monotone_counterexample :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (B₁ C₁ C₂ : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ),
      0 < γ ∧ Matrix.IsExactObservable A₁ A₂ C ∧
        (∃ K₂ : Matrix (Fin 1) (Fin 2) ℝ,
          Matrix.IsAdmissibleCtrl A₁ A₂ B₁ K₂ ∧ Matrix.PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂ γ) ∧
        ∃ (i : ℕ) (x : Fin 2 → ℝ), x ≠ 0 ∧
          ¬ (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1) -
              viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).PosSemidef ∧
          viVal2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1) x < viVal2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i x := by
  obtain ⟨A₁, A₂, B₁, C₁, C₂, C, γ, hγ, hobs, hfeas, i, _, hnot_psd⟩ :=
    PaperLib.Matrix.not_monotone_snd_coupled_gare_iter
  rw [← viMat2_def, ← viMat2_def] at hnot_psd
  let D := viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1) - viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i
  have hD_symm : D.IsSymm :=
    (Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul' C) γ (i + 1)).2.sub
      (Matrix.isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul' C) γ i).2
  have hex_neg : ∃ x : Fin 2 → ℝ, x ⬝ᵥ (D *ᵥ x) < 0 := by
    by_contra hall; push Not at hall
    exact hnot_psd (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hD_symm) fun x ↦ by simpa using hall x)
  obtain ⟨x, hx_lt⟩ := hex_neg
  refine ⟨A₁, A₂, B₁, C₁, C₂, C, γ, hγ, hobs, hfeas, i, x, by rintro rfl; simp at hx_lt, hnot_psd,
    ?_⟩
  rw [viVal2_def, viVal2_def]; dsimp only [D] at hx_lt
  rw [Matrix.sub_mulVec, dotProduct_sub] at hx_lt; linarith

/-! ### 3. Counterexample to Boundedness of $V_2^{(i)}$ -/

private lemma erratum3_closed_form (i : ℕ) :
    let p₁ : ℝ := -2 + 2 / ((i : ℝ) + 1)
    let p₂ : ℝ := (2 * (i : ℝ) ^ 3 + 9 * (i : ℝ) ^ 2 + 13 * (i : ℝ)) / (6 * ((i : ℝ) + 1) ^ 2)
    Matrix.IsWellDefinedCoupledGARE (mat1 0) (mat1 1) 0 2
      (viMat1 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 i)
      (viMat2 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 i) ∧
      viMat1 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 i = mat1 p₁ ∧
      viMat2 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 i = mat1 p₂ := by
  intro p₁_i p₂_i
  have hrec (k : ℕ) :
      viMat1 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 k = mat1 (-2 + 2 / ((k : ℝ) + 1)) ∧
      viMat2 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 k =
        mat1 ((2 * (k : ℝ) ^ 3 + 9 * (k : ℝ) ^ 2 + 13 * (k : ℝ)) / (6 * ((k : ℝ) + 1) ^ 2)) := by
    induction k with
    | zero =>
      constructor <;> (ext r s; rcases fin1_eq r with rfl; rcases fin1_eq s with rfl; simp [mat1])
    | succ k ih =>
      set p₁ : ℝ := -2 + 2 / ((k : ℝ) + 1)
      set p₂ : ℝ := (2 * (k : ℝ) ^ 3 + 9 * (k : ℝ) ^ 2 + 13 * (k : ℝ)) / (6 * ((k : ℝ) + 1) ^ 2)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hd₁ : 0 < (2 : ℝ) ^ 2 + 1 ^ 2 * p₁ := by
        rw [show (2 : ℝ) ^ 2 + 1 ^ 2 * p₁ = 2 + 2 / ((k : ℝ) + 1) by dsimp [p₁]; ring]; positivity
      have hstep := scalar_coupled_gare_step (a := 1 / 2) (b := 0) (c := 1) (q := 1) (γ := 2)
        (p₁ := p₁) (p₂ := p₂) hd₁ (by norm_num) (by linarith)
      have hiter_succ : (viMat1 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 (k + 1),
          viMat2 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 (k + 1)) =
            Matrix.stochH2HInftyStep (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2
              (mat1 p₁) (mat1 p₂) := by
        rw [viMat1_def, viMat2_def, Matrix.stochH2HInftyIter_succ]; dsimp only
        rw [← viMat1_def, ← viMat2_def, ih.1, ih.2]
      have hcomb := hiter_succ.trans hstep.2; have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hk₁_eq : -(1 * p₁ * (1 / 2 : ℝ)) /
          (((2 : ℝ) ^ 2 + 1 ^ 2 * p₁) * (1 + 0 ^ 2 * p₂) - 0 ^ 2 * 1 ^ 2 * p₁ * p₂) =
          (k : ℝ) / (2 * ((k : ℝ) + 2)) := by
        have hd_eq : ((2 : ℝ) ^ 2 + 1 ^ 2 * p₁) * (1 + 0 ^ 2 * p₂) - 0 ^ 2 * 1 ^ 2 * p₁ * p₂ =
            2 * ((k : ℝ) + 2) / ((k : ℝ) + 1) := by dsimp only [p₁]; field_simp [hk1.ne']; ring
        rw [hd_eq]; dsimp only [p₁]; field_simp [hk1.ne', hk2]; ring
      refine ⟨(Prod.mk.inj hcomb).1.trans ?_, (Prod.mk.inj hcomb).2.trans ?_⟩
      · congr 1; rw [hk₁_eq]; dsimp only [p₁]; push_cast; field_simp [hk1.ne', hk2]; ring
      · congr 1; rw [hk₁_eq]; dsimp only [p₂]; push_cast; field_simp [hk1.ne', hk2]; ring
  obtain ⟨hm1, hm2⟩ := hrec i
  have hd₁ : 0 < (2 : ℝ) ^ 2 + 1 ^ 2 * p₁_i := by
    rw [show (2 : ℝ) ^ 2 + 1 ^ 2 * p₁_i = 2 + 2 / ((i : ℝ) + 1) by dsimp [p₁_i]; ring]; positivity
  refine ⟨?_, hm1, hm2⟩; rw [hm1, hm2]
  exact (scalar_coupled_gare_step (a := 1 / 2) (b := 0) (c := 1) (q := 1) (γ := 2)
    (p₁ := p₁_i) (p₂ := p₂_i) hd₁ (by norm_num) (by linarith)).1

/-- **Counterexample to `\label{LemV2youjie}` without strict $H_\infty$ feasibility**: on the scalar
SDLTI system $A_1 = 1 / 2, A_2 = 0, B_1 = 0, C_1 = 1, C_2 = 0, C = 1, \gamma = 2$, $\gamma > 0$,
exact observability, open-loop admissibility (`IsAdmissibleCtrl A₁ A₂ B₁ 0`), and step-by-step
coupled GARE regularity all hold, yet $\|\mathcal{L}\| = 2 = \gamma$ causes
$P_2^{(i)} = \frac{2 i^3 + 9 i^2 + 13 i}{6 (i + 1)^2} \ge \frac{i}{3}$ so that $V_2^{(i)}(1)$ is
unbounded above. -/
theorem erratum3_lemv2youjie_unbounded_without_feasibility :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1; let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 0; let C₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C₂ : Matrix (Fin 1) (Fin 1) ℝ := 0; let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let γ : ℝ := 2
    0 < γ ∧ Matrix.IsExactObservable A₁ A₂ C ∧ Matrix.IsAdmissibleCtrl A₁ A₂ B₁ 0 ∧
      (∀ i : ℕ, Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
        (viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i)) ∧
      (∀ i : ℕ, viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i 0 0 = -2 + 2 / ((i : ℝ) + 1) ∧
          viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i 0 0 =
            (2 * (i : ℝ) ^ 3 + 9 * (i : ℝ) ^ 2 + 13 * (i : ℝ)) / (6 * ((i : ℝ) + 1) ^ 2) ∧
          (i : ℝ) / 3 ≤ viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i 0 0) ∧
      ¬ ∃ Y : ℝ, ∀ i : ℕ, viVal2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i (fun _ ↦ 1) ≤ Y := by
  intro A₁ A₂ B₁ C₁ C₂ C γ
  have hQ : Cᵀ * C = mat1 1 := by simp [C, mat1]
  have hB₁ : B₁ = mat1 0 := (zero_smul ℝ _).symm; have hC₁ : C₁ = mat1 1 := (one_smul ℝ _).symm
  have hdiv_ge : ∀ i : ℕ, (i : ℝ) / 3 ≤
      (2 * (i : ℝ) ^ 3 + 9 * (i : ℝ) ^ 2 + 13 * (i : ℝ)) / (6 * ((i : ℝ) + 1) ^ 2) := fun i ↦ by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity)]
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i; nlinarith
  refine ⟨by norm_num [γ],
    Matrix.isExactObservable_of_posDef_transpose_mul_self A₁ A₂ (by simp [C, Matrix.PosDef.one]),
    ?_, fun i ↦ by rw [hQ, hB₁, hC₁]; exact (erratum3_closed_form i).1, ?_, ?_⟩
  · rw [Matrix.isAdmissibleCtrl_iff, Matrix.mul_zero, add_zero,
      Matrix.isASMS_iff_exists_posDef_lyapunov]; refine ⟨1, Matrix.PosDef.one, ?_⟩
    have hlyap : (1 : Matrix (Fin 1) (Fin 1) ℝ) - Matrix.stochLyapunovMap A₁ A₂ 1 =
        (3 / 4 : ℝ) • 1 := by
      ext r s; rcases fin1_eq r with rfl; rcases fin1_eq s with rfl
      simp [Matrix.stochLyapunovMap_def, A₁, A₂]; norm_num
    rw [hlyap]; exact Matrix.PosDef.one.smul (by norm_num)
  · intro i; rw [hQ, hB₁, hC₁]; obtain ⟨_, hm1, hm2⟩ := erratum3_closed_form i
    have he1 : viMat1 A₁ A₂ (mat1 0) (mat1 1) C₂ (mat1 1) γ i 0 0 = -2 + 2 / ((i : ℝ) + 1) := by
      change viMat1 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 i 0 0 = _; rw [hm1]; simp [mat1]
    have he2 : viMat2 A₁ A₂ (mat1 0) (mat1 1) C₂ (mat1 1) γ i 0 0 =
        (2 * (i : ℝ) ^ 3 + 9 * (i : ℝ) ^ 2 + 13 * (i : ℝ)) / (6 * ((i : ℝ) + 1) ^ 2) := by
      change viMat2 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 i 0 0 = _; rw [hm2]; simp [mat1]
    exact ⟨he1, he2, he2 ▸ hdiv_ge i⟩
  · rintro ⟨Y, hY⟩; obtain ⟨i, hi⟩ := exists_nat_gt (3 * max Y 0 + 1)
    have hval := hY i; rw [hQ, hB₁, hC₁, viVal2_def] at hval
    obtain ⟨_, _, hm2⟩ := erratum3_closed_form i
    have hquad : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
        (viMat2 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 i *ᵥ fun _ ↦ 1) =
        (2 * (i : ℝ) ^ 3 + 9 * (i : ℝ) ^ 2 + 13 * (i : ℝ)) / (6 * ((i : ℝ) + 1) ^ 2) := by
      rw [hm2]; simp [mat1, dotProduct, Matrix.mulVec]
    change (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
      (viMat2 (mat1 (1 / 2)) 0 (mat1 0) (mat1 1) 0 (mat1 1) 2 i *ᵥ fun _ ↦ 1) ≤ Y at hval
    rw [hquad] at hval; linarith [hdiv_ge i, le_max_left Y 0]

/-! ### 4. Counterexamples to `\eqref{stable-stopping}` and `\label{Thmstable}` -/

/-- **Vacuous impossibility of the printed stopping condition along `qBellmanIter`**: on any
nonempty state space `[Nonempty n]`, whenever $-P_1^{(i)} \ge 0$ and $P_2^{(i)} \ge 0$ at step `i`,
the printed inequality `qStoppingCondPrinted` (`\eqref{stable-stopping}`, subtracting $Q_1^{(i)}$ in
place of $Q_2^{(i)}$) cannot hold between `(qBellmanIter ... i)` and `(qBellmanIter ... (i + 1))`.
-/
theorem not_qStoppingCondPrinted_of_qBellmanIter
    {n m₁ m₂ p : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (γ : ℝ) (i : ℕ)
    (hP₁ : (-viMat1 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).PosSemidef)
    (hP₂ : (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).PosSemidef) :
    ¬ qStoppingCondPrinted C
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1 (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1)).1
      (qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1)).2 := by
  intro hstop; rw [qStoppingCondPrinted_def] at hstop
  let Hi := qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i
  let Hnext := qBellmanIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1)
  let K₁_next := qGain1 Hnext.1 Hnext.2; let K₂_next := qGain2 Hnext.1 Hnext.2
  obtain ⟨heval1, heval2⟩ := qBellmanIter_eval_eq_viMat A₁ A₂ B₁ C₁ C₂ (isSymm_ctMul' C) γ i
  have hHnext2 : Hnext.2 =
      qMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) (viMat2 A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i) := by
    change (qBellmanStep A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ Hi).2 = _
    rw [qBellmanStep_def]; dsimp only; exact congrArg _ heval2
  let i₀ : n := Classical.arbitrary n; let x : n → ℝ := Pi.single i₀ 1
  have hlt := hstop x (fun h ↦ by simpa [x] using congrFun h i₀)
  change x ⬝ᵥ (qEvalMat Hnext.2 K₁_next K₂_next *ᵥ x) -
      x ⬝ᵥ (qEvalMat Hi.1 (qGain1 Hi.1 Hi.2) (qGain2 Hi.1 Hi.2) *ᵥ x) <
    (C *ᵥ x) ⬝ᵥ (C *ᵥ x) + (K₂_next *ᵥ x) ⬝ᵥ (K₂_next *ᵥ x) at hlt
  rw [heval1, hHnext2, qEvalMat_qMat2] at hlt
  have hcl_nn := posSemidef_quad_nonneg'
    (Matrix.posSemidef_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ hP₂ K₁_next K₂_next) x
  have hneg1_nn := posSemidef_quad_nonneg' hP₁ x
  rw [Matrix.neg_mulVec, dotProduct_neg] at hneg1_nn
  simp only [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mul_self'] at hlt; linarith

/-- **Combined counterexample for `\eqref{stable-stopping}` and `\label{Thmstable}`**:
1. Along zero-initialized `qBellmanIter` on the feasible scalar system
   $(A_1, A_2, B_1, C_1, C_2, C, \gamma) = (2, 0, 1, 0, 0, 1, 1)$, the printed stopping condition
   `qStoppingCondPrinted` is vacuously false at every iteration $i \in \mathbb{N}$;
2. Across a well-conditioned `qBellmanStep` initialized with positive state block
   `H₁_curr = qCostBlock1 (-2 • 1) 1` and `H₂_curr = qCostBlock2 0`, `qStoppingCondPrinted` holds
   for every $x \ne 0$ while the extracted next feedback gains fail ASMS;
3. On the exact-observable, feasible $2 \times 2$ system with rank-1 output $C = [1, 0]$, neither
   $P_2^{(0)}$ nor $P_2^{(1)}$ is positive definite. -/
theorem erratum4_stopping_printed_and_posdef_counterexample :
    (let A₁ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1; let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
     let C₁ : Matrix (Fin 1) (Fin 1) ℝ := 0; let C : Matrix (Fin 1) (Fin 1) ℝ := 1
     let H₁_curr := qCostBlock1 (m₁ := Fin 1) (m₂ := Fin 1) ((-2 : ℝ) • 1) 1
     let H₂_curr := qCostBlock2 (m₁ := Fin 1) (m₂ := Fin 1) (0 : Matrix (Fin 1) (Fin 1) ℝ)
     let H_next := qBellmanStep A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 (H₁_curr, H₂_curr)
     Matrix.IsExactObservable A₁ 0 C ∧ Matrix.IsAdmissibleCtrl A₁ 0 B₁ ((-2 : ℝ) • 1) ∧
       Matrix.PerturbationNormLt A₁ 0 B₁ C₁ 0 C ((-2 : ℝ) • 1) 1 ∧
       (∀ i : ℕ, ¬ qStoppingCondPrinted C
         (qBellmanIter A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 i).1 (qBellmanIter A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 i).2
         (qBellmanIter A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 (i + 1)).1
         (qBellmanIter A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 (i + 1)).2) ∧
       IsUnit (qGainBlock H₁_curr H₂_curr).det ∧ IsUnit (qGainBlock H_next.1 H_next.2).det ∧
       qStoppingCondPrinted C H₁_curr H₂_curr H_next.1 H_next.2 ∧
       ¬ Matrix.IsASMS (A₁ + B₁ * qGain2 H_next.1 H_next.2 + C₁ * qGain1 H_next.1 H_next.2)
           (0 + 0 * qGain1 H_next.1 H_next.2)) ∧
    (let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
     let B₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
     let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
     Matrix.IsExactObservable A₁ 0 C ∧ Matrix.IsAdmissibleCtrl A₁ 0 B₁ 0 ∧
       Matrix.PerturbationNormLt A₁ 0 B₁ (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 C 0 1 ∧
       ¬ (viMat2 A₁ 0 B₁ (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (Cᵀ * C) 1 0).PosDef ∧
       ¬ (viMat2 A₁ 0 B₁ (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (Cᵀ * C) 1 1).PosDef) := by
  constructor
  · intro A₁ B₁ C₁ C H₁_curr H₂_curr H_next
    let K₂_adm : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
    have hQ : Cᵀ * C = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [C]
    have hgb_curr : qGainBlock H₁_curr H₂_curr = 1 := by
      rw [qGainBlock_def]; ext (i | i) (j | j) <;> rcases fin1_eq i with rfl <;>
        rcases fin1_eq j with rfl <;> simp [H₁_curr, H₂_curr, qCostBlock1_def, qCostBlock2_def]
    have hrhs_curr : qGainRHS H₁_curr H₂_curr = 0 := by
      rw [qGainRHS_def]; ext (i | i) j <;> rcases fin1_eq i with rfl <;>
        rcases fin1_eq j with rfl <;> simp [H₁_curr, H₂_curr, qCostBlock1_def, qCostBlock2_def]
    have hK1_curr : qGain1 H₁_curr H₂_curr = 0 := by
      simp [qGain1_def, qGainPair_def, hrhs_curr, toRows1_zero]
    have hK2_curr : qGain2 H₁_curr H₂_curr = 0 := by
      simp [qGain2_def, qGainPair_def, hrhs_curr, toRows2_zero]
    have heval1_curr : qEvalMat H₁_curr (qGain1 H₁_curr H₂_curr) (qGain2 H₁_curr H₂_curr) =
        (2 : ℝ) • 1 := by
      rw [hK1_curr, hK2_curr]; ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl
      simp [qEvalMat_def, feedbackLiftMat_def, H₁_curr, qCostBlock1_def, Matrix.mul_apply,
        Fintype.sum_sum_type]
    have heval2_curr : qEvalMat H₂_curr (qGain1 H₁_curr H₂_curr) (qGain2 H₁_curr H₂_curr) = 0 := by
      rw [hK1_curr, hK2_curr]; ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl
      simp [qEvalMat_def, feedbackLiftMat_def, H₂_curr, qCostBlock2_def, Matrix.mul_apply,
        Fintype.sum_sum_type]
    have hHnext_eq : H_next = (qMat1 A₁ 0 B₁ C₁ 0 1 1 ((2 : ℝ) • 1), qMat2 A₁ 0 B₁ C₁ 0 1 0) := by
      dsimp only [H_next]; rw [hQ, qBellmanStep_def]; dsimp only; rw [heval1_curr, heval2_curr]
    have hsymm2 : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := Matrix.isSymm_one.smul 2
    have hgb_next : qGainBlock H_next.1 H_next.2 = 1 := by
      rw [hHnext_eq]; dsimp only; rw [qGainBlock_qMat A₁ 0 B₁ C₁ 0 1 1 hsymm2 0]
      rw [Matrix.gareCoupledBlock_def]
      ext (i | i) (j | j) <;> rcases fin1_eq i with rfl <;> rcases fin1_eq j with rfl <;> simp [C₁]
    have hrhs0 : Matrix.gareCoupledRHS A₁ 0 B₁ C₁ 0 ((2 : ℝ) • 1) 0 = 0 := by
      simp [Matrix.gareCoupledRHS_def, C₁]
    have hK1_next : qGain1 H_next.1 H_next.2 = 0 := by
      rw [hHnext_eq]; dsimp only; rw [qGain1_qMat A₁ 0 B₁ C₁ 0 1 1 hsymm2 Matrix.isSymm_zero]
      simp [Matrix.gareGain1_def, Matrix.gareGainPair_def, hrhs0, toRows1_zero]
    have hK2_next : qGain2 H_next.1 H_next.2 = 0 := by
      rw [hHnext_eq]; dsimp only; rw [qGain2_qMat A₁ 0 B₁ C₁ 0 1 1 hsymm2 Matrix.isSymm_zero]
      simp [Matrix.gareGain2_def, Matrix.gareGainPair_def, hrhs0, toRows2_zero]
    refine ⟨Matrix.isExactObservable_of_posDef_transpose_mul_self A₁ 0 (hQ ▸ Matrix.PosDef.one),
      ?_, perturbationNormLt_of_zero_dist A₁ 0 B₁ C K₂_adm zero_lt_one, fun i ↦ ?_,
      by rw [hgb_curr, Matrix.det_one]; exact isUnit_one,
      by rw [hgb_next, Matrix.det_one]; exact isUnit_one, ?_, ?_⟩
    · have hcl : A₁ + B₁ * K₂_adm = 0 := by
        ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl; simp [A₁, B₁, K₂_adm]
      rw [Matrix.isAdmissibleCtrl_iff, hcl]; exact isASMS_of_mul_self_eq_zero (Matrix.mul_zero 0)
    · have hQ_psd : (Cᵀ * C).PosSemidef := hQ ▸ Matrix.PosSemidef.one
      have hP₂_psd (j : ℕ) : (viMat2 A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 j).PosSemidef :=
        viMat2_posSemidef A₁ 0 B₁ C₁ 0 hQ_psd 1 j
      have hwd_all (j : ℕ) : Matrix.IsWellDefinedCoupledGARE B₁ C₁ 0 1
          (viMat1 A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 j) (viMat2 A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 j) := by
        rw [Matrix.isWellDefinedCoupledGARE_def]
        have hΔ₁ : Matrix.gareDelta1 C₁ 0 1 (viMat1 A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 j) = 1 := by
          simp [Matrix.gareDelta1_def, C₁]
        have hΔ₂ := Matrix.posDef_gareDelta2 B₁ (hP₂_psd j)
        have hblk : Matrix.gareCoupledBlock B₁ C₁ 0 1
            (viMat1 A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 j) (viMat2 A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 j) =
            Matrix.fromBlocks 1 0 0 (Matrix.gareDelta2 B₁ (viMat2 A₁ 0 B₁ C₁ 0 (Cᵀ * C) 1 j)) := by
          simp [Matrix.gareCoupledBlock_def, hΔ₁, C₁]
        refine ⟨hΔ₁ ▸ Matrix.PosDef.one, hΔ₂, ?_⟩
        rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
        exact Ne.isUnit hΔ₂.det_pos.ne'
      exact not_qStoppingCondPrinted_of_qBellmanIter A₁ 0 B₁ C₁ 0 C 1 i
        (viMat1_neg_posSemidef A₁ 0 B₁ C₁ 0 hQ_psd 1 i fun j _ ↦ hwd_all j) (hP₂_psd i)
    · rw [qStoppingCondPrinted_def]; intro x hx
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by rcases fin1_eq i with rfl; exact h)
      have heval_next2 :
          qEvalMat H_next.2 (qGain1 H_next.1 H_next.2) (qGain2 H_next.1 H_next.2) = 1 := by
        rw [hK1_next, hK2_next, hHnext_eq]; dsimp only; rw [qEvalMat_qMat2]
        simp [Matrix.stochClosedLoopOp_def]
      rw [heval_next2, heval1_curr, hK2_next]
      simp only [C, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec, dotProduct,
        Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero]
      linarith [mul_self_pos.mpr hx0]
    · simp only [hK1_next, hK2_next, Matrix.mul_zero, add_zero]
      rw [Matrix.isASMS_def]; intro hasms; let e₀ : Fin 1 → ℝ := fun _ ↦ 1
      have hpow (k : ℕ) : 1 ≤ e₀ ⬝ᵥ ((Matrix.stochLyapunovMap A₁ 0)^[k] 1 *ᵥ e₀) := by
        have hmat (m : ℕ) : (Matrix.stochLyapunovMap A₁ 0)^[m] (1 : Matrix (Fin 1) (Fin 1) ℝ) =
            ((4 : ℝ) ^ m) • 1 := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Function.iterate_succ_apply', ih, Matrix.stochLyapunovMap_smul]
            ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl
            simp [Matrix.stochLyapunovMap_def, A₁]; ring
        rw [hmat k]; simp only [e₀, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
          Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, mul_one, one_mul]
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hasms e₀) 1 zero_lt_one
      linarith [hpow N, le_abs_self (e₀ ⬝ᵥ ((Matrix.stochLyapunovMap A₁ 0)^[N] 1 *ᵥ e₀)),
        show |e₀ ⬝ᵥ ((Matrix.stochLyapunovMap A₁ 0)^[N] 1 *ᵥ e₀)| < 1 by
          simpa [Real.dist_eq] using hN N le_rfl]
  · intro A₁ B₁ C
    have hA₁_sq : A₁ * A₁ = 0 := by
      ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp [A₁, Matrix.mul_apply]
    let e₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    have he₂_ne : e₂ ≠ 0 := fun h ↦ by simpa [e₂] using congrFun h 1
    refine ⟨?_, ?_, perturbationNormLt_of_zero_dist A₁ 0 B₁ C 0 zero_lt_one, ?_, ?_⟩
    · rw [Matrix.isExactObservable_def]; intro x₀ hx; have h0 := hx 0
      simp only [Function.iterate_zero, id_eq, dotProduct_transpose_mul_self'] at h0
      have hCx0 : (C *ᵥ x₀) 0 * (C *ᵥ x₀) 0 = 0 := by simpa [dotProduct] using h0
      have hx0_0 : x₀ 0 = 0 := by
        have hc : (C *ᵥ x₀) 0 = x₀ 0 := by simp [C, Matrix.mulVec, dotProduct]
        exact mul_self_eq_zero.mp (hc ▸ hCx0)
      have h1 := hx 1
      simp only [Function.iterate_one, Matrix.dotProduct_stochLyapunovMap_mulVec,
        Matrix.zero_mulVec, zero_dotProduct, add_zero, dotProduct_transpose_mul_self'] at h1
      have hCAx0 : (C *ᵥ (A₁ *ᵥ x₀)) 0 * (C *ᵥ (A₁ *ᵥ x₀)) 0 = 0 := by simpa [dotProduct] using h1
      have hx0_1 : x₀ 1 = 0 := by
        have hca : (C *ᵥ (A₁ *ᵥ x₀)) 0 = 2 * x₀ 1 := by
          simp [C, A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linarith [mul_self_eq_zero.mp (hca ▸ hCAx0)]
      ext j; rcases fin2_eq j with rfl | rfl <;> assumption
    · rw [Matrix.isAdmissibleCtrl_iff, Matrix.mul_zero, add_zero]
      exact isASMS_of_mul_self_eq_zero hA₁_sq
    · intro hpd0; have hpos := posDef_quad_pos' hpd0 he₂_ne; simp at hpos
    · intro hpd1; have hpos := posDef_quad_pos' hpd1 he₂_ne
      have hvi1 : viMat2 A₁ 0 B₁ (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (Cᵀ * C) 1 1 = Cᵀ * C := by
        rw [viMat2_def, Matrix.stochH2HInftyIter_succ, Matrix.stochH2HInftyIter_zero,
          Matrix.stochH2HInftyStep_def]
        simp [Matrix.stochClosedLoopOp_def, Matrix.gareGain2_def, Matrix.gareGainPair_def,
          Matrix.gareCoupledRHS_def, toRows2_zero]
      rw [hvi1, dotProduct_transpose_mul_self'] at hpos
      have hCe₂ : C *ᵥ e₂ = 0 := by
        ext i; rcases fin1_eq i with rfl; simp [C, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hCe₂, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-! ### 5. Non-Existence of Coupled GAREs Under Single-Player Feasibility -/

/-- **Counterexample to coupled GARE existence and convergence under single-player $H_\infty$
feasibility**: on the $1 \times 1$
deterministic-coefficient SDLTI system $(A_1, A_2, B_1, C_1, C_2, C) = (9/10, 0, 1, 1, 0, 1/10)$
with $\gamma = 3/4 > 0$, $(A_1, A_2; C)$ is exactly observable and $K_2 = -1/10$ is admissible
with $\|\mathcal{L}_{K_2}\| < \gamma$, yet no stabilizing coupled GARE solution exists. -/
theorem erratum5_singlePlayer_feasible_no_coupled_gare :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 9 / 10
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 10
    let γ : ℝ := 3 / 4
    0 < γ ∧ Matrix.IsExactObservable A₁ A₂ C ∧
      (∃ K₂ : Matrix (Fin 1) (Fin 1) ℝ,
        Matrix.IsAdmissibleCtrl A₁ A₂ B₁ K₂ ∧
          Matrix.PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂ γ) ∧
      ¬ (∃ P₁s K₁s P₂s K₂s : Matrix (Fin 1) (Fin 1) ℝ,
        Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s) :=
  PaperLib.Matrix.not_exists_stabilizingCoupledGARE_of_singlePlayer_feasible

end Papers.arxiv_2311_14992
