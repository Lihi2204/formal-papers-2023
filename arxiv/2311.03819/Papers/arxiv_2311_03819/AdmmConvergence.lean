module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasquale Cascarano, Alessandro Benfenati,
   Ulugbek S. Kamilov, and Xiaojian Xu, "Constrained Regularization by Denoising with Automatic
   Parameter Selection", arXiv:2311.03819, https://arxiv.org/abs/2311.03819. Original paper
   copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   definitions, statements, and proofs formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03819.AdmmAlgorithm

import PaperLib.Optimization.ADMM.AdmmSplitting
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Constrained Regularization by Denoising: Slater Duality and Full-Sequence ADMM Convergence

Formalization of Slater-qualified KKT saddle-point existence (and sharpness when Slater's condition
fails), the ADMM Lyapunov energy `ConstrainedRED.credLyapunov`, Fejér monotonicity, summability of
squared primal and step residuals, and full-sequence convergence of `ConstrainedRED.credExactStep`
to a constrained RED minimizer from Section 2 (`method.tex`, line 57) of Cascarano, Benfenati,
Kamilov, and Xu, *Constrained Regularization by Denoising with Automatic Parameter Selection*
(`arXiv:2311.03819`).

## Main declarations

* Slater saddle-point existence and sharpness:
  `ConstrainedRED.exists_isCredAugLagSaddlePoint_of_slater`,
  `ConstrainedRED.exists_isCredAugLagSaddlePoint_of_injective_of_slater`,
  `ConstrainedRED.exists_not_isCredAugLagSaddlePoint_slater_failure_fin2`.
* Lyapunov descent and full-sequence convergence: `ConstrainedRED.credLyapunov`,
  `ConstrainedRED.credLyapunov_nonneg`, `ConstrainedRED.credLyapunov_eq_zero_iff`,
  `ConstrainedRED.credLyapunov_credExactStep_add_le`,
  `ConstrainedRED.credLyapunov_credExactStep_add_residuals_le`,
  `ConstrainedRED.antitone_credLyapunov_iterate`,
  `ConstrainedRED.summable_credExactStep_residuals`,
  `ConstrainedRED.tendsto_credExactStep_primal_residual_r_zero`,
  `ConstrainedRED.tendsto_credExactStep_primal_residual_t_zero`,
  `ConstrainedRED.tendsto_credExactStep_diff_x_zero`,
  `ConstrainedRED.exists_tendsto_credExactStep_of_isCredAugLagSaddlePoint`,
  `ConstrainedRED.exists_tendsto_credExactStep_of_injective_of_slater`.
* Joint convergence witness on `Fin 2`:
  `ConstrainedRED.exists_credAdmm_convergence_witness_fin2`.

## Source correspondence

Anchored to `method.tex` (Remark, line 57):

* Saddle-point existence under Slater's condition (`∃ x₀, ‖A x₀ - b‖ ^ 2 < δ`):
  `exists_isCredAugLagSaddlePoint_of_slater`,
  `exists_isCredAugLagSaddlePoint_of_injective_of_slater`,
  `exists_not_isCredAugLagSaddlePoint_slater_failure_fin2`.
* ADMM convergence to constrained RED minimizer of `\label{eq:constrained}`:
  `credLyapunov`, `credLyapunov_credExactStep_add_le`,
  `credLyapunov_credExactStep_add_residuals_le`, `antitone_credLyapunov_iterate`,
  `summable_credExactStep_residuals`, `tendsto_credExactStep_primal_residual_r_zero`,
  `tendsto_credExactStep_primal_residual_t_zero`, `tendsto_credExactStep_diff_x_zero`,
  `exists_tendsto_credExactStep_of_isCredAugLagSaddlePoint`,
  `exists_tendsto_credExactStep_of_injective_of_slater`,
  `exists_credAdmm_convergence_witness_fin2`.

## Formalization Notes

* `method.tex`, line 57 (formalization note): convergence of Algorithm 1 to a
  minimizer of `\label{eq:constrained}` requires the corrected dual-ascent signs of
  `credExactStep`, positive constant penalties `0 < β_r, β_t`, exact `t`-minimization (`K < 1 + β_t`
  and convex `redFunctional f` with RED gradient), feasibility `0 ≤ δ`, and existence of a KKT
  saddle point (guaranteed under Slater's condition `∃ x₀, ‖A x₀ - b‖ ^ 2 < δ` and injective `A`;
  necessity of Slater's condition is exhibited in
  `exists_not_isCredAugLagSaddlePoint_slater_failure_fin2`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix NNReal

namespace ConstrainedRED

private lemma inner_toEuclideanLin_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Aᵀ u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin A v⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-! ### 1. Slater qualification and KKT saddle-point existence -/

section SlaterExistence

variable {n : ℕ}

/-- **Slater-based KKT saddle-point existence for CRED** via Fenchel–Rockafellar duality: if
`xStar` solves CRED (`IsCredMin A b f δ xStar`), `f` is continuous, `redFunctional f` is convex,
`0 ≤ β_r, β_t`, and Slater's strict feasibility condition `∃ x₀, ‖A x₀ - b‖ ^ 2 < δ` holds, then
there exist dual multipliers `(lamTStar, lamRStar)` forming an `IsCredAugLagSaddlePoint`. -/
theorem exists_isCredAugLagSaddlePoint_of_slater (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hconv : ConvexOn ℝ Set.univ (redFunctional f)) {δ β_r β_t : ℝ}
    (hβr : 0 ≤ β_r) (hβt : 0 ≤ β_t) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsCredMin A b f δ xStar)
    (hslater : ∃ x₀ : EuclideanSpace ℝ (Fin n), ‖Matrix.toEuclideanLin A x₀ - b‖ ^ 2 < δ) :
    ∃ lamTStar lamRStar : EuclideanSpace ℝ (Fin n),
      IsCredAugLagSaddlePoint A b f δ β_r β_t xStar
        (Matrix.toEuclideanLin A xStar - b) xStar lamTStar lamRStar := by
  let L : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ match i with
    | Sum.inl r => A r j
    | Sum.inr r => (1 : Matrix (Fin n) (Fin n) ℝ) r j
  let projL : ((Fin n ⊕ Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ WithLp.toLp 2 (fun i ↦ y (Sum.inl i))
  let projR : ((Fin n ⊕ Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ WithLp.toLp 2 (fun i ↦ y (Sum.inr i))
  let G : ((Fin n ⊕ Fin n) → ℝ) → EReal :=
    fun y ↦ ballIndicator δ (projL y - b) + (redFunctional f (projR y) : EReal)
  have hL_mulVec : ∀ x : EuclideanSpace ℝ (Fin n),
      projL (L *ᵥ x.ofLp) = Matrix.toEuclideanLin A x ∧ projR (L *ᵥ x.ofLp) = x := fun x ↦ by
    constructor <;> ext i
    · simp only [projL, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, L]; rfl
    · exact congr_fun (Matrix.one_mulVec x.ofLp) i
  have hG_bot : ∀ y, G y ≠ ⊥ := fun y ↦ EReal.add_ne_bot_iff.mpr
    ⟨ballIndicator_ne_bot δ _, EReal.coe_ne_bot _⟩
  have hG_le_coe_iff : ∀ (y : (Fin n ⊕ Fin n) → ℝ) (c : ℝ),
      G y ≤ (c : EReal) ↔
        projL y - b ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) ∧
        redFunctional f (projR y) ≤ c := fun y c ↦ by
    by_cases hy : projL y - b ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))
    · simp [G, EReal.coe_le_coe_iff, hy]
    · simp [G, hy]
  have hG_conv : Convex ℝ {p : ((Fin n ⊕ Fin n) → ℝ) × ℝ | G p.1 ≤ p.2} := by
    rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq a c ha hc hac
    rw [Set.mem_ofPred_eq, hG_le_coe_iff] at hp hq
    rw [Set.mem_ofPred_eq, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_eq_mul,
      hG_le_coe_iff]
    have hprojL : projL (a • p1 + c • q1) - b =
        a • (projL p1 - b) + c • (projL q1 - b) := by
      ext i
      simp only [projL, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change a * p1 (Sum.inl i) + c * q1 (Sum.inl i) - b i =
        a * (p1 (Sum.inl i) - b i) + c * (q1 (Sum.inl i) - b i)
      linear_combination b i * hac
    have hprojR : projR (a • p1 + c • q1) = a • projR p1 + c • projR q1 := by ext i; rfl
    refine ⟨hprojL ▸ (convex_discrepancyBall δ) hp.1 hq.1 ha hc hac, ?_⟩
    rw [hprojR]
    dsimp only at hp hq
    refine (hconv.2 (mem_univ _) (mem_univ _) ha hc hac).trans ?_
    dsimp only; simp only [smul_eq_mul]
    nlinarith [hp.2, hq.2]
  obtain ⟨x₀, hx₀⟩ := hslater
  have hcontL : Continuous projL :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_apply _)
  have hcontR : Continuous projR :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_apply _)
  let U : Set ((Fin n ⊕ Fin n) → ℝ) :=
    {y | ‖projL y - b‖ ^ 2 < δ} ∩ {y | redFunctional f (projR y) < redFunctional f x₀ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt ((hcontL.sub continuous_const).norm.pow 2) continuous_const).inter
      (isOpen_lt ((continuous_redFunctional hf).comp hcontR) continuous_const)
  have hx₀U : L *ᵥ x₀.ofLp ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, (hL_mulVec x₀).1]; exact hx₀
    · simp only [Set.mem_ofPred_eq, (hL_mulVec x₀).2]; linarith
  have hqual : ∃ (x₀' : Fin n → ℝ) (U' : Set ((Fin n ⊕ Fin n) → ℝ)) (B : ℝ),
      U' ∈ 𝓝 (L *ᵥ x₀') ∧ ∀ y ∈ U', G y ≤ (B : EReal) := by
    refine ⟨x₀.ofLp, U, redFunctional f x₀ + 1, hU_open.mem_nhds hx₀U, fun y hy ↦ ?_⟩
    rw [hG_le_coe_iff]
    exact ⟨(mem_discrepancyBall_iff).mpr (le_of_lt hy.1), le_of_lt hy.2⟩
  have hcomp_min : ∀ x : Fin n → ℝ,
      Optimization.admmCompositeObj (0 : Matrix (Fin n) (Fin n) ℝ) L 0 G 0 xStar.ofLp ≤
        Optimization.admmCompositeObj (0 : Matrix (Fin n) (Fin n) ℝ) L 0 G 0 x := fun x ↦ by
    let xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hx_of : xe.ofLp = x := rfl
    simp only [Optimization.admmCompositeObj_def, zero_div, zero_mul, EReal.coe_zero, zero_add]
    dsimp only [G]
    rw [(hL_mulVec xStar).1, (hL_mulVec xStar).2, ← hx_of, (hL_mulVec xe).1, (hL_mulVec xe).2,
      ballIndicator_of_mem ((isCredMin_iff A b f δ xStar).mp hmin).1, zero_add]
    by_cases hx_feas : Matrix.toEuclideanLin A xe - b ∈
        (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n)))
    · rw [ballIndicator_of_mem hx_feas, zero_add, EReal.coe_le_coe_iff]
      exact ((isCredMin_iff A b f δ xStar).mp hmin).2 xe hx_feas
    · rw [ballIndicator_of_notMem hx_feas, EReal.top_add_coe]; exact le_top
  obtain ⟨lamStar, hsp⟩ := Optimization.exists_isAugLagSaddlePoint_of_bounded_nhds
    hG_bot hG_conv hqual le_rfl le_rfl hcomp_min
  let lamRStar : EuclideanSpace ℝ (Fin n) := projL lamStar
  let lamTStar : EuclideanSpace ℝ (Fin n) := projR lamStar
  have hnorm : Matrix.toEuclideanLin Aᵀ lamRStar + lamTStar = 0 := by
    have hn := hsp.normal_eq
    rw [zero_smul, zero_add] at hn
    ext i
    have hi := congr_fun hn i
    simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, L, Pi.zero_apply] at hi
    rw [Fintype.sum_sum_type] at hi
    have hR : (∑ j : Fin n, lamStar (Sum.inl j) * A j i) =
        Matrix.toEuclideanLin Aᵀ lamRStar i := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, lamRStar,
        projL]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hT : (∑ j : Fin n, lamStar (Sum.inr j) *
        (1 : Matrix (Fin n) (Fin n) ℝ) j i) = lamTStar i := by
      simp [Matrix.one_apply, lamTStar, projR]
    simpa [hR, hT] using hi
  have hsub_all := hsp.mem_subdifferential hG_bot hG_conv
  rw [TauCeti.mem_subdifferential_iff] at hsub_all
  have hdot_split : ∀ (u v : (Fin n ⊕ Fin n) → ℝ),
      dotProduct u v = ⟪projL u, projL v⟫_ℝ + ⟪projR u, projR v⟫_ℝ := fun u v ↦ by
    rw [dotProduct, Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp [projL, projR, mul_comm]
  have hprojL_sub : ∀ u v, projL (u - v) = projL u - projL v := fun _ _ ↦ rfl
  have hprojR_sub : ∀ u v, projR (u - v) = projR u - projR v := fun _ _ ↦ rfl
  have hsubg : ∀ t : EuclideanSpace ℝ (Fin n),
      redFunctional f xStar + ⟪lamTStar, t - xStar⟫_ℝ ≤ redFunctional f t := fun t ↦ by
    let y' : (Fin n ⊕ Fin n) → ℝ := Sum.elim (Matrix.toEuclideanLin A xStar).ofLp t.ofLp
    have hy'L : projL y' = Matrix.toEuclideanLin A xStar := by ext i; simp [projL, y']
    have hy'R : projR y' = t := by ext i; simp [projR, y']
    have hdiffL : projL (y' - L *ᵥ xStar.ofLp) = 0 := by
      rw [hprojL_sub, hy'L, (hL_mulVec xStar).1, sub_self]
    have hdiffR : projR (y' - L *ᵥ xStar.ofLp) = t - xStar := by
      rw [hprojR_sub, hy'R, (hL_mulVec xStar).2]
    have hle := hsub_all.2.2 y'
    rw [Optimization.dotPairing_apply, hdot_split, hdiffL, hdiffR, inner_zero_left, zero_add,
      show projR lamStar = lamTStar from rfl] at hle
    simp only [G, (hL_mulVec xStar).1, (hL_mulVec xStar).2, hy'L, hy'R,
      ballIndicator_of_mem ((isCredMin_iff A b f δ xStar).mp hmin).1, zero_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    simpa only [real_inner_comm] using hle
  have hcone : ∀ y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))),
      ⟪lamRStar, y - (Matrix.toEuclideanLin A xStar - b)⟫_ℝ ≤ 0 := fun y hy ↦ by
    let y' : (Fin n ⊕ Fin n) → ℝ := Sum.elim (y + b).ofLp xStar.ofLp
    have hy'L : projL y' = y + b := by ext i; simp [projL, y']
    have hy'R : projR y' = xStar := by ext i; simp [projR, y']
    have hdiffL : projL (y' - L *ᵥ xStar.ofLp) = y - (Matrix.toEuclideanLin A xStar - b) := by
      rw [hprojL_sub, hy'L, (hL_mulVec xStar).1]; abel
    have hdiffR : projR (y' - L *ᵥ xStar.ofLp) = 0 := by
      rw [hprojR_sub, hy'R, (hL_mulVec xStar).2, sub_self]
    have hle := hsub_all.2.2 y'
    rw [Optimization.dotPairing_apply, hdot_split, hdiffL, hdiffR, inner_zero_left, add_zero,
      show projL lamStar = lamRStar from rfl] at hle
    simp only [G, (hL_mulVec xStar).1, (hL_mulVec xStar).2, hy'L, hy'R,
      ballIndicator_of_mem ((isCredMin_iff A b f δ xStar).mp hmin).1, zero_add,
      show y + b - b = y by abel, hy, ballIndicator_of_mem, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    rw [real_inner_comm]; linarith
  exact ⟨lamTStar, lamRStar,
    (isCredAugLagSaddlePoint_iff_kkt A b hβr hβt hconv xStar
      (Matrix.toEuclideanLin A xStar - b) xStar lamTStar lamRStar).mpr
      ⟨rfl, ((isCredMin_iff A b f δ xStar).mp hmin).1, rfl, hnorm, hsubg, hcone⟩⟩

/-- Combined Weierstrass + Slater existence theorem for CRED KKT saddle points: if `A` is
injective, `f` is continuous with convex `redFunctional f`, `0 ≤ δ`, `0 ≤ β_r, β_t`, and Slater's
condition holds, then CRED has a constrained minimizer `xStar` admitting an
`IsCredAugLagSaddlePoint`. -/
theorem exists_isCredAugLagSaddlePoint_of_injective_of_slater {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) (b : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    (hconv : ConvexOn ℝ Set.univ (redFunctional f)) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 ≤ β_r)
    (hβt : 0 ≤ β_t)
    (hslater : ∃ x₀ : EuclideanSpace ℝ (Fin n), ‖Matrix.toEuclideanLin A x₀ - b‖ ^ 2 < δ) :
    ∃ xStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n),
      IsCredMin A b f δ xStar ∧
      IsCredAugLagSaddlePoint A b f δ β_r β_t xStar
        (Matrix.toEuclideanLin A xStar - b) xStar lamTStar lamRStar := by
  obtain ⟨xStar, hxStar⟩ := exists_isCredMin_of_continuous_of_injective hA b hf hδ
  obtain ⟨lamTStar, lamRStar, hsaddle⟩ :=
    exists_isCredAugLagSaddlePoint_of_slater A b hf hconv hβr hβt hxStar hslater
  exact ⟨xStar, lamTStar, lamRStar, hxStar, hsaddle⟩

/-- **Sharpness of Slater's condition for KKT saddle points** (`Fin 2`): for `A = diag(1, 0)`,
`b = e₀ + e₁`, `δ = 1`, and smooth homogeneous `0`-Lipschitz denoiser `f = 0`, `xStar = e₀` is a
CRED minimizer (`IsCredMin`) and `redFunctional f` is strongly convex, yet Slater's condition fails
and no KKT saddle point exists at `e₀` for any `0 ≤ β_r, β_t`. -/
theorem exists_not_isCredAugLagSaddlePoint_slater_failure_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let b : EuclideanSpace ℝ (Fin 2) := e0 + e1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    let δ : ℝ := 1
    ContDiff ℝ ⊤ f ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), IsLocallyHomogeneousAt f x) ∧
    LipschitzWith 1 f ∧
    ConvexOn ℝ Set.univ (redFunctional f) ∧
    IsCredMin A b f δ e0 ∧
    (¬ ∃ x₀ : EuclideanSpace ℝ (Fin 2), ‖Matrix.toEuclideanLin A x₀ - b‖ ^ 2 < δ) ∧
    ∀ {β_r β_t : ℝ}, 0 ≤ β_r → 0 ≤ β_t →
      ¬ ∃ rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin 2),
        IsCredAugLagSaddlePoint A b f δ β_r β_t e0 rStar tStar lamTStar lamRStar := by
  intro A e0 e1 b f δ
  have hlip : LipschitzWith 1 f := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by simp [f]
  have hred : ∀ x : EuclideanSpace ℝ (Fin 2), redFunctional f x = (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
    fun x ↦ by rw [redFunctional_def]; simp [f]
  have hconv : ConvexOn ℝ Set.univ (redFunctional f) :=
    convexOn_redFunctional_of_lipschitzWith_one (Df := fun _ ↦ 0)
      (fun x ↦ hasFDerivAt_const 0 x) (fun x ↦ ⟨1, zero_lt_one, fun c _ ↦ by simp [f]⟩)
      (fun _ u v ↦ by simp) hlip
  have hAx : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖Matrix.toEuclideanLin A x - b‖ ^ 2 = (x 0 - 1) ^ 2 + 1 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [A, b, e0, e1, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, EuclideanSpace.single,
      Real.norm_eq_abs, sq_abs]
  have hmin : IsCredMin A b f δ e0 := by
    rw [isCredMin_iff]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [hAx]; simp [e0, δ, EuclideanSpace.single]
    · have hy0 : y 0 = 1 := by
        have hy0_sq : (y 0 - 1) ^ 2 ≤ 0 := by rw [hAx] at hy; dsimp [δ] at hy; linarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hy0_sq (sq_nonneg _)))
      rw [hred e0, hred y, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [e0, EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero, Real.norm_eq_abs, sq_abs, hy0]
      nlinarith [sq_nonneg (y 1)]
  refine ⟨contDiff_const, fun x ↦ ⟨1, zero_lt_one, fun c _ ↦ by simp [f]⟩, hlip, hconv,
    hmin, fun ⟨x₀, hx₀⟩ ↦ ?_, fun hβr hβt ⟨rStar, tStar, lamTStar, lamRStar, hsaddle⟩ ↦ ?_⟩
  · rw [hAx] at hx₀; dsimp [δ] at hx₀; linarith [sq_nonneg (x₀ 0 - 1)]
  · obtain ⟨hr_eq, _, ht_eq, hstat, hsubg, hcone⟩ :=
      (isCredAugLagSaddlePoint_iff_kkt A b hβr hβt hconv e0 rStar tStar lamTStar lamRStar).mp
        hsaddle
    have hrStar_eq : rStar = -e1 := by
      rw [hr_eq]; ext i; fin_cases i <;>
        simp [A, b, e0, e1, Matrix.toLpLin_apply, EuclideanSpace.single]
    have hlamT_eq : lamTStar = e0 := by
      let v := lamTStar - e0
      have hv := hsubg (e0 + v)
      rw [← ht_eq, add_sub_cancel_left, hred e0, hred (e0 + v), norm_add_sq_real] at hv
      have hsub_le : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ 0 := by
        have hvv : ⟪lamTStar, v⟫_ℝ - ⟪e0, v⟫_ℝ = ‖v‖ ^ 2 := by
          rw [← inner_sub_left, real_inner_self_eq_norm_sq]
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith)
        (sq_nonneg _))))
    have hlamR0 : lamRStar 0 = 0 := by
      by_contra h0
      let d : ℝ := if 0 < lamRStar 0 then 1 else -1
      let ε : ℝ := min 1 (|lamRStar 0| / (2 * (|lamRStar 1| + 1)))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (abs_pos.mpr h0) (by positivity))
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d * ε, -1 + ε ^ 2]
      have hy_mem : y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [mem_discrepancyBall_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [y, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_pow, show d ^ 2 = 1 by dsimp [d]; split_ifs <;> norm_num, one_mul, δ]
        have hpow4 : ε ^ 4 ≤ ε ^ 2 := by
          have h1 : ε ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ε]
        nlinarith [sq_nonneg ε]
      have hc := hcone y hy_mem
      rw [hrStar_eq, sub_neg_eq_add, PiLp.inner_apply, Fin.sum_univ_two] at hc
      have hc0 : (y + e1) 0 = d * ε := by
        simp [y, e1, EuclideanSpace.single]
      have hc1 : (y + e1) 1 = ε ^ 2 := by
        simp [y, e1, EuclideanSpace.single]
      rw [hc0, hc1, Real.inner_apply, Real.inner_apply] at hc
      have hprod : d * lamRStar 0 = |lamRStar 0| := by
        dsimp [d]; split_ifs with hlt
        · rw [one_mul, abs_of_pos hlt]
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hlt) h0)]; ring
      have hinner_eq : lamRStar 0 * (d * ε) + lamRStar 1 * ε ^ 2 =
          (|lamRStar 0| + lamRStar 1 * ε) * ε := by
        linear_combination ε * hprod
      rw [hinner_eq] at hc
      have hc_div : |lamRStar 0| + lamRStar 1 * ε ≤ 0 := nonpos_of_mul_nonpos_left hc hε_pos
      have h1 : lamRStar 1 * ε ≥ -(|lamRStar 1| * ε) := by
        nlinarith [neg_le_abs (lamRStar 1)]
      have h2 : ε * (2 * (|lamRStar 1| + 1)) ≤ |lamRStar 0| :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|lamRStar 1| + 1))).mp (min_le_right _ _)
      have h3 : |lamRStar 1| * ε ≤ |lamRStar 0| / 2 := by nlinarith
      linarith [abs_pos.mpr h0]
    have hA_trans : Matrix.toEuclideanLin Aᵀ lamRStar 0 = lamRStar 0 := by
      simp [A, Matrix.toLpLin_apply, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
    have hc1' : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hstat
    rw [PiLp.add_apply, hA_trans, hlamR0, zero_add, hlamT_eq, hc1', PiLp.zero_apply] at hc0
    exact one_ne_zero hc0

end SlaterExistence

/-! ### 2. Lyapunov descent and full-sequence CRED ADMM convergence -/

section Convergence

variable {n : ℕ}

/-- Scaled two-block ADMM Lyapunov energy relative to `(rStar, tStar, lamTStar, lamRStar)`:
`(1 / β_r) ‖λ_r - λ_r*‖² + β_r ‖r - r*‖² + (1 / β_t) ‖λ_t - λ_t*‖² + β_t ‖t - t*‖²`. -/
def credLyapunov (β_r β_t : ℝ)
    (rStar tStar lamTStar lamRStar r t lamT lamR : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / β_r) * ‖lamR - lamRStar‖ ^ 2 + β_r * ‖r - rStar‖ ^ 2 +
    (1 / β_t) * ‖lamT - lamTStar‖ ^ 2 + β_t * ‖t - tStar‖ ^ 2

theorem credLyapunov_def (β_r β_t : ℝ)
    (rStar tStar lamTStar lamRStar r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credLyapunov β_r β_t rStar tStar lamTStar lamRStar r t lamT lamR =
      (1 / β_r) * ‖lamR - lamRStar‖ ^ 2 + β_r * ‖r - rStar‖ ^ 2 +
        (1 / β_t) * ‖lamT - lamTStar‖ ^ 2 + β_t * ‖t - tStar‖ ^ 2 := rfl

/-- Nonnegativity of `credLyapunov` when `0 ≤ β_r` and `0 ≤ β_t`. -/
theorem credLyapunov_nonneg {β_r β_t : ℝ} (hβr : 0 ≤ β_r) (hβt : 0 ≤ β_t)
    (rStar tStar lamTStar lamRStar r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    0 ≤ credLyapunov β_r β_t rStar tStar lamTStar lamRStar r t lamT lamR := by
  rw [credLyapunov_def]; positivity

/-- Positive-definiteness of `credLyapunov` when `0 < β_r` and `0 < β_t`. -/
theorem credLyapunov_eq_zero_iff {β_r β_t : ℝ} (hβr : 0 < β_r) (hβt : 0 < β_t)
    (rStar tStar lamTStar lamRStar r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    credLyapunov β_r β_t rStar tStar lamTStar lamRStar r t lamT lamR = 0 ↔
      r = rStar ∧ t = tStar ∧ lamT = lamTStar ∧ lamR = lamRStar := by
  rw [credLyapunov_def]
  have h1 : 0 ≤ (1 / β_r) * ‖lamR - lamRStar‖ ^ 2 := by positivity
  have h2 : 0 ≤ β_r * ‖r - rStar‖ ^ 2 := by positivity
  have h3 : 0 ≤ (1 / β_t) * ‖lamT - lamTStar‖ ^ 2 := by positivity
  have h4 : 0 ≤ β_t * ‖t - tStar‖ ^ 2 := by positivity
  constructor
  · intro h0
    have hlR : ‖lamR - lamRStar‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (one_div_pos.mpr hβr).ne'
    have hr : ‖r - rStar‖ ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hβr.ne'
    have hlT : ‖lamT - lamTStar‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (one_div_pos.mpr hβt).ne'
    have ht : ‖t - tStar‖ ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hβt.ne'
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hr)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hlT)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hlR))⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp

private lemma credLyapunov_component_le {β_r β_t : ℝ} (hβr : 0 ≤ β_r) (hβt : 0 ≤ β_t)
    (rStar tStar lamTStar lamRStar r t lamT lamR : EuclideanSpace ℝ (Fin n)) :
    (1 / β_r) * ‖lamR - lamRStar‖ ^ 2 ≤
      credLyapunov β_r β_t rStar tStar lamTStar lamRStar r t lamT lamR ∧
    β_r * ‖r - rStar‖ ^ 2 ≤
      credLyapunov β_r β_t rStar tStar lamTStar lamRStar r t lamT lamR ∧
    (1 / β_t) * ‖lamT - lamTStar‖ ^ 2 ≤
      credLyapunov β_r β_t rStar tStar lamTStar lamRStar r t lamT lamR ∧
    β_t * ‖t - tStar‖ ^ 2 ≤
      credLyapunov β_r β_t rStar tStar lamTStar lamRStar r t lamT lamR := by
  rw [credLyapunov_def]
  have h1 : 0 ≤ (1 / β_r) * ‖lamR - lamRStar‖ ^ 2 := by positivity
  have h2 : 0 ≤ β_r * ‖r - rStar‖ ^ 2 := by positivity
  have h3 : 0 ≤ (1 / β_t) * ‖lamT - lamTStar‖ ^ 2 := by positivity
  have h4 : 0 ≤ β_t * ‖t - tStar‖ ^ 2 := by positivity
  exact ⟨by linarith only [h2, h3, h4], by linarith only [h1, h3, h4],
    by linarith only [h1, h2, h4], by linarith only [h1, h2, h3]⟩

private lemma credLyapunov_diff_ineq (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0} (hf : LipschitzWith K f)
    {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r) (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t)
    (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    let s' := credExactStep A b f hf δ β_r hβt hK s
    let er := Matrix.toEuclideanLin A s'.1 - b - s'.2.1
    let et := s'.1 - s'.2.2.1
    credLyapunov β_r β_t rStar tStar lamTStar lamRStar s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2 +
      β_r * ‖er‖ ^ 2 + β_r * ‖s'.2.1 - s.2.1‖ ^ 2 +
      β_t * ‖et‖ ^ 2 + β_t * ‖s'.2.2.1 - s.2.2.1‖ ^ 2 +
      2 * β_r * ⟪s'.2.1 - s.2.1, er⟫_ℝ + 2 * β_t * ⟪s'.2.2.1 - s.2.2.1, et⟫_ℝ ≤
      credLyapunov β_r β_t rStar tStar lamTStar lamRStar s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
  intro s' er et
  obtain ⟨hr_eq, hr_mem, ht_eq, hstat, hsubg, hcone⟩ :=
    (isCredAugLagSaddlePoint_iff_kkt A b hβr.le hβt.le hconv
      xStar rStar tStar lamTStar lamRStar).mp hsaddle
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)).mp hconv
  have hmono_r : 0 ≤ ⟪s'.2.2.2.2 - lamRStar, s'.2.1 - rStar⟫_ℝ := by
    have h1 := credExactStep_lamR_normal A b f hf hδ hβr hβt hK s hr_mem
    have h2 := hcone s'.2.1 (credExactStep_r_mem A b f hf hδ β_r hβt hK s)
    rw [show rStar - s'.2.1 = -(s'.2.1 - rStar) by abel, inner_neg_right] at h1
    rw [inner_sub_left]; linarith
  have hmono_t : 0 ≤ ⟪s'.2.2.2.1 - lamTStar, s'.2.2.1 - tStar⟫_ℝ := by
    have h1 : redFunctional f s'.2.2.1 + ⟪s'.2.2.2.1, tStar - s'.2.2.1⟫_ℝ ≤
        redFunctional f tStar := by
      rw [credExactStep_lamT_eq_sub_f A b f hf δ β_r hβt hK s]
      exact htan s'.2.2.1 (mem_univ _) tStar (mem_univ _)
    have h2 := hsubg s'.2.2.1
    rw [show tStar - s'.2.2.1 = -(s'.2.2.1 - tStar) by abel, inner_neg_right] at h1
    rw [inner_sub_left]; linarith
  have hx_inner :
      ⟪s'.2.2.2.2 - lamRStar, Matrix.toEuclideanLin A (s'.1 - xStar)⟫_ℝ +
        ⟪s'.2.2.2.1 - lamTStar, s'.1 - xStar⟫_ℝ =
      -β_r * ⟪s'.2.1 - s.2.1, Matrix.toEuclideanLin A (s'.1 - xStar)⟫_ℝ -
        β_t * ⟪s'.2.2.1 - s.2.2.1, s'.1 - xStar⟫_ℝ := by
    have hst := credExactStep_dual_stationarity A b f hf δ hβr hβt hK s
    have hdiff_eq : Matrix.toEuclideanLin Aᵀ (s'.2.2.2.2 - lamRStar) + (s'.2.2.2.1 - lamTStar) =
        β_r • Matrix.toEuclideanLin Aᵀ (s.2.1 - s'.2.1) + β_t • (s.2.2.1 - s'.2.2.1) := by
      rw [map_sub, ← hst, show Matrix.toEuclideanLin Aᵀ s'.2.2.2.2 -
        Matrix.toEuclideanLin Aᵀ lamRStar + (s'.2.2.2.1 - lamTStar) =
        (Matrix.toEuclideanLin Aᵀ s'.2.2.2.2 + s'.2.2.2.1) -
          (Matrix.toEuclideanLin Aᵀ lamRStar + lamTStar) by abel, hstat, sub_zero]
    have hd := congrArg (fun v ↦ ⟪v, s'.1 - xStar⟫_ℝ) hdiff_eq
    rw [inner_add_left, inner_add_left, inner_toEuclideanLin_transpose, real_inner_smul_left,
      real_inner_smul_left, inner_toEuclideanLin_transpose,
      show s.2.1 - s'.2.1 = -(s'.2.1 - s.2.1) by abel,
      show s.2.2.1 - s'.2.2.1 = -(s'.2.2.1 - s.2.2.1) by abel,
      inner_neg_left, inner_neg_left] at hd
    linarith
  have hsplit_er : Matrix.toEuclideanLin A (s'.1 - xStar) = er + (s'.2.1 - rStar) := by
    rw [map_sub, hr_eq]; dsimp only [er]; abel
  have hsplit_et : s'.1 - xStar = et + (s'.2.2.1 - tStar) := by
    rw [ht_eq]; dsimp only [et]; abel
  have hlamR_sq : (1 / β_r) * ‖s.2.2.2.2 - lamRStar‖ ^ 2 =
      (1 / β_r) * ‖s'.2.2.2.2 - lamRStar‖ ^ 2 - 2 * ⟪s'.2.2.2.2 - lamRStar, er⟫_ℝ +
        β_r * ‖er‖ ^ 2 := by
    rw [show s.2.2.2.2 - lamRStar = (s'.2.2.2.2 - lamRStar) - β_r • er by
        change _ = (credDualUpdateR A b β_r s'.1 s'.2.1 s.2.2.2.2 - lamRStar) - β_r • er
        rw [credDualUpdateR_def]; dsimp only [er]; abel,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hβr.le, mul_pow]
    field_simp [hβr.ne']
  have hr_sq : β_r * ‖s.2.1 - rStar‖ ^ 2 =
      β_r * ‖s'.2.1 - rStar‖ ^ 2 - 2 * β_r * ⟪s'.2.1 - rStar, s'.2.1 - s.2.1⟫_ℝ +
        β_r * ‖s'.2.1 - s.2.1‖ ^ 2 := by
    rw [show s.2.1 - rStar = (s'.2.1 - rStar) - (s'.2.1 - s.2.1) by abel, norm_sub_sq_real]; ring
  have hlamT_sq : (1 / β_t) * ‖s.2.2.2.1 - lamTStar‖ ^ 2 =
      (1 / β_t) * ‖s'.2.2.2.1 - lamTStar‖ ^ 2 - 2 * ⟪s'.2.2.2.1 - lamTStar, et⟫_ℝ +
        β_t * ‖et‖ ^ 2 := by
    rw [show s.2.2.2.1 - lamTStar = (s'.2.2.2.1 - lamTStar) - β_t • et by
        change _ = (credDualUpdateT β_t s'.1 s'.2.2.1 s.2.2.2.1 - lamTStar) - β_t • et
        rw [credDualUpdateT_def]; dsimp only [et]; abel,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hβt.le, mul_pow]
    field_simp [hβt.ne']
  have ht_sq : β_t * ‖s.2.2.1 - tStar‖ ^ 2 =
      β_t * ‖s'.2.2.1 - tStar‖ ^ 2 - 2 * β_t * ⟪s'.2.2.1 - tStar, s'.2.2.1 - s.2.2.1⟫_ℝ +
        β_t * ‖s'.2.2.1 - s.2.2.1‖ ^ 2 := by
    rw [show s.2.2.1 - tStar = (s'.2.2.1 - tStar) - (s'.2.2.1 - s.2.2.1) by abel,
      norm_sub_sq_real]
    ring
  rw [hsplit_er, hsplit_et, inner_add_right, inner_add_right, inner_add_right, inner_add_right]
    at hx_inner
  have hc_r : ⟪s'.2.1 - rStar, s'.2.1 - s.2.1⟫_ℝ = ⟪s'.2.1 - s.2.1, s'.2.1 - rStar⟫_ℝ :=
    real_inner_comm _ _
  have hc_t : ⟪s'.2.2.1 - tStar, s'.2.2.1 - s.2.2.1⟫_ℝ =
      ⟪s'.2.2.1 - s.2.2.1, s'.2.2.1 - tStar⟫_ℝ := real_inner_comm _ _
  rw [credLyapunov_def, credLyapunov_def, hlamR_sq, hr_sq, hlamT_sq, ht_sq, hc_r, hc_t]
  linarith

/-- One-step unconditional Fejér monotonicity of `credLyapunov` along `credExactStep`, valid from
any initial state `s`. -/
theorem credLyapunov_credExactStep_add_le (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    let s' := credExactStep A b f hf δ β_r hβt hK s
    credLyapunov β_r β_t rStar tStar lamTStar lamRStar s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2 +
      β_r * ‖Matrix.toEuclideanLin A s'.1 - b - s.2.1‖ ^ 2 +
      β_t * ‖s'.1 - s.2.2.1‖ ^ 2 ≤
      credLyapunov β_r β_t rStar tStar lamTStar lamRStar s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
  intro s'
  have hbase := credLyapunov_diff_ineq A b hf hδ hβr hβt hK hconv hg hsaddle s
  have hbr : β_r * ‖Matrix.toEuclideanLin A s'.1 - b - s.2.1‖ ^ 2 =
      β_r * ‖Matrix.toEuclideanLin A s'.1 - b - s'.2.1‖ ^ 2 + β_r * ‖s'.2.1 - s.2.1‖ ^ 2 +
      2 * β_r * ⟪s'.2.1 - s.2.1, Matrix.toEuclideanLin A s'.1 - b - s'.2.1⟫_ℝ := by
    rw [show Matrix.toEuclideanLin A s'.1 - b - s.2.1 =
        (s'.2.1 - s.2.1) + (Matrix.toEuclideanLin A s'.1 - b - s'.2.1) by abel, norm_add_sq_real]
    ring
  have hbt : β_t * ‖s'.1 - s.2.2.1‖ ^ 2 =
      β_t * ‖s'.1 - s'.2.2.1‖ ^ 2 + β_t * ‖s'.2.2.1 - s.2.2.1‖ ^ 2 +
      2 * β_t * ⟪s'.2.2.1 - s.2.2.1, s'.1 - s'.2.2.1⟫_ℝ := by
    rw [show s'.1 - s.2.2.1 = (s'.2.2.1 - s.2.2.1) + (s'.1 - s'.2.2.1) by abel, norm_add_sq_real]
    ring
  linarith

private lemma credLyapunov_step_le (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    let s' := credExactStep A b f hf δ β_r hβt hK s
    credLyapunov β_r β_t rStar tStar lamTStar lamRStar s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2 ≤
      credLyapunov β_r β_t rStar tStar lamTStar lamRStar s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
  have h := credLyapunov_credExactStep_add_le A b hf hδ hβr hβt hK hconv hg hsaddle s
  have h1 : 0 ≤ β_r * ‖Matrix.toEuclideanLin A (credExactStep A b f hf δ β_r hβt hK s).1 - b -
      s.2.1‖ ^ 2 := by positivity
  have h2 : 0 ≤ β_t * ‖(credExactStep A b f hf δ β_r hβt hK s).1 - s.2.2.1‖ ^ 2 := by positivity
  linarith

/-- **Fundamental ADMM Fejér contraction inequality** when `s` satisfies the post-step normal-cone
and RED-gradient optimality conditions (automatically true at all iterates `k ≥ 1`). -/
theorem credLyapunov_credExactStep_add_residuals_le (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    {s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hr_mem : s.2.1 ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))))
    (hlamR : ∀ y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))),
      ⟪s.2.2.2.2, y - s.2.1⟫_ℝ ≤ 0)
    (hlamT : s.2.2.2.1 = s.2.2.1 - f s.2.2.1) :
    let s' := credExactStep A b f hf δ β_r hβt hK s
    credLyapunov β_r β_t rStar tStar lamTStar lamRStar s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2 +
      β_r * ‖Matrix.toEuclideanLin A s'.1 - b - s'.2.1‖ ^ 2 + β_r * ‖s'.2.1 - s.2.1‖ ^ 2 +
      β_t * ‖s'.1 - s'.2.2.1‖ ^ 2 + β_t * ‖s'.2.2.1 - s.2.2.1‖ ^ 2 ≤
      credLyapunov β_r β_t rStar tStar lamTStar lamRStar s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
  intro s'
  have hbase := credLyapunov_diff_ineq A b hf hδ hβr hβt hK hconv hg hsaddle s
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)).mp hconv
  have hr_cross : 0 ≤ ⟪s'.2.1 - s.2.1, Matrix.toEuclideanLin A s'.1 - b - s'.2.1⟫_ℝ := by
    have h1 := credExactStep_lamR_normal A b f hf hδ hβr hβt hK s hr_mem
    have h2 := hlamR s'.2.1 (credExactStep_r_mem A b f hf hδ β_r hβt hK s)
    rw [show s.2.1 - s'.2.1 = -(s'.2.1 - s.2.1) by abel, inner_neg_right] at h1
    have hmono : 0 ≤ ⟪s'.2.2.2.2 - s.2.2.2.2, s'.2.1 - s.2.1⟫_ℝ := by rw [inner_sub_left]; linarith
    have hlam : s'.2.2.2.2 - s.2.2.2.2 =
        β_r • (Matrix.toEuclideanLin A s'.1 - b - s'.2.1) := by
      change credDualUpdateR A b β_r s'.1 s'.2.1 s.2.2.2.2 - s.2.2.2.2 = _
      rw [credDualUpdateR_def, add_sub_cancel_left]
    rw [hlam, real_inner_smul_left, real_inner_comm] at hmono
    exact nonneg_of_mul_nonneg_right hmono hβr
  have ht_cross : 0 ≤ ⟪s'.2.2.1 - s.2.2.1, s'.1 - s'.2.2.1⟫_ℝ := by
    have h1 : redFunctional f s'.2.2.1 + ⟪s'.2.2.2.1, s.2.2.1 - s'.2.2.1⟫_ℝ ≤
        redFunctional f s.2.2.1 := by
      rw [credExactStep_lamT_eq_sub_f A b f hf δ β_r hβt hK s]
      exact htan s'.2.2.1 (mem_univ _) s.2.2.1 (mem_univ _)
    have h2 : redFunctional f s.2.2.1 + ⟪s.2.2.2.1, s'.2.2.1 - s.2.2.1⟫_ℝ ≤
        redFunctional f s'.2.2.1 := by
      rw [hlamT]; exact htan s.2.2.1 (mem_univ _) s'.2.2.1 (mem_univ _)
    rw [show s.2.2.1 - s'.2.2.1 = -(s'.2.2.1 - s.2.2.1) by abel, inner_neg_right] at h1
    have hmono : 0 ≤ ⟪s'.2.2.2.1 - s.2.2.2.1, s'.2.2.1 - s.2.2.1⟫_ℝ := by
      rw [inner_sub_left]; linarith
    have hlam : s'.2.2.2.1 - s.2.2.2.1 = β_t • (s'.1 - s'.2.2.1) := by
      change credDualUpdateT β_t s'.1 s'.2.2.1 s.2.2.2.1 - s.2.2.2.1 = _
      rw [credDualUpdateT_def, add_sub_cancel_left]
    rw [hlam, real_inner_smul_left, real_inner_comm] at hmono
    exact nonneg_of_mul_nonneg_right hmono hβt
  nlinarith

/-- Monotonicity (`Antitone`) of `credLyapunov` along `credExactStep` iterates. -/
theorem antitone_credLyapunov_iterate (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k : ℕ ↦
      let sk := (credExactStep A b f hf δ β_r hβt hK)^[k] s₀
      credLyapunov β_r β_t rStar tStar lamTStar lamRStar sk.2.1 sk.2.2.1 sk.2.2.2.1 sk.2.2.2.2) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact credLyapunov_step_le A b hf hδ hβr hβt hK hconv hg hsaddle _

private lemma sum_range_le_div_of_step_cred {V g : ℕ → ℝ} {c v0 : ℝ} (hc : 0 < c)
    (hV0 : V 0 ≤ v0) (hVK : ∀ k, 0 ≤ V k) (hstep : ∀ k, V (k + 1) + c * g k ≤ V k) (K : ℕ) :
    ∑ k ∈ Finset.range K, g k ≤ v0 / c := by
  have htel : ∑ k ∈ Finset.range K, c * g k ≤ V 0 - V K := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ]; linarith only [ih, hstep K]
  rw [← Finset.mul_sum] at htel
  rw [le_div_iff₀ hc, mul_comm]
  linarith only [htel, hV0, hVK K]

/-- Summability of all four squared primal and step residuals along `credExactStep` iterates. -/
theorem summable_credExactStep_residuals (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Summable (fun k : ℕ ↦
      let sPrev := (credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀
      let sCur := (credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀
      ‖Matrix.toEuclideanLin A sCur.1 - b - sCur.2.1‖ ^ 2 + ‖sCur.2.1 - sPrev.2.1‖ ^ 2 +
        ‖sCur.1 - sCur.2.2.1‖ ^ 2 + ‖sCur.2.2.1 - sPrev.2.2.1‖ ^ 2) := by
  let T := credExactStep A b f hf δ β_r hβt hK
  let c : ℝ := min β_r β_t
  have hc : 0 < c := lt_min hβr hβt
  let V : ℕ → ℝ := fun k ↦
    let sk := T^[k + 1] s₀
    credLyapunov β_r β_t rStar tStar lamTStar lamRStar sk.2.1 sk.2.2.1 sk.2.2.2.1 sk.2.2.2.2
  have hV0 : V 0 ≤ credLyapunov β_r β_t rStar tStar lamTStar lamRStar
      s₀.2.1 s₀.2.2.1 s₀.2.2.2.1 s₀.2.2.2.2 := by
    simpa [V, T] using credLyapunov_step_le A b hf hδ hβr hβt hK hconv hg hsaddle s₀
  refine summable_of_sum_range_le
    (c := credLyapunov β_r β_t rStar tStar lamTStar lamRStar
      s₀.2.1 s₀.2.2.1 s₀.2.2.2.1 s₀.2.2.2.2 / c)
    (fun k ↦ by positivity) fun M ↦ sum_range_le_div_of_step_cred hc hV0
      (fun _ ↦ credLyapunov_nonneg hβr.le hβt.le _ _ _ _ _ _ _ _) (fun k ↦ ?_) M
  have hr_mem : (T^[k + 1] s₀).2.1 ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Function.iterate_succ_apply']; exact credExactStep_r_mem A b f hf hδ β_r hβt hK _
  have hlamR : ∀ y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))),
      ⟪(T^[k + 1] s₀).2.2.2.2, y - (T^[k + 1] s₀).2.1⟫_ℝ ≤ 0 := fun y hy ↦ by
    rw [Function.iterate_succ_apply']; exact credExactStep_lamR_normal A b f hf hδ hβr hβt hK _ hy
  have hlamT : (T^[k + 1] s₀).2.2.2.1 = (T^[k + 1] s₀).2.2.1 - f (T^[k + 1] s₀).2.2.1 := by
    rw [Function.iterate_succ_apply']; exact credExactStep_lamT_eq_sub_f A b f hf δ β_r hβt hK _
  have hstep := credLyapunov_credExactStep_add_residuals_le A b hf hδ hβr hβt hK hconv hg hsaddle
    hr_mem hlamR hlamT
  have hstep' : V (k + 1) + β_r * ‖Matrix.toEuclideanLin A (T^[k + 2] s₀).1 - b -
        (T^[k + 2] s₀).2.1‖ ^ 2 +
      β_r * ‖(T^[k + 2] s₀).2.1 - (T^[k + 1] s₀).2.1‖ ^ 2 +
      β_t * ‖(T^[k + 2] s₀).1 - (T^[k + 2] s₀).2.2.1‖ ^ 2 +
      β_t * ‖(T^[k + 2] s₀).2.2.1 - (T^[k + 1] s₀).2.2.1‖ ^ 2 ≤ V k := by
    simpa only [V, Function.iterate_succ_apply' T (k + 1) s₀] using hstep
  have hcr : c ≤ β_r := min_le_left _ _
  have hct : c ≤ β_t := min_le_right _ _
  dsimp only [T] at hstep'
  dsimp only
  have hc_le : c * (‖Matrix.toEuclideanLin A ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 -
        b - ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1‖ ^ 2 +
      ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.1‖ ^ 2 +
      ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1‖ ^ 2 +
      ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.2.1‖ ^ 2) ≤
      β_r * ‖Matrix.toEuclideanLin A ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 - b -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1‖ ^ 2 +
      β_r * ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.1‖ ^ 2 +
      β_t * ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1‖ ^ 2 +
      β_t * ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.2.1‖ ^ 2 := by
    nlinarith [sq_nonneg ‖Matrix.toEuclideanLin A
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 - b -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.2.1‖]
  linarith

private lemma tendsto_zero_of_sq_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} (h : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hsq : (fun k ↦ Real.sqrt (‖u k‖ ^ 2)) = fun k ↦ ‖u k‖ :=
    funext fun k ↦ Real.sqrt_sq (norm_nonneg (u k))
  have hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
    rw [← hsq]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma tendsto_zero_of_summable_cred_le {E : Type*} [NormedAddCommGroup E]
    (m : ℕ) {u : ℕ → E} {g : ℕ → ℝ} (hg : Summable g)
    (hle : ∀ k : ℕ, ‖u (k + m)‖ ^ 2 ≤ g k) : Tendsto u atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat m]
  exact tendsto_zero_of_sq_tendsto_zero
    (squeeze_zero (fun _ ↦ sq_nonneg _) hle hg.tendsto_atTop_zero)

/-- Convergence of the constraint residual `A x^k - b - r^k → 0` along `credExactStep`. -/
theorem tendsto_credExactStep_primal_residual_r_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦
      let sk := (credExactStep A b f hf δ β_r hβt hK)^[k] s₀
      Matrix.toEuclideanLin A sk.1 - b - sk.2.1) atTop (𝓝 0) :=
  tendsto_zero_of_summable_cred_le 2
    (summable_credExactStep_residuals A b hf hδ hβr hβt hK hconv hg hsaddle s₀) fun k ↦ by
    dsimp only; linarith [sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.2.1‖]

/-- Convergence of the splitting residual `x^k - t^k → 0` along `credExactStep`. -/
theorem tendsto_credExactStep_primal_residual_t_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦
      let sk := (credExactStep A b f hf δ β_r hβt hK)^[k] s₀
      sk.1 - sk.2.2.1) atTop (𝓝 0) :=
  tendsto_zero_of_summable_cred_le 2
    (summable_credExactStep_residuals A b hf hδ hβr hβt hK hconv hg hsaddle s₀) fun k ↦ by
    dsimp only; linarith [sq_nonneg ‖Matrix.toEuclideanLin A
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 - b -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.2.1‖]

private lemma tendsto_credExactStep_diff_r_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦
      ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k] s₀).2.1) atTop (𝓝 0) :=
  tendsto_zero_of_summable_cred_le 1
    (summable_credExactStep_residuals A b hf hδ hβr hβt hK hconv hg hsaddle s₀) fun k ↦ by
    dsimp only; rw [show k + 1 + 1 = k + 2 by omega]
    linarith [sq_nonneg ‖Matrix.toEuclideanLin A
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 - b -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.2.1‖]

private lemma tendsto_credExactStep_diff_t_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦
      ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k] s₀).2.2.1) atTop (𝓝 0) :=
  tendsto_zero_of_summable_cred_le 1
    (summable_credExactStep_residuals A b hf hδ hβr hβt hK hconv hg hsaddle s₀) fun k ↦ by
    dsimp only; rw [show k + 1 + 1 = k + 2 by omega]
    linarith [sq_nonneg ‖Matrix.toEuclideanLin A
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 - b -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).2.1‖,
      sq_nonneg ‖((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k + 2] s₀).2.2.1‖]

/-- Convergence of the primal step difference `x^{k+1} - x^k → 0` along `credExactStep`
(governing the relative-difference stopping test `ImageMetrics.relativeDiffStopping`). -/
theorem tendsto_credExactStep_diff_x_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦
      ((credExactStep A b f hf δ β_r hβt hK)^[k + 1] s₀).1 -
        ((credExactStep A b f hf δ β_r hβt hK)^[k] s₀).1) atTop (𝓝 0) := by
  let T := credExactStep A b f hf δ β_r hβt hK
  have ht := tendsto_credExactStep_primal_residual_t_zero A b hf hδ hβr hβt hK hconv hg hsaddle s₀
  have hts : Tendsto (fun k ↦ (T^[k + 1] s₀).1 - (T^[k + 1] s₀).2.2.1) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr ht
  have hdt := tendsto_credExactStep_diff_t_zero A b hf hδ hβr hβt hK hconv hg hsaddle s₀
  have hid : (fun k : ℕ ↦ (T^[k + 1] s₀).1 - (T^[k] s₀).1) =
      fun k ↦ ((T^[k + 1] s₀).1 - (T^[k + 1] s₀).2.2.1) +
        ((T^[k + 1] s₀).2.2.1 - (T^[k] s₀).2.2.1) - ((T^[k] s₀).1 - (T^[k] s₀).2.2.1) := by
    ext k i; simp
  rw [hid]
  simpa only [add_zero, sub_zero] using (hts.add hdt).sub ht

private lemma norm_sub_le_sqrt_div_of_mul_sq_le {E : Type*} [NormedAddCommGroup E] {c V0 : ℝ}
    (hc : 0 < c) (hV0 : 0 ≤ V0) {x x₀ : E} (hle : c * ‖x - x₀‖ ^ 2 ≤ V0) :
    ‖x‖ ≤ ‖x₀‖ + Real.sqrt (V0 / c) := by
  have hdiff : ‖x - x₀‖ ≤ Real.sqrt (V0 / c) := by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (div_nonneg hV0 hc.le), le_div_iff₀ hc]
    linarith
  exact (norm_le_insert' x x₀).trans (add_le_add_right hdiff _)

private lemma tendsto_of_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E] {V : ℕ → ℝ}
    (hV : Tendsto V atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) {u : ℕ → E} {u₀ : E}
    (hle : ∀ k, c * ‖u k - u₀‖ ^ 2 ≤ V k) : Tendsto u atTop (𝓝 u₀) := by
  have hdiv : Tendsto (fun k ↦ V k / c) atTop (𝓝 0) := by
    simpa only [zero_div] using hV.div_const c
  have hsq : Tendsto (fun k ↦ ‖u k - u₀‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ (le_div_iff₀ hc).mpr ((mul_comm _ c).trans_le (hle k))) hdiv
  simpa only [sub_add_cancel, zero_add] using (tendsto_zero_of_sq_tendsto_zero hsq).add_const u₀

/-- **Full-sequence CRED ADMM convergence theorem** (`method.tex`, line 57): whenever a KKT
saddle point exists (`0 ≤ δ`, `0 < β_r`, `0 < β_t`, `K < 1 + β_t`, convex `redFunctional f`, and
RED gradient identity), the `credExactStep` sequence from any initial state `s₀` converges as a
full sequence to a KKT saddle point `(xInf, rInf, tInf, lamTInf, lamRInf)`, `xInf` solves
`\label{eq:constrained}` (`IsCredMin A b f δ xInf`), and the objective values converge to
`redFunctional f xInf`. -/
theorem exists_tendsto_credExactStep_of_isCredAugLagSaddlePoint (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} (hf : LipschitzWith K f) {δ β_r β_t : ℝ} (hδ : 0 ≤ δ) (hβr : 0 < β_r)
    (hβt : 0 < β_t) (hK : (K : ℝ) < 1 + β_t) (hconv : ConvexOn ℝ Set.univ (redFunctional f))
    (hg : ∀ z, HasGradientAt (redFunctional f) (z - f z) z)
    {xStar rStar tStar lamTStar lamRStar : EuclideanSpace ℝ (Fin n)}
    (hsaddle : IsCredAugLagSaddlePoint A b f δ β_r β_t xStar rStar tStar lamTStar lamRStar)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ∃ xInf rInf tInf lamTInf lamRInf : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦ (credExactStep A b f hf δ β_r hβt hK)^[k] s₀) atTop
        (𝓝 (xInf, rInf, tInf, lamTInf, lamRInf)) ∧
      Tendsto (fun k : ℕ ↦
        redFunctional f ((credExactStep A b f hf δ β_r hβt hK)^[k] s₀).1) atTop
        (𝓝 (redFunctional f xInf)) ∧
      IsCredAugLagSaddlePoint A b f δ β_r β_t xInf rInf tInf lamTInf lamRInf ∧
      IsCredSplitMin A b f δ xInf tInf rInf ∧
      IsCredMin A b f δ xInf := by
  let T := credExactStep A b f hf δ β_r hβt hK
  let s : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun k ↦ T^[k] s₀
  let u : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) := fun k ↦ (s k).2
  let V0 : ℝ := credLyapunov β_r β_t rStar tStar lamTStar lamRStar
    s₀.2.1 s₀.2.2.1 s₀.2.2.2.1 s₀.2.2.2.2
  have hV0_nn : 0 ≤ V0 := credLyapunov_nonneg hβr.le hβt.le _ _ _ _ _ _ _ _
  have hanti := antitone_credLyapunov_iterate A b hf hδ hβr hβt hK hconv hg hsaddle s₀
  have hVk_le : ∀ k : ℕ, credLyapunov β_r β_t rStar tStar lamTStar lamRStar
      (s k).2.1 (s k).2.2.1 (s k).2.2.2.1 (s k).2.2.2.2 ≤ V0 := fun k ↦
    @hanti 0 k (Nat.zero_le k)
  let R : ℝ := ‖rStar‖ + Real.sqrt (V0 / β_r) + ‖tStar‖ + Real.sqrt (V0 / β_t) +
    ‖lamTStar‖ + Real.sqrt (V0 / (1 / β_t)) + ‖lamRStar‖ + Real.sqrt (V0 / (1 / β_r)) + 1
  have hbdd_u : ∀ k : ℕ, u k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) R :=
    fun k ↦ by
      have hcomp := credLyapunov_component_le hβr.le hβt.le rStar tStar lamTStar lamRStar
        (s k).2.1 (s k).2.2.1 (s k).2.2.2.1 (s k).2.2.2.2
      have hnr := norm_sub_le_sqrt_div_of_mul_sq_le hβr hV0_nn (hcomp.2.1.trans (hVk_le k))
      have hnt := norm_sub_le_sqrt_div_of_mul_sq_le hβt hV0_nn (hcomp.2.2.2.trans (hVk_le k))
      have hnlt := norm_sub_le_sqrt_div_of_mul_sq_le (one_div_pos.mpr hβt) hV0_nn
        (hcomp.2.2.1.trans (hVk_le k))
      have hnlr := norm_sub_le_sqrt_div_of_mul_sq_le (one_div_pos.mpr hβr) hV0_nn
        (hcomp.1.trans (hVk_le k))
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [u, Prod.norm_def, max_le_iff]
      refine ⟨hnr.trans ?_, hnt.trans ?_, hnlt.trans ?_, hnlr.trans ?_⟩ <;>
        (dsimp only [R]; linarith only [norm_nonneg rStar, norm_nonneg tStar,
          norm_nonneg lamTStar, norm_nonneg lamRStar, Real.sqrt_nonneg (V0 / β_r),
          Real.sqrt_nonneg (V0 / β_t), Real.sqrt_nonneg (V0 / (1 / β_t)),
          Real.sqrt_nonneg (V0 / (1 / β_r))])
  obtain ⟨uInf, _, φ, hφ_mono, hu_sub⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hbdd_u
  rcases uInf with ⟨rInf, tInf, lamTInf, lamRInf⟩
  let xInf := tInf
  have hsub_r : Tendsto (fun k ↦ (s (φ k)).2.1) atTop (𝓝 rInf) :=
    (continuous_fst.continuousAt.tendsto).comp hu_sub
  have hsub_t : Tendsto (fun k ↦ (s (φ k)).2.2.1) atTop (𝓝 tInf) :=
    (continuous_fst.continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto).comp hu_sub
  have hsub_lamT : Tendsto (fun k ↦ (s (φ k)).2.2.2.1) atTop (𝓝 lamTInf) :=
    (continuous_fst.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto)).comp hu_sub
  have hsub_lamR : Tendsto (fun k ↦ (s (φ k)).2.2.2.2) atTop (𝓝 lamRInf) :=
    (continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto)).comp hu_sub
  have hres_t := tendsto_credExactStep_primal_residual_t_zero A b hf hδ hβr hβt hK hconv hg hsaddle
    s₀
  have hres_r := tendsto_credExactStep_primal_residual_r_zero A b hf hδ hβr hβt hK hconv hg hsaddle
    s₀
  have hsub_x : Tendsto (fun k ↦ (s (φ k)).1) atTop (𝓝 xInf) := by
    have hlim := (hres_t.comp hφ_mono.tendsto_atTop).add hsub_t
    rw [zero_add] at hlim
    exact hlim.congr fun k ↦ sub_add_cancel ((T^[φ k] s₀).1) ((T^[φ k] s₀).2.2.1)
  have hcontA : Continuous (Matrix.toEuclideanLin A) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.congr fun x ↦ Matrix.toEuclideanCLM_apply A x
  have hcontAT : Continuous (Matrix.toEuclideanLin Aᵀ) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ).continuous.congr fun x ↦ Matrix.toEuclideanCLM_apply Aᵀ x
  have hrInf_eq : rInf = Matrix.toEuclideanLin A xInf - b := by
    have hlim : Tendsto (fun k ↦ Matrix.toEuclideanLin A (s (φ k)).1 - b - (s (φ k)).2.1) atTop
        (𝓝 (Matrix.toEuclideanLin A xInf - b - rInf)) :=
      ((hcontA.continuousAt.tendsto.comp hsub_x).sub tendsto_const_nhds).sub hsub_r
    exact (sub_eq_zero.mp (tendsto_nhds_unique hlim (hres_r.comp hφ_mono.tendsto_atTop))).symm
  have hrInf_mem : rInf ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))) :=
    (isClosed_discrepancyBall δ).mem_of_tendsto hsub_r <| by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hpos : 0 < φ k := lt_of_lt_of_le (Nat.zero_lt_succ 0) (hk.trans (hφ_mono.id_le k))
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp only [s, hm, Function.iterate_succ_apply']
      exact credExactStep_r_mem A b f hf hδ β_r hβt hK _
  have hstatInf : Matrix.toEuclideanLin Aᵀ lamRInf + lamTInf = 0 := by
    have hdr := tendsto_credExactStep_diff_r_zero A b hf hδ hβr hβt hK hconv hg hsaddle s₀
    have hdt := tendsto_credExactStep_diff_t_zero A b hf hδ hβr hβt hK hconv hg hsaddle s₀
    have hprev_r : Tendsto (fun k ↦ (s (φ k - 1)).2.1) atTop (𝓝 rInf) := by
      have hev : (fun k ↦ (s (φ k)).2.1 - (s (φ k - 1)).2.1) =ᶠ[atTop]
          fun k ↦ (T^[φ k - 1 + 1] s₀).2.1 - (T^[φ k - 1] s₀).2.1 := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hpos : 0 < φ k := lt_of_lt_of_le Nat.zero_lt_one (hk.trans (hφ_mono.id_le k))
        simp [s, Nat.sub_add_cancel hpos]
      have hdiff_lim : Tendsto (fun k ↦ (s (φ k)).2.1 - (s (φ k - 1)).2.1) atTop (𝓝 0) :=
        Tendsto.congr' hev.symm (hdr.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 1, fun k hk ↦
          Nat.le_sub_of_add_le (hk.trans (hφ_mono.id_le k))⟩))
      simpa only [sub_zero] using (hsub_r.sub hdiff_lim).congr fun k ↦ by simp
    have hprev_t : Tendsto (fun k ↦ (s (φ k - 1)).2.2.1) atTop (𝓝 tInf) := by
      have hev : (fun k ↦ (s (φ k)).2.2.1 - (s (φ k - 1)).2.2.1) =ᶠ[atTop]
          fun k ↦ (T^[φ k - 1 + 1] s₀).2.2.1 - (T^[φ k - 1] s₀).2.2.1 := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hpos : 0 < φ k := lt_of_lt_of_le Nat.zero_lt_one (hk.trans (hφ_mono.id_le k))
        simp [s, Nat.sub_add_cancel hpos]
      have hdiff_lim : Tendsto (fun k ↦ (s (φ k)).2.2.1 - (s (φ k - 1)).2.2.1) atTop (𝓝 0) :=
        Tendsto.congr' hev.symm (hdt.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 1, fun k hk ↦
          Nat.le_sub_of_add_le (hk.trans (hφ_mono.id_le k))⟩))
      simpa only [sub_zero] using (hsub_t.sub hdiff_lim).congr fun k ↦ by simp
    have hev_stat :
        (fun k ↦ Matrix.toEuclideanLin Aᵀ (s (φ k)).2.2.2.2 + (s (φ k)).2.2.2.1) =ᶠ[atTop]
        fun k ↦ β_r • Matrix.toEuclideanLin Aᵀ ((s (φ k - 1)).2.1 - (s (φ k)).2.1) +
          β_t • ((s (φ k - 1)).2.2.1 - (s (φ k)).2.2.1) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hpos : 0 < φ k := lt_of_lt_of_le Nat.zero_lt_one (hk.trans (hφ_mono.id_le k))
      have hst := credExactStep_dual_stationarity A b f hf δ hβr hβt hK (s (φ k - 1))
      have hs_succ : credExactStep A b f hf δ β_r hβt hK (s (φ k - 1)) = s (φ k) :=
        (Function.iterate_succ_apply' T (φ k - 1) s₀).symm.trans
          (congrArg (fun m ↦ T^[m] s₀) (Nat.sub_add_cancel hpos))
      simpa only [hs_succ] using hst
    have hlhs : Tendsto (fun k ↦ Matrix.toEuclideanLin Aᵀ (s (φ k)).2.2.2.2 + (s (φ k)).2.2.2.1)
        atTop (𝓝 (Matrix.toEuclideanLin Aᵀ lamRInf + lamTInf)) :=
      (hcontAT.continuousAt.tendsto.comp hsub_lamR).add hsub_lamT
    have hrhs : Tendsto (fun k ↦
          β_r • Matrix.toEuclideanLin Aᵀ ((s (φ k - 1)).2.1 - (s (φ k)).2.1) +
          β_t • ((s (φ k - 1)).2.2.1 - (s (φ k)).2.2.1)) atTop (𝓝 0) := by
      simpa using ((hcontAT.continuousAt.tendsto.comp (hprev_r.sub hsub_r)).const_smul β_r).add
        ((hprev_t.sub hsub_t).const_smul β_t)
    exact tendsto_nhds_unique hlhs (hrhs.congr' hev_stat.symm)
  have hsubgInf : ∀ w : EuclideanSpace ℝ (Fin n),
      redFunctional f tInf + ⟪lamTInf, w - tInf⟫_ℝ ≤ redFunctional f w := fun w ↦ by
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)).mp hconv
    have hlhs : Tendsto (fun k ↦ redFunctional f (s (φ k)).2.2.1 +
          ⟪(s (φ k)).2.2.2.1, w - (s (φ k)).2.2.1⟫_ℝ) atTop
        (𝓝 (redFunctional f tInf + ⟪lamTInf, w - tInf⟫_ℝ)) :=
      ((continuous_redFunctional hf.continuous).continuousAt.tendsto.comp hsub_t).add
        (hsub_lamT.inner (tendsto_const_nhds.sub hsub_t))
    refine le_of_tendsto hlhs ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos : 0 < φ k := lt_of_lt_of_le Nat.zero_lt_one (hk.trans (hφ_mono.id_le k))
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlam_eq : (s (φ k)).2.2.2.1 = (s (φ k)).2.2.1 - f (s (φ k)).2.2.1 := by
      simp only [s, hm, Function.iterate_succ_apply']
      exact credExactStep_lamT_eq_sub_f A b f hf δ β_r hβt hK _
    rw [hlam_eq]
    exact htan _ (mem_univ _) w (mem_univ _)
  have hconeInf : ∀ y ∈ (discrepancyBall δ : Set (EuclideanSpace ℝ (Fin n))),
      ⟪lamRInf, y - rInf⟫_ℝ ≤ 0 := fun y hy ↦ by
    have hlhs : Tendsto (fun k ↦ ⟪(s (φ k)).2.2.2.2, y - (s (φ k)).2.1⟫_ℝ) atTop
        (𝓝 ⟪lamRInf, y - rInf⟫_ℝ) :=
      hsub_lamR.inner (tendsto_const_nhds.sub hsub_r)
    refine le_of_tendsto hlhs ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos : 0 < φ k := lt_of_lt_of_le Nat.zero_lt_one (hk.trans (hφ_mono.id_le k))
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    simp only [s, hm, Function.iterate_succ_apply']
    exact credExactStep_lamR_normal A b f hf hδ hβr hβt hK _ hy
  have hsaddleInf : IsCredAugLagSaddlePoint A b f δ β_r β_t xInf rInf tInf lamTInf lamRInf :=
    (isCredAugLagSaddlePoint_iff_kkt A b hβr.le hβt.le hconv xInf rInf tInf lamTInf lamRInf).mpr
      ⟨hrInf_eq, hrInf_mem, rfl, hstatInf, hsubgInf, hconeInf⟩
  let VInf : ℕ → ℝ := fun k ↦
    credLyapunov β_r β_t rInf tInf lamTInf lamRInf
      (s k).2.1 (s k).2.2.1 (s k).2.2.2.1 (s k).2.2.2.2
  have hantiInf : Antitone VInf :=
    antitone_credLyapunov_iterate A b hf hδ hβr hβt hK hconv hg hsaddleInf s₀
  have hbddInf : BddBelow (range VInf) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact credLyapunov_nonneg hβr.le hβt.le _ _ _ _ _ _ _ _⟩
  have hVInf_lim := tendsto_atTop_ciInf hantiInf hbddInf
  have hVInf_sub : Tendsto (VInf ∘ φ) atTop (𝓝 0) := by
    have hV_eq : VInf ∘ φ = fun k ↦
        (1 / β_r) * ‖(s (φ k)).2.2.2.2 - lamRInf‖ ^ 2 + β_r * ‖(s (φ k)).2.1 - rInf‖ ^ 2 +
          (1 / β_t) * ‖(s (φ k)).2.2.2.1 - lamTInf‖ ^ 2 +
          β_t * ‖(s (φ k)).2.2.1 - tInf‖ ^ 2 :=
      funext fun k ↦ credLyapunov_def _ _ _ _ _ _ _ _ _ _
    have h0 : (0 : ℝ) =
        (1 / β_r) * ‖lamRInf - lamRInf‖ ^ 2 + β_r * ‖rInf - rInf‖ ^ 2 +
          (1 / β_t) * ‖lamTInf - lamTInf‖ ^ 2 + β_t * ‖tInf - tInf‖ ^ 2 := by simp
    rw [hV_eq, h0]
    exact (((((hsub_lamR.sub tendsto_const_nhds).norm.pow 2).const_mul (1 / β_r)).add
      (((hsub_r.sub tendsto_const_nhds).norm.pow 2).const_mul β_r)).add
      (((hsub_lamT.sub tendsto_const_nhds).norm.pow 2).const_mul (1 / β_t))).add
      (((hsub_t.sub tendsto_const_nhds).norm.pow 2).const_mul β_t)
  have hVInf_zero : Tendsto VInf atTop (𝓝 0) := by
    have hci_eq : ⨅ k, VInf k = 0 :=
      tendsto_nhds_unique (hVInf_lim.comp hφ_mono.tendsto_atTop) hVInf_sub
    rwa [hci_eq] at hVInf_lim
  have hcompInf := credLyapunov_component_le hβr.le hβt.le rInf tInf lamTInf lamRInf
  have hfull_r := tendsto_of_mul_norm_sq_le hVInf_zero hβr fun k ↦ (hcompInf _ _ _ _).2.1
  have hfull_t := tendsto_of_mul_norm_sq_le hVInf_zero hβt fun k ↦ (hcompInf _ _ _ _).2.2.2
  have hfull_lamT :=
    tendsto_of_mul_norm_sq_le hVInf_zero (one_div_pos.mpr hβt) fun k ↦ (hcompInf _ _ _ _).2.2.1
  have hfull_lamR :=
    tendsto_of_mul_norm_sq_le hVInf_zero (one_div_pos.mpr hβr) fun k ↦ (hcompInf _ _ _ _).1
  have hfull_x : Tendsto (fun k ↦ (s k).1) atTop (𝓝 xInf) := by
    have hfun : (fun k ↦ (s k).1) = fun k ↦ ((s k).1 - (s k).2.2.1) + (s k).2.2.1 := by
      ext k; simp
    rw [hfun]
    simpa only [zero_add] using hres_t.add hfull_t
  refine ⟨xInf, rInf, tInf, lamTInf, lamRInf, ?_, ?_, hsaddleInf,
    isCredSplitMin_of_isCredAugLagSaddlePoint A b f hsaddleInf,
    isCredMin_of_isCredAugLagSaddlePoint A b f hsaddleInf⟩
  · have hprod :=
      hfull_x.prodMk (hfull_r.prodMk (hfull_t.prodMk (hfull_lamT.prodMk hfull_lamR)))
    simp only [← nhds_prod_eq] at hprod
    exact hprod.congr fun _ ↦ rfl
  · exact (continuous_redFunctional hf.continuous).continuousAt.tendsto.comp hfull_x

/-- **End-to-end CRED ADMM convergence theorem under the paper's standing assumptions**:
if `A` is injective, `f` is `1`-Lipschitz, Fréchet differentiable everywhere with symmetric
derivative `Df`, and locally homogeneous everywhere, `0 < β_r, β_t`, and Slater's condition
`∃ x₀, ‖A x₀ - b‖ ^ 2 < δ` holds, then `credExactStep` starting from `credInit A b lamT0 lamR0`
converges to a KKT saddle point `(xInf, rInf, tInf, lamTInf, lamRInf)` where `xInf` solves
`\label{eq:constrained}` (`IsCredMin`) and `redFunctional f (x^k) → redFunctional f xInf`. -/
theorem exists_tendsto_credExactStep_of_injective_of_slater {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) (b : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x, HasFDerivAt f (Df x) x) (hhom : ∀ x, IsLocallyHomogeneousAt f x)
    (hsym : ∀ x u v, ⟪Df x u, v⟫_ℝ = ⟪u, Df x v⟫_ℝ) (hlip : LipschitzWith 1 f)
    {δ β_r β_t : ℝ} (hβr : 0 < β_r) (hβt : 0 < β_t)
    (hslater : ∃ x₀ : EuclideanSpace ℝ (Fin n), ‖Matrix.toEuclideanLin A x₀ - b‖ ^ 2 < δ)
    (lamT0 lamR0 : EuclideanSpace ℝ (Fin n)) :
    have hK : ((1 : ℝ≥0) : ℝ) < 1 + β_t := by simpa using hβt
    ∃ xInf rInf tInf lamTInf lamRInf : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦
        (credExactStep A b f hlip δ β_r hβt hK)^[k] (credInit A b lamT0 lamR0))
        atTop (𝓝 (xInf, rInf, tInf, lamTInf, lamRInf)) ∧
      Tendsto (fun k : ℕ ↦
        redFunctional f
          ((credExactStep A b f hlip δ β_r hβt hK)^[k] (credInit A b lamT0 lamR0)).1)
        atTop (𝓝 (redFunctional f xInf)) ∧
      IsCredAugLagSaddlePoint A b f δ β_r β_t xInf rInf tInf lamTInf lamRInf ∧
      IsCredSplitMin A b f δ xInf tInf rInf ∧
      IsCredMin A b f δ xInf := by
  intro hK
  obtain ⟨x₀, hx₀⟩ := hslater
  have hδ : 0 ≤ δ := (sq_nonneg _).trans_lt hx₀ |>.le
  have hconv := convexOn_redFunctional_of_lipschitzWith_one hf hhom hsym hlip
  have hgrad : ∀ z, HasGradientAt (redFunctional f) (z - f z) z := fun z ↦
    hasGradientAt_redFunctional (hf z) (hhom z) (hsym z)
  obtain ⟨xStar, lamTStar, lamRStar, _, hsaddle⟩ :=
    exists_isCredAugLagSaddlePoint_of_injective_of_slater hA b hlip.continuous hconv hδ
      hβr.le hβt.le ⟨x₀, hx₀⟩
  exact exists_tendsto_credExactStep_of_isCredAugLagSaddlePoint A b hlip hδ hβr hβt hK
    hconv hgrad hsaddle (credInit A b lamT0 lamR0)

end Convergence

/-! ### 3. Joint intended-domain convergence witness on `Fin 2` -/

section ConvergenceWitness

/-- Joint non-vacuity convergence witness on `EuclideanSpace ℝ (Fin 2)`: with non-identity
invertible matrix `A = diag(2, 1)`, nonzero `b`, `β_r = 2`, `β_t = 1`, `δ = 1`, contracting
denoiser `f x = (1 / 2) • x`, and nonzero initial multipliers, `credExactStep` converges from
`credInit` to a KKT saddle point and constrained CRED minimizer `xInf`, matching `credScaledStep`
at every iteration. -/
theorem exists_credAdmm_convergence_witness_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (1 / 2 : ℝ) • z
    let δ : ℝ := 1
    let β_r : ℝ := 2
    let β_t : ℝ := 1
    let lamT0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let lamR0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ∃ (hlip : LipschitzWith 1 f),
      have hβt : (0 : ℝ) < β_t := by norm_num
      have hK : ((1 : ℝ≥0) : ℝ) < 1 + β_t := by norm_num
      ∃ xInf rInf tInf lamTInf lamRInf : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun k : ℕ ↦
          (credExactStep A b f hlip δ β_r hβt hK)^[k] (credInit A b lamT0 lamR0))
          atTop (𝓝 (xInf, rInf, tInf, lamTInf, lamRInf)) ∧
        IsCredAugLagSaddlePoint A b f δ β_r β_t xInf rInf tInf lamTInf lamRInf ∧
        IsCredMin A b f δ xInf ∧
        (∀ k : ℕ,
          (credExactStep A b f hlip δ β_r hβt hK)^[k] (credInit A b lamT0 lamR0) =
            let sk := (credScaledStep A b f hlip δ β_r hβt hK)^[k]
              (0, b, 0, (1 / β_t) • lamT0, (1 / β_r) • lamR0)
            (sk.1, sk.2.1, sk.2.2.1, β_t • sk.2.2.2.1, β_r • sk.2.2.2.2)) := by
  intro A b f δ β_r β_t lamT0 lamR0
  let Df : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hlip : LipschitzWith 1 f := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simp only [f, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_one, one_mul]
    nlinarith [show ‖(1 / 2 : ℝ)‖ ≤ 1 by norm_num, norm_nonneg (x - y)]
  have hA : Function.Injective (Matrix.toEuclideanLin A) := fun x y hxy ↦ by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hxy
    fin_cases i <;> simpa [A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] using hi
  have hslater : ∃ x₀ : EuclideanSpace ℝ (Fin 2), ‖Matrix.toEuclideanLin A x₀ - b‖ ^ 2 < δ := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    have h0 : Matrix.toEuclideanLin A (EuclideanSpace.single 0 (1 : ℝ)) - b = 0 := by
      ext i; fin_cases i <;> simp [A, b, Matrix.toLpLin_apply, EuclideanSpace.single]
    rw [h0, norm_zero, zero_pow two_ne_zero]; dsimp only [δ]; norm_num
  have hβr : (0 : ℝ) < β_r := by norm_num
  have hβt : (0 : ℝ) < β_t := by norm_num
  obtain ⟨xInf, rInf, tInf, lamTInf, lamRInf, htend, _, hsaddle, _, hmin⟩ :=
    exists_tendsto_credExactStep_of_injective_of_slater hA b (Df := fun _ ↦ Df)
      (fun _ ↦ Df.hasFDerivAt) (fun x ↦ ⟨1, zero_lt_one, fun c _ ↦ smul_comm (1 / 2 : ℝ) c x⟩)
      (fun _ u v ↦ by simp [Df, inner_smul_left, inner_smul_right]) hlip hβr hβt hslater
      lamT0 lamR0
  refine ⟨hlip, xInf, rInf, tInf, lamTInf, lamRInf, htend, hsaddle, hmin, fun k ↦ ?_⟩
  have hinit : credInit A b lamT0 lamR0 =
      ((0 : EuclideanSpace ℝ (Fin 2)), b, (0 : EuclideanSpace ℝ (Fin 2)),
        β_t • ((1 / β_t) • lamT0), β_r • ((1 / β_r) • lamR0)) := by
    rw [credInit_def, map_zero, sub_zero, smul_smul, smul_smul,
      mul_one_div_cancel hβt.ne', mul_one_div_cancel hβr.ne', one_smul, one_smul]
  rw [hinit]
  exact credScaledStep_iterate_conjugacy A b f hlip δ hβr.ne' hβt (by norm_num)
    ((0 : EuclideanSpace ℝ (Fin 2)), b, (0 : EuclideanSpace ℝ (Fin 2)),
      (1 / β_t) • lamT0, (1 / β_r) • lamR0) k

end ConvergenceWitness

end ConstrainedRED
