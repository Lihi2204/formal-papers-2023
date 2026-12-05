module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v1, https://arxiv.org/abs/2309.12758v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2309_12758.LQRCompletion

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Detectable Stage Cost (Remark 3.1) and IOSS Lyapunov Matrix Construction

Formalization of the weakened detectability condition in Remark 3.1 (`\label{rem:detectable}`,
`paper.tex:516-518`) of Robert D. McAllister and Peyman Mohajerin Esfahani, *Distributionally
Robust Model Predictive Control: Closed-loop Guarantees and Scalable Algorithms*,
`arXiv:2309.12758v1`, together with the proof that Assumption 3.2 implies `DetectableStageCost`
and the explicit discrete-Stein quadratic input-output-to-state stability (IOSS) Lyapunov
construction `exists_ioss_lyapunov`, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».DetectableStageCost`, `detectableStageCost_def`,
  `detectableStageCost_iff`: weakened detectability assumption $Q \succeq 0$ and $(A, Q^{1/2})$
  detectable with bounded $\mathcal{X}$ or $\mathbb{X}_f = \mathbb{R}^n$ (`Remark 3.1`).
- `Papers.«arxiv-2309.12758».posDefStageCost_imp_detectableStageCost`: Assumption 3.2 implies
  `DetectableStageCost`.
- `Papers.«arxiv-2309.12758».exists_ioss_lyapunov`: explicit quadratic IOSS Lyapunov matrix
  $W_{\mathrm{ioss}} \succ 0$ from `Matrix.steinSeries`.

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v1`):
- Section 3.3, Remark 3.1 (`516-518`): `DetectableStageCost`,
  `posDefStageCost_imp_detectableStageCost`, `exists_ioss_lyapunov`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2309_12758

open Matrix
open scoped InnerProductSpace BigOperators MatrixOrder

/-! ### 1. Detectable Stage Cost Definition and Assumption 3.2 Implication -/

section DetectableDef

/-- Weakened stage-cost assumption (`Remark 3.1`, `\label{rem:detectable}`, `paper.tex:516-518`):
$Q \succeq 0$, the pair $(A, Q^{1/2})$ is detectable, and either the feasible set $\mathcal{X}$ is
bounded or $\mathbb{X}_f = \mathbb{R}^n$. -/
def DetectableStageCost {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
    (W : Set (DistSpace q)) (N : ℕ) : Prop :=
  Q.PosSemidef ∧ Matrix.IsDetectable A (CFC.sqrt Q) ∧
    (Bornology.IsBounded (feasibleSet A B G Z Xf W N) ∨ Xf = Set.univ)

theorem detectableStageCost_def {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Z : Set (StateSpace n × InputSpace m)) (Xf : Set (StateSpace n))
    (W : Set (DistSpace q)) (N : ℕ) :
    DetectableStageCost A B G Q Z Xf W N =
      (Q.PosSemidef ∧ Matrix.IsDetectable A (CFC.sqrt Q) ∧
        (Bornology.IsBounded (feasibleSet A B G Z Xf W N) ∨ Xf = Set.univ)) := by rfl

@[simp, grind =]
theorem detectableStageCost_iff {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} {N : ℕ} :
    DetectableStageCost A B G Q Z Xf W N ↔
      Q.PosSemidef ∧ Matrix.IsDetectable A (CFC.sqrt Q) ∧
        (Bornology.IsBounded (feasibleSet A B G Z Xf W N) ∨ Xf = Set.univ) := by rfl

/-- Assumption 3.2 (`PosDefStageCost`) implies `DetectableStageCost`: when $Q \succ 0$, its
positive definite square root $Q^{1/2}$ is invertible, so $L := A (Q^{1/2})^{-1}$ yields
$A - L Q^{1/2} = 0$, which is Schur stable. -/
theorem posDefStageCost_imp_detectableStageCost {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    (htrack : PosDefStageCost A B G Q Z Xf W N) :
    DetectableStageCost A B G Q Z Xf W N := by
  rcases (posDefStageCost_iff).mp htrack with ⟨hQ, hdom⟩
  refine (detectableStageCost_iff).mpr ⟨hQ.posSemidef, ?_, hdom⟩
  rw [Matrix.isDetectable_iff]
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Q
  have hS_sq : S * S = Q :=
    CFC.sqrt_mul_sqrt_self Q (Matrix.nonneg_iff_posSemidef.mpr hQ.posSemidef)
  have hQ_det : 0 < Q.det := hQ.det_pos
  have hS_det_ne : S.det ≠ 0 := by
    intro h0
    have hd : Q.det = S.det * S.det := by rw [← hS_sq, Matrix.det_mul]
    rw [h0, mul_zero] at hd
    linarith
  have hS_inv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det_ne)
  refine ⟨A * S⁻¹, ?_⟩
  have hzero : A - (A * S⁻¹) * S = 0 := by
    rw [Matrix.mul_assoc, hS_inv, Matrix.mul_one, sub_self]
  rw [hzero]
  exact Matrix.isSchurStable_zero

end DetectableDef

/-! ### 2. Quadratic Form Helpers and IOSS Lyapunov Matrix Construction -/

section IOSSMatrix

/-- Nonnegativity of `quadForm M` for a positive semidefinite matrix $M$. -/
theorem quadForm_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadForm M v := by
  rw [quadForm_eq_dotProduct_mulVec]
  exact hM.dotProduct_mulVec_nonneg v.ofLp

/-- Coercive quadratic lower bound $c_1 |y|^2 \le y' M y$ for any positive definite matrix $M$. -/
theorem exists_pos_mul_norm_sq_le_quadForm_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ y : EuclideanSpace ℝ (Fin d), c₁ * ‖y‖ ^ 2 ≤ quadForm M y := by
  by_cases hd : 0 < d
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by
      simp [S, EuclideanSpace.single, PiLp.norm_single]⟩
    have hq_cont : Continuous (quadForm M) := by
      rw [show quadForm M = fun y ↦ ⟪y, M.toEuclideanLin y⟫_ℝ from
        funext fun y ↦ quadForm_def M y]
      exact continuous_id.inner M.toEuclideanLin.toContinuousLinearMap.continuous
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hS_ne hq_cont.continuousOn
    have hy₀_norm : ‖y₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hy₀_mem
    have hy₀_ne : y₀.ofLp ≠ 0 := fun h ↦ by
      have : y₀ = 0 := PiLp.ext fun i ↦ congr_fun h i
      simp [this] at hy₀_norm
    have hc₁_pos : 0 < quadForm M y₀ := by
      rw [quadForm_eq_dotProduct_mulVec]
      exact hM.dotProduct_mulVec_pos hy₀_ne
    refine ⟨quadForm M y₀, hc₁_pos, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · simp [hy, quadForm_apply]
    · have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      let z : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
      have hz_mem : z ∈ S := by simp [S, z, norm_smul, inv_mul_cancel₀ hyn]
      have hscale : quadForm M z = (‖y‖ ^ 2)⁻¹ * quadForm M y := by
        simp only [quadForm_apply, z, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      have hle : quadForm M y₀ ≤ quadForm M z := hy₀_min hz_mem
      rw [hscale] at hle
      exact (le_mul_inv_iff₀ (sq_pos_of_ne_zero hyn)).mp (by simpa [mul_comm] using hle)
  · refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    simp [Subsingleton.elim y 0, quadForm_apply]

/-- Square-root norm representation $y' M y = |M^{1/2} y|^2$ for $M \succeq 0$. -/
theorem quadForm_eq_norm_sq_cfcSqrt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (y : EuclideanSpace ℝ (Fin d)) :
    quadForm M y = ‖(CFC.sqrt M).toEuclideanLin y‖ ^ 2 := by
  have hS_psd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_symm : (CFC.sqrt M)ᵀ = CFC.sqrt M := hS_psd.isHermitian
  have hS_sq : (CFC.sqrt M)ᵀ * 1 * CFC.sqrt M = M := by
    rw [Matrix.mul_one, hS_symm]
    exact CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM)
  have hq := quadForm_mul_matrix (CFC.sqrt M) (1 : Matrix (Fin d) (Fin d) ℝ) y
  rw [hS_sq, ← quadForm_apply] at hq
  rw [← hq, quadForm_apply,
    show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ((CFC.sqrt M).toEuclideanLin y) =
      (CFC.sqrt M).toEuclideanLin y from by ext i; simp [Matrix.toLpLin_apply],
    real_inner_self_eq_norm_sq]

private lemma quadForm_young_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) (a b : EuclideanSpace ℝ (Fin d)) :
    quadForm M (a + b) ≤ (1 + ε) * quadForm M a + (1 + ε⁻¹) * quadForm M b := by
  have hsymm : M.IsSymm := hM.isHermitian.isSymm
  let s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε.le
  have hsinv_sq : (s⁻¹) ^ 2 = ε⁻¹ := by rw [inv_pow, hs_sq]
  have hdiff_nn : 0 ≤ quadForm M (s • a + (-s⁻¹) • b) := quadForm_nonneg_of_posSemidef hM _
  rw [quadForm_add_symmetric hsymm] at hdiff_nn
  have ha : quadForm M (s • a) = ε * quadForm M a := by
    simp only [quadForm_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    rw [← mul_assoc, ← sq, hs_sq]
  have hb : quadForm M ((-s⁻¹) • b) = ε⁻¹ * quadForm M b := by
    simp only [quadForm_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    rw [← mul_assoc, neg_mul_neg, ← sq, hsinv_sq]
  have hab : ⟪s • a, M.toEuclideanLin ((-s⁻¹) • b)⟫_ℝ = -⟪a, M.toEuclideanLin b⟫_ℝ := by
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    have hmul : -s⁻¹ * s = -1 := by field_simp [hs_pos.ne']
    rw [← mul_assoc, hmul, neg_one_mul]
  rw [ha, hb, hab] at hdiff_nn
  rw [quadForm_add_symmetric hsymm]
  linarith

/-- Convexity of `quadForm M` on any convex set when $M \succeq 0$. -/
theorem convexOn_quadForm_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S) : ConvexOn ℝ S (quadForm M) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : M.IsSymm := hM.isHermitian.isSymm
  have hdiff_nn : 0 ≤ quadForm M (x + (-1 : ℝ) • y) := quadForm_nonneg_of_posSemidef hM _
  rw [quadForm_add_symmetric hsymm] at hdiff_nn
  have hneg : quadForm M ((-1 : ℝ) • y) = quadForm M y := by
    simp only [quadForm_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hcross : ⟪x, M.toEuclideanLin ((-1 : ℝ) • y)⟫_ℝ = -⟪x, M.toEuclideanLin y⟫_ℝ := by
    simp only [map_smul, inner_smul_right]; ring
  rw [hneg, hcross] at hdiff_nn
  rw [quadForm_add_symmetric hsymm]
  have hax : quadForm M (a • x) = a ^ 2 * quadForm M x := by
    simp only [quadForm_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hby : quadForm M (b • y) = b ^ 2 * quadForm M y := by
    simp only [quadForm_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hcab : ⟪a • x, M.toEuclideanLin (b • y)⟫_ℝ = a * b * ⟪x, M.toEuclideanLin y⟫_ℝ := by
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  rw [hax, hby, hcab]
  dsimp only [smul_eq_mul]
  have hprod : 0 ≤ a * b * (quadForm M x + quadForm M y - 2 * ⟪x, M.toEuclideanLin y⟫_ℝ) :=
    mul_nonneg (mul_nonneg ha hb) (by linarith)
  have hid : a * quadForm M x + b * quadForm M y -
      (a ^ 2 * quadForm M x + b ^ 2 * quadForm M y + 2 * (a * b * ⟪x, M.toEuclideanLin y⟫_ℝ)) =
      a * b * (quadForm M x + quadForm M y - 2 * ⟪x, M.toEuclideanLin y⟫_ℝ) := by
    have ha1 : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (1 - a) := by ring
        _ = a * b := by rw [← hab]; ring
    have hb1 : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (1 - b) := by ring
        _ = a * b := by rw [← hab]; ring
    calc a * quadForm M x + b * quadForm M y -
          (a ^ 2 * quadForm M x + b ^ 2 * quadForm M y +
            2 * (a * b * ⟪x, M.toEuclideanLin y⟫_ℝ))
        = (a - a ^ 2) * quadForm M x + (b - b ^ 2) * quadForm M y -
            2 * (a * b * ⟪x, M.toEuclideanLin y⟫_ℝ) := by ring
      _ = a * b * (quadForm M x + quadForm M y - 2 * ⟪x, M.toEuclideanLin y⟫_ℝ) := by
          rw [ha1, hb1]; ring
  linarith

/-- Positive definiteness of $P + \alpha W$ when $P, W \succ 0$ and $\alpha > 0$. -/
theorem posDef_add_smul {d : ℕ} {P W : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (hW : W.PosDef) {α : ℝ} (hα : 0 < α) : (P + α • W).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hP.isHermitian.add (hW.smul hα).isHermitian, fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_pos (hP.dotProduct_mulVec_pos hx) (mul_pos hα (hW.dotProduct_mulVec_pos hx))

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (v₁ v₂ v₃ : E) :
    ‖v₁ + v₂ + v₃‖ ^ 2 ≤ 3 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ‖v₃‖ ^ 2) := by
  have htri : ‖v₁ + v₂ + v₃‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ :=
    (norm_add_le (v₁ + v₂) v₃).trans (add_le_add (norm_add_le v₁ v₂) le_rfl)
  have hsq : ‖v₁ + v₂ + v₃‖ ^ 2 ≤ (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖v₁‖ - ‖v₂‖), sq_nonneg (‖v₂‖ - ‖v₃‖), sq_nonneg (‖v₃‖ - ‖v₁‖)]

private lemma norm_sq_eq_dotProduct_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

/-- Explicit quadratic IOSS Lyapunov function construction (`Remark 3.1`, `\label{rem:detectable}`,
`paper.tex:516-518`): if $Q \succeq 0$, $(A, Q^{1/2})$ is detectable, and $R \succ 0$, then there
exist a positive definite matrix $W_{\mathrm{ioss}} \succ 0$, a contraction rate
$\rho \in (0, 1)$, and constants $C_\ell, C_w > 0$ such that
$|A x + B u + G w|_{W_{\mathrm{ioss}}}^2 \le \rho |x|_{W_{\mathrm{ioss}}}^2 +
C_\ell \ell(x, u) + C_w |G w|^2$ for all $(x, u, w)$. -/
theorem exists_ioss_lyapunov {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) (hR : R.PosDef) :
    ∃ (W_ioss : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (C_l : ℝ) (C_w : ℝ),
      W_ioss.PosDef ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < C_l ∧ 0 < C_w ∧
      ∀ (x : StateSpace n) (u : InputSpace m) (w : DistSpace q),
        quadForm W_ioss (A.toEuclideanLin x + B.toEuclideanLin u + G.toEuclideanLin w) ≤
          ρ * quadForm W_ioss x + C_l * stageCost Q R x u + C_w * ‖G.toEuclideanLin w‖ ^ 2 := by
  obtain ⟨L, hAL⟩ := Matrix.isDetectable_iff.mp hdet
  let A_L : Matrix (Fin n) (Fin n) ℝ := A - L * CFC.sqrt Q
  let W_ioss : Matrix (Fin n) (Fin n) ℝ := Matrix.steinSeries A_L 1
  have hW_pd : W_ioss.PosDef := hAL.posDef_steinSeries Matrix.PosDef.one
  have hW_stein : Matrix.steinLinearMap A_L W_ioss = 1 := hAL.steinLinearMap_steinSeries 1
  have hAL_drop (x : StateSpace n) :
      quadForm W_ioss x - quadForm W_ioss (A_L.toEuclideanLin x) = ‖x‖ ^ 2 := by
    rw [quadForm_eq_dotProduct_mulVec, quadForm_eq_dotProduct_mulVec]
    have hmul : (A_L.toEuclideanLin x).ofLp = A_L *ᵥ x.ofLp := rfl
    rw [hmul, Matrix.dotProduct_steinLinearMap_mulVec, hW_stein, Matrix.one_mulVec,
      norm_sq_eq_dotProduct_self]
  let cW_max : ℝ := max 2 ‖W_ioss.toEuclideanLin.toContinuousLinearMap‖
  have hcW_ge : 2 ≤ cW_max := le_max_left _ _
  have hcW_pos : 0 < cW_max := by linarith
  have hW_ub (y : StateSpace n) : quadForm W_ioss y ≤ cW_max * ‖y‖ ^ 2 := by
    have h1 : quadForm W_ioss y ≤ ‖W_ioss.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ ^ 2 := by
      rw [quadForm_apply]
      calc ⟪y, W_ioss.toEuclideanLin y⟫_ℝ
          ≤ ‖y‖ * ‖W_ioss.toEuclideanLin y‖ := real_inner_le_norm y _
        _ ≤ ‖y‖ * (‖W_ioss.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (W_ioss.toEuclideanLin.toContinuousLinearMap.le_opNorm y)
              (norm_nonneg y)
        _ = ‖W_ioss.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ ^ 2 := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  let ε : ℝ := 1 / (2 * cW_max)
  have hε_pos : 0 < ε := by positivity
  let ρ : ℝ := (1 + ε) * (1 - 1 / cW_max)
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hcW_ne : cW_max ≠ 0 := hcW_pos.ne'
    have h1 : 1 / cW_max ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hcW_ge
    have hρ_lo : 0 < ρ := mul_pos (by linarith) (by linarith)
    have hρ_eq : ρ = 1 - 1 / (2 * cW_max) - 1 / (2 * cW_max ^ 2) := by
      dsimp only [ρ, ε]
      field_simp [hcW_ne]
      ring
    have hρ_hi : ρ < 1 := by
      rw [hρ_eq]
      have hpos1 : 0 < 1 / (2 * cW_max) := by positivity
      have hpos2 : 0 < 1 / (2 * cW_max ^ 2) := by positivity
      linarith
    exact ⟨hρ_lo, hρ_hi⟩
  obtain ⟨cR, hcR_pos, hcR_le⟩ := exists_pos_mul_norm_sq_le_quadForm_of_posDef hR
  let K_Q : ℝ := ‖L.toEuclideanLin.toContinuousLinearMap‖ ^ 2
  let K_R : ℝ := ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / cR
  let K_l : ℝ := max K_Q K_R + 1
  have hK_l_pos : 0 < K_l := by
    have : 0 ≤ K_Q := sq_nonneg _
    have : 0 ≤ max K_Q K_R := this.trans (le_max_left _ _)
    linarith
  let C_l : ℝ := (1 + ε⁻¹) * cW_max * (3 * K_l)
  let C_w : ℝ := (1 + ε⁻¹) * cW_max * 3
  have hC_l_pos : 0 < C_l := by positivity
  have hC_w_pos : 0 < C_w := by positivity
  refine ⟨W_ioss, ρ, C_l, C_w, hW_pd, hρ_mem, hC_l_pos, hC_w_pos, fun x u w ↦ ?_⟩
  let b : StateSpace n :=
    (L * CFC.sqrt Q).toEuclideanLin x + B.toEuclideanLin u + G.toEuclideanLin w
  have hsplit : A.toEuclideanLin x + B.toEuclideanLin u + G.toEuclideanLin w =
      A_L.toEuclideanLin x + b := by
    have hA_eq : A_L.toEuclideanLin x + (L * CFC.sqrt Q).toEuclideanLin x = A.toEuclideanLin x := by
      ext i
      simp only [A_L, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.sub_mulVec, Pi.sub_apply]
      ring
    dsimp only [b]
    rw [← add_assoc, ← add_assoc, hA_eq]
  rw [hsplit]
  have hyoung := quadForm_young_le hW_pd.posSemidef hε_pos (A_L.toEuclideanLin x) b
  have hAL_le : quadForm W_ioss (A_L.toEuclideanLin x) ≤ (1 - 1 / cW_max) * quadForm W_ioss x := by
    have hnorm_ge : (1 / cW_max) * quadForm W_ioss x ≤ ‖x‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hW_ub x) (by positivity : 0 ≤ 1 / cW_max)
      have hcancel : (1 / cW_max) * (cW_max * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by
        field_simp [hcW_pos.ne']
      linarith
    have hdrop := hAL_drop x
    have h1 : (1 - 1 / cW_max) * quadForm W_ioss x =
        quadForm W_ioss x - (1 / cW_max) * quadForm W_ioss x := by ring
    linarith
  have hterm1 : (1 + ε) * quadForm W_ioss (A_L.toEuclideanLin x) ≤ ρ * quadForm W_ioss x := by
    dsimp only [ρ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hAL_le (by linarith)
  have hL_bound : ‖(L * CFC.sqrt Q).toEuclideanLin x‖ ^ 2 ≤ K_Q * quadForm Q x := by
    rw [toEuclideanLin_mul_apply, quadForm_eq_norm_sq_cfcSqrt hQ x]
    have h1 := L.toEuclideanLin.toContinuousLinearMap.le_opNorm ((CFC.sqrt Q).toEuclideanLin x)
    have hsq : ‖L.toEuclideanLin ((CFC.sqrt Q).toEuclideanLin x)‖ ^ 2 ≤
        (‖L.toEuclideanLin.toContinuousLinearMap‖ * ‖(CFC.sqrt Q).toEuclideanLin x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at hsq
    exact hsq
  have hB_bound : ‖B.toEuclideanLin u‖ ^ 2 ≤ K_R * quadForm R u := by
    have h1 := B.toEuclideanLin.toContinuousLinearMap.le_opNorm u
    have hsq : ‖B.toEuclideanLin u‖ ^ 2 ≤
        ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖u‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow] at h
    have hu_le : ‖u‖ ^ 2 ≤ cR⁻¹ * quadForm R u := by
      have hmul := mul_le_mul_of_nonneg_left (hcR_le u) (inv_nonneg.mpr hcR_pos.le)
      have hcancel : cR⁻¹ * (cR * ‖u‖ ^ 2) = ‖u‖ ^ 2 := by field_simp [hcR_pos.ne']
      linarith
    calc ‖B.toEuclideanLin u‖ ^ 2
        ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * (cR⁻¹ * quadForm R u) :=
          hsq.trans (mul_le_mul_of_nonneg_left hu_le (sq_nonneg _))
      _ = K_R * quadForm R u := by dsimp only [K_R]; ring
  have hb_norm_sq : ‖b‖ ^ 2 ≤ 3 * K_l * stageCost Q R x u + 3 * ‖G.toEuclideanLin w‖ ^ 2 := by
    have htri := norm_add_three_sq_le ((L * CFC.sqrt Q).toEuclideanLin x)
      (B.toEuclideanLin u) (G.toEuclideanLin w)
    have hKQ_le : K_Q ≤ K_l := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hKR_le : K_R ≤ K_l := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hQ_nn : 0 ≤ quadForm Q x := quadForm_nonneg_of_posSemidef hQ x
    have hR_nn : 0 ≤ quadForm R u := quadForm_nonneg_of_posSemidef hR.posSemidef u
    have hQL : K_Q * quadForm Q x ≤ K_l * quadForm Q x := mul_le_mul_of_nonneg_right hKQ_le hQ_nn
    have hRL : K_R * quadForm R u ≤ K_l * quadForm R u := mul_le_mul_of_nonneg_right hKR_le hR_nn
    rw [stageCost_def]
    dsimp only [b]
    linarith
  have hterm2 : (1 + ε⁻¹) * quadForm W_ioss b ≤
      C_l * stageCost Q R x u + C_w * ‖G.toEuclideanLin w‖ ^ 2 := by
    have hW_b := (hW_ub b).trans (mul_le_mul_of_nonneg_left hb_norm_sq hcW_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hW_b (by positivity : 0 ≤ 1 + ε⁻¹)
    dsimp only [C_l, C_w]
    linarith
  linarith

end IOSSMatrix

end Papers.arxiv_2309_12758
