module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v2, https://arxiv.org/abs/2309.12758v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12758.StagewisePerformance
public import Papers.arxiv_2309_12758.TerminalControlLaw

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Pathwise Input-to-State Stability for DRMPC

Formalization of Section 3.3 / 4.3 (`Theorem 3.4`, `\label{thm:iss}`) of Robert D. McAllister and
Peyman Mohajerin Esfahani, *Distributionally Robust Model Predictive Control: Closed-loop Guarantees
and Scalable Algorithms*, `arXiv:2309.12758v2` (`paper.tex:478-484, 784-837`), under standard Lean
axioms. Both disjuncts of Assumption 3.2 (`Bornology.IsBounded (feasibleSet ...)` and
`Xf = Set.univ`) are established directly without external stability axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».norm_le_seqInfNorm`: uniform `seqInfNorm` bound for bounded
  disturbance sequences.
- `Papers.«arxiv-2309.12758».theorem_iss_uniform`: uniform-in-$d$ pathwise ISS bound under
  Assumptions 2.1(ii), 2.2, 3.2, and 3.3.
- `Papers.«arxiv-2309.12758».theorem_iss`: per-$d$ pathwise ISS theorem (`Theorem 3.4`,
  `\label{thm:iss}`).

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v2`):
- Section 3.3 (`478-484`) and Section 4.3 (`784-837`): `theorem_iss`, `theorem_iss_uniform`.

## Formalization notes

The proof note at `paper.tex:836` invokes compactness of $\mathcal{X}$; this formalization covers
both bounded $\mathcal{X}$ and the unbounded $\mathbb{X}_f = \mathbb{R}^n$ case of Assumption 3.2.
-/

public section

namespace Papers.arxiv_2309_12758

open Matrix
open scoped InnerProductSpace BigOperators MatrixOrder

section PathwiseISS

private lemma exists_pos_mul_norm_sq_le_quadForm' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ y : StateSpace n, c₁ * ‖y‖ ^ 2 ≤ quadForm Q y := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let S : Set (StateSpace n) := Metric.sphere (0 : StateSpace n) 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by
      simp [S, EuclideanSpace.single, PiLp.norm_single]⟩
    have hq_cont : Continuous (quadForm Q) := by
      rw [show quadForm Q = fun y ↦ ⟪y, Q.toEuclideanLin y⟫_ℝ from funext fun y ↦ quadForm_def Q y]
      exact continuous_id.inner Q.toEuclideanLin.toContinuousLinearMap.continuous
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (isCompact_sphere (0 : StateSpace n) 1).exists_isMinOn hS_ne hq_cont.continuousOn
    have hy₀_norm : ‖y₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hy₀_mem
    have hy₀_ne : y₀.ofLp ≠ 0 := fun h ↦ by
      have : y₀ = 0 := PiLp.ext fun i ↦ congr_fun h i
      simp [this] at hy₀_norm
    have hc₁_pos : 0 < quadForm Q y₀ := by
      rw [quadForm_eq_dotProduct_mulVec]
      exact hQ.dotProduct_mulVec_pos hy₀_ne
    refine ⟨quadForm Q y₀, hc₁_pos, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · simp [hy, quadForm_apply]
    · have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      let z : StateSpace n := ‖y‖⁻¹ • y
      have hz_mem : z ∈ S := by simp [S, z, norm_smul, inv_mul_cancel₀ hyn]
      have hscale : quadForm Q z = (‖y‖ ^ 2)⁻¹ * quadForm Q y := by
        simp only [quadForm_apply, z, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      have hle : quadForm Q y₀ ≤ quadForm Q z := hy₀_min hz_mem
      rw [hscale] at hle
      exact (le_mul_inv_iff₀ (sq_pos_of_ne_zero hyn)).mp (by simpa [mul_comm] using hle)
  · refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0; simp [Subsingleton.elim y 0, quadForm_apply]

private lemma quadForm_eq_norm_sq_cfcSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (y : StateSpace n) :
    quadForm P y = ‖(CFC.sqrt P).toEuclideanLin y‖ ^ 2 := by
  have hS_psd : (CFC.sqrt P).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hS_symm : (CFC.sqrt P)ᵀ = CFC.sqrt P := hS_psd.isHermitian
  have hS_sq : (CFC.sqrt P)ᵀ * 1 * CFC.sqrt P = P := by
    rw [Matrix.mul_one, hS_symm]
    exact CFC.sqrt_mul_sqrt_self P (Matrix.nonneg_iff_posSemidef.mpr hP)
  have hq := quadForm_mul_matrix (CFC.sqrt P) (1 : Matrix (Fin n) (Fin n) ℝ) y
  rw [hS_sq, ← quadForm_apply] at hq
  rw [← hq, quadForm_apply,
    show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin ((CFC.sqrt P).toEuclideanLin y) =
      (CFC.sqrt P).toEuclideanLin y from by ext i; simp [Matrix.toLpLin_apply],
    real_inner_self_eq_norm_sq]

private lemma sqrt_add_le_sqrt_add' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma sqrt_pow_eq' {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private lemma quadForm_nonneg' {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadForm M v := by
  rw [quadForm_eq_dotProduct_mulVec]
  exact hM.dotProduct_mulVec_nonneg v.ofLp

private lemma isClassK_mul_id {C : ℝ} (hC : 0 < C) : IsClassK (fun r : ℝ ↦ C * r) := by
  rw [isClassK_iff]
  exact ⟨continuousOn_const.mul continuousOn_id,
    fun _ _ _ _ hab ↦ mul_lt_mul_of_pos_left hab hC, mul_zero C⟩

private lemma isClassK_mul_sqrt {C : ℝ} (hC : 0 < C) :
    IsClassK (fun r : ℝ ↦ C * Real.sqrt r) := by
  rw [isClassK_iff]
  exact ⟨continuousOn_const.mul Real.continuous_sqrt.continuousOn,
    fun _ ha _ _ hab ↦ mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ha hab) hC, by simp⟩

/-- If $w : \mathbb{N} \to \mathbb{R}^q$ stays inside a bounded set $\mathbb{W}$, then its
coordinate norms are bounded by `seqInfNorm w` and `0 ≤ seqInfNorm w`. -/
theorem norm_le_seqInfNorm {q : ℕ} {W : Set (DistSpace q)} (hW : Bornology.IsBounded W)
    {w : ℕ → DistSpace q} (hw : ∀ i : ℕ, w i ∈ W) :
    0 ≤ seqInfNorm w ∧ ∀ i : ℕ, ‖w i‖ ≤ seqInfNorm w := by
  obtain ⟨r, hr⟩ := hW.subset_closedBall (0 : DistSpace q)
  have hbdd : BddAbove (Set.range fun i : ℕ ↦ ‖w i‖) := ⟨r, by
    rintro _ ⟨i, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hr (hw i)⟩
  have hle : ∀ i : ℕ, ‖w i‖ ≤ seqInfNorm w := fun i ↦ by
    rw [seqInfNorm_def]
    exact le_csSup hbdd ⟨i, rfl⟩
  exact ⟨(norm_nonneg (w 0)).trans (hle 0), hle⟩

private lemma closedLoopTraj_mem_feasibleSet {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    (hcost : PosSemidefCost Q R P) (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ)
    {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W)
    {x : StateSpace n} (hx : x ∈ feasibleSet A B G Z Xf W N)
    {w : ℕ → DistSpace q} (hw : ∀ i : ℕ, w i ∈ W) :
    ∀ k : ℕ, closedLoopTraj A B G κ d k x w ∈ feasibleSet A B G Z Xf W N := by
  have hrpi := ((isRPI_iff).mp (feasibleSet_isRPI hN hcost hterm hκ)).2
  intro k
  induction k with
  | zero => simpa [closedLoopTraj_zero] using hx
  | succ k ih =>
      rw [closedLoopTraj_succ]
      exact hrpi _ ih _ (hw k) d hd

/-- Uniform-in-$d$ pathwise ISS bound under `Xf = Set.univ`. -/
private lemma theorem_iss_uniform_of_xf_univ {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hQ : Q.PosDef) (hXf_univ : Xf = Set.univ)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
      ∀ d ∈ compatibleAmbiguityParams W, ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∀ w : ℕ → DistSpace q, (∀ i : ℕ, w i ∈ W) →
          ‖closedLoopTraj A B G κ d k x w‖ ≤ lam ^ k * c * ‖x‖ + γ (seqInfNorm w) := by
  rcases (dynamicsRegularities_iff).mp hreg with
    ⟨_, _, _, _, _, _, _, _, hW_bdd, _, _, _, _, _, _, _⟩
  rcases (dareTerminalCost_iff).mp hdare with ⟨hR, hP, _, _, _, _⟩
  have hricc := hdare.riccatiStep_eq
  obtain ⟨cQ, hcQ_pos, hcQ_le⟩ := exists_pos_mul_norm_sq_le_quadForm' hQ
  obtain ⟨cP_min, hcP_min_pos, hcP_min_le⟩ := exists_pos_mul_norm_sq_le_quadForm' hP
  let cP_max := max (cQ + 1) ‖P.toEuclideanLin.toContinuousLinearMap‖
  have hcQ_lt : cQ < cP_max := lt_of_lt_of_le (lt_add_one cQ) (le_max_left _ _)
  have hcP_max_pos : 0 < cP_max := hcQ_pos.trans hcQ_lt
  have hP_le (y : StateSpace n) : quadForm P y ≤ cP_max * ‖y‖ ^ 2 :=
    (quadForm_le_opNorm_mul_norm_sq P y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  let μ := 1 - cQ / cP_max
  have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_one hcP_max_pos).mpr hcQ_lt], by linarith [div_pos hcQ_pos hcP_max_pos]⟩
  let lam := Real.sqrt μ
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hμ_mem.1, (Real.sqrt_lt' one_pos).mpr (by simpa using hμ_mem.2)⟩
  let S_P := CFC.sqrt P
  let L_P := S_P.toEuclideanLin.toContinuousLinearMap
  let M_G := ‖L_P‖ * ‖G.toEuclideanLin.toContinuousLinearMap‖ + 1
  have hM_G_pos : 0 < M_G := by positivity
  let c := Real.sqrt (cP_max / cP_min)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hcP_max_pos hcP_min_pos)
  let C_γ := M_G / (Real.sqrt cP_min * (1 - lam))
  have h1_lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_mem.2
  have hC_γ_pos : 0 < C_γ :=
    div_pos hM_G_pos (mul_pos (Real.sqrt_pos.mpr hcP_min_pos) h1_lam_pos)
  refine ⟨lam, hlam_mem, c, hc_pos, fun r ↦ C_γ * r, isClassK_mul_id hC_γ_pos, ?_⟩
  intro d hd k x _ w hw
  have hKf := (lemma_K_f hN hreg hcost hdare hκ).1
  let Kf := dareGain A B R P
  let Acl := A + B * Kf
  have hAcl_eq (y : StateSpace n) :
      A.toEuclideanLin y + B.toEuclideanLin (Kf.toEuclideanLin y) = Acl.toEuclideanLin y := by
    rw [← toEuclideanLin_mul_apply, ← LinearMap.add_apply, ← map_add]
  have hAcl_step (y : StateSpace n) :
      closedLoopStep A B G κ d y (0 : DistSpace q) = Acl.toEuclideanLin y := by
    have hyXf : y ∈ Xf := hXf_univ ▸ Set.mem_univ y
    rw [closedLoopStep_apply, map_zero, add_zero, hKf y hyXf d hd]
    exact hAcl_eq y
  have hL_norm (y : StateSpace n) : ‖L_P y‖ ^ 2 = quadForm P y :=
    (quadForm_eq_norm_sq_cfcSqrt hP.posSemidef y).symm
  have hAcl_contract (y : StateSpace n) : ‖L_P (Acl.toEuclideanLin y)‖ ≤ lam * ‖L_P y‖ := by
    have hcomp := stageCost_add_terminalCost_sub_of_dare (G := G) hR hP.posSemidef hricc y
      (Kf.toEuclideanLin y) 0
    have hKf_sub : Kf.toEuclideanLin y - (dareGain A B R P).toEuclideanLin y = 0 := sub_self _
    rw [hAcl_eq y, hKf_sub] at hcomp
    simp only [map_zero, inner_zero_right, mul_zero, add_zero, quadForm_apply] at hcomp
    have hst_ge : (cQ / cP_max) * quadForm P y ≤ stageCost Q R y (Kf.toEuclideanLin y) := by
      rw [stageCost_def]
      have hR_nn := quadForm_nonneg' hR.posSemidef (Kf.toEuclideanLin y)
      have hq_ge : cQ * ‖y‖ ^ 2 ≤ quadForm Q y := hcQ_le y
      have hp_le : quadForm P y ≤ cP_max * ‖y‖ ^ 2 := hP_le y
      have hdiv_le : (cQ / cP_max) * quadForm P y ≤ cQ * ‖y‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hp_le (div_nonneg hcQ_pos.le hcP_max_pos.le)
        rwa [← mul_assoc, div_mul_cancel₀ _ hcP_max_pos.ne'] at hmul
      linarith
    have hquad_le : quadForm P (Acl.toEuclideanLin y) ≤ μ * quadForm P y := by
      have h1 : terminalCost P (Acl.toEuclideanLin y) =
          terminalCost P y - stageCost Q R y (Kf.toEuclideanLin y) := by linarith
      rw [terminalCost_def] at h1
      have hμ_eq : μ * quadForm P y = quadForm P y - (cQ / cP_max) * quadForm P y := by
        dsimp only [μ]; ring
      linarith
    have hnorm_sq : ‖L_P (Acl.toEuclideanLin y)‖ ^ 2 ≤ (lam * ‖L_P y‖) ^ 2 := by
      rw [hL_norm (Acl.toEuclideanLin y), mul_pow, Real.sq_sqrt hμ_mem.1.le, hL_norm y]
      exact hquad_le
    exact le_of_sq_le_sq hnorm_sq (mul_nonneg hlam_mem.1.le (norm_nonneg _))
  obtain ⟨hwinf_nn, hwinf_le⟩ := norm_le_seqInfNorm hW_bdd hw
  have hstep_norm (i : ℕ) :
      ‖L_P (closedLoopTraj A B G κ d (i + 1) x w)‖ ≤
        lam * ‖L_P (closedLoopTraj A B G κ d i x w)‖ + M_G * seqInfNorm w := by
    let xi := closedLoopTraj A B G κ d i x w
    have hsplit : closedLoopTraj A B G κ d (i + 1) x w =
        Acl.toEuclideanLin xi + G.toEuclideanLin (w i) := by
      rw [closedLoopTraj_succ, closedLoopStep_apply]
      have h0 : A.toEuclideanLin xi + B.toEuclideanLin (κ d xi) = Acl.toEuclideanLin xi := by
        have := hAcl_step xi
        rwa [closedLoopStep_apply, map_zero, add_zero] at this
      rw [h0]
    rw [hsplit, map_add]
    have htri := norm_add_le (L_P (Acl.toEuclideanLin xi)) (L_P (G.toEuclideanLin (w i)))
    have hG_le : ‖L_P (G.toEuclideanLin (w i))‖ ≤ M_G * seqInfNorm w := by
      calc ‖L_P (G.toEuclideanLin (w i))‖
          ≤ ‖L_P‖ * ‖G.toEuclideanLin (w i)‖ := L_P.le_opNorm _
        _ ≤ ‖L_P‖ * (‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖w i‖) :=
            mul_le_mul_of_nonneg_left (G.toEuclideanLin.toContinuousLinearMap.le_opNorm _)
              (norm_nonneg _)
        _ ≤ M_G * ‖w i‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        _ ≤ M_G * seqInfNorm w := mul_le_mul_of_nonneg_left (hwinf_le i) hM_G_pos.le
    linarith [hAcl_contract xi]
  have hgeom :
      ‖L_P (closedLoopTraj A B G κ d k x w)‖ ≤
        lam ^ k * ‖L_P x‖ + (M_G / (1 - lam)) * seqInfNorm w := by
    induction k with
    | zero =>
        rw [closedLoopTraj_zero, pow_zero, one_mul]
        exact le_add_of_nonneg_right
          (mul_nonneg (div_nonneg hM_G_pos.le h1_lam_pos.le) hwinf_nn)
    | succ k ih =>
        have hs := hstep_norm k
        have hmul := mul_le_mul_of_nonneg_left ih hlam_mem.1.le
        have h1ne : 1 - lam ≠ 0 := h1_lam_pos.ne'
        have hgeom_eq : lam * ((M_G / (1 - lam)) * seqInfNorm w) + M_G * seqInfNorm w =
            (M_G / (1 - lam)) * seqInfNorm w := by
          field_simp; ring
        calc ‖L_P (closedLoopTraj A B G κ d (k + 1) x w)‖
            ≤ lam * ‖L_P (closedLoopTraj A B G κ d k x w)‖ + M_G * seqInfNorm w := hs
          _ ≤ lam * (lam ^ k * ‖L_P x‖ + (M_G / (1 - lam)) * seqInfNorm w) +
                M_G * seqInfNorm w := add_le_add hmul le_rfl
          _ = lam ^ (k + 1) * ‖L_P x‖ + (M_G / (1 - lam)) * seqInfNorm w := by
              rw [pow_succ', mul_add, ← mul_assoc, add_assoc, hgeom_eq]
  have hLx_le : ‖L_P x‖ ≤ Real.sqrt cP_max * ‖x‖ := by
    have hsq : ‖L_P x‖ ^ 2 ≤ (Real.sqrt cP_max * ‖x‖) ^ 2 := by
      rw [hL_norm x, mul_pow, Real.sq_sqrt hcP_max_pos.le]
      exact hP_le x
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hLk_ge : Real.sqrt cP_min * ‖closedLoopTraj A B G κ d k x w‖ ≤
      ‖L_P (closedLoopTraj A B G κ d k x w)‖ := by
    have hsq : (Real.sqrt cP_min * ‖closedLoopTraj A B G κ d k x w‖) ^ 2 ≤
        ‖L_P (closedLoopTraj A B G κ d k x w)‖ ^ 2 := by
      rw [hL_norm _, mul_pow, Real.sq_sqrt hcP_min_pos.le]
      exact hcP_min_le _
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hdiv := mul_le_mul_of_nonneg_left
    (hLk_ge.trans (hgeom.trans (add_le_add (mul_le_mul_of_nonneg_left hLx_le
      (pow_nonneg hlam_mem.1.le k)) le_rfl)))
    (inv_nonneg.mpr (Real.sqrt_nonneg cP_min))
  have hsqrt_pos : 0 < Real.sqrt cP_min := Real.sqrt_pos.mpr hcP_min_pos
  have hleft : (Real.sqrt cP_min)⁻¹ *
      (Real.sqrt cP_min * ‖closedLoopTraj A B G κ d k x w‖) =
      ‖closedLoopTraj A B G κ d k x w‖ := by field_simp [hsqrt_pos.ne']
  have hright : (Real.sqrt cP_min)⁻¹ * (lam ^ k * (Real.sqrt cP_max * ‖x‖) +
      (M_G / (1 - lam)) * seqInfNorm w) = lam ^ k * c * ‖x‖ + C_γ * seqInfNorm w := by
    have hc_eq : Real.sqrt cP_max / Real.sqrt cP_min = c :=
      (Real.sqrt_div hcP_max_pos.le cP_min).symm
    dsimp only [C_γ]
    rw [mul_add, ← hc_eq]
    field_simp [hsqrt_pos.ne', h1_lam_pos.ne']
  rwa [hleft, hright] at hdiv

/-- Uniform-in-$d$ pathwise ISS bound under bounded feasible set $\mathcal{X}$. -/
private lemma theorem_iss_uniform_of_bdd {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hQ : Q.PosDef) (hX_bdd : Bornology.IsBounded (feasibleSet A B G Z Xf W N))
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
      ∀ d ∈ compatibleAmbiguityParams W, ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∀ w : ℕ → DistSpace q, (∀ i : ℕ, w i ∈ W) →
          ‖closedLoopTraj A B G κ d k x w‖ ≤ lam ^ k * c * ‖x‖ + γ (seqInfNorm w) := by
  rcases (dynamicsRegularities_iff).mp hreg with
    ⟨_, _, _, _, _, _, _, h0W, hW_bdd, h0W_int, _, _, _, _, _, _⟩
  rcases (dareTerminalCost_iff).mp hdare with ⟨_, hP, _, _, _, _⟩
  have hterm := hdare.terminalCostConstraint hcost
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := exists_pos_mul_norm_sq_le_quadForm' hP
  obtain ⟨c₃, hc₃_pos, hc₃_le⟩ := exists_pos_mul_norm_sq_le_quadForm' hQ
  obtain ⟨c₂₀, _, hc₂₀_le⟩ :=
    optimalValue_upperbound_of_bdd_or_univ hreg hcost hterm (Or.inl hX_bdd)
  let c₂ := max c₂₀ (c₃ + 1)
  have hc₃_lt : c₃ < c₂ := lt_of_lt_of_le (lt_add_one c₃) (le_max_right _ _)
  have hc₂_pos : 0 < c₂ := hc₃_pos.trans hc₃_lt
  let μ := 1 - c₃ / c₂
  have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_one hc₂_pos).mpr hc₃_lt], by linarith [div_pos hc₃_pos hc₂_pos]⟩
  obtain ⟨RX₀, hRX₀⟩ := hX_bdd.subset_closedBall (0 : StateSpace n)
  let RX := max 1 RX₀
  have hRX_pos : 0 < RX := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx_norm {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) : ‖y‖ ≤ RX :=
    (show ‖y‖ ≤ RX₀ by simpa [Metric.mem_closedBall, dist_zero_right] using hRX₀ hy).trans
      (le_max_right _ _)
  let M := c₂ * RX ^ 2
  have hM_pos : 0 < M := mul_pos hc₂_pos (sq_pos_of_pos hRX_pos)
  obtain ⟨r₀', hr₀'_pos, hr₀'_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0W_int)
  let r₀ := r₀' / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₀'_pos
  have hr₀_ball : Metric.closedBall (0 : DistSpace q) r₀ ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀'_pos)).trans hr₀'_sub
  let K_lip := M / r₀
  have hK_lip_pos : 0 < K_lip := div_pos hM_pos hr₀_pos
  let lam := Real.sqrt μ
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hμ_mem.1, (Real.sqrt_lt' one_pos).mpr (by simpa using hμ_mem.2)⟩
  let c := Real.sqrt (c₂ / c₁)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hc₂_pos hc₁_pos)
  let C_γ := Real.sqrt (K_lip / (c₁ * (1 - μ)))
  have h1_μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_mem.2
  have hC_γ_pos : 0 < C_γ := Real.sqrt_pos.mpr (div_pos hK_lip_pos (mul_pos hc₁_pos h1_μ_pos))
  refine ⟨lam, hlam_mem, c, hc_pos, fun r ↦ C_γ * Real.sqrt r, isClassK_mul_sqrt hC_γ_pos, ?_⟩
  intro d hd k x hx w hw
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hd1 := hd_mem.1; have hd2 := hd_mem.2.1
  let H (y : StateSpace n) : ℝ :=
    optimalValue A B G Q R P Z Xf W N d y - (N : ℝ) * worstCaseStageTrace G P d
  have hH_lb {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
      c₁ * ‖y‖ ^ 2 ≤ H y := by
    have h1 := optimalValue_ge_dare_lowerBound hreg hcost hdare hd hy
    have h2 := hc₁_le y
    rw [terminalCost_def] at h1
    dsimp only [H]; linarith
  have hH_nn {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) : 0 ≤ H y :=
    (mul_nonneg hc₁_pos.le (sq_nonneg _)).trans (hH_lb hy)
  have hH_ub {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
      H y ≤ c₂ * ‖y‖ ^ 2 := by
    have h1 := hc₂₀_le d hd y hy
    have h2 : c₂₀ * ‖y‖ ^ 2 ≤ c₂ * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    dsimp only [H]; linarith
  have hH_M {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) : H y ≤ M :=
    (hH_ub hy).trans (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg y, hx_norm hy]) (hx_norm hy)) hc₂_pos.le)
  have hH_conv : ConvexOn ℝ (feasibleSet A B G Z Xf W N) H := by
    have hcv := convexOn_optimalValue (N := N) (A := A) (B := B) (G := G) (Q := Q) (R := R) (P := P)
      hreg hd1 hd2
    refine ⟨hcv.1, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    have h1 := hcv.2 hy₁ hy₂ ha hb hab
    dsimp only [H, smul_eq_mul] at h1 ⊢
    calc a * (optimalValue A B G Q R P Z Xf W N d y₁ - (N : ℝ) * worstCaseStageTrace G P d) +
          b * (optimalValue A B G Q R P Z Xf W N d y₂ - (N : ℝ) * worstCaseStageTrace G P d)
        = (a * optimalValue A B G Q R P Z Xf W N d y₁ +
            b * optimalValue A B G Q R P Z Xf W N d y₂) -
            (a + b) * ((N : ℝ) * worstCaseStageTrace G P d) := by ring
      _ = (a * optimalValue A B G Q R P Z Xf W N d y₁ +
            b * optimalValue A B G Q R P Z Xf W N d y₂) -
            (N : ℝ) * worstCaseStageTrace G P d := by rw [hab, one_mul]
      _ ≥ optimalValue A B G Q R P Z Xf W N d (a • y₁ + b • y₂) -
            (N : ℝ) * worstCaseStageTrace G P d := by linarith
  have hrpi := ((isRPI_iff).mp (feasibleSet_isRPI hN hcost hterm hκ)).2
  have hstep {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N)
      {w₀ : DistSpace q} (hw₀ : w₀ ∈ W) :
      H (closedLoopStep A B G κ d y w₀) ≤ μ * H y + K_lip * ‖w₀‖ := by
    obtain ⟨hxhat_feas, hnom⟩ := optimalValue_nominal_step_le hN hreg hcost hdare hκ hd hy
    let xhat := A.toEuclideanLin y + B.toEuclideanLin (κ d y)
    have hnom_H : H xhat ≤ μ * H y := by
      have hst : c₃ * ‖y‖ ^ 2 ≤ stageCost Q R y (κ d y) := by
        rw [stageCost_def]
        linarith [hc₃_le y, quadForm_nonneg' (posSemidefCost_iff.mp hcost).2.1 (κ d y)]
      have hsub : H xhat ≤ H y - c₃ * ‖y‖ ^ 2 := by dsimp only [H]; linarith
      have hupp := hH_ub hy
      have hneg_y : -c₃ * ‖y‖ ^ 2 ≤ -(c₃ / c₂) * H y := by
        have hmul := mul_le_mul_of_nonneg_left hupp (div_nonneg hc₃_pos.le hc₂_pos.le)
        rw [← mul_assoc, div_mul_cancel₀ _ hc₂_pos.ne'] at hmul
        linarith
      have hμ_eq : μ * H y = H y - (c₃ / c₂) * H y := by dsimp only [μ]; ring
      linarith
    have hxplus_eq : closedLoopStep A B G κ d y w₀ = xhat + G.toEuclideanLin w₀ :=
      closedLoopStep_apply A B G κ d y w₀
    by_cases hw_zero : ‖w₀‖ = 0
    · have hw_eq0 : w₀ = 0 := norm_eq_zero.mp hw_zero
      rw [hxplus_eq, hw_eq0, map_zero, add_zero, norm_zero, mul_zero, add_zero]
      exact hnom_H
    · have hw_pos : 0 < ‖w₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw_zero)
      by_cases hw_le : ‖w₀‖ ≤ r₀
      · let t := ‖w₀‖ / r₀
        have ht_pos : 0 < t := div_pos hw_pos hr₀_pos
        have ht_le : t ≤ 1 := (div_le_one hr₀_pos).mpr hw_le
        let w_ext := (r₀ / ‖w₀‖) • w₀
        have hw_ext_mem : w_ext ∈ W := hr₀_ball <| by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
            (div_nonneg hr₀_pos.le hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
        let z_ext := closedLoopStep A B G κ d y w_ext
        have hz_ext_feas : z_ext ∈ feasibleSet A B G Z Xf W N := hrpi y hy w_ext hw_ext_mem d hd
        have hcombo : (1 - t) • xhat + t • z_ext = closedLoopStep A B G κ d y w₀ := by
          have hz_eq : z_ext = xhat + G.toEuclideanLin w_ext :=
            closedLoopStep_apply A B G κ d y w_ext
          have ht_mul : t * (r₀ / ‖w₀‖) = 1 := by
            dsimp only [t]; field_simp [hr₀_pos.ne', hw_pos.ne']
          rw [hz_eq, hxplus_eq, smul_add (a := t), ← map_smul, smul_smul, ht_mul, one_smul]
          module
        have hcv := hH_conv.2 hxhat_feas hz_ext_feas (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
        rw [hcombo] at hcv
        have h1 : (1 - t) * H xhat ≤ 1 * H xhat :=
          mul_le_mul_of_nonneg_right (by linarith) (hH_nn hxhat_feas)
        have h2 : t * H z_ext ≤ t * M :=
          mul_le_mul_of_nonneg_left (hH_M hz_ext_feas) ht_pos.le
        have htM : t * M = K_lip * ‖w₀‖ := by
          dsimp only [t, K_lip]; ring
        change H (closedLoopStep A B G κ d y w₀) ≤ (1 - t) * H xhat + t * H z_ext at hcv
        linarith
      · have hw_gt : r₀ < ‖w₀‖ := lt_of_not_ge hw_le
        have hxplus_feas : closedLoopStep A B G κ d y w₀ ∈ feasibleSet A B G Z Xf W N :=
          hrpi y hy w₀ hw₀ d hd
        have hM_le : M ≤ K_lip * ‖w₀‖ := by
          calc M = K_lip * r₀ := by dsimp only [K_lip]; field_simp [hr₀_pos.ne']
            _ ≤ K_lip * ‖w₀‖ := mul_le_mul_of_nonneg_left hw_gt.le hK_lip_pos.le
        have hμH_nn : 0 ≤ μ * H y := mul_nonneg hμ_mem.1.le (hH_nn hy)
        linarith [hH_M hxplus_feas]
  obtain ⟨hwinf_nn, hwinf_le⟩ := norm_le_seqInfNorm hW_bdd hw
  have htraj_feas := closedLoopTraj_mem_feasibleSet hN hcost hterm hκ hd hx hw
  have hH_iter :
      H (closedLoopTraj A B G κ d k x w) ≤
        μ ^ k * H x + (K_lip / (1 - μ)) * seqInfNorm w := by
    induction k with
    | zero =>
        rw [closedLoopTraj_zero, pow_zero, one_mul]
        exact le_add_of_nonneg_right
          (mul_nonneg (div_nonneg hK_lip_pos.le h1_μ_pos.le) hwinf_nn)
    | succ k ih =>
        have hst := hstep (htraj_feas k) (hw k)
        have hst' : H (closedLoopTraj A B G κ d (k + 1) x w) ≤
            μ * H (closedLoopTraj A B G κ d k x w) + K_lip * seqInfNorm w := by
          rw [closedLoopTraj_succ]
          linarith [mul_le_mul_of_nonneg_left (hwinf_le k) hK_lip_pos.le]
        have hmul := mul_le_mul_of_nonneg_left ih hμ_mem.1.le
        have h1ne : 1 - μ ≠ 0 := h1_μ_pos.ne'
        have hgeom_eq : μ * ((K_lip / (1 - μ)) * seqInfNorm w) + K_lip * seqInfNorm w =
            (K_lip / (1 - μ)) * seqInfNorm w := by
          field_simp; ring
        calc H (closedLoopTraj A B G κ d (k + 1) x w)
            ≤ μ * H (closedLoopTraj A B G κ d k x w) + K_lip * seqInfNorm w := hst'
          _ ≤ μ * (μ ^ k * H x + (K_lip / (1 - μ)) * seqInfNorm w) + K_lip * seqInfNorm w :=
              add_le_add hmul le_rfl
          _ = μ ^ (k + 1) * H x + (K_lip / (1 - μ)) * seqInfNorm w := by
              rw [pow_succ', mul_add, ← mul_assoc, add_assoc, hgeom_eq]
  have hsq_le : ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ≤
      μ ^ k * (c₂ / c₁) * ‖x‖ ^ 2 + (K_lip / (c₁ * (1 - μ))) * seqInfNorm w := by
    have hcomb := (hH_lb (htraj_feas k)).trans (hH_iter.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hH_ub hx) (pow_nonneg hμ_mem.1.le k)) le_rfl))
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hc₁_pos.le)
    have hl : c₁⁻¹ * (c₁ * ‖closedLoopTraj A B G κ d k x w‖ ^ 2) =
        ‖closedLoopTraj A B G κ d k x w‖ ^ 2 := by field_simp [hc₁_pos.ne']
    have hr : c₁⁻¹ * (μ ^ k * (c₂ * ‖x‖ ^ 2) + (K_lip / (1 - μ)) * seqInfNorm w) =
        μ ^ k * (c₂ / c₁) * ‖x‖ ^ 2 + (K_lip / (c₁ * (1 - μ))) * seqInfNorm w := by
      field_simp [hc₁_pos.ne', h1_μ_pos.ne']
    rwa [hl, hr] at hmul
  have h1 : ‖closedLoopTraj A B G κ d k x w‖ ≤
      Real.sqrt (μ ^ k * (c₂ / c₁) * ‖x‖ ^ 2 + (K_lip / (c₁ * (1 - μ))) * seqInfNorm w) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_le
  have h2 := sqrt_add_le_sqrt_add'
    (mul_nonneg (mul_nonneg (pow_nonneg hμ_mem.1.le k) (div_nonneg hc₂_pos.le hc₁_pos.le))
      (sq_nonneg ‖x‖))
    (mul_nonneg (div_nonneg hK_lip_pos.le (mul_pos hc₁_pos h1_μ_pos).le) hwinf_nn)
  have h3 : Real.sqrt (μ ^ k * (c₂ / c₁) * ‖x‖ ^ 2) = lam ^ k * c * ‖x‖ := by
    rw [Real.sqrt_mul (mul_nonneg (pow_nonneg hμ_mem.1.le k) (div_nonneg hc₂_pos.le hc₁_pos.le)),
      Real.sqrt_mul (pow_nonneg hμ_mem.1.le k), sqrt_pow_eq' hμ_mem.1.le k,
      Real.sqrt_sq (norm_nonneg x)]
  have h4 : Real.sqrt ((K_lip / (c₁ * (1 - μ))) * seqInfNorm w) = C_γ * Real.sqrt (seqInfNorm w) :=
    Real.sqrt_mul (div_nonneg hK_lip_pos.le (mul_pos hc₁_pos h1_μ_pos).le) _
  exact h1.trans (h2.trans_eq (by rw [h3, h4]))

/-- Uniform-in-$d$ **Theorem 3.4 (Pathwise ISS)** (`\label{thm:iss}`, `paper.tex:478-484`): under
Assumptions 2.1(ii), 2.2, 3.2, and 3.3, there exist $\lambda \in (0, 1)$, $c > 0$, and
$\gamma \in \mathcal{K}$ independent of $d \in \mathcal{D}$ such that
$|\phi_d(k; x, \mathbf{w}_\infty)| \le \lambda^k c |x| + \gamma(\|\mathbf{w}_\infty\|)$
for all $d \in \mathcal{D}$, $k \ge 0$, $x \in \mathcal{X}$, and $\mathbf{w}_\infty \in
\mathbb{W}^\infty$. -/
theorem theorem_iss_uniform {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
      ∀ d ∈ compatibleAmbiguityParams W, ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∀ w : ℕ → DistSpace q, (∀ i : ℕ, w i ∈ W) →
          ‖closedLoopTraj A B G κ d k x w‖ ≤ lam ^ k * c * ‖x‖ + γ (seqInfNorm w) := by
  rcases (posDefStageCost_iff).mp htrack with ⟨hQ, hX_bdd | hXf_univ⟩
  · exact theorem_iss_uniform_of_bdd hN hreg hcost hQ hX_bdd hdare hκ
  · exact theorem_iss_uniform_of_xf_univ hN hreg hcost hQ hXf_univ hdare hκ

/-- **Theorem 3.4 (`\label{thm:iss}`, `paper.tex:478-484`, proof `784-837`)**: under Assumptions
2.1(ii), 2.2, 3.2, and 3.3, for every $d \in \mathcal{D}$, the origin is pathwise ISS for the
closed-loop DRMPC system `\eqref{eq:cl}`: there exist $\lambda \in (0, 1)$, $c > 0$, and
$\gamma \in \mathcal{K}$ such that
$|\phi_d(k; x, \mathbf{w}_\infty)| \le \lambda^k c |x| + \gamma(\|\mathbf{w}_\infty\|)$
for all $k \ge 0$, $x \in \mathcal{X}$, and $\mathbf{w}_\infty \in \mathbb{W}^\infty$. -/
theorem theorem_iss {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∀ d ∈ compatibleAmbiguityParams W,
      ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
        ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N,
          ∀ w : ℕ → DistSpace q, (∀ i : ℕ, w i ∈ W) →
            ‖closedLoopTraj A B G κ d k x w‖ ≤ lam ^ k * c * ‖x‖ + γ (seqInfNorm w) :=
  fun d hd ↦
    let ⟨lam, hlam, c, hc, γ, hγ, h⟩ := theorem_iss_uniform hN hreg hcost htrack hdare hκ
    ⟨lam, hlam, c, hc, γ, hγ, h d hd⟩

end PathwiseISS

end Papers.arxiv_2309_12758
