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

public import Papers.arxiv_2309_12758.DetectableStageCost
public import Papers.arxiv_2309_12758.PathwiseISS

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Remark 3.1 Extension: Pathwise Input-to-State Stability under Detectability

Formalization of the Remark 3.1 (`\label{rem:detectable}`, `paper.tex:516-518`) extension of
Theorem 3.4 (`\label{thm:iss}`) of Robert D. McAllister and Peyman Mohajerin Esfahani,
*Distributionally Robust Model Predictive Control: Closed-loop Guarantees and Scalable Algorithms*,
`arXiv:2309.12758v1`, under `DetectableStageCost` and `DARETerminalCost`, using the composite
Lyapunov matrix $P + \alpha W_{\mathrm{ioss}}$ (for $\mathbb{X}_f = \mathbb{R}^n$) and the
shifted optimal-value plus IOSS Lyapunov function (for bounded $\mathcal{X}$), all under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».theorem_iss_uniform_of_detectable`: uniform-in-$d$ Remark 3.1
  extension of `theorem_iss_uniform` under `DetectableStageCost` and `DARETerminalCost`.
- `Papers.«arxiv-2309.12758».theorem_iss_of_detectable`: per-$d$ Remark 3.1 extension of
  `theorem_iss` (`Theorem 3.4`, `\label{thm:iss}`).

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v1`):
- Section 3.3, Remark 3.1 (`516-518`): `theorem_iss_uniform_of_detectable`,
  `theorem_iss_of_detectable`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2309_12758

open Matrix
open scoped InnerProductSpace BigOperators MatrixOrder

section DetectableISS

private lemma sqrt_add_le_sqrt_add_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma sqrt_pow_eq_local {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private lemma isClassK_mul_id_local {C : ℝ} (hC : 0 < C) : IsClassK (fun r : ℝ ↦ C * r) := by
  rw [isClassK_iff]
  exact ⟨continuousOn_const.mul continuousOn_id,
    fun _ _ _ _ hab ↦ mul_lt_mul_of_pos_left hab hC, mul_zero C⟩

private lemma isClassK_mul_sqrt_local {C : ℝ} (hC : 0 < C) :
    IsClassK (fun r : ℝ ↦ C * Real.sqrt r) := by
  rw [isClassK_iff]
  exact ⟨continuousOn_const.mul Real.continuous_sqrt.continuousOn,
    fun _ ha _ _ hab ↦ mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ha hab) hC, by simp⟩

private lemma closedLoopTraj_mem_feasibleSet_local {n m q N : ℕ} (hN : 1 ≤ N)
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

/-- Uniform-in-$d$ pathwise ISS under `DetectableStageCost` when $\mathbb{X}_f = \mathbb{R}^n$. -/
private lemma theorem_iss_uniform_detectable_of_xf_univ {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hQ_psd : Q.PosSemidef) (hdet_pair : Matrix.IsDetectable A (CFC.sqrt Q))
    (hXf_univ : Xf = Set.univ) (hdare : DARETerminalCost A B G Q R P Z Xf W)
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
  obtain ⟨W_ioss, ρ, C_l, _, hW_pd, hρ_mem, hC_l_pos, _, hW_step⟩ :=
    exists_ioss_lyapunov (B := B) (G := G) hQ_psd hdet_pair hR
  let α : ℝ := 1 / (2 * C_l)
  have hα_pos : 0 < α := by positivity
  have hαCl : α * C_l = 1 / 2 := by dsimp only [α]; field_simp [hC_l_pos.ne']
  let M_ioss : Matrix (Fin n) (Fin n) ℝ := P + α • W_ioss
  have hM_pd : M_ioss.PosDef := posDef_add_smul hP hW_pd hα_pos
  have hM_quad (y : StateSpace n) : quadForm M_ioss y = quadForm P y + α * quadForm W_ioss y := by
    simp only [M_ioss, quadForm_eq_dotProduct_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  obtain ⟨cW_min, hcW_min_pos, hcW_min_le⟩ :=
    exists_pos_mul_norm_sq_le_quadForm_of_posDef hW_pd
  obtain ⟨cM_min, hcM_min_pos, hcM_min_le⟩ :=
    exists_pos_mul_norm_sq_le_quadForm_of_posDef hM_pd
  let c₃ : ℝ := α * (1 - ρ) * cW_min
  have hc₃_pos : 0 < c₃ := mul_pos (mul_pos hα_pos (sub_pos.mpr hρ_mem.2)) hcW_min_pos
  let cM_max : ℝ := max (c₃ + 1) ‖M_ioss.toEuclideanLin.toContinuousLinearMap‖
  have hc₃_lt : c₃ < cM_max := lt_of_lt_of_le (lt_add_one c₃) (le_max_left _ _)
  have hcM_max_pos : 0 < cM_max := hc₃_pos.trans hc₃_lt
  have hM_le (y : StateSpace n) : quadForm M_ioss y ≤ cM_max * ‖y‖ ^ 2 :=
    (quadForm_le_opNorm_mul_norm_sq M_ioss y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  let μ : ℝ := 1 - c₃ / cM_max
  have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_one hcM_max_pos).mpr hc₃_lt], by linarith [div_pos hc₃_pos hcM_max_pos]⟩
  let lam : ℝ := Real.sqrt μ
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hμ_mem.1, (Real.sqrt_lt' one_pos).mpr (by simpa using hμ_mem.2)⟩
  let L_M := (CFC.sqrt M_ioss).toEuclideanLin.toContinuousLinearMap
  let M_G : ℝ := ‖L_M‖ * ‖G.toEuclideanLin.toContinuousLinearMap‖ + 1
  have hM_G_pos : 0 < M_G := by positivity
  let c : ℝ := Real.sqrt (cM_max / cM_min)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hcM_max_pos hcM_min_pos)
  have h1_lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_mem.2
  let C_γ : ℝ := M_G / (Real.sqrt cM_min * (1 - lam))
  have hC_γ_pos : 0 < C_γ :=
    div_pos hM_G_pos (mul_pos (Real.sqrt_pos.mpr hcM_min_pos) h1_lam_pos)
  refine ⟨lam, hlam_mem, c, hc_pos, fun r ↦ C_γ * r, isClassK_mul_id_local hC_γ_pos, ?_⟩
  intro d hd k x _ w hw
  have hKf := (lemma_K_f hN hreg hcost hdare hκ).1
  let Kf := dareGain A B R P
  let Acl := A + B * Kf
  have hAcl_eq (y : StateSpace n) :
      A.toEuclideanLin y + B.toEuclideanLin (Kf.toEuclideanLin y) = Acl.toEuclideanLin y := by
    rw [← toEuclideanLin_mul_apply, ← LinearMap.add_apply, ← map_add]
  have hL_norm (y : StateSpace n) : ‖L_M y‖ ^ 2 = quadForm M_ioss y :=
    (quadForm_eq_norm_sq_cfcSqrt hM_pd.posSemidef y).symm
  have hAcl_contract (y : StateSpace n) : ‖L_M (Acl.toEuclideanLin y)‖ ≤ lam * ‖L_M y‖ := by
    have hcomp := stageCost_add_terminalCost_sub_of_dare (G := G) hR hP.posSemidef hricc y
      (Kf.toEuclideanLin y) 0
    have hKf_sub : Kf.toEuclideanLin y - (dareGain A B R P).toEuclideanLin y = 0 := sub_self _
    rw [hAcl_eq y, hKf_sub] at hcomp
    simp only [map_zero, inner_zero_right, mul_zero, add_zero, quadForm_apply] at hcomp
    have hP_drop : quadForm P (Acl.toEuclideanLin y) =
        quadForm P y - stageCost Q R y (Kf.toEuclideanLin y) := by
      have h : terminalCost P (Acl.toEuclideanLin y) =
          terminalCost P y - stageCost Q R y (Kf.toEuclideanLin y) := by linarith
      rwa [terminalCost_def] at h
    have hW_0 : quadForm W_ioss (Acl.toEuclideanLin y) ≤
        ρ * quadForm W_ioss y + C_l * stageCost Q R y (Kf.toEuclideanLin y) := by
      have h := hW_step y (Kf.toEuclideanLin y) 0
      rw [map_zero, add_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
        hAcl_eq y] at h
      exact h
    have hst_nn := stageCost_nonneg hcost y (Kf.toEuclideanLin y)
    have hM_drop : quadForm M_ioss (Acl.toEuclideanLin y) ≤
        quadForm M_ioss y - c₃ * ‖y‖ ^ 2 := by
      rw [hM_quad (Acl.toEuclideanLin y), hM_quad y, hP_drop]
      have hW_scaled := mul_le_mul_of_nonneg_left hW_0 hα_pos.le
      have h1 : α * (C_l * stageCost Q R y (Kf.toEuclideanLin y)) =
          (1 / 2 : ℝ) * stageCost Q R y (Kf.toEuclideanLin y) := by rw [← mul_assoc, hαCl]
      have h2 : c₃ * ‖y‖ ^ 2 ≤ α * (1 - ρ) * quadForm W_ioss y := by
        dsimp only [c₃]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcW_min_le y)
          (mul_nonneg hα_pos.le (sub_nonneg.mpr hρ_mem.2.le))
      nlinarith
    have hdiv_le : (c₃ / cM_max) * quadForm M_ioss y ≤ c₃ * ‖y‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hM_le y) (div_nonneg hc₃_pos.le hcM_max_pos.le)
      rwa [← mul_assoc, div_mul_cancel₀ _ hcM_max_pos.ne'] at hmul
    have hquad_le : quadForm M_ioss (Acl.toEuclideanLin y) ≤ μ * quadForm M_ioss y := by
      have hμ_eq : μ * quadForm M_ioss y =
          quadForm M_ioss y - (c₃ / cM_max) * quadForm M_ioss y := by
        dsimp only [μ]; ring
      linarith
    have hnorm_sq : ‖L_M (Acl.toEuclideanLin y)‖ ^ 2 ≤ (lam * ‖L_M y‖) ^ 2 := by
      rw [hL_norm (Acl.toEuclideanLin y), mul_pow, Real.sq_sqrt hμ_mem.1.le, hL_norm y]
      exact hquad_le
    exact le_of_sq_le_sq hnorm_sq (mul_nonneg hlam_mem.1.le (norm_nonneg _))
  obtain ⟨hwinf_nn, hwinf_le⟩ := norm_le_seqInfNorm hW_bdd hw
  have hstep_norm (i : ℕ) :
      ‖L_M (closedLoopTraj A B G κ d (i + 1) x w)‖ ≤
        lam * ‖L_M (closedLoopTraj A B G κ d i x w)‖ + M_G * seqInfNorm w := by
    let xi := closedLoopTraj A B G κ d i x w
    have hsplit : closedLoopTraj A B G κ d (i + 1) x w =
        Acl.toEuclideanLin xi + G.toEuclideanLin (w i) := by
      have hxi_Xf : xi ∈ Xf := hXf_univ ▸ Set.mem_univ xi
      rw [closedLoopTraj_succ, closedLoopStep_apply, hKf xi hxi_Xf d hd, hAcl_eq xi]
    rw [hsplit, map_add]
    have htri := norm_add_le (L_M (Acl.toEuclideanLin xi)) (L_M (G.toEuclideanLin (w i)))
    have hG_le : ‖L_M (G.toEuclideanLin (w i))‖ ≤ M_G * seqInfNorm w := by
      calc ‖L_M (G.toEuclideanLin (w i))‖
          ≤ ‖L_M‖ * ‖G.toEuclideanLin (w i)‖ := L_M.le_opNorm _
        _ ≤ ‖L_M‖ * (‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖w i‖) :=
            mul_le_mul_of_nonneg_left (G.toEuclideanLin.toContinuousLinearMap.le_opNorm _)
              (norm_nonneg _)
        _ ≤ M_G * ‖w i‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        _ ≤ M_G * seqInfNorm w := mul_le_mul_of_nonneg_left (hwinf_le i) hM_G_pos.le
    linarith [hAcl_contract xi]
  have hgeom :
      ‖L_M (closedLoopTraj A B G κ d k x w)‖ ≤
        lam ^ k * ‖L_M x‖ + (M_G / (1 - lam)) * seqInfNorm w := by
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
            (M_G / (1 - lam)) * seqInfNorm w := by field_simp; ring
        calc ‖L_M (closedLoopTraj A B G κ d (k + 1) x w)‖
            ≤ lam * ‖L_M (closedLoopTraj A B G κ d k x w)‖ + M_G * seqInfNorm w := hs
          _ ≤ lam * (lam ^ k * ‖L_M x‖ + (M_G / (1 - lam)) * seqInfNorm w) +
                M_G * seqInfNorm w := add_le_add hmul le_rfl
          _ = lam ^ (k + 1) * ‖L_M x‖ + (M_G / (1 - lam)) * seqInfNorm w := by
              rw [pow_succ', mul_add, ← mul_assoc, add_assoc, hgeom_eq]
  have hLx_le : ‖L_M x‖ ≤ Real.sqrt cM_max * ‖x‖ := by
    have hsq : ‖L_M x‖ ^ 2 ≤ (Real.sqrt cM_max * ‖x‖) ^ 2 := by
      rw [hL_norm x, mul_pow, Real.sq_sqrt hcM_max_pos.le]
      exact hM_le x
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hLk_ge : Real.sqrt cM_min * ‖closedLoopTraj A B G κ d k x w‖ ≤
      ‖L_M (closedLoopTraj A B G κ d k x w)‖ := by
    have hsq : (Real.sqrt cM_min * ‖closedLoopTraj A B G κ d k x w‖) ^ 2 ≤
        ‖L_M (closedLoopTraj A B G κ d k x w)‖ ^ 2 := by
      rw [hL_norm _, mul_pow, Real.sq_sqrt hcM_min_pos.le]
      exact hcM_min_le _
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hdiv := mul_le_mul_of_nonneg_left
    (hLk_ge.trans (hgeom.trans (add_le_add (mul_le_mul_of_nonneg_left hLx_le
      (pow_nonneg hlam_mem.1.le k)) le_rfl)))
    (inv_nonneg.mpr (Real.sqrt_nonneg cM_min))
  have hsqrt_pos : 0 < Real.sqrt cM_min := Real.sqrt_pos.mpr hcM_min_pos
  have hleft : (Real.sqrt cM_min)⁻¹ *
      (Real.sqrt cM_min * ‖closedLoopTraj A B G κ d k x w‖) =
      ‖closedLoopTraj A B G κ d k x w‖ := by field_simp [hsqrt_pos.ne']
  have hright : (Real.sqrt cM_min)⁻¹ * (lam ^ k * (Real.sqrt cM_max * ‖x‖) +
      (M_G / (1 - lam)) * seqInfNorm w) = lam ^ k * c * ‖x‖ + C_γ * seqInfNorm w := by
    have hc_eq : Real.sqrt cM_max / Real.sqrt cM_min = c :=
      (Real.sqrt_div hcM_max_pos.le cM_min).symm
    dsimp only [C_γ]
    rw [mul_add, ← hc_eq]
    field_simp [hsqrt_pos.ne', h1_lam_pos.ne']
  rwa [hleft, hright] at hdiv

/-- Uniform-in-$d$ pathwise ISS under `DetectableStageCost` when $\mathcal{X}$ is bounded. -/
private lemma theorem_iss_uniform_detectable_of_bdd {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hQ_psd : Q.PosSemidef) (hdet_pair : Matrix.IsDetectable A (CFC.sqrt Q))
    (hX_bdd : Bornology.IsBounded (feasibleSet A B G Z Xf W N))
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
      ∀ d ∈ compatibleAmbiguityParams W, ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∀ w : ℕ → DistSpace q, (∀ i : ℕ, w i ∈ W) →
          ‖closedLoopTraj A B G κ d k x w‖ ≤ lam ^ k * c * ‖x‖ + γ (seqInfNorm w) := by
  rcases (dynamicsRegularities_iff).mp hreg with
    ⟨_, _, _, _, _, _, _, _, hW_bdd, h0W_int, _, _, _, _, _, _⟩
  rcases (dareTerminalCost_iff).mp hdare with ⟨hR, hP, _, _, _, _⟩
  have hterm := hdare.terminalCostConstraint hcost
  obtain ⟨W_ioss, ρ, C_l, _, hW_pd, hρ_mem, hC_l_pos, _, hW_step⟩ :=
    exists_ioss_lyapunov (B := B) (G := G) hQ_psd hdet_pair hR
  obtain ⟨cW_min, hcW_min_pos, hcW_min_le⟩ :=
    exists_pos_mul_norm_sq_le_quadForm_of_posDef hW_pd
  obtain ⟨c₂₀, _, hc₂₀_le⟩ :=
    optimalValue_upperbound_of_bdd_or_univ hreg hcost hterm (Or.inl hX_bdd)
  let α : ℝ := 1 / (2 * C_l)
  have hα_pos : 0 < α := by positivity
  have hαCl : α * C_l = 1 / 2 := by dsimp only [α]; field_simp [hC_l_pos.ne']
  let cW_max : ℝ := ‖W_ioss.toEuclideanLin.toContinuousLinearMap‖ + 1
  have hW_ub (y : StateSpace n) : quadForm W_ioss y ≤ cW_max * ‖y‖ ^ 2 :=
    (quadForm_le_opNorm_mul_norm_sq W_ioss y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  let c₁ : ℝ := α * cW_min
  have hc₁_pos : 0 < c₁ := mul_pos hα_pos hcW_min_pos
  let c₃ : ℝ := α * (1 - ρ) * cW_min
  have hc₃_pos : 0 < c₃ := mul_pos (mul_pos hα_pos (sub_pos.mpr hρ_mem.2)) hcW_min_pos
  let c₂ : ℝ := max (c₂₀ + α * cW_max) (c₃ + 1)
  have hc₃_lt : c₃ < c₂ := lt_of_lt_of_le (lt_add_one c₃) (le_max_right _ _)
  have hc₂_pos : 0 < c₂ := hc₃_pos.trans hc₃_lt
  let μ : ℝ := 1 - c₃ / c₂
  have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_one hc₂_pos).mpr hc₃_lt], by linarith [div_pos hc₃_pos hc₂_pos]⟩
  obtain ⟨RX₀, hRX₀⟩ := hX_bdd.subset_closedBall (0 : StateSpace n)
  let RX : ℝ := max 1 RX₀
  have hRX_pos : 0 < RX := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx_norm {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) : ‖y‖ ≤ RX :=
    (show ‖y‖ ≤ RX₀ by simpa [Metric.mem_closedBall, dist_zero_right] using hRX₀ hy).trans
      (le_max_right _ _)
  let M : ℝ := c₂ * RX ^ 2
  have hM_pos : 0 < M := mul_pos hc₂_pos (sq_pos_of_pos hRX_pos)
  obtain ⟨r₀', hr₀'_pos, hr₀'_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0W_int)
  let r₀ : ℝ := r₀' / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₀'_pos
  have hr₀_ball : Metric.closedBall (0 : DistSpace q) r₀ ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀'_pos)).trans hr₀'_sub
  let K_lip : ℝ := M / r₀
  have hK_lip_pos : 0 < K_lip := div_pos hM_pos hr₀_pos
  let lam : ℝ := Real.sqrt μ
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hμ_mem.1, (Real.sqrt_lt' one_pos).mpr (by simpa using hμ_mem.2)⟩
  let c : ℝ := Real.sqrt (c₂ / c₁)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hc₂_pos hc₁_pos)
  have h1_μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_mem.2
  let C_γ : ℝ := Real.sqrt (K_lip / (c₁ * (1 - μ)))
  have hC_γ_pos : 0 < C_γ := Real.sqrt_pos.mpr (div_pos hK_lip_pos (mul_pos hc₁_pos h1_μ_pos))
  refine ⟨lam, hlam_mem, c, hc_pos, fun r ↦ C_γ * Real.sqrt r, isClassK_mul_sqrt_local hC_γ_pos, ?_⟩
  intro d hd k x hx w hw
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hd1 := hd_mem.1; have hd2 := hd_mem.2.1
  let H_ioss (y : StateSpace n) : ℝ :=
    (optimalValue A B G Q R P Z Xf W N d y - (N : ℝ) * worstCaseStageTrace G P d) +
      α * quadForm W_ioss y
  have hH_lb {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
      c₁ * ‖y‖ ^ 2 ≤ H_ioss y := by
    have h1 := optimalValue_ge_dare_lowerBound hreg hcost hdare hd hy
    have hP_nn : 0 ≤ terminalCost P y := by
      rw [terminalCost_def]; exact quadForm_nonneg_of_posSemidef hP.posSemidef y
    have hW_lb : c₁ * ‖y‖ ^ 2 ≤ α * quadForm W_ioss y := by
      dsimp only [c₁]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcW_min_le y) hα_pos.le
    dsimp only [H_ioss]; linarith
  have hH_nn {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) : 0 ≤ H_ioss y :=
    (mul_nonneg hc₁_pos.le (sq_nonneg _)).trans (hH_lb hy)
  have hH_ub {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
      H_ioss y ≤ c₂ * ‖y‖ ^ 2 := by
    have h1 := hc₂₀_le d hd y hy
    have h2 := mul_le_mul_of_nonneg_left (hW_ub y) hα_pos.le
    have h3 : (c₂₀ + α * cW_max) * ‖y‖ ^ 2 ≤ c₂ * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    dsimp only [H_ioss]; linarith
  have hH_M {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) : H_ioss y ≤ M :=
    (hH_ub hy).trans (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg y, hx_norm hy]) (hx_norm hy)) hc₂_pos.le)
  have hH_conv : ConvexOn ℝ (feasibleSet A B G Z Xf W N) H_ioss := by
    have hcv := convexOn_optimalValue (N := N) (A := A) (B := B) (G := G) (Q := Q) (R := R)
      (P := P) hreg hd1 hd2
    have hV_shift : ConvexOn ℝ (feasibleSet A B G Z Xf W N)
        (fun y ↦ optimalValue A B G Q R P Z Xf W N d y - (N : ℝ) * worstCaseStageTrace G P d) := by
      refine ⟨hcv.1, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
      have h1 := hcv.2 hy₁ hy₂ ha hb hab
      dsimp only [smul_eq_mul] at h1 ⊢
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
    have hW_cv : ConvexOn ℝ (feasibleSet A B G Z Xf W N) (fun y ↦ α * quadForm W_ioss y) :=
      (convexOn_quadForm_of_posSemidef hW_pd.posSemidef hcv.1).smul hα_pos.le
    exact hV_shift.add hW_cv
  have hrpi := ((isRPI_iff).mp (feasibleSet_isRPI hN hcost hterm hκ)).2
  have hstep {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N)
      {w₀ : DistSpace q} (hw₀ : w₀ ∈ W) :
      H_ioss (closedLoopStep A B G κ d y w₀) ≤ μ * H_ioss y + K_lip * ‖w₀‖ := by
    obtain ⟨hxhat_feas, hnom⟩ := optimalValue_nominal_step_le hN hreg hcost hdare hκ hd hy
    let xhat := A.toEuclideanLin y + B.toEuclideanLin (κ d y)
    have hnom_H : H_ioss xhat ≤ μ * H_ioss y := by
      have hW_0 : quadForm W_ioss xhat ≤ ρ * quadForm W_ioss y + C_l * stageCost Q R y (κ d y) := by
        have h := hW_step y (κ d y) 0
        rw [map_zero, add_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
        exact h
      have hW_scaled := mul_le_mul_of_nonneg_left hW_0 hα_pos.le
      have h1 : α * (C_l * stageCost Q R y (κ d y)) = (1 / 2 : ℝ) * stageCost Q R y (κ d y) := by
        rw [← mul_assoc, hαCl]
      have hst_nn := stageCost_nonneg hcost y (κ d y)
      have hdrop : c₃ * ‖y‖ ^ 2 ≤ α * (1 - ρ) * quadForm W_ioss y := by
        dsimp only [c₃]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcW_min_le y)
          (mul_nonneg hα_pos.le (sub_nonneg.mpr hρ_mem.2.le))
      have hsub : H_ioss xhat ≤ H_ioss y - c₃ * ‖y‖ ^ 2 := by
        dsimp only [H_ioss]; nlinarith
      have hneg_y : -c₃ * ‖y‖ ^ 2 ≤ -(c₃ / c₂) * H_ioss y := by
        have hmul := mul_le_mul_of_nonneg_left (hH_ub hy) (div_nonneg hc₃_pos.le hc₂_pos.le)
        rw [← mul_assoc, div_mul_cancel₀ _ hc₂_pos.ne'] at hmul
        linarith
      have hμ_eq : μ * H_ioss y = H_ioss y - (c₃ / c₂) * H_ioss y := by dsimp only [μ]; ring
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
        have h1 : (1 - t) * H_ioss xhat ≤ 1 * H_ioss xhat :=
          mul_le_mul_of_nonneg_right (by linarith) (hH_nn hxhat_feas)
        have h2 : t * H_ioss z_ext ≤ t * M :=
          mul_le_mul_of_nonneg_left (hH_M hz_ext_feas) ht_pos.le
        have htM : t * M = K_lip * ‖w₀‖ := by dsimp only [t, K_lip]; ring
        change H_ioss (closedLoopStep A B G κ d y w₀) ≤
          (1 - t) * H_ioss xhat + t * H_ioss z_ext at hcv
        linarith
      · have hw_gt : r₀ < ‖w₀‖ := lt_of_not_ge hw_le
        have hxplus_feas : closedLoopStep A B G κ d y w₀ ∈ feasibleSet A B G Z Xf W N :=
          hrpi y hy w₀ hw₀ d hd
        have hM_le : M ≤ K_lip * ‖w₀‖ := by
          calc M = K_lip * r₀ := by dsimp only [K_lip]; field_simp [hr₀_pos.ne']
            _ ≤ K_lip * ‖w₀‖ := mul_le_mul_of_nonneg_left hw_gt.le hK_lip_pos.le
        have hμH_nn : 0 ≤ μ * H_ioss y := mul_nonneg hμ_mem.1.le (hH_nn hy)
        linarith [hH_M hxplus_feas]
  obtain ⟨hwinf_nn, hwinf_le⟩ := norm_le_seqInfNorm hW_bdd hw
  have htraj_feas := closedLoopTraj_mem_feasibleSet_local hN hcost hterm hκ hd hx hw
  have hH_iter :
      H_ioss (closedLoopTraj A B G κ d k x w) ≤
        μ ^ k * H_ioss x + (K_lip / (1 - μ)) * seqInfNorm w := by
    induction k with
    | zero =>
        rw [closedLoopTraj_zero, pow_zero, one_mul]
        exact le_add_of_nonneg_right
          (mul_nonneg (div_nonneg hK_lip_pos.le h1_μ_pos.le) hwinf_nn)
    | succ k ih =>
        have hst := hstep (htraj_feas k) (hw k)
        have hst' : H_ioss (closedLoopTraj A B G κ d (k + 1) x w) ≤
            μ * H_ioss (closedLoopTraj A B G κ d k x w) + K_lip * seqInfNorm w := by
          rw [closedLoopTraj_succ]
          linarith [mul_le_mul_of_nonneg_left (hwinf_le k) hK_lip_pos.le]
        have hmul := mul_le_mul_of_nonneg_left ih hμ_mem.1.le
        have h1ne : 1 - μ ≠ 0 := h1_μ_pos.ne'
        have hgeom_eq : μ * ((K_lip / (1 - μ)) * seqInfNorm w) + K_lip * seqInfNorm w =
            (K_lip / (1 - μ)) * seqInfNorm w := by field_simp; ring
        calc H_ioss (closedLoopTraj A B G κ d (k + 1) x w)
            ≤ μ * H_ioss (closedLoopTraj A B G κ d k x w) + K_lip * seqInfNorm w := hst'
          _ ≤ μ * (μ ^ k * H_ioss x + (K_lip / (1 - μ)) * seqInfNorm w) + K_lip * seqInfNorm w :=
              add_le_add hmul le_rfl
          _ = μ ^ (k + 1) * H_ioss x + (K_lip / (1 - μ)) * seqInfNorm w := by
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
  have h2 := sqrt_add_le_sqrt_add_local
    (mul_nonneg (mul_nonneg (pow_nonneg hμ_mem.1.le k) (div_nonneg hc₂_pos.le hc₁_pos.le))
      (sq_nonneg ‖x‖))
    (mul_nonneg (div_nonneg hK_lip_pos.le (mul_pos hc₁_pos h1_μ_pos).le) hwinf_nn)
  have h3 : Real.sqrt (μ ^ k * (c₂ / c₁) * ‖x‖ ^ 2) = lam ^ k * c * ‖x‖ := by
    rw [Real.sqrt_mul (mul_nonneg (pow_nonneg hμ_mem.1.le k) (div_nonneg hc₂_pos.le hc₁_pos.le)),
      Real.sqrt_mul (pow_nonneg hμ_mem.1.le k), sqrt_pow_eq_local hμ_mem.1.le k,
      Real.sqrt_sq (norm_nonneg x)]
  have h4 : Real.sqrt ((K_lip / (c₁ * (1 - μ))) * seqInfNorm w) =
      C_γ * Real.sqrt (seqInfNorm w) :=
    Real.sqrt_mul (div_nonneg hK_lip_pos.le (mul_pos hc₁_pos h1_μ_pos).le) _
  exact h1.trans (h2.trans_eq (by rw [h3, h4]))

/-- Uniform-in-$d$ **Remark 3.1 extension of Theorem 3.4 (Pathwise ISS)** (`\label{rem:detectable}`,
`\label{thm:iss}`, `paper.tex:516-518`): under `DetectableStageCost` and `DARETerminalCost`, the
closed-loop DRMPC system is pathwise ISS uniformly over $d \in \mathcal{D}$. -/
theorem theorem_iss_uniform_of_detectable {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdet : DetectableStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
      ∀ d ∈ compatibleAmbiguityParams W, ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∀ w : ℕ → DistSpace q, (∀ i : ℕ, w i ∈ W) →
          ‖closedLoopTraj A B G κ d k x w‖ ≤ lam ^ k * c * ‖x‖ + γ (seqInfNorm w) := by
  rcases (detectableStageCost_iff).mp hdet with ⟨hQ_psd, hdet_pair, hX_bdd | hXf_univ⟩
  · exact theorem_iss_uniform_detectable_of_bdd hN hreg hcost hQ_psd hdet_pair hX_bdd hdare hκ
  · exact theorem_iss_uniform_detectable_of_xf_univ hN hreg hcost hQ_psd hdet_pair hXf_univ hdare hκ

/-- **Remark 3.1 extension of Theorem 3.4 (Pathwise ISS)** (`\label{rem:detectable}`,
`\label{thm:iss}`, `paper.tex:516-518`): under `DetectableStageCost` and `DARETerminalCost`, for
every $d \in \mathcal{D}$ the origin is pathwise ISS for the closed-loop DRMPC system. -/
theorem theorem_iss_of_detectable {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdet : DetectableStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∀ d ∈ compatibleAmbiguityParams W,
      ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
        ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N,
          ∀ w : ℕ → DistSpace q, (∀ i : ℕ, w i ∈ W) →
            ‖closedLoopTraj A B G κ d k x w‖ ≤ lam ^ k * c * ‖x‖ + γ (seqInfNorm w) :=
  fun d hd ↦
    let ⟨lam, hlam, c, hc, γ, hγ, h⟩ :=
      theorem_iss_uniform_of_detectable hN hreg hcost hdet hdare hκ
    ⟨lam, hlam, c, hc, γ, hγ, h d hd⟩

end DetectableISS

end Papers.arxiv_2309_12758
