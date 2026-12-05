module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Sundar Aditya, Bruno Clerckx,
   "Multi-functional OFDM Signal Design for Integrated Sensing, Communications, and Power
   Transfer", arXiv:2311.00104 (v1), https://arxiv.org/abs/2311.00104. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2311_00104.ChannelMatrices
public import Papers.arxiv_2311_00104.PoweringMoments
public import Papers.arxiv_2311_00104.SensingAndComm
public import Papers.arxiv_2311_00104.SignalModel

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases

/-!
# Power-Allocation Subproblem `(P)` Optimization for Multi-functional OFDM ISCAP

This module formalizes Problem `(P1)`, its rank-1 relaxation and ADMM splitting `(P2)`, the
convexity of `zDC` in `P`, the first-order SCA Taylor surrogate `G^{(t)}`, the convex sensing
upper bound `\widetilde{UB}_{FAP}^{(t)}(P)`, and convexity / strict convexity of QCQP subproblem
`(P5)` from `RadComPow_double_column.tex` (§III-A and §III-B.1).
-/

public section
noncomputable section

namespace Papers.arxiv_2311_00104

open MeasureTheory Matrix Finset Real

/-! ### 1. Problem `(P1)`, Rank-1 Relaxation, and ADMM Split `(P2)` -/

section ProblemFormulation

/-- Feasibility predicate for the original non-convex problem `(P1)` (`eq_optimization_P1`). -/
def IsFeasibleP1 (K K_G M : ℕ) (B σnC Pmax Cmin Smax : ℝ) (hC : Fin K → ℂ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) : Prop :=
  P.trace ≤ Pmax ∧ commRateMat K B σnC hC σ ≥ Cmin ∧ aISPLDMat K K_G M P U ≤ Smax ∧
    U.PosSemidef ∧ U.rank = 1 ∧ (∀ i, 0 ≤ σ i) ∧ P = U + Matrix.diagonal σ

/-- Definitional unfolding of `IsFeasibleP1`. -/
theorem isFeasibleP1_def (K K_G M : ℕ) (B σnC Pmax Cmin Smax : ℝ) (hC : Fin K → ℂ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) :
    IsFeasibleP1 K K_G M B σnC Pmax Cmin Smax hC P U σ =
      (P.trace ≤ Pmax ∧ commRateMat K B σnC hC σ ≥ Cmin ∧ aISPLDMat K K_G M P U ≤ Smax ∧
        U.PosSemidef ∧ U.rank = 1 ∧ (∀ i, 0 ≤ σ i) ∧ P = U + Matrix.diagonal σ) := by rfl

/-- Feasibility predicate for the rank-1 relaxed problem `(P1)` (`eq_optimization_P2`). -/
def IsFeasibleP1Relaxed (K K_G M : ℕ) (B σnC Pmax Cmin Smax : ℝ) (hC : Fin K → ℂ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) : Prop :=
  P.trace ≤ Pmax ∧ commRateMat K B σnC hC σ ≥ Cmin ∧ aISPLDMat K K_G M P U ≤ Smax ∧
    U.PosSemidef ∧ (∀ i, 0 ≤ σ i) ∧ P = U + Matrix.diagonal σ

/-- Definitional unfolding of `IsFeasibleP1Relaxed`. -/
theorem isFeasibleP1Relaxed_def (K K_G M : ℕ) (B σnC Pmax Cmin Smax : ℝ) (hC : Fin K → ℂ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) :
    IsFeasibleP1Relaxed K K_G M B σnC Pmax Cmin Smax hC P U σ =
      (P.trace ≤ Pmax ∧ commRateMat K B σnC hC σ ≥ Cmin ∧ aISPLDMat K K_G M P U ≤ Smax ∧
        U.PosSemidef ∧ (∀ i, 0 ≤ σ i) ∧ P = U + Matrix.diagonal σ) := by rfl

/-- Every rank-1 outer product `ofdmUMat μR μI` has matrix rank at most `1`. -/
theorem ofdmUMat_rank_le_one {K : ℕ} (μR μI : Fin K → ℝ) : (ofdmUMat μR μI).rank ≤ 1 := by
  rw [ofdmUMat_def]; exact Matrix.rank_vecMulVec_le _ _

/-- Whenever `ofdmMeanVec μR μI ≠ 0`, `ofdmUMat μR μI` has exact rank `1`. -/
theorem ofdmUMat_rank_eq_one {K : ℕ} {μR μI : Fin K → ℝ}
    (hμ : ofdmMeanVec μR μI ≠ 0) : (ofdmUMat μR μI).rank = 1 := by
  apply le_antisymm (ofdmUMat_rank_le_one μR μI)
  let μ := ofdmMeanVec μR μI
  have hmul : (ofdmUMat μR μI).mulVecLin μ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hμ
    have hdot : 0 < μ ⬝ᵥ μ := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (μ i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have heq : (ofdmUMat μR μI).mulVecLin μ = (μ ⬝ᵥ μ) • μ := by
      ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, ofdmUMat_apply, dotProduct,
        Pi.smul_apply, smul_eq_mul, μ]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; exact smul_ne_zero hdot.ne' hμ
  exact Module.finrank_pos_iff.mpr
    ⟨⟨⟨(ofdmUMat μR μI).mulVecLin μ, μ, rfl⟩, 0, ne_of_apply_ne Subtype.val hmul⟩⟩

/-- Feasibility for `(P1)` implies feasibility for the rank-1 relaxed problem. -/
theorem isFeasibleP1_implies_relaxed {K K_G M : ℕ} {B σnC Pmax Cmin Smax : ℝ} {hC : Fin K → ℂ}
    {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {σ : Fin 2 × Fin K → ℝ}
    (h : IsFeasibleP1 K K_G M B σnC Pmax Cmin Smax hC P U σ) :
    IsFeasibleP1Relaxed K K_G M B σnC Pmax Cmin Smax hC P U σ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Any solution feasible for relaxed `(P1)` has PSD, symmetric `P` dominating `U` diagonally. -/
theorem isFeasibleP1Relaxed_implies_posSemidef_P {K K_G M : ℕ} {B σnC Pmax Cmin Smax : ℝ}
    {hC : Fin K → ℂ} {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {σ : Fin 2 × Fin K → ℝ}
    (h : IsFeasibleP1Relaxed K K_G M B σnC Pmax Cmin Smax hC P U σ) :
    P.PosSemidef ∧ P.IsSymm ∧ ∀ i, U.diag i ≤ P.diag i := by
  have hPSD : P.PosSemidef := by
    rw [h.2.2.2.2.2]; exact h.2.2.2.1.add (Matrix.PosSemidef.diagonal h.2.2.2.2.1)
  refine ⟨hPSD, hPSD.isHermitian.isSymm, fun i ↦ ?_⟩
  rw [h.2.2.2.2.2]
  simp only [Matrix.diag_apply, Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte]
  linarith [h.2.2.2.2.1 i]

/-- Any solution feasible for `(P1)` has PSD, symmetric `P` dominating `U` diagonally. -/
theorem isFeasibleP1_implies_posSemidef_P {K K_G M : ℕ} {B σnC Pmax Cmin Smax : ℝ}
    {hC : Fin K → ℂ} {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {σ : Fin 2 × Fin K → ℝ}
    (h : IsFeasibleP1 K K_G M B σnC Pmax Cmin Smax hC P U σ) :
    P.PosSemidef ∧ P.IsSymm ∧ ∀ i, U.diag i ≤ P.diag i :=
  isFeasibleP1Relaxed_implies_posSemidef_P (isFeasibleP1_implies_relaxed h)

/-- Non-vacuity of `(P1)` under valid parameter bounds using a rank-1 single-subcarrier mean. -/
theorem nonempty_isFeasibleP1 {K K_G M : ℕ} (hK : 1 ≤ K) (B σnC Pmax Cmin Smax : ℝ)
    (hC : Fin K → ℂ) (hPmax : 1 ≤ Pmax) (hCmin : Cmin ≤ 0)
    (hSmax : aISPLDMat K K_G M
      (ofdmUMat (fun k : Fin K ↦ if (k : ℕ) = 0 then 1 else 0) 0)
      (ofdmUMat (fun k : Fin K ↦ if (k : ℕ) = 0 then 1 else 0) 0) ≤ Smax) :
    ∃ P U σ, IsFeasibleP1 K K_G M B σnC Pmax Cmin Smax hC P U σ := by
  let μR : Fin K → ℝ := fun k ↦ if (k : ℕ) = 0 then 1 else 0
  let U₀ := ofdmUMat μR 0
  refine ⟨U₀, U₀, 0, ?_, ?_, hSmax, ofdmUMat_posSemidef μR 0, ?_, fun _ ↦ le_rfl, ?_⟩
  · rw [Matrix.trace, ofdmUMat_diag, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∑ k : Fin K, μR k ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hK⟩ (fun k _ hk ↦ by
        simp [μR, Fin.ext_iff] at hk ⊢; simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [μR]
    simpa [h0] using hPmax
  · simpa [commRateMat_def] using hCmin
  · exact ofdmUMat_rank_eq_one fun hzero ↦ by simpa [μR] using congrFun hzero (0, ⟨0, hK⟩)
  · simp [U₀]

/-- Extended-real indicator function `f_{I, P, U}(P, U)` in the ADMM split `(P2)`. -/
def indPU (K K_G M : ℕ) (Pmax Smax : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : EReal :=
  if P.trace ≤ Pmax ∧ aISPLDMat K K_G M P U ≤ Smax then 0 else ⊤

/-- Definitional unfolding of `indPU`. -/
theorem indPU_def (K K_G M : ℕ) (Pmax Smax : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    indPU K K_G M Pmax Smax P U =
      if P.trace ≤ Pmax ∧ aISPLDMat K K_G M P U ≤ Smax then 0 else ⊤ := by rfl

/-- Extended-real indicator function `f_{I, σ, U}(σ, U)` in the ADMM split `(P2)`. -/
def indSigmaU (K K_G M : ℕ) (B σnC Cmin Smax : ℝ) (hC : Fin K → ℂ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) : EReal :=
  @ite EReal
    (commRateMat K B σnC hC σ ≥ Cmin ∧ aISPLDMat K K_G M P U ≤ Smax ∧
      U.PosSemidef ∧ ∀ i, 0 ≤ σ i)
    (Classical.propDecidable _) 0 ⊤

/-- Definitional unfolding of `indSigmaU`. -/
theorem indSigmaU_def (K K_G M : ℕ) (B σnC Cmin Smax : ℝ) (hC : Fin K → ℂ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) :
    indSigmaU K K_G M B σnC Cmin Smax hC P U σ =
      @ite EReal
        (commRateMat K B σnC hC σ ≥ Cmin ∧ aISPLDMat K K_G M P U ≤ Smax ∧
          U.PosSemidef ∧ ∀ i, 0 ≤ σ i)
        (Classical.propDecidable _) 0 ⊤ := by rfl

/-- Vanishing of the ADMM indicator sum under `U + diag(σ) - P = 0` matches relaxed `(P1)`. -/
theorem indPU_add_indSigmaU_eq_zero_iff {K K_G M : ℕ} {B σnC Pmax Cmin Smax : ℝ}
    {hC : Fin K → ℂ} {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    {σ : Fin 2 × Fin K → ℝ} (hsplit : U + Matrix.diagonal σ - P = 0) :
    indPU K K_G M Pmax Smax P U + indSigmaU K K_G M B σnC Cmin Smax hC P U σ = 0 ↔
      IsFeasibleP1Relaxed K K_G M B σnC Pmax Cmin Smax hC P U σ := by
  classical
  have hP : P = U + Matrix.diagonal σ := (sub_eq_zero.mp hsplit).symm
  rw [indPU_def, indSigmaU_def, isFeasibleP1Relaxed_def]
  split_ifs with h1 h2
  · simp only [zero_add, true_iff]; exact ⟨h1.1, h2.1, h1.2, h2.2.2.1, h2.2.2.2, hP⟩
  · simp only [zero_add, EReal.top_ne_zero, false_iff]
    exact fun h ↦ h2 ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · simp only [add_zero, EReal.top_ne_zero, false_iff]; exact fun h ↦ h1 ⟨h.1, h.2.2.1⟩
  · simp only [EReal.top_add_top, EReal.top_ne_zero, false_iff]; exact fun h ↦ h1 ⟨h.1, h.2.2.1⟩

/-- ADMM `P`-subproblem augmented Lagrangian objective (`eq_ADMM_P`). -/
def admmObjP (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  -zDC K K_G a k₂ k₄ σnP P U_l +
    (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
      (U_l i j - P i j + Matrix.diagonal σ_l i j - V_l i j) ^ 2

/-- Definitional unfolding of `admmObjP`. -/
theorem admmObjP_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    admmObjP K K_G a k₂ k₄ σnP ρ U_l V_l σ_l P =
      -zDC K K_G a k₂ k₄ σnP P U_l +
        (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
          (U_l i j - P i j + Matrix.diagonal σ_l i j - V_l i j) ^ 2 := by rfl

/-- ADMM `(U, σ)`-subproblem augmented Lagrangian objective (`eq_ADMM_U`). -/
def admmObjU (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_next V_l U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) : ℝ :=
  -zDC K K_G a k₂ k₄ σnP P_next U +
    (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
      (-P_next i j + U i j + Matrix.diagonal σ i j - V_l i j) ^ 2

/-- Definitional unfolding of `admmObjU`. -/
theorem admmObjU_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_next V_l U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) :
    admmObjU K K_G a k₂ k₄ σnP ρ P_next V_l U σ =
      -zDC K K_G a k₂ k₄ σnP P_next U +
        (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
          (-P_next i j + U i j + Matrix.diagonal σ i j - V_l i j) ^ 2 := by rfl

/-- ADMM scaled dual variable update `V^{(l+1)}` (`eq_ADMM_v`). -/
def admmDualUpdate {K : ℕ} (V_l P_next U_next : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (σ_next : Fin 2 × Fin K → ℝ) : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  V_l + P_next - U_next - Matrix.diagonal σ_next

/-- Definitional unfolding of `admmDualUpdate`. -/
theorem admmDualUpdate_def {K : ℕ} (V_l P_next U_next : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (σ_next : Fin 2 × Fin K → ℝ) :
    admmDualUpdate V_l P_next U_next σ_next =
      V_l + P_next - U_next - Matrix.diagonal σ_next := by rfl

/-- On the `(P, U)`-feasible set, the extended-real ADMM `P`-subproblem equals `admmObjP`. -/
theorem admmObjP_add_indPU_eq_of_feasible {K K_G M : ℕ} {L : ℕ} (a : Fin L → ℂ)
    (k₂ k₄ σnP ρ Pmax Smax : ℝ) {P U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (σ_l : Fin 2 × Fin K → ℝ) (h1 : P.trace ≤ Pmax) (h2 : aISPLDMat K K_G M P U_l ≤ Smax) :
    (admmObjP K K_G a k₂ k₄ σnP ρ U_l V_l σ_l P : EReal) + indPU K K_G M Pmax Smax P U_l =
      admmObjP K K_G a k₂ k₄ σnP ρ U_l V_l σ_l P := by
  simp [indPU_def, h1, h2]

/-- On the `(σ, U)`-feasible set, the extended-real ADMM `(U, σ)`-subproblem equals `admmObjU`. -/
theorem admmObjU_add_indSigmaU_eq_of_feasible {K K_G M : ℕ} {L : ℕ} (a : Fin L → ℂ)
    (B σnC Cmin Smax k₂ k₄ σnP ρ : ℝ) (hC : Fin K → ℂ)
    {P_next V_l U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {σ : Fin 2 × Fin K → ℝ}
    (h1 : commRateMat K B σnC hC σ ≥ Cmin) (h2 : aISPLDMat K K_G M P_next U ≤ Smax)
    (h3 : U.PosSemidef) (h4 : ∀ i, 0 ≤ σ i) :
    (admmObjU K K_G a k₂ k₄ σnP ρ P_next V_l U σ : EReal) +
        indSigmaU K K_G M B σnC Cmin Smax hC P_next U σ =
      admmObjU K K_G a k₂ k₄ σnP ρ P_next V_l U σ := by
  classical
  simp [indSigmaU_def, h1, h2, h3, h4]

/-- If the primal split `U_next + diag(σ_next) - P_next = 0` holds, `admmDualUpdate` fixes `V`. -/
theorem admmDualUpdate_eq_self_of_split {K : ℕ}
    {V_l P_next U_next : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {σ_next : Fin 2 × Fin K → ℝ}
    (hsplit : U_next + Matrix.diagonal σ_next - P_next = 0) :
    admmDualUpdate V_l P_next U_next σ_next = V_l := by
  have hP : P_next = U_next + Matrix.diagonal σ_next := (sub_eq_zero.mp hsplit).symm
  rw [admmDualUpdate_def, hP]; abel

end ProblemFormulation

/-! ### 2. Convexity of `zDC` in `P` and First-Order Taylor Surrogate `G^{(t)}` -/

section ZDCConvexity

private lemma convexOn_add_fun {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    {f g : E → ℝ} (hf : ConvexOn ℝ S f) (hg : ConvexOn ℝ S g) :
    ConvexOn ℝ S (fun x ↦ f x + g x) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    simpa only [Pi.add_apply, smul_eq_mul] using (hf.add hg).2 hx hy ha hb hab⟩

private lemma convexOn_sum_fun {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) : ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const 0 hS
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hfun]; exact convexOn_add_fun (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma trace_vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (a b c d : ι → ℝ)
    (X : Matrix ι ι ℝ) :
    (Matrix.vecMulVec a b * X * Matrix.vecMulVec c d * X).trace =
      (b ⬝ᵥ (X *ᵥ c)) * (d ⬝ᵥ (X *ᵥ a)) := by
  have h1 : Matrix.vecMulVec a b * X = Matrix.vecMulVec a (b ᵥ* X) := Matrix.vecMulVec_mul a b X
  have h2 : Matrix.vecMulVec c d * X = Matrix.vecMulVec c (d ᵥ* X) := Matrix.vecMulVec_mul c d X
  have htr : ∀ x u y v : ι → ℝ,
      (Matrix.vecMulVec x u * Matrix.vecMulVec y v).trace = (u ⬝ᵥ y) * (v ⬝ᵥ x) := by
    intro x u y v
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.mul_assoc (Matrix.vecMulVec a b * X), h1, h2, htr,
    ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ} (hX : X.IsSymm)
    (u v : ι → ℝ) : u ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ (X *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, hX.eq]

/-- Exact sum-of-squares expansion of `Tr(M X M X)` for `M = u uᵀ + v vᵀ` and symmetric `X`. -/
theorem trace_rank2_mul_symm_mul_rank2_mul_symm {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    let M := Matrix.vecMulVec u u + Matrix.vecMulVec v v
    (M * X * M * X).trace =
      (u ⬝ᵥ (X *ᵥ u)) ^ 2 + 2 * (u ⬝ᵥ (X *ᵥ v)) ^ 2 + (v ⬝ᵥ (X *ᵥ v)) ^ 2 := by
  dsimp only; simp only [add_mul, mul_add, trace_add, trace_vecMulVec_mul_vecMulVec]
  rw [dotProduct_mulVec_symm hX v u]; ring

private lemma trace_rank2_mul_symm_nonneg {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    0 ≤ ((Matrix.vecMulVec u u + Matrix.vecMulVec v v) * X *
      (Matrix.vecMulVec u u + Matrix.vecMulVec v v) * X).trace := by
  rw [trace_rank2_mul_symm_mul_rank2_mul_symm u v hX]; positivity

private lemma convex_isSymm (ι : Type*) : Convex ℝ {X : Matrix ι ι ℝ | X.IsSymm} := by
  intro X hX Y hY _ _ _ _ _
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  rw [← hX.apply, ← hY.apply]

private lemma convexOn_sq_of_linear {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun x ↦ L x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'; nlinarith [mul_nonneg ha hb, sq_nonneg (L x - L y)]

private lemma convexOn_trace_sq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    ConvexOn ℝ Set.univ (fun X : Matrix ι ι ℝ ↦ (M * X).trace ^ 2) :=
  convexOn_sq_of_linear
    { toFun := fun X ↦ (M * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, trace_add]
      map_smul' := fun a X ↦ by rw [Matrix.mul_smul, trace_smul, RingHom.id_apply, smul_eq_mul] }

/-- Convexity of `X ↦ Tr(M X M X)` on symmetric matrices for `M = u uᵀ + v vᵀ`. -/
theorem convexOn_trace_rank2_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    let M := Matrix.vecMulVec u u + Matrix.vecMulVec v v
    ConvexOn ℝ {X : Matrix ι ι ℝ | X.IsSymm} (fun X ↦ (M * X * M * X).trace) := by
  dsimp only; refine ⟨convex_isSymm ι, fun X hX Y hY a b ha hb hab ↦ ?_⟩
  have hXY : (a • X + b • Y).IsSymm := convex_isSymm ι hX hY ha hb hab
  have hsub : (X - Y).IsSymm := by
    ext i j; simp [Matrix.transpose_apply, hX.apply, hY.apply]
  have hlin : ∀ w₁ w₂ : ι → ℝ, w₁ ⬝ᵥ ((a • X + b • Y) *ᵥ w₂) =
      a * (w₁ ⬝ᵥ (X *ᵥ w₂)) + b * (w₁ ⬝ᵥ (Y *ᵥ w₂)) := fun w₁ w₂ ↦ by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hnn : 0 ≤ a * b * ((u ⬝ᵥ ((X - Y) *ᵥ u)) ^ 2 + 2 * (u ⬝ᵥ ((X - Y) *ᵥ v)) ^ 2 +
      (v ⬝ᵥ ((X - Y) *ᵥ v)) ^ 2) := by
    refine mul_nonneg (mul_nonneg ha hb) ?_
    rw [← trace_rank2_mul_symm_mul_rank2_mul_symm u v hsub]
    exact trace_rank2_mul_symm_nonneg u v hsub
  simp only [Matrix.sub_mulVec, dotProduct_sub] at hnn
  dsimp only
  rw [trace_rank2_mul_symm_mul_rank2_mul_symm u v hX,
    trace_rank2_mul_symm_mul_rank2_mul_symm u v hY,
    trace_rank2_mul_symm_mul_rank2_mul_symm u v hXY, hlin, hlin, hlin, smul_eq_mul, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'; linarith

/-- Block-matrix reformulation of `zCP4` in terms of `BPrime` and `[P U; U P]` for symmetric `U`. -/
theorem zCP4_eq_BPrime (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (n : ℕ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (hU : U.IsSymm) :
    zCP4 K K_G a σnP n P U =
      (BPrime K K_G a n * Matrix.fromBlocks P U U P).trace ^ 2 +
        4 * σnP * (BPrime K K_G a n * Matrix.fromBlocks P U U P).trace +
        2 * (BPrime K K_G a n * Matrix.fromBlocks P U U P *
          BPrime K K_G a n * Matrix.fromBlocks P U U P).trace -
        2 * (ECP K K_G a n * U * (ECP K K_G a n)ᵀ * U).trace + 2 * σnP ^ 2 := by
  rw [zCP4_def, trace_BPrime_mul_blockP K K_G a n hU, trace_BPrime_blockP K K_G a n P hU,
    show (2 • (DCP K K_G a n * U)) = (2 : ℝ) • (DCP K K_G a n * U) by ext i j; simp [nsmul_eq_mul]]
  simp only [trace_add, trace_smul, smul_eq_mul]; ring

/-- Half-sample tilde block-matrix reformulation of `zCP4Tilde` for symmetric `U`. -/
theorem zCP4Tilde_eq_BPrimeTilde (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (n : ℕ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (hU : U.IsSymm) :
    zCP4Tilde K K_G a σnP n P U =
      (BPrimeTilde K K_G a n * Matrix.fromBlocks P U U P).trace ^ 2 +
        4 * σnP * (BPrimeTilde K K_G a n * Matrix.fromBlocks P U U P).trace +
        2 * (BPrimeTilde K K_G a n * Matrix.fromBlocks P U U P *
          BPrimeTilde K K_G a n * Matrix.fromBlocks P U U P).trace -
        2 * (ECPTilde K K_G a n * U * (ECPTilde K K_G a n)ᵀ * U).trace + 2 * σnP ^ 2 := by
  simpa only [zCP4Tilde_def, BPrimeTilde_def, ECPTilde_def] using
    zCP4_eq_BPrime K K_G (aTildeVec a) σnP n P hU

private lemma convexOn_affine_trace {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (α c : ℝ) :
    ConvexOn ℝ Set.univ (fun X : Matrix ι ι ℝ ↦ α * (M * X).trace + c) := by
  refine ⟨convex_univ, fun X _ Y _ a b _ _ hab ↦ ?_⟩
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
  have hc : c = a * c + b * c := by linear_combination -c * hab
  linarith

private lemma convexOn_block_quad {K : ℕ} (u v : (Fin 2 × Fin K) ⊕ (Fin 2 × Fin K) → ℝ)
    (U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (hU : U.IsSymm) (σnP c : ℝ) :
    let B := Matrix.vecMulVec u u + Matrix.vecMulVec v v
    ConvexOn ℝ {P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ | P.IsSymm}
      (fun P ↦ (B * Matrix.fromBlocks P U U P).trace ^ 2 +
        4 * σnP * (B * Matrix.fromBlocks P U U P).trace +
        2 * (B * Matrix.fromBlocks P U U P * B * Matrix.fromBlocks P U U P).trace + c) := by
  intro B; refine ⟨convex_isSymm _, fun P₁ hP₁ P₂ hP₂ a b ha hb hab ↦ ?_⟩
  have h1 := (convexOn_trace_sq B).2 (Set.mem_univ (Matrix.fromBlocks P₁ U U P₁))
    (Set.mem_univ (Matrix.fromBlocks P₂ U U P₂)) ha hb hab
  have h2 := (convexOn_trace_rank2_sq u v).2 (Matrix.IsSymm.fromBlocks hP₁ hU.eq hP₁)
    (Matrix.IsSymm.fromBlocks hP₂ hU.eq hP₂) ha hb hab
  have hblk : Matrix.fromBlocks (a • P₁ + b • P₂) U U (a • P₁ + b • P₂) =
      a • Matrix.fromBlocks P₁ U U P₁ + b • Matrix.fromBlocks P₂ U U P₂ := by
    have hU' : U = a • U + b • U := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hU']
    ext (i | i) (j | j) <;> simp
  dsimp only; rw [hblk]
  have h1' : (B * (a • Matrix.fromBlocks P₁ U U P₁ + b • Matrix.fromBlocks P₂ U U P₂)).trace ^ 2 ≤
      a * (B * Matrix.fromBlocks P₁ U U P₁).trace ^ 2 +
        b * (B * Matrix.fromBlocks P₂ U U P₂).trace ^ 2 := by
    simpa only [smul_eq_mul] using h1
  have h2' : (B * (a • Matrix.fromBlocks P₁ U U P₁ + b • Matrix.fromBlocks P₂ U U P₂) *
        B * (a • Matrix.fromBlocks P₁ U U P₁ + b • Matrix.fromBlocks P₂ U U P₂)).trace ≤
      a * (B * Matrix.fromBlocks P₁ U U P₁ * B * Matrix.fromBlocks P₁ U U P₁).trace +
        b * (B * Matrix.fromBlocks P₂ U U P₂ * B * Matrix.fromBlocks P₂ U U P₂).trace := by
    simpa only [B, smul_eq_mul] using h2
  have hlin : (B * (a • Matrix.fromBlocks P₁ U U P₁ + b • Matrix.fromBlocks P₂ U U P₂)).trace =
      a * (B * Matrix.fromBlocks P₁ U U P₁).trace +
        b * (B * Matrix.fromBlocks P₂ U U P₂).trace := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul]
  have hlin' : 4 * σnP *
      (B * (a • Matrix.fromBlocks P₁ U U P₁ + b • Matrix.fromBlocks P₂ U U P₂)).trace =
      a * (4 * σnP * (B * Matrix.fromBlocks P₁ U U P₁).trace) +
        b * (4 * σnP * (B * Matrix.fromBlocks P₂ U U P₂).trace) := by rw [hlin]; ring
  simp only [smul_eq_mul]
  have hc : c = a * c + b * c := by linear_combination -c * hab
  linarith [h1', h2', hlin']

/-- Convexity of `P ↦ zDC K K_G a k₂ k₄ σnP P U` on symmetric matrices for `0 ≤ k₂, k₄`. -/
theorem convexOn_zDC_in_P (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) {k₂ k₄ : ℝ} (σnP : ℝ)
    (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄)
    {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (hU : U.IsSymm) :
    ConvexOn ℝ {P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ | P.IsSymm}
      (fun P ↦ zDC K K_G a k₂ k₄ σnP P U) := by
  let S := {P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ | P.IsSymm}
  have hS : Convex ℝ S := convex_isSymm _
  have hdata4 : ∀ (a' : Fin L → ℂ) (r : ℕ), ConvexOn ℝ S (fun P ↦ zData4 K a' σnP r P U) :=
    fun a' r ↦ by
      let A := AData K a' r; let c₀ := -2 * (A * U * A * U).trace + 2 * σnP ^ 2
      have hfun : (fun P ↦ zData4 K a' σnP r P U) = fun P ↦ ((A * P).trace ^ 2 +
          (4 * σnP * (A * P).trace + c₀)) + 2 * (A * P * A * P).trace := by
        ext P; rw [zData4_def]; dsimp only [A, c₀]; ring
      rw [hfun]
      refine convexOn_add_fun (convexOn_add_fun
        ((convexOn_trace_sq A).subset (Set.subset_univ _) hS)
        ((convexOn_affine_trace A (4 * σnP) c₀).subset (Set.subset_univ _) hS)) ?_
      simpa only [← AData_def, Pi.smul_apply, smul_eq_mul] using
        (convexOn_trace_rank2_sq (aDataR K a' r) (aDataI K a' r)).smul (by norm_num : (0 : ℝ) ≤ 2)
  have hcp4 : ∀ (a' : Fin L → ℂ) (n : ℕ), ConvexOn ℝ S (fun P ↦ zCP4 K K_G a' σnP n P U) :=
    fun a' n ↦ by
      have hfun : (fun P ↦ zCP4 K K_G a' σnP n P U) =
          fun P ↦ (BPrime K K_G a' n * Matrix.fromBlocks P U U P).trace ^ 2 +
            4 * σnP * (BPrime K K_G a' n * Matrix.fromBlocks P U U P).trace +
            2 * (BPrime K K_G a' n * Matrix.fromBlocks P U U P *
              BPrime K K_G a' n * Matrix.fromBlocks P U U P).trace +
            (-2 * (ECP K K_G a' n * U * (ECP K K_G a' n)ᵀ * U).trace + 2 * σnP ^ 2) := by
        ext P; rw [zCP4_eq_BPrime K K_G a' σnP n P hU]; ring
      rw [hfun, BPrime_eq_vecMulVec]; exact convexOn_block_quad _ _ U hU σnP _
  have h1 := convexOn_sum_fun hS (Finset.range K_G) _ fun n _ ↦ by
    have hcp2 : ConvexOn ℝ S (fun P ↦ zCP2 K K_G a σnP n P U) := by
      have hfun : (fun P ↦ zCP2 K K_G a σnP n P U) = fun P ↦ 1 * (BCP K K_G a n * P).trace +
          (2 * (DCP K K_G a n * U).trace + σnP) := by
        ext P; rw [zCP2_def, trace_add, trace_smul, nsmul_eq_mul, Nat.cast_ofNat]; ring
      rw [hfun]; exact (convexOn_affine_trace (BCP K K_G a n) 1 _).subset (Set.subset_univ _) hS
    have hcp4T : ConvexOn ℝ S (fun P ↦ zCP4Tilde K K_G a σnP n P U) := by
      have hfun : (fun P ↦ zCP4Tilde K K_G a σnP n P U) =
          fun P ↦ zCP4 K K_G (aTildeVec a) σnP n P U := by
        ext P; rw [zCP4Tilde_def]
      rw [hfun]; exact hcp4 (aTildeVec a) n
    exact convexOn_add_fun (hcp2.smul hk₂)
      ((convexOn_add_fun (hcp4 a n) hcp4T).smul (by positivity : 0 ≤ 3 * k₄ / 4))
  have h2 := convexOn_sum_fun hS (Finset.Ico K_G (K + K_G)) _ fun n _ ↦ by
    have hd2 : ConvexOn ℝ S (fun P ↦ zData2 K a σnP (n - K_G) P) := by
      have hfun : (fun P ↦ zData2 K a σnP (n - K_G) P) =
          fun P ↦ 1 * (AData K a (n - K_G) * P).trace + σnP := by
        ext P; rw [zData2_def]; ring
      rw [hfun]; exact (convexOn_affine_trace (AData K a (n -
        K_G)) 1 σnP).subset (Set.subset_univ _) hS
    have hd4T : ConvexOn ℝ S (fun P ↦ zData4Tilde K a σnP (n - K_G) P U) := by
      have hfun : (fun P ↦ zData4Tilde K a σnP (n - K_G) P U) =
          fun P ↦ zData4 K (aTildeVec a) σnP (n - K_G) P U := by
        ext P; rw [zData4Tilde_def]
      rw [hfun]; exact hdata4 (aTildeVec a) (n - K_G)
    exact convexOn_add_fun (hd2.smul hk₂)
      ((convexOn_add_fun (hdata4 a (n - K_G)) hd4T).smul (by positivity : 0 ≤ 3 * k₄ / 4))
  simp_rw [zDC_def]; exact convexOn_add_fun h1 h2

/-- Repaired first-order Taylor gradient matrix `G^{(t)}` (`eq_P_SCP_coeff`, with `4 * σnP` in
place of `6 * σnP`). -/
def gradP_G (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  (∑ n ∈ Finset.Ico K_G (K + K_G),
    (let A := AData K a (n - K_G); let AT := ADataTilde K a (n - K_G)
    k₂ • Aᵀ + (3 * k₄ / 4) •
      ((2 * (A * P_t).trace) • Aᵀ + (4 * σnP) • Aᵀ + 4 • (A * P_t * A) +
        (2 * (AT * P_t).trace) • ATᵀ + (4 * σnP) • ATᵀ + 4 • (AT * P_t * AT)))) +
  ∑ n ∈ Finset.range K_G,
    (let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
    let D := DCP K K_G a n; let BT := BCPTilde K K_G a n; let B₁T := BCP1Tilde K K_G a n
    let B₂T := BCP2Tilde K K_G a n; let DT := DCPTilde K K_G a n
    k₂ • Bᵀ + (3 * k₄ / 4) •
      ((2 * (B * P_t + 2 • (D * U_l)).trace) • Bᵀ + (4 * σnP) • Bᵀ +
        (2 * (BT * P_t + 2 • (DT * U_l)).trace) • BTᵀ + (4 * σnP) • BTᵀ) +
    (3 * k₄) •
      (B₁ * (P_t * B₁ + U_l * Dᵀ) + Dᵀ * (P_t * D + U_l * B₂) +
        D * (P_t * Dᵀ + U_l * B₁) + B₂ * (P_t * B₂ + U_l * D) +
       B₁T * (P_t * B₁T + U_l * DTᵀ) + DTᵀ * (P_t * DT + U_l * B₂T) +
        DT * (P_t * DTᵀ + U_l * B₁T) + B₂T * (P_t * B₂T + U_l * DT)))

/-- Definitional unfolding of `gradP_G`. -/
theorem gradP_G_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    gradP_G K K_G a k₂ k₄ σnP P_t U_l =
      (∑ n ∈ Finset.Ico K_G (K + K_G),
        (let A := AData K a (n - K_G); let AT := ADataTilde K a (n - K_G)
        k₂ • Aᵀ + (3 * k₄ / 4) •
          ((2 * (A * P_t).trace) • Aᵀ + (4 * σnP) • Aᵀ + 4 • (A * P_t * A) +
            (2 * (AT * P_t).trace) • ATᵀ + (4 * σnP) • ATᵀ + 4 • (AT * P_t * AT)))) +
      ∑ n ∈ Finset.range K_G,
        (let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
        let D := DCP K K_G a n; let BT := BCPTilde K K_G a n; let B₁T := BCP1Tilde K K_G a n
        let B₂T := BCP2Tilde K K_G a n; let DT := DCPTilde K K_G a n
        k₂ • Bᵀ + (3 * k₄ / 4) •
          ((2 * (B * P_t + 2 • (D * U_l)).trace) • Bᵀ + (4 * σnP) • Bᵀ +
            (2 * (BT * P_t + 2 • (DT * U_l)).trace) • BTᵀ + (4 * σnP) • BTᵀ) +
        (3 * k₄) •
          (B₁ * (P_t * B₁ + U_l * Dᵀ) + Dᵀ * (P_t * D + U_l * B₂) +
            D * (P_t * Dᵀ + U_l * B₁) + B₂ * (P_t * B₂ + U_l * D) +
           B₁T * (P_t * B₁T + U_l * DTᵀ) + DTᵀ * (P_t * DT + U_l * B₂T) +
            DT * (P_t * DTᵀ + U_l * B₁T) + B₂T * (P_t * B₂T + U_l * DT))) := by rfl

private lemma isSymm_sum {ι α : Type*} (s : Finset ι) (f : ι → Matrix α α ℝ)
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).apply a b

private lemma isSymm_cp_quad {ι : Type*} [Fintype ι] {B₁ B₂ D P_t U_l : Matrix ι ι ℝ}
    (hB1 : B₁.IsSymm) (hB2 : B₂.IsSymm) (hPt : P_t.IsSymm) (hU : U_l.IsSymm) :
    (B₁ * (P_t * B₁ + U_l * Dᵀ) + Dᵀ * (P_t * D + U_l * B₂) +
      D * (P_t * Dᵀ + U_l * B₁) + B₂ * (P_t * B₂ + U_l * D)).IsSymm := by
  rw [Matrix.IsSymm]
  simp only [Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, hB1.eq, hB2.eq, hPt.eq, hU.eq, Matrix.mul_assoc]
  abel

private lemma isSymm_gradData {ι : Type*} [Fintype ι] {A AT P_t : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hAT : AT.IsSymm) (hPt : P_t.IsSymm) (k₂ k₄ σnP : ℝ) :
    (k₂ • Aᵀ + (3 * k₄ / 4) • ((2 * (A * P_t).trace) • Aᵀ + (4 * σnP) • Aᵀ + 4 • (A * P_t * A) +
      (2 * (AT * P_t).trace) • ATᵀ + (4 * σnP) • ATᵀ + 4 • (AT * P_t * AT))).IsSymm := by
  rw [Matrix.IsSymm]; simp only [Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, hA.eq, hAT.eq, hPt.eq, Matrix.mul_assoc]

private lemma isSymm_gradCP {ι : Type*} [Fintype ι]
    {B BT B₁ B₂ B₁T B₂T D DT P_t U_l : Matrix ι ι ℝ}
    (hB : B.IsSymm) (hBT : BT.IsSymm) (hB1 : B₁.IsSymm) (hB2 : B₂.IsSymm)
    (hB1T : B₁T.IsSymm) (hB2T : B₂T.IsSymm) (hPt : P_t.IsSymm) (hU : U_l.IsSymm)
    (k₂ k₄ σnP : ℝ) :
    (k₂ • Bᵀ + (3 * k₄ / 4) •
      ((2 * (B * P_t + 2 • (D * U_l)).trace) • Bᵀ + (4 * σnP) • Bᵀ +
        (2 * (BT * P_t + 2 • (DT * U_l)).trace) • BTᵀ + (4 * σnP) • BTᵀ) +
    (3 * k₄) •
      (B₁ * (P_t * B₁ + U_l * Dᵀ) + Dᵀ * (P_t * D + U_l * B₂) +
        D * (P_t * Dᵀ + U_l * B₁) + B₂ * (P_t * B₂ + U_l * D) +
       B₁T * (P_t * B₁T + U_l * DTᵀ) + DTᵀ * (P_t * DT + U_l * B₂T) +
        DT * (P_t * DTᵀ + U_l * B₁T) + B₂T * (P_t * B₂T + U_l * DT))).IsSymm := by
  refine Matrix.IsSymm.add (Matrix.IsSymm.add ?_ ?_) ?_
  · rw [Matrix.IsSymm]; simp only [Matrix.transpose_smul, hB.eq]
  · rw [Matrix.IsSymm]; simp only [Matrix.transpose_add, Matrix.transpose_smul, hB.eq, hBT.eq]
  · have hq := Matrix.IsSymm.add
      (isSymm_cp_quad (D := D) hB1 hB2 hPt hU) (isSymm_cp_quad (D := DT) hB1T hB2T hPt hU)
    rw [Matrix.IsSymm, Matrix.transpose_smul]; congr 1
    simpa only [add_assoc] using hq.eq

/-- Symmetry of the Taylor gradient matrix `gradP_G` whenever `P_t` and `U_l` are symmetric. -/
theorem gradP_G_isSymm (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    {P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hPt : P_t.IsSymm) (hU : U_l.IsSymm) :
    (gradP_G K K_G a k₂ k₄ σnP P_t U_l).IsSymm := by
  rw [gradP_G_def]
  exact Matrix.IsSymm.add
    (isSymm_sum (Finset.Ico K_G (K + K_G))
      (fun n ↦ let A := AData K a (n - K_G); let AT := ADataTilde K a (n - K_G)
        k₂ • Aᵀ + (3 * k₄ / 4) •
          ((2 * (A * P_t).trace) • Aᵀ + (4 * σnP) • Aᵀ + 4 • (A * P_t * A) +
            (2 * (AT * P_t).trace) • ATᵀ + (4 * σnP) • ATᵀ + 4 • (AT * P_t * AT)))
      fun n _ ↦ isSymm_gradData
        (AData_isSymm K a (n - K_G)) (ADataTilde_isSymm K a (n - K_G)) hPt k₂ k₄ σnP)
    (isSymm_sum (Finset.range K_G)
      (fun n ↦ let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
        let D := DCP K K_G a n; let BT := BCPTilde K K_G a n; let B₁T := BCP1Tilde K K_G a n
        let B₂T := BCP2Tilde K K_G a n; let DT := DCPTilde K K_G a n
        k₂ • Bᵀ + (3 * k₄ / 4) •
          ((2 * (B * P_t + 2 • (D * U_l)).trace) • Bᵀ + (4 * σnP) • Bᵀ +
            (2 * (BT * P_t + 2 • (DT * U_l)).trace) • BTᵀ + (4 * σnP) • BTᵀ) +
        (3 * k₄) •
          (B₁ * (P_t * B₁ + U_l * Dᵀ) + Dᵀ * (P_t * D + U_l * B₂) +
            D * (P_t * Dᵀ + U_l * B₁) + B₂ * (P_t * B₂ + U_l * D) +
           B₁T * (P_t * B₁T + U_l * DTᵀ) + DTᵀ * (P_t * DT + U_l * B₂T) +
            DT * (P_t * DTᵀ + U_l * B₁T) + B₂T * (P_t * B₂T + U_l * DT)))
      fun n _ ↦ isSymm_gradCP (BCP_isSymm K K_G a n) (BCPTilde_isSymm K K_G a n)
        (BCP1_isSymm K K_G a n) (BCP2_isSymm K K_G a n)
        (BCP1Tilde_isSymm K K_G a n) (BCP2Tilde_isSymm K K_G a n) hPt hU k₂ k₄ σnP)

/-- First-order Taylor surrogate `z_{DC}^{(t+1)}(P, U_l)` (`eq_SCP_P_SCA`). -/
def zDC_TaylorP (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P_t U_l P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  zDC K K_G a k₂ k₄ σnP P_t U_l +
    ((gradP_G K K_G a k₂ k₄ σnP P_t U_l)ᵀ * (P - P_t)).trace

/-- Definitional unfolding of `zDC_TaylorP`. -/
theorem zDC_TaylorP_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P_t U_l P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDC_TaylorP K K_G a k₂ k₄ σnP P_t U_l P =
      zDC K K_G a k₂ k₄ σnP P_t U_l +
        ((gradP_G K K_G a k₂ k₄ σnP P_t U_l)ᵀ * (P - P_t)).trace := by rfl

private lemma data4_sub_taylor {ι : Type*} [Fintype ι]
    {A P P_t U_l : Matrix ι ι ℝ} (σnP : ℝ) (hA : A.IsSymm) (hPt : P_t.IsSymm) :
    ((A * P).trace ^ 2 + 4 * σnP * (A * P).trace + 2 * (A * P * A * P).trace -
        2 * (A * U_l * A * U_l).trace + 2 * σnP ^ 2) -
      ((A * P_t).trace ^ 2 + 4 * σnP * (A * P_t).trace + 2 * (A * P_t * A * P_t).trace -
        2 * (A * U_l * A * U_l).trace + 2 * σnP ^ 2) -
      (((2 * (A * P_t).trace) • Aᵀ + (4 * σnP) • Aᵀ + 4 • (A * P_t * A))ᵀ * (P - P_t)).trace =
      (A * (P - P_t)).trace ^ 2 + 2 * (A * (P - P_t) * A * (P - P_t)).trace := by
  set H := P - P_t
  have hcyc : (A * H * A * P_t).trace = (A * P_t * A * H).trace := by
    rw [Matrix.mul_assoc (A * H) A P_t, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hgrad : (((2 * (A * P_t).trace) • Aᵀ + (4 * σnP) • Aᵀ + 4 • (A * P_t * A))ᵀ * H).trace =
      2 * (A * P_t).trace * (A * H).trace + 4 * σnP * (A * H).trace +
        4 * (A * P_t * A * H).trace := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      hA.eq, hPt.eq, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Matrix.mul_assoc]
  conv_lhs => rw [show P = P_t + H from (add_sub_cancel P_t P).symm]
  simp only [Matrix.mul_add, Matrix.add_mul, trace_add]
  rw [hgrad, hcyc]; ring

private lemma trace_fromBlocks {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) (D : Matrix ι₂ ι₂ ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma trace_cp_quad_mul_H_gen {ι : Type*} [Fintype ι]
    {B₁ B₂ D P_t U_l H : Matrix ι ι ℝ}
    (hB1 : B₁.IsSymm) (hB2 : B₂.IsSymm) (hPt : P_t.IsSymm) (hU : U_l.IsSymm) :
    let G := B₁ * (P_t * B₁ + U_l * Dᵀ) + Dᵀ * (P_t * D + U_l * B₂) +
      D * (P_t * Dᵀ + U_l * B₁) + B₂ * (P_t * B₂ + U_l * D)
    (Gᵀ * H).trace = (Matrix.fromBlocks B₁ D Dᵀ B₂ * Matrix.fromBlocks P_t U_l U_l P_t *
      Matrix.fromBlocks B₁ D Dᵀ B₂ * Matrix.fromBlocks H 0 0 H).trace := by
  classical
  intro G; rw [(isSymm_cp_quad hB1 hB2 hPt hU).eq]
  rw [fromBlocks_multiply B₁ D Dᵀ B₂ P_t U_l U_l P_t,
    fromBlocks_multiply _ _ _ _ B₁ D Dᵀ B₂,
    fromBlocks_multiply _ _ _ _ H 0 0 H, trace_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_add, Matrix.add_mul,
    trace_add, Matrix.mul_assoc]; abel

private lemma cp4_sub_taylor {K K_G : ℕ} {L : ℕ} (a : Fin L → ℂ) (n : ℕ)
    {P P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (σnP : ℝ)
    (hPt : P_t.IsSymm) (hU : U_l.IsSymm) :
    let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
    let D := DCP K K_G a n; let BP := BPrime K K_G a n
    let H := P - P_t; let Hbar := Matrix.fromBlocks H 0 0 H
    let G4 := 4 • (B₁ * (P_t * B₁ + U_l * Dᵀ) + Dᵀ * (P_t * D + U_l * B₂) +
      D * (P_t * Dᵀ + U_l * B₁) + B₂ * (P_t * B₂ + U_l * D))
    zCP4 K K_G a σnP n P U_l - zCP4 K K_G a σnP n P_t U_l -
        (((2 * (B * P_t + 2 • (D * U_l)).trace) • Bᵀ + (4 * σnP) • Bᵀ + G4)ᵀ * H).trace =
      (BP * Hbar).trace ^ 2 + 2 * (BP * Hbar * BP * Hbar).trace := by
  intro B B₁ B₂ D BP H Hbar G4
  have hblk : Matrix.fromBlocks P U_l U_l P = Matrix.fromBlocks P_t U_l U_l P_t + Hbar := by
    ext (i | i) (j | j) <;> simp [Hbar, H]
  have hBH : (BP * Hbar).trace = (B * H).trace := by
    dsimp only [BP, B, B₁, B₂, Hbar]
    rw [BPrime_def, fromBlocks_multiply, trace_fromBlocks, BCP_def]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.add_mul, trace_add]
  have hcyc : (BP * Hbar * BP * Matrix.fromBlocks P_t U_l U_l P_t).trace =
      (BP * Matrix.fromBlocks P_t U_l U_l P_t * BP * Hbar).trace := by
    rw [Matrix.mul_assoc (BP * Hbar) BP, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hG4 : (G4ᵀ * H).trace = 4 * (BP * Matrix.fromBlocks P_t U_l U_l P_t * BP * Hbar).trace := by
    have h4 : ∀ M : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ,
        ((4 • M)ᵀ * H).trace = 4 * (Mᵀ * H).trace := fun M ↦ by
      rw [show (4 • M) = (4 : ℝ) • M by ext i j; simp [nsmul_eq_mul],
        Matrix.transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    dsimp only [G4, BP, B₁, B₂, D, Hbar]
    rw [h4, trace_cp_quad_mul_H_gen (BCP1_isSymm K K_G a n) (BCP2_isSymm K K_G a n) hPt hU,
      BPrime_def]
  rw [zCP4_eq_BPrime K K_G a σnP n P hU, zCP4_eq_BPrime K K_G a σnP n P_t hU, hblk]
  simp only [Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [trace_BPrime_mul_blockP K K_G a n hU, ← hBH, hG4, hcyc]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma data_term_sub_taylor {K K_G : ℕ} {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ) (n : ℕ)
    {P P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (hPt : P_t.IsSymm) :
    let H := P - P_t; let A := AData K a (n - K_G); let AT := ADataTilde K a (n - K_G)
    (k₂ * zData2 K a σnP (n - K_G) P + (3 * k₄ / 4) *
        (zData4 K a σnP (n - K_G) P U_l + zData4Tilde K a σnP (n - K_G) P U_l)) -
      (k₂ * zData2 K a σnP (n - K_G) P_t + (3 * k₄ / 4) *
        (zData4 K a σnP (n - K_G) P_t U_l + zData4Tilde K a σnP (n - K_G) P_t U_l)) -
      ((k₂ • Aᵀ + (3 * k₄ / 4) • ((2 * (A * P_t).trace) • Aᵀ + (4 * σnP) • Aᵀ +
        4 • (A * P_t * A) + (2 * (AT * P_t).trace) • ATᵀ + (4 * σnP) • ATᵀ +
        4 • (AT * P_t * AT)))ᵀ * H).trace =
      (3 * k₄ / 4) * ((A * H).trace ^ 2 + 2 * (A * H * A * H).trace +
        (AT * H).trace ^ 2 + 2 * (AT * H * AT * H).trace) := by
  intro H A AT
  have hd := data4_sub_taylor (A := A) (P := P) (P_t := P_t) (U_l := U_l) σnP
    (AData_isSymm K a (n - K_G)) hPt
  have hdT := data4_sub_taylor (A := AT) (P := P) (P_t := P_t) (U_l := U_l) σnP
    (ADataTilde_isSymm K a (n - K_G)) hPt
  have hlin : (k₂ * zData2 K a σnP (n - K_G) P - k₂ * zData2 K a σnP (n - K_G) P_t) -
      k₂ * (Aᵀᵀ * H).trace = 0 := by
    rw [zData2_def, zData2_def, Matrix.transpose_transpose,
      show AData K a (n - K_G) = A from rfl,
      show A * P = A * (P_t + H) by simp [H], Matrix.mul_add, trace_add]
    ring
  simp only [zData4Tilde_eq_trace, zData4_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul] at hd hdT ⊢
  linear_combination hlin + (3 * k₄ / 4) * (hd + hdT)

private lemma cp_term_sub_taylor {K K_G : ℕ} {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ) (n : ℕ)
    {P P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hPt : P_t.IsSymm) (hU : U_l.IsSymm) :
    let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
    let D := DCP K K_G a n; let BT := BCPTilde K K_G a n; let B₁T := BCP1Tilde K K_G a n
    let B₂T := BCP2Tilde K K_G a n; let DT := DCPTilde K K_G a n
    let H := P - P_t; let Hbar := Matrix.fromBlocks H 0 0 H
    (k₂ * zCP2 K K_G a σnP n P U_l + (3 * k₄ / 4) *
        (zCP4 K K_G a σnP n P U_l + zCP4Tilde K K_G a σnP n P U_l)) -
      (k₂ * zCP2 K K_G a σnP n P_t U_l + (3 * k₄ / 4) *
        (zCP4 K K_G a σnP n P_t U_l + zCP4Tilde K K_G a σnP n P_t U_l)) -
      ((k₂ • Bᵀ + (3 * k₄ / 4) •
        ((2 * (B * P_t + 2 • (D * U_l)).trace) • Bᵀ + (4 * σnP) • Bᵀ +
          (2 * (BT * P_t + 2 • (DT * U_l)).trace) • BTᵀ + (4 * σnP) • BTᵀ) +
        (3 * k₄) •
          (B₁ * (P_t * B₁ + U_l * Dᵀ) + Dᵀ * (P_t * D + U_l * B₂) +
            D * (P_t * Dᵀ + U_l * B₁) + B₂ * (P_t * B₂ + U_l * D) +
           B₁T * (P_t * B₁T + U_l * DTᵀ) + DTᵀ * (P_t * DT + U_l * B₂T) +
            DT * (P_t * DTᵀ + U_l * B₁T) + B₂T * (P_t * B₂T + U_l * DT)))ᵀ * H).trace =
      (3 * k₄ / 4) * ((BPrime K K_G a n * Hbar).trace ^ 2 +
        2 * (BPrime K K_G a n * Hbar * BPrime K K_G a n * Hbar).trace +
        (BPrimeTilde K K_G a n * Hbar).trace ^ 2 +
        2 * (BPrimeTilde K K_G a n * Hbar * BPrimeTilde K K_G a n * Hbar).trace) := by
  intro B B₁ B₂ D BT B₁T B₂T DT H Hbar
  have hc := cp4_sub_taylor (K := K) (K_G := K_G) a n σnP hPt hU (P := P)
  have hcT := cp4_sub_taylor (K := K) (K_G := K_G) (aTildeVec a) n σnP hPt hU (P := P)
  simp only [← zCP4Tilde_def, ← BCPTilde_def, ← BCP1Tilde_def, ← BCP2Tilde_def,
    ← DCPTilde_def, ← BPrimeTilde_def] at hcT
  have hlin : (k₂ * zCP2 K K_G a σnP n P U_l - k₂ * zCP2 K K_G a σnP n P_t U_l) -
      k₂ * (Bᵀᵀ * H).trace = 0 := by
    rw [zCP2_def, zCP2_def, Matrix.transpose_transpose, trace_add, trace_add,
      show BCP K K_G a n = B from rfl,
      show B * P = B * (P_t + H) by simp [H], Matrix.mul_add, trace_add]
    ring
  have hfac : ∀ X : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ, (3 * k₄) • X =
    (3 * k₄ / 4) • (4 • X) :=
    fun X ↦ by
      rw [show (4 • X) = (4 : ℝ) • X by ext i j; simp [nsmul_eq_mul], smul_smul]
      congr 1; ring
  simp only [hfac, smul_add]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul,
    trace_add, trace_smul, smul_eq_mul] at hc hcT ⊢
  linear_combination hlin + (3 * k₄ / 4) * (hc + hcT)

/-- Exact sum-of-squares Taylor remainder identity for `zDC - zDC_TaylorP`. -/
theorem zDC_sub_TaylorP_eq (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    {P P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hPt : P_t.IsSymm) (hU : U_l.IsSymm) :
    let H := P - P_t; let Hbar := Matrix.fromBlocks H 0 0 H
    zDC K K_G a k₂ k₄ σnP P U_l - zDC_TaylorP K K_G a k₂ k₄ σnP P_t U_l P =
      (3 * k₄ / 4) *
        ((∑ n ∈ Finset.range K_G,
          ((BPrime K K_G a n * Hbar).trace ^ 2 +
            2 * (BPrime K K_G a n * Hbar * BPrime K K_G a n * Hbar).trace +
           (BPrimeTilde K K_G a n * Hbar).trace ^ 2 +
            2 * (BPrimeTilde K K_G a n * Hbar * BPrimeTilde K K_G a n * Hbar).trace)) +
         ∑ n ∈ Finset.Ico K_G (K + K_G),
          ((AData K a (n - K_G) * H).trace ^ 2 +
            2 * (AData K a (n - K_G) * H * AData K a (n - K_G) * H).trace +
           (ADataTilde K a (n - K_G) * H).trace ^ 2 +
            2 * (ADataTilde K a (n - K_G) * H * ADataTilde K a (n - K_G) * H).trace)) := by
  intro H Hbar
  rw [zDC_TaylorP_def, gradP_G_def, Matrix.transpose_add, Matrix.add_mul, trace_add]
  simp_rw [Matrix.transpose_sum, Finset.sum_mul, trace_sum, zDC_def]
  rw [show ∀ a1 b1 a2 b2 c1 c2 : ℝ, (a1 + b1) - ((a2 + b2) + (c2 + c1)) =
      (a1 - a2 - c1) + (b1 - b2 - c2) by intros; ring]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun n _ ↦ cp_term_sub_taylor a k₂ k₄ σnP n hPt hU (P := P)),
    Finset.sum_congr rfl (fun n _ ↦ data_term_sub_taylor a k₂ k₄ σnP n hPt (P := P))]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]

/-- Global first-order Taylor minorant lower bound `zDC_TaylorP ... P ≤ zDC ... P U_l`. -/
theorem zDC_TaylorP_le_zDC (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ : ℝ) {k₄ : ℝ} (σnP : ℝ)
    (hk₄ : 0 ≤ k₄) {P P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hP : P.IsSymm) (hPt : P_t.IsSymm) (hU : U_l.IsSymm) :
    zDC_TaylorP K K_G a k₂ k₄ σnP P_t U_l P ≤ zDC K K_G a k₂ k₄ σnP P U_l := by
  have hH : (P - P_t).IsSymm := by ext i j; simp [Matrix.transpose_apply, hP.apply, hPt.apply]
  have hHbar : (Matrix.fromBlocks (P - P_t) 0 0 (P - P_t)).IsSymm :=
    Matrix.IsSymm.fromBlocks hH (by simp) hH
  have hnn : 0 ≤ zDC K K_G a k₂ k₄ σnP P U_l - zDC_TaylorP K K_G a k₂ k₄ σnP P_t U_l P := by
    rw [zDC_sub_TaylorP_eq K K_G a k₂ k₄ σnP hPt hU]
    refine mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun n _ ↦ ?_)
      (Finset.sum_nonneg fun n _ ↦ ?_))
    · have h1 := trace_rank2_mul_symm_nonneg
        (Sum.elim (bCP1R K K_G a n) (bCP2R K K_G a n))
        (Sum.elim (bCP1I K K_G a n) (bCP2I K K_G a n)) hHbar
      rw [← BPrime_eq_vecMulVec] at h1
      have h2 := trace_rank2_mul_symm_nonneg
        (Sum.elim (bCP1R K K_G (aTildeVec a) n) (bCP2R K K_G (aTildeVec a) n))
        (Sum.elim (bCP1I K K_G (aTildeVec a) n) (bCP2I K K_G (aTildeVec a) n)) hHbar
      rw [← BPrime_eq_vecMulVec, ← BPrimeTilde_def] at h2
      positivity
    · have h1 := trace_rank2_mul_symm_nonneg
        (aDataR K a (n - K_G)) (aDataI K a (n - K_G)) hH
      rw [← AData_def] at h1
      have h2 := trace_rank2_mul_symm_nonneg
        (aDataR K (aTildeVec a) (n - K_G)) (aDataI K (aTildeVec a) (n - K_G)) hH
      rw [← AData_def, ← ADataTilde_def] at h2
      positivity
  linarith

/-- Exact tangency of `zDC_TaylorP` at the expansion point `P = P_t`. -/
theorem zDC_TaylorP_self (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDC_TaylorP K K_G a k₂ k₄ σnP P_t U_l P_t = zDC K K_G a k₂ k₄ σnP P_t U_l := by
  simp [zDC_TaylorP_def]

end ZDCConvexity

/-! ### 3. Sensing Upper Bound `\widetilde{UB}_{FAP}^{(t)}(P)` and Subproblem `(P5)` Convexity -/

section SensingUpperBound

/-- SCA denominator `α^{(l,t)}_{r,v} = 2 √(g̃_{r,v}(P_t) + g̃_2(U_l))` (`eq_alpha_lt_nv`). -/
def alphaRV (K K_G M : ℕ) (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (r : Fin K_G) (v : ℤ) : ℝ :=
  2 * Real.sqrt (gTildeRV K M r v P_t + gTilde2 M U_l)

/-- Definitional unfolding of `alphaRV`. -/
theorem alphaRV_def (K K_G M : ℕ) (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (r : Fin K_G) (v : ℤ) :
    alphaRV K K_G M P_t U_l r v = 2 * Real.sqrt (gTildeRV K M r v P_t + gTilde2 M U_l) := by rfl

/-- Nonnegativity of `alphaRV`. -/
theorem alphaRV_nonneg (K K_G M : ℕ) (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (r : Fin K_G) (v : ℤ) : 0 ≤ alphaRV K K_G M P_t U_l r v :=
  mul_nonneg zero_le_two (Real.sqrt_nonneg _)

/-- SCA constant term `α^{(l,t)}` (`eq_alpha_lt_nv2`). -/
def alphaConst (K K_G M : ℕ) (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
    (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
    (gTildeRV K M rv.1 rv.2 P_t + 2 * gTilde2 M U_l) / alphaRV K K_G M P_t U_l rv.1 rv.2

/-- Definitional unfolding of `alphaConst`. -/
theorem alphaConst_def (K K_G M : ℕ) (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    alphaConst K K_G M P_t U_l =
      ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
        (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        (gTildeRV K M rv.1 rv.2 P_t + 2 * gTilde2 M U_l) /
          alphaRV K K_G M P_t U_l rv.1 rv.2 := by rfl

/-- Convex quadratic sensing upper bound `\widetilde{UB}^{(t)}_{FAP}(P)` (`eq_SPCA_UB`). -/
def aISPLDMatUpperBound (K K_G M : ℕ)
    (P_t U_l P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  alphaConst K K_G M P_t U_l - (M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * P.trace +
    ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      gTildeRV K M rv.1 rv.2 P / alphaRV K K_G M P_t U_l rv.1 rv.2

/-- Definitional unfolding of `aISPLDMatUpperBound`. -/
theorem aISPLDMatUpperBound_def (K K_G M : ℕ)
    (P_t U_l P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    aISPLDMatUpperBound K K_G M P_t U_l P =
      alphaConst K K_G M P_t U_l - (M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * P.trace +
        ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
          (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
          gTildeRV K M rv.1 rv.2 P / alphaRV K K_G M P_t U_l rv.1 rv.2 := by rfl

private lemma sqrt_pos_arg_of_alphaRV_pos {K K_G M : ℕ}
    {P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {r : Fin K_G} {v : ℤ}
    (hα : 0 < alphaRV K K_G M P_t U_l r v) : 0 < gTildeRV K M r v P_t + gTilde2 M U_l := by
  rw [alphaRV_def] at hα; by_contra! hle
  rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero] at hα; exact lt_irrefl 0 hα

/-- Tangent upper bound `aISPLDMat K K_G M P U_l ≤ aISPLDMatUpperBound K K_G M P_t U_l P`
(`eq_SPCA_UB1`). -/
theorem aISPLDMat_le_upperBound (K K_G M : ℕ)
    {P_t U_l P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hpos : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 < alphaRV K K_G M P_t U_l rv.1 rv.2)
    (hnonneg : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 ≤ gTildeRV K M rv.1 rv.2 P + gTilde2 M U_l) :
    aISPLDMat K K_G M P U_l ≤ aISPLDMatUpperBound K K_G M P_t U_l P := by
  rw [aISPLDMat_def, aISPLDMatUpperBound_def, alphaConst_def]
  have hsum : ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
        (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        Real.sqrt (gTildeRV K M rv.1 rv.2 P + gTilde2 M U_l) ≤
      ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
        (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        ((gTildeRV K M rv.1 rv.2 P_t + 2 * gTilde2 M U_l) / alphaRV K K_G M P_t U_l rv.1 rv.2 +
          gTildeRV K M rv.1 rv.2 P / alphaRV K K_G M P_t U_l rv.1 rv.2) := by
    refine Finset.sum_le_sum fun rv hrv ↦ ?_
    have hα := hpos rv hrv
    have hsq : 0 ≤ (Real.sqrt (gTildeRV K M rv.1 rv.2 P + gTilde2 M U_l) -
        Real.sqrt (gTildeRV K M rv.1 rv.2 P_t + gTilde2 M U_l)) ^ 2 := sq_nonneg _
    rw [← add_div, le_div_iff₀ hα, alphaRV_def]
    nlinarith [Real.sq_sqrt (hnonneg rv hrv), Real.sq_sqrt (sqrt_pos_arg_of_alphaRV_pos hα).le]
  rw [Finset.sum_add_distrib] at hsum; linarith

/-- Exact tangency of `aISPLDMatUpperBound` at `P = P_t`. -/
theorem aISPLDMatUpperBound_self (K K_G M : ℕ)
    {P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hpos : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 < alphaRV K K_G M P_t U_l rv.1 rv.2) :
    aISPLDMatUpperBound K K_G M P_t U_l P_t = aISPLDMat K K_G M P_t U_l := by
  rw [aISPLDMatUpperBound_def, aISPLDMat_def, alphaConst_def]
  have hsum : (∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
        (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        ((gTildeRV K M rv.1 rv.2 P_t + 2 * gTilde2 M U_l) / alphaRV K K_G M P_t U_l rv.1 rv.2 +
          gTildeRV K M rv.1 rv.2 P_t / alphaRV K K_G M P_t U_l rv.1 rv.2)) =
      ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
        (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        Real.sqrt (gTildeRV K M rv.1 rv.2 P_t + gTilde2 M U_l) := by
    refine Finset.sum_congr rfl fun rv hrv ↦ ?_
    have hα := hpos rv hrv
    rw [← add_div, div_eq_iff hα.ne', alphaRV_def]
    nlinarith [Real.sq_sqrt (sqrt_pos_arg_of_alphaRV_pos hα).le]
  rw [Finset.sum_add_distrib] at hsum; linarith

private lemma convexOn_gTildeRV (K M r : ℕ) (v : ℤ) :
    ConvexOn ℝ Set.univ (fun P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ ↦ gTildeRV K M r v P)
      := by
  have hfun : (fun P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ ↦ gTildeRV K M r v P) =
      fun P ↦ ((fSensingR K M r v ⬝ᵥ P.diag) ^ 2 + (fSensingI K M r v ⬝ᵥ P.diag) ^ 2) +
        (2 * (M : ℝ)) * ∑ i : Fin 2 × Fin K, P.diag i ^ 2 := by ext P; rw [gTildeRV_def]
  rw [hfun]
  have hdotSq : ∀ f : Fin 2 × Fin K → ℝ, ConvexOn ℝ Set.univ
      (fun P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ ↦ (f ⬝ᵥ P.diag) ^ 2) := fun f ↦
    convexOn_sq_of_linear
      { toFun := fun P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ ↦ f ⬝ᵥ P.diag
        map_add' := fun P₁ P₂ ↦ by rw [Matrix.diag_add, dotProduct_add]
        map_smul' := fun a P ↦ by
          rw [Matrix.diag_smul, dotProduct_smul, RingHom.id_apply, smul_eq_mul] }
  have hdiagSq : ConvexOn ℝ Set.univ
      (fun P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ ↦ ∑ i : Fin 2 × Fin K, P.diag i ^ 2) :=
    convexOn_sum_fun convex_univ Finset.univ _ fun i _ ↦ convexOn_sq_of_linear
      { toFun := fun P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ ↦ P.diag i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  refine convexOn_add_fun (convexOn_add_fun (hdotSq _) (hdotSq _)) ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using hdiagSq.smul (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))

/-- Convexity of the sensing upper bound `aISPLDMatUpperBound K K_G M P_t U_l` on `Set.univ`. -/
theorem convexOn_aISPLDMatUpperBound (K K_G M : ℕ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (hpos : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 < alphaRV K K_G M P_t U_l rv.1 rv.2) :
    ConvexOn ℝ Set.univ (aISPLDMatUpperBound K K_G M P_t U_l) := by
  have hfun : aISPLDMatUpperBound K K_G M P_t U_l =
      fun P ↦ (alphaConst K K_G M P_t U_l - (M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * P.trace) +
        ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
          (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
          (alphaRV K K_G M P_t U_l rv.1 rv.2)⁻¹ * gTildeRV K M rv.1 rv.2 P := by
    ext P; rw [aISPLDMatUpperBound_def]; simp only [div_eq_inv_mul]
  rw [hfun]
  refine convexOn_add_fun ⟨convex_univ, fun P₁ _ P₂ _ a b _ _ hab ↦ ?_⟩
    (convexOn_sum_fun convex_univ _ _ fun rv hrv ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using
        (convexOn_gTildeRV K M rv.1 rv.2).smul (inv_nonneg.mpr (hpos rv hrv).le))
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hc : alphaConst K K_G M P_t U_l =
      a * alphaConst K K_G M P_t U_l + b * alphaConst K K_G M P_t U_l := by
    linear_combination -alphaConst K K_G M P_t U_l * hab
  linarith

/-- Objective of the convex QCQP subproblem `(P5)` (`eq_optimization_P5`). -/
def objP5 (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  -((gradP_G K K_G a k₂ k₄ σnP P_t U_l)ᵀ * P).trace +
    (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
      (P i j - U_l i j - Matrix.diagonal σ_l i j + V_l i j) ^ 2

/-- Definitional unfolding of `objP5`. -/
theorem objP5_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P =
      -((gradP_G K K_G a k₂ k₄ σnP P_t U_l)ᵀ * P).trace +
        (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
          (P i j - U_l i j - Matrix.diagonal σ_l i j + V_l i j) ^ 2 := by rfl

private lemma objP5_convex_comb {K K_G : ℕ} {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P₁ P₂ : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) {α β : ℝ} (hαβ : α + β = 1) :
    α * objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P₁ +
      β * objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P₂ -
      objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l (α • P₁ + β • P₂) =
      (ρ / 2) * α * β * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K, (P₁ i j - P₂ i j) ^ 2 := by
  set G := gradP_G K K_G a k₂ k₄ σnP P_t U_l; set C := U_l + Matrix.diagonal σ_l - V_l
  have hlin : -((Gᵀ * (α • P₁ + β • P₂)).trace) =
      α * (-((Gᵀ * P₁).trace)) + β * (-((Gᵀ * P₂).trace)) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul]; ring
  have hquad : ∀ P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ,
      (∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
        (P i j - U_l i j - Matrix.diagonal σ_l i j + V_l i j) ^ 2) =
      ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K, (P i j - C i j) ^ 2 := fun P ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [C]; simp only [Matrix.add_apply, Matrix.sub_apply]; ring_nf
  have hsum : α * (∑ i, ∑ j, (P₁ i j - C i j) ^ 2) + β * (∑ i, ∑ j, (P₂ i j - C i j) ^ 2) -
      ∑ i, ∑ j, ((α * P₁ i j + β * P₂ i j) - C i j) ^ 2 =
      α * β * ∑ i, ∑ j, (P₁ i j - P₂ i j) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hβ : β = 1 - α := by linarith
    subst hβ; ring
  simp only [objP5_def, hquad]
  change α * (-((Gᵀ * P₁).trace) + (ρ / 2) * ∑ i, ∑ j, (P₁ i j - C i j) ^ 2) +
      β * (-((Gᵀ * P₂).trace) + (ρ / 2) * ∑ i, ∑ j, (P₂ i j - C i j) ^ 2) -
      (-((Gᵀ * (α • P₁ + β • P₂)).trace) +
        (ρ / 2) * ∑ i, ∑ j, (α * P₁ i j + β * P₂ i j - C i j) ^ 2) = _
  rw [hlin]; linear_combination (ρ / 2) * hsum

/-- Convexity of the `(P5)` objective `objP5` on `Set.univ` for `0 ≤ ρ`. -/
theorem convexOn_objP5 (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (σ_l : Fin 2 × Fin K → ℝ) :
    ConvexOn ℝ Set.univ (objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l) := by
  refine ⟨convex_univ, fun P₁ _ P₂ _ α β hα hβ hαβ ↦ ?_⟩
  have hid := objP5_convex_comb (K_G := K_G) a k₂ k₄ σnP ρ P_t U_l V_l σ_l P₁ P₂ hαβ
  have hnn : 0 ≤ (ρ / 2) * α * β * ∑ i, ∑ j, (P₁ i j - P₂ i j) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hα) hβ)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp only [smul_eq_mul]; linarith

/-- Strict convexity of the `(P5)` objective `objP5` on `Set.univ` for `0 < ρ`. -/
theorem strictConvexOn_objP5 (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (σ_l : Fin 2 × Fin K → ℝ) :
    StrictConvexOn ℝ Set.univ (objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l) := by
  refine ⟨convex_univ, fun P₁ _ P₂ _ hne α β hα hβ hαβ ↦ ?_⟩
  have hid := objP5_convex_comb (K_G := K_G) a k₂ k₄ σnP ρ P_t U_l V_l σ_l P₁ P₂ hαβ
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : Fin 2 × Fin K, P₁ i₀ j₀ ≠ P₂ i₀ j₀ := by
    by_contra! hall; exact hne (by ext i j; exact hall i j)
  have hpos : 0 < (ρ / 2) * α * β * ∑ i, ∑ j, (P₁ i j - P₂ i j) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by positivity) hα) hβ)
      (Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hij)⟩⟩)
  simp only [smul_eq_mul]; linarith

end SensingUpperBound

end Papers.arxiv_2311_00104

end
