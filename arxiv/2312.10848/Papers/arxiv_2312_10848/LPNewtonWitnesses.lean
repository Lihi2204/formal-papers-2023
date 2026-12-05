module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaru Qian, Qingna Li, Alain Zemkoho,
   "Global relaxation-based LP-Newton method for multiple hyperparameter selection in support
   vector classification with feature selection", arXiv:2312.10848,
   https://arxiv.org/abs/2312.10848. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.LPNewton
public import Papers.arxiv_2312_10848.LPNewtonConvergence

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Non-Vacuity Witnesses for `GRLPN` Inner-Loop Convergence

Concrete intended-domain `SVCProblem 1 2 1 1` witnesses verifying non-vacuity of `Assumption 1`
(`SVCProblem.SatisfiesAssumption1`) and local Q-quadratic convergence of the `GRLPN` inner loop
(`SVCProblem.tendsto_inner_grlpn_quadratic`, Theorem 2 / `\ref{thr2}`) of Qian, Li, and Zemkoho
(`arXiv:2312.10848`) under standard Lean axioms:

- `Papers.arxiv_2312_10848.exists_nontrivial_svc_assumption1_witness`: non-degenerate KKT point
  with strict complementarity separation (`activeSelection` singleton), nonzero classifier weight,
  and `SatisfiesAssumption1` at `τ = 3 / 4`.
- `Papers.arxiv_2312_10848.exists_nontrivial_grlpn_inner_convergence_witness`: explicit
  LP-Newton trajectory accepting unit Armijo steps `m k = 0` and converging Q-quadratically (and
  Q-superlinearly) to the KKT solution.

## Source correspondence & errata

Supports Section 3.1 (`\ref{assum1}`, `\ref{thr2}`, `main.tex:1008–1028`). Source discrepancies:
None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10848

open Filter Set Metric Optimization Matrix
open scoped Topology BigOperators

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def witnessSVC : SVCProblem 1 2 1 1 where
  xVal _ _ := ![-3, 2]; yVal _ _ := 1; yVal_pm _ _ := Or.inl rfl
  xTrain _ _ := ![1 / 8, -5 / 8]; yTrain _ _ := 1; yTrain_pm _ _ := Or.inl rfl
  cLb := 8; cUb := 10
  cLb_nonneg := by norm_num
  cUb_nonneg := by norm_num
  wbarLb := ![1 / 4, 1 / 4]; wbarUb := ![2, 2]
  wbarLb_nonneg j := by fin_cases j <;> norm_num
  wbarUb_nonneg j := by fin_cases j <;> norm_num

private noncomputable def witnessV : MPECVar 1 2 1 1
  | .C => 8 | .wbar 0 => 1 / 2 | .wbar 1 => 3 / 2 | .zeta _ _ => 1 / 2
  | .z _ _ => 3 / 2 | .alpha _ _ => 2 | .xi _ _ => 1 / 8 | .beta _ _ => 0
  | .gamma _ 0 => 3 / 4 | .gamma _ 1 => 1 / 4

private noncomputable def witnessLamG : MPECIneqIdx 2 → ℝ | .cLower => 3 / 128 | _ => 0
private noncomputable def witnessLamGc : MPECCompIdx 1 2 1 1 → ℝ
  | .part1 _ _ => 1 / 3 | .part3 _ _ => 9 / 8 | .part5 _ 0 => 33 / 128
  | .part5 _ 1 => 1 / 384 | _ => 0
private noncomputable def witnessLamHc : MPECCompIdx 1 2 1 1 → ℝ
  | .part5 _ 0 => 11 / 32 | .part5 _ 1 => 1 / 32 | _ => 0
private noncomputable def witnessLamGH : MPECCompIdx 1 2 1 1 → ℝ
  | .part2 _ _ => 2 / 3 | .part4 _ _ => 3 / 16 | .part6 _ 0 => 11 / 32
  | .part6 _ 1 => 1 / 96 | _ => 0
private noncomputable def witnessU : MPECCompIdx 1 2 1 1 → ℝ
  | .part1 _ _ | .part3 _ _ | .part5 _ _ => 3 / 4 | _ => 0
private noncomputable def witnessZStar : KKTVar 1 2 1 1 :=
  (witnessV, witnessLamG, witnessLamGc, witnessLamHc, witnessLamGH, witnessU)
private def witnessMask : SelectionMask 1 2 1 1 :=
  (fun | .cLower => true | _ => false,
   fun | .part1 _ _ | .part3 _ _ | .part5 _ _ => true | _ => false,
   fun | .part5 _ _ => true | _ => false,
   fun | .part2 _ _ | .part4 _ _ | .part6 _ _ => true | _ => false)

private lemma witnessSVC_wHat :
    witnessSVC.wHat 0 (witnessV.alpha 0) (witnessV.beta 0) (witnessV.gamma 0) =
      ![-1 / 2, -3 / 2] := by
  ext j; fin_cases j <;> norm_num [SVCProblem.wHat_apply, witnessSVC, witnessV]

private lemma witnessSVC_ineqCon (j : MPECIneqIdx 2) :
    witnessSVC.toCompactMPEC.ineqCon j witnessV = match j with
      | .cUpper => 2 | .cLower => 0 | .wbarUpper 0 => 3 / 2 | .wbarUpper 1 => 1 / 2
      | .wbarLower 0 => 1 / 4 | .wbarLower 1 => 5 / 4 := by
  rcases j with _ | _ | j | j <;> (try fin_cases j) <;> norm_num [witnessSVC, witnessV]

private lemma witnessSVC_compG (i : MPECCompIdx 1 2 1 1) :
    witnessSVC.toCompactMPEC.compG i witnessV = match i with
      | .part1 _ _ => 0 | .part2 _ _ => 1 / 2 | .part3 _ _ => 0 | .part4 _ _ => 6
      | .part5 _ _ => 0 | .part6 _ 0 => 1 | .part6 _ 1 => 3 := by
  rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩ <;>
    (try rw [Subsingleton.elim t 0, Subsingleton.elim k 0]) <;>
    (try (rw [Subsingleton.elim t 0]; fin_cases j)) <;>
    norm_num [toCompactMPEC_compG_part1, toCompactMPEC_compG_part3, toCompactMPEC_compG_part5,
      toCompactMPEC_compG_part6, witnessSVC_wHat, witnessSVC, witnessV, dotProduct,
      Fin.sum_univ_two]

private lemma witnessSVC_compH (i : MPECCompIdx 1 2 1 1) :
    witnessSVC.toCompactMPEC.compH i witnessV = match i with
      | .part1 _ _ => 1 / 2 | .part2 _ _ => 3 / 2 | .part3 _ _ => 2 | .part4 _ _ => 1 / 8
      | .part5 _ _ => 0 | .part6 _ 0 => 3 / 4 | .part6 _ 1 => 1 / 4 := by
  rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩ <;>
    (try fin_cases j) <;> norm_num [witnessV]

private def compIdx1211EquivFin8 : MPECCompIdx 1 2 1 1 ≃ Fin 8 where
  toFun
    | .part1 _ _ => 0 | .part2 _ _ => 1 | .part3 _ _ => 2 | .part4 _ _ => 3
    | .part5 _ 0 => 4 | .part5 _ 1 => 5 | .part6 _ 0 => 6 | .part6 _ 1 => 7
  invFun
    | 0 => .part1 0 0 | 1 => .part2 0 0 | 2 => .part3 0 0 | 3 => .part4 0 0
    | 4 => .part5 0 0 | 5 => .part5 0 1 | 6 => .part6 0 0 | 7 => .part6 0 1
  left_inv i := by
    rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]
    · rw [Subsingleton.elim t 0]; fin_cases j <;> rfl
    · rw [Subsingleton.elim t 0]; fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma sum_mpecCompIdx_1211 (f : MPECCompIdx 1 2 1 1 → ℝ) :
    (∑ i, f i) = f (.part1 0 0) + f (.part2 0 0) + f (.part3 0 0) + f (.part4 0 0) +
      f (.part5 0 0) + f (.part5 0 1) + f (.part6 0 0) + f (.part6 0 1) := by
  rw [Fintype.sum_equiv compIdx1211EquivFin8 f (fun k ↦ f (compIdx1211EquivFin8.symm k))
    (fun i ↦ by simp)]
  simp only [Fin.sum_univ_eight, compIdx1211EquivFin8, Equiv.coe_fn_symm_mk]

private def ineqIdx2EquivFin6 : MPECIneqIdx 2 ≃ Fin 6 where
  toFun
    | .cUpper => 0 | .cLower => 1 | .wbarUpper 0 => 2 | .wbarUpper 1 => 3
    | .wbarLower 0 => 4 | .wbarLower 1 => 5
  invFun
    | 0 => .cUpper | 1 => .cLower | 2 => .wbarUpper 0 | 3 => .wbarUpper 1
    | 4 => .wbarLower 0 | 5 => .wbarLower 1
  left_inv j := by rcases j with _ | _ | j | j <;> (try fin_cases j) <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma sum_mpecIneqIdx_2 (f : MPECIneqIdx 2 → ℝ) :
    (∑ j, f j) = f .cUpper + f .cLower + f (.wbarUpper 0) + f (.wbarUpper 1) +
      f (.wbarLower 0) + f (.wbarLower 1) := by
  rw [Fintype.sum_equiv ineqIdx2EquivFin6 f (fun k ↦ f (ineqIdx2EquivFin6.symm k))
    (fun j ↦ by simp)]
  simp only [Fin.sum_univ_six, ineqIdx2EquivFin6, Equiv.coe_fn_symm_mk]

private lemma compactVecM_entry (c : MPECVarIdx 1 2 1 1) :
    compactVecM 1 2 1 1 c = if .zeta 0 0 = c then 1 else 0 := by
  have hdot := compactVecM_dotProduct (Pi.single c (1 : ℝ) : MPECVar 1 2 1 1)
  simp only [dotProduct_single, mul_one, Nat.cast_one, div_one, Fin.sum_univ_one,
    Pi.single_apply] at hdot
  exact hdot

private lemma compactMatR_entry (j : MPECIneqIdx 2) (c : MPECVarIdx 1 2 1 1) :
    compactMatR 1 2 1 1 j c =
      witnessSVC.toCompactMPEC.ineqCon j (Pi.single c 1) -
        witnessSVC.toCompactMPEC.ineqCon j 0 := by
  have hsub := toCompactMPEC_ineqCon_sub witnessSVC j (Pi.single c (1 : ℝ)) 0
  simpa [dotDual_apply, sub_zero, dotProduct_single, mul_one] using hsub.symm

private lemma witnessSVC_compactMatP_entry (i : MPECCompIdx 1 2 1 1)
    (c : MPECVarIdx 1 2 1 1) :
    witnessSVC.compactMatP i c =
      witnessSVC.toCompactMPEC.compG i (Pi.single c 1) -
        witnessSVC.toCompactMPEC.compG i 0 := by
  have hsub := toCompactMPEC_compG_sub witnessSVC i (Pi.single c (1 : ℝ)) 0
  simpa [dotDual_apply, sub_zero, dotProduct_single, mul_one] using hsub.symm

private lemma compactMatQ_entry (i : MPECCompIdx 1 2 1 1) (c : MPECVarIdx 1 2 1 1) :
    compactMatQ 1 2 1 1 i c =
      witnessSVC.toCompactMPEC.compH i (Pi.single c 1) -
        witnessSVC.toCompactMPEC.compH i 0 := by
  have hsub := toCompactMPEC_compH_sub witnessSVC i (Pi.single c (1 : ℝ)) 0
  simpa [dotDual_apply, sub_zero, dotProduct_single, mul_one] using hsub.symm

private lemma witnessSVC_gradVLagrangian :
    witnessSVC.gradVLagrangian witnessV witnessLamG witnessLamGc witnessLamHc witnessLamGH = 0 := by
  ext c; rw [SVCProblem.gradVLagrangian_def]
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [sum_mpecIneqIdx_2, sum_mpecCompIdx_1211, sum_mpecCompIdx_1211, sum_mpecCompIdx_1211]
  simp only [witnessSVC_compG, witnessSVC_compH]
  simp only [compactVecM_entry, compactMatR_entry, witnessSVC_compactMatP_entry, compactMatQ_entry,
    toCompactMPEC_ineqCon_cUpper, toCompactMPEC_ineqCon_cLower,
    toCompactMPEC_ineqCon_wbarUpper, toCompactMPEC_ineqCon_wbarLower,
    toCompactMPEC_compG_part1, toCompactMPEC_compG_part2, toCompactMPEC_compG_part3,
    toCompactMPEC_compG_part4, toCompactMPEC_compG_part5, toCompactMPEC_compG_part6,
    toCompactMPEC_compH_part1, toCompactMPEC_compH_part2, toCompactMPEC_compH_part3,
    toCompactMPEC_compH_part4, toCompactMPEC_compH_part5, toCompactMPEC_compH_part6,
    SVCProblem.wHat_apply, MPECVar.alpha_apply, MPECVar.beta_apply, MPECVar.gamma_apply,
    Pi.zero_apply, dotProduct, Fin.sum_univ_two]
  rcases c with _ | j | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩ <;>
    (try rw [Subsingleton.elim t 0, Subsingleton.elim k 0]) <;>
    (try (rw [Subsingleton.elim t 0]; fin_cases j)) <;>
    norm_num [witnessSVC, witnessLamG, witnessLamGc, witnessLamHc, witnessLamGH,
      Pi.single_apply]

private lemma witnessZStar_kkt :
    witnessZStar ∈ witnessSVC.omegaTilde ∧ witnessSVC.kktSystemF (3 / 4) witnessZStar = 0 := by
  rw [witnessSVC.kktSystemF_eq_zero_iff]
  refine ⟨witnessSVC_gradVLagrangian, fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [witnessZStar]
    rw [witnessSVC_compG i, witnessSVC_compH i]
    rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩ <;>
      (try fin_cases j) <;> norm_num [witnessU]
  · dsimp only [witnessZStar]
    rw [witnessSVC_ineqCon j]
    rcases j with _ | _ | j | j <;> (try fin_cases j) <;> norm_num [witnessLamG]
  · dsimp only [witnessZStar]
    rw [witnessSVC_compG i]
    rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩ <;>
      (try fin_cases j) <;> norm_num [witnessLamGc]
  · dsimp only [witnessZStar]
    rw [witnessSVC_compH i]
    rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩ <;>
      (try fin_cases j) <;> norm_num [witnessLamHc]
  · dsimp only [witnessZStar]
    rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩ <;>
      (try fin_cases j) <;> norm_num [witnessLamGH, witnessU]

private lemma bool_eq_of_ite_lt {b b₀ : Bool} {x y : ℝ}
    (hb : if b₀ then x < y else y < x)
    (h : (b = true → x ≤ y) ∧ (b = false → y ≤ x)) : b = b₀ := by
  cases b <;> cases b₀ <;> simp at hb h <;> first | rfl | linarith

private lemma witnessZStar_activeSelection :
    activeSelection (witnessSVC.kktSystemF (3 / 4)) (witnessSVC.kktSelectionPiece (3 / 4))
      witnessZStar = {witnessMask} := by
  have s1 : ∀ j, if witnessMask.1 j then
      witnessSVC.toCompactMPEC.ineqCon j witnessV < witnessLamG j else
      witnessLamG j < witnessSVC.toCompactMPEC.ineqCon j witnessV := fun j ↦ by
    rw [witnessSVC_ineqCon j]
    rcases j with _ | _ | j | j <;> (try fin_cases j) <;> norm_num [witnessMask, witnessLamG]
  have s234 : (∀ i, if witnessMask.2.1 i then
      witnessSVC.toCompactMPEC.compG i witnessV < witnessLamGc i else
      witnessLamGc i < witnessSVC.toCompactMPEC.compG i witnessV) ∧
      (∀ i, if witnessMask.2.2.1 i then
      witnessSVC.toCompactMPEC.compH i witnessV < witnessLamHc i else
      witnessLamHc i < witnessSVC.toCompactMPEC.compH i witnessV) ∧
      (∀ i, if witnessMask.2.2.2 i then
      witnessU i < witnessLamGH i else witnessLamGH i < witnessU i) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      (try rw [witnessSVC_compG i]) <;> (try rw [witnessSVC_compH i]) <;>
      rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩ <;>
      (try fin_cases j) <;>
      norm_num [witnessMask, witnessLamGc, witnessLamHc, witnessLamGH, witnessU]
  have hle : ∀ {b : Bool} {x y : ℝ}, (if b then x < y else y < x) →
      (b = true → x ≤ y) ∧ (b = false → y ≤ x) := fun {b} h ↦ by
    cases b <;> simp_all [le_of_lt]
  ext q; simp only [Set.mem_singleton_iff, witnessSVC.mem_activeSelection_kktSystemF_iff,
    witnessZStar]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ Prod.ext (funext fun j ↦ bool_eq_of_ite_lt (s1 j) (h1 j))
    (Prod.ext (funext fun i ↦ bool_eq_of_ite_lt (s234.1 i) (h2 i))
      (Prod.ext (funext fun i ↦ bool_eq_of_ite_lt (s234.2.1 i) (h3 i))
        (funext fun i ↦ bool_eq_of_ite_lt (s234.2.2 i) (h4 i)))),
    fun h ↦ h ▸ ⟨fun j ↦ hle (s1 j), fun i ↦ hle (s234.1 i), fun i ↦ hle (s234.2.1 i),
      fun i ↦ hle (s234.2.2 i)⟩⟩

private lemma ker_fderiv_witnessZStar :
    LinearMap.ker
      (fderiv ℝ (witnessSVC.kktSelectionPiece (3 / 4) witnessMask) witnessZStar :
        KKTVar 1 2 1 1 →ₗ[ℝ] KKTCodomain 1 2 1 1) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro δz h0
  change fderiv ℝ (witnessSVC.kktSelectionPiece (3 / 4) witnessMask) witnessZStar δz = 0 at h0
  rw [witnessSVC.fderiv_kktSelectionPiece_apply] at h0
  have h1 := congrArg Prod.fst h0; have h2 := congrFun (congrArg (fun y ↦ y.2.1) h0)
  have h3 := congrFun (congrArg (fun y ↦ y.2.2.1) h0)
  have h4 := congrFun (congrArg (fun y ↦ y.2.2.2.1) h0)
  have h5 := congrFun (congrArg (fun y ↦ y.2.2.2.2.1) h0)
  have h6 := congrFun (congrArg (fun y ↦ y.2.2.2.2.2) h0)
  dsimp only [witnessZStar] at h1 h2
  dsimp only [witnessMask] at h3 h4 h5 h6
  have hR_dot : ∀ j, compactMatR 1 2 1 1 j ⬝ᵥ δz.1 =
      witnessSVC.toCompactMPEC.ineqCon j δz.1 - witnessSVC.toCompactMPEC.ineqCon j 0 := fun j ↦ by
    simpa [dotDual_apply, sub_zero] using (toCompactMPEC_ineqCon_sub witnessSVC j δz.1 0).symm
  have hP_dot : ∀ i, witnessSVC.compactMatP i ⬝ᵥ δz.1 =
      witnessSVC.toCompactMPEC.compG i δz.1 - witnessSVC.toCompactMPEC.compG i 0 := fun i ↦ by
    simpa [dotDual_apply, sub_zero] using (toCompactMPEC_compG_sub witnessSVC i δz.1 0).symm
  have hQ_dot : ∀ i, compactMatQ 1 2 1 1 i ⬝ᵥ δz.1 =
      witnessSVC.toCompactMPEC.compH i δz.1 - witnessSVC.toCompactMPEC.compH i 0 := fun i ↦ by
    simpa [dotDual_apply, sub_zero] using (toCompactMPEC_compH_sub witnessSVC i δz.1 0).symm
  have hC := h3 .cLower; have hB0 := h5 (.part5 0 0); have hB1 := h5 (.part5 0 1)
  have hp3 := h4 (.part3 0 0); have hp4 := h4 (.part4 0 0)
  have hp50 := h4 (.part5 0 0); have hp51 := h4 (.part5 0 1)
  have hp1 := h4 (.part1 0 0); have h2_2 := h2 (.part2 0 0); have h2_4 := h2 (.part4 0 0)
  have h2_60 := h2 (.part6 0 0); have h2_61 := h2 (.part6 0 1); have hu2 := h6 (.part2 0 0)
  have hu4 := h6 (.part4 0 0); have hu60 := h6 (.part6 0 0); have hu61 := h6 (.part6 0 1)
  simp only [Bool.false_eq_true, ↓reduceIte] at hp4 hu2 hu4 hu60 hu61
  simp only [witnessSVC_compG, witnessSVC_compH] at h2_2 h2_4 h2_60 h2_61
  simp only [hR_dot, hP_dot, hQ_dot] at hC hB0 hB1 hp3 hp50 hp51 hp1 h2_2 h2_4 h2_60 h2_61
  simp only [↓reduceIte] at hC hB0 hB1 hp3 hp50 hp51 hp1
  simp only [toCompactMPEC_ineqCon_cLower, toCompactMPEC_compG_part1, toCompactMPEC_compG_part2,
    toCompactMPEC_compG_part3, toCompactMPEC_compG_part4, toCompactMPEC_compG_part5,
    toCompactMPEC_compG_part6, toCompactMPEC_compH_part2, toCompactMPEC_compH_part4,
    toCompactMPEC_compH_part5, toCompactMPEC_compH_part6, SVCProblem.wHat_apply,
    MPECVar.alpha_apply, MPECVar.beta_apply, MPECVar.gamma_apply, Pi.zero_apply, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_two, witnessSVC]
    at hC hB0 hB1 hp3 hp50 hp51 hp1 h2_2 h2_4 h2_60 h2_61
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    at hC hB0 hB1 hp3 hp4 hp50 hp51 hp1 h2_2 h2_4 h2_60 h2_61 hu2 hu4 hu60 hu61
  norm_num [hu2, hu4, hu60, hu61] at hC hB0 hB1 hp3 hp50 hp51 hp1 h2_2 h2_4 h2_60 h2_61
  have hv_C : δz.1 .C = 0 := by linarith only [hC]
  have hv_b0 : δz.1 (.beta 0 0) = 0 := by linarith only [hB0]
  have hv_b1 : δz.1 (.beta 0 1) = 0 := by linarith only [hB1]
  have hv_g0_eq : δz.1 (.gamma 0 0) = 3 / 40 * δz.1 (.alpha 0 0) := by
    linarith only [hp50, h2_60, hv_b0]
  have hv_g1_eq : δz.1 (.gamma 0 1) = -(5 / 56) * δz.1 (.alpha 0 0) := by
    linarith only [hp51, h2_61, hv_b1]
  have hv_xi_eq : δz.1 (.xi 0 0) = 1 / 48 * δz.1 (.alpha 0 0) := by linarith only [h2_4, hv_C]
  have hv_a : δz.1 (.alpha 0 0) = 0 := by
    rw [hv_g0_eq, hv_g1_eq, hv_xi_eq, hv_b0, hv_b1] at hp3
    linarith only [hp3]
  have hv_g0 : δz.1 (.gamma 0 0) = 0 := by linarith only [hv_g0_eq, hv_a]
  have hv_g1 : δz.1 (.gamma 0 1) = 0 := by linarith only [hv_g1_eq, hv_a]
  have hv_xi : δz.1 (.xi 0 0) = 0 := by linarith only [hv_xi_eq, hv_a]
  have hv_w0 : δz.1 (.wbar 0) = 0 := by linarith only [hp50, hv_a, hv_b0, hv_g0]
  have hv_w1 : δz.1 (.wbar 1) = 0 := by linarith only [hp51, hv_a, hv_b1, hv_g1]
  have hv_z : δz.1 (.z 0 0) = 0 := by linarith only [hp1, hv_a, hv_b0, hv_b1, hv_g0, hv_g1]
  have hv_zeta : δz.1 (.zeta 0 0) = 0 := by linarith only [h2_2, hv_z]
  have hv0 : δz.1 = 0 := by
    ext c; rcases c with _ | j | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩
    · simpa using hv_C
    · fin_cases j
      · simpa using hv_w0
      · simpa using hv_w1
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using hv_zeta
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using hv_z
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using hv_a
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using hv_xi
    · rw [Subsingleton.elim t 0]; fin_cases j
      · simpa using hv_b0
      · simpa using hv_b1
    · rw [Subsingleton.elim t 0]; fin_cases j
      · simpa using hv_g0
      · simpa using hv_g1
  have hu0 : δz.2.2.2.2.2 = 0 := funext fun i ↦ by simpa [hv0] using h2 i
  rw [hv0] at h1
  simp only [dotProduct_zero, zero_smul, smul_zero, add_zero, Prod.fst_zero] at h1
  have h1' := fun c ↦ congr_fun h1 c
  have e0 := h1' .C; have e1 := h1' (.wbar 0); have e2 := h1' (.wbar 1)
  have e3 := h1' (.zeta 0 0); have e4 := h1' (.z 0 0); have e5 := h1' (.alpha 0 0)
  have e6 := h1' (.xi 0 0); have e7 := h1' (.beta 0 0); have e8 := h1' (.beta 0 1)
  have e9 := h1' (.gamma 0 0); have e10 := h1' (.gamma 0 1)
  simp only [witnessSVC_compG, witnessSVC_compH] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  rw [sum_mpecIneqIdx_2, sum_mpecCompIdx_1211, sum_mpecCompIdx_1211, sum_mpecCompIdx_1211]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [compactMatR_entry, witnessSVC_compactMatP_entry, compactMatQ_entry,
    toCompactMPEC_ineqCon_cUpper, toCompactMPEC_ineqCon_cLower,
    toCompactMPEC_ineqCon_wbarUpper, toCompactMPEC_ineqCon_wbarLower,
    toCompactMPEC_compG_part1, toCompactMPEC_compG_part2, toCompactMPEC_compG_part3,
    toCompactMPEC_compG_part4, toCompactMPEC_compG_part5, toCompactMPEC_compG_part6,
    toCompactMPEC_compH_part1, toCompactMPEC_compH_part2, toCompactMPEC_compH_part3,
    toCompactMPEC_compH_part4, toCompactMPEC_compH_part5, toCompactMPEC_compH_part6,
    SVCProblem.wHat_apply, MPECVar.alpha_apply, MPECVar.beta_apply, MPECVar.gamma_apply,
    Pi.zero_apply, dotProduct, Fin.sum_univ_two] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  norm_num [witnessSVC, Pi.single_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have g0 := h3 .cUpper; have g2 := h3 (.wbarUpper 0); have g3 := h3 (.wbarUpper 1)
  have g4 := h3 (.wbarLower 0); have g5 := h3 (.wbarLower 1); have G2 := h4 (.part2 0 0)
  have G4 := h4 (.part4 0 0); have G60 := h4 (.part6 0 0); have G61 := h4 (.part6 0 1)
  have H1 := h5 (.part1 0 0); have H2 := h5 (.part2 0 0); have H3 := h5 (.part3 0 0)
  have H4 := h5 (.part4 0 0); have H60 := h5 (.part6 0 0); have H61 := h5 (.part6 0 1)
  have GH1 := h6 (.part1 0 0); have GH3 := h6 (.part3 0 0); have GH50 := h6 (.part5 0 0)
  have GH51 := h6 (.part5 0 1)
  simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    at g0 g2 g3 g4 g5 G2 G4 G60 G61 H1 H2 H3 H4 H60 H61 GH1 GH3 GH50 GH51
  simp only [g0, g2, g3, g4, g5, G2, G4, G60, G61, H1, H2, H3, H4, H60, H61, GH1, GH3]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  clear h0 h1 h2 h3 h4 h5 h6 h1' hR_dot hP_dot hQ_dot
    hC hB0 hB1 hp3 hp4 hp50 hp51 hp1 h2_2 h2_4 h2_60 h2_61 hu2 hu4 hu60 hu61
  have hGH2 : δz.2.2.2.2.1 (.part2 0 0) = 0 := by linarith only [e3]
  have hG1 : δz.2.2.1 (.part1 0 0) = 0 := by linarith only [e4, hGH2]
  have hG50_eq : δz.2.2.1 (.part5 0 0) = 3 / 4 * δz.2.2.2.2.1 (.part6 0 0) := by
    linarith only [e1]
  have hG51_eq : δz.2.2.1 (.part5 0 1) = 1 / 4 * δz.2.2.2.2.1 (.part6 0 1) := by
    linarith only [e2]
  have hGH60_eq : δz.2.2.2.2.1 (.part6 0 0) = -(1 / 20) * δz.2.2.1 (.part3 0 0) := by
    linarith only [e1, e9, hG1]
  have hGH61_eq : δz.2.2.2.2.1 (.part6 0 1) = 5 / 28 * δz.2.2.1 (.part3 0 0) := by
    linarith only [e2, e10, hG1]
  have hG3 : δz.2.2.1 (.part3 0 0) = 0 := by
    rw [hG50_eq, hG51_eq, hGH60_eq, hGH61_eq] at e5
    linarith only [e5, e6, hG1]
  have hGH4 : δz.2.2.2.2.1 (.part4 0 0) = 0 := by linarith only [e6, hG3]
  have hGH60 : δz.2.2.2.2.1 (.part6 0 0) = 0 := by linarith only [e1, e9, hG1, hG3]
  have hGH61 : δz.2.2.2.2.1 (.part6 0 1) = 0 := by linarith only [e2, e10, hG1, hG3]
  have hG50 : δz.2.2.1 (.part5 0 0) = 0 := by linarith only [e1, hGH60]
  have hG51 : δz.2.2.1 (.part5 0 1) = 0 := by linarith only [e2, hGH61]
  have hH50 : δz.2.2.2.1 (.part5 0 0) = 0 := by linarith only [e7, hG50, hG3, hG1, hGH60]
  have hH51 : δz.2.2.2.1 (.part5 0 1) = 0 := by linarith only [e8, hG51, hG3, hG1, hGH61]
  have hcLower : δz.2.1 .cLower = 0 := by linarith only [e0, hGH4]
  refine Prod.ext hv0 (Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun i ↦ ?_)
    (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) hu0))))
  · rcases j with _ | _ | j | j
    · simpa using g0
    · simpa using hcLower
    · fin_cases j
      · simpa using g2
      · simpa using g3
    · fin_cases j
      · simpa using g4
      · simpa using g5
  · rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using hG1
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using G2
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using hG3
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using G4
    · rw [Subsingleton.elim t 0]; fin_cases j
      · simpa using hG50
      · simpa using hG51
    · rw [Subsingleton.elim t 0]; fin_cases j
      · simpa using G60
      · simpa using G61
  · rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using H1
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using H2
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using H3
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using H4
    · rw [Subsingleton.elim t 0]; fin_cases j
      · simpa using hH50
      · simpa using hH51
    · rw [Subsingleton.elim t 0]; fin_cases j
      · simpa using H60
      · simpa using H61
  · rcases i with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, j⟩ | ⟨t, j⟩
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using GH1
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using hGH2
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using GH3
    · rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; simpa using hGH4
    · rw [Subsingleton.elim t 0]; fin_cases j
      · simpa using GH50
      · simpa using GH51
    · rw [Subsingleton.elim t 0]; fin_cases j
      · simpa using hGH60
      · simpa using hGH61

private lemma witnessZStar_satisfiesAssumption1 :
    witnessSVC.SatisfiesAssumption1 (3 / 4) witnessZStar := fun p hp ↦ by
  rw [witnessZStar_activeSelection, Set.mem_singleton_iff] at hp; exact hp ▸ ker_fderiv_witnessZStar

/-- Concrete non-degenerate `SVCProblem 1 2 1 1` witness satisfying the Scholtes KKT system,
strict complementarity separation (singleton active selection mask), nonzero classifier weights, and
`SatisfiesAssumption1` at `τ = 3 / 4`. -/
theorem exists_nontrivial_svc_assumption1_witness :
    ∃ (P : SVCProblem 1 2 1 1) (τ : ℝ) (zStar : KKTVar 1 2 1 1)
      (pStar : SelectionMask 1 2 1 1),
      0 < τ ∧ zStar ∈ P.omegaTilde ∧ P.kktSystemF τ zStar = 0 ∧
      P.SatisfiesAssumption1 τ zStar ∧
      activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) zStar = {pStar} ∧
      P.wHat 0 (zStar.1.alpha 0) (zStar.1.beta 0) (zStar.1.gamma 0) ≠ 0 := by
  refine ⟨witnessSVC, 3 / 4, witnessZStar, witnessMask, by norm_num, witnessZStar_kkt.1,
    witnessZStar_kkt.2, witnessZStar_satisfiesAssumption1, witnessZStar_activeSelection,
    fun h0 ↦ ?_⟩
  have h0' := congr_fun h0 0
  dsimp only [witnessZStar] at h0'
  rw [witnessSVC_wHat] at h0'; norm_num at h0'

private noncomputable def witnessDeltaSeq : ℕ → ℝ
  | 0 => 1 / 2 | k + 1 => witnessDeltaSeq k ^ 2 / (1 + witnessDeltaSeq k)

private lemma witnessDeltaSeq_bounds (k : ℕ) :
    0 < witnessDeltaSeq k ∧ witnessDeltaSeq k ≤ 1 / 2 := by
  induction k with
  | zero => simp [witnessDeltaSeq]
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := ih; have hden : 0 < 1 + witnessDeltaSeq k := by linarith
    exact ⟨div_pos (sq_pos_of_pos hpos) hden, (div_le_iff₀ hden).mpr (by nlinarith)⟩

private lemma witnessDeltaSeq_le_pow (k : ℕ) : witnessDeltaSeq k ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [witnessDeltaSeq]
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := witnessDeltaSeq_bounds k
    calc witnessDeltaSeq (k + 1) ≤ witnessDeltaSeq k ^ 2 :=
        div_le_self (sq_nonneg _) (by linarith)
      _ ≤ (1 / 2 : ℝ) * witnessDeltaSeq k := by nlinarith
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) := by ring

private noncomputable def witnessTrajZ (k : ℕ) : KKTVar 1 2 1 1 :=
  (witnessV, witnessLamG, witnessLamGc, witnessLamHc, witnessLamGH,
    witnessU + Pi.single (.part5 0 1) (witnessDeltaSeq k))

private noncomputable def witnessTrajD (k : ℕ) : KKTVar 1 2 1 1 :=
  (0, 0, 0, 0, 0, Pi.single (.part5 0 1) (-witnessDeltaSeq k / (1 + witnessDeltaSeq k)))

private lemma mem_omegaTilde_witnessTrajZ (k : ℕ) : witnessTrajZ k ∈ witnessSVC.omegaTilde := by
  have hpos := (witnessDeltaSeq_bounds k).1; have hz := witnessZStar_kkt.1
  rw [SVCProblem.mem_omegaTilde_iff] at hz ⊢
  refine ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun i ↦ ?_, hz.2.2.2.2.2.1,
    hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2⟩
  have h5 := hz.2.2.2.2.1 i
  dsimp only [witnessZStar] at h5
  by_cases hi : i = .part5 0 1
  · subst hi; simp only [witnessTrajZ, Pi.add_apply, Pi.single_eq_same]; linarith
  · simp only [witnessTrajZ, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]; exact h5

private lemma witnessTrajZ_add_d (k : ℕ) :
    witnessTrajZ k + witnessTrajD k = witnessTrajZ (k + 1) := by
  have hden : (1 + witnessDeltaSeq k : ℝ) ≠ 0 := by linarith [(witnessDeltaSeq_bounds k).1]
  refine Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext (add_zero _)
    (Prod.ext (add_zero _) (Prod.ext (add_zero _) (funext fun i ↦ ?_)))))
  by_cases hi : i = .part5 0 1
  · subst hi
    simp only [witnessTrajZ, witnessTrajD, Prod.snd_add, Pi.add_apply, Pi.single_eq_same,
      witnessDeltaSeq]
    field_simp; ring
  · simp only [witnessTrajZ, witnessTrajD, Prod.snd_add, Pi.add_apply, Pi.single_eq_of_ne hi,
      add_zero]

private lemma witnessSVC_kktSystemF_trajZ (k : ℕ) :
    witnessSVC.kktSystemF (3 / 4) (witnessTrajZ k) =
      (0, Pi.single (.part5 0 1) (witnessDeltaSeq k), 0, 0, 0, 0) := by
  have hpos := (witnessDeltaSeq_bounds k).1; have hF0 := witnessZStar_kkt.2
  rw [SVCProblem.kktSystemF_def] at hF0 ⊢
  have h1 := congrArg Prod.fst hF0
  have h3 := congrArg (fun y ↦ y.2.2.1) hF0
  have h4 := congrArg (fun y ↦ y.2.2.2.1) hF0
  have h5 := congrArg (fun y ↦ y.2.2.2.2.1) hF0
  dsimp only [witnessZStar] at h1 h3 h4 h5
  refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_)
    (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun i ↦ ?_)))))
  · dsimp only [witnessTrajZ]; exact h1
  · have h2i := congrFun (congrArg (fun y ↦ y.2.1) hF0) i
    dsimp only [witnessZStar] at h2i
    by_cases hi : i = .part5 0 1
    · subst hi
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h2i
      simp only [witnessTrajZ, Pi.add_apply, Pi.single_eq_same]
      linarith
    · simp only [witnessTrajZ, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
      exact h2i
  · dsimp only [witnessTrajZ]; exact h3
  · dsimp only [witnessTrajZ]; exact h4
  · dsimp only [witnessTrajZ]; exact h5
  · have h6i := congrFun (congrArg (fun y ↦ y.2.2.2.2.2) hF0) i
    dsimp only [witnessZStar] at h6i
    by_cases hi : i = .part5 0 1
    · subst hi
      simp only [witnessTrajZ, Pi.add_apply, Pi.single_eq_same, witnessLamGH, witnessU]
      exact min_eq_left (by linarith)
    · simp only [witnessTrajZ, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
      exact h6i

private lemma activeSelection_witnessTrajZ (k : ℕ) :
    witnessMask ∈ activeSelection (witnessSVC.kktSystemF (3 / 4))
      (witnessSVC.kktSelectionPiece (3 / 4)) (witnessTrajZ k) := by
  have hpos := (witnessDeltaSeq_bounds k).1
  have hact := witnessZStar_activeSelection ▸ Set.mem_singleton witnessMask
  rw [witnessSVC.mem_activeSelection_kktSystemF_iff] at hact ⊢
  refine ⟨hact.1, hact.2.1, hact.2.2.1, fun i ↦ ?_⟩; have h4i := hact.2.2.2 i
  dsimp only [witnessZStar] at h4i
  by_cases hi : i = .part5 0 1
  · subst hi
    simp only [witnessTrajZ, Pi.add_apply, Pi.single_eq_same, witnessMask, witnessLamGH,
      witnessU]
    exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ by linarith⟩
  · simp only [witnessTrajZ, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
    exact h4i

private lemma isLPNewtonSubproblemSol_witnessTraj (k : ℕ) :
    IsLPNewtonSubproblemSol (witnessSVC.kktSystemF (3 / 4)) witnessSVC.omegaTilde
      (witnessTrajZ k)
      (fderiv ℝ (witnessSVC.kktSelectionPiece (3 / 4) witnessMask) (witnessTrajZ k))
      (1 / (1 + witnessDeltaSeq k)) (witnessTrajD k) := by
  set δ := witnessDeltaSeq k; have hδ : witnessDeltaSeq k = δ := rfl
  obtain ⟨hpos, _⟩ := witnessDeltaSeq_bounds k; have hden : 0 < 1 + δ := by linarith
  have hδ0 : 0 ≤ δ := hδ ▸ hpos.le
  have hF_eq := witnessSVC_kktSystemF_trajZ k
  have hF_norm : ‖witnessSVC.kktSystemF (3 / 4) (witnessTrajZ k)‖ = δ := by
    rw [hF_eq, hδ]
    simp only [Prod.norm_def, norm_zero, Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hδ0,
      max_self, max_eq_left hδ0, max_eq_right hδ0]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hres : witnessSVC.kktSystemF (3 / 4) (witnessTrajZ k) +
        (fderiv ℝ (witnessSVC.kktSelectionPiece (3 / 4) witnessMask) (witnessTrajZ k))
          (witnessTrajD k) = (0, Pi.single (.part5 0 1) (δ ^ 2 / (1 + δ)), 0, 0, 0, 0) := by
      rw [hF_eq, witnessSVC.fderiv_kktSelectionPiece_apply]
      refine Prod.ext (by simp [witnessTrajD]) (Prod.ext (funext fun i ↦ ?_)
        (Prod.ext (funext fun _ ↦ by simp [witnessTrajD])
          (Prod.ext (funext fun _ ↦ by simp [witnessTrajD])
            (Prod.ext (funext fun _ ↦ by simp [witnessTrajD]) (funext fun i ↦ ?_)))))
      · by_cases hi : i = .part5 0 1
        · subst hi; simp [witnessTrajD, hδ]; field_simp; ring
        · simp [witnessTrajD, Pi.single_eq_of_ne hi]
      · by_cases hi : i = .part5 0 1
        · subst hi; simp [witnessTrajD, witnessMask]
        · simp only [Prod.snd_add, Pi.add_apply, witnessTrajD, Pi.zero_apply, zero_add]
          split_ifs <;> simp [Pi.single_eq_of_ne hi]
    have hres_nonneg : 0 ≤ δ ^ 2 / (1 + δ) := div_nonneg (sq_nonneg δ) hden.le
    rw [hF_norm, hres]
    simp only [Prod.norm_def, norm_zero, Pi.norm_single, Real.norm_eq_abs,
      abs_of_nonneg hres_nonneg, max_self, max_eq_left hres_nonneg, max_eq_right hres_nonneg,
      one_div_mul_eq_div, le_rfl]
  · have hD_nonneg : 0 ≤ δ / (1 + δ) := div_nonneg hδ0 hden.le
    rw [hF_norm]
    simp only [witnessTrajD, Prod.norm_def, norm_zero, Pi.norm_single, Real.norm_eq_abs, abs_div,
      abs_neg, hδ, abs_of_nonneg hδ0, abs_of_pos hden, max_eq_right hD_nonneg,
      one_div_mul_eq_div, le_rfl]
  · rw [witnessTrajZ_add_d]; exact mem_omegaTilde_witnessTrajZ (k + 1)
  · intro η' d' ⟨h1, h2, _⟩; rw [hF_norm] at h1 h2
    have hpt : (witnessSVC.kktSystemF (3 / 4) (witnessTrajZ k) +
        (fderiv ℝ (witnessSVC.kktSelectionPiece (3 / 4) witnessMask) (witnessTrajZ k))
          d').2.1 (.part5 0 1) = δ + d'.2.2.2.2.2 (.part5 0 1) := by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hF_eq,
        witnessSVC.fderiv_kktSelectionPiece_apply]
      dsimp only [witnessTrajZ]; rw [witnessSVC_compH, witnessSVC_compG]; simp [hδ]
    have hle1 : δ + d'.2.2.2.2.2 (.part5 0 1) ≤ η' * δ ^ 2 :=
      (le_abs_self _).trans (hpt ▸ Real.norm_eq_abs _ ▸ (norm_le_pi_norm _ (.part5 0 1)).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans h1))
    have hle2 : -d'.2.2.2.2.2 (.part5 0 1) ≤ η' * δ :=
      (neg_le_abs _).trans (Real.norm_eq_abs _ ▸ (norm_le_pi_norm _ (.part5 0 1)).trans
        (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))).trans h2))
    have hmul : 1 * δ ≤ (η' * (1 + δ)) * δ := by nlinarith
    exact (div_le_iff₀ hden).mpr (by simpa [hδ] using le_of_mul_le_mul_right hmul hpos)

private lemma isMinArmijoStep_witnessTraj (k : ℕ) :
    IsMinArmijoStep (witnessSVC.kktSystemF (3 / 4)) (witnessTrajZ k) (witnessTrajD k)
      (1 / (1 + witnessDeltaSeq k)) (1 / 2) (1 / 2) 0 := by
  rw [isMinArmijoStep_zero_iff, satisfiesArmijoCondition_zero_iff, witnessTrajZ_add_d]
  set δ := witnessDeltaSeq k; have hδ : witnessDeltaSeq k = δ := rfl
  obtain ⟨hpos, _⟩ := witnessDeltaSeq_bounds k
  have hδ0 : 0 ≤ δ := hδ ▸ hpos.le
  have hden : (1 + δ : ℝ) ≠ 0 := by linarith
  have hres_nonneg : 0 ≤ δ ^ 2 / (1 + δ) := div_nonneg (sq_nonneg δ) (by linarith)
  rw [lpNewtonDelta_def, witnessSVC_kktSystemF_trajZ (k + 1), witnessSVC_kktSystemF_trajZ k,
    witnessDeltaSeq, hδ]
  simp only [Prod.norm_def, norm_zero, Pi.norm_single, Real.norm_eq_abs,
    abs_of_nonneg hres_nonneg, abs_of_nonneg hδ0, max_self,
    max_eq_left hres_nonneg, max_eq_right hres_nonneg, max_eq_left hδ0, max_eq_right hδ0]
  have hident : δ ^ 2 / (1 + δ) + δ / (2 * (1 + δ)) =
      δ + (1 / 2 : ℝ) * -(δ * (1 - 1 / (1 + δ) * δ)) := by field_simp; ring
  linarith [show (0 : ℝ) ≤ δ / (2 * (1 + δ)) by positivity]

private lemma norm_witnessTrajZ_sub_zStar (k : ℕ) :
    ‖witnessTrajZ k - witnessZStar‖ = witnessDeltaSeq k := by
  have hsub : witnessTrajZ k - witnessZStar =
      (0, 0, 0, 0, 0, Pi.single (.part5 0 1) (witnessDeltaSeq k)) := by
    refine Prod.ext (sub_self _) (Prod.ext (sub_self _) (Prod.ext (sub_self _)
      (Prod.ext (sub_self _) (Prod.ext (sub_self _) (funext fun i ↦ ?_)))))
    simp [witnessTrajZ, witnessZStar]
  rw [hsub]
  have h0 : 0 ≤ witnessDeltaSeq k := (witnessDeltaSeq_bounds k).1.le
  simp only [Prod.norm_def, norm_zero, Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg h0,
    max_eq_right h0]

/-- Explicit non-degenerate `GRLPN` inner-loop LP-Newton trajectory witness at `τ = 3 / 4`
converging Q-quadratically (and Q-superlinearly) with unit Armijo steps `m k = 0` to `witnessZStar`,
where `witnessSVC.SatisfiesAssumption1 (3 / 4) witnessZStar` holds. -/
theorem exists_nontrivial_grlpn_inner_convergence_witness :
    ∃ (P : SVCProblem 1 2 1 1) (τ : ℝ) (zStar : KKTVar 1 2 1 1)
      (z : ℕ → KKTVar 1 2 1 1) (p : ℕ → SelectionMask 1 2 1 1)
      (η : ℕ → ℝ) (d : ℕ → KKTVar 1 2 1 1) (m : ℕ → ℕ),
      0 < τ ∧ zStar ∈ P.omegaTilde ∧ P.kktSystemF τ zStar = 0 ∧
      P.SatisfiesAssumption1 τ zStar ∧
      IsLPNewtonTrajectory (P.kktSystemF τ) (P.kktSelectionPiece τ) P.omegaTilde
        (1 / 2) (1 / 2) z p η d m ∧
      Tendsto z atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar ∧
      (∀ k, m k = 0) ∧ (∀ k, z k ≠ zStar) := by
  have hdelta_lim : Tendsto witnessDeltaSeq atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (witnessDeltaSeq_bounds k).1.le) witnessDeltaSeq_le_pow
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hlim : Tendsto witnessTrajZ atTop (𝓝 witnessZStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [norm_witnessTrajZ_sub_zStar] using hdelta_lim)
  refine ⟨witnessSVC, 3 / 4, witnessZStar, witnessTrajZ, fun _ ↦ witnessMask,
    fun k ↦ 1 / (1 + witnessDeltaSeq k), witnessTrajD, fun _ ↦ 0, by norm_num,
    witnessZStar_kkt.1, witnessZStar_kkt.2, witnessZStar_satisfiesAssumption1,
    fun k ↦ ⟨mem_omegaTilde_witnessTrajZ k, activeSelection_witnessTrajZ k,
      isLPNewtonSubproblemSol_witnessTraj k, isMinArmijoStep_witnessTraj k,
      by rw [pow_zero, one_smul, witnessTrajZ_add_d]⟩,
    hlim, convergesQSuperlinearlyTo_of_eventually_le_mul_sq (C := 1) hlim
      (Eventually.of_forall fun k ↦ by
        rw [dist_eq_norm, norm_witnessTrajZ_sub_zStar, dist_eq_norm, norm_witnessTrajZ_sub_zStar,
          one_mul, witnessDeltaSeq]
        exact div_le_self (sq_nonneg _) (by linarith [(witnessDeltaSeq_bounds k).1])),
    fun _ ↦ rfl, fun k heq ↦ ?_⟩
  have hpos := (witnessDeltaSeq_bounds k).1
  have h2 := congrFun (congrArg (fun w : KKTVar 1 2 1 1 ↦ w.2.2.2.2.2) heq) (.part5 0 1)
  simp only [witnessTrajZ, witnessZStar, Pi.add_apply, Pi.single_eq_same] at h2; linarith

end Witnesses

end Papers.arxiv_2312_10848
