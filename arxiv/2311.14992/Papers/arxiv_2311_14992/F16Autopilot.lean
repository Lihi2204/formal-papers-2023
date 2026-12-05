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

public import Papers.arxiv_2311_14992.ProblemSetup
public import Papers.arxiv_2311_14992.Optimality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2311_14992.F16FixedPoint
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Section IV: Stochastic $H_2/H_\infty$ Autopilot Control on the F-16 Aircraft Model

Formalizes the third-order F-16 aircraft autopilot simulation study with multiplicative noise from
Section IV of Jiang, Wang, Zhao, and Shi (`arXiv:2311.14992v1`) under standard Lean axioms.

## Main declarations

- **SDLTI F-16 System Parameters and Reported Gains**: `f16A1`, `f16B1`, `f16C1`, `f16A2`, `f16C2`,
  `f16C`, `f16D`, `f16Gamma`, `f16InitState`, `f16K1Init`, `f16K2Init`, `f16P1Ref`, `f16P2Ref`,
  `f16K1Ref`, `f16K2Ref`, `f16KHat1`, `f16KHat2`, `f16Tol`, and probing-noise sequences
  `f16ProbeU1`, `f16ProbeV1`, `f16ProbeU2`, `f16ProbeV2`, `f16ProbeU3`, `f16ProbeV3`.
- **Structural Verification under Standard Lean Axioms**: `f16D_transpose_mul_self`,
  `f16C_transpose_mul_self_posDef`, `f16_isExactObservable`, `f16_zeroCtrl_isAdmissible`,
  `f16_zeroCtrl_perturbationNormLt`, and `f16_feasible_and_observable`.
- **Existence and Localization for Problem 1**:
  `f16_exists_stabilizingCoupledGARE` and `f16_exists_stochasticH2HInftySolution`, proved
  under standard Lean axioms via a preconditioned 18-dimensional Banach fixed-point contraction
  (`exists_stabilizingCoupledGARE_fin3_of_contraction`) combined with
  `isStochasticH2HInftySolution_of_isStabilizingCoupledGARE`.

## Source correspondence

- `final_version.tex`, Section IV (`final_version.tex:916-1070`,
  `\eqref{system}`): F-16 autopilot matrices, reported coupled GARE solutions,
  initial gains, probing-noise Cases 1–3, and existence of the stabilizing coupled GARE solution
  solving Problem 1.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2311_14992

section PrivateHelpers

private lemma fin1_eq (x : Fin 1) : x = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) x

private lemma fin3_eq (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 :=
  Fin.cases (Or.inl rfl) (fun j ↦ Fin.cases (Or.inr (Or.inl rfl))
    (fun k ↦ Fin.cases (Or.inr (Or.inr rfl)) (fun m ↦ Fin.elim0 m) k) j) x

private lemma fin4_eq (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 :=
  Fin.cases (Or.inl rfl) (fun j ↦ Fin.cases (Or.inr (Or.inl rfl))
    (fun k ↦ Fin.cases (Or.inr (Or.inr (Or.inl rfl)))
      (fun l ↦ Fin.cases (Or.inr (Or.inr (Or.inr rfl))) (fun m ↦ Fin.elim0 m) l) k) j) x

private lemma dotProduct_self_nonneg_f16 {m : Type*} [Fintype m] (x : m → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma posDef_of_isSymm_of_forall_pos_f16 {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : S.IsSymm) (h : ∀ x : m → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    S.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by
    simpa using h x hx

private lemma diagDom_quad_ge {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsSymm) (z : m → ℝ) :
    ∑ i : m, (S i i - ∑ j : m, if i = j then 0 else |S i j|) * (z i * z i) ≤
      z ⬝ᵥ (S *ᵥ z) := by
  let off : m → m → ℝ := fun i j ↦ if i = j then 0 else |S i j|
  have hoff_symm : ∀ i j : m, off j i = off i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [off, hij, Ne.symm hij, ↓reduceIte, hS.apply j i]
  have hswap : ∑ i : m, (∑ j : m, off i j) * (z i * z i) =
      ∑ i : m, ∑ j : m, off i j * (z j * z j) := by
    calc ∑ i : m, (∑ j : m, off i j) * (z i * z i)
        = ∑ i : m, ∑ j : m, off i j * (z i * z i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      _ = ∑ j : m, ∑ i : m, off i j * (z i * z i) := Finset.sum_comm
      _ = ∑ i : m, ∑ j : m, off i j * (z j * z j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hoff_symm i j]
  have hquad : z ⬝ᵥ (S *ᵥ z) = ∑ i : m, S i i * (z i * z i) +
      ∑ i : m, ∑ j : m, (if i = j then 0 else S i j * (z i * z j)) := by
    rw [← Finset.sum_add_distrib]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show S i i * (z i * z i) = ∑ j : m, if i = j then S i j * (z i * z j) else 0 by simp,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [hij] <;> ring
  have h1 : 2 * (∑ i : m, (S i i - ∑ j : m, off i j) * (z i * z i)) =
      2 * ∑ i : m, S i i * (z i * z i) -
        (∑ i : m, ∑ j : m, off i j * (z i * z i) +
          ∑ i : m, ∑ j : m, off i j * (z j * z j)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [← hswap]; simp_rw [Finset.sum_mul]; ring
  have hsum2 : ∑ i : m, ∑ j : m, (if i = j then (0 : ℝ) else
        2 * (S i j * (z i * z j)) + |S i j| * (z i * z i + z j * z j)) =
      2 * ∑ i : m, ∑ j : m, (if i = j then 0 else S i j * (z i * z j)) +
        (∑ i : m, ∑ j : m, off i j * (z i * z i) +
          ∑ i : m, ∑ j : m, off i j * (z j * z j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [off, hij]
    · simp [off, hij]; ring
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : m, (if i = j then (0 : ℝ) else
      2 * (S i j * (z i * z j)) + |S i j| * (z i * z i + z j * z j)) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact le_rfl
    · by_cases hs : 0 ≤ S i j
      · rw [abs_of_nonneg hs]; nlinarith [sq_nonneg (z i + z j)]
      · rw [abs_of_neg (lt_of_not_ge hs)]; nlinarith [sq_nonneg (z i - z j)]
  linarith

private lemma posDef_of_diagDom {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsSymm)
    (hdom : ∀ i : m, (∑ j : m, if i = j then 0 else |S i j|) < S i i) : S.PosDef := by
  refine posDef_of_isSymm_of_forall_pos_f16 hS fun z hz ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have hle := Finset.single_le_sum (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hdom i).le)
    (mul_self_nonneg (z i))) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr (hdom i₀)) (mul_self_pos.mpr hi₀))
    (hle.trans (diagDom_quad_ge hS z))

private lemma quad_nonneg_of_diagDom {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsSymm)
    (hdom : ∀ i : m, (∑ j : m, if i = j then 0 else |S i j|) ≤ S i i) (z : m → ℝ) :
    0 ≤ z ⬝ᵥ (S *ᵥ z) :=
  (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hdom i))
    (mul_self_nonneg (z i))).trans (diagDom_quad_ge hS z)

end PrivateHelpers

/-! ### F-16 Aircraft Autopilot SDLTI System Parameters -/

section F16Parameters

/-- Deterministic drift matrix $A_1 \in M_3(\mathbb{R})$ of the discrete-time F-16 aircraft
autopilot model (`final_version.tex`, Section IV). -/
def f16A1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 0.906488 else if j.1 = 1 then 0.0816012 else -0.0005)
    else if i.1 = 1 then
      (if j.1 = 0 then 0.0741349 else if j.1 = 1 then 0.90121 else -0.000708383)
    else (if j.1 = 0 then 0 else if j.1 = 1 then 0 else 0.132655)

/-- Control input matrix $B_1 \in M_{3 \times 1}(\mathbb{R})$ of the F-16 aircraft autopilot
model (`final_version.tex`, Section IV). -/
def f16B1 : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    if i.1 = 0 then -0.00150808 else if i.1 = 1 then -0.0096 else 0.867345

/-- Deterministic disturbance input matrix $C_1 \in M_{3 \times 1}(\mathbb{R})$ of the F-16
aircraft autopilot model (`final_version.tex`, Section IV). -/
def f16C1 : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    if i.1 = 0 then 0.00951892 else if i.1 = 1 then 0.00038373 else 0

/-- State-dependent multiplicative noise matrix $A_2 \in M_3(\mathbb{R})$ of the F-16 aircraft
autopilot model (`final_version.tex`, Section IV). -/
def f16A2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 0.0072 else if j.1 = 1 then 0.0026 else 0.0001)
    else if i.1 = 1 then (if j.1 = 0 then 0.0041 else if j.1 = 1 then 0.0917 else 0.0072)
    else (if j.1 = 0 then 0 else if j.1 = 1 then 0 else 0.0505)

/-- Disturbance-dependent multiplicative noise matrix $C_2 \in M_{3 \times 1}(\mathbb{R})$ of
the F-16 aircraft autopilot model (`final_version.tex`, Section IV). -/
def f16C2 : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    if i.1 = 0 then 0.00156 else if i.1 = 1 then 0.00037 else 0

/-- Regulated state-output matrix $C = I_3 \in M_3(\mathbb{R})$ (`Q = Cᵀ * C = I_3`). -/
def f16C : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Regulated control-output matrix $D = I_1 \in M_1(\mathbb{R})$ (`Dᵀ * D = I_1`). -/
def f16D : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Prescribed disturbance attenuation level $\gamma = 1$ in the F-16 autopilot experiment. -/
def f16Gamma : ℝ := 1

/-- Initial state $x_0 = [10, 5, -2]^\top$ used in the F-16 autopilot simulation
(`final_version.tex`, Section IV). -/
def f16InitState : Fin 3 → ℝ :=
  fun i ↦ if i.1 = 0 then 10 else if i.1 = 1 then 5 else -2

/-- Positivity of the disturbance attenuation threshold `f16Gamma`. -/
theorem f16Gamma_pos : 0 < f16Gamma := by
  norm_num [f16Gamma]

/-- Verification of $D^\top D = I_1$ for the F-16 regulated output (`\eqref{system}`). -/
theorem f16D_transpose_mul_self : f16Dᵀ * f16D = 1 := by
  simp [f16D]

/-- State cost matrix identity $Q = C^\top C = I_3$. -/
theorem f16C_transpose_mul_self : f16Cᵀ * f16C = 1 := by
  simp [f16C]

/-- Positive definiteness of $Q = C^\top C = I_3$ for the F-16 autopilot model. -/
theorem f16C_transpose_mul_self_posDef : (f16Cᵀ * f16C).PosDef := by
  rw [f16C_transpose_mul_self]
  exact Matrix.PosDef.one

/-- Non-degeneracy of state-dependent multiplicative noise (`f16A2 ≠ 0`). -/
theorem f16A2_ne_zero : f16A2 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [f16A2, Matrix.of_apply, Fin.val_zero, ↓reduceIte, Matrix.zero_apply] at h00
  norm_num at h00

/-- Non-degeneracy of the control channel (`f16B1 ≠ 0`). -/
theorem f16B1_ne_zero : f16B1 ≠ 0 := by
  intro h
  have h20 := congrFun (congrFun h 2) 0
  simp only [f16B1, Matrix.of_apply, Matrix.zero_apply] at h20
  norm_num at h20

/-- Non-degeneracy of the deterministic disturbance channel (`f16C1 ≠ 0`). -/
theorem f16C1_ne_zero : f16C1 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [f16C1, Matrix.of_apply, Fin.val_zero, ↓reduceIte, Matrix.zero_apply] at h00
  norm_num at h00

/-- Non-degeneracy of disturbance-dependent multiplicative noise (`f16C2 ≠ 0`). -/
theorem f16C2_ne_zero : f16C2 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [f16C2, Matrix.of_apply, Fin.val_zero, ↓reduceIte, Matrix.zero_apply] at h00
  norm_num at h00

end F16Parameters

/-! ### Reported Coupled GARE Solutions, Initial Gains, and Probing Noise Cases -/

section ReportedQuantitiesAndProbing

/-- Reported coupled GARE value matrix $P_1^*$ (`final_version.tex`, Section IV). -/
def f16P1Ref : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then -16.3448 else if j.1 = 1 then -13.4481 else 0.0079)
    else if i.1 = 1 then (if j.1 = 0 then -13.4481 else if j.1 = 1 then -17.2342 else 0.0067)
    else (if j.1 = 0 then 0.0079 else if j.1 = 1 then 0.0067 else -1.0101)

/-- Reported coupled GARE value matrix $P_2^*$ (`final_version.tex`, Section IV). -/
def f16P2Ref : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 16.9864 else if j.1 = 1 then 14.0870 else -0.0082)
    else if i.1 = 1 then (if j.1 = 0 then 14.0870 else if j.1 = 1 then 17.8859 else -0.0070)
    else (if j.1 = 0 then -0.0082 else if j.1 = 1 then -0.0070 else 1.0101)

/-- Reported optimal disturbance gain $K_1^*$ (`final_version.tex`, Section IV). -/
def f16K1Ref : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    if j.1 = 0 then 0.1559 else if j.1 = 1 then 0.1353 else 0

/-- Reported optimal control gain $K_2^*$ (`final_version.tex`, Section IV). -/
def f16K2Ref : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    if j.1 = 0 then 0.0949 else if j.1 = 1 then 0.1097 else -0.0661

/-- Initial disturbance gain $K_1^{(0)}$ (`final_version.tex`, Section IV). -/
def f16K1Init : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    if j.1 = 0 then 0.6305 else if j.1 = 1 then 1.6421 else -1.0436

/-- Initial control gain $K_2^{(0)}$ (`final_version.tex`, Section IV). -/
def f16K2Init : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    if j.1 = 0 then 2.7695 else if j.1 = 1 then 0.1328 else -0.1702

/-- Reported learned disturbance gain $\hat{K}_1$ across Cases 1–3 (`final_version.tex`,
Section IV). -/
def f16KHat1 : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    if j.1 = 0 then 0.1556 else if j.1 = 1 then 0.1350 else 0

/-- Reported learned control gain $\hat{K}_2$ across Cases 1–3 (`final_version.tex`,
Section IV). -/
def f16KHat2 : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    if j.1 = 0 then 0.0946 else if j.1 = 1 then 0.1093 else -0.0661

/-- Stopping tolerance $\varepsilon = 10^{-3}$ for the Q-learning F-16 experiment. -/
noncomputable def f16Tol : ℝ := 1 / 1000

/-- Case 1 control probing noise $e_{uk} = \sin(1.009 k) + \cos^2(0.538 k)$. -/
noncomputable def f16ProbeU1 : ℕ → Fin 1 → ℝ :=
  fun k _ ↦ Real.sin (1.009 * k) + Real.cos (0.538 * k) ^ 2

/-- Case 1 disturbance probing noise $e_{vk} = \sin(9.7 k) + \cos^2(10.2 k)$. -/
noncomputable def f16ProbeV1 : ℕ → Fin 1 → ℝ :=
  fun k _ ↦ Real.sin (9.7 * k) + Real.cos (10.2 * k) ^ 2

/-- Case 2 control probing noise $e_{uk} = \sin(0.9 k) + \cos(100 k)$. -/
noncomputable def f16ProbeU2 : ℕ → Fin 1 → ℝ :=
  fun k _ ↦ Real.sin (0.9 * k) + Real.cos (100 * k)

/-- Case 2 disturbance probing noise $e_{vk} = \sin(10 k) + \cos(10 k)$. -/
noncomputable def f16ProbeV2 : ℕ → Fin 1 → ℝ :=
  fun k _ ↦ Real.sin (10 * k) + Real.cos (10 * k)

/-- Case 3 control probing noise $e_{uk} = \sin(1.009 k) + \cos^2(0.538 k) + \sin(0.9 k) +
\cos(100 k)$. -/
noncomputable def f16ProbeU3 : ℕ → Fin 1 → ℝ :=
  fun k _ ↦
    Real.sin (1.009 * k) + Real.cos (0.538 * k) ^ 2 + Real.sin (0.9 * k) + Real.cos (100 * k)

/-- Case 3 disturbance probing noise $e_{vk} = \sin(9.7 k) + \cos^2(10.2 k) + \sin(10 k) +
\cos(10 k)$. -/
noncomputable def f16ProbeV3 : ℕ → Fin 1 → ℝ :=
  fun k _ ↦
    Real.sin (9.7 * k) + Real.cos (10.2 * k) ^ 2 + Real.sin (10 * k) + Real.cos (10 * k)

/-- Symmetry of the reported value matrix `f16P1Ref`. -/
theorem f16P1Ref_isSymm : f16P1Ref.IsSymm := by
  ext i j
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    simp [f16P1Ref]

/-- Symmetry of the reported value matrix `f16P2Ref`. -/
theorem f16P2Ref_isSymm : f16P2Ref.IsSymm := by
  ext i j
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    simp [f16P2Ref]

/-- Negative definiteness of the reported value matrix `f16P1Ref` (`(-f16P1Ref).PosDef`). -/
theorem f16P1Ref_neg_posDef : (-f16P1Ref).PosDef := by
  refine posDef_of_diagDom f16P1Ref_isSymm.neg fun i ↦ ?_
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, Matrix.neg_apply, f16P1Ref, Matrix.of_apply] <;> norm_num

/-- Positive definiteness of the reported value matrix `f16P2Ref`. -/
theorem f16P2Ref_posDef : f16P2Ref.PosDef := by
  refine posDef_of_diagDom f16P2Ref_isSymm fun i ↦ ?_
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, f16P2Ref, Matrix.of_apply] <;> norm_num

/-- Positive definiteness of $\Delta_1(P_1^*)$ at the reported reference matrix `f16P1Ref`. -/
theorem f16_gareDelta1_ref_posDef :
    (Matrix.gareDelta1 f16C1 f16C2 f16Gamma f16P1Ref).PosDef := by
  have hsymm : (Matrix.gareDelta1 f16C1 f16C2 f16Gamma f16P1Ref).IsSymm :=
    Matrix.isSymm_gareDelta1 f16C1 f16C2 f16Gamma f16P1Ref_isSymm
  refine posDef_of_isSymm_of_forall_pos_f16 hsymm fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by rcases fin1_eq i with rfl; exact h)
  have h00 : 0 < Matrix.gareDelta1 f16C1 f16C2 f16Gamma f16P1Ref 0 0 := by
    simp only [Matrix.gareDelta1_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      f16Gamma, f16C1, f16C2, f16P1Ref, Matrix.of_apply]
    norm_num
  have hquad : x ⬝ᵥ (Matrix.gareDelta1 f16C1 f16C2 f16Gamma f16P1Ref *ᵥ x) =
      Matrix.gareDelta1 f16C1 f16C2 f16Gamma f16P1Ref 0 0 * (x 0 * x 0) := by
    simp [dotProduct, Matrix.mulVec]; ring
  rw [hquad]
  exact mul_pos h00 (mul_self_pos.mpr hx0)

/-- Positive definiteness of $\Delta_2(P_2^*)$ at the reported reference matrix `f16P2Ref`. -/
theorem f16_gareDelta2_ref_posDef :
    (Matrix.gareDelta2 f16B1 f16P2Ref).PosDef :=
  Matrix.posDef_gareDelta2 f16B1 f16P2Ref_posDef.posSemidef

/-- Learned disturbance gain `f16KHat1` matches `f16K1Ref` within `f16Tol`. -/
theorem f16KHat1_sub_ref_abs_lt (j : Fin 3) :
    |f16KHat1 0 j - f16K1Ref 0 j| < f16Tol := by
  rcases fin3_eq j with rfl | rfl | rfl <;>
    simp only [f16KHat1, f16K1Ref, f16Tol, Matrix.of_apply] <;> norm_num

/-- Learned control gain `f16KHat2` matches `f16K2Ref` within `f16Tol`. -/
theorem f16KHat2_sub_ref_abs_lt (j : Fin 3) :
    |f16KHat2 0 j - f16K2Ref 0 j| < f16Tol := by
  rcases fin3_eq j with rfl | rfl | rfl <;>
    simp only [f16KHat2, f16K2Ref, f16Tol, Matrix.of_apply] <;> norm_num

/-- Case 3 control probing noise equals the sum of Cases 1 and 2. -/
theorem f16ProbeU3_eq_add : f16ProbeU3 = f16ProbeU1 + f16ProbeU2 := by
  ext k i
  simp only [f16ProbeU3, f16ProbeU1, f16ProbeU2, Pi.add_apply]
  ring

/-- Case 3 disturbance probing noise equals the sum of Cases 1 and 2. -/
theorem f16ProbeV3_eq_add : f16ProbeV3 = f16ProbeV1 + f16ProbeV2 := by
  ext k i
  simp only [f16ProbeV3, f16ProbeV1, f16ProbeV2, Pi.add_apply]
  ring

/-- Uniform boundedness of Case 1–3 control and disturbance probing noises. -/
theorem f16Probe_abs_le (k : ℕ) :
    |f16ProbeU1 k 0| ≤ 2 ∧ |f16ProbeV1 k 0| ≤ 2 ∧
      |f16ProbeU2 k 0| ≤ 2 ∧ |f16ProbeV2 k 0| ≤ 2 ∧
      |f16ProbeU3 k 0| ≤ 4 ∧ |f16ProbeV3 k 0| ≤ 4 := by
  have h1 : ∀ a b : ℝ, |Real.sin a + Real.cos b ^ 2| ≤ 2 := fun a b ↦ by
    have hs : |Real.sin a| ≤ 1 := Real.abs_sin_le_one a
    have hc : |Real.cos b| ≤ 1 := Real.abs_cos_le_one b
    have hcsq : Real.cos b ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc]
    have hc0 : 0 ≤ Real.cos b ^ 2 := sq_nonneg _
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hc0]; linarith)
  have h2 : ∀ a b : ℝ, |Real.sin a + Real.cos b| ≤ 2 := fun a b ↦
    (abs_add_le _ _).trans ((add_le_add (Real.abs_sin_le_one a) (Real.abs_cos_le_one b)).trans
      (by norm_num))
  refine ⟨h1 _ _, h1 _ _, h2 _ _, h2 _ _, ?_, ?_⟩
  · rw [f16ProbeU3_eq_add, Pi.add_apply, Pi.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (h1 _ _) (h2 _ _)).trans (by norm_num))
  · rw [f16ProbeV3_eq_add, Pi.add_apply, Pi.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add (h1 _ _) (h2 _ _)).trans (by norm_num))

/-- Deterministic Case 1–3 probing-noise sequences are non-anticipative for any noise `ω`. -/
theorem f16Probe_nonAnticipative {Ω : Type*} (ω : ℕ → Ω → ℝ) :
    IsNoiseNonAnticipative ω (fun k _ ↦ f16ProbeU1 k) ∧
      IsNoiseNonAnticipative ω (fun k _ ↦ f16ProbeV1 k) ∧
      IsNoiseNonAnticipative ω (fun k _ ↦ f16ProbeU2 k) ∧
      IsNoiseNonAnticipative ω (fun k _ ↦ f16ProbeV2 k) ∧
      IsNoiseNonAnticipative ω (fun k _ ↦ f16ProbeU3 k) ∧
      IsNoiseNonAnticipative ω (fun k _ ↦ f16ProbeV3 k) :=
  ⟨isNoiseNonAnticipative_const ω _, isNoiseNonAnticipative_const ω _,
    isNoiseNonAnticipative_const ω _, isNoiseNonAnticipative_const ω _,
    isNoiseNonAnticipative_const ω _, isNoiseNonAnticipative_const ω _⟩

end ReportedQuantitiesAndProbing

/-! ### Exact Observability, Admissibility, and $H_\infty$ Feasibility (Standard Axioms) -/

section StandardAxiomFeasibility

private def f16Aug1 : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if h : j.1 < 3 then f16A1 i ⟨j.1, h⟩ else f16C1 i 0

private def f16Aug2 : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if h : j.1 < 3 then f16A2 i ⟨j.1, h⟩ else f16C2 i 0

private noncomputable def f16BRLMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i ↦ if i.1 = 3 then (3 / 4 : ℝ) ^ 2 else 44) -
    (45 : ℝ) • (f16Aug1ᵀ * f16Aug1 + f16Aug2ᵀ * f16Aug2)

private lemma f16BRLMat_isSymm : f16BRLMat.IsSymm := by
  have hd : (Matrix.diagonal (fun i : Fin 4 ↦
      if i.1 = 3 then (3 / 4 : ℝ) ^ 2 else 44)).IsSymm :=
    Matrix.isSymm_diagonal _
  have h1 : (f16Aug1ᵀ * f16Aug1).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h2 : (f16Aug2ᵀ * f16Aug2).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact hd.sub ((h1.add h2).smul (45 : ℝ))

private lemma f16BRLMat_diagDom (i : Fin 4) :
    (∑ j : Fin 4, if i = j then 0 else |f16BRLMat i j|) ≤ f16BRLMat i i := by
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, f16BRLMat, f16Aug1, f16Aug2, f16A1, f16A2, f16C1, f16C2,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three] <;>
    norm_num

/-- Exact observability of the F-16 aircraft autopilot SDLTI system (`(f16A1, f16A2; f16C)`),
derived from $C^\top C = I_3 > 0$ under standard Lean axioms. -/
theorem f16_isExactObservable : Matrix.IsExactObservable f16A1 f16A2 f16C :=
  Matrix.isExactObservable_of_posDef_transpose_mul_self f16A1 f16A2 f16C_transpose_mul_self_posDef

/-- Strict stochastic Lyapunov inequality for the open-loop F-16 autopilot system with
$P = 45 I_3$: $P - \mathcal{T}(A_1, A_2)(P) > 0$, proved under standard Lean axioms. -/
theorem f16_lyapunov_posDef :
    ((45 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      Matrix.stochLyapunovMap f16A1 f16A2 ((45 : ℝ) • 1)).PosDef := by
  have hunit : (1 - Matrix.stochLyapunovMap f16A1 f16A2 1).PosDef := by
    have hsymm : (1 - Matrix.stochLyapunovMap f16A1 f16A2 1).IsSymm :=
      Matrix.isSymm_one.sub (Matrix.isSymm_stochLyapunovMap f16A1 f16A2 Matrix.isSymm_one)
    refine posDef_of_diagDom hsymm fun i ↦ ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_three, Matrix.stochLyapunovMap_def, Matrix.sub_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        f16A1, f16A2, Matrix.of_apply] <;>
      norm_num
  have hsmul :
      (45 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.stochLyapunovMap f16A1 f16A2 1) =
        (45 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
          Matrix.stochLyapunovMap f16A1 f16A2 ((45 : ℝ) • 1) := by
    rw [smul_sub, Matrix.stochLyapunovMap_smul]
  rw [← hsmul]
  exact hunit.smul (by norm_num)

/-- Zero-control admissibility (`K₂ = 0`) of the F-16 autopilot SDLTI model under standard Lean
axioms, witnessed by the Lyapunov matrix `P = 45 • 1`. -/
theorem f16_zeroCtrl_isAdmissible : Matrix.IsAdmissibleCtrl f16A1 f16A2 f16B1 0 := by
  rw [Matrix.isAdmissibleCtrl_iff, Matrix.mul_zero, add_zero,
    Matrix.isASMS_iff_exists_posDef_lyapunov]
  exact ⟨(45 : ℝ) • 1, Matrix.PosDef.one.smul (by norm_num), f16_lyapunov_posDef⟩

/-- One-step Bounded Real dissipation inequality for `K₂ = 0` on the F-16 model with
`P = 45 • 1` and contraction factor `η = 3 / 4`. -/
theorem f16_zeroCtrl_brl_ineq (x : Fin 3 → ℝ) (v : Fin 1 → ℝ) :
    45 * ((f16A1 *ᵥ x + f16C1 *ᵥ v) ⬝ᵥ (f16A1 *ᵥ x + f16C1 *ᵥ v)) +
      45 * ((f16A2 *ᵥ x + f16C2 *ᵥ v) ⬝ᵥ (f16A2 *ᵥ x + f16C2 *ᵥ v)) +
      (f16C *ᵥ x) ⬝ᵥ (f16C *ᵥ x) ≤
        45 * (x ⬝ᵥ x) + (3 / 4 : ℝ) ^ 2 * (v ⬝ᵥ v) := by
  let z : Fin 4 → ℝ := fun i ↦
    if i.1 = 0 then x 0 else if i.1 = 1 then x 1 else if i.1 = 2 then x 2 else v 0
  have hz_pos : 0 ≤ z ⬝ᵥ (f16BRLMat *ᵥ z) :=
    quad_nonneg_of_diagDom f16BRLMat_isSymm f16BRLMat_diagDom z
  have haug1 : f16Aug1 *ᵥ z = f16A1 *ᵥ x + f16C1 *ᵥ v := by
    ext i
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp [f16Aug1, z, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  have haug2 : f16Aug2 *ᵥ z = f16A2 *ᵥ x + f16C2 *ᵥ v := by
    ext i
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp [f16Aug2, z, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  have hdiag : z ⬝ᵥ
      (Matrix.diagonal (fun i : Fin 4 ↦ if i.1 = 3 then (3 / 4 : ℝ) ^ 2 else 44) *ᵥ z) =
      44 * (x ⬝ᵥ x) + (3 / 4 : ℝ) ^ 2 * (v ⬝ᵥ v) := by
    simp [z, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  have hquad1 : z ⬝ᵥ ((f16Aug1ᵀ * f16Aug1) *ᵥ z) = (f16Aug1 *ᵥ z) ⬝ᵥ (f16Aug1 *ᵥ z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hquad2 : z ⬝ᵥ ((f16Aug2ᵀ * f16Aug2) *ᵥ z) = (f16Aug2 *ᵥ z) ⬝ᵥ (f16Aug2 *ᵥ z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hCx : (f16C *ᵥ x) ⬝ᵥ (f16C *ᵥ x) = x ⬝ᵥ x := by
    simp [f16C]
  have hexp : z ⬝ᵥ (f16BRLMat *ᵥ z) =
      44 * (x ⬝ᵥ x) + (3 / 4 : ℝ) ^ 2 * (v ⬝ᵥ v) -
        45 * ((f16A1 *ᵥ x + f16C1 *ᵥ v) ⬝ᵥ (f16A1 *ᵥ x + f16C1 *ᵥ v)) -
        45 * ((f16A2 *ᵥ x + f16C2 *ᵥ v) ⬝ᵥ (f16A2 *ᵥ x + f16C2 *ᵥ v)) := by
    dsimp only [f16BRLMat]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_add, smul_eq_mul, hdiag, hquad1, hquad2, haug1, haug2]
    ring
  linarith

private lemma hint_dot_f16 {Ω m : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype m]
    {f : Ω → m → ℝ} (hf : ∀ i, MemLp (fun a ↦ f a i) 2 μ) :
    Integrable (fun a ↦ f a ⬝ᵥ f a) μ := by
  simp only [dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_mul (hf i)

/-- Strict disturbance attenuation `Matrix.PerturbationNormLt f16A1 f16A2 f16B1 f16C1 f16C2
f16C 0 f16Gamma` ($\|\mathcal{L}_0\| \le 3/4 < 1 = \gamma$) for the F-16 autopilot model under
pure standard Lean axioms. -/
theorem f16_zeroCtrl_perturbationNormLt :
    Matrix.PerturbationNormLt f16A1 f16A2 f16B1 f16C1 f16C2 f16C 0 f16Gamma := by
  rw [Matrix.perturbationNormLt_def]
  refine ⟨3 / 4, ⟨by norm_num, by norm_num [f16Gamma]⟩, ?_⟩
  intro Ω _ μ ω hω v hv
  have hprob := hω.1
  let x := Matrix.closedLoopDistTraj f16A1 f16A2 f16B1 f16C1 f16C2 ω 0 0 v
  have hx_eq : x = Matrix.stochStateTrajectory f16A1 f16A2 f16B1 f16C1 f16C2 ω 0 0 v := by
    funext k a
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [x, Matrix.closedLoopDistTraj_succ, Matrix.stochStateTrajectory_succ,
        Matrix.mul_zero, add_zero, Pi.zero_apply, Matrix.mulVec_zero, ih]
  have hx_lp : ∀ k i, MemLp (fun a ↦ x k a i) 2 μ :=
    Matrix.memLp_closedLoopDistTraj f16A1 f16A2 f16B1 f16C1 f16C2 hω 0 0 hv.1 hv.2.1
  have hint_lin : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 3) (Fin 1) ℝ) (k : ℕ),
      Integrable (fun a ↦ 45 * ((A *ᵥ x k a + C *ᵥ v k a) ⬝ᵥ (A *ᵥ x k a + C *ᵥ v k a))) μ :=
    fun A C k ↦ by
      refine (hint_dot_f16 fun i ↦ ?_).const_mul 45
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one]
      exact (((hx_lp k 0).const_mul _).add ((hx_lp k 1).const_mul _)).add
        ((hx_lp k 2).const_mul _) |>.add ((hv.2.1 k 0).const_mul _)
  have hstep : ∀ k : ℕ,
      (∫ a, x k a ⬝ᵥ x k a ∂μ) ≤
        45 * (∫ a, x k a ⬝ᵥ x k a ∂μ) - 45 * (∫ a, x (k + 1) a ⬝ᵥ x (k + 1) a ∂μ) +
          (3 / 4 : ℝ) ^ 2 * (∫ a, v k a ⬝ᵥ v k a ∂μ) := fun k ↦ by
    have hsucc := Matrix.integral_dotProduct_mulVec_stochStateTrajectory_succ
      f16A1 f16A2 f16B1 f16C1 f16C2 hω 0 (u := 0) (v := v)
      (isNoiseNonAnticipative_const ω 0) hv.1 (fun _ _ ↦ MemLp.zero) hv.2.1 ((45 : ℝ) • 1) k
    rw [← hx_eq] at hsucc
    have h45_succ : 45 * (∫ a, x (k + 1) a ⬝ᵥ x (k + 1) a ∂μ) =
        ∫ a, 45 * ((f16A1 *ᵥ x k a + f16C1 *ᵥ v k a) ⬝ᵥ
            (f16A1 *ᵥ x k a + f16C1 *ᵥ v k a)) +
          45 * ((f16A2 *ᵥ x k a + f16C2 *ᵥ v k a) ⬝ᵥ
            (f16A2 *ᵥ x k a + f16C2 *ᵥ v k a)) ∂μ := by
      have hL : (∫ a, x (k + 1) a ⬝ᵥ (((45 : ℝ) • 1) *ᵥ x (k + 1) a) ∂μ) =
          45 * (∫ a, x (k + 1) a ⬝ᵥ x (k + 1) a ∂μ) := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          integral_const_mul]
      rw [← hL, hsucc]
      refine integral_congr_ae (ae_of_all μ fun a ↦ ?_)
      simp only [Pi.zero_apply, Matrix.mulVec_zero, add_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hi_12 : Integrable (fun a ↦
        45 * ((f16A1 *ᵥ x k a + f16C1 *ᵥ v k a) ⬝ᵥ (f16A1 *ᵥ x k a + f16C1 *ᵥ v k a)) +
        45 * ((f16A2 *ᵥ x k a + f16C2 *ᵥ v k a) ⬝ᵥ (f16A2 *ᵥ x k a + f16C2 *ᵥ v k a))) μ :=
      (hint_lin f16A1 f16C1 k).add (hint_lin f16A2 f16C2 k)
    have hi_cx : Integrable (fun a ↦ (f16C *ᵥ x k a) ⬝ᵥ (f16C *ᵥ x k a)) μ := by
      simpa [f16C] using hint_dot_f16 (hx_lp k)
    have hi_lhs : Integrable (fun a ↦
        (45 * ((f16A1 *ᵥ x k a + f16C1 *ᵥ v k a) ⬝ᵥ (f16A1 *ᵥ x k a + f16C1 *ᵥ v k a)) +
          45 * ((f16A2 *ᵥ x k a + f16C2 *ᵥ v k a) ⬝ᵥ (f16A2 *ᵥ x k a + f16C2 *ᵥ v k a))) +
          (f16C *ᵥ x k a) ⬝ᵥ (f16C *ᵥ x k a)) μ :=
      hi_12.add hi_cx
    have hi_rhs : Integrable (fun a ↦
        45 * (x k a ⬝ᵥ x k a) + (3 / 4 : ℝ) ^ 2 * (v k a ⬝ᵥ v k a)) μ :=
      ((hint_dot_f16 (hx_lp k)).const_mul 45).add
        ((hint_dot_f16 (hv.2.1 k)).const_mul ((3 / 4 : ℝ) ^ 2))
    have hmono := integral_mono hi_lhs hi_rhs fun a ↦ f16_zeroCtrl_brl_ineq (x k a) (v k a)
    have hcx_int : (∫ a, (f16C *ᵥ x k a) ⬝ᵥ (f16C *ᵥ x k a) ∂μ) = ∫ a, x k a ⬝ᵥ x k a ∂μ := by
      simp [f16C]
    rw [integral_add hi_12 hi_cx, ← h45_succ, hcx_int,
      integral_add ((hint_dot_f16 (hx_lp k)).const_mul 45)
        ((hint_dot_f16 (hv.2.1 k)).const_mul ((3 / 4 : ℝ) ^ 2)),
      integral_const_mul, integral_const_mul] at hmono
    linarith
  have hpartial : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ∫ a, x k a ⬝ᵥ x k a ∂μ) ≤ (3 / 4 : ℝ) ^ 2 * l2ProcessNormSq μ v := by
    intro N
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have htel : ∑ k ∈ Finset.range N,
        (45 * (∫ a, x k a ⬝ᵥ x k a ∂μ) - 45 * (∫ a, x (k + 1) a ⬝ᵥ x (k + 1) a ∂μ)) =
        45 * (∫ a, x 0 a ⬝ᵥ x 0 a ∂μ) - 45 * (∫ a, x N a ⬝ᵥ x N a ∂μ) :=
      Finset.sum_range_sub' (fun k ↦ 45 * (∫ a, x k a ⬝ᵥ x k a ∂μ)) N
    have hx0_zero : ∫ a, x 0 a ⬝ᵥ x 0 a ∂μ = 0 := by
      have h0 : x 0 = fun _ ↦ 0 := Matrix.closedLoopDistTraj_zero _ _ _ _ _ _ _ _ _
      simp [h0]
    have hxN_nn : 0 ≤ ∫ a, x N a ⬝ᵥ x N a ∂μ :=
      integral_nonneg fun a ↦ dotProduct_self_nonneg_f16 (x N a)
    have hv_sum : ∑ k ∈ Finset.range N, ∫ a, v k a ⬝ᵥ v k a ∂μ ≤ l2ProcessNormSq μ v := by
      rw [ProbabilityTheory.l2ProcessNormSq_def]
      exact hv.2.2.sum_le_tsum (Finset.range N) fun k _ ↦
        integral_nonneg fun a ↦ dotProduct_self_nonneg_f16 (v k a)
    have hv_mul : (3 / 4 : ℝ) ^ 2 * (∑ k ∈ Finset.range N, ∫ a, v k a ⬝ᵥ v k a ∂μ) ≤
        (3 / 4 : ℝ) ^ 2 * l2ProcessNormSq μ v :=
      mul_le_mul_of_nonneg_left hv_sum (by positivity)
    linarith
  exact Matrix.perturbationOutEnergySq_le_ofReal_of_sum_range_le hω hv
    (mul_nonneg (sq_nonneg _) (l2ProcessNormSq_nonneg μ v))
    (fun N ↦ by
      dsimp only
      simp_rw [f16C, Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero, add_zero]
      exact hpartial N)

/-- **Joint intended-domain non-vacuity of the F-16 autopilot model** under pure standard Lean
axioms: the multiplicative-noise model is non-degenerate (`f16A2 ≠ 0`, `f16B1 ≠ 0`, `f16C1 ≠ 0`,
`f16C2 ≠ 0`), satisfies $D^\top D = I_1$, $C^\top C > 0$, `0 < f16Gamma`, exact observability,
and $H_\infty$-feasible admissible control (`K₂ = 0`). -/
theorem f16_feasible_and_observable :
    0 < f16Gamma ∧
      f16Dᵀ * f16D = 1 ∧
      (f16Cᵀ * f16C).PosDef ∧
      f16A2 ≠ 0 ∧
      f16B1 ≠ 0 ∧
      f16C1 ≠ 0 ∧
      f16C2 ≠ 0 ∧
      Matrix.IsExactObservable f16A1 f16A2 f16C ∧
      (∃ K₂ : Matrix (Fin 1) (Fin 3) ℝ,
        Matrix.IsAdmissibleCtrl f16A1 f16A2 f16B1 K₂ ∧
          Matrix.PerturbationNormLt f16A1 f16A2 f16B1 f16C1 f16C2 f16C K₂ f16Gamma) :=
  ⟨f16Gamma_pos, f16D_transpose_mul_self, f16C_transpose_mul_self_posDef,
    f16A2_ne_zero, f16B1_ne_zero, f16C1_ne_zero, f16C2_ne_zero,
    f16_isExactObservable, ⟨0, f16_zeroCtrl_isAdmissible, f16_zeroCtrl_perturbationNormLt⟩⟩

end StandardAxiomFeasibility

/-! ### Stabilizing Coupled GARE Existence and Problem 1 Solution (Standard Axioms) -/

section Problem1FixedPoint

private def f16X0Vec : Fin 18 → ℤ :=
  ![-1638117121, -1349075875, 649215, -1728470045, -555773, -101362861,
    1703717605, 1414604379, -673621, 1795505933, 574414, 101366492,
    15649423, 13751093, 12165, 9403944, 10425079, -6621421]

private noncomputable def f16X0 : Fin 18 → ℝ := fun k ↦ (f16X0Vec k : ℝ) / 100000000

private def f16XLinVec : Fin 18 → ℤ :=
  ![-16381171, -13490759, 6492, -17284700, -5558, -1013629,
    17037176, 14146044, -6736, 17955059, 5744, 1013665,
    156494, 137511, 122, 94039, 104251, -66214]

private noncomputable def f16XLin : Fin 18 → ℝ := fun k ↦ (f16XLinVec k : ℝ) / 1000000

private noncomputable def f16Acl10 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 907836 else if j.1 = 1 then 82753 else -399) / 1000000
    else if i.1 = 1 then (if j.1 = 0 then 73292 else if j.1 = 1 then 900262 else -73) / 1000000
    else (if j.1 = 0 then 81565 else if j.1 = 1 then 90421 else 75224) / 1000000

private noncomputable def f16Acl20 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 7444 else if j.1 = 1 then 2815 else 100) / 1000000
    else if i.1 = 1 then (if j.1 = 0 then 4158 else if j.1 = 1 then 91751 else 7200) / 1000000
    else (if j.1 = 0 then 0 else if j.1 = 1 then 0 else 50500) / 1000000

private def f16M0Entry (i j : ℕ) : ℤ :=
  if i = 0 then
    if j = 0 then -229 else if j = 1 then -260 else if j = 2 then -63 else if j = 3 then -102
    else if j = 4 then -44 else if j = 5 then -5 else if j = 7 then 1 else if j = 8 then -3
    else if j = 10 then -2 else if j = 14 then 1 else if j = 15 then -3 else if j = 16 then -2
    else 0
  else if i = 1 then
    if j = 0 then -147 else if j = 1 then -332 else if j = 2 then -57 else if j = 3 then -126
    else if j = 4 then -53 else if j = 5 then -5 else if j = 7 then 1 else if j = 8 then -2
    else if j = 10 then -2 else if j = 14 then 1 else if j = 15 then -3 else if j = 16 then -2
    else 0
  else if i = 2 then if j = 2 then -21 else 0
  else if i = 3 then
    if j = 0 then -130 else if j = 1 then -284 else if j = 2 then -52 else if j = 3 then -218
    else if j = 4 then -65 else if j = 5 then -6 else if j = 7 then 1 else if j = 8 then -2
    else if j = 10 then -2 else if j = 14 then 1 else if j = 15 then -2 else if j = 16 then -3
    else 0
  else if i = 4 then if j = 4 then -22 else 0
  else if i = 5 then if j = 5 then -20 else 0
  else if i = 6 then
    if j = 0 then 17 else if j = 1 then 26 else if j = 2 then 6 else if j = 3 then 10
    else if j = 4 then 4 else if j = 6 then -229 else if j = 7 then -260 else if j = 8 then -63
    else if j = 9 then -102 else if j = 10 then -44 else if j = 11 then -5 else if j = 12 then 112
    else if j = 13 then 72 else if j = 14 then 17 else 0
  else if i = 7 then
    if j = 0 then 17 else if j = 1 then 27 else if j = 2 then 6 else if j = 3 then 11
    else if j = 4 then 4 else if j = 6 then -147 else if j = 7 then -332 else if j = 8 then -57
    else if j = 9 then -126 else if j = 10 then -53 else if j = 11 then -5 else if j = 12 then 96
    else if j = 13 then 90 else if j = 14 then 17 else 0
  else if i = 8 then if j = 8 then -21 else if j = 14 then 4 else 0
  else if i = 9 then
    if j = 0 then 17 else if j = 1 then 28 else if j = 2 then 6 else if j = 3 then 11
    else if j = 4 then 5 else if j = 6 then -130 else if j = 7 then -284 else if j = 8 then -51
    else if j = 9 then -218 else if j = 10 then -65 else if j = 11 then -6 else if j = 12 then 83
    else if j = 13 then 109 else if j = 14 then 18 else 0
  else if i = 10 then if j = 10 then -22 else if j = 14 then 3 else 0
  else if i = 11 then if j = 11 then -20 else 0
  else if i = 12 then
    if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 1 else if j = 3 then 1
    else if j = 12 then 20 else 0
  else if i = 13 then
    if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 1 else if j = 3 then 1
    else if j = 4 then 1 else if j = 13 then 20 else 0
  else if i = 14 then if j = 14 then 20 else 0
  else if i = 15 then
    if j = 6 then -1 else if j = 7 then -2 else if j = 8 then 9 else if j = 9 then -1
    else if j = 11 then 1 else if j = 12 then 1 else if j = 13 then 1 else if j = 14 then -2
    else if j = 15 then 11 else 0
  else if i = 16 then
    if j = 6 then -1 else if j = 7 then -2 else if j = 8 then 1 else if j = 9 then -1
    else if j = 10 then 9 else if j = 11 then 1 else if j = 12 then 1 else if j = 13 then 1
    else if j = 14 then -1 else if j = 16 then 11 else 0
  else if j = 11 then 1 else if j = 17 then 11 else 0

private noncomputable def f16M0 : Matrix (Fin 18) (Fin 18) ℝ :=
  Matrix.of fun i j ↦ (f16M0Entry i.1 j.1 : ℝ) / 20

private def f16J0Entry (i j : ℕ) : ℤ :=
  if i = 0 then
    if j = 0 then -1758 else if j = 1 then 1331 else if j = 2 then 1481 else if j = 3 then 54
    else if j = 4 then 120 else if j = 5 then 67 else if j = 15 then -147 else 0
  else if i = 1 then
    if j = 0 then 751 else if j = 1 then -1759 else if j = 2 then 888 else if j = 3 then 664
    else if j = 4 then 801 else if j = 5 then 74 else if j = 15 then -72 else if j = 16 then -73
    else 0
  else if i = 2 then
    if j = 0 then -4 else if j = 2 then -9314 else if j = 4 then 57 else if j = 5 then 61
    else if j = 17 then -73 else 0
  else if i = 3 then
    if j = 0 then 69 else if j = 1 then 1495 else if j = 2 then 150 else if j = 3 then -1811
    else if j = 4 then 1628 else if j = 5 then 82 else if j = 16 then -143 else 0
  else if i = 4 then
    if j = 1 then -3 else if j = 2 then 63 else if j = 3 then 6 else if j = 4 then -9277
    else if j = 5 then 68 else if j = 17 then -72 else 0
  else if i = 5 then
    if j = 3 then 1 else if j = 4 then 7 else if j = 5 then -9918 else 0
  else if i = 6 then
    if j = 6 then -1758 else if j = 7 then 1331 else if j = 8 then 1481 else if j = 9 then 54
    else if j = 10 then 120 else if j = 11 then 67 else if j = 12 then 3258 else 0
  else if i = 7 then
    if j = 6 then 751 else if j = 7 then -1759 else if j = 8 then 888 else if j = 9 then 664
    else if j = 10 then 801 else if j = 11 then 74 else if j = 12 then 1440
    else if j = 13 then 1629 else 0
  else if i = 8 then
    if j = 6 then -4 else if j = 8 then -9314 else if j = 10 then 57 else if j = 11 then 61
    else if j = 12 then 1 else if j = 14 then 1629 else 0
  else if i = 9 then
    if j = 6 then 69 else if j = 7 then 1495 else if j = 8 then 150 else if j = 9 then -1811
    else if j = 10 then 1628 else if j = 11 then 82 else if j = 13 then 2880 else 0
  else if i = 10 then
    if j = 7 then -3 else if j = 8 then 63 else if j = 9 then 6 else if j = 10 then -9277
    else if j = 11 then 68 else if j = 13 then 1 else if j = 14 then 1440 else 0
  else if i = 11 then
    if j = 9 then 1 else if j = 10 then 7 else if j = 11 then -9918 else if j = 14 then 3 else 0
  else if i = 12 then
    if j = 0 then 87 else if j = 1 then 11 else if j = 2 then 8 else if j = 12 then 9984
    else if j = 15 then 16 else 0
  else if i = 13 then
    if j = 0 then 8 else if j = 1 then 87 else if j = 2 then 9 else if j = 3 then 4
    else if j = 13 then 9984 else if j = 16 then 16 else 0
  else if i = 14 then
    if j = 2 then 8 else if j = 14 then 9984 else if j = 17 then 16 else 0
  else if i = 15 then
    if j = 6 then -14 else if j = 7 then -88 else if j = 8 then 7873 else if j = 9 then -7
    else if j = 10 then 628 else if j = 11 then 707 else if j = 12 then -17
    else if j = 15 then 17646 else 0
  else if i = 16 then
    if j = 6 then -1 else if j = 7 then -22 else if j = 8 then 716 else if j = 9 then -86
    else if j = 10 then 7800 else if j = 11 then 784 else if j = 13 then -17
    else if j = 16 then 17646 else 0
  else if j = 8 then -5 else if j = 10 then -8 else if j = 11 then 652
  else if j = 14 then -17 else if j = 17 then 17646 else 0

private noncomputable def f16J0 : Matrix (Fin 18) (Fin 18) ℝ :=
  Matrix.of fun i j ↦ (f16J0Entry i.1 j.1 : ℝ) / 10000

private def f16A1Z (i j : Fin 3) : ℤ :=
  if i.1 = 0 then (if j.1 = 0 then 906488000 else if j.1 = 1 then 81601200 else -500000)
  else if i.1 = 1 then (if j.1 = 0 then 74134900 else if j.1 = 1 then 901210000 else -708383)
  else (if j.1 = 0 then 0 else if j.1 = 1 then 0 else 132655000)

private def f16B1Z (i : Fin 3) (_ : Fin 1) : ℤ :=
  if i.1 = 0 then -1508080 else if i.1 = 1 then -9600000 else 867345000

private def f16C1Z (i : Fin 3) (_ : Fin 1) : ℤ :=
  if i.1 = 0 then 9518920 else if i.1 = 1 then 383730 else 0

private def f16A2Z (i j : Fin 3) : ℤ :=
  if i.1 = 0 then (if j.1 = 0 then 7200000 else if j.1 = 1 then 2600000 else 100000)
  else if i.1 = 1 then (if j.1 = 0 then 4100000 else if j.1 = 1 then 91700000 else 7200000)
  else (if j.1 = 0 then 0 else if j.1 = 1 then 0 else 50500000)

private def f16C2Z (i : Fin 3) (_ : Fin 1) : ℤ :=
  if i.1 = 0 then 1560000 else if i.1 = 1 then 370000 else 0

private def f16Acl10Z (i j : Fin 3) : ℤ :=
  if i.1 = 0 then (if j.1 = 0 then 907836 else if j.1 = 1 then 82753 else -399)
  else if i.1 = 1 then (if j.1 = 0 then 73292 else if j.1 = 1 then 900262 else -73)
  else (if j.1 = 0 then 81565 else if j.1 = 1 then 90421 else 75224)

private def f16Acl20Z (i j : Fin 3) : ℤ :=
  if i.1 = 0 then (if j.1 = 0 then 7444 else if j.1 = 1 then 2815 else 100)
  else if i.1 = 1 then (if j.1 = 0 then 4158 else if j.1 = 1 then 91751 else 7200)
  else (if j.1 = 0 then 0 else if j.1 = 1 then 0 else 50500)

private def symm3Z (v0 v1 v2 v3 v4 v5 : ℤ) (i j : Fin 3) : ℤ :=
  if i.1 = 0 then (if j.1 = 0 then v0 else if j.1 = 1 then v1 else v2)
  else if i.1 = 1 then (if j.1 = 0 then v1 else if j.1 = 1 then v3 else v4)
  else (if j.1 = 0 then v2 else if j.1 = 1 then v4 else v5)

private def row3Z (w0 w1 w2 : ℤ) (_ : Fin 1) (j : Fin 3) : ℤ :=
  if j.1 = 0 then w0 else if j.1 = 1 then w1 else w2

private def mmZ {m p n : ℕ} (A : Fin m → Fin p → ℤ) (B : Fin p → Fin n → ℤ)
    (i : Fin m) (j : Fin n) : ℤ :=
  ∑ k : Fin p, A i k * B k j

private def trZ {m n : ℕ} (A : Fin m → Fin n → ℤ) (i : Fin n) (j : Fin m) : ℤ := A j i

private def pack18Z (R₁ R₂ : Fin 3 → Fin 3 → ℤ) (RK₁ RK₂ : Fin 1 → Fin 3 → ℤ)
    (k : Fin 18) : ℤ :=
  if k.1 = 0 then R₁ 0 0 else if k.1 = 1 then R₁ 0 1 else if k.1 = 2 then R₁ 0 2
  else if k.1 = 3 then R₁ 1 1 else if k.1 = 4 then R₁ 1 2 else if k.1 = 5 then R₁ 2 2
  else if k.1 = 6 then R₂ 0 0 else if k.1 = 7 then R₂ 0 1 else if k.1 = 8 then R₂ 0 2
  else if k.1 = 9 then R₂ 1 1 else if k.1 = 10 then R₂ 1 2 else if k.1 = 11 then R₂ 2 2
  else if k.1 = 12 then RK₁ 0 0 else if k.1 = 13 then RK₁ 0 1 else if k.1 = 14 then RK₁ 0 2
  else if k.1 = 15 then RK₂ 0 0 else if k.1 = 16 then RK₂ 0 1 else RK₂ 0 2

private lemma f16A1_eq_Z (i j : Fin 3) : f16A1 i j = (f16A1Z i j : ℝ) / 10 ^ 9 := by
  fin_cases i <;> fin_cases j <;> norm_num [f16A1, f16A1Z]

private lemma f16B1_eq_Z (i : Fin 3) (j : Fin 1) : f16B1 i j = (f16B1Z i j : ℝ) / 10 ^ 9 := by
  fin_cases i <;> fin_cases j <;> norm_num [f16B1, f16B1Z]

private lemma f16C1_eq_Z (i : Fin 3) (j : Fin 1) : f16C1 i j = (f16C1Z i j : ℝ) / 10 ^ 9 := by
  fin_cases i <;> fin_cases j <;> norm_num [f16C1, f16C1Z]

private lemma f16A2_eq_Z (i j : Fin 3) : f16A2 i j = (f16A2Z i j : ℝ) / 10 ^ 9 := by
  fin_cases i <;> fin_cases j <;> norm_num [f16A2, f16A2Z]

private lemma f16C2_eq_Z (i : Fin 3) (j : Fin 1) : f16C2 i j = (f16C2Z i j : ℝ) / 10 ^ 9 := by
  fin_cases i <;> fin_cases j <;> norm_num [f16C2, f16C2Z]

private lemma f16Acl10_eq_Z (i j : Fin 3) : f16Acl10 i j = (f16Acl10Z i j : ℝ) / 10 ^ 6 := by
  fin_cases i <;> fin_cases j <;> norm_num [f16Acl10, f16Acl10Z]

private lemma f16Acl20_eq_Z (i j : Fin 3) : f16Acl20 i j = (f16Acl20Z i j : ℝ) / 10 ^ 6 := by
  fin_cases i <;> fin_cases j <;> norm_num [f16Acl20, f16Acl20Z]

private lemma f16_mm_scale {m p n : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin n) ℝ} {AZ : Fin m → Fin p → ℤ} {BZ : Fin p → Fin n → ℤ}
    {sA sB : ℝ} (hA : ∀ i k, A i k = (AZ i k : ℝ) / sA)
    (hB : ∀ k j, B k j = (BZ k j : ℝ) / sB) (i : Fin m) (j : Fin n) :
    (A * B) i j = (mmZ AZ BZ i j : ℝ) / (sA * sB) := by
  rw [Matrix.mul_apply, mmZ, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hA i k, hB k j, Int.cast_mul]; ring

private lemma f16_mm3_scale {m p q n : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} {C : Matrix (Fin q) (Fin n) ℝ}
    {AZ : Fin m → Fin p → ℤ} {BZ : Fin p → Fin q → ℤ} {CZ : Fin q → Fin n → ℤ}
    {sA sB sC : ℝ} (hA : ∀ i k, A i k = (AZ i k : ℝ) / sA)
    (hB : ∀ k l, B k l = (BZ k l : ℝ) / sB) (hC : ∀ l j, C l j = (CZ l j : ℝ) / sC)
    (i : Fin m) (j : Fin n) :
    (A * B * C) i j = (mmZ (mmZ AZ BZ) CZ i j : ℝ) / (sA * sB * sC) :=
  f16_mm_scale (f16_mm_scale hA hB) hC i j

private lemma pack18_eq_pack18Z_div {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ}
    {RK₁ RK₂ : Matrix (Fin 1) (Fin 3) ℝ} {R₁Z R₂Z : Fin 3 → Fin 3 → ℤ}
    {RK₁Z RK₂Z : Fin 1 → Fin 3 → ℤ} {s : ℝ}
    (h1 : ∀ a b, R₁ a b = (R₁Z a b : ℝ) / s) (h2 : ∀ a b, R₂ a b = (R₂Z a b : ℝ) / s)
    (hk1 : ∀ a b, RK₁ a b = (RK₁Z a b : ℝ) / s) (hk2 : ∀ a b, RK₂ a b = (RK₂Z a b : ℝ) / s)
    (k : Fin 18) : pack18 R₁ R₂ RK₁ RK₂ k = (pack18Z R₁Z R₂Z RK₁Z RK₂Z k : ℝ) / s := by
  fin_cases k <;> simp only [pack18_apply, pack18Z] <;>
    first | exact h1 _ _ | exact h2 _ _ | exact hk1 _ _ | exact hk2 _ _

private lemma f16_hM0_bd (i : Fin 18) : ∑ j : Fin 18, |f16M0 i j| ≤ 52 := by
  have hz : (∑ j : Fin 18, |(f16M0Entry i.1 j.1 : ℤ)| : ℤ) ≤ 1040 := by
    fin_cases i <;> decide
  have hcast : ∑ j : Fin 18, |f16M0 i j| =
      ((∑ j : Fin 18, |(f16M0Entry i.1 j.1 : ℤ)| : ℤ) : ℝ) / 20 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f16M0, abs_div, Int.cast_abs]
  rw [hcast]
  have hle : ((∑ j : Fin 18, |(f16M0Entry i.1 j.1 : ℤ)| : ℤ) : ℝ) ≤ (1040 : ℝ) := by
    exact_mod_cast hz
  linarith

private lemma f16_hleft (i : Fin 18) : ∑ j : Fin 18, |(1 - f16M0 * f16J0) i j| ≤ 3 / 10 := by
  have hz : (∑ j : Fin 18,
      |(if i = j then (200000 : ℤ) else 0) -
        ∑ k : Fin 18, f16M0Entry i.1 k.1 * f16J0Entry k.1 j.1| : ℤ) ≤ 60000 := by
    fin_cases i <;> decide
  have hcast : ∑ j : Fin 18, |(1 - f16M0 * f16J0) i j| =
      ((∑ j : Fin 18, |(if i = j then (200000 : ℤ) else 0) -
        ∑ k : Fin 18, f16M0Entry i.1 k.1 * f16J0Entry k.1 j.1| : ℤ) : ℝ) / 200000 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, f16M0, f16J0,
      Matrix.of_apply, Int.cast_abs, Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_zero,
      Int.cast_sum, Int.cast_mul]
    have hdiv : (∑ k : Fin 18, (f16M0Entry i.1 k.1 : ℝ) / 20 *
          ((f16J0Entry k.1 j.1 : ℝ) / 10000)) =
        (∑ k : Fin 18, (f16M0Entry i.1 k.1 : ℝ) * (f16J0Entry k.1 j.1 : ℝ)) / 200000 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiv]
    split_ifs
    · rw [show (1 : ℝ) - _ / 200000 = (200000 - _) / 200000 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 200000)]
    · rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 200000)]
  rw [hcast]
  have hle : ((∑ j : Fin 18, |(if i = j then (200000 : ℤ) else 0) -
      ∑ k : Fin 18, f16M0Entry i.1 k.1 * f16J0Entry k.1 j.1| : ℤ) : ℝ) ≤ (60000 : ℝ) := by
    exact_mod_cast hz
  linarith

private lemma f16_hright (i : Fin 18) : ∑ j : Fin 18, |(1 - f16J0 * f16M0) i j| ≤ 2 / 5 := by
  have hz : (∑ j : Fin 18,
      |(if i = j then (200000 : ℤ) else 0) -
        ∑ k : Fin 18, f16J0Entry i.1 k.1 * f16M0Entry k.1 j.1| : ℤ) ≤ 80000 := by
    fin_cases i <;> decide
  have hcast : ∑ j : Fin 18, |(1 - f16J0 * f16M0) i j| =
      ((∑ j : Fin 18, |(if i = j then (200000 : ℤ) else 0) -
        ∑ k : Fin 18, f16J0Entry i.1 k.1 * f16M0Entry k.1 j.1| : ℤ) : ℝ) / 200000 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, f16M0, f16J0,
      Matrix.of_apply, Int.cast_abs, Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_zero,
      Int.cast_sum, Int.cast_mul]
    have hdiv : (∑ k : Fin 18, (f16J0Entry i.1 k.1 : ℝ) / 10000 *
          ((f16M0Entry k.1 j.1 : ℝ) / 20)) =
        (∑ k : Fin 18, (f16J0Entry i.1 k.1 : ℝ) * (f16M0Entry k.1 j.1 : ℝ)) / 200000 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiv]
    split_ifs
    · rw [show (1 : ℝ) - _ / 200000 = (200000 - _) / 200000 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 200000)]
    · rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 200000)]
  rw [hcast]
  have hle : ((∑ j : Fin 18, |(if i = j then (200000 : ℤ) else 0) -
      ∑ k : Fin 18, f16J0Entry i.1 k.1 * f16M0Entry k.1 j.1| : ℤ) : ℝ) ≤ (80000 : ℝ) := by
    exact_mod_cast hz
  linarith

private def f16DiffZ (j i : Fin 18) : ℤ :=
  let P10 := symm3Z (f16XLinVec 0) (f16XLinVec 1) (f16XLinVec 2)
    (f16XLinVec 3) (f16XLinVec 4) (f16XLinVec 5)
  let P20 := symm3Z (f16XLinVec 6) (f16XLinVec 7) (f16XLinVec 8)
    (f16XLinVec 9) (f16XLinVec 10) (f16XLinVec 11)
  let K10 := row3Z (f16XLinVec 12) (f16XLinVec 13) (f16XLinVec 14)
  let K20 := row3Z (f16XLinVec 15) (f16XLinVec 16) (f16XLinVec 17)
  let e : Fin 18 → ℤ := fun k ↦ if k = j then 1 else 0
  let dP1 := symm3Z (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)
  let dP2 := symm3Z (e 6) (e 7) (e 8) (e 9) (e 10) (e 11)
  let dK1 := row3Z (e 12) (e 13) (e 14)
  let dK2 := row3Z (e 15) (e 16) (e 17)
  let dAcl1 := fun a b ↦ mmZ f16B1Z dK2 a b + mmZ f16C1Z dK1 a b
  let dAcl2 := fun a b ↦ mmZ f16C2Z dK1 a b
  let R1 := fun a b ↦
    10 ^ 3 * (mmZ (mmZ (trZ dAcl1) P10) f16Acl10Z a b +
        mmZ (mmZ (trZ f16Acl10Z) P10) dAcl1 a b +
        mmZ (mmZ (trZ dAcl2) P10) f16Acl20Z a b +
        mmZ (mmZ (trZ f16Acl20Z) P10) dAcl2 a b) +
      10 ^ 12 * (mmZ (mmZ (trZ f16Acl10Z) dP1) f16Acl10Z a b +
        mmZ (mmZ (trZ f16Acl20Z) dP1) f16Acl20Z a b) -
      10 ^ 18 * ((mmZ (trZ dK2) K20 a b + mmZ (trZ K20) dK2 a b) -
        (mmZ (trZ dK1) K10 a b + mmZ (trZ K10) dK1 a b)) - 10 ^ 24 * dP1 a b
  let R2 := fun a b ↦
    10 ^ 3 * (mmZ (mmZ (trZ dAcl1) P20) f16Acl10Z a b +
        mmZ (mmZ (trZ f16Acl10Z) P20) dAcl1 a b +
        mmZ (mmZ (trZ dAcl2) P20) f16Acl20Z a b +
        mmZ (mmZ (trZ f16Acl20Z) P20) dAcl2 a b) +
      10 ^ 12 * (mmZ (mmZ (trZ f16Acl10Z) dP2) f16Acl10Z a b +
        mmZ (mmZ (trZ f16Acl20Z) dP2) f16Acl20Z a b) +
      10 ^ 18 * (mmZ (trZ dK2) K20 a b + mmZ (trZ K20) dK2 a b) - 10 ^ 24 * dP2 a b
  let RK1 := fun a b ↦
    (mmZ (mmZ (trZ f16C1Z) dP1) f16C1Z a 0 + mmZ (mmZ (trZ f16C2Z) dP1) f16C2Z a 0) * K10 0 b +
      (10 ^ 24 + mmZ (mmZ (trZ f16C1Z) P10) f16C1Z a 0 +
        mmZ (mmZ (trZ f16C2Z) P10) f16C2Z a 0) * dK1 0 b +
      mmZ (mmZ (trZ f16C1Z) dP1) f16B1Z a 0 * K20 0 b +
      mmZ (mmZ (trZ f16C1Z) P10) f16B1Z a 0 * dK2 0 b +
      10 ^ 6 * (mmZ (mmZ (trZ f16C1Z) dP1) f16A1Z a b +
        mmZ (mmZ (trZ f16C2Z) dP1) f16A2Z a b)
  let RK2 := fun a b ↦
    mmZ (mmZ (trZ f16B1Z) dP2) f16C1Z a 0 * K10 0 b +
      mmZ (mmZ (trZ f16B1Z) P20) f16C1Z a 0 * dK1 0 b +
      mmZ (mmZ (trZ f16B1Z) dP2) f16B1Z a 0 * K20 0 b +
      (10 ^ 24 + mmZ (mmZ (trZ f16B1Z) P20) f16B1Z a 0) * dK2 0 b +
      10 ^ 6 * mmZ (mmZ (trZ f16B1Z) dP2) f16A1Z a b
  pack18Z R1 R2 RK1 RK2 i

private lemma f16_diff_eq_Z (i j : Fin 18) :
    coupledGAREDiff18 f16A1 f16A2 f16B1 f16C1 f16C2 f16Acl10 f16Acl20 f16XLin
        (Pi.single j (1 : ℝ)) i = (f16DiffZ j i : ℝ) / 10 ^ 24 := by
  set dx : Fin 18 → ℝ := (Pi.single j (1 : ℝ) : Fin 18 → ℝ)
  set e : Fin 18 → ℤ := fun k ↦ if k = j then 1 else 0
  have he : ∀ k : Fin 18, dx k = (e k : ℝ) := fun k ↦ by
    by_cases hkj : k = j <;> simp [dx, e, hkj]
  set P10Z := symm3Z (f16XLinVec 0) (f16XLinVec 1) (f16XLinVec 2)
    (f16XLinVec 3) (f16XLinVec 4) (f16XLinVec 5)
  set P20Z := symm3Z (f16XLinVec 6) (f16XLinVec 7) (f16XLinVec 8)
    (f16XLinVec 9) (f16XLinVec 10) (f16XLinVec 11)
  set K10Z := row3Z (f16XLinVec 12) (f16XLinVec 13) (f16XLinVec 14)
  set K20Z := row3Z (f16XLinVec 15) (f16XLinVec 16) (f16XLinVec 17)
  set dP1Z := symm3Z (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)
  set dP2Z := symm3Z (e 6) (e 7) (e 8) (e 9) (e 10) (e 11)
  set dK1Z := row3Z (e 12) (e 13) (e 14)
  set dK2Z := row3Z (e 15) (e 16) (e 17)
  set dAcl1Z := fun a b ↦ mmZ f16B1Z dK2Z a b + mmZ f16C1Z dK1Z a b
  set dAcl2Z := fun a b ↦ mmZ f16C2Z dK1Z a b
  have hp10 : ∀ a b, unpackP1 f16XLin a b = (P10Z a b : ℝ) / 10 ^ 6 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      norm_num [unpackP1_apply, symmMat3_apply, P10Z, symm3Z, f16XLin, f16XLinVec]
  have hp20 : ∀ a b, unpackP2 f16XLin a b = (P20Z a b : ℝ) / 10 ^ 6 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      norm_num [unpackP2_apply, symmMat3_apply, P20Z, symm3Z, f16XLin, f16XLinVec]
  have hk10 : ∀ a b, unpackK1 f16XLin a b = (K10Z a b : ℝ) / 10 ^ 6 := fun a b ↦ by
    fin_cases a; fin_cases b <;>
      norm_num [unpackK1_apply, rowMat3_apply, K10Z, row3Z, f16XLin, f16XLinVec]
  have hk20 : ∀ a b, unpackK2 f16XLin a b = (K20Z a b : ℝ) / 10 ^ 6 := fun a b ↦ by
    fin_cases a; fin_cases b <;>
      norm_num [unpackK2_apply, rowMat3_apply, K20Z, row3Z, f16XLin, f16XLinVec]
  have hdp1 : ∀ a b, unpackP1 dx a b = (dP1Z a b : ℝ) / 1 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [unpackP1_apply, symmMat3_apply, dP1Z, symm3Z, he]
  have hdp2 : ∀ a b, unpackP2 dx a b = (dP2Z a b : ℝ) / 1 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [unpackP2_apply, symmMat3_apply, dP2Z, symm3Z, he]
  have hdk1 : ∀ a b, unpackK1 dx a b = (dK1Z a b : ℝ) / 1 := fun a b ↦ by
    fin_cases a; fin_cases b <;> simp [unpackK1_apply, rowMat3_apply, dK1Z, row3Z, he]
  have hdk2 : ∀ a b, unpackK2 dx a b = (dK2Z a b : ℝ) / 1 := fun a b ↦ by
    fin_cases a; fin_cases b <;> simp [unpackK2_apply, rowMat3_apply, dK2Z, row3Z, he]
  have hdacl1 : ∀ a b, (f16B1 * unpackK2 dx + f16C1 * unpackK1 dx) a b =
      (dAcl1Z a b : ℝ) / 10 ^ 9 := fun a b ↦ by
    rw [Matrix.add_apply, f16_mm_scale f16B1_eq_Z hdk2, f16_mm_scale f16C1_eq_Z hdk1]
    dsimp only [dAcl1Z]; push_cast; ring
  have hdacl2 : ∀ a b, (f16C2 * unpackK1 dx) a b = (dAcl2Z a b : ℝ) / 10 ^ 9 := fun a b ↦ by
    rw [f16_mm_scale f16C2_eq_Z hdk1, mul_one]
  have htr : ∀ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {AZ : Fin m → Fin n → ℤ} {s : ℝ},
      (∀ a b, A a b = (AZ a b : ℝ) / s) → ∀ a b, Aᵀ a b = (trZ AZ a b : ℝ) / s :=
    fun h a b ↦ h b a
  have hdc_dP1 : ∀ u v : Fin 1, (f16C1ᵀ * unpackP1 dx * f16C1 +
      f16C2ᵀ * unpackP1 dx * f16C2) u v =
      ((mmZ (mmZ (trZ f16C1Z) dP1Z) f16C1Z u v +
        mmZ (mmZ (trZ f16C2Z) dP1Z) f16C2Z u v : ℤ) : ℝ) / 10 ^ 18 := fun u v ↦ by
    rw [Matrix.add_apply, f16_mm3_scale (htr f16C1_eq_Z) hdp1 f16C1_eq_Z,
      f16_mm3_scale (htr f16C2_eq_Z) hdp1 f16C2_eq_Z]
    push_cast; norm_num; ring
  have hd1_1 : ∀ u v : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ) +
      f16C1ᵀ * unpackP1 f16XLin * f16C1 + f16C2ᵀ * unpackP1 f16XLin * f16C2) u v =
      ((10 ^ 24 + mmZ (mmZ (trZ f16C1Z) P10Z) f16C1Z u 0 +
        mmZ (mmZ (trZ f16C2Z) P10Z) f16C2Z u 0 : ℤ) : ℝ) / 10 ^ 24 := fun u v ↦ by
    rcases Fin.eq_zero u with rfl; rcases Fin.eq_zero v with rfl
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.one_apply_eq,
      f16_mm3_scale (htr f16C1_eq_Z) hp10 f16C1_eq_Z,
      f16_mm3_scale (htr f16C2_eq_Z) hp10 f16C2_eq_Z]
    push_cast; ring
  have hd2_2 : ∀ u v : Fin 1,
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) + f16B1ᵀ * unpackP2 f16XLin * f16B1) u v =
      ((10 ^ 24 + mmZ (mmZ (trZ f16B1Z) P20Z) f16B1Z u 0 : ℤ) : ℝ) / 10 ^ 24 := fun u v ↦ by
    rcases Fin.eq_zero u with rfl; rcases Fin.eq_zero v with rfl
    rw [Matrix.add_apply, Matrix.one_apply_eq, f16_mm3_scale (htr f16B1_eq_Z) hp20 f16B1_eq_Z]
    push_cast; ring
  have hR1 : ∀ a b : Fin 3,
      ((((f16B1 * unpackK2 dx + f16C1 * unpackK1 dx)ᵀ * unpackP1 f16XLin * f16Acl10 +
          f16Acl10ᵀ * unpackP1 dx * f16Acl10 +
          f16Acl10ᵀ * unpackP1 f16XLin * (f16B1 * unpackK2 dx + f16C1 * unpackK1 dx)) +
        ((f16C2 * unpackK1 dx)ᵀ * unpackP1 f16XLin * f16Acl20 +
          f16Acl20ᵀ * unpackP1 dx * f16Acl20 +
          f16Acl20ᵀ * unpackP1 f16XLin * (f16C2 * unpackK1 dx)) -
        ((unpackK2 dx)ᵀ * unpackK2 f16XLin + (unpackK2 f16XLin)ᵀ * unpackK2 dx) +
        ((unpackK1 dx)ᵀ * unpackK1 f16XLin + (unpackK1 f16XLin)ᵀ * unpackK1 dx) -
        unpackP1 dx) a b) =
      ((10 ^ 3 * (mmZ (mmZ (trZ dAcl1Z) P10Z) f16Acl10Z a b +
            mmZ (mmZ (trZ f16Acl10Z) P10Z) dAcl1Z a b +
            mmZ (mmZ (trZ dAcl2Z) P10Z) f16Acl20Z a b +
            mmZ (mmZ (trZ f16Acl20Z) P10Z) dAcl2Z a b) +
          10 ^ 12 * (mmZ (mmZ (trZ f16Acl10Z) dP1Z) f16Acl10Z a b +
            mmZ (mmZ (trZ f16Acl20Z) dP1Z) f16Acl20Z a b) -
          10 ^ 18 * ((mmZ (trZ dK2Z) K20Z a b + mmZ (trZ K20Z) dK2Z a b) -
            (mmZ (trZ dK1Z) K10Z a b + mmZ (trZ K10Z) dK1Z a b)) -
          10 ^ 24 * dP1Z a b : ℤ) : ℝ) / 10 ^ 24 := fun a b ↦ by
    simp only [Matrix.add_apply, Matrix.sub_apply]
    rw [f16_mm3_scale (htr hdacl1) hp10 f16Acl10_eq_Z,
      f16_mm3_scale (htr f16Acl10_eq_Z) hdp1 f16Acl10_eq_Z,
      f16_mm3_scale (htr f16Acl10_eq_Z) hp10 hdacl1,
      f16_mm3_scale (htr hdacl2) hp10 f16Acl20_eq_Z,
      f16_mm3_scale (htr f16Acl20_eq_Z) hdp1 f16Acl20_eq_Z,
      f16_mm3_scale (htr f16Acl20_eq_Z) hp10 hdacl2,
      f16_mm_scale (htr hdk2) hk20, f16_mm_scale (htr hk20) hdk2,
      f16_mm_scale (htr hdk1) hk10, f16_mm_scale (htr hk10) hdk1, hdp1]
    push_cast; ring
  have hR2 : ∀ a b : Fin 3,
      ((((f16B1 * unpackK2 dx + f16C1 * unpackK1 dx)ᵀ * unpackP2 f16XLin * f16Acl10 +
          f16Acl10ᵀ * unpackP2 dx * f16Acl10 +
          f16Acl10ᵀ * unpackP2 f16XLin * (f16B1 * unpackK2 dx + f16C1 * unpackK1 dx)) +
        ((f16C2 * unpackK1 dx)ᵀ * unpackP2 f16XLin * f16Acl20 +
          f16Acl20ᵀ * unpackP2 dx * f16Acl20 +
          f16Acl20ᵀ * unpackP2 f16XLin * (f16C2 * unpackK1 dx)) +
        ((unpackK2 dx)ᵀ * unpackK2 f16XLin + (unpackK2 f16XLin)ᵀ * unpackK2 dx) -
        unpackP2 dx) a b) =
      ((10 ^ 3 * (mmZ (mmZ (trZ dAcl1Z) P20Z) f16Acl10Z a b +
            mmZ (mmZ (trZ f16Acl10Z) P20Z) dAcl1Z a b +
            mmZ (mmZ (trZ dAcl2Z) P20Z) f16Acl20Z a b +
            mmZ (mmZ (trZ f16Acl20Z) P20Z) dAcl2Z a b) +
          10 ^ 12 * (mmZ (mmZ (trZ f16Acl10Z) dP2Z) f16Acl10Z a b +
            mmZ (mmZ (trZ f16Acl20Z) dP2Z) f16Acl20Z a b) +
          10 ^ 18 * (mmZ (trZ dK2Z) K20Z a b + mmZ (trZ K20Z) dK2Z a b) -
          10 ^ 24 * dP2Z a b : ℤ) : ℝ) / 10 ^ 24 := fun a b ↦ by
    simp only [Matrix.add_apply, Matrix.sub_apply]
    rw [f16_mm3_scale (htr hdacl1) hp20 f16Acl10_eq_Z,
      f16_mm3_scale (htr f16Acl10_eq_Z) hdp2 f16Acl10_eq_Z,
      f16_mm3_scale (htr f16Acl10_eq_Z) hp20 hdacl1,
      f16_mm3_scale (htr hdacl2) hp20 f16Acl20_eq_Z,
      f16_mm3_scale (htr f16Acl20_eq_Z) hdp2 f16Acl20_eq_Z,
      f16_mm3_scale (htr f16Acl20_eq_Z) hp20 hdacl2,
      f16_mm_scale (htr hdk2) hk20, f16_mm_scale (htr hk20) hdk2, hdp2]
    push_cast; ring
  have hRK1 : ∀ a : Fin 1, ∀ b : Fin 3,
      ((((f16C1ᵀ * unpackP1 dx * f16C1 + f16C2ᵀ * unpackP1 dx * f16C2) * unpackK1 f16XLin +
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) + f16C1ᵀ * unpackP1 f16XLin * f16C1 +
            f16C2ᵀ * unpackP1 f16XLin * f16C2) * unpackK1 dx) +
        (f16C1ᵀ * unpackP1 dx * f16B1 * unpackK2 f16XLin +
          f16C1ᵀ * unpackP1 f16XLin * f16B1 * unpackK2 dx) +
        (f16C1ᵀ * unpackP1 dx * f16A1 + f16C2ᵀ * unpackP1 dx * f16A2)) a b) =
      (((mmZ (mmZ (trZ f16C1Z) dP1Z) f16C1Z a 0 +
            mmZ (mmZ (trZ f16C2Z) dP1Z) f16C2Z a 0) * K10Z 0 b +
          (10 ^ 24 + mmZ (mmZ (trZ f16C1Z) P10Z) f16C1Z a 0 +
            mmZ (mmZ (trZ f16C2Z) P10Z) f16C2Z a 0) * dK1Z 0 b +
          mmZ (mmZ (trZ f16C1Z) dP1Z) f16B1Z a 0 * K20Z 0 b +
          mmZ (mmZ (trZ f16C1Z) P10Z) f16B1Z a 0 * dK2Z 0 b +
          10 ^ 6 * (mmZ (mmZ (trZ f16C1Z) dP1Z) f16A1Z a b +
            mmZ (mmZ (trZ f16C2Z) dP1Z) f16A2Z a b) : ℤ) : ℝ) / 10 ^ 24 := fun a b ↦ by
    simp only [Matrix.add_apply]
    rw [f16_mm_scale hdc_dP1 hk10, f16_mm_scale hd1_1 hdk1,
      f16_mm_scale (f16_mm3_scale (htr f16C1_eq_Z) hdp1 f16B1_eq_Z) hk20,
      f16_mm_scale (f16_mm3_scale (htr f16C1_eq_Z) hp10 f16B1_eq_Z) hdk2,
      f16_mm3_scale (htr f16C1_eq_Z) hdp1 f16A1_eq_Z,
      f16_mm3_scale (htr f16C2_eq_Z) hdp1 f16A2_eq_Z]
    simp only [mmZ, Fin.sum_univ_one, Fin.isValue]; push_cast; ring
  have hRK2 : ∀ a : Fin 1, ∀ b : Fin 3,
      (((f16B1ᵀ * unpackP2 dx * f16C1 * unpackK1 f16XLin +
          f16B1ᵀ * unpackP2 f16XLin * f16C1 * unpackK1 dx) +
        (f16B1ᵀ * unpackP2 dx * f16B1 * unpackK2 f16XLin +
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) + f16B1ᵀ * unpackP2 f16XLin * f16B1) * unpackK2 dx) +
        f16B1ᵀ * unpackP2 dx * f16A1) a b) =
      ((mmZ (mmZ (trZ f16B1Z) dP2Z) f16C1Z a 0 * K10Z 0 b +
          mmZ (mmZ (trZ f16B1Z) P20Z) f16C1Z a 0 * dK1Z 0 b +
          mmZ (mmZ (trZ f16B1Z) dP2Z) f16B1Z a 0 * K20Z 0 b +
          (10 ^ 24 + mmZ (mmZ (trZ f16B1Z) P20Z) f16B1Z a 0) * dK2Z 0 b +
          10 ^ 6 * mmZ (mmZ (trZ f16B1Z) dP2Z) f16A1Z a b : ℤ) : ℝ) / 10 ^ 24 := fun a b ↦ by
    simp only [Matrix.add_apply]
    rw [f16_mm_scale (f16_mm3_scale (htr f16B1_eq_Z) hdp2 f16C1_eq_Z) hk10,
      f16_mm_scale (f16_mm3_scale (htr f16B1_eq_Z) hp20 f16C1_eq_Z) hdk1,
      f16_mm_scale (f16_mm3_scale (htr f16B1_eq_Z) hdp2 f16B1_eq_Z) hk20,
      f16_mm_scale hd2_2 hdk2, f16_mm3_scale (htr f16B1_eq_Z) hdp2 f16A1_eq_Z]
    simp only [mmZ, Fin.sum_univ_one, Fin.isValue]; push_cast; ring
  change coupledGAREDiff18 f16A1 f16A2 f16B1 f16C1 f16C2 f16Acl10 f16Acl20 f16XLin dx i = _
  rw [coupledGAREDiff18_def]; exact pack18_eq_pack18Z_div hR1 hR2 hRK1 hRK2 i

private lemma f16_hJ_err (i j : Fin 18) :
    |coupledGAREDiff18 f16A1 f16A2 f16B1 f16C1 f16C2 f16Acl10 f16Acl20 f16XLin
        (Pi.single j 1) i - f16J0 i j| ≤ 1 / 20000 := by
  have hz : |f16DiffZ j i - 10 ^ 20 * f16J0Entry i.1 j.1| * 20000 ≤ 10 ^ 24 := by
    fin_cases i <;> fin_cases j <;> decide
  rw [f16_diff_eq_Z i j]; simp only [f16J0, Matrix.of_apply]
  have heq : (f16DiffZ j i : ℝ) / 10 ^ 24 - (f16J0Entry i.1 j.1 : ℝ) / 10000 =
      ((f16DiffZ j i - 10 ^ 20 * f16J0Entry i.1 j.1 : ℤ) : ℝ) / 10 ^ 24 := by push_cast; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 24),
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  have hle : (|(f16DiffZ j i - 10 ^ 20 * f16J0Entry i.1 j.1 : ℤ)| : ℝ) * 20000 ≤
      (10 ^ 24 : ℝ) := by exact_mod_cast hz
  simpa [Int.cast_abs] using hle

private def f16E0Z (k : Fin 18) : ℤ :=
  let P1 := symm3Z (f16X0Vec 0) (f16X0Vec 1) (f16X0Vec 2)
    (f16X0Vec 3) (f16X0Vec 4) (f16X0Vec 5)
  let P2 := symm3Z (f16X0Vec 6) (f16X0Vec 7) (f16X0Vec 8)
    (f16X0Vec 9) (f16X0Vec 10) (f16X0Vec 11)
  let K1 := row3Z (f16X0Vec 12) (f16X0Vec 13) (f16X0Vec 14)
  let K2 := row3Z (f16X0Vec 15) (f16X0Vec 16) (f16X0Vec 17)
  let Acl1Z := fun a b ↦ 10 ^ 8 * f16A1Z a b + mmZ f16B1Z K2 a b + mmZ f16C1Z K1 a b
  let Acl2Z := fun a b ↦ 10 ^ 8 * f16A2Z a b + mmZ f16C2Z K1 a b
  let R1 := fun a b ↦
    mmZ (mmZ (trZ Acl1Z) P1) Acl1Z a b + mmZ (mmZ (trZ Acl2Z) P1) Acl2Z a b -
      (if a = b then 10 ^ 42 else 0) - 10 ^ 26 * mmZ (trZ K2) K2 a b +
      10 ^ 26 * mmZ (trZ K1) K1 a b - 10 ^ 34 * P1 a b
  let R2 := fun a b ↦
    mmZ (mmZ (trZ Acl1Z) P2) Acl1Z a b + mmZ (mmZ (trZ Acl2Z) P2) Acl2Z a b +
      (if a = b then 10 ^ 42 else 0) + 10 ^ 26 * mmZ (trZ K2) K2 a b - 10 ^ 34 * P2 a b
  let RK1 := fun a b ↦
    10 ^ 8 * (mmZ (fun u v ↦ (if u = v then 10 ^ 26 else 0) +
        mmZ (mmZ (trZ f16C1Z) P1) f16C1Z u v + mmZ (mmZ (trZ f16C2Z) P1) f16C2Z u v) K1 a b +
      mmZ (mmZ (mmZ (trZ f16C1Z) P1) f16B1Z) K2 a b +
      10 ^ 8 * (mmZ (mmZ (trZ f16C1Z) P1) f16A1Z a b + mmZ (mmZ (trZ f16C2Z) P1) f16A2Z a b))
  let RK2 := fun a b ↦
    10 ^ 8 * (mmZ (mmZ (mmZ (trZ f16B1Z) P2) f16C1Z) K1 a b +
      mmZ (fun u v ↦ (if u = v then 10 ^ 26 else 0) +
        mmZ (mmZ (trZ f16B1Z) P2) f16B1Z u v) K2 a b +
      10 ^ 8 * mmZ (mmZ (trZ f16B1Z) P2) f16A1Z a b)
  pack18Z R1 R2 RK1 RK2 k

private lemma f16_res0_eq_Z (i : Fin 18) :
    coupledGAREResidual18 f16A1 f16A2 f16B1 f16C1 f16C2 f16X0 i = (f16E0Z i : ℝ) / 10 ^ 42 := by
  set P1Z := symm3Z (f16X0Vec 0) (f16X0Vec 1) (f16X0Vec 2)
    (f16X0Vec 3) (f16X0Vec 4) (f16X0Vec 5)
  set P2Z := symm3Z (f16X0Vec 6) (f16X0Vec 7) (f16X0Vec 8)
    (f16X0Vec 9) (f16X0Vec 10) (f16X0Vec 11)
  set K1Z := row3Z (f16X0Vec 12) (f16X0Vec 13) (f16X0Vec 14)
  set K2Z := row3Z (f16X0Vec 15) (f16X0Vec 16) (f16X0Vec 17)
  set Acl1Z := fun a b ↦ 10 ^ 8 * f16A1Z a b + mmZ f16B1Z K2Z a b + mmZ f16C1Z K1Z a b
  set Acl2Z := fun a b ↦ 10 ^ 8 * f16A2Z a b + mmZ f16C2Z K1Z a b
  have hp1 : ∀ a b, unpackP1 f16X0 a b = (P1Z a b : ℝ) / 10 ^ 8 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      norm_num [unpackP1_apply, symmMat3_apply, P1Z, symm3Z, f16X0, f16X0Vec]
  have hp2 : ∀ a b, unpackP2 f16X0 a b = (P2Z a b : ℝ) / 10 ^ 8 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      norm_num [unpackP2_apply, symmMat3_apply, P2Z, symm3Z, f16X0, f16X0Vec]
  have hk1 : ∀ a b, unpackK1 f16X0 a b = (K1Z a b : ℝ) / 10 ^ 8 := fun a b ↦ by
    fin_cases a; fin_cases b <;>
      norm_num [unpackK1_apply, rowMat3_apply, K1Z, row3Z, f16X0, f16X0Vec]
  have hk2 : ∀ a b, unpackK2 f16X0 a b = (K2Z a b : ℝ) / 10 ^ 8 := fun a b ↦ by
    fin_cases a; fin_cases b <;>
      norm_num [unpackK2_apply, rowMat3_apply, K2Z, row3Z, f16X0, f16X0Vec]
  have hacl1 : ∀ a b, (f16A1 + f16B1 * unpackK2 f16X0 + f16C1 * unpackK1 f16X0) a b =
      (Acl1Z a b : ℝ) / 10 ^ 17 := fun a b ↦ by
    rw [Matrix.add_apply, Matrix.add_apply, f16A1_eq_Z, f16_mm_scale f16B1_eq_Z hk2,
      f16_mm_scale f16C1_eq_Z hk1]
    dsimp only [Acl1Z]; push_cast; ring
  have hacl2 : ∀ a b, (f16A2 + f16C2 * unpackK1 f16X0) a b = (Acl2Z a b : ℝ) / 10 ^ 17 :=
    fun a b ↦ by
      rw [Matrix.add_apply, f16A2_eq_Z, f16_mm_scale f16C2_eq_Z hk1]
      dsimp only [Acl2Z]; push_cast; ring
  have htr : ∀ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {AZ : Fin m → Fin n → ℤ} {s : ℝ},
      (∀ a b, A a b = (AZ a b : ℝ) / s) → ∀ a b, Aᵀ a b = (trZ AZ a b : ℝ) / s :=
    fun h a b ↦ h b a
  have hδ1 : ∀ u v, ((1 : Matrix (Fin 1) (Fin 1) ℝ) + f16C1ᵀ * unpackP1 f16X0 * f16C1 +
      f16C2ᵀ * unpackP1 f16X0 * f16C2) u v =
      (((if u = v then 10 ^ 26 else 0) +
        mmZ (mmZ (trZ f16C1Z) P1Z) f16C1Z u v +
        mmZ (mmZ (trZ f16C2Z) P1Z) f16C2Z u v : ℤ) : ℝ) / 10 ^ 26 := fun u v ↦ by
    rcases Fin.eq_zero u with rfl; rcases Fin.eq_zero v with rfl
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.one_apply_eq,
      f16_mm3_scale (htr f16C1_eq_Z) hp1 f16C1_eq_Z,
      f16_mm3_scale (htr f16C2_eq_Z) hp1 f16C2_eq_Z]
    simp only [ite_true]; push_cast; ring
  have hδ2 : ∀ u v, ((1 : Matrix (Fin 1) (Fin 1) ℝ) + f16B1ᵀ * unpackP2 f16X0 * f16B1) u v =
      (((if u = v then 10 ^ 26 else 0) +
        mmZ (mmZ (trZ f16B1Z) P2Z) f16B1Z u v : ℤ) : ℝ) / 10 ^ 26 := fun u v ↦ by
    rcases Fin.eq_zero u with rfl; rcases Fin.eq_zero v with rfl
    rw [Matrix.add_apply, Matrix.one_apply_eq, f16_mm3_scale (htr f16B1_eq_Z) hp2 f16B1_eq_Z]
    simp only [ite_true]; push_cast; ring
  have hR1 : ∀ a b : Fin 3,
      (((f16A1 + f16B1 * unpackK2 f16X0 + f16C1 * unpackK1 f16X0)ᵀ * unpackP1 f16X0 *
          (f16A1 + f16B1 * unpackK2 f16X0 + f16C1 * unpackK1 f16X0) +
        (f16A2 + f16C2 * unpackK1 f16X0)ᵀ * unpackP1 f16X0 * (f16A2 + f16C2 * unpackK1 f16X0) -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) - (unpackK2 f16X0)ᵀ * unpackK2 f16X0 +
        (unpackK1 f16X0)ᵀ * unpackK1 f16X0 - unpackP1 f16X0) a b) =
      ((mmZ (mmZ (trZ Acl1Z) P1Z) Acl1Z a b + mmZ (mmZ (trZ Acl2Z) P1Z) Acl2Z a b -
          (if a = b then 10 ^ 42 else 0) - 10 ^ 26 * mmZ (trZ K2Z) K2Z a b +
          10 ^ 26 * mmZ (trZ K1Z) K1Z a b - 10 ^ 34 * P1Z a b : ℤ) : ℝ) / 10 ^ 42 :=
    fun a b ↦ by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
      rw [f16_mm3_scale (htr hacl1) hp1 hacl1, f16_mm3_scale (htr hacl2) hp1 hacl2,
        f16_mm_scale (htr hk2) hk2, f16_mm_scale (htr hk1) hk1, hp1]
      split_ifs <;> (push_cast; ring)
  have hR2 : ∀ a b : Fin 3,
      (((f16A1 + f16B1 * unpackK2 f16X0 + f16C1 * unpackK1 f16X0)ᵀ * unpackP2 f16X0 *
          (f16A1 + f16B1 * unpackK2 f16X0 + f16C1 * unpackK1 f16X0) +
        (f16A2 + f16C2 * unpackK1 f16X0)ᵀ * unpackP2 f16X0 * (f16A2 + f16C2 * unpackK1 f16X0) +
        (1 : Matrix (Fin 3) (Fin 3) ℝ) + (unpackK2 f16X0)ᵀ * unpackK2 f16X0 -
        unpackP2 f16X0) a b) =
      ((mmZ (mmZ (trZ Acl1Z) P2Z) Acl1Z a b + mmZ (mmZ (trZ Acl2Z) P2Z) Acl2Z a b +
          (if a = b then 10 ^ 42 else 0) + 10 ^ 26 * mmZ (trZ K2Z) K2Z a b -
          10 ^ 34 * P2Z a b : ℤ) : ℝ) / 10 ^ 42 := fun a b ↦ by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
    rw [f16_mm3_scale (htr hacl1) hp2 hacl1, f16_mm3_scale (htr hacl2) hp2 hacl2,
      f16_mm_scale (htr hk2) hk2, hp2]
    split_ifs <;> (push_cast; ring)
  have hRK1 : ∀ a : Fin 1, ∀ b : Fin 3,
      ((((1 : Matrix (Fin 1) (Fin 1) ℝ) + f16C1ᵀ * unpackP1 f16X0 * f16C1 +
          f16C2ᵀ * unpackP1 f16X0 * f16C2) * unpackK1 f16X0 +
        f16C1ᵀ * unpackP1 f16X0 * f16B1 * unpackK2 f16X0 +
        (f16C1ᵀ * unpackP1 f16X0 * f16A1 + f16C2ᵀ * unpackP1 f16X0 * f16A2)) a b) =
      ((10 ^ 8 * (mmZ (fun u v ↦ (if u = v then 10 ^ 26 else 0) +
            mmZ (mmZ (trZ f16C1Z) P1Z) f16C1Z u v +
            mmZ (mmZ (trZ f16C2Z) P1Z) f16C2Z u v) K1Z a b +
          mmZ (mmZ (mmZ (trZ f16C1Z) P1Z) f16B1Z) K2Z a b +
          10 ^ 8 * (mmZ (mmZ (trZ f16C1Z) P1Z) f16A1Z a b +
            mmZ (mmZ (trZ f16C2Z) P1Z) f16A2Z a b)) : ℤ) : ℝ) / 10 ^ 42 := fun a b ↦ by
    simp only [Matrix.add_apply]
    rw [f16_mm_scale hδ1 hk1, f16_mm_scale (f16_mm3_scale (htr f16C1_eq_Z) hp1 f16B1_eq_Z) hk2,
      f16_mm3_scale (htr f16C1_eq_Z) hp1 f16A1_eq_Z,
      f16_mm3_scale (htr f16C2_eq_Z) hp1 f16A2_eq_Z]
    push_cast; ring
  have hRK2 : ∀ a : Fin 1, ∀ b : Fin 3,
      ((f16B1ᵀ * unpackP2 f16X0 * f16C1 * unpackK1 f16X0 +
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) + f16B1ᵀ * unpackP2 f16X0 * f16B1) * unpackK2 f16X0 +
        f16B1ᵀ * unpackP2 f16X0 * f16A1) a b) =
      ((10 ^ 8 * (mmZ (mmZ (mmZ (trZ f16B1Z) P2Z) f16C1Z) K1Z a b +
          mmZ (fun u v ↦ (if u = v then 10 ^ 26 else 0) +
            mmZ (mmZ (trZ f16B1Z) P2Z) f16B1Z u v) K2Z a b +
          10 ^ 8 * mmZ (mmZ (trZ f16B1Z) P2Z) f16A1Z a b) : ℤ) : ℝ) / 10 ^ 42 := fun a b ↦ by
    simp only [Matrix.add_apply]
    rw [f16_mm_scale (f16_mm3_scale (htr f16B1_eq_Z) hp2 f16C1_eq_Z) hk1,
      f16_mm_scale hδ2 hk2, f16_mm3_scale (htr f16B1_eq_Z) hp2 f16A1_eq_Z]
    push_cast; ring
  rw [coupledGAREResidual18_def]; exact pack18_eq_pack18Z_div hR1 hR2 hRK1 hRK2 i

private lemma f16_hE0 (i : Fin 18) :
    |coupledGAREResidual18 f16A1 f16A2 f16B1 f16C1 f16C2 f16X0 i| ≤
      (1 / 500000 : ℝ) / 104 := by
  have hz : 104 * 500000 * |f16E0Z i| ≤ 10 ^ 42 := by
    fin_cases i <;> decide
  rw [f16_res0_eq_Z i, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 42),
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  have hle : (104 : ℝ) * 500000 * (|(f16E0Z i : ℝ)|) ≤ (10 ^ 42 : ℝ) := by
    simpa [Int.cast_abs] using show (104 : ℝ) * 500000 * (|f16E0Z i| : ℝ) ≤ (10 ^ 42 : ℝ) by
      exact_mod_cast hz
  linarith

/-- Existence and $\ell_\infty$ localization of a stabilizing coupled GARE solution
`(P₁*, K₁*, P₂*, K₂*)` for the third-order F-16 aircraft autopilot SDLTI model under standard Lean
axioms, matching the reported Section IV values (`final_version.tex:942-957`). -/
theorem f16_exists_stabilizingCoupledGARE :
    ∃ P₁s : Matrix (Fin 3) (Fin 3) ℝ, ∃ K₁s : Matrix (Fin 1) (Fin 3) ℝ,
      ∃ P₂s : Matrix (Fin 3) (Fin 3) ℝ, ∃ K₂s : Matrix (Fin 1) (Fin 3) ℝ,
        Matrix.IsStabilizingCoupledGARE f16A1 f16A2 f16B1 f16C1 f16C2 f16C f16Gamma
          P₁s K₁s P₂s K₂s ∧
          (∀ i j, |P₁s i j - f16P1Ref i j| < 1 / 10 ∧ |P₂s i j - f16P2Ref i j| < 1 / 10) ∧
          (∀ j, |K₁s 0 j - f16K1Ref 0 j| < 1 / 100 ∧ |K₂s 0 j - f16K2Ref 0 j| < 1 / 100) := by
  have hr : (0 : ℝ) < 1 / 500000 := by norm_num
  have hBC : ∀ i : Fin 3, |f16B1 i 0| + |f16C1 i 0| ≤ 1 := fun i ↦ by
    fin_cases i <;> norm_num [f16B1, f16C1]
  have hC₂ : ∀ i : Fin 3, |f16C2 i 0| ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [f16C2]
  have hx_lin : ∀ k : Fin 18, |f16X0 k - f16XLin k| ≤ (3 / 1000000 : ℝ) - 1 / 500000 :=
    fun k ↦ by fin_cases k <;> norm_num [f16X0, f16X0Vec, f16XLin, f16XLinVec]
  have hAcl1_lin : ∀ i j : Fin 3,
      |(f16A1 + f16B1 * unpackK2 f16X0 + f16C1 * unpackK1 f16X0 - f16Acl10) i j| ≤
        (3 / 1000000 : ℝ) - 1 / 500000 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
        f16A1, f16B1, f16C1, f16Acl10, f16X0, f16X0Vec]
  have hAcl2_lin : ∀ i j : Fin 3,
      |(f16A2 + f16C2 * unpackK1 f16X0 - f16Acl20) i j| ≤ (3 / 1000000 : ℝ) - 1 / 500000 :=
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
          f16A2, f16C2, f16Acl20, f16X0, f16X0Vec]
  have hAcl1_bd : ∀ i j : Fin 3, |f16Acl10 i j| ≤ 1 - (3 / 1000000 : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [f16Acl10]
  have hAcl2_bd : ∀ i j : Fin 3, |f16Acl20 i j| ≤ 1 - (3 / 1000000 : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [f16Acl20]
  have hP1_bd : ∀ i j : Fin 3, |unpackP1 f16XLin i j| ≤ 19 - (3 / 1000000 : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [f16XLin, f16XLinVec]
  have hP2_bd : ∀ i j : Fin 3, |unpackP2 f16XLin i j| ≤ 19 - (3 / 1000000 : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [f16XLin, f16XLinVec]
  have hP1_dom : ∀ i : Fin 3,
      (∑ j : Fin 3, if i = j then 0 else |-unpackP1 f16X0 i j|) + 3 * (1 / 500000 : ℝ) <
        -unpackP1 f16X0 i i := fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_three, f16X0, f16X0Vec]
  have hP2_dom : ∀ i : Fin 3,
      (∑ j : Fin 3, if i = j then 0 else |unpackP2 f16X0 i j|) + 3 * (1 / 500000 : ℝ) <
        unpackP2 f16X0 i i := fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_three, f16X0, f16X0Vec]
  have hΔ1_pos : (1 / 2 : ℝ) + 18 * (1 / 500000) <
      Matrix.gareDelta1 f16C1 f16C2 1 (unpackP1 f16X0) 0 0 := by
    rw [Matrix.gareDelta1_def]
    norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three, f16C1, f16C2, f16X0, f16X0Vec]
  have hoff12 : |(f16C1ᵀ * unpackP1 f16X0 * f16B1) 0 0| + 9 * (1 / 500000 : ℝ) ≤ 1 / 10 := by
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      f16C1, f16B1, f16X0, f16X0Vec]
  have hoff21 : |(f16B1ᵀ * unpackP2 f16X0 * f16C1) 0 0| + 9 * (1 / 500000 : ℝ) ≤ 1 / 10 := by
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      f16B1, f16C1, f16X0, f16X0Vec]
  obtain ⟨x, hx_ball, _, hsol⟩ := exists_stabilizingCoupledGARE_fin3_of_contraction
    f16A1 f16A2 f16B1 f16C1 f16C2 f16C f16C_transpose_mul_self rfl
    f16X0 f16XLin f16Acl10 f16Acl20 f16M0 f16J0 hr (by norm_num) le_rfl hBC hC₂
    hx_lin hAcl1_lin hAcl2_lin hAcl1_bd hAcl2_bd hP1_bd hP2_bd
    f16_hM0_bd f16_hleft f16_hright f16_hJ_err f16_hE0 hP1_dom hP2_dom hΔ1_pos hoff12 hoff21
  have hbd : ∀ u v w : ℝ, |u - v| ≤ 1 / 500000 → |v - w| < 9 / 100 → |u - w| < 1 / 10 :=
    fun u v w h1 h2 ↦ lt_of_le_of_lt (abs_sub_le u v w) (by linarith)
  have hbdK : ∀ u v w : ℝ, |u - v| ≤ 1 / 500000 → |v - w| < 9 / 1000 → |u - w| < 1 / 100 :=
    fun u v w h1 h2 ↦ lt_of_le_of_lt (abs_sub_le u v w) (by linarith)
  refine ⟨unpackP1 x, unpackK1 x, unpackP2 x, unpackK2 x, hsol, fun i j ↦ ⟨
      hbd _ (unpackP1 f16X0 i j) _ (by fin_cases i <;> fin_cases j <;> simpa using hx_ball _)
        (by fin_cases i <;> fin_cases j <;> norm_num [f16X0, f16X0Vec, f16P1Ref]),
      hbd _ (unpackP2 f16X0 i j) _ (by fin_cases i <;> fin_cases j <;> simpa using hx_ball _)
        (by fin_cases i <;> fin_cases j <;> norm_num [f16X0, f16X0Vec, f16P2Ref])⟩,
      fun j ↦ ⟨
      hbdK _ (unpackK1 f16X0 0 j) _ (by fin_cases j <;> simpa using hx_ball _)
        (by fin_cases j <;> norm_num [f16X0, f16X0Vec, f16K1Ref]),
      hbdK _ (unpackK2 f16X0 0 j) _ (by fin_cases j <;> simpa using hx_ball _)
        (by fin_cases j <;> norm_num [f16X0, f16X0Vec, f16K2Ref])⟩⟩

/-- Existence of a stabilizing coupled GARE solution `(P₁*, K₁*, P₂*, K₂*)` solving Problem 1
(`IsStochasticH2HInftySolution`) with exact saddle-point values
`J₁ = x₀ᵀ P₁* x₀` and `J₂ = x₀ᵀ P₂* x₀` for the F-16 aircraft autopilot SDLTI model under pure
standard Lean axioms. -/
theorem f16_exists_stochasticH2HInftySolution.{u} :
    ∃ P₁s : Matrix (Fin 3) (Fin 3) ℝ, ∃ K₁s : Matrix (Fin 1) (Fin 3) ℝ,
      ∃ P₂s : Matrix (Fin 3) (Fin 3) ℝ, ∃ K₂s : Matrix (Fin 1) (Fin 3) ℝ,
        Matrix.IsStabilizingCoupledGARE f16A1 f16A2 f16B1 f16C1 f16C2 f16C f16Gamma
          P₁s K₁s P₂s K₂s ∧
          IsStochasticH2HInftySolution.{0, 0, 0, 0, u}
            f16A1 f16A2 f16B1 f16C1 f16C2 f16C f16Gamma K₁s K₂s ∧
          ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
            IsIndependentWhiteNoise μ ω →
            ∀ x₀ : Fin 3 → ℝ,
              let xs := feedbackStateTraj f16A1 f16A2 f16B1 f16C1 f16C2 ω K₁s K₂s x₀
              let us := fun k a ↦ K₂s *ᵥ xs k a
              let vs := fun k a ↦ K₁s *ᵥ xs k a
              perfIndex1 f16A1 f16A2 f16B1 f16C1 f16C2 f16C f16Gamma μ ω x₀ us vs =
                  x₀ ⬝ᵥ (P₁s *ᵥ x₀) ∧
                perfIndex2 f16A1 f16A2 f16B1 f16C1 f16C2 f16C μ ω x₀ us vs =
                  x₀ ⬝ᵥ (P₂s *ᵥ x₀) := by
  obtain ⟨P₁s, K₁s, P₂s, K₂s, hsol, _, _⟩ := f16_exists_stabilizingCoupledGARE
  obtain ⟨hprob, hvals⟩ :=
    isStochasticH2HInftySolution_of_isStabilizingCoupledGARE.{0, 0, 0, 0, u}
      f16A1 f16A2 f16B1 f16C1 f16C2 f16C f16Gamma_pos hsol
  exact ⟨P₁s, K₁s, P₂s, K₂s, hsol, hprob, hvals⟩

end Problem1FixedPoint

end Papers.arxiv_2311_14992
