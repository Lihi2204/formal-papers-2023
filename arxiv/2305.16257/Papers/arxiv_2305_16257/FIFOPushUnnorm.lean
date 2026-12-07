module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v2),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2305_16257.Defs

/-!
# Local Linear Convergence of Type-`ℒ` `FIFOPush` (`arXiv:2305.16257v2`)

Formalizes Section 4.1–4.2 and Appendix A.3 (`algo:fifo-push`, `algo:dummy-fifo-push-2`,
`thm:local-convergence-2`) of `arXiv:2305.16257v2` under standard Lean axioms, including
right-scaled `(α I + ℒ S⁻¹)⁻¹` invariants (`appendix.tex:88`), repaired `C_{α,T}` (`1 / α`),
and the `K_2` counterexample (`main.tex:409`, `appendix.tex:492, 500`).
-/

public section
namespace Papers.arxiv_2305_16257
open Matrix BigOperators

/-! ### Positive definiteness and invertibility of shifted unnormalized Laplacians -/
namespace EdgeWeightedGraph
section LapInvertibility
variable {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)

private lemma isSymm_unnormLap : G.unnormLaplacian.IsSymm := by
  ext u v; by_cases h : u = v; · subst h; simp
  · simp [G.unnormLaplacian_apply_of_ne h, G.unnormLaplacian_apply_of_ne (Ne.symm h), G.weight_comm]

/-- Quadratic form identity `xᵀ ℒ x = (1 / 2) ∑_{u, v} W_{u v} (x_u - x_v)²`. -/
theorem dotProduct_unnormLaplacian_mulVec_eq_half_sum (x : V → ℝ) :
    dotProduct x (G.unnormLaplacian *ᵥ x) =
      2⁻¹ * ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
  classical
  have hD : dotProduct x (G.degDiag *ᵥ x) = ∑ u, ∑ v, G.weight u v * x u ^ 2 := by
    simp only [dotProduct, G.degDiag_def, mulVec_diagonal, G.weightedDeg_def, Finset.sum_mul,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hW : dotProduct x (G.weight *ᵥ x) = ∑ u, ∑ v, G.weight u v * x u * x v := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : (∑ u, ∑ v, G.weight u v * x v ^ 2) = ∑ u, ∑ v, G.weight u v * x u ^ 2 :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [G.weight_comm])
  have hS : (∑ u, ∑ v, G.weight u v * (x u - x v) ^ 2) = (∑ u, ∑ v, G.weight u v * x u ^ 2) -
      2 * (∑ u, ∑ v, G.weight u v * x u * x v) + ∑ u, ∑ v, G.weight u v * x v ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [G.unnormLaplacian_def, sub_mulVec, dotProduct_sub, hD, hW, hS, hR]; ring

/-- Positive semidefiniteness of the unnormalized Laplacian quadratic form. -/
theorem dotProduct_unnormLaplacian_mulVec_nonneg (x : V → ℝ) :
    0 ≤ dotProduct x (G.unnormLaplacian *ᵥ x) :=
  G.dotProduct_unnormLaplacian_mulVec_eq_half_sum x ▸ mul_nonneg (by norm_num) (Finset.sum_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (G.weight_nonneg _ _) (sq_nonneg _))

/-- Positive definiteness of `α I + S^{-1/2} ℒ S^{-1/2}` for `0 < α`. -/
theorem posDef_shift_conj_unnormLaplacian [DecidableEq V] {α : ℝ} (hα : 0 < α) (s : V → ℝ) :
    (α • (1 : Matrix V V ℝ) + invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun x hx ↦ ?_⟩
  · change (α • (1 : Matrix V V ℝ) + invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s).IsSymm
    rw [IsSymm, transpose_add, transpose_smul, transpose_one, transpose_mul, transpose_mul,
      (isSymm_invSqrtDiag s).eq, G.isSymm_unnormLap.eq, Matrix.mul_assoc]
  · obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx
    have hxpos : 0 < dotProduct x x := lt_of_lt_of_le (mul_self_pos.mpr hu₀)
      (Finset.single_le_sum (fun u _ ↦ mul_self_nonneg (x u)) (Finset.mem_univ u₀))
    have hpsd : 0 ≤ dotProduct x ((invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s) *ᵥ x) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        (isSymm_invSqrtDiag s).eq]; exact G.dotProduct_unnormLaplacian_mulVec_nonneg _
    simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]; linarith [mul_pos hα hxpos]

/-- Positive definiteness of `α I + ℒ` for `0 < α`. -/
theorem posDef_shift_unnormLaplacian [DecidableEq V] {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix V V ℝ) + G.unnormLaplacian).PosDef := by
  have h1 : invSqrtDiag (fun _ : V ↦ (1 : ℝ)) = 1 := by rw [invSqrtDiag_def]; simp
  simpa [h1] using G.posDef_shift_conj_unnormLaplacian hα (fun _ ↦ 1)

private lemma isUnit_det_shift_scaled [DecidableEq V] {α : ℝ} (hα : 0 < α) {s : V → ℝ}
    (hs : ∀ u, 0 < s u) : IsUnit (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s).det := by
  rw [← isUnit_iff_isUnit_det]
  have hS1 : IsUnit (sqrtDiag s) :=
    isUnit_iff_exists.mpr ⟨_, sqrtDiag_mul_invSqrtDiag hs, invSqrtDiag_mul_sqrtDiag hs⟩
  have hS2 : IsUnit (invSqrtDiag s) :=
    isUnit_iff_exists.mpr ⟨_, invSqrtDiag_mul_sqrtDiag hs, sqrtDiag_mul_invSqrtDiag hs⟩
  have heq : sqrtDiag s * (α • (1 : Matrix V V ℝ) + invSqrtDiag s * G.unnormLaplacian *
      invSqrtDiag s) * invSqrtDiag s = α • 1 + G.unnormLaplacian * invDiag s := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      sqrtDiag_mul_invSqrtDiag hs]; congr 1; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (sqrtDiag s), sqrtDiag_mul_invSqrtDiag hs, Matrix.one_mul,
      invSqrtDiag_mul_invSqrtDiag fun u ↦ (hs u).le]
  exact heq ▸ (hS1.mul (G.posDef_shift_conj_unnormLaplacian hα s).isUnit).mul hS2

/-- Right-inverse identity `(α I + ℒ S⁻¹) (α I + ℒ S⁻¹)⁻¹ = I` for `0 < α` and `s > 0`. -/
theorem mul_basicKernelUnnormScaled [DecidableEq V] {α : ℝ} (hα : 0 < α) {s : V → ℝ}
    (hs : ∀ u, 0 < s u) : (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s) *
      G.basicKernelUnnormScaled α s = 1 :=
  G.basicKernelUnnormScaled_def α s ▸ mul_nonsing_inv _ (G.isUnit_det_shift_scaled hα hs)
/-- Left-inverse identity `(α I + ℒ S⁻¹)⁻¹ (α I + ℒ S⁻¹) = I` for `0 < α` and `s > 0`. -/
theorem basicKernelUnnormScaled_mul [DecidableEq V] {α : ℝ} (hα : 0 < α) {s : V → ℝ}
    (hs : ∀ u, 0 < s u) : G.basicKernelUnnormScaled α s *
      (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s) = 1 :=
  G.basicKernelUnnormScaled_def α s ▸ nonsing_inv_mul _ (G.isUnit_det_shift_scaled hα hs)
/-- Specializing `basicKernelUnnormScaled` to unit scaling recovers `basicKernelUnnorm`. -/
theorem basicKernelUnnormScaled_one (α : ℝ) :
    G.basicKernelUnnormScaled α (fun _ ↦ 1) = G.basicKernelUnnorm α := by
  classical rw [G.basicKernelUnnormScaled_def, G.basicKernelUnnorm_def, invDiag_def]; simp
/-- Right-inverse identity `(α I + ℒ) X_ℒ = I` for `0 < α`. -/
theorem mul_basicKernelUnnorm [DecidableEq V] {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix V V ℝ) + G.unnormLaplacian) * G.basicKernelUnnorm α = 1 := by
  simpa [invDiag_def, G.basicKernelUnnormScaled_one] using
    G.mul_basicKernelUnnormScaled hα (s := fun _ ↦ 1) fun _ ↦ one_pos
/-- Left-inverse identity `X_ℒ (α I + ℒ) = I` for `0 < α`. -/
theorem basicKernelUnnorm_mul [DecidableEq V] {α : ℝ} (hα : 0 < α) :
    G.basicKernelUnnorm α * (α • (1 : Matrix V V ℝ) + G.unnormLaplacian) = 1 := by
  simpa [invDiag_def, G.basicKernelUnnormScaled_one] using
    G.basicKernelUnnormScaled_mul hα (s := fun _ ↦ 1) fun _ ↦ one_pos
end LapInvertibility
end EdgeWeightedGraph

/-! ### Epoch-structured FIFO queue machine for Type-`ℒ` `FIFOPush` -/
/-- Record of a single active epoch `t` of Type-`ℒ` `FIFOPush` (`algo:dummy-fifo-push-2`). -/
@[ext] structure FIFOPushUnnormEpoch (V : Type*) where
  /-- Residual vector `r_t` at the beginning of epoch `t`. -/ resBefore : V → ℝ
  /-- Finset `𝒮_t` of active vertices pushed during epoch `t`. -/ activeSet : Finset V
/-- Execution output `(x_{s,ε}, r_{s,ε}, epochs)` of Type-`ℒ` `FIFOPush` (`algo:fifo-push`). -/
@[ext] structure FIFOPushUnnormResult (V : Type*) where
  /-- Approximate solution vector `x_{s,ε}`. -/ x : V → ℝ
  /-- Final residual vector `r_{s,ε}`. -/ r : V → ℝ
  /-- Active epochs executed before termination. -/ epochs : List (FIFOPushUnnormEpoch V)

section QueueEngine
variable {V : Type*} [Fintype V]
private lemma degPos {G : EdgeWeightedGraph V} (hG : G.HasPosDegrees) (u : V) :
    0 < (G.degree u : ℝ) :=
  Nat.cast_pos.mpr ((G.weightedDeg_pos_iff_degree_pos u).mp (G.hasPosDegrees_iff.mp hG u))
private noncomputable def initRes {V : Type*} (c : ℝ) (s : V) : V → ℝ :=
  by classical exact fun v ↦ if v = s then c else 0
private lemma initRes_self {V : Type*} (c : ℝ) (s : V) : initRes c s s = c :=
  by classical exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
private lemma initRes_ne {V : Type*} (c : ℝ) {s v : V} (h : v ≠ s) : initRes c s v = 0 :=
  by classical exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h
private lemma sum_initRes (c : ℝ) (s : V) : ∑ v : V, initRes c s v = c := by
  classical rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), initRes_self,
    Finset.sum_eq_zero fun _ hv ↦ initRes_ne c (Finset.ne_of_mem_erase hv), add_zero]
private noncomputable def maxSDeg (G : EdgeWeightedGraph V) (sScale : V → ℝ) : ℝ :=
  Finset.univ.fold max 0 fun u ↦ G.weightedDeg u / sScale u
private lemma sDeg_le (G : EdgeWeightedGraph V) (sScale : V → ℝ) (u : V) :
    G.weightedDeg u / sScale u ≤ maxSDeg G sScale :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨u, Finset.mem_univ u, le_rfl⟩)
private noncomputable def fifoFuel (G : EdgeWeightedGraph V) (sScale : V → ℝ) (ε α : ℝ) : ℕ :=
  Nat.floor ((1 / α) / (α * ε / (α + maxSDeg G sScale))) + 1
private noncomputable def pEst (G : EdgeWeightedGraph V) (sScale : V → ℝ) (α : ℝ)
    (x r : V → ℝ) (u : V) : V → ℝ :=
  by classical exact fun v ↦ if v = u then x u + α * r u / (α + G.weightedDeg u / sScale u) else x v
private noncomputable def pRes (G : EdgeWeightedGraph V) (sScale : V → ℝ) (α : ℝ)
    (r : V → ℝ) (u : V) : V → ℝ := by
  classical
  exact fun v ↦ if v = u then 0
    else r v + r u * (G.weight v u / sScale u) / (α + G.weightedDeg u / sScale u)
private noncomputable def pQNext (G : EdgeWeightedGraph V) (u : V) (rQ nQ : List V) : List V :=
  by classical exact nQ ++ (G.neighborFinset u).toList.filter fun v ↦ v ∉ rQ ∧ v ∉ nQ
private noncomputable def epLoop (G : EdgeWeightedGraph V) (sScale : V → ℝ) (ε α : ℝ) :
    List V → List V → (V → ℝ) → (V → ℝ) → (V → ℝ) × (V → ℝ) × List V × Finset V
  | [], nQ, x, r => (x, r, nQ, ∅)
  | u :: rQ, nQ, x, r => by
      classical
      exact if r u < ε * (G.degree u : ℝ) then epLoop G sScale ε α rQ nQ x r
      else let res := epLoop G sScale ε α rQ (pQNext G u rQ nQ)
             (pEst G sScale α x r u) (pRes G sScale α r u)
           (res.1, res.2.1, res.2.2.1, insert u res.2.2.2)
private noncomputable def runEp (G : EdgeWeightedGraph V) (sScale : V → ℝ) (ε α : ℝ) :
    ℕ → List V → (V → ℝ) → (V → ℝ) → FIFOPushUnnormResult V
  | 0, _, x, r => ⟨x, r, []⟩
  | n + 1, cQ, x, r => by
      classical exact let st := epLoop G sScale ε α cQ [] x r
      if st.2.2.2 = ∅ then ⟨x, r, []⟩
      else let tl := runEp G sScale ε α n st.2.2.1 st.1 st.2.1
           ⟨tl.x, tl.r, ⟨r, st.2.2.2⟩ :: tl.epochs⟩

/-- Right-diagonally rescaled Type-`ℒ` `FIFOPush` solver (`algo:fifo-push`, `appendix.tex:88`). -/
noncomputable def fifoPushUnnormScaled (G : EdgeWeightedGraph V) (sScale : V → ℝ) (ε α : ℝ)
    (s : V) : FIFOPushUnnormResult V :=
  runEp G sScale ε α (fifoFuel G sScale ε α) [s] 0 (initRes (1 / α) s)
/-- Estimation matrix `X_ε` assembled column-by-column from `fifoPushUnnormScaled`. -/
noncomputable def fifoPushUnnormScaledEstMat (G : EdgeWeightedGraph V) (sScale : V → ℝ)
    (ε α : ℝ) : Matrix V V ℝ := Matrix.of fun i s ↦ (fifoPushUnnormScaled G sScale ε α s).x i
theorem fifoPushUnnormScaledEstMat_def (G : EdgeWeightedGraph V) (sScale : V → ℝ) (ε α : ℝ) :
    fifoPushUnnormScaledEstMat G sScale ε α =
      Matrix.of fun i s ↦ (fifoPushUnnormScaled G sScale ε α s).x i := by rfl
@[simp] theorem fifoPushUnnormScaledEstMat_apply (G : EdgeWeightedGraph V) (sScale : V → ℝ)
    (ε α : ℝ) (i s : V) : fifoPushUnnormScaledEstMat G sScale ε α i s =
      (fifoPushUnnormScaled G sScale ε α s).x i := by rfl
/-- Residual matrix `R_ε` assembled column-by-column from `fifoPushUnnormScaled`. -/
noncomputable def fifoPushUnnormScaledResMat (G : EdgeWeightedGraph V) (sScale : V → ℝ)
    (ε α : ℝ) : Matrix V V ℝ := Matrix.of fun i s ↦ (fifoPushUnnormScaled G sScale ε α s).r i
theorem fifoPushUnnormScaledResMat_def (G : EdgeWeightedGraph V) (sScale : V → ℝ) (ε α : ℝ) :
    fifoPushUnnormScaledResMat G sScale ε α =
      Matrix.of fun i s ↦ (fifoPushUnnormScaled G sScale ε α s).r i := by rfl
@[simp] theorem fifoPushUnnormScaledResMat_apply (G : EdgeWeightedGraph V) (sScale : V → ℝ)
    (ε α : ℝ) (i s : V) : fifoPushUnnormScaledResMat G sScale ε α i s =
      (fifoPushUnnormScaled G sScale ε α s).r i := by rfl
/-- Standard Type-`ℒ` `FIFOPush` algorithm (`algo:fifo-push`, `algo:dummy-fifo-push-2`). -/
noncomputable def fifoPushUnnorm (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) :
    FIFOPushUnnormResult V := fifoPushUnnormScaled G (fun _ ↦ 1) ε α s
theorem fifoPushUnnorm_def (G : EdgeWeightedGraph V) (ε α : ℝ) (s : V) :
    fifoPushUnnorm G ε α s = fifoPushUnnormScaled G (fun _ ↦ 1) ε α s := by rfl
/-- Estimation matrix `X_ε = [x_{1,ε}, …, x_{n,ε}]` for Type-`ℒ` `FIFOPush` (`main.tex:385`). -/
noncomputable def fifoPushUnnormEstMat (G : EdgeWeightedGraph V) (ε α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i s ↦ (fifoPushUnnorm G ε α s).x i
theorem fifoPushUnnormEstMat_def (G : EdgeWeightedGraph V) (ε α : ℝ) :
    fifoPushUnnormEstMat G ε α = Matrix.of fun i s ↦ (fifoPushUnnorm G ε α s).x i := by rfl
@[simp] theorem fifoPushUnnormEstMat_apply (G : EdgeWeightedGraph V) (ε α : ℝ) (i s : V) :
    fifoPushUnnormEstMat G ε α i s = (fifoPushUnnorm G ε α s).x i := by rfl
/-- Residual matrix `R_ε = [r_{1,ε}, …, r_{n,ε}]` for Type-`ℒ` `FIFOPush` (`main.tex:385`). -/
noncomputable def fifoPushUnnormResMat (G : EdgeWeightedGraph V) (ε α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i s ↦ (fifoPushUnnorm G ε α s).r i
theorem fifoPushUnnormResMat_def (G : EdgeWeightedGraph V) (ε α : ℝ) :
    fifoPushUnnormResMat G ε α = Matrix.of fun i s ↦ (fifoPushUnnorm G ε α s).r i := by rfl
@[simp] theorem fifoPushUnnormResMat_apply (G : EdgeWeightedGraph V) (ε α : ℝ) (i s : V) :
    fifoPushUnnormResMat G ε α i s = (fifoPushUnnorm G ε α s).r i := by rfl
end QueueEngine

/-! ### Local convergence definitions (`thm:local-convergence-2`) -/
section LocalConvergenceDefs
variable {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
/-- Total active operations `R_T = ∑_{t=1}^T vol(𝒮_t)` (`main.tex:389, 405`). -/
noncomputable def fifoPushUnnormTotalOps (ε α : ℝ) (s : V) : ℝ :=
  ((fifoPushUnnorm G ε α s).epochs.map fun ep ↦ G.subsetVolume ep.activeSet).sum
theorem fifoPushUnnormTotalOps_def (ε α : ℝ) (s : V) : fifoPushUnnormTotalOps G ε α s =
    ((fifoPushUnnorm G ε α s).epochs.map fun ep ↦ G.subsetVolume ep.activeSet).sum := by rfl
/-- Average active volume `vol(𝒮_{1:T}) = R_T / T` (`main.tex:391, 407`). -/
noncomputable def fifoPushUnnormAvgVol (ε α : ℝ) (s : V) : ℝ :=
  fifoPushUnnormTotalOps G ε α s / ((fifoPushUnnorm G ε α s).epochs.length : ℝ)
theorem fifoPushUnnormAvgVol_def (ε α : ℝ) (s : V) : fifoPushUnnormAvgVol G ε α s =
    fifoPushUnnormTotalOps G ε α s / ((fifoPushUnnorm G ε α s).epochs.length : ℝ) := by rfl
/-- Per-epoch weighted active ratio `η_t` (`main.tex:408`). -/
noncomputable def fifoPushUnnormEpochEta (α : ℝ) (ep : FIFOPushUnnormEpoch V) : ℝ :=
  (∑ u ∈ ep.activeSet, (G.degree u : ℝ) / (α + G.weightedDeg u)) /
    (∑ v ∈ vecSupport ep.resBefore, (G.degree v : ℝ) / (α + G.weightedDeg v))
theorem fifoPushUnnormEpochEta_def (α : ℝ) (ep : FIFOPushUnnormEpoch V) :
    fifoPushUnnormEpochEta G α ep =
      (∑ u ∈ ep.activeSet, (G.degree u : ℝ) / (α + G.weightedDeg u)) /
        (∑ v ∈ vecSupport ep.resBefore, (G.degree v : ℝ) / (α + G.weightedDeg v)) := by rfl
/-- Average local convergence factor `η_{1:T} = (∑_{t=1}^T η_t) / T` (`main.tex:391, 407`). -/
noncomputable def fifoPushUnnormAvgEta (ε α : ℝ) (s : V) : ℝ :=
  (((fifoPushUnnorm G ε α s).epochs.map (fifoPushUnnormEpochEta G α)).sum) /
    ((fifoPushUnnorm G ε α s).epochs.length : ℝ)
theorem fifoPushUnnormAvgEta_def (ε α : ℝ) (s : V) : fifoPushUnnormAvgEta G ε α s =
    (((fifoPushUnnorm G ε α s).epochs.map (fifoPushUnnormEpochEta G α)).sum) /
      ((fifoPushUnnorm G ε α s).epochs.length : ℝ) := by rfl
/-- Local maximum weighted degree `max_{t, v ∈ ℐ_t} D_v` on active-epoch residual supports. -/
noncomputable def fifoPushUnnormLocalMaxDeg (ε α : ℝ) (s : V) : ℝ :=
  (fifoPushUnnorm G ε α s).epochs.foldr
    (fun ep acc ↦ (vecSupport ep.resBefore).fold max acc G.weightedDeg) 0
theorem fifoPushUnnormLocalMaxDeg_def (ε α : ℝ) (s : V) : fifoPushUnnormLocalMaxDeg G ε α s =
    (fifoPushUnnorm G ε α s).epochs.foldr
      (fun ep acc ↦ (vecSupport ep.resBefore).fold max acc G.weightedDeg) 0 := by rfl
/-- Repaired constant `C_{α,T} = 1 / (α ∑ d_{u(v)} W_{u(v), v} / (α + D_{u(v)}))`. -/
noncomputable def fifoPushUnnormRepairedConst (α : ℝ) (rFinal : V → ℝ) (uOf : V → V) : ℝ :=
  1 / (α * ∑ v ∈ vecSupport rFinal,
    (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / (α + G.weightedDeg (uOf v)))
theorem fifoPushUnnormRepairedConst_def (α : ℝ) (rFinal : V → ℝ) (uOf : V → V) :
    fifoPushUnnormRepairedConst G α rFinal uOf = 1 / (α * ∑ v ∈ vecSupport rFinal,
      (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / (α + G.weightedDeg (uOf v))) := by rfl
/-- Unscaled constant `1 / ∑ d_{u(v)} W_{u(v), v} / (α + D_{u(v)})` (`main.tex:409`). -/
noncomputable def fifoPushUnnormPaperConst (α : ℝ) (S : Finset V) (uOf : V → V) : ℝ :=
  1 / (∑ v ∈ S, (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / (α + G.weightedDeg (uOf v)))
theorem fifoPushUnnormPaperConst_def (α : ℝ) (S : Finset V) (uOf : V → V) :
    fifoPushUnnormPaperConst G α S uOf = 1 / (∑ v ∈ S,
      (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / (α + G.weightedDeg (uOf v))) := by rfl
end LocalConvergenceDefs

/-! ### Step, epoch, trace invariants, and linear convergence (`thm:local-convergence-2`) -/
section Invariants
variable {V : Type*} [Fintype V] {G : EdgeWeightedGraph V} {sScale : V → ℝ} {ε α : ℝ}

private noncomputable def scaledOp (G : EdgeWeightedGraph V) (sScale : V → ℝ) (α : ℝ) :
    Matrix V V ℝ := by classical exact α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag sScale
private lemma sDen_pos (hα : 0 < α) (hs : ∀ v, 0 < sScale v) (u : V) :
    0 < α + G.weightedDeg u / sScale u :=
  add_pos_of_pos_of_nonneg hα (div_nonneg (G.weightedDeg_nonneg u) (hs u).le)
private lemma den_pos (hα : 0 < α) (u : V) : 0 < α + G.weightedDeg u :=
  add_pos_of_pos_of_nonneg hα (G.weightedDeg_nonneg u)
private noncomputable abbrev epEta (G : EdgeWeightedGraph V) (α : ℝ) := fifoPushUnnormEpochEta G α

private lemma pEst_nn (hα : 0 < α) (hs : ∀ v, 0 < sScale v) {x r : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hr : ∀ v, 0 ≤ r v) (u v : V) : 0 ≤ pEst G sScale α x r u v := by
  classical dsimp only [pEst]; split_ifs
  exacts [add_nonneg (hx u) (div_nonneg (mul_nonneg hα.le (hr u)) (sDen_pos hα hs u).le), hx v]
private lemma pRes_nn (hα : 0 < α) (hs : ∀ v, 0 < sScale v) {r : V → ℝ} (hr : ∀ v, 0 ≤ r v)
    (u v : V) : 0 ≤ pRes G sScale α r u v := by
  classical dsimp only [pRes]; split_ifs
  exacts [le_rfl, add_nonneg (hr v) (div_nonneg (mul_nonneg (hr u)
    (div_nonneg (G.weight_nonneg v u) (hs u).le)) (sDen_pos hα hs u).le)]
private lemma le_pRes (hα : 0 < α) (hs : ∀ w, 0 < sScale w) {r : V → ℝ} {u v : V}
    (hru : 0 ≤ r u) (hvu : v ≠ u) : r v ≤ pRes G sScale α r u v := by
  classical simpa [pRes, hvu] using div_nonneg (mul_nonneg hru
    (div_nonneg (G.weight_nonneg v u) (hs u).le)) (sDen_pos hα hs u).le
private lemma pRes_pos (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε) (hs : ∀ w, 0 < sScale w)
    {r : V → ℝ} (hr : ∀ v, 0 ≤ r v) {u v : V} (hu : ε * (G.degree u : ℝ) ≤ r u)
    (hadj : G.graph.Adj u v) : 0 < pRes G sScale α r u v := by
  classical
  simpa [pRes, (G.graph.ne_of_adj hadj).symm] using add_pos_of_nonneg_of_pos (hr v)
    (div_pos (mul_pos (lt_of_lt_of_le (mul_pos hε (degPos hG u)) hu)
      (div_pos ((G.adj_iff_weight_pos v u).mp (G.graph.adj_symm hadj)) (hs u)))
      (sDen_pos hα hs u))
private lemma sum_pRes (hα : 0 < α) (hs : ∀ v, 0 < sScale v) (r : V → ℝ) (u : V) :
    ∑ v : V, pRes G sScale α r u v =
      (∑ v : V, r v) - α * r u / (α + G.weightedDeg u / sScale u) := by
  classical
  have hden := ne_of_gt (sDen_pos (G := G) hα hs u)
  have h1 : ∀ v : V, pRes G sScale α r u v = r v - (if v = u then r u else 0) +
      G.weight v u * (r u / sScale u / (α + G.weightedDeg u / sScale u)) := fun v ↦ by
    by_cases h : v = u; · subst h; simp [pRes]
    · simp [pRes, h]; ring
  have hw : (∑ v : V, G.weight v u) = G.weightedDeg u :=
    G.weightedDeg_def u ▸ Finset.sum_congr rfl fun _ _ ↦ G.weight_comm _ _
  rw [Finset.sum_congr rfl fun v _ ↦ h1 v, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hden]; ring
private lemma pStep_lin (hα : 0 < α) (hs : ∀ v, 0 < sScale v) (x r : V → ℝ) (u : V) :
    scaledOp G sScale α *ᵥ pEst G sScale α x r u + α • pRes G sScale α r u =
      scaledOp G sScale α *ᵥ x + α • r := by
  classical
  have hden := ne_of_gt (sDen_pos (G := G) hα hs u)
  set c := α * r u / (α + G.weightedDeg u / sScale u)
  have hx' : pEst G sScale α x r u = x + c • Pi.single u 1 := by
    ext v; by_cases hv : v = u <;> simp [pEst, hv, c]
  have hA : ∀ i, scaledOp G sScale α i u = if i = u then α + G.weightedDeg u / sScale u
      else -(G.weight i u / sScale u) := fun i ↦ by
    by_cases hiu : i = u
    · subst hiu; simp [scaledOp, invDiag_def, mul_diagonal, div_eq_mul_inv]
    · simp [scaledOp, hiu, invDiag_def, mul_diagonal, G.unnormLaplacian_apply_of_ne hiu,
        div_eq_mul_inv, neg_mul]
  rw [hx', mulVec_add, mulVec_smul]; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply, hA i, pRes]
  by_cases hiu : i = u
  · subst hiu; simp only [↓reduceIte, mul_zero, add_zero, c]
    linarith [div_mul_cancel₀ (α * r i) hden]
  · simp only [hiu, ↓reduceIte, c]; field_simp [hden]; ring

private def ActivePushLB (G : EdgeWeightedGraph V) (ε α : ℝ) (x r : V → ℝ) : Prop :=
  (∃ v : V, 0 < r v) ∧ ∀ v : V, 0 < r v → ∃ u ∈ G.neighborFinset v, 0 < x u ∧
    ε * (G.degree u : ℝ) * G.weight u v / (α + G.weightedDeg u) ≤ r v
private lemma p_actLB (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε) {x r : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hr : ∀ v, 0 ≤ r v) {u : V} (hu : ε * (G.degree u : ℝ) ≤ r u)
    (hprev : ∀ v : V, v ≠ u → 0 < r v → ∃ w ∈ G.neighborFinset v, 0 < x w ∧
      ε * (G.degree w : ℝ) * G.weight w v / (α + G.weightedDeg w) ≤ r v) :
    ActivePushLB G ε α (pEst G (fun _ ↦ 1) α x r u) (pRes G (fun _ ↦ 1) α r u) := by
  classical
  have hru := (mul_pos hε (degPos hG u)).trans_le hu
  have hxu : 0 < pEst G (fun _ ↦ 1) α x r u u := by
    simpa [pEst] using add_pos_of_nonneg_of_pos (hx u) (div_pos (mul_pos hα hru) (den_pos hα u))
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (G.card_neighborFinset u ▸
    (G.weightedDeg_pos_iff_degree_pos u).mp (G.hasPosDegrees_iff.mp hG u))
  refine ⟨⟨v₀, pRes_pos hG hα hε (fun _ ↦ one_pos) hr hu
    ((G.mem_neighborFinset_iff u v₀).mp hv₀)⟩, fun v hv_pos ↦ ?_⟩
  have hvu : v ≠ u := fun h ↦ by subst h; simp [pRes] at hv_pos
  simp only [pRes, hvu, ↓reduceIte] at hv_pos ⊢
  by_cases hadj : G.graph.Adj v u
  · refine ⟨u, (G.mem_neighborFinset_iff v u).mpr hadj, hxu, ?_⟩
    simp only [div_one]; rw [G.weight_comm u v]; linarith [hr v, div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (G.weight_nonneg v u)) (den_pos (G := G) hα u).le]
  · simp only [G.weight_eq_zero_of_not_adj hadj, zero_div, mul_zero, add_zero] at hv_pos ⊢
    obtain ⟨w, hw_nbr, hxw, hw_le⟩ := hprev v hvu hv_pos; refine ⟨w, hw_nbr, ?_, hw_le⟩
    by_cases hwu : w = u; · subst hwu; exact hxu
    · simpa [pEst, hwu] using hxw
private lemma epEta_Ioc (hG : G.HasPosDegrees) (hα : 0 < α) {ep : FIFOPushUnnormEpoch V}
    (hne : ep.activeSet.Nonempty) (hsub : ep.activeSet ⊆ vecSupport ep.resBefore) :
    0 < epEta G α ep ∧ epEta G α ep ≤ 1 := by
  have ht : ∀ v : V, 0 < (G.degree v : ℝ) / (α + G.weightedDeg v) :=
    fun v ↦ div_pos (degPos hG v) (den_pos hα v)
  have h0 := Finset.sum_pos (fun u _ ↦ ht u) hne
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ (ht v).le
  rw [epEta, fifoPushUnnormEpochEta_def]
  exact ⟨div_pos h0 (lt_of_lt_of_le h0 hle), (div_le_one (lt_of_lt_of_le h0 hle)).mpr hle⟩

private structure EpochLoopInv (G : EdgeWeightedGraph V) (sScale : V → ℝ) (ε α : ℝ)
    (rQ nQ : List V) (x r : V → ℝ) (st : (V → ℝ) × (V → ℝ) × List V × Finset V) : Prop where
  (x_nn : ∀ v, 0 ≤ st.1 v) (r_nn : ∀ v, 0 ≤ st.2.1 v)
  lin : scaledOp G sScale α *ᵥ st.1 + α • st.2.1 = scaledOp G sScale α *ᵥ x + α • r
  (q_nd : st.2.2.1.Nodup) (q_pos : ∀ v ∈ st.2.2.1, 0 < st.2.1 v)
  (q_act : ∀ v, ε * (G.degree v : ℝ) ≤ st.2.1 v → v ∈ st.2.2.1)
  (act_mem : ∀ w ∈ st.2.2.2, w ∈ rQ) (emp : st.2.2.2 = ∅ → st = (x, r, nQ, ∅))
  inact : ∀ v ∈ rQ, v ∉ st.2.2.2 → r v < ε * (G.degree v : ℝ)
  pop_eps : ε * (∑ u ∈ st.2.2.2, α * (G.degree u : ℝ) / (α + G.weightedDeg u / sScale u)) ≤
    (∑ v : V, r v) - (∑ v : V, st.2.1 v)
  pop_r : (∑ u ∈ st.2.2.2, α * r u / (α + G.weightedDeg u / sScale u)) ≤
    (∑ v : V, r v) - (∑ v : V, st.2.1 v)
  act_pres : sScale = (fun _ ↦ 1) → ActivePushLB G ε α x r → ActivePushLB G ε α st.1 st.2.1
  act_init : sScale = (fun _ ↦ 1) → ∀ s : V, (∀ v ≠ s, r v = 0) → st.2.2.2 ≠ ∅ →
    ActivePushLB G ε α st.1 st.2.1

private lemma epochLoop_props (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε)
    (hs : ∀ v, 0 < sScale v) :
    ∀ (rQ nQ : List V) (x r : V → ℝ), rQ.Nodup → nQ.Nodup → (∀ v ∈ nQ, v ∉ rQ) →
      (∀ v, 0 ≤ x v) → (∀ v, 0 ≤ r v) → (∀ v ∈ nQ, 0 < r v) →
      (∀ v, ε * (G.degree v : ℝ) ≤ r v → v ∈ rQ ∨ v ∈ nQ) →
      EpochLoopInv G sScale ε α rQ nQ x r (epLoop G sScale ε α rQ nQ x r) := by
  classical
  intro rQ; induction rQ with
  | nil => intro nQ x r _ hndN _ hx hr hposN hactQ; dsimp only [epLoop]
           exact ⟨hx, hr, rfl, hndN, hposN, fun v hv ↦ (hactQ v hv).resolve_left List.not_mem_nil,
             fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ rfl,
             fun _ h ↦ absurd h List.not_mem_nil, by simp, by simp, fun _ ↦ id,
             fun _ _ _ h ↦ absurd rfl h⟩
  | cons u restQ ih =>
    intro nQ x r hndR hndN hdisj hx hr hposN hactQ
    obtain ⟨hu_rest, hnd_rest⟩ := List.nodup_cons.mp hndR
    have hu_next : u ∉ nQ := fun hm ↦ hdisj u hm List.mem_cons_self
    have hdisj_r : ∀ v ∈ nQ, v ∉ restQ := fun v hv hm ↦ hdisj v hv (List.mem_cons_of_mem u hm)
    simp only [epLoop]; split_ifs with hlt
    · have hi := ih nQ x r hnd_rest hndN hdisj_r hx hr hposN fun v hv ↦ (hactQ v hv).imp
        (fun hm ↦ (List.mem_cons.mp hm).resolve_left fun h ↦ absurd (h ▸ hv) (not_le_of_gt hlt))
        id
      exact ⟨hi.x_nn, hi.r_nn, hi.lin, hi.q_nd, hi.q_pos, hi.q_act,
        fun w hw ↦ List.mem_cons_of_mem u (hi.act_mem w hw), hi.emp,
        fun v hv hvn ↦ (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hlt) (hi.inact v · hvn),
        hi.pop_eps, hi.pop_r, hi.act_pres, hi.act_init⟩
    · push Not at hlt; set nQ' := pQNext G u restQ nQ
      set x1 := pEst G sScale α x r u; set r1 := pRes G sScale α r u
      have hposN1 : ∀ v ∈ nQ', 0 < r1 v := fun v hv ↦ (List.mem_append.mp hv).elim
        (fun h1 ↦ (hposN v h1).trans_le (le_pRes hα hs (hr u) fun h ↦ hu_next (h ▸ h1)))
        fun h2 ↦ by simp only [List.mem_filter, Finset.mem_toList, G.mem_neighborFinset_iff,
          decide_eq_true_eq] at h2; exact pRes_pos hG hα hε hs hr hlt h2.1
      have hactQ1 : ∀ v, ε * (G.degree v : ℝ) ≤ r1 v → v ∈ restQ ∨ v ∈ nQ' := fun v hv ↦ by
        by_cases hvu : v = u
        · subst hvu; simp only [r1, pRes, ↓reduceIte] at hv; linarith [mul_pos hε (degPos hG v)]
        · by_cases hadj : v ∈ G.neighborFinset u
          · by_cases hrem : v ∈ restQ; · exact Or.inl hrem
            · by_cases hqn : v ∈ nQ <;> simp [nQ', pQNext, hadj, hrem, hqn]
          · have hrv : r1 v = r v := by simp [r1, pRes, hvu, G.weight_eq_zero_of_not_adj
              fun h ↦ hadj ((G.mem_neighborFinset_iff u v).mpr (G.graph.adj_symm h))]
            exact (hactQ v (hrv ▸ hv)).imp (fun h ↦ (List.mem_cons.mp h).resolve_left hvu)
              (List.mem_append_left _)
      have hi := ih nQ' x1 r1 hnd_rest (List.nodup_append.mpr ⟨hndN,
        ((G.neighborFinset u).nodup_toList).filter _, fun _ ha _ hb hab ↦ by
          simp only [List.mem_filter, decide_eq_true_eq] at hb; exact hb.2.2 (hab ▸ ha)⟩)
        (fun v hv ↦ (List.mem_append.mp hv).elim (hdisj_r v) fun h2 ↦ by
          simp only [List.mem_filter, decide_eq_true_eq] at h2; exact h2.2.1)
        (pEst_nn hα hs hx hr u) (pRes_nn hα hs hr u) hposN1 hactQ1
      have hu_act : u ∉ (epLoop G sScale ε α restQ nQ' x1 r1).2.2.2 :=
        fun hm ↦ hu_rest (hi.act_mem u hm)
      have hsum1 := sum_pRes (G := G) hα hs r u
      refine ⟨hi.x_nn, hi.r_nn, hi.lin.trans (pStep_lin hα hs x r u), hi.q_nd, hi.q_pos,
        hi.q_act, fun w hw ↦ (Finset.mem_insert.mp hw).elim (· ▸ List.mem_cons_self)
          fun hw' ↦ List.mem_cons_of_mem u (hi.act_mem w hw'), fun hemp ↦ absurd hemp (by simp),
        fun v hv hvn ↦ ?_, ?_, ?_, fun hsc ha ↦ hi.act_pres hsc ?_,
        fun hsc s hr0 _ ↦ hi.act_pres hsc ?_⟩
      · rw [Finset.mem_insert, not_or] at hvn; exact lt_of_le_of_lt (le_pRes hα hs (hr u) hvn.1)
          (hi.inact v ((List.mem_cons.mp hv).resolve_left hvn.1) hvn.2)
      · rw [Finset.sum_insert hu_act, mul_add]; have hle1 : ε * (α * (G.degree u : ℝ) /
            (α + G.weightedDeg u / sScale u)) ≤ α * r u / (α + G.weightedDeg u / sScale u) := by
          rw [← mul_div_assoc, mul_left_comm ε α]; exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlt hα.le) (sDen_pos (G := G) hα hs u).le
        linarith [hi.pop_eps]
      · rw [Finset.sum_insert hu_act]; have hle2 := Finset.sum_le_sum fun w hw ↦
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_pRes (G := G) hα hs (hr u)
            fun h ↦ hu_rest (h ▸ hi.act_mem w hw)) hα.le) (sDen_pos (G := G) hα hs w).le
        linarith [hi.pop_r]
      · subst hsc; exact p_actLB hG hα hε hx hr hlt fun v _ hv ↦ ha.2 v hv
      · subst hsc; exact p_actLB hG hα hε hx hr hlt fun v hvu hv ↦ by
          by_cases hus : u = s; · subst hus; exact absurd (hr0 v hvu) (ne_of_gt hv)
          · exact absurd (hr0 u hus) (ne_of_gt ((mul_pos hε (degPos hG u)).trans_le hlt))

private lemma oneEpoch_contraction (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε)
    {cQ : List V} (hnd : cQ.Nodup) (x : V → ℝ) {r : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hr : ∀ v, 0 ≤ r v) (hposQ : ∀ v ∈ cQ, 0 < r v)
    (hactQ : ∀ v, ε * (G.degree v : ℝ) ≤ r v → v ∈ cQ)
    (hemp : (epLoop G (fun _ ↦ 1) ε α cQ [] x r).2.2.2 ≠ ∅)
    {Db : ℝ} (hDb : ∀ v ∈ vecSupport r, G.weightedDeg v ≤ Db) :
    let st := epLoop G (fun _ ↦ 1) ε α cQ [] x r
    st.2.2.2 ⊆ vecSupport r ∧ 0 < epEta G α ⟨r, st.2.2.2⟩ ∧ epEta G α ⟨r, st.2.2.2⟩ ≤ 1 ∧
      (∑ v : V, st.2.1 v) ≤ (1 - (α / (α + Db)) * epEta G α ⟨r, st.2.2.2⟩) * ∑ v : V, r v := by
  classical
  have hl := epochLoop_props (G := G) (sScale := fun _ ↦ 1) (ε := ε) hG hα hε (fun _ ↦ one_pos)
    cQ [] x r hnd List.nodup_nil (fun _ h ↦ nomatch h) hx hr (fun _ h ↦ nomatch h)
    fun v hv ↦ Or.inl (hactQ v hv)
  set st := epLoop G (fun _ ↦ 1) ε α cQ [] x r; set S := st.2.2.2; set I := vecSupport r
  have hSI : S ⊆ I :=
    fun u hu ↦ (mem_vecSupport_iff r u).mpr (ne_of_gt (hposQ u (hl.act_mem u hu)))
  have heta := epEta_Ioc (ep := ⟨r, S⟩) hG hα (Finset.nonempty_iff_ne_empty.mpr hemp) hSI
  refine ⟨hSI, heta.1, heta.2, ?_⟩
  set P := (∑ v : V, r v) - (∑ v : V, st.2.1 v)
  have hPe := hl.pop_eps; have hPr := hl.pop_r; simp only [div_one] at hPe hPr
  set num := ∑ u ∈ S, (G.degree u : ℝ) / (α + G.weightedDeg u)
  set den := ∑ v ∈ I, (G.degree v : ℝ) / (α + G.weightedDeg v)
  set Cd := ∑ v ∈ I \ S, α * (G.degree v : ℝ) / (α + G.weightedDeg v)
  have hnum_pos : 0 < num := Finset.sum_pos (fun u _ ↦ div_pos (degPos hG u) (den_pos hα u))
    (Finset.nonempty_iff_ne_empty.mpr hemp)
  have hden_pos : 0 < den := lt_of_lt_of_le hnum_pos (Finset.sum_le_sum_of_subset_of_nonneg hSI
    fun v _ _ ↦ div_nonneg (Nat.cast_nonneg _) (den_pos hα v).le)
  have hP_eps : ε * (α * num) ≤ P := by
    rw [show ε * (α * num) = ε * ∑ u ∈ S, α * (G.degree u : ℝ) / (α + G.weightedDeg u) by
      simp only [num, Finset.mul_sum, mul_div_assoc]]; exact hPe
  have hCd_nn : 0 ≤ Cd := Finset.sum_nonneg fun v _ ↦
    div_nonneg (mul_nonneg hα.le (Nat.cast_nonneg _)) (den_pos hα v).le
  have hCd_bound : (∑ v ∈ I \ S, α * r v / (α + G.weightedDeg v)) ≤ ε * Cd := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_; rw [← mul_div_assoc, mul_left_comm]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hα.le) (den_pos hα v).le
    by_contra hgt; push Not at hgt
    exact absurd (hl.inact v (hactQ v hgt.le) (Finset.mem_sdiff.mp hv).2) (not_lt.mpr hgt.le)
  have hP_ge : (num / den) * (∑ v ∈ I, α * r v / (α + G.weightedDeg v)) ≤ P := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hIr := (Finset.sum_sdiff hSI (f := fun v ↦ α * r v / (α + G.weightedDeg v))).symm
    have hId : α * den = α * num + Cd := by
      simp only [den, num, Cd, Finset.mul_sum, mul_div_assoc]; rw [add_comm, Finset.sum_sdiff hSI]
    have hm : (num * ∑ v ∈ I, α * r v / (α + G.weightedDeg v)) * α = (α * num) *
        (∑ u ∈ S, α * r u / (α + G.weightedDeg u)) +
        (α * num) * (∑ v ∈ I \ S, α * r v / (α + G.weightedDeg v)) := by rw [hIr]; ring
    have hd : (P * den) * α = P * (α * num) + P * Cd := by linarith [congrArg (P * ·) hId]
    have hmul1 := mul_le_mul_of_nonneg_left hPr (mul_pos hα hnum_pos).le
    have hmul2 := mul_le_mul_of_nonneg_left hCd_bound (mul_pos hα hnum_pos).le
    have hmul3 := mul_le_mul_of_nonneg_right hP_eps hCd_nn
    exact le_of_mul_le_mul_right (by linarith) hα
  have hDb_le : (α / (α + Db)) * (∑ v : V, r v) ≤ ∑ v ∈ I, α * r v / (α + G.weightedDeg v) := by
    rw [(Finset.sum_subset (Finset.subset_univ I) fun _ _ hv ↦ by simpa [I] using hv).symm,
      Finset.mul_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hα.le (hr v)) (den_pos hα v)
      (add_le_add_right (hDb v hv) α)
  have hcomb : (α / (α + Db)) * (num / den) * (∑ v : V, r v) ≤ P := by
    have hm1 := mul_le_mul_of_nonneg_left hDb_le (div_pos hnum_pos hden_pos).le
    calc (α / (α + Db)) * (num / den) * (∑ v : V, r v)
        = (num / den) * ((α / (α + Db)) * (∑ v : V, r v)) := by ring
      _ ≤ P := hm1.trans hP_ge
  rw [epEta, fifoPushUnnormEpochEta_def]
  change (∑ v : V, st.2.1 v) ≤ (1 - α / (α + Db) * (num / den)) * (∑ v : V, r v); linarith

private structure RunEpochsInv (G : EdgeWeightedGraph V) (sScale : V → ℝ) (ε α : ℝ)
    (n : ℕ) (x r : V → ℝ) (out : FIFOPushUnnormResult V) : Prop where
  (x_nn : ∀ v, 0 ≤ out.x v) (r_nn : ∀ v, 0 ≤ out.r v)
  lin : scaledOp G sScale α *ᵥ out.x + α • out.r = scaledOp G sScale α *ᵥ x + α • r
  term : (∀ v, out.r v < ε * (G.degree v : ℝ)) ∨ (out.epochs.length = n ∧
    (∑ v : V, out.r v) + (n : ℝ) * (α * ε / (α + maxSDeg G sScale)) ≤ ∑ v : V, r v)
  ep_ok : ∀ ep ∈ out.epochs, ep.activeSet.Nonempty ∧ ep.activeSet ⊆ vecSupport ep.resBefore ∧
    0 < epEta G α ep ∧ epEta G α ep ≤ 1
  prod_le : sScale = (fun _ ↦ 1) → ∀ Db : ℝ,
    (∀ ep ∈ out.epochs, ∀ v ∈ vecSupport ep.resBefore, G.weightedDeg v ≤ Db) →
    (∑ v : V, out.r v) ≤
      (out.epochs.map fun ep ↦ 1 - (α / (α + Db)) * epEta G α ep).prod * (∑ v : V, r v)
  act_init : sScale = (fun _ ↦ 1) → ∀ s : V, (∀ v ≠ s, r v = 0) → out.epochs ≠ [] →
    ActivePushLB G ε α out.x out.r
  act_pres : sScale = (fun _ ↦ 1) → ActivePushLB G ε α x r → ActivePushLB G ε α out.x out.r

private lemma runEpochsAux_props (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε)
    (hs : ∀ v, 0 < sScale v) :
    ∀ (n : ℕ) (cQ : List V) (x r : V → ℝ), cQ.Nodup → (∀ v, 0 ≤ x v) → (∀ v, 0 ≤ r v) →
      (∀ v ∈ cQ, 0 < r v) → (∀ v, ε * (G.degree v : ℝ) ≤ r v → v ∈ cQ) →
      RunEpochsInv G sScale ε α n x r (runEp G sScale ε α n cQ x r) := by
  classical
  intro n; induction n with
  | zero => intro cQ x r _ hx hr _ _
            exact ⟨hx, hr, rfl, Or.inr ⟨rfl, by simp [runEp]⟩, by simp [runEp],
              fun _ _ _ ↦ by simp [runEp], fun _ _ _ hne ↦ absurd rfl hne, fun _ ↦ id⟩
  | succ n ih =>
    intro cQ x r hnd hx hr hposQ hactQ; simp only [runEp]
    have hl := epochLoop_props (G := G) (sScale := sScale) (ε := ε) hG hα hε hs cQ [] x r
      hnd List.nodup_nil (fun _ h ↦ nomatch h) hx hr (fun _ h ↦ nomatch h)
      fun v hv ↦ Or.inl (hactQ v hv)
    split_ifs with hemp
    · refine ⟨hx, hr, rfl, Or.inl fun v ↦ ?_, by simp, fun _ _ _ ↦ by simp,
        fun _ _ _ hne ↦ absurd rfl hne, fun _ ↦ id⟩
      by_contra hge; push Not at hge
      have hq' := hl.q_act v (by rw [hl.emp hemp]; exact hge)
      rw [hl.emp hemp] at hq'; exact List.not_mem_nil hq'
    · set st := epLoop G sScale ε α cQ [] x r
      obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hi := ih st.2.2.1 st.1 st.2.1 hl.q_nd hl.x_nn hl.r_nn hl.q_pos hl.q_act
      have hSI₀ : st.2.2.2 ⊆ vecSupport r :=
        fun u hu ↦ (mem_vecSupport_iff r u).mpr (ne_of_gt (hposQ u (hl.act_mem u hu)))
      obtain ⟨hη0, hη1⟩ := epEta_Ioc (ep := ⟨r, st.2.2.2⟩) hG hα ⟨u₀, hu₀⟩ hSI₀
      refine ⟨hi.x_nn, hi.r_nn, hi.lin.trans hl.lin, hi.term.imp id fun ⟨hlen, hsum_t⟩ ↦
          ⟨by simp [hlen], ?_⟩, fun ep hep ↦ (List.mem_cons.mp hep).elim
          (fun h ↦ h ▸ ⟨⟨u₀, hu₀⟩, hSI₀, hη0, hη1⟩) (hi.ep_ok ep), fun hsc Db hDb ↦ ?_,
        fun hsc s hr0 _ ↦ hi.act_pres hsc (hl.act_init hsc s hr0 hemp),
        fun hsc ha ↦ hi.act_pres hsc (hl.act_pres hsc ha)⟩
      · have hd1 : (1 : ℝ) ≤ (G.degree u₀ : ℝ) := Nat.one_le_cast.mpr
          ((G.weightedDeg_pos_iff_degree_pos u₀).mp (G.hasPosDegrees_iff.mp hG u₀))
        have hden := sDen_pos (G := G) hα hs u₀
        have hm : α * ε ≤ ε * (α * (G.degree u₀ : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg hα.le hε.le)]
        have hterm_u₀ : α * ε / (α + maxSDeg G sScale) ≤
            ε * (α * (G.degree u₀ : ℝ) / (α + G.weightedDeg u₀ / sScale u₀)) := by
          refine (div_le_div_of_nonneg_left (mul_nonneg hα.le hε.le) hden
            (add_le_add_right (sDeg_le G sScale u₀) α)).trans ?_
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hm hden.le
        have hsum_ge := Finset.single_le_sum (f := fun u ↦ α * (G.degree u : ℝ) /
          (α + G.weightedDeg u / sScale u)) (fun u _ ↦ div_nonneg (mul_nonneg hα.le
          (Nat.cast_nonneg _)) (sDen_pos hα hs u).le) hu₀
        have hpop := hterm_u₀.trans ((mul_le_mul_of_nonneg_left hsum_ge hε.le).trans hl.pop_eps)
        push_cast; linarith
      · subst hsc; simp only [List.map_cons, List.prod_cons]
        obtain ⟨_, _, _, hstep_c⟩ := oneEpoch_contraction hG hα hε hnd x hx hr hposQ hactQ hemp
          (fun v hv ↦ hDb ⟨r, st.2.2.2⟩ List.mem_cons_self v hv)
        have htail_c := hi.prod_le rfl Db fun ep hep ↦ hDb ep (List.mem_cons_of_mem _ hep)
        have hprod_nn : 0 ≤ ((runEp G (fun _ ↦ 1) ε α n st.2.2.1 st.1 st.2.1).epochs.map
            fun ep ↦ 1 - α / (α + Db) * epEta G α ep).prod := List.prod_nonneg fun z hz ↦ by
          rcases List.mem_map.mp hz with ⟨ep, hep, rfl⟩
          obtain ⟨⟨u₁, hu₁⟩, hSI₁, h0₁, hle₁⟩ := hi.ep_ok ep hep
          have hDb_pos : 0 < Db := lt_of_lt_of_le (G.hasPosDegrees_iff.mp hG u₁)
            (hDb ep (List.mem_cons_of_mem _ hep) u₁ (hSI₁ hu₁))
          have hdiv : α / (α + Db) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith [mul_le_mul hdiv hle₁ h0₁.le zero_le_one]
        exact (htail_c.trans (mul_le_mul_of_nonneg_left hstep_c hprod_nn)).trans
          (le_of_eq (by ring))

private lemma fpScaled_props (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε)
    (hs : ∀ v, 0 < sScale v) (s : V) : let out := fifoPushUnnormScaled G sScale ε α s
    scaledOp G sScale α *ᵥ out.x + α • out.r = initRes 1 s ∧
      (∀ v, 0 ≤ out.x v) ∧ (∀ v, 0 ≤ out.r v) ∧ (∀ v, out.r v < ε * (G.degree v : ℝ)) ∧
      (∀ ep ∈ out.epochs, ep.activeSet.Nonempty ∧ ep.activeSet ⊆ vecSupport ep.resBefore ∧
        0 < epEta G α ep ∧ epEta G α ep ≤ 1) ∧
      (sScale = (fun _ ↦ 1) → ∀ Db : ℝ,
        (∀ ep ∈ out.epochs, ∀ v ∈ vecSupport ep.resBefore, G.weightedDeg v ≤ Db) →
        (∑ v : V, out.r v) ≤
          (1 / α) * (out.epochs.map fun ep ↦ 1 - (α / (α + Db)) * epEta G α ep).prod) ∧
      (sScale = (fun _ ↦ 1) → out.epochs ≠ [] → ActivePushLB G ε α out.x out.r) := by
  classical
  have hi := runEpochsAux_props (G := G) (sScale := sScale) (ε := ε) hG hα hε hs
    (fifoFuel G sScale ε α) [s] 0 (initRes (1 / α) s) (List.nodup_singleton s) (fun _ ↦ le_rfl)
    (fun v ↦ by by_cases h : v = s <;> simp [h, initRes_self, initRes_ne, hα.le])
    (fun v hv ↦ by rw [List.mem_singleton.mp hv, initRes_self]; positivity) fun v hv ↦ by
      by_contra hvs; rw [List.mem_singleton] at hvs; rw [initRes_ne _ hvs] at hv
      linarith [mul_pos hε (degPos hG v)]
  have hlin' : scaledOp G sScale α *ᵥ (fifoPushUnnormScaled G sScale ε α s).x +
      α • (fifoPushUnnormScaled G sScale ε α s).r = initRes 1 s := by
    rw [fifoPushUnnormScaled, hi.lin, mulVec_zero, zero_add]; ext v; by_cases h : v = s
    · subst h; simp [initRes_self, mul_inv_cancel₀ (ne_of_gt hα)]
    · simp [initRes_ne _ h]
  have hterm' : ∀ v, (fifoPushUnnormScaled G sScale ε α s).r v < ε * (G.degree v : ℝ) := by
    rcases hi.term with hlt | ⟨_, hsum⟩; · exact hlt
    · exfalso; set δ := α * ε / (α + maxSDeg G sScale)
      have hδ : 0 < δ := div_pos (mul_pos hα hε)
        (add_pos_of_pos_of_nonneg hα ((Finset.le_fold_max 0).mpr (Or.inl le_rfl)))
      have hgt : 1 / α < (fifoFuel G sScale ε α : ℝ) * δ :=
        (div_lt_iff₀ hδ).mp (by push_cast [fifoFuel]; exact Nat.lt_floor_add_one _)
      have hnn : 0 ≤ ∑ v : V, (fifoPushUnnormScaled G sScale ε α s).r v :=
        Finset.sum_nonneg fun v _ ↦ hi.r_nn v
      dsimp only [fifoPushUnnormScaled] at hnn; rw [sum_initRes] at hsum; linarith
  refine ⟨hlin', hi.x_nn, hi.r_nn, hterm', hi.ep_ok, fun hsc Db hDb ↦ ?_,
    fun hsc hne ↦ hi.act_init hsc s (fun v hvs ↦ initRes_ne _ hvs) hne⟩
  have hp := hi.prod_le hsc Db hDb; rw [sum_initRes, mul_comm] at hp; exact hp
end Invariants

/-! ### Exported linear invariants and residual bounds (`main.tex:403`, `appendix.tex:547`) -/
section ExportedBounds
variable {V : Type*} [Fintype V] {G : EdgeWeightedGraph V} {sScale : V → ℝ} {ε α : ℝ}

/-- Vector linear invariant `(α I + ℒ S⁻¹)⁻¹ e_s = x_{s,ε} + α (α I + ℒ S⁻¹)⁻¹ r_{s,ε}`. -/
theorem basicKernelUnnormScaled_mulVec_single_eq [DecidableEq V] (hG : G.HasPosDegrees)
    (hs : ∀ u, 0 < sScale u) (hα : 0 < α) (hε : 0 < ε) (s : V) :
    G.basicKernelUnnormScaled α sScale *ᵥ Pi.single s 1 =
      (fifoPushUnnormScaled G sScale ε α s).x +
        α • (G.basicKernelUnnormScaled α sScale *ᵥ (fifoPushUnnormScaled G sScale ε α s).r) := by
  have hlin := (fpScaled_props hG hα hε hs s).1
  have hsin : initRes (1 : ℝ) s = Pi.single s 1 := by
    ext v; by_cases h : v = s <;> simp [h, initRes_self, initRes_ne]
  rw [hsin] at hlin
  have hlin' : (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag sScale) *ᵥ
      (fifoPushUnnormScaled G sScale ε α s).x +
      α • (fifoPushUnnormScaled G sScale ε α s).r = Pi.single s 1 := by
    dsimp only [scaledOp] at hlin; convert hlin
  rw [← hlin', mulVec_add, mulVec_smul, mulVec_mulVec, G.basicKernelUnnormScaled_mul hα hs,
    one_mulVec]
/-- Entrywise nonnegativity of `fifoPushUnnormScaledEstMat`. -/
theorem fifoPushUnnormScaledEstMat_nonneg (hG : G.HasPosDegrees) (hs : ∀ u, 0 < sScale u)
    (hα : 0 < α) (hε : 0 < ε) (i s : V) : 0 ≤ fifoPushUnnormScaledEstMat G sScale ε α i s :=
  (fpScaled_props hG hα hε hs s).2.1 i
/-- Entrywise nonnegativity of `fifoPushUnnormScaledResMat`. -/
theorem fifoPushUnnormScaledResMat_nonneg (hG : G.HasPosDegrees) (hs : ∀ u, 0 < sScale u)
    (hα : 0 < α) (hε : 0 < ε) (i s : V) : 0 ≤ fifoPushUnnormScaledResMat G sScale ε α i s :=
  (fpScaled_props hG hα hε hs s).2.2.1 i
/-- Strict termination threshold bound `R_ε(i, s) < ε d_i` for `fifoPushUnnormScaledResMat`. -/
theorem fifoPushUnnormScaledResMat_lt (hG : G.HasPosDegrees) (hs : ∀ u, 0 < sScale u)
    (hα : 0 < α) (hε : 0 < ε) (i s : V) :
    fifoPushUnnormScaledResMat G sScale ε α i s < ε * (G.degree i : ℝ) :=
  (fpScaled_props hG hα hε hs s).2.2.2.1 i
/-- Matrix invariant `(α I + ℒ S⁻¹)⁻¹ = X_ε + α (α I + ℒ S⁻¹)⁻¹ R_ε` (`appendix.tex:547`). -/
theorem basicKernelUnnormScaled_eq_estMat_add_resMat (hG : G.HasPosDegrees)
    (hs : ∀ u, 0 < sScale u) (hα : 0 < α) (hε : 0 < ε) : G.basicKernelUnnormScaled α sScale =
      fifoPushUnnormScaledEstMat G sScale ε α +
        α • (G.basicKernelUnnormScaled α sScale * fifoPushUnnormScaledResMat G sScale ε α) := by
  classical
  ext i s; have hcol := congr_fun (basicKernelUnnormScaled_mulVec_single_eq hG hs hα hε s) i
  rw [mulVec_single_one, col_apply] at hcol
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol
/-- Vector linear invariant `X_ℒ e_s = x_{s,ε} + α X_ℒ r_{s,ε}` (`thm:local-convergence-2`). -/
theorem basicKernelUnnorm_mulVec_single_eq [DecidableEq V] (hG : G.HasPosDegrees) (hα : 0 < α)
    (hε : 0 < ε) (s : V) : G.basicKernelUnnorm α *ᵥ Pi.single s 1 = (fifoPushUnnorm G ε α s).x +
      α • (G.basicKernelUnnorm α *ᵥ (fifoPushUnnorm G ε α s).r) := by
  rw [← G.basicKernelUnnormScaled_one α, fifoPushUnnorm_def]
  exact basicKernelUnnormScaled_mulVec_single_eq hG (fun _ ↦ one_pos) hα hε s
/-- Matrix linear invariant `X_ℒ = X_ε + α X_ℒ R_ε` (`appendix.tex:547`). -/
theorem basicKernelUnnorm_eq_estMat_add_resMat (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε) :
    G.basicKernelUnnorm α =
      fifoPushUnnormEstMat G ε α + α • (G.basicKernelUnnorm α * fifoPushUnnormResMat G ε α) := by
  rw [← G.basicKernelUnnormScaled_one α]
  exact basicKernelUnnormScaled_eq_estMat_add_resMat hG (fun _ ↦ one_pos) hα hε
/-- Entrywise nonnegativity `0 ≤ X_ε(i, s)` for Type-`ℒ` `FIFOPush`. -/
theorem fifoPushUnnormEstMat_nonneg (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε) (i s : V) :
    0 ≤ fifoPushUnnormEstMat G ε α i s :=
  fifoPushUnnormScaledEstMat_nonneg hG (fun _ ↦ one_pos) hα hε i s
/-- Entrywise nonnegativity `0 ≤ R_ε(i, s)` for Type-`ℒ` `FIFOPush` (`main.tex:403`). -/
theorem fifoPushUnnormResMat_nonneg (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε) (i s : V) :
    0 ≤ fifoPushUnnormResMat G ε α i s :=
  fifoPushUnnormScaledResMat_nonneg hG (fun _ ↦ one_pos) hα hε i s
/-- Strict termination threshold bound `R_ε(i, s) < ε d_i` for Type-`ℒ` `FIFOPush`. -/
theorem fifoPushUnnormResMat_lt (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε) (i s : V) :
    fifoPushUnnormResMat G ε α i s < ε * (G.degree i : ℝ) :=
  fifoPushUnnormScaledResMat_lt hG (fun _ ↦ one_pos) hα hε i s
end ExportedBounds

/-! ### Local convergence theorems (`thm:local-convergence-2`) -/
section LocalConvergenceTheorems
variable {V : Type*} [Fintype V] {G : EdgeWeightedGraph V} {ε α : ℝ}

private lemma le_localMaxDeg_of_mem :
    ∀ {l : List (FIFOPushUnnormEpoch V)} {ep : FIFOPushUnnormEpoch V}, ep ∈ l → ∀ {v : V},
      v ∈ vecSupport ep.resBefore → G.weightedDeg v ≤
        l.foldr (fun e acc ↦ (vecSupport e.resBefore).fold max acc G.weightedDeg) 0
  | [], _, h, _, _ => by cases h
  | _ :: _, _, hep, v, hv => by
    simp only [List.foldr_cons]; exact (List.mem_cons.mp hep).elim
      (fun h ↦ (Finset.le_fold_max _).mpr (Or.inr ⟨v, h ▸ hv, le_rfl⟩))
      fun hm ↦ (Finset.le_fold_max _).mpr (Or.inl (le_localMaxDeg_of_mem hm hv))
private lemma list_prod_one_sub_le_exp_neg_sum :
    ∀ {l : List ℝ}, (∀ z ∈ l, 0 ≤ 1 - z) → (l.map (1 - ·)).prod ≤ Real.exp (-l.sum)
  | [], _ => by simp
  | z :: _, hz => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, neg_add, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-z)]) (list_prod_one_sub_le_exp_neg_sum
      fun w hw ↦ hz w (List.mem_cons_of_mem z hw)) (List.prod_nonneg fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; exact hz w (List.mem_cons_of_mem z hw))
      (Real.exp_pos _).le

/-- `FIFOPush` executes at least one active epoch iff `ε d_s ≤ 1 / α`. -/
theorem fifoPushUnnorm_epochs_pos_iff (s : V) :
    1 ≤ (fifoPushUnnorm G ε α s).epochs.length ↔ ε * (G.degree s : ℝ) ≤ 1 / α := by
  classical
  change 1 ≤ (runEp G (fun _ ↦ 1) ε α
    (fifoFuel G (fun _ ↦ 1) ε α) [s] 0 (initRes (1 / α) s)).epochs.length ↔ _
  rw [show fifoFuel G (fun _ ↦ 1) ε α = Nat.floor ((1 / α) /
    (α * ε / (α + maxSDeg G (fun _ ↦ 1)))) + 1 from rfl, runEp]
  by_cases hlt : initRes (1 / α) s s < ε * (G.degree s : ℝ)
  · have hst : epLoop G (fun _ ↦ 1) ε α [s] [] 0 (initRes (1 / α) s) =
        (0, initRes (1 / α) s, [], ∅) := by
      simp only [epLoop, ite_eq_left_iff]; exact fun h ↦ absurd hlt h
    simp only [hst, ↓reduceIte, List.length_nil]; rw [initRes_self] at hlt
    constructor <;> intro h <;> linarith
  · have hst : epLoop G (fun _ ↦ 1) ε α [s] [] 0 (initRes (1 / α) s) =
        (pEst G (fun _ ↦ 1) α 0 (initRes (1 / α) s) s, pRes G (fun _ ↦ 1) α
          (initRes (1 / α) s) s, pQNext G s [] [], {s}) := by
      dsimp only [epLoop]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; rfl
    simp only [hst, Finset.singleton_ne_empty, ↓reduceIte, List.length_cons]
    rw [initRes_self] at hlt; constructor <;> intro h <;> linarith
/-- Every active epoch of Type-`ℒ` `FIFOPush` has local convergence factor `η_t ∈ (0, 1]`. -/
theorem fifoPushUnnormEpochEta_mem_Ioc (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε)
    (s : V) {ep : FIFOPushUnnormEpoch V} (hep : ep ∈ (fifoPushUnnorm G ε α s).epochs) :
    fifoPushUnnormEpochEta G α ep ∈ Set.Ioc 0 1 :=
  let h := (fpScaled_props (G := G) (sScale := fun _ ↦ 1) (ε := ε) hG hα hε
    (fun _ ↦ one_pos) s).2.2.2.2.1 ep hep; ⟨h.2.2.1, h.2.2.2⟩
/-- Active-neighbor residual lower bound (`inequ:lower-bound-r-2`, `appendix.tex:470-475`). -/
theorem exists_active_neighbor_of_mem_vecSupport_res (hG : G.HasPosDegrees) (hα : 0 < α)
    (hε : 0 < ε) {s : V} (hT : 1 ≤ (fifoPushUnnorm G ε α s).epochs.length) :
    (vecSupport (fifoPushUnnorm G ε α s).r).Nonempty ∧
      ∀ v ∈ vecSupport (fifoPushUnnorm G ε α s).r, ∃ u ∈ G.neighborFinset v,
        u ∈ vecSupport (fifoPushUnnorm G ε α s).x ∧ ε * (G.degree u : ℝ) * G.weight u v /
          (α + G.weightedDeg u) ≤ (fifoPushUnnorm G ε α s).r v := by
  have hp := fpScaled_props (G := G) (sScale := fun _ ↦ 1) (ε := ε) hG hα hε (fun _ ↦ one_pos) s
  obtain ⟨⟨v₀, hv₀⟩, hall⟩ := hp.2.2.2.2.2.2 rfl (List.length_pos_iff.mp hT)
  refine ⟨⟨v₀, (mem_vecSupport_iff _ v₀).mpr (ne_of_gt hv₀)⟩, fun v hv ↦ ?_⟩
  obtain ⟨u, hu_nbr, hxu, hub⟩ :=
    hall v (lt_of_le_of_ne (hp.2.2.1 v) ((mem_vecSupport_iff _ v).mp hv).symm)
  exact ⟨u, hu_nbr, (mem_vecSupport_iff _ u).mpr (ne_of_gt hxu), hub⟩

private lemma locConv_of_deg {Db : ℝ} (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε) {s : V}
    (hT : 1 ≤ (fifoPushUnnorm G ε α s).epochs.length)
    (hDb : ∀ ep ∈ (fifoPushUnnorm G ε α s).epochs,
      ∀ v ∈ vecSupport ep.resBefore, G.weightedDeg v ≤ Db)
    {uOf : V → V} (huOf : ∀ v ∈ vecSupport (fifoPushUnnorm G ε α s).r,
      uOf v ∈ G.neighborFinset v ∧ ε * (G.degree (uOf v) : ℝ) * G.weight (uOf v) v /
        (α + G.weightedDeg (uOf v)) ≤ (fifoPushUnnorm G ε α s).r v)
    (hne_r : (vecSupport (fifoPushUnnorm G ε α s).r).Nonempty) :
    fifoPushUnnormTotalOps G ε α s ≤
      (fifoPushUnnormAvgVol G ε α s * (α + Db) / (α * fifoPushUnnormAvgEta G ε α s)) *
        Real.log (fifoPushUnnormRepairedConst G α (fifoPushUnnorm G ε α s).r uOf / ε) := by
  set res := fifoPushUnnorm G ε α s; set T := (res.epochs.length : ℝ)
  set avgE := fifoPushUnnormAvgEta G ε α s; set C := fifoPushUnnormRepairedConst G α res.r uOf / ε
  set Sf := ∑ v ∈ vecSupport res.r,
    (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / (α + G.weightedDeg (uOf v))
  have hSf_pos : 0 < Sf := Finset.sum_pos (fun v hv ↦ div_pos (mul_pos (degPos hG _)
    ((G.adj_iff_weight_pos _ v).mp (G.graph.adj_symm
      ((G.mem_neighborFinset_iff v (uOf v)).mp (huOf v hv).1)))) (den_pos hα _)) hne_r
  have hr_lb : ε * Sf ≤ ∑ v : V, res.r v := by
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := vecSupport res.r) fun v ↦
      fifoPushUnnormResMat_nonneg hG hα hε v s)
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun v hv ↦ by
      rw [← mul_div_assoc, ← mul_assoc]; exact (huOf v hv).2
  obtain ⟨_, _, _, _, hep_all, hprod, _⟩ :=
    fpScaled_props (G := G) (sScale := fun _ ↦ 1) (ε := ε) hG hα hε (fun _ ↦ one_pos) s
  have hDb_pos : 0 < Db := by
    rcases hcons : res.epochs with _ | ⟨ep₀, _⟩; · simp [hcons] at hT
    · obtain ⟨⟨u₀, hu₀⟩, hSI₀, _⟩ := hep_all ep₀ (hcons ▸ List.mem_cons_self)
      exact lt_of_lt_of_le (G.hasPosDegrees_iff.mp hG u₀)
        (hDb ep₀ (hcons ▸ List.mem_cons_self) u₀ (hSI₀ hu₀))
  set zList := res.epochs.map fun ep ↦ (α / (α + Db)) * epEta G α ep
  have hz_le : ∀ z ∈ zList, 0 ≤ 1 - z := fun z hz ↦ by
    rcases List.mem_map.mp hz with ⟨ep, hep, rfl⟩; obtain ⟨_, _, h0, h1⟩ := hep_all ep hep
    have hdiv : α / (α + Db) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith [mul_le_mul hdiv h1 h0.le zero_le_one]
  have hexp_bound : ε * α * Sf ≤ Real.exp (-zList.sum) := by
    have hmap_eq : (res.epochs.map fun ep ↦ 1 - (α / (α + Db)) * epEta G α ep) =
        zList.map (1 - ·) := by simp [zList, List.map_map, Function.comp_def]
    have h1 := hr_lb.trans ((hprod rfl Db hDb).trans (mul_le_mul_of_nonneg_left
      (hmap_eq ▸ list_prod_one_sub_le_exp_neg_sum hz_le) (by positivity)))
    calc ε * α * Sf = α * (ε * Sf) := by ring
      _ ≤ α * ((1 / α) * Real.exp (-zList.sum)) := mul_le_mul_of_nonneg_left h1 hα.le
      _ = Real.exp (-zList.sum) := by field_simp [ne_of_gt hα]
  have hlog_ge : zList.sum ≤ Real.log C := by
    have hexp_le : Real.exp zList.sum ≤ C := by
      rw [show C = fifoPushUnnormRepairedConst G α res.r uOf / ε from rfl,
        fifoPushUnnormRepairedConst_def, div_div, le_div_iff₀ (mul_pos (mul_pos hα hSf_pos) hε)]
      calc Real.exp zList.sum * (α * Sf * ε) = Real.exp zList.sum * (ε * α * Sf) := by ring
        _ ≤ Real.exp zList.sum * Real.exp (-zList.sum) :=
              mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simpa using Real.log_le_log (Real.exp_pos _) hexp_le
  have hT_pos : 0 < T := Nat.cast_pos.mpr hT
  have hsum_z : zList.sum = (α / (α + Db)) * (T * avgE) := by
    have hm : zList.sum = (α / (α + Db)) * (res.epochs.map (epEta G α)).sum := by
      dsimp only [zList]
      induction res.epochs with | nil => simp | cons _ _ ih => simp [ih, mul_add]
    rw [hm]; simp only [avgE, T, fifoPushUnnormAvgEta_def]
    exact congrArg ((α / (α + Db)) * ·) (mul_div_cancel₀ _ (ne_of_gt hT_pos)).symm
  have hη_avg : 0 < avgE := by
    simp only [avgE, fifoPushUnnormAvgEta_def]
    rcases hcons : res.epochs with _ | ⟨ep₀, rest⟩; · simp [hcons] at hT
    · simp only [List.map_cons, List.sum_cons]
      have h0 := (hep_all ep₀ (hcons ▸ List.mem_cons_self)).2.2.1
      have hr_nn : 0 ≤ (rest.map (epEta G α)).sum := List.sum_nonneg fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
        exact (hep_all e (hcons ▸ List.mem_cons_of_mem _ he)).2.2.1.le
      exact div_pos (by linarith) (hcons ▸ hT_pos)
  have hT_bound : T ≤ ((α + Db) / (α * avgE)) * Real.log C := by
    rw [hsum_z] at hlog_ge; have hαD_pos : 0 < α + Db := by linarith
    have hle_mul : T * (α / (α + Db) * avgE) ≤ Real.log C := by linarith
    refine ((le_div_iff₀ (mul_pos (div_pos hα hαD_pos) hη_avg)).mpr hle_mul).trans (le_of_eq ?_)
    field_simp [ne_of_gt hα, ne_of_gt hη_avg, ne_of_gt hαD_pos]
  have hvol_nn : 0 ≤ fifoPushUnnormAvgVol G ε α s := div_nonneg (List.sum_nonneg fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact G.subsetVolume_nonneg _) hT_pos.le
  rw [show fifoPushUnnormTotalOps G ε α s = fifoPushUnnormAvgVol G ε α s * T from by
    rw [fifoPushUnnormAvgVol_def]; exact (div_mul_cancel₀ _ (ne_of_gt hT_pos)).symm]
  exact (mul_le_mul_of_nonneg_left hT_bound hvol_nn).trans (le_of_eq (by ring))

/-- Sharper repaired local linear convergence bound for Type-`ℒ` `FIFOPush`
(`thm:local-convergence-2`, `main.tex:405`, `appendix.tex:507`), using `max_{t, v ∈ ℐ_t} D_v`. -/
theorem fifoPushUnnorm_local_convergence_localMaxDeg (hG : G.HasPosDegrees) (hα : 0 < α)
    (hε : 0 < ε) {s : V} (hT : 1 ≤ (fifoPushUnnorm G ε α s).epochs.length) {uOf : V → V}
    (huOf : ∀ v ∈ vecSupport (fifoPushUnnorm G ε α s).r, uOf v ∈ G.neighborFinset v ∧
      ε * (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / (α + G.weightedDeg (uOf v)) ≤
        (fifoPushUnnorm G ε α s).r v) : fifoPushUnnormTotalOps G ε α s ≤
      (fifoPushUnnormAvgVol G ε α s * (α + fifoPushUnnormLocalMaxDeg G ε α s) /
        (α * fifoPushUnnormAvgEta G ε α s)) *
        Real.log (fifoPushUnnormRepairedConst G α (fifoPushUnnorm G ε α s).r uOf / ε) :=
  locConv_of_deg hG hα hε hT (fun _ hep _ hv ↦ le_localMaxDeg_of_mem hep hv) huOf
    (exists_active_neighbor_of_mem_vecSupport_res hG hα hε hT).1
/-- Repaired local linear convergence bound for Type-`ℒ` `FIFOPush` (`thm:local-convergence-2`,
`main.tex:405`, `appendix.tex:507`), stated with global `D_max`. -/
theorem fifoPushUnnorm_local_convergence (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε)
    {s : V} (hT : 1 ≤ (fifoPushUnnorm G ε α s).epochs.length) {uOf : V → V}
    (huOf : ∀ v ∈ vecSupport (fifoPushUnnorm G ε α s).r, uOf v ∈ G.neighborFinset v ∧
      ε * (G.degree (uOf v) : ℝ) * G.weight (uOf v) v / (α + G.weightedDeg (uOf v)) ≤
        (fifoPushUnnorm G ε α s).r v) : fifoPushUnnormTotalOps G ε α s ≤
      (fifoPushUnnormAvgVol G ε α s * (α + G.maxWeightedDeg) /
        (α * fifoPushUnnormAvgEta G ε α s)) *
        Real.log (fifoPushUnnormRepairedConst G α (fifoPushUnnorm G ε α s).r uOf / ε) :=
  locConv_of_deg hG hα hε hT (fun _ _ v _ ↦ G.weightedDeg_le_maxWeightedDeg v) huOf
    (exists_active_neighbor_of_mem_vecSupport_res hG hα hε hT).1
/-- Witness-free corollary of `fifoPushUnnorm_local_convergence` producing `uOf` from `1 ≤ T`. -/
theorem exists_uOf_fifoPushUnnorm_local_convergence (hG : G.HasPosDegrees) (hα : 0 < α)
    (hε : 0 < ε) {s : V} (hT : 1 ≤ (fifoPushUnnorm G ε α s).epochs.length) : ∃ uOf : V → V,
      (∀ v ∈ vecSupport (fifoPushUnnorm G ε α s).r, uOf v ∈ G.neighborFinset v ∧
        uOf v ∈ vecSupport (fifoPushUnnorm G ε α s).x) ∧ fifoPushUnnormTotalOps G ε α s ≤
        (fifoPushUnnormAvgVol G ε α s * (α + G.maxWeightedDeg) /
          (α * fifoPushUnnormAvgEta G ε α s)) *
          Real.log (fifoPushUnnormRepairedConst G α (fifoPushUnnorm G ε α s).r uOf / ε) := by
  classical
  obtain ⟨_, hex⟩ := exists_active_neighbor_of_mem_vecSupport_res hG hα hε hT
  let uOf : V → V := fun v ↦
    if hv : v ∈ vecSupport (fifoPushUnnorm G ε α s).r then Classical.choose (hex v hv) else v
  have hu : ∀ v ∈ vecSupport (fifoPushUnnorm G ε α s).r, uOf v ∈ G.neighborFinset v ∧
      uOf v ∈ vecSupport (fifoPushUnnorm G ε α s).x ∧ ε * (G.degree (uOf v) : ℝ) *
        G.weight (uOf v) v / (α + G.weightedDeg (uOf v)) ≤ (fifoPushUnnorm G ε α s).r v :=
    fun v hv ↦ by
      dsimp only [uOf]; simp only [hv, ↓reduceDIte]; exact Classical.choose_spec (hex v hv)
  exact ⟨uOf, fun v hv ↦ ⟨(hu v hv).1, (hu v hv).2.1⟩,
    fifoPushUnnorm_local_convergence hG hα hε hT fun v hv ↦ ⟨(hu v hv).1, (hu v hv).2.2⟩⟩
end LocalConvergenceTheorems

/-! ### Genuine-carrier `K_2` counterexample to the unscaled `C_{α,T}`
(`README.md#formalization-notes`) -/
/-- Canonical connected unit-weight complete graph `K_2` on `Fin 2`. -/
noncomputable def k2UnweightedGraph : EdgeWeightedGraph (Fin 2) :=
  EdgeWeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
theorem k2UnweightedGraph_def :
    k2UnweightedGraph = EdgeWeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) := by rfl
/-- `k2UnweightedGraph` is connected, unweighted, and has strictly positive degrees. -/
theorem k2UnweightedGraph_standing : k2UnweightedGraph.graph.Connected ∧
    k2UnweightedGraph.IsUnweighted ∧ k2UnweightedGraph.HasPosDegrees := by
  refine ⟨by rw [k2UnweightedGraph_def, EdgeWeightedGraph.ofSimpleGraph_graph]
             exact SimpleGraph.connected_top, EdgeWeightedGraph.isUnweighted_ofSimpleGraph _, ?_⟩
  rw [EdgeWeightedGraph.hasPosDegrees_iff]; intro u
  rw [k2UnweightedGraph_def, EdgeWeightedGraph.weightedDeg_eq_degree_of_isUnweighted _
    (EdgeWeightedGraph.isUnweighted_ofSimpleGraph _), EdgeWeightedGraph.degree_ofSimpleGraph]
  fin_cases u <;> simp
private noncomputable abbrev k2G := k2UnweightedGraph
private noncomputable abbrev k2Run := runEp k2G (fun _ ↦ 1) (9 / 10) (1 / 4)
private lemma k2_deg_and_weight : (∀ u : Fin 2, k2G.degree u = 1) ∧
    (∀ u : Fin 2, k2G.weightedDeg u = 1) ∧ k2G.maxWeightedDeg = 1 ∧ maxSDeg k2G (fun _ ↦ 1) = 1
    ∧ k2G.neighborFinset 0 = {1} ∧ k2G.neighborFinset 1 = {0} := by
  have hd : ∀ u : Fin 2, k2G.degree u = 1 := fun u ↦ by
    rw [k2G, k2UnweightedGraph_def, EdgeWeightedGraph.degree_ofSimpleGraph]; fin_cases u <;> decide
  have hwd : ∀ u : Fin 2, k2G.weightedDeg u = 1 := fun u ↦ by
    rw [k2G.weightedDeg_eq_degree_of_isUnweighted k2UnweightedGraph_standing.2.1, hd u]
    exact Nat.cast_one
  refine ⟨hd, hwd,
    le_antisymm (by rw [EdgeWeightedGraph.maxWeightedDeg_def, Finset.fold_max_le]
                    exact ⟨by norm_num, fun u _ ↦ (hwd u).le⟩)
      (hwd 0 ▸ k2G.weightedDeg_le_maxWeightedDeg 0),
    le_antisymm (by simp only [maxSDeg, Finset.fold_max_le, div_one]
                    exact ⟨by norm_num, fun u _ ↦ (hwd u).le⟩)
      (by have h := sDeg_le k2G (fun _ ↦ 1) 0; rwa [hwd 0, div_one] at h),
    by ext v; rw [EdgeWeightedGraph.mem_neighborFinset_iff, k2G, k2UnweightedGraph_def,
         EdgeWeightedGraph.ofSimpleGraph_graph]; fin_cases v <;> decide,
    by ext v; rw [EdgeWeightedGraph.mem_neighborFinset_iff, k2G, k2UnweightedGraph_def,
         EdgeWeightedGraph.ofSimpleGraph_graph]; fin_cases v <;> decide⟩
private lemma k2_run_step (n : ℕ) (p : Fin 2) (x : Fin 2 → ℝ) {q : ℝ} (hq : 9 / 10 ≤ q) :
    ∃ x', k2Run (n + 1) [p] x (initRes q p) =
      let tail := k2Run n [1 - p] x' (initRes (4 / 5 * q) (1 - p))
      ⟨tail.x, tail.r, ⟨initRes q p, {p}⟩ :: tail.epochs⟩ := by
  classical
  obtain ⟨hd, hwd, _, _, hnbr0, hnbr1⟩ := k2_deg_and_weight
  have hnot_lt : ¬ (initRes q p p < (9 / 10 : ℝ) * (k2G.degree p : ℝ)) := by
    rw [initRes_self, hd p, Nat.cast_one, mul_one]; linarith
  have hres : pRes k2G (fun _ ↦ 1) (1 / 4) (initRes q p) p = initRes (4 / 5 * q) (1 - p) := by
    ext v; dsimp only [pRes, initRes]; rw [hwd p]; fin_cases p <;> fin_cases v <;>
      simp [k2G, k2UnweightedGraph_def, EdgeWeightedGraph.ofSimpleGraph_weight_apply] <;> ring
  have hq_next : pQNext k2G p [] [] = [1 - p] := by
    fin_cases p <;> simp [pQNext, hnbr0, hnbr1, Finset.toList_singleton]
  have hepoch : epLoop k2G (fun _ ↦ 1) (9 / 10) (1 / 4) [p] [] x (initRes q p) =
      (pEst k2G (fun _ ↦ 1) (1 / 4) x (initRes q p) p,
        initRes (4 / 5 * q) (1 - p), [1 - p], {p}) := by
    rw [epLoop, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt, hres, hq_next]; rfl
  refine ⟨pEst k2G (fun _ ↦ 1) (1 / 4) x (initRes q p) p, ?_⟩
  rw [k2Run, runEp, hepoch]; simp only [Finset.singleton_ne_empty, ↓reduceIte]
private lemma k2_run_inactive (p : Fin 2) (x : Fin 2 → ℝ) {q : ℝ} (hq : q < 9 / 10) (m : ℕ) :
    k2Run (m + 1) [p] x (initRes q p) = ⟨x, initRes q p, []⟩ := by
  classical
  have hlt : initRes q p p < (9 / 10 : ℝ) * (k2G.degree p : ℝ) := by
    rw [initRes_self, k2_deg_and_weight.1 p, Nat.cast_one, mul_one]; exact hq
  have hepoch : epLoop k2G (fun _ ↦ 1) (9 / 10) (1 / 4) [p] [] x (initRes q p) =
      (x, initRes q p, [], ∅) := by rw [epLoop, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; rfl
  rw [k2Run, runEp, hepoch]; simp only [↓reduceIte]
private lemma k2_run_n (k m : ℕ) : ∀ (p : Fin 2) (x : Fin 2 → ℝ) (q : ℝ),
    (∀ i < k, (9 / 10 : ℝ) ≤ (4 / 5 : ℝ) ^ i * q) → (4 / 5 : ℝ) ^ k * q < 9 / 10 →
    let out := k2Run (m + k + 1) [p] x (initRes q p)
    out.r = initRes ((4 / 5 : ℝ) ^ k * q) (if k % 2 = 0 then p else 1 - p) ∧ out.epochs.length = k
      ∧ ∀ ep ∈ out.epochs, ∃ (p' : Fin 2) (q' : ℝ), q' ≠ 0 ∧ ep = ⟨initRes q' p', {p'}⟩ := by
  induction k with
  | zero => intro p x q _ hlt
            simp only [Nat.add_zero, pow_zero, one_mul, Nat.zero_mod, ↓reduceIte] at hlt ⊢
            rw [k2_run_inactive p x hlt m]; simp
  | succ k ih =>
    intro p x q hge hlt
    obtain ⟨x', hstep⟩ := k2_run_step (m + k + 1) p x (by simpa using hge 0 k.succ_pos)
    have hstep' : k2Run (m + (k + 1) + 1) [p] x (initRes q p) =
        let tail := k2Run (m + k + 1) [1 - p] x' (initRes (4 / 5 * q) (1 - p))
        ⟨tail.x, tail.r, ⟨initRes q p, {p}⟩ :: tail.epochs⟩ := by
      simpa [Nat.add_assoc, Nat.add_left_comm] using hstep
    obtain ⟨hr, hlen, hep⟩ := ih (1 - p) x' (4 / 5 * q) (fun i hi ↦ by
      rw [← mul_assoc, mul_comm ((4 / 5 : ℝ) ^ i) (4 / 5), ← pow_succ']
      exact hge (i + 1) (Nat.succ_lt_succ hi)) (by rw [← mul_assoc,
      mul_comm ((4 / 5 : ℝ) ^ k) (4 / 5), ← pow_succ']; exact hlt)
    have hq0 : q ≠ 0 := by linarith [show (9 / 10 : ℝ) ≤ q by simpa using hge 0 k.succ_pos]
    rw [hstep']; dsimp only; refine ⟨?_, by rw [List.length_cons, hlen], fun e he ↦
      (List.mem_cons.mp he).elim (fun h ↦ ⟨p, q, hq0, h⟩) (hep e)⟩
    rw [hr, ← mul_assoc, mul_comm ((4 / 5 : ℝ) ^ k) (4 / 5), ← pow_succ']; congr 1
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> fin_cases p <;> simp [Nat.add_mod, h]
private lemma list_map_one_sum {γ : Type*} (l : List γ) :
    (l.map fun _ ↦ (1 : ℝ)).sum = (l.length : ℝ) := by simp
/-- On the connected unweighted graph `K_2` with `α = 1 / 4 ∈ (0, 1)` and `ε = 9 / 10 ∈ (0, 1)`,
Type-`ℒ` `FIFOPush` executes `T = 7` active epochs (`R_T = 7`), whereas the unscaled bound in
`main.tex:405-409` and `appendix.tex:500-507` evaluates to `5 log(25 / 18) < 2 < 7 = R_T`. -/
theorem counterexample_unscaled_local_convergence_unnorm :
    let G := k2UnweightedGraph; let α : ℝ := 1 / 4; let ε : ℝ := 9 / 10; let s : Fin 2 := 0
    G.graph.Connected ∧ G.IsUnweighted ∧ G.HasPosDegrees ∧ α ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 1 ∧
      (fifoPushUnnorm G ε α s).epochs.length = 7 ∧ fifoPushUnnormTotalOps G ε α s = 7 ∧
      ∀ uOf : Fin 2 → Fin 2, (∀ v ∈ vecSupport (fifoPushUnnorm G ε α s).r,
        uOf v ∈ G.neighborFinset v) → (fifoPushUnnormAvgVol G ε α s * (α + G.maxWeightedDeg) /
          (α * fifoPushUnnormAvgEta G ε α s)) * Real.log (fifoPushUnnormPaperConst G α
            (vecSupport (fifoPushUnnorm G ε α s).r) uOf / ε) <
          fifoPushUnnormTotalOps G ε α s := by
  obtain ⟨hd, hwd, hmax, hsmax, _, hnbr1⟩ := k2_deg_and_weight
  have hfuel : fifoFuel k2G (fun _ ↦ 1) (9 / 10) (1 / 4) ≥ 8 := by
    simp only [fifoFuel, hsmax]
    have h7 : 7 ≤ Nat.floor ((1 / (1 / 4 : ℝ)) / ((1 / 4 : ℝ) * (9 / 10) / (1 / 4 + 1))) :=
      (Nat.le_floor_iff (by norm_num)).mpr (by norm_num); omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hfuel
  have hrun := k2_run_n 7 m 0 0 4 (fun i hi ↦ by
    have : i ≤ 6 := Nat.lt_succ_iff.mp hi; interval_cases i <;> norm_num) (by norm_num)
  have hfeq : fifoPushUnnorm k2G (9 / 10) (1 / 4) 0 = k2Run (m + 7 + 1) [0] 0 (initRes 4 0) := by
    dsimp only [fifoPushUnnorm, fifoPushUnnormScaled, k2Run]
    rw [hm, show (1 : ℝ) / (1 / 4) = 4 by norm_num, show m + 8 = m + 7 + 1 by omega]
  obtain ⟨hr_eq, hlen_eq, hep_form⟩ := hrun; rw [← hfeq] at hr_eq hlen_eq hep_form
  simp only [show (7 % 2 = 0) ↔ False by decide, ↓reduceIte] at hr_eq
  have htot : fifoPushUnnormTotalOps k2G (9 / 10) (1 / 4) 0 = 7 := by
    rw [fifoPushUnnormTotalOps_def, List.map_congr_left (g := fun _ ↦ (1 : ℝ)) fun ep hep ↦ by
      obtain ⟨p, _, _, rfl⟩ := hep_form ep hep; simp [EdgeWeightedGraph.subsetVolume_def, hd p],
      list_map_one_sum, hlen_eq]; norm_num
  have havgV : fifoPushUnnormAvgVol k2G (9 / 10) (1 / 4) 0 = 1 := by
    rw [fifoPushUnnormAvgVol_def, htot, hlen_eq]; norm_num
  have havgE : fifoPushUnnormAvgEta k2G (9 / 10) (1 / 4) 0 = 1 := by
    rw [fifoPushUnnormAvgEta_def, List.map_congr_left (g := fun _ ↦ (1 : ℝ)) fun ep hep ↦ by
      obtain ⟨p, q, hq, rfl⟩ := hep_form ep hep
      have hsp : vecSupport (initRes q p) = {p} := by
        ext v; by_cases h : v = p <;> simp [initRes_self, initRes_ne, h, hq]
      rw [fifoPushUnnormEpochEta_def, hsp]; simp only [Finset.sum_singleton, hd p, hwd p]
      norm_num, list_map_one_sum, hlen_eq]; norm_num
  refine ⟨k2UnweightedGraph_standing.1, k2UnweightedGraph_standing.2.1,
    k2UnweightedGraph_standing.2.2, by norm_num, by norm_num, hlen_eq, htot, fun uOf huOf ↦ ?_⟩
  have hsupp_r : vecSupport (fifoPushUnnorm k2G (9 / 10) (1 / 4) 0).r = {1} := by
    rw [hr_eq]; ext v; by_cases h : v = 1; · subst h; simp [initRes_self]
    · simp [initRes_ne _ h, h]
  have hu1 : uOf 1 = 0 := by simpa [hnbr1] using huOf 1 (by rw [hsupp_r]; simp)
  have hC : fifoPushUnnormPaperConst k2G (1 / 4)
      (vecSupport (fifoPushUnnorm k2G (9 / 10) (1 / 4) 0).r) uOf = 5 / 4 := by
    rw [fifoPushUnnormPaperConst_def, hsupp_r, Finset.sum_singleton, hu1, hd 0, hwd 0]
    simp [k2G, k2UnweightedGraph_def, EdgeWeightedGraph.ofSimpleGraph_weight_apply]; norm_num
  rw [havgV, hmax, havgE, hC, htot]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 / 4) / (9 / 10))]

/-! ### Computable rational evaluation bridge for concrete counterexamples -/

/-- Computable rational simulator for a single epoch of Type-`ℒ` `FIFOPush` (`sScale = 1`). -/
@[expose] def fifoPushUnnormEpochQ {V : Type*} [DecidableEq V] (W : V → V → ℚ) (deg : V → ℕ)
    (wDeg : V → ℚ) (nbrs : V → List V) (ε α : ℚ) (normFn : (V → ℚ) → (V → ℚ)) :
    List V → List V → (V → ℚ) → (V → ℚ) → (V → ℚ) × (V → ℚ) × List V × Bool
  | [], nQ, x, r => (x, r, nQ, false)
  | u :: rQ, nQ, x, r =>
      if r u < ε * (deg u : ℚ) then fifoPushUnnormEpochQ W deg wDeg nbrs ε α normFn rQ nQ x r
      else
        let den := α + wDeg u
        let x' := normFn fun v ↦ if v = u then x u + α * r u / den else x v
        let r' := normFn fun v ↦ if v = u then 0 else r v + r u * W v u / den
        let nQ' := nQ ++ (nbrs u).filter fun v ↦ v ∉ rQ ∧ v ∉ nQ
        let res := fifoPushUnnormEpochQ W deg wDeg nbrs ε α normFn rQ nQ' x' r'
        (res.1, res.2.1, res.2.2.1, true)

/-- Multi-epoch computable rational simulator for Type-`ℒ` `FIFOPush`, returning `some (x, r)`
once an inactive epoch is reached within `fuel` epochs. -/
@[expose] def fifoPushUnnormRunQ {V : Type*} [DecidableEq V] (W : V → V → ℚ) (deg : V → ℕ)
    (wDeg : V → ℚ) (nbrs : V → List V) (ε α : ℚ) (normFn : (V → ℚ) → (V → ℚ)) :
    ℕ → List V → (V → ℚ) → (V → ℚ) → Option ((V → ℚ) × (V → ℚ))
  | 0, _, _, _ => none
  | fuel + 1, cQ, x, r =>
      let st := fifoPushUnnormEpochQ W deg wDeg nbrs ε α normFn cQ [] x r
      if st.2.2.2 then fifoPushUnnormRunQ W deg wDeg nbrs ε α normFn fuel st.2.2.1 st.1 st.2.1
      else some (x, r)

private lemma epLoop_eq_of_epochQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : EdgeWeightedGraph V} (W : V → V → ℚ) (deg : V → ℕ) (wDeg : V → ℚ) (nbrs : V → List V)
    (ε α : ℚ) (normFn : (V → ℚ) → (V → ℚ))
    (hW : ∀ u v, G.weight u v = (W u v : ℝ)) (hdeg : ∀ u, G.degree u = deg u)
    (hwDeg : ∀ u, G.weightedDeg u = (wDeg u : ℝ))
    (hnbr : ∀ u, (G.neighborFinset u).toList = nbrs u) (hnorm : ∀ f, normFn f = f) :
    ∀ (rQ nQ : List V) (xQ rQ0 : V → ℚ) (x r : V → ℝ),
      (∀ v, x v = (xQ v : ℝ)) → (∀ v, r v = (rQ0 v : ℝ)) →
      let st := epLoop G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) rQ nQ x r
      let stQ := fifoPushUnnormEpochQ W deg wDeg nbrs ε α normFn rQ nQ xQ rQ0
      (∀ v, st.1 v = (stQ.1 v : ℝ)) ∧ (∀ v, st.2.1 v = (stQ.2.1 v : ℝ)) ∧
        st.2.2.1 = stQ.2.2.1 ∧ (st.2.2.2 = ∅ ↔ stQ.2.2.2 = false)
  | [], _, xQ, rQ0, _, _, hx, hr => by
      simp [epLoop, fifoPushUnnormEpochQ, hx, hr]
  | u :: rQ, nQ, xQ, rQ0, x, r, hx, hr => by
      classical
      have hcond : r u < (ε : ℝ) * (G.degree u : ℝ) ↔ rQ0 u < ε * (deg u : ℚ) := by
        rw [hr u, hdeg u]; exact_mod_cast Iff.rfl
      simp only [epLoop, fifoPushUnnormEpochQ]
      by_cases hlt : rQ0 u < ε * (deg u : ℚ)
      · have hltR : r u < (ε : ℝ) * (G.degree u : ℝ) := hcond.mpr hlt
        simp only [hlt, ↓reduceIte, hltR]
        exact epLoop_eq_of_epochQ W deg wDeg nbrs ε α normFn hW hdeg hwDeg hnbr hnorm
          rQ nQ xQ rQ0 x r hx hr
      · have hltR : ¬ (r u < (ε : ℝ) * (G.degree u : ℝ)) := fun h ↦ hlt (hcond.mp h)
        simp only [hlt, ↓reduceIte, hltR]
        have hx' : ∀ v, pEst G (fun _ ↦ 1) (α : ℝ) x r u v =
            ((normFn fun w ↦
              if w = u then xQ u + α * rQ0 u / (α + wDeg u) else xQ w) v : ℝ) :=
          fun v ↦ by
            rw [hnorm]; dsimp only [pEst]; split_ifs with hvu
            · rw [hx u, hr u, hwDeg u, div_one]; push_cast; rfl
            · rw [hx v]
        have hr' : ∀ v, pRes G (fun _ ↦ 1) (α : ℝ) r u v =
            ((normFn fun w ↦
              if w = u then 0 else rQ0 w + rQ0 u * W w u / (α + wDeg u)) v : ℝ) :=
          fun v ↦ by
            rw [hnorm]; dsimp only [pRes]; split_ifs with hvu
            · push_cast; rfl
            · rw [hr v, hr u, hW v u, hwDeg u, div_one, div_one]; push_cast; rfl
        have hq' : pQNext G u rQ nQ = nQ ++ (nbrs u).filter fun v ↦ v ∉ rQ ∧ v ∉ nQ := by
          simp only [pQNext, hnbr u]; congr 1; apply List.filter_congr; intro v _; simp
        have ih := epLoop_eq_of_epochQ W deg wDeg nbrs ε α normFn hW hdeg hwDeg hnbr hnorm rQ
          (nQ ++ (nbrs u).filter fun v ↦ v ∉ rQ ∧ v ∉ nQ)
          (normFn fun w ↦ if w = u then xQ u + α * rQ0 u / (α + wDeg u) else xQ w)
          (normFn fun w ↦ if w = u then 0 else rQ0 w + rQ0 u * W w u / (α + wDeg u))
          (pEst G (fun _ ↦ 1) (α : ℝ) x r u) (pRes G (fun _ ↦ 1) (α : ℝ) r u) hx' hr'
        refine ⟨hq' ▸ ih.1, hq' ▸ ih.2.1, hq' ▸ ih.2.2.1, ?_⟩
        simp

private lemma runEp_eq_of_runQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : EdgeWeightedGraph V} (W : V → V → ℚ) (deg : V → ℕ) (wDeg : V → ℚ) (nbrs : V → List V)
    (ε α : ℚ) (normFn : (V → ℚ) → (V → ℚ))
    (hW : ∀ u v, G.weight u v = (W u v : ℝ)) (hdeg : ∀ u, G.degree u = deg u)
    (hwDeg : ∀ u, G.weightedDeg u = (wDeg u : ℝ))
    (hnbr : ∀ u, (G.neighborFinset u).toList = nbrs u) (hnorm : ∀ f, normFn f = f) :
    ∀ (fuelQ fuelR : ℕ) (cQ : List V) (xQ rQ0 : V → ℚ) (x r : V → ℝ) (xOut rOut : V → ℚ),
      (∀ v, x v = (xQ v : ℝ)) → (∀ v, r v = (rQ0 v : ℝ)) →
      (runEp G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) fuelR cQ x r).epochs.length < fuelR →
      fifoPushUnnormRunQ W deg wDeg nbrs ε α normFn fuelQ cQ xQ rQ0 = some (xOut, rOut) →
      (∀ v, (runEp G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) fuelR cQ x r).x v = (xOut v : ℝ)) ∧
        (∀ v, (runEp G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) fuelR cQ x r).r v = (rOut v : ℝ))
  | 0, _, _, _, _, _, _, _, _, _, _, _, hrun => by simp [fifoPushUnnormRunQ] at hrun
  | _ + 1, 0, _, _, _, _, _, _, _, _, _, hlen, _ => by omega
  | fuelQ + 1, fuelR + 1, cQ, xQ, rQ0, x, r, xOut, rOut, hx, hr, hlen, hrun => by
      classical
      have heq := epLoop_eq_of_epochQ W deg wDeg nbrs ε α normFn hW hdeg hwDeg hnbr hnorm
        cQ [] xQ rQ0 x r hx hr
      dsimp only at heq
      simp only [runEp, fifoPushUnnormRunQ] at hlen hrun ⊢
      by_cases hact : (fifoPushUnnormEpochQ W deg wDeg nbrs ε α normFn cQ [] xQ rQ0).2.2.2
      · have hne : (epLoop G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) cQ [] x r).2.2.2 ≠ ∅ := by
          intro hem; rw [heq.2.2.2.mp hem] at hact; exact Bool.false_ne_true hact
        simp only [hne, ↓reduceIte, List.length_cons] at hlen ⊢
        simp only [hact, ↓reduceIte] at hrun
        have hlt : (runEp G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) fuelR
            (epLoop G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) cQ [] x r).2.2.1
            (epLoop G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) cQ [] x r).1
            (epLoop G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) cQ [] x r).2.1).epochs.length < fuelR := by
          omega
        exact runEp_eq_of_runQ W deg wDeg nbrs ε α normFn hW hdeg hwDeg hnbr hnorm
          fuelQ fuelR _ _ _ _ _ xOut rOut heq.1 heq.2.1 (heq.2.2.1 ▸ hlt) (heq.2.2.1 ▸ hrun)
      · have hactF : (fifoPushUnnormEpochQ W deg wDeg nbrs ε α normFn cQ [] xQ rQ0).2.2.2 =
            false := Bool.eq_false_iff.mpr hact
        have hem : (epLoop G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) cQ [] x r).2.2.2 = ∅ :=
          heq.2.2.2.mpr hactF
        simp only [hem, ↓reduceIte]
        simp only [hactF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
          at hrun
        rcases hrun with ⟨rfl, rfl⟩
        exact ⟨hx, hr⟩

private lemma runEp_epochs_length_le {V : Type*} [Fintype V] {G : EdgeWeightedGraph V}
    {sScale : V → ℝ} {ε α : ℝ} :
    ∀ (n : ℕ) (cQ : List V) (x r : V → ℝ),
      (runEp G sScale ε α n cQ x r).epochs.length ≤ n
  | 0, _, _, _ => by simp [runEp]
  | n + 1, cQ, x, r => by
      classical
      simp only [runEp]
      split_ifs
      · simp
      · simpa using Nat.succ_le_succ (runEp_epochs_length_le n _ _ _)

private lemma runEp_epochs_length_lt_of_term {V : Type*} [Fintype V] {G : EdgeWeightedGraph V}
    {ε α : ℝ} (hG : G.HasPosDegrees) (hα : 0 < α) (hε : 0 < ε) (s : V) :
    (fifoPushUnnorm G ε α s).epochs.length < fifoFuel G (fun _ ↦ 1) ε α := by
  classical
  set fuel := fifoFuel G (fun _ ↦ 1) ε α
  have hle : (fifoPushUnnorm G ε α s).epochs.length ≤ fuel := by
    rw [fifoPushUnnorm_def, fifoPushUnnormScaled]; exact runEp_epochs_length_le _ _ _ _
  by_contra! hge
  have heq : (fifoPushUnnorm G ε α s).epochs.length = fuel := le_antisymm hle hge
  have hsum_step : ∀ (n : ℕ) (cQ : List V) (x r : V → ℝ), cQ.Nodup → (∀ v, 0 ≤ x v) →
      (∀ v, 0 ≤ r v) → (∀ v ∈ cQ, 0 < r v) → (∀ v, ε * (G.degree v : ℝ) ≤ r v → v ∈ cQ) →
      (runEp G (fun _ ↦ 1) ε α n cQ x r).epochs.length = n →
      (∑ v : V, (runEp G (fun _ ↦ 1) ε α n cQ x r).r v) +
          (n : ℝ) * (α * ε / (α + maxSDeg G (fun _ ↦ 1))) ≤ ∑ v : V, r v := by
    intro n; induction n with
    | zero => intro _ _ _ _ _ _ _ _ _; simp [runEp]
    | succ n ih =>
      intro cQ x r hnd hx hr hposQ hactQ hlen
      simp only [runEp] at hlen ⊢
      split_ifs at hlen ⊢ with hemp
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hl := epochLoop_props (G := G) (sScale := fun _ ↦ 1) (ε := ε) hG hα hε
        (fun _ ↦ one_pos) cQ [] x r hnd List.nodup_nil (fun _ h ↦ nomatch h) hx hr
        (fun _ h ↦ nomatch h) fun v hv ↦ Or.inl (hactQ v hv)
      have htail := ih _ _ _ hl.q_nd hl.x_nn hl.r_nn hl.q_pos hl.q_act hlen
      obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hd1 : (1 : ℝ) ≤ (G.degree u₀ : ℝ) := Nat.one_le_cast.mpr
        ((G.weightedDeg_pos_iff_degree_pos u₀).mp (G.hasPosDegrees_iff.mp hG u₀))
      have hden := sDen_pos (G := G) hα (fun _ ↦ one_pos) u₀
      have hterm_u₀ : α * ε / (α + maxSDeg G (fun _ ↦ 1)) ≤
          ε * (α * (G.degree u₀ : ℝ) / (α + G.weightedDeg u₀ / 1)) := by
        refine (div_le_div_of_nonneg_left (mul_nonneg hα.le hε.le) hden
          (add_le_add_right (sDeg_le G (fun _ ↦ 1) u₀) α)).trans ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (by nlinarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg hα.le hε.le)]) hden.le
      have hsum_ge := Finset.single_le_sum (f := fun u ↦ α * (G.degree u : ℝ) /
        (α + G.weightedDeg u / 1)) (fun u _ ↦ div_nonneg (mul_nonneg hα.le
        (Nat.cast_nonneg _)) (sDen_pos hα (fun _ ↦ one_pos) u).le) hu₀
      have hpop := hterm_u₀.trans ((mul_le_mul_of_nonneg_left hsum_ge hε.le).trans hl.pop_eps)
      push_cast; linarith
  have hsum := hsum_step fuel [s] 0 (initRes (1 / α) s) (List.nodup_singleton s) (fun _ ↦ le_rfl)
    (fun v ↦ by by_cases h : v = s <;> simp [h, initRes_self, initRes_ne, hα.le])
    (fun v hv ↦ by rw [List.mem_singleton.mp hv, initRes_self]; positivity)
    (fun v hv ↦ by
      by_contra hvs; rw [List.mem_singleton] at hvs; rw [initRes_ne _ hvs] at hv
      linarith [mul_pos hε (degPos hG v)]) (by simpa [fifoPushUnnorm_def, fifoPushUnnormScaled]
        using heq)
  set δ := α * ε / (α + maxSDeg G (fun _ ↦ 1))
  have hδ : 0 < δ := div_pos (mul_pos hα hε)
    (add_pos_of_pos_of_nonneg hα ((Finset.le_fold_max 0).mpr (Or.inl le_rfl)))
  have hgt : 1 / α < (fuel : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (by push_cast [fuel, fifoFuel]; exact Nat.lt_floor_add_one _)
  have hnn : 0 ≤ ∑ v : V, (runEp G (fun _ ↦ 1) ε α fuel [s] 0 (initRes (1 / α) s)).r v :=
    Finset.sum_nonneg fun v _ ↦ by
      simpa [fifoPushUnnorm_def, fifoPushUnnormScaled] using
        fifoPushUnnormResMat_nonneg hG hα hε v s
  rw [sum_initRes] at hsum; linarith

/-- Exact evaluation bridge identifying `fifoPushUnnorm` on rational-weighted graphs with the
computable simulator `fifoPushUnnormRunQ`. -/
theorem fifoPushUnnorm_eq_of_runQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : EdgeWeightedGraph V} (hG : G.HasPosDegrees)
    {W : V → V → ℚ} {deg : V → ℕ} {wDeg : V → ℚ} {nbrs : V → List V}
    {ε α : ℚ} (hα : 0 < (α : ℝ)) (hε : 0 < (ε : ℝ))
    (normFn : (V → ℚ) → (V → ℚ))
    (hW : ∀ u v, G.weight u v = (W u v : ℝ)) (hdeg : ∀ u, G.degree u = deg u)
    (hwDeg : ∀ u, G.weightedDeg u = (wDeg u : ℝ))
    (hnbr : ∀ u, (G.neighborFinset u).toList = nbrs u) (hnorm : ∀ f, normFn f = f)
    (fuel : ℕ) (s : V) {xOut rOut : V → ℚ}
    (hrun : fifoPushUnnormRunQ W deg wDeg nbrs ε α normFn fuel [s] 0
      (fun v ↦ if v = s then 1 / α else 0) = some (xOut, rOut)) :
    (∀ v, (fifoPushUnnorm G (ε : ℝ) (α : ℝ) s).x v = (xOut v : ℝ)) ∧
      (∀ v, (fifoPushUnnorm G (ε : ℝ) (α : ℝ) s).r v = (rOut v : ℝ)) := by
  classical
  have hx0 : ∀ v, (0 : V → ℝ) v = (((0 : V → ℚ) v) : ℝ) := fun _ ↦ by simp
  have hr0 : ∀ v, initRes (1 / (α : ℝ)) s v = (((fun w ↦ if w = s then 1 / α else 0) v) : ℝ) :=
    fun v ↦ by by_cases h : v = s <;> simp [initRes_self, initRes_ne, h]
  have hlt : (runEp G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) (fifoFuel G (fun _ ↦ 1) (ε : ℝ) (α : ℝ))
      [s] 0 (initRes (1 / (α : ℝ)) s)).epochs.length <
      fifoFuel G (fun _ ↦ 1) (ε : ℝ) (α : ℝ) := by
    simpa [fifoPushUnnorm_def, fifoPushUnnormScaled] using
      runEp_epochs_length_lt_of_term hG hα hε s
  simpa [fifoPushUnnorm_def, fifoPushUnnormScaled] using
    runEp_eq_of_runQ W deg wDeg nbrs ε α normFn hW hdeg hwDeg hnbr hnorm fuel
      (fifoFuel G (fun _ ↦ 1) (ε : ℝ) (α : ℝ)) [s] 0
      (fun v ↦ if v = s then 1 / α else 0) 0 (initRes (1 / (α : ℝ)) s) xOut rOut
      hx0 hr0 hlt hrun
end Papers.arxiv_2305_16257

