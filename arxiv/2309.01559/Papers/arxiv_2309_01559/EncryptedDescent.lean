module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Bertolace, Konstantinos Gatsis,
   Kostas Margellos, "Homomorphically encrypted gradient descent algorithms for quadratic
   programming", arXiv:2309.01559, https://arxiv.org/abs/2309.01559. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01559.MatrixMult
public import Papers.arxiv_2309_01559.SchemeChoice

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphically Encrypted GD and AGD Algorithms for Quadratic Programming

Formalizes Section IV-A (`main.tex:272-337`) and the analytical depth-budget / condition-number
trade-off of Section V (`main.tex:403, 430, 457-462`) of Bertolace, Gatsis, and Margellos
(`arXiv:2309.01559`), including:

- **Algorithm 1 (`algo:HEAGDQP`, `main.tex:292-311`)**: `heAgdStep`, `heAgdQPState`, `heAgdQP`,
  exact homomorphic correctness `dec_heAgdQP`, exact multiplicative depth `3 * N`
  (`leveled_heAgdQP_depths`), and end-to-end exponential convergence `heAgdQP_convergence`.
- **Algorithm 2 (`algo:HEGDQP`, `main.tex:313-334`)**:
  - Formalization Note on the typographical reversal `x_+ ← x_-` at `main.tex:328`
    (`heGdQPLiteral`, `heGdQPLiteral_eq_init`, `heGdQPLiteral_counterexample_not_convergent`).
  - Repaired `heGdStep`, `heGdQP` (`x_- ← x_+`), exact homomorphic correctness `dec_heGdQP`,
    exact multiplicative depth `2 * N` (`leveled_heGdQP_depths`), exact optimal contraction
    `((κ - 1) / (κ + 1))^N` (`heGdQP_optimal_rate`), and convergence `heGdQP_convergence`.
- **Circuit depth caps and analytical trade-off (`main.tex:403, 430, 457-462`)**:
  - `depth_18_iteration_caps`: exact depth-`18` iteration caps (`9` GD / `6` AGD with `MMult` vs.
    `6` GD / `4` AGD with JKLS).
  - `fixed_depth_table1_crossover`: exact condition-number crossover `κ = 9 / 4` between the
    Table 1 fixed-depth rate bounds of GD (`D / 2` steps) and AGD (`D / 3` steps).
- **Joint non-vacuity witness (`nonvacuity_nondiag_qp_witness`)**: concrete non-diagonal `2 × 2`
  SPD instance `Q = [[3, 1], [1, 3]]` (`λ_min = 2`, `λ_max = 4`, `κ = 2`, `x* = (1, 1)`,
  `x₀ = (3, 3)`) verifying all hypotheses and algorithms simultaneously on both `leveledSimd` and
  `rlweIdealSimd`.
-/

public section

namespace Papers.arxiv_2309_01559

open Matrix Filter Topology

/-! ### Algorithm 1: Homomorphically Encrypted Accelerated Gradient Descent (`HEagdQP`) -/

section HEAGDQP

/-- Single encrypted iteration of **Algorithm 1 (`HEagdQP`, `main.tex:302-306`)**, mapping
`(x_-, y_-) ↦ (x_+, y_+)` with `η = -1 / λ_max` and `γ = (√κ - 1) / (√κ + 1)`. -/
noncomputable def heAgdStep {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (state : C × C) : C × C :=
  let η : ℝ := -1 / lmax
  let γ : ℝ := agdMomentum lmin lmax
  let cyNext := H.add (H.add state.1 (mmult H cQ state.1 η)) (H.pmul (fun _ ↦ η) cp)
  let cxNext :=
    H.relin (H.sub (H.pmul (fun _ ↦ 1 + γ) cyNext) (H.pmul (fun _ ↦ γ) state.2))
  (cxNext, cyNext)

/-- `N` iterations of **Algorithm 1 (`HEagdQP`, `main.tex:296-309`)** returning the encrypted pair
`(x_N, y_N)` starting from `(x₀, x₀)`. -/
noncomputable def heAgdQPState {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx₀ : C) : ℕ → C × C
  | 0 => (cx₀, cx₀)
  | t + 1 => heAgdStep H cQ cp lmin lmax (heAgdQPState H cQ cp lmin lmax cx₀ t)

/-- **Algorithm 1 (`algo:HEAGDQP`, `main.tex:292-311`)**: `HEagdQP(Q, p, d, λ_min, λ_max, x₀, N)`
returning the encrypted iterate `x_N`. -/
noncomputable def heAgdQP {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx₀ : C) (N : ℕ) : C :=
  (heAgdQPState H cQ cp lmin lmax cx₀ N).1

@[simp]
theorem heAgdQPState_zero {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx₀ : C) :
    heAgdQPState H cQ cp lmin lmax cx₀ 0 = (cx₀, cx₀) := by rfl

@[simp]
theorem heAgdQPState_succ {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx₀ : C) (t : ℕ) :
    heAgdQPState H cQ cp lmin lmax cx₀ (t + 1) =
      heAgdStep H cQ cp lmin lmax (heAgdQPState H cQ cp lmin lmax cx₀ t) := by rfl

/-- Exact homomorphic correctness of **Algorithm 1 (`HEagdQP`, `main.tex:292-311`)**: in any exact
`SimdHEAlgebra`, `N` iterations of `heAgdQPState` decrypt to the exact plaintext Nesterov AGD
state `agdIter (qpObj Q p) λ_min λ_max x₀ N`. -/
theorem dec_heAgdQPState {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    {p x₀ : EuclideanSpace ℝ (Fin d)} {cQ cp cx₀ : C}
    (hcQ : H.dec cQ = rowMajorEncode Q)
    (hcp : H.dec cp = rowMajorEncode (replicateColVec p.ofLp))
    (hcx₀ : H.dec cx₀ = rowMajorEncode (replicateColVec x₀.ofLp))
    (lmin lmax : ℝ) (N : ℕ) :
    H.dec (heAgdQPState H cQ cp lmin lmax cx₀ N).1 =
        rowMajorEncode (replicateColVec (agdIter (qpObj Q p) lmin lmax x₀ N).1.ofLp) ∧
      H.dec (heAgdQPState H cQ cp lmin lmax cx₀ N).2 =
        rowMajorEncode (replicateColVec (agdIter (qpObj Q p) lmin lmax x₀ N).2.ofLp) := by
  induction N with
  | zero =>
    rw [heAgdQPState_zero, agdIter_zero]
    exact ⟨hcx₀, hcx₀⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [heAgdQPState_succ]
    have hη_neg : (-1 / lmax : ℝ) = -(1 / lmax) := neg_div _ _
    have hy_dec : H.dec (heAgdStep H cQ cp lmin lmax (heAgdQPState H cQ cp lmin lmax cx₀ t)).2 =
        rowMajorEncode (replicateColVec (agdIter (qpObj Q p) lmin lmax x₀ (t + 1)).2.ofLp) := by
      dsimp only [heAgdStep]
      rw [H.dec_add, H.dec_add, H.dec_pmul, dec_mmult_replicateCol H hcQ ih1, ih1, hcp,
        ← rowMajorEncode_smul, ← rowMajorEncode_add, ← rowMajorEncode_add,
        ← replicateColVec_smul, ← replicateColVec_add, ← replicateColVec_add]
      congr 2
      rw [agdIter_snd_succ, gradient_qpObj hQ, qpGrad_eq]
      ext i
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, hη_neg]
      ring
    refine ⟨?_, hy_dec⟩
    dsimp only [heAgdStep]
    rw [H.dec_relin, H.dec_sub, H.dec_pmul, H.dec_pmul]
    change (fun _ ↦ 1 + agdMomentum lmin lmax) *
        H.dec (heAgdStep H cQ cp lmin lmax (heAgdQPState H cQ cp lmin lmax cx₀ t)).2 -
      (fun _ ↦ agdMomentum lmin lmax) * H.dec (heAgdQPState H cQ cp lmin lmax cx₀ t).2 = _
    rw [hy_dec, ih2, ← rowMajorEncode_smul, ← rowMajorEncode_smul, ← rowMajorEncode_sub,
      ← replicateColVec_smul, ← replicateColVec_smul, ← replicateColVec_sub]
    congr 2
    rw [agdIter_fst_succ]
    ext i
    simp

/-- Exact homomorphic correctness of the returned iterate of **Algorithm 1 (`HEagdQP`)**. -/
theorem dec_heAgdQP {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    {p x₀ : EuclideanSpace ℝ (Fin d)} {cQ cp cx₀ : C}
    (hcQ : H.dec cQ = rowMajorEncode Q)
    (hcp : H.dec cp = rowMajorEncode (replicateColVec p.ofLp))
    (hcx₀ : H.dec cx₀ = rowMajorEncode (replicateColVec x₀.ofLp))
    (lmin lmax : ℝ) (N : ℕ) :
    H.dec (heAgdQP H cQ cp lmin lmax cx₀ N) =
      rowMajorEncode (replicateColVec (agdIter (qpObj Q p) lmin lmax x₀ N).1.ofLp) :=
  (dec_heAgdQPState H hQ hcQ hcp hcx₀ lmin lmax N).1

/-- Exact circuit depth invariant for **Algorithm 1 (`HEagdQP`, `main.tex:336, 403, 430`)**:
after `N` iterations on fresh inputs (`d > 0`), `heAgdQP` has total multiplicative depth `3 * N`
(`N` ciphertext-ciphertext multiplications `•` and `2 * N` plaintext-ciphertext multiplications
`⊙`) and relinearization depth `3 * N`. -/
theorem leveled_heAgdQP_depths {d : ℕ} (hd : 0 < d)
    (vQ vp vx₀ : Fin (d * d) → ℝ) (lmin lmax : ℝ) (N : ℕ) :
    let H := leveledSimd ℝ (d * d)
    let st := heAgdQPState H (LeveledCipher.fresh vQ) (LeveledCipher.fresh vp)
      lmin lmax (LeveledCipher.fresh vx₀) N
    st.1.ccMulDepth = N ∧ st.1.pcMulDepth = 2 * N ∧
      st.1.mulDepth = 3 * N ∧ st.1.relinDepth = 3 * N ∧
      st.2.ccMulDepth ≤ N ∧ st.2.pcMulDepth ≤ 2 * N ∧
      st.2.mulDepth ≤ 3 * N ∧ st.2.relinDepth ≤ 3 * N := by
  intro H
  induction N with
  | zero =>
    simp [heAgdQPState_zero]
  | succ t ih =>
    obtain ⟨hxc, hxp, hxm, hxr, hyc, hyp, hym, hyr⟩ := ih
    rw [heAgdQPState_succ]
    dsimp only [heAgdStep]
    have hmm := leveled_mmult_depths hd (LeveledCipher.fresh vQ)
      (heAgdQPState H (LeveledCipher.fresh vQ) (LeveledCipher.fresh vp)
        lmin lmax (LeveledCipher.fresh vx₀) t).1 (-1 / lmax)
    dsimp only [H] at hxc hxp hxm hxr hyc hyp hym hyr hmm ⊢
    simp only [LeveledCipher.fresh_ccMulDepth, LeveledCipher.fresh_pcMulDepth,
      LeveledCipher.fresh_mulDepth, LeveledCipher.fresh_relinDepth,
      leveledSimd_relin_ccMulDepth, leveledSimd_relin_pcMulDepth,
      leveledSimd_relin_mulDepth, leveledSimd_relin_relinDepth,
      leveledSimd_sub_ccMulDepth, leveledSimd_sub_pcMulDepth,
      leveledSimd_sub_mulDepth, leveledSimd_sub_relinDepth,
      leveledSimd_add_ccMulDepth, leveledSimd_add_pcMulDepth,
      leveledSimd_add_mulDepth, leveledSimd_add_relinDepth,
      leveledSimd_pmul_ccMulDepth, leveledSimd_pmul_pcMulDepth,
      leveledSimd_pmul_mulDepth, leveledSimd_pmul_relinDepth,
      hmm.1, hmm.2.1, hmm.2.2.1, hmm.2.2.2, hxc, hxp, hxm, hxr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- End-to-end convergence and suboptimality rate for **Algorithm 1 (`HEagdQP`)** on any symmetric
positive-definite QP (`Q ≻ 0`, `d > 0`): extracting column `0` from the decrypted encrypted
iterates yields exponential convergence to the unique minimizer `x*`. -/
theorem heAgdQP_convergence {d : ℕ} (hd : 0 < d) {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {p x₀ xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (qpObj Q p) Set.univ xStar)
    {cQ cp cx₀ : C}
    (hcQ : H.dec cQ = rowMajorEncode Q)
    (hcp : H.dec cp = rowMajorEncode (replicateColVec p.ofLp))
    (hcx₀ : H.dec cx₀ = rowMajorEncode (replicateColVec x₀.ofLp)) :
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let lmin := hQ.isHermitian.isSymm.minEigenvalue
    let lmax := hQ.isHermitian.isSymm.maxEigenvalue
    let decVec : C → EuclideanSpace ℝ (Fin d) :=
      fun c ↦ WithLp.toLp 2 (fun i ↦ rowMajorDecode (H.dec c) i ⟨0, hd⟩)
    (∀ N, qpObj Q p (decVec (heAgdQPState H cQ cp lmin lmax cx₀ N).2) - qpObj Q p xStar ≤
        ((lmin + lmax) / 2) * ‖x₀ - xStar‖ ^ 2 *
          Real.exp (-(N : ℝ) / Real.sqrt hQ.spectralCond)) ∧
      Tendsto (fun N ↦ decVec (heAgdQP H cQ cp lmin lmax cx₀ N)) atTop (𝓝 xStar) := by
  intro _ lmin lmax decVec
  have hSymm := hQ.isHermitian.isSymm
  have hsc : IsAlphaStronglyConvex lmin (qpObj Q p) := qpObj_isAlphaStronglyConvex hQ p
  have hsm : IsBetaSmooth lmax (qpObj Q p) := qpObj_isBetaSmooth hQ.posSemidef p
  have hle : lmin ≤ lmax := hSymm.minEigenvalue_le_maxEigenvalue
  have hgradStar : gradient (qpObj Q p) xStar = 0 := by
    rw [gradient_qpObj hSymm]
    exact (isMinOn_qpObj_iff_qpGrad_eq_zero hQ.posSemidef p xStar).mp hmin
  have hdec1 : ∀ N, decVec (heAgdQP H cQ cp lmin lmax cx₀ N) =
      (agdIter (qpObj Q p) lmin lmax x₀ N).1 := fun N ↦ by
    ext i
    simp only [decVec, dec_heAgdQP H hSymm hcQ hcp hcx₀ lmin lmax N, rowMajorDecode_encode,
      replicateColVec_apply]
  have hdec2 : ∀ N, decVec (heAgdQPState H cQ cp lmin lmax cx₀ N).2 =
      (agdIter (qpObj Q p) lmin lmax x₀ N).2 := fun N ↦ by
    ext i
    simp only [decVec, (dec_heAgdQPState H hSymm hcQ hcp hcx₀ lmin lmax N).2,
      rowMajorDecode_encode, replicateColVec_apply]
  refine ⟨fun N ↦ ?_, ?_⟩
  · rw [hdec2 N, Matrix.PosDef.spectralCond_def]
    exact agdIter_suboptimality_le hsc hsm hle hgradStar x₀ N
  · simp_rw [hdec1]
    exact (agdIter_tendsto_minimizer hsc hsm hle hgradStar x₀).2

end HEAGDQP

/-! ### Algorithm 2: Homomorphically Encrypted Gradient Descent (`HEgdQP`) and Formalization Note -/

section HEGDQP

/-- Literal execution of **Algorithm 2 (`main.tex:313-334`)** as printed, including the reversed
assignment `x_+ ← x_-` at `main.tex:328` (returning `x₀` when `N = 0`). -/
noncomputable def heGdQPLiteral {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx₀ : C) (N : ℕ) : C :=
  let η : ℝ := -2 / (lmin + lmax)
  let rec loop : ℕ → C × C → C × C
    | 0, st => st
    | t + 1, (cx_m, _) =>
      let _cx_p := H.add (H.add cx_m (mmult H cQ cx_m η)) (H.pmul (fun _ ↦ η) cp)
      -- Literal line 328: `x_+ ← x_-` overwrites `x_+` with `x_-` and leaves `x_-` unchanged.
      loop t (cx_m, cx_m)
  (loop N (cx₀, cx₀)).2

/-- **Formalization Note (Algorithm 2, `main.tex:328`)**: Because line 328 prints `x_+ ← x_-`
instead of `x_- ← x_+`, literal execution of Algorithm 2 always returns the initial ciphertext
`cx₀` for every iteration count `N`. -/
theorem heGdQPLiteral_eq_init {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx₀ : C) (N : ℕ) :
    heGdQPLiteral H cQ cp lmin lmax cx₀ N = cx₀ := by
  dsimp only [heGdQPLiteral]
  have hloop : ∀ n,
      heGdQPLiteral.loop H cQ cp (-2 / (lmin + lmax)) n (cx₀, cx₀) = (cx₀, cx₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => exact ih
  rw [hloop N]

/-- Concrete witness demonstrating that literal Algorithm 2 (`main.tex:328`) fails to converge on a
non-degenerate `2 × 2` SPD QP (`Q = I₂`, `p = 0`, `x₀ = (1, 0) ≠ x* = 0`). -/
theorem heGdQPLiteral_counterexample_not_convergent :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let H := leveledSimd ℝ (2 * 2)
    let cQ := LeveledCipher.fresh (rowMajorEncode Q)
    let cp := LeveledCipher.fresh (rowMajorEncode (replicateColVec p.ofLp))
    let cx₀ := LeveledCipher.fresh (rowMajorEncode (replicateColVec x₀.ofLp))
    let decVec : LeveledCipher ℝ (2 * 2) → EuclideanSpace ℝ (Fin 2) :=
      fun c ↦ WithLp.toLp 2 (fun i ↦ rowMajorDecode (H.dec c) i ⟨0, by omega⟩)
    Q.PosDef ∧ IsMinOn (qpObj Q p) Set.univ 0 ∧
      ¬ Tendsto (fun N ↦ decVec (heGdQPLiteral H cQ cp 1 1 cx₀ N)) atTop (𝓝 0) := by
  intro Q p x₀ H cQ cp cx₀ decVec
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hmin : IsMinOn (qpObj Q p) Set.univ 0 := by
    rw [isMinOn_qpObj_iff_qpGrad_eq_zero hQ.posSemidef]
    simp [p]
  refine ⟨hQ, hmin, ?_⟩
  have hconst : ∀ N, decVec (heGdQPLiteral H cQ cp 1 1 cx₀ N) = x₀ := fun N ↦ by
    rw [heGdQPLiteral_eq_init]
    ext i
    dsimp only [decVec, H, cx₀]
    rw [leveledSimd_dec, LeveledCipher.fresh_val, rowMajorDecode_encode, replicateColVec_apply]
  simp_rw [hconst]
  intro hlim
  have hx0_eq : x₀ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have h10 : (1 : ℝ) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx0_eq
    simp [x₀] at this
  norm_num at h10

/-- Single encrypted iteration of **repaired Algorithm 2 (`HEgdQP`, `main.tex:313-334`)** with the
corrected update `x_- ← x_+` and optimal step-size `η = -2 / (λ_min + λ_max)`. -/
noncomputable def heGdStep {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx : C) : C :=
  let η : ℝ := -2 / (lmin + lmax)
  H.add (H.add cx (mmult H cQ cx η)) (H.pmul (fun _ ↦ η) cp)

/-- Exact decryption of a single `heGdStep` for any matrix `Q` (not requiring symmetry). -/
theorem dec_heGdStep {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    {Q : Matrix (Fin d) (Fin d) ℝ} {p x : Fin d → ℝ} {cQ cp cx : C}
    (hcQ : H.dec cQ = rowMajorEncode Q)
    (hcp : H.dec cp = rowMajorEncode (replicateColVec p))
    (hcx : H.dec cx = rowMajorEncode (replicateColVec x))
    (lmin lmax : ℝ) :
    H.dec (heGdStep H cQ cp lmin lmax cx) =
      rowMajorEncode (replicateColVec
        (x + (-2 / (lmin + lmax)) • (Q *ᵥ x) + (-2 / (lmin + lmax)) • p)) := by
  dsimp only [heGdStep]
  rw [H.dec_add, H.dec_add, H.dec_pmul, dec_mmult_replicateCol H hcQ hcx, hcx, hcp,
    ← rowMajorEncode_smul, ← rowMajorEncode_add, ← rowMajorEncode_add,
    ← replicateColVec_smul, ← replicateColVec_add, ← replicateColVec_add]

/-- **Repaired Algorithm 2 (`algo:HEGDQP`, `main.tex:313-334`)**: `N` iterations of homomorphically
encrypted Gradient Descent with `x_- ← x_+` and step-size `η = -2 / (λ_min + λ_max)`. -/
noncomputable def heGdQP {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx₀ : C) : ℕ → C
  | 0 => cx₀
  | t + 1 => heGdStep H cQ cp lmin lmax (heGdQP H cQ cp lmin lmax cx₀ t)

@[simp]
theorem heGdQP_zero {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx₀ : C) :
    heGdQP H cQ cp lmin lmax cx₀ 0 = cx₀ := by rfl

@[simp]
theorem heGdQP_succ {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    (cQ cp : C) (lmin lmax : ℝ) (cx₀ : C) (t : ℕ) :
    heGdQP H cQ cp lmin lmax cx₀ (t + 1) =
      heGdStep H cQ cp lmin lmax (heGdQP H cQ cp lmin lmax cx₀ t) := by rfl

/-- Exact homomorphic correctness of **repaired Algorithm 2 (`HEgdQP`)**: in any exact
`SimdHEAlgebra`, `N` iterations of `heGdQP` decrypt to the exact plaintext optimal-step GD iterate
`gdIter (qpObj Q p) (2 / (λ_min + λ_max)) x₀ N`. -/
theorem dec_heGdQP {d : ℕ} {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    {p x₀ : EuclideanSpace ℝ (Fin d)} {cQ cp cx₀ : C}
    (hcQ : H.dec cQ = rowMajorEncode Q)
    (hcp : H.dec cp = rowMajorEncode (replicateColVec p.ofLp))
    (hcx₀ : H.dec cx₀ = rowMajorEncode (replicateColVec x₀.ofLp))
    (lmin lmax : ℝ) (N : ℕ) :
    H.dec (heGdQP H cQ cp lmin lmax cx₀ N) =
      rowMajorEncode (replicateColVec (gdIter (qpObj Q p) (2 / (lmin + lmax)) x₀ N).ofLp) := by
  induction N with
  | zero =>
    rw [heGdQP_zero, gdIter_zero]
    exact hcx₀
  | succ t ih =>
    rw [heGdQP_succ]
    dsimp only [heGdStep]
    have hη_neg : (-2 / (lmin + lmax) : ℝ) = -(2 / (lmin + lmax)) := neg_div _ _
    rw [H.dec_add, H.dec_add, H.dec_pmul, dec_mmult_replicateCol H hcQ ih, ih, hcp,
      ← rowMajorEncode_smul, ← rowMajorEncode_add, ← rowMajorEncode_add,
      ← replicateColVec_smul, ← replicateColVec_add, ← replicateColVec_add]
    congr 2
    rw [gdIter_succ, gradient_qpObj hQ, qpGrad_eq]
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, hη_neg]
    ring

/-- Exact circuit depth invariant for **repaired Algorithm 2 (`HEgdQP`, `main.tex:336, 403, 430`)**:
after `N` iterations on fresh inputs (`d > 0`), `heGdQP` has total multiplicative depth `2 * N`
(`N` ciphertext-ciphertext multiplications `•` and `N` plaintext-ciphertext multiplications `⊙`)
and relinearization depth `2 * N`. -/
theorem leveled_heGdQP_depths {d : ℕ} (hd : 0 < d)
    (vQ vp vx₀ : Fin (d * d) → ℝ) (lmin lmax : ℝ) (N : ℕ) :
    let H := leveledSimd ℝ (d * d)
    let out := heGdQP H (LeveledCipher.fresh vQ) (LeveledCipher.fresh vp)
      lmin lmax (LeveledCipher.fresh vx₀) N
    out.ccMulDepth = N ∧ out.pcMulDepth = N ∧
      out.mulDepth = 2 * N ∧ out.relinDepth = 2 * N := by
  intro H
  induction N with
  | zero =>
    simp [heGdQP_zero]
  | succ t ih =>
    obtain ⟨hc, hp, hm, hr⟩ := ih
    rw [heGdQP_succ]
    dsimp only [heGdStep]
    have hmm := leveled_mmult_depths hd (LeveledCipher.fresh vQ)
      (heGdQP H (LeveledCipher.fresh vQ) (LeveledCipher.fresh vp)
        lmin lmax (LeveledCipher.fresh vx₀) t) (-2 / (lmin + lmax))
    simp only [H, LeveledCipher.fresh_ccMulDepth, LeveledCipher.fresh_pcMulDepth,
      LeveledCipher.fresh_mulDepth, LeveledCipher.fresh_relinDepth,
      leveledSimd_add_ccMulDepth, leveledSimd_add_pcMulDepth,
      leveledSimd_add_mulDepth, leveledSimd_add_relinDepth,
      leveledSimd_pmul_ccMulDepth, leveledSimd_pmul_pcMulDepth,
      leveledSimd_pmul_mulDepth, leveledSimd_pmul_relinDepth,
      hmm.1, hmm.2.1, hmm.2.2.1, hmm.2.2.2, hc, hp, hm, hr]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Optimal-step convergence rate and Table 1 exponential bound for **repaired Algorithm 2
(`HEgdQP`)** on any symmetric positive-definite QP (`Q ≻ 0`, `d > 0`):
- `‖x_N - x*‖ ≤ ((κ - 1) / (κ + 1))^N * ‖x₀ - x*‖`,
- `‖x_N - x*‖² ≤ ‖x₀ - x*‖² * exp(-N / κ)`,
- `decVec (heGdQP ... N) → x*`. -/
theorem heGdQP_convergence {d : ℕ} (hd : 0 < d) {C : Type*} (H : SimdHEAlgebra ℝ (d * d) C)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {p x₀ xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (qpObj Q p) Set.univ xStar)
    {cQ cp cx₀ : C}
    (hcQ : H.dec cQ = rowMajorEncode Q)
    (hcp : H.dec cp = rowMajorEncode (replicateColVec p.ofLp))
    (hcx₀ : H.dec cx₀ = rowMajorEncode (replicateColVec x₀.ofLp)) :
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let lmin := hQ.isHermitian.isSymm.minEigenvalue
    let lmax := hQ.isHermitian.isSymm.maxEigenvalue
    let κ := hQ.spectralCond
    let decVec : C → EuclideanSpace ℝ (Fin d) :=
      fun c ↦ WithLp.toLp 2 (fun i ↦ rowMajorDecode (H.dec c) i ⟨0, hd⟩)
    (∀ N, ‖decVec (heGdQP H cQ cp lmin lmax cx₀ N) - xStar‖ ≤
        ((κ - 1) / (κ + 1)) ^ N * ‖x₀ - xStar‖) ∧
      (∀ N, ‖decVec (heGdQP H cQ cp lmin lmax cx₀ N) - xStar‖ ^ 2 ≤
        ‖x₀ - xStar‖ ^ 2 * Real.exp (-(N : ℝ) / κ)) ∧
      Tendsto (fun N ↦ decVec (heGdQP H cQ cp lmin lmax cx₀ N)) atTop (𝓝 xStar) := by
  intro _ lmin lmax κ decVec
  have hSymm := hQ.isHermitian.isSymm
  have hmin_pos : 0 < lmin := hQ.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < lmax := hQ.maxEigenvalue_pos
  have hκ_ge : 1 ≤ κ := hQ.one_le_spectralCond
  have hstat : qpGrad Q p xStar = 0 :=
    (isMinOn_qpObj_iff_qpGrad_eq_zero hQ.posSemidef p xStar).mp hmin
  have hdec : ∀ N, decVec (heGdQP H cQ cp lmin lmax cx₀ N) =
      gdIter (qpObj Q p) (2 / (lmin + lmax)) x₀ N := fun N ↦ by
    ext i
    simp only [decVec, dec_heGdQP H hSymm hcQ hcp hcx₀ lmin lmax N, rowMajorDecode_encode,
      replicateColVec_apply]
  have hrate : ∀ N, ‖decVec (heGdQP H cQ cp lmin lmax cx₀ N) - xStar‖ ≤
      ((κ - 1) / (κ + 1)) ^ N * ‖x₀ - xStar‖ := fun N ↦ by
    rw [hdec N]
    have hnorm := gdIter_qp_norm_sub_le hSymm hstat x₀ (2 / (lmin + lmax)) N
    have hop : ‖toEuclideanCLM (1 - (2 / (lmin + lmax)) • Q : Matrix (Fin d) (Fin d) ℝ)‖ =
        (κ - 1) / (κ + 1) := opNorm_one_sub_optimal_step hQ
    rwa [hop] at hnorm
  refine ⟨hrate, fun N ↦ ?_, ?_⟩
  · have hratio_nonneg : 0 ≤ (κ - 1) / (κ + 1) := div_nonneg (by linarith) (by linarith)
    have hsq1 : ‖decVec (heGdQP H cQ cp lmin lmax cx₀ N) - xStar‖ ^ 2 ≤
        (((κ - 1) / (κ + 1)) ^ N * ‖x₀ - xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hrate N) 2
    have hsub : (κ - 1) / (κ + 1) = 1 - 2 / (κ + 1) := by
      have hne : κ + 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hexp : (((κ - 1) / (κ + 1)) ^ N) ^ 2 ≤ Real.exp (-(N : ℝ) / κ) := by
      rw [← pow_mul, mul_comm N 2, hsub]
      have hp1 : 2 / (κ + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hc : (N : ℝ) / κ ≤ (2 * N : ℕ) * (2 / (κ + 1)) := by
        push_cast
        have hκ_pos : 0 < κ := by linarith
        have hκ1_pos : 0 < κ + 1 := by linarith
        have hcmp : 1 / κ ≤ 4 / (κ + 1) := by
          rw [div_le_div_iff₀ hκ_pos hκ1_pos]
          linarith
        calc (N : ℝ) / κ = (N : ℝ) * (1 / κ) := by ring
          _ ≤ (N : ℝ) * (4 / (κ + 1)) := mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg N)
          _ = 2 * (N : ℝ) * (2 / (κ + 1)) := by ring
      have hneg : -(N : ℝ) / κ = -((N : ℝ) / κ) := neg_div _ _
      rw [hneg]
      exact Real.one_sub_pow_le_exp hp1 hc
    calc ‖decVec (heGdQP H cQ cp lmin lmax cx₀ N) - xStar‖ ^ 2
        ≤ (((κ - 1) / (κ + 1)) ^ N * ‖x₀ - xStar‖) ^ 2 := hsq1
      _ = (((κ - 1) / (κ + 1)) ^ N) ^ 2 * ‖x₀ - xStar‖ ^ 2 := mul_pow _ _ 2
      _ ≤ Real.exp (-(N : ℝ) / κ) * ‖x₀ - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
      _ = ‖x₀ - xStar‖ ^ 2 * Real.exp (-(N : ℝ) / κ) := mul_comm _ _
  · simp_rw [hdec]
    have hη0 : 0 < 2 / (lmin + lmax) := div_pos two_pos (add_pos hmin_pos hmax_pos)
    have hη_hi : 2 / (lmin + lmax) < 2 / lmax := by
      rw [div_lt_div_iff₀ (add_pos hmin_pos hmax_pos) hmax_pos]
      linarith
    exact proposition_3_1_posDef hQ p x₀ hη0 hη_hi hmin

end HEGDQP

/-! ### Section IV-B & Section V: Circuit Depth Budget Caps and Condition-Number Trade-Off -/

section DepthTradeOff

/-- **Sections IV-B & V (`main.tex:403, 430`)**: For a CKKS circuit of multiplicative depth `18`,
our `MMult` (depth `2` per GD step, `3` per AGD step) permits at most `9` GD iterations and `6`
AGD iterations, whereas JKLS (depth `3` per GD step, `4` per AGD step) permits at most `6` GD
iterations and `4` AGD iterations. -/
theorem depth_18_iteration_caps (N : ℕ) :
    (2 * N ≤ 18 ↔ N ≤ 9) ∧
      (3 * N ≤ 18 ↔ N ≤ 6) ∧
      (4 * N ≤ 18 ↔ N ≤ 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **Analytical condition-number crossover under fixed depth budget (`main.tex:119, 457-462`)**:
Evaluating the Table 1 rate bounds `R² exp(-t / κ)` (GD at `t = D / 2`) vs. `R² exp(-t / √κ)`
(AGD at `t = D / 3`) for any circuit depth budget `D > 0` and initial error `R > 0`:
- For `0 < κ < 9 / 4`, GD's fixed-depth rate bound is strictly smaller than AGD's;
- For `9 / 4 < κ`, AGD's fixed-depth rate bound is strictly smaller than GD's. -/
theorem fixed_depth_table1_crossover {D R κ : ℝ} (hD : 0 < D) (hR : 0 < R) (hκ : 0 < κ) :
    (κ < 9 / 4 →
        R ^ 2 * Real.exp (-(D / 2) / κ) < R ^ 2 * Real.exp (-(D / 3) / Real.sqrt κ)) ∧
      (9 / 4 < κ →
        R ^ 2 * Real.exp (-(D / 3) / Real.sqrt κ) < R ^ 2 * Real.exp (-(D / 2) / κ)) := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsq2 : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  constructor
  · intro hlt
    apply mul_lt_mul_of_pos_left _ hR2
    rw [Real.exp_lt_exp]
    have hsq_lt : Real.sqrt κ < 3 / 2 := by
      have : Real.sqrt κ ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hκ.le]
        linarith
      nlinarith
    have h1 : (D / 3) / Real.sqrt κ < (D / 2) / κ := by
      rw [div_lt_div_iff₀ hsq hκ]
      have hDsq : 0 < D * Real.sqrt κ := mul_pos hD hsq
      calc
        D / 3 * κ = D / 3 * (Real.sqrt κ * Real.sqrt κ) := by rw [hsq2]
        _ < D / 2 * Real.sqrt κ := by nlinarith
    rw [neg_div, neg_div]
    linarith
  · intro hgt
    apply mul_lt_mul_of_pos_left _ hR2
    rw [Real.exp_lt_exp]
    have hsq_gt : 3 / 2 < Real.sqrt κ := by
      have : (3 / 2 : ℝ) ^ 2 < Real.sqrt κ ^ 2 := by
        rw [Real.sq_sqrt hκ.le]
        linarith
      nlinarith
    have h1 : (D / 2) / κ < (D / 3) / Real.sqrt κ := by
      rw [div_lt_div_iff₀ hκ hsq]
      have hDsq : 0 < D * Real.sqrt κ := mul_pos hD hsq
      calc
        D / 2 * Real.sqrt κ < D / 3 * (Real.sqrt κ * Real.sqrt κ) := by nlinarith
        _ = D / 3 * κ := by rw [hsq2]
    rw [neg_div, neg_div]
    linarith

end DepthTradeOff

/-! ### Joint Non-Vacuity Witness on a Non-Diagonal `2 × 2` SPD QP (`κ = 2`, `x* = (1, 1)`) -/

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness on a non-diagonal `2 × 2` symmetric
positive-definite matrix `Q = [[3, 1], [1, 3]]` with `λ_min = 2`, `λ_max = 4`, `κ = 2`,
`p = (-4, -4)`, unique minimizer `x* = (1, 1)`, and initial point `x₀ = (3, 3)` (matching
Figure 1's parameters `κ = 2`, `x* = (1, 1)`, `x₀ = (3, 3)` at `main.tex:445`), simultaneously
inhabiting `IsBetaSmooth`, `IsAlphaStronglyConvex`, `proposition_3_1_posDef`, `heGdQP` (depth `18`
at `N = 9`), and `heAgdQP` (depth `18` at `N = 6`) on both `leveledSimd` and `rlweIdealSimd`. -/
theorem nonvacuity_nondiag_qp_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 else 1
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, -4]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    let H := leveledSimd ℝ (2 * 2)
    let R := rlweIdealSimd ℝ (2 * 2) 7
    let cQ := LeveledCipher.fresh (rowMajorEncode Q)
    let cp := LeveledCipher.fresh (rowMajorEncode (replicateColVec p.ofLp))
    let cx₀ := LeveledCipher.fresh (rowMajorEncode (replicateColVec x₀.ofLp))
    let rQ : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (rowMajorEncode Q - (fun _ ↦ 7), fun _ ↦ 1)
    let rp : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      (rowMajorEncode (replicateColVec p.ofLp) - (fun _ ↦ 7), fun _ ↦ 1)
    let rx₀ : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      (rowMajorEncode (replicateColVec x₀.ofLp) - (fun _ ↦ 7), fun _ ↦ 1)
    ∃ (hQ : Q.PosDef),
      hQ.isHermitian.isSymm.minEigenvalue = 2 ∧
      hQ.isHermitian.isSymm.maxEigenvalue = 4 ∧
      hQ.spectralCond = 2 ∧
      IsBetaSmooth 4 (qpObj Q p) ∧
      IsAlphaStronglyConvex 2 (qpObj Q p) ∧
      IsMinOn (qpObj Q p) Set.univ xStar ∧
      (heGdQP H cQ cp 2 4 cx₀ 9).mulDepth = 18 ∧
      (heAgdQP H cQ cp 2 4 cx₀ 6).mulDepth = 18 ∧
      R.dec (heGdQP R rQ rp 2 4 rx₀ 9) =
        rowMajorEncode (replicateColVec (gdIter (qpObj Q p) (1 / 3) x₀ 9).ofLp) ∧
      R.dec (heAgdQP R rQ rp 2 4 rx₀ 6) =
        rowMajorEncode (replicateColVec (agdIter (qpObj Q p) 2 4 x₀ 6).1.ofLp) := by
  intro Q p xStar x₀ H R cQ cp cx₀ rQ rp rx₀
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun x hx ↦ ?_⟩
    have hcalc : star x ⬝ᵥ (Q *ᵥ x) = 2 * (x 0 ^ 2 + x 1 ^ 2) + (x 0 + x 1) ^ 2 := by
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hcalc]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  have hSymm := hQ.isHermitian.isSymm
  have hmin_eig : hSymm.minEigenvalue = 2 := by
    refine le_antisymm ?_ ?_
    · have h := hSymm.minEigenvalue_mul_dotProduct_le ![1, -1]
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two] at h
      linarith
    · refine hSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 0 + c 1)]
  have hmax_eig : hSymm.maxEigenvalue = 4 := by
    refine le_antisymm ?_ ?_
    · refine hSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 0 - c 1)]
    · have h := hSymm.dotProduct_mulVec_le_maxEigenvalue_mul ![1, 1]
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two] at h
      linarith
  have hcond : hQ.spectralCond = 2 := by
    rw [Matrix.PosDef.spectralCond_def, hmin_eig, hmax_eig]
    norm_num
  have hsm : IsBetaSmooth 4 (qpObj Q p) := by
    simpa only [hmax_eig] using qpObj_isBetaSmooth hQ.posSemidef p
  have hsc : IsAlphaStronglyConvex 2 (qpObj Q p) := by
    simpa only [hmin_eig] using qpObj_isAlphaStronglyConvex hQ p
  have hminStar : IsMinOn (qpObj Q p) Set.univ xStar := by
    rw [isMinOn_qpObj_iff_qpGrad_eq_zero hQ.posSemidef]
    ext i
    rw [qpGrad_eq]
    fin_cases i <;>
      simp [Q, p, xStar, Matrix.vecHead, Matrix.vecTail] <;>
      norm_num
  have hgd_depth : (heGdQP H cQ cp 2 4 cx₀ 9).mulDepth = 18 := by
    have h := leveled_heGdQP_depths (by omega : 0 < 2) (rowMajorEncode Q)
      (rowMajorEncode (replicateColVec p.ofLp)) (rowMajorEncode (replicateColVec x₀.ofLp)) 2 4 9
    exact h.2.2.1
  have hagd_depth : (heAgdQP H cQ cp 2 4 cx₀ 6).mulDepth = 18 := by
    have h := leveled_heAgdQP_depths (by omega : 0 < 2) (rowMajorEncode Q)
      (rowMajorEncode (replicateColVec p.ofLp)) (rowMajorEncode (replicateColVec x₀.ofLp)) 2 4 6
    exact h.2.2.1
  have hrQ : R.dec rQ = rowMajorEncode Q := by
    ext i; simp [R, rlweIdealSimd_dec, rQ]
  have hrp : R.dec rp = rowMajorEncode (replicateColVec p.ofLp) := by
    ext i; simp [R, rlweIdealSimd_dec, rp]
  have hrx₀ : R.dec rx₀ = rowMajorEncode (replicateColVec x₀.ofLp) := by
    ext i; simp [R, rlweIdealSimd_dec, rx₀]
  have hgd_rlwe : R.dec (heGdQP R rQ rp 2 4 rx₀ 9) =
      rowMajorEncode (replicateColVec (gdIter (qpObj Q p) (1 / 3) x₀ 9).ofLp) := by
    have hstep : (2 : ℝ) / (2 + 4) = 1 / 3 := by norm_num
    simpa only [hstep] using dec_heGdQP R hSymm hrQ hrp hrx₀ 2 4 9
  have hagd_rlwe : R.dec (heAgdQP R rQ rp 2 4 rx₀ 6) =
      rowMajorEncode (replicateColVec (agdIter (qpObj Q p) 2 4 x₀ 6).1.ofLp) :=
    dec_heAgdQP R hSymm hrQ hrp hrx₀ 2 4 6
  exact ⟨hQ, hmin_eig, hmax_eig, hcond, hsm, hsc, hminStar, hgd_depth, hagd_depth,
    hgd_rlwe, hagd_rlwe⟩

end NonVacuityWitness

end Papers.arxiv_2309_01559

end
