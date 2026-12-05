module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Dakshita Khurana, Giulio
   Malavolta, Alexander Poremba, Michael Walter, "Weakening Assumptions for Publicly-Verifiable
   Deletion", arXiv:2304.09846, https://arxiv.org/abs/2304.09846. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09846.OWSGDefs
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Certified-Deletion Theorem from One-Way State Generators (`thm:main-OWSG`)

This module proves Theorem `thm:main-OWSG` (`main.tex`,
lines 1107–1124) together with its `t(λ)`-copy generalization for Remark `main.tex:1143`, using
the two-tag probabilistic decomposition `pAccept = w₀ + w₁`, purified gentle measurement,
semantic security, and `t`-copy OWSG security.

## Main definitions

* `Papers.arxiv_2304_09846.owsgAbortProb`: combined abort probability across both verification
  branches.
* `Papers.arxiv_2304_09846.owsgSingleHyb0`: single-copy (`t = 1`) certified-deletion output
  distribution matching `thm:main-OWSG` (`main.tex:1113-1116`).

## Main results

* `Papers.arxiv_2304_09846.claim_owsg_hyb1`: `TD(owsgHyb1(b), owsgHyb2(b)) = negl(λ)`.
* `Papers.arxiv_2304_09846.main_theorem_owsg_multi_onStateGen`, `main_theorem_owsg_multi`:
  `t(λ)`-copy OWSG certified-deletion theorem.
* `Papers.arxiv_2304_09846.main_theorem_owsg_onStateGen`, `main_theorem_owsg`:
  Theorem `thm:main-OWSG` (`main.tex:1107-1120`).
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Crypto Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal

/-! ### Gentle Measurement + Semantic Security + `t`-Copy OWSG Security (`claim_owsg_hyb1`) -/

/-- Total abort probability across both tags in `owsgHyb2`:
`avg_{x₀≠x₁} ∑_{x'} (w₀(x₀, x') · Pr[A(Z(x₀⊕x₁, φ_{x₀}^{⊗ t}, φ_{x₁}^{⊗ t}, |x₁⟩)) = x'] +
 w₁(x₀, x₁, x') · Pr[A(Z(x₀⊕x₁, φ_{x₀}^{⊗ t}, φ_{x₁}^{⊗ t}, |x₀⟩)) = x'])`. -/
noncomputable def owsgAbortProb {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) : ℝ :=
  ((distinctPairs (n k)).card : ℝ)⁻¹ *
    ∑ p ∈ distinctPairs (n k),
      ∑ x' : Fin (n k) → Bool,
        (G.w0 k p.1 x' *
          ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
            owsgPurifiedBranch G Z A k p x').trace.re +
         G.w1 k p.1 p.2 x' *
          ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
            owsgPurifiedBranch G Z A k p x').trace.re)

/-- Quantitative gentle-measurement bound:
`‖owsgHyb1Main - owsgHyb2Main‖₁ ≤ 2 * √(owsgAbortProb)` for every `k` and `b`. -/
theorem owsgHyb1_hyb2_traceNorm_le {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    traceNorm (owsgHyb1Main G Z A k b - owsgHyb2Main G Z A k b) ≤
      2 * Real.sqrt (owsgAbortProb G Z A k) := by
  have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
    Nat.cast_pos.mpr (card_distinctPairs (G.n_pos k)).1
  have hdiff :
      owsgHyb1Main G Z A k b - owsgHyb2Main G Z A k b =
        (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
          ∑ p ∈ distinctPairs (n k),
            ∑ x' : Fin (n k) → Bool,
              ((G.w0 k p.1 x' : ℂ) •
                sliceLeft b (owsgPurifiedBranch G Z A k p x' -
                  (hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                    owsgPurifiedBranch G Z A k p x' *
                    (hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))) +
              (G.w1 k p.1 p.2 x' : ℂ) •
                sliceLeft b (owsgPurifiedBranch G Z A k p x' -
                  (hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                    owsgPurifiedBranch G Z A k p x' *
                    (hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)))) := by
    rw [owsgHyb1Main_eq_sum, owsgHyb2Main_eq_sum]
    rw [← smul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [← G.w0_add_w1, Complex.ofReal_add, add_smul, sliceLeft_sub, sliceLeft_sub,
      smul_sub, smul_sub]
    abel
  have htr_eq (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (x' : Fin (n k) → Bool)
      (c' : Bool) :
      ((1 - (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))) *
        owsgPurifiedBranch G Z A k p x').trace.re =
      ((hadamardProj (!c') ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
        owsgPurifiedBranch G Z A k p x').trace.re := by
    have hcomp : (1 : Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ) -
        (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) =
        hadamardProj (!c') ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ) := by
      have h1 : hadamardProj c' + hadamardProj (!c') = 1 := by
        cases c' <;> ext i j <;> cases i <;> cases j <;>
          simp [hadamardProj_apply] <;> ring
      rw [← Matrix.one_kronecker_one, ← h1, Matrix.add_kronecker, add_sub_cancel_left]
    rw [hcomp]
  have hgm (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k))
      (x' : Fin (n k) → Bool) (c' : Bool) :
      traceNorm (sliceLeft b (owsgPurifiedBranch G Z A k p x' -
        (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
          owsgPurifiedBranch G Z A k p x' *
          (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)))) ≤
        2 * Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
          ((hadamardProj (!c') ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
            owsgPurifiedBranch G Z A k p x').trace.re) := by
    have hpsd : (owsgPurifiedBranch G Z A k p x').PosSemidef :=
      QCircuit.evalBranchWithRef_posSemidef _
        (isDensityMatrix_pureState
          (norm_purifiedDeletionState (mem_distinctPairs.mp hp))).posSemidef x'
    have hP : IsProjector (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) :=
      (isProjector_hadamardProj c').kronecker IsProjector.one
    calc
      traceNorm (sliceLeft b _)
        ≤ traceNorm (owsgPurifiedBranch G Z A k p x' -
            (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
              owsgPurifiedBranch G Z A k p x' *
              (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))) :=
          traceNorm_sliceLeft_le b _
      _ ≤ 2 * Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
            ((1 - (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))) *
              owsgPurifiedBranch G Z A k p x').trace.re) :=
          gentle_measurement_posSemidef hpsd hP
      _ = _ := by rw [htr_eq]
  have hpsd_branch (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k))
      (x' : Fin (n k) → Bool) : (owsgPurifiedBranch G Z A k p x').PosSemidef :=
    QCircuit.evalBranchWithRef_posSemidef _
      (isDensityMatrix_pureState (norm_purifiedDeletionState (mem_distinctPairs.mp hp))).posSemidef
      x'
  have htr_nn (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k))
      (x' : Fin (n k) → Bool) : 0 ≤ (owsgPurifiedBranch G Z A k p x').trace.re :=
    (Complex.nonneg_iff.mp (hpsd_branch p hp x').trace_nonneg).1
  have hab_nn (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k))
      (x' : Fin (n k) → Bool) (c' : Bool) :
      0 ≤ ((hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
        owsgPurifiedBranch G Z A k p x').trace.re := by
    have hP : IsProjector (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) :=
      (isProjector_hadamardProj c').kronecker IsProjector.one
    have htr : ((hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
          owsgPurifiedBranch G Z A k p x').trace =
        ((hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
          owsgPurifiedBranch G Z A k p x' *
          (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))ᴴ).trace := by
      rw [Matrix.trace_mul_cycle, hP.isHermitian, hP.mul_self]
    rw [htr]
    exact (Complex.nonneg_iff.mp
      ((hpsd_branch p hp x').mul_mul_conjTranspose_same _).trace_nonneg).1
  -- Triangle inequality + Cauchy-Schwarz over `(p, x', tag ∈ {false, true})`.
  have htri :
      traceNorm (owsgHyb1Main G Z A k b - owsgHyb2Main G Z A k b) ≤
        2 * (((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            ∑ x' : Fin (n k) → Bool,
              (G.w0 k p.1 x' *
                Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
                  ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                    owsgPurifiedBranch G Z A k p x').trace.re) +
               G.w1 k p.1 p.2 x' *
                Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
                  ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                    owsgPurifiedBranch G Z A k p x').trace.re))) := by
    rw [hdiff, traceNorm_smul]
    have hnorm_w : ‖((((distinctPairs (n k)).card : ℝ)⁻¹ : ℝ) : ℂ)‖ =
        ((distinctPairs (n k)).card : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hcast : (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) =
        ((((distinctPairs (n k)).card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hnorm_w]
    calc
      ((distinctPairs (n k)).card : ℝ)⁻¹ * traceNorm _
        ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              ∑ x' : Fin (n k) → Bool,
                (G.w0 k p.1 x' *
                  (2 * Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
                    ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                      owsgPurifiedBranch G Z A k p x').trace.re)) +
                 G.w1 k p.1 p.2 x' *
                  (2 * Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
                    ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                      owsgPurifiedBranch G Z A k p x').trace.re))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_norm_le {ι α : Type} [Fintype ι] [DecidableEq ι] (s : Finset α)
              (h : α → Matrix ι ι ℂ) : (∑ a ∈ s, h a).traceNorm ≤ ∑ a ∈ s, (h a).traceNorm := by
            classical
            induction s using Finset.induction_on with
            | empty => simp [Matrix.traceNorm_zero]
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              exact le_trans (Matrix.traceNorm_add_le _ _) (add_le_add le_rfl ih)
          refine le_trans (hsum_norm_le _ _) (Finset.sum_le_sum fun p hp ↦ ?_)
          refine le_trans (hsum_norm_le _ _) (Finset.sum_le_sum fun x' _ ↦ ?_)
          refine le_trans (traceNorm_add_le _ _) (add_le_add ?_ ?_)
          · rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (G.w0_nonneg k p.1 x')]
            exact mul_le_mul_of_nonneg_left (hgm p hp x' false) (G.w0_nonneg k p.1 x')
          · rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (G.w1_nonneg k p.1 p.2 x')]
            exact mul_le_mul_of_nonneg_left (hgm p hp x' true) (G.w1_nonneg k p.1 p.2 x')
      _ = _ := by
          rw [mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ ↦ by ring
  -- Apply Cauchy-Schwarz over `I := distinctPairs (n k) ×ˢ Finset.univ ×ˢ Finset.univ`.
  let I : Finset (((Fin (n k) → Bool) × (Fin (n k) → Bool)) × ((Fin (n k) → Bool) × Bool)) :=
    distinctPairs (n k) ×ˢ (Finset.univ ×ˢ Finset.univ)
  let wt : (((Fin (n k) → Bool) × (Fin (n k) → Bool)) × ((Fin (n k) → Bool) × Bool)) → ℝ :=
    fun idx ↦ if idx.2.2 then G.w1 k idx.1.1 idx.1.2 idx.2.1 else G.w0 k idx.1.1 idx.2.1
  let f : (((Fin (n k) → Bool) × (Fin (n k) → Bool)) × ((Fin (n k) → Bool) × Bool)) → ℝ :=
    fun idx ↦ Real.sqrt (((distinctPairs (n k)).card : ℝ)⁻¹ * wt idx *
      (owsgPurifiedBranch G Z A k idx.1 idx.2.1).trace.re)
  let g : (((Fin (n k) → Bool) × (Fin (n k) → Bool)) × ((Fin (n k) → Bool) × Bool)) → ℝ :=
    fun idx ↦ Real.sqrt (((distinctPairs (n k)).card : ℝ)⁻¹ * wt idx *
      ((hadamardProj (!idx.2.2) ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
        owsgPurifiedBranch G Z A k idx.1 idx.2.1).trace.re)
  have hwt_nn (idx : ((Fin (n k) → Bool) × (Fin (n k) → Bool)) × ((Fin (n k) → Bool) × Bool)) :
      0 ≤ wt idx := by
    dsimp only [wt]; cases idx.2.2
    · exact G.w0_nonneg k idx.1.1 idx.2.1
    · exact G.w1_nonneg k idx.1.1 idx.1.2 idx.2.1
  have hcs_sum :
      ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k),
            ∑ x' : Fin (n k) → Bool,
              (G.w0 k p.1 x' *
                Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
                  ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                    owsgPurifiedBranch G Z A k p x').trace.re) +
               G.w1 k p.1 p.2 x' *
                Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
                  ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                    owsgPurifiedBranch G Z A k p x').trace.re)) =
        ∑ idx ∈ I, f idx * g idx := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product, Fintype.sum_bool]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    dsimp only [f, g, wt]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
    have ht0 := htr_nn p hp x'
    have ha0 := hab_nn p hp x' true
    have ha1 := hab_nn p hp x' false
    have hw0 := G.w0_nonneg k p.1 x'
    have hw1 := G.w1_nonneg k p.1 p.2 x'
    have hmul0 :
        Real.sqrt (((distinctPairs (n k)).card : ℝ)⁻¹ * G.w0 k p.1 x' *
            (owsgPurifiedBranch G Z A k p x').trace.re) *
          Real.sqrt (((distinctPairs (n k)).card : ℝ)⁻¹ * G.w0 k p.1 x' *
            ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
              owsgPurifiedBranch G Z A k p x').trace.re) =
        ((distinctPairs (n k)).card : ℝ)⁻¹ * (G.w0 k p.1 x' *
          Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
            ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
              owsgPurifiedBranch G Z A k p x').trace.re)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq :
          (((distinctPairs (n k)).card : ℝ)⁻¹ * G.w0 k p.1 x' *
              (owsgPurifiedBranch G Z A k p x').trace.re) *
            (((distinctPairs (n k)).card : ℝ)⁻¹ * G.w0 k p.1 x' *
              ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                owsgPurifiedBranch G Z A k p x').trace.re) =
          ((((distinctPairs (n k)).card : ℝ)⁻¹ * G.w0 k p.1 x') ^ 2) *
            ((owsgPurifiedBranch G Z A k p x').trace.re *
              ((hadamardProj true ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                owsgPurifiedBranch G Z A k p x').trace.re) := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
    have hmul1 :
        Real.sqrt (((distinctPairs (n k)).card : ℝ)⁻¹ * G.w1 k p.1 p.2 x' *
            (owsgPurifiedBranch G Z A k p x').trace.re) *
          Real.sqrt (((distinctPairs (n k)).card : ℝ)⁻¹ * G.w1 k p.1 p.2 x' *
            ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
              owsgPurifiedBranch G Z A k p x').trace.re) =
        ((distinctPairs (n k)).card : ℝ)⁻¹ * (G.w1 k p.1 p.2 x' *
          Real.sqrt ((owsgPurifiedBranch G Z A k p x').trace.re *
            ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
              owsgPurifiedBranch G Z A k p x').trace.re)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq :
          (((distinctPairs (n k)).card : ℝ)⁻¹ * G.w1 k p.1 p.2 x' *
              (owsgPurifiedBranch G Z A k p x').trace.re) *
            (((distinctPairs (n k)).card : ℝ)⁻¹ * G.w1 k p.1 p.2 x' *
              ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                owsgPurifiedBranch G Z A k p x').trace.re) =
          ((((distinctPairs (n k)).card : ℝ)⁻¹ * G.w1 k p.1 p.2 x') ^ 2) *
            ((owsgPurifiedBranch G Z A k p x').trace.re *
              ((hadamardProj false ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
                owsgPurifiedBranch G Z A k p x').trace.re) := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
    rw [hmul0, hmul1]
    ring
  have hf_sq : ∑ idx ∈ I, f idx ^ 2 ≤ 1 := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product, Fintype.sum_bool]
    have hsimp (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k))
        (x' : Fin (n k) → Bool) :
        f (p, (x', true)) ^ 2 + f (p, (x', false)) ^ 2 =
          ((distinctPairs (n k)).card : ℝ)⁻¹ * (G.pAccept k p.1 p.2 x' *
            (owsgPurifiedBranch G Z A k p x').trace.re) := by
      dsimp only [f, wt]
      simp only [↓reduceIte, Bool.false_eq_true]
      have ht0 := htr_nn p hp x'
      have hw0 := G.w0_nonneg k p.1 x'
      have hw1 := G.w1_nonneg k p.1 p.2 x'
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← G.w0_add_w1]
      ring
    calc
      ∑ p ∈ distinctPairs (n k), ∑ x' : Fin (n k) → Bool,
          (f (p, (x', true)) ^ 2 + f (p, (x', false)) ^ 2)
        = ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k), ∑ x' : Fin (n k) → Bool,
              G.pAccept k p.1 p.2 x' * (owsgPurifiedBranch G Z A k p x').trace.re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x' _ ↦ hsimp p hp x'
      _ ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k), ∑ x' : Fin (n k) → Bool,
              1 * (owsgPurifiedBranch G Z A k p x').trace.re := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦
            Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right (G.pAccept_le_one k p.1 p.2 x')
              (htr_nn p hp x')) (inv_nonneg.mpr (le_of_lt hcard_pos))
      _ = ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ _p ∈ distinctPairs (n k), (1 : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp_rw [one_mul]
          rw [← Complex.re_sum]
          simp_rw [owsgPurifiedBranch_eq]
          rw [QCircuit.sum_trace_evalBranchWithRef,
            (isDensityMatrix_pureState
              (norm_purifiedDeletionState (mem_distinctPairs.mp hp))).trace_eq_one,
            Complex.one_re]
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (ne_of_gt hcard_pos)]
  have hg_sq : ∑ idx ∈ I, g idx ^ 2 = owsgAbortProb G Z A k := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product, Fintype.sum_bool]
    unfold owsgAbortProb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    dsimp only [g, wt]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
    have ha0 := hab_nn p hp x' true
    have ha1 := hab_nn p hp x' false
    have hw0 := G.w0_nonneg k p.1 x'
    have hw1 := G.w1_nonneg k p.1 p.2 x'
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hcs_ineq : ∑ idx ∈ I, f idx * g idx ≤ Real.sqrt (owsgAbortProb G Z A k) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq I f g
    have hab_nonneg : 0 ≤ owsgAbortProb G Z A k := by
      rw [← hg_sq]; exact Finset.sum_nonneg fun idx _ ↦ sq_nonneg _
    have hle : (∑ idx ∈ I, f idx * g idx) ^ 2 ≤ owsgAbortProb G Z A k := by
      calc
        (∑ idx ∈ I, f idx * g idx) ^ 2
          ≤ (∑ idx ∈ I, f idx ^ 2) * (∑ idx ∈ I, g idx ^ 2) := hsq
        _ ≤ 1 * owsgAbortProb G Z A k := by
            rw [hg_sq]
            exact mul_le_mul_of_nonneg_right hf_sq hab_nonneg
        _ = owsgAbortProb G Z A k := one_mul _
    calc
      ∑ idx ∈ I, f idx * g idx ≤ |∑ idx ∈ I, f idx * g idx| := le_abs_self _
      _ = Real.sqrt ((∑ idx ∈ I, f idx * g idx) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (owsgAbortProb G Z A k) := Real.sqrt_le_sqrt hle
  calc
    traceNorm (owsgHyb1Main G Z A k b - owsgHyb2Main G Z A k b)
      ≤ 2 * (∑ idx ∈ I, f idx * g idx) := by rw [← hcs_sum]; exact htri
    _ ≤ 2 * Real.sqrt (owsgAbortProb G Z A k) := by linarith

/-- Exact commutation identity expressing `owsgAbortProb` directly as classical outcome
probabilities on basis states `|x₁⟩` (for `w₀`) and `|x₀⟩` (for `w₁`). -/
theorem owsgAbortProb_eq {n m t outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (A : QPTFamily outW n resW) (k : ℕ) :
    owsgAbortProb G Z A k =
      (1 / 2 : ℝ) * (((distinctPairs (n k)).card : ℝ)⁻¹ *
        ∑ p ∈ distinctPairs (n k),
          ∑ x' : Fin (n k) → Bool,
            (G.w0 k p.1 x' *
              (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
                (owsgInput (bitXor p.1 p.2) (tensorPower (t k) (G.state k p.1))
                  (tensorPower (t k) (G.state k p.2)) (pureState (ket p.2)))) x' +
             G.w1 k p.1 p.2 x' *
              (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
                (owsgInput (bitXor p.1 p.2) (tensorPower (t k) (G.state k p.1))
                  (tensorPower (t k) (G.state k p.2)) (pureState (ket p.1)))) x')) := by
  have hcomm (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k))
      (x' : Fin (n k) → Bool) (c' : Bool) :
      ((hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
        owsgPurifiedBranch G Z A k p x').trace.re =
      (1 / 2 : ℝ) * (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
        (owsgInput (bitXor p.1 p.2) (tensorPower (t k) (G.state k p.1))
          (tensorPower (t k) (G.state k p.2)) (pureState (ket (if c' then p.2 else p.1))))) x' := by
    have hP : IsProjector (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) :=
      (isProjector_hadamardProj c').kronecker IsProjector.one
    have htr : ((hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
          owsgPurifiedBranch G Z A k p x').trace =
        ((hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ)) *
          owsgPurifiedBranch G Z A k p x' *
          (hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) _ ℂ))ᴴ).trace := by
      rw [Matrix.trace_mul_cycle, hP.isHermitian, hP.mul_self]
    rw [htr, owsgPurifiedBranch_eq]
    have htrH : (hadamardProj c').trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, hadamardProj_apply]
      cases c' <;> norm_num
    rw [conjTranspose_kronecker, conjTranspose_one, QCircuit.evalBranchWithRef_comm_ref,
      (isProjector_hadamardProj c').isHermitian,
      projHadamard_purifiedDeletionState p.1 p.2 c',
      QCircuit.evalBranchWithRef_smul, QCircuit.evalBranchWithRef_kronecker,
      Matrix.trace_smul, Matrix.trace_kronecker, htrH, one_mul,
      smul_eq_mul]
    have hre : ((((1 / 2 : ℝ) : ℂ) * ((owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k)
        (A.circuit k) (bitXor p.1 p.2) p.1 p.2).evalBranch
        (pureState (ket (if c' then p.2 else p.1))) x').trace)).re =
      (1 / 2 : ℝ) * ((owsgRunOp (G.stateGen.circuit k) (t k) (Z.circuit k) (A.circuit k)
        (bitXor p.1 p.2) p.1 p.2).evalBranch
        (pureState (ket (if c' then p.2 else p.1))) x').trace.re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre, ← QCircuit.outcomeProb_eq_re_trace, owsgRunOp_eq_comp, QCircuit.outcomeProb_comp,
      evalChannel_owsgSlotPsi, QCircuit.outcomeProb_comp]
    rfl
  unfold owsgAbortProb
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [hcomm p hp x' true, hcomm p hp x' false]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- **OWSG Hybrid-1 → Hybrid-2 Claim** (`claim:hyb1` analogue for OWSGs):
`TD(owsgHyb1(b), owsgHyb2(b))` is negligible under `SemanticSecureOWSGOpOnStateGen G Z` and
`t`-copy security of `G`. -/
theorem claim_owsg_hyb1 {n m t outW resW : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (hZ : SemanticSecureOWSGOpOnStateGen G Z) (A : QPTFamily outW n resW) (b : Bool) :
    Negligible fun k ↦ Real.toNNReal (traceDistance (owsgHyb1 G Z A k b) (owsgHyb2 G Z A k b)) := by
  -- Step 1: Bound `owsgAbortProb` via `SemanticSecureOWSGOpOnStateGen` + `t`-copy `G.security`.
  have hne_pairs (k : ℕ) : (distinctPairs (n k)).Nonempty :=
    Finset.card_pos.mp (card_distinctPairs (G.n_pos k)).1
  -- Define the real and 0-replaced weighted probabilities for tag 0 (`w₀`) and tag 1 (`w₁`).
  let val0 (k : ℕ) (z x₀ x₁ x : Fin (n k) → Bool) : ℝ :=
    ∑ x' : Fin (n k) → Bool,
      G.w0 k x₀ x' *
        (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
          (owsgInput z (tensorPower (t k) (G.state k x₀))
            (tensorPower (t k) (G.state k x₁)) (pureState (ket x)))) x'
  let val1 (k : ℕ) (z x₀ x₁ x : Fin (n k) → Bool) : ℝ :=
    ∑ x' : Fin (n k) → Bool,
      G.w1 k x₀ x₁ x' *
        (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
          (owsgInput z (tensorPower (t k) (G.state k x₀))
            (tensorPower (t k) (G.state k x₁)) (pureState (ket x)))) x'
  -- Step 1a: Semantic security on `tag = 0` (`|val0(x₀⊕x₁) - val0(0^n)|`).
  have hsem0 : Negligible fun k ↦ Real.toNNReal
      (((distinctPairs (n k)).card : ℝ)⁻¹ *
        ∑ p ∈ distinctPairs (n k),
          |val0 k (bitXor p.1 p.2) p.1 p.2 p.2 - val0 k (bitZero (n k)) p.1 p.2 p.2|) := by
    let gap0 (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
      |val0 k (bitXor p.1 p.2) p.1 p.2 p.2 - val0 k (bitZero (n k)) p.1 p.2 p.2|
    let best (k : ℕ) : (Fin (n k) → Bool) × (Fin (n k) → Bool) :=
      Classical.choose (Finset.exists_max_image (distinctPairs (n k)) (gap0 k) (hne_pairs k))
    have hbest_max (k : ℕ) : ∀ p ∈ distinctPairs (n k), gap0 k p ≤ gap0 k (best k) :=
      (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (gap0 k)
        (hne_pairs k))).2
    -- QPT distinguisher `D₀` running `A`, preparing fresh `φ_{best.1}`, and running `G.ver`.
    let prepPhi0 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) m :=
      (QPTFamily.constPrep G.poly_n fun k ↦ (best k).1).comp G.stateGen
    let D₀ : QPTFamily outW (fun _ ↦ 1) (fun _ ↦ 0) :=
      (((A.dropQuantum.decohClassical G.poly_n).tensor prepPhi0).relabelIn
        (fun k ↦ finCongr (Nat.add_zero (outW k)).symm)).comp G.ver
    have hD0_eq (k : ℕ) (zVal : Fin (n k) → Bool) :
        (D₀.circuit k).acceptProb ((Z.circuit k).evalChannel
            (owsgInput zVal (tensorPower (t k) (G.state k (best k).1))
              (tensorPower (t k) (G.state k (best k).2)) (pureState (ket (best k).2)))) =
          val0 k zVal (best k).1 (best k).2 (best k).2 := by
      set ρ := (Z.circuit k).evalChannel
        (owsgInput zVal (tensorPower (t k) (G.state k (best k).1))
          (tensorPower (t k) (G.state k (best k).2)) (pureState (ket (best k).2)))
      have hρ_dm : IsDensityMatrix ρ :=
        QCircuit.isDensityMatrix_evalChannel _ (isDensityMatrix_owsgInput _
          (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
          (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
          (isDensityMatrix_pureState (norm_ket _)))
      simp only [D₀, prepPhi0, QPTFamily.comp_circuit, QPTFamily.relabelIn_circuit,
        QPTFamily.tensor_circuit, QPTFamily.decohClassical_circuit, QPTFamily.dropQuantum_circuit,
        QPTFamily.constPrep_circuit]
      rw [QCircuit.acceptProb_comp, evalChannel_relabelIn]
      have hpad : Matrix.of (fun u v ↦
            ρ (u ∘ finCongr (Nat.add_zero (outW k)).symm)
              (v ∘ finCongr (Nat.add_zero (outW k)).symm)) =
          tensorBits ρ (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) :=
        (tensorBits_one_right ρ).symm
      rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_comp,
        QCircuit.evalChannel_constPrep, QCircuit.evalChannel_decohClassical _ hρ_dm.posSemidef,
        tensorBits_sum_left]
      simp_rw [tensorBits_smul_left]
      rw [QCircuit.acceptProb_eq_outcomeProb, QCircuit.outcomeProb_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [QCircuit.outcomeProb_dropQuantum, ← QCircuit.acceptProb_eq_outcomeProb]
      dsimp only [ρ]
      rw [OneWayStateGenerator.w0_eq_verProb, OneWayStateGenerator.verProb_eq_acceptProb,
        OneWayStateGenerator.state_eq_evalChannel]
      ring
    refine negligible_toNNReal_of_le (hZ D₀ (fun k ↦ bitXor (best k).1 (best k).2)
      (fun k ↦ (best k).1) (fun k ↦ (best k).2) (fun k ↦ (best k).2)) fun k ↦ ?_
    rw [hD0_eq k (bitXor (best k).1 (best k).2), hD0_eq k (bitZero (n k))]
    have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
      Nat.cast_pos.mpr (card_distinctPairs (G.n_pos k)).1
    calc
      ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), gap0 k p
        ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ _p ∈ distinctPairs (n k), gap0 k (best k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ hbest_max k p hp) (by positivity)
      _ = gap0 k (best k) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos),
            one_mul]
  -- Step 1b: Semantic security on `tag = 1` (`|val1(x₀⊕x₁) - val1(0^n)|`).
  have hsem1 : Negligible fun k ↦ Real.toNNReal
      (((distinctPairs (n k)).card : ℝ)⁻¹ *
        ∑ p ∈ distinctPairs (n k),
          |val1 k (bitXor p.1 p.2) p.1 p.2 p.1 - val1 k (bitZero (n k)) p.1 p.2 p.1|) := by
    let gap1 (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : ℝ :=
      |val1 k (bitXor p.1 p.2) p.1 p.2 p.1 - val1 k (bitZero (n k)) p.1 p.2 p.1|
    let best (k : ℕ) : (Fin (n k) → Bool) × (Fin (n k) → Bool) :=
      Classical.choose (Finset.exists_max_image (distinctPairs (n k)) (gap1 k) (hne_pairs k))
    have hbest_max (k : ℕ) : ∀ p ∈ distinctPairs (n k), gap1 k p ≤ gap1 k (best k) :=
      (Classical.choose_spec (Finset.exists_max_image (distinctPairs (n k)) (gap1 k)
        (hne_pairs k))).2
    -- QPT distinguisher `D₁`: runs `A`, copies `x'`, prepares fresh `(φ_{best.1}, φ_{best.2})`,
    -- runs `G.ver ⊗ G.ver`, and combines with `notAndGate`.
    let prepPhi0 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) m :=
      (QPTFamily.constPrep G.poly_n fun k ↦ (best k).1).comp G.stateGen
    let prepPhi1 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) m :=
      (QPTFamily.constPrep G.poly_n fun k ↦ (best k).2).comp G.stateGen
    let runAcopy : QPTFamily outW (fun _ ↦ 0) (fun k ↦ n k + n k) :=
      (A.dropQuantum.decohClassical G.poly_n).comp (QPTFamily.copyClassical G.poly_n)
    let prepBoth : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k + m k) :=
      prepPhi0.tensor prepPhi1
    let stage1 : QPTFamily outW (fun _ ↦ 0) (fun k ↦ (n k + n k) + (m k + m k)) :=
      (runAcopy.tensor prepBoth).relabelIn (fun k ↦ finCongr (Nat.add_zero (outW k)).symm)
    let stage2 : QPTFamily (fun k ↦ (n k + n k) + (m k + m k)) (fun _ ↦ 1) (fun _ ↦ 0) :=
      (((G.ver.decohClassical (PolynomiallyBounded.const 1)).tensor
        (G.ver.decohClassical (PolynomiallyBounded.const 1))).comp QPTFamily.notAndGate).relabelIn
        (fun k ↦ routeTwoVerLeft (n k) (m k))
    let D₁ : QPTFamily outW (fun _ ↦ 1) (fun _ ↦ 0) := stage1.comp stage2
    have hD1_eq (k : ℕ) (zVal : Fin (n k) → Bool) :
        (D₁.circuit k).acceptProb ((Z.circuit k).evalChannel
            (owsgInput zVal (tensorPower (t k) (G.state k (best k).1))
              (tensorPower (t k) (G.state k (best k).2)) (pureState (ket (best k).1)))) =
          val1 k zVal (best k).1 (best k).2 (best k).1 := by
      set ρ := (Z.circuit k).evalChannel
        (owsgInput zVal (tensorPower (t k) (G.state k (best k).1))
          (tensorPower (t k) (G.state k (best k).2)) (pureState (ket (best k).1)))
      have hρ_dm : IsDensityMatrix ρ :=
        QCircuit.isDensityMatrix_evalChannel _ (isDensityMatrix_owsgInput _
          (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
          (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
          (isDensityMatrix_pureState (norm_ket _)))
      have h11 : (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
          tensorBits (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
            (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) := by
        ext u v
        have h0 : ∀ a : Fin 0 → Bool, a = Fin.elim0 := fun a ↦ funext fun i ↦ Fin.elim0 i
        rw [h0 u, h0 v]; simp [tensorBits_apply]
      have hstage1 : (stage1.circuit k).evalChannel ρ =
          ∑ x' : Fin (n k) → Bool, ((A.circuit k).outcomeProb ρ x' : ℂ) •
            tensorBits (tensorBits (pureState (ket x')) (pureState (ket x')))
              (tensorBits (G.state k (best k).1) (G.state k (best k).2)) := by
        simp only [stage1, runAcopy, prepBoth, prepPhi0, prepPhi1, QPTFamily.relabelIn_circuit,
          QPTFamily.tensor_circuit, QPTFamily.comp_circuit, QPTFamily.decohClassical_circuit,
          QPTFamily.dropQuantum_circuit, QPTFamily.copyClassical_circuit,
          QPTFamily.constPrep_circuit]
        rw [evalChannel_relabelIn]
        have hpad : Matrix.of (fun u v ↦
              ρ (u ∘ finCongr (Nat.add_zero (outW k)).symm)
                (v ∘ finCongr (Nat.add_zero (outW k)).symm)) =
            tensorBits ρ (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) :=
          (tensorBits_one_right ρ).symm
        rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_comp,
          QCircuit.evalChannel_decohClassical _ hρ_dm.posSemidef, QCircuit.evalChannel_sum]
        have hboth :
            (((QCircuit.constPrep (best k).1).comp (G.stateGen.circuit k)).tensor
              ((QCircuit.constPrep (best k).2).comp (G.stateGen.circuit k))).evalChannel 1 =
            tensorBits (G.state k (best k).1) (G.state k (best k).2) := by
          rw [h11, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_comp,
            QCircuit.evalChannel_constPrep, QCircuit.evalChannel_comp,
            QCircuit.evalChannel_constPrep]
          rfl
        rw [hboth, tensorBits_sum_left]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [QCircuit.evalChannel_smul, QCircuit.evalChannel_copyClassical,
          QCircuit.outcomeProb_dropQuantum, tensorBits_smul_left]
      simp only [D₁, QPTFamily.comp_circuit]
      rw [QCircuit.acceptProb_comp, hstage1]
      simp only [stage2, QPTFamily.relabelIn_circuit, QPTFamily.comp_circuit,
        QPTFamily.tensor_circuit, QPTFamily.decohClassical_circuit, QPTFamily.notAndGate_circuit]
      rw [QCircuit.acceptProb_eq_outcomeProb, QCircuit.outcomeProb_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [outcomeProb_relabelIn, ← QCircuit.acceptProb_eq_outcomeProb,
        matrix_of_routeTwoVerLeft, QCircuit.acceptProb_notAndGate_tensor _ _
        (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket x'))
          (G.isDensityMatrix_state k (best k).1))
        (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket x'))
          (G.isDensityMatrix_state k (best k).2))]
      simp_rw [OneWayStateGenerator.w1_eq_mul, OneWayStateGenerator.verProb_eq_acceptProb]
      ring
    refine negligible_toNNReal_of_le (hZ D₁ (fun k ↦ bitXor (best k).1 (best k).2)
      (fun k ↦ (best k).1) (fun k ↦ (best k).2) (fun k ↦ (best k).1)) fun k ↦ ?_
    rw [hD1_eq k (bitXor (best k).1 (best k).2), hD1_eq k (bitZero (n k))]
    have hcard_pos : (0 : ℝ) < (distinctPairs (n k)).card :=
      Nat.cast_pos.mpr (card_distinctPairs (G.n_pos k)).1
    calc
      ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ p ∈ distinctPairs (n k), gap1 k p
        ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * ∑ _p ∈ distinctPairs (n k), gap1 k (best k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ hbest_max k p hp) (by positivity)
      _ = gap1 k (best k) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos),
            one_mul]
  -- Step 1c: OWSG `t`-copy security on the `0^n` averages for both tags!
  have howsg0 : Negligible fun k ↦ Real.toNNReal
      (((distinctPairs (n k)).card : ℝ)⁻¹ *
        ∑ p ∈ distinctPairs (n k), val0 k (bitZero (n k)) p.1 p.2 p.2) := by
    let avg0 (k : ℕ) (x₁ : Fin (n k) → Bool) : ℝ :=
      (1 / (2 : ℝ) ^ n k) * ∑ x₀ : Fin (n k) → Bool, val0 k (bitZero (n k)) x₀ x₁ x₁
    have hne_fin (k : ℕ) : (Finset.univ : Finset (Fin (n k) → Bool)).Nonempty :=
      ⟨bitZero (n k), Finset.mem_univ _⟩
    let x₁Star (k : ℕ) : Fin (n k) → Bool :=
      Classical.choose (Finset.exists_max_image Finset.univ (avg0 k) (hne_fin k))
    have hx1_max (k : ℕ) : ∀ x₁, avg0 k x₁ ≤ avg0 k (x₁Star k) := fun x₁ ↦
      (Classical.choose_spec (Finset.exists_max_image Finset.univ (avg0 k) (hne_fin k))).2
        x₁ (Finset.mem_univ _)
    let prepX1 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k * t k) :=
      QPTFamily.prepTensorPower ht ((QPTFamily.constPrep G.poly_n x₁Star).comp G.stateGen)
    let slot0 : QPTFamily (fun k ↦ m k * t k) (fun _ ↦ 0)
        (fun k ↦ ((n k + m k * t k) + m k * t k) + n k) :=
      ((((QPTFamily.constPrep G.poly_n fun k ↦ bitZero (n k)).tensor
          (QPTFamily.id (G.poly_m.mul ht))).tensor prepX1).tensor
          (QPTFamily.constPrep G.poly_n x₁Star)).relabelIn
        (fun k ↦ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega))
    let I₀ : QPTFamily (fun k ↦ m k * t k) n (fun _ ↦ 0) :=
      (slot0.comp Z).comp A.dropQuantum
    have hI0_eq (k : ℕ) (x₀ x' : Fin (n k) → Bool) :
        (I₀.circuit k).outcomeProb (tensorPower (t k) (G.state k x₀)) x' =
          (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
            (owsgInput (bitZero (n k)) (tensorPower (t k) (G.state k x₀))
              (tensorPower (t k) (G.state k (x₁Star k))) (pureState (ket (x₁Star k))))) x' := by
      have hslot : (slot0.circuit k).evalChannel (tensorPower (t k) (G.state k x₀)) =
          owsgInput (bitZero (n k)) (tensorPower (t k) (G.state k x₀))
            (tensorPower (t k) (G.state k (x₁Star k))) (pureState (ket (x₁Star k))) := by
        simp only [slot0, prepX1, QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit,
          QPTFamily.constPrep_circuit, QPTFamily.id_circuit, QPTFamily.prepTensorPower_circuit,
          QPTFamily.comp_circuit]
        rw [evalChannel_relabelIn]
        have hpad :
            Matrix.of (fun u v ↦ (tensorPower (t k) (G.state k x₀))
              (u ∘ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega))
              (v ∘ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega))) =
            tensorBits (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
              (tensorPower (t k) (G.state k x₀))) (1 : Matrix (Fin 0 → Bool) _ ℂ))
              (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
          ext u v
          have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
          simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
          rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, mul_one,
            mul_one]
          have hu : u ∘ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega) =
              (splitBits 0 (m k * t k) (splitBits (0 + m k * t k) 0
                (splitBits ((0 + m k * t k) + 0) 0 u).1).1).2 :=
            funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
          have hv : v ∘ finCongr (show m k * t k = ((0 + m k * t k) + 0) + 0 by omega) =
              (splitBits 0 (m k * t k) (splitBits (0 + m k * t k) 0
                (splitBits ((0 + m k * t k) + 0) 0 v).1).1).2 :=
            funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
          rw [hu, hv]
        rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
          QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_constPrep,
          QCircuit.evalChannel_id, QCircuit.evalChannel_prepTensorPower,
          QCircuit.evalChannel_comp, QCircuit.evalChannel_constPrep]
        rfl
      simp only [I₀, QPTFamily.comp_circuit, QPTFamily.dropQuantum_circuit]
      rw [QCircuit.outcomeProb_comp, QCircuit.evalChannel_comp, hslot,
        QCircuit.outcomeProb_dropQuantum]
    refine negligible_toNNReal_of_le
      (negligible_toNNReal_const_mul (show (0 : ℝ) ≤ 2 by norm_num) (G.security t ht I₀)) fun k ↦ ?_
    have hw_le : ((distinctPairs (n k)).card : ℝ)⁻¹ ≤ 2 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) :=
      (card_distinctPairs (G.n_pos k)).2
    have hval_nn (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
        0 ≤ val0 k (bitZero (n k)) p.1 p.2 p.2 :=
      Finset.sum_nonneg fun x' _ ↦ mul_nonneg (G.w0_nonneg k p.1 x')
        ((A.circuit k).outcomeProb_nonneg (QCircuit.isDensityMatrix_evalChannel _
          (isDensityMatrix_owsgInput _
            (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
            (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
            (isDensityMatrix_pureState (norm_ket _)))).posSemidef x')
    have hsum_le :
        ∑ p ∈ distinctPairs (n k), val0 k (bitZero (n k)) p.1 p.2 p.2 ≤
          ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * avg0 k (x₁Star k) := by
      calc
        _ ≤ ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool), val0 k (bitZero (n k)) p.1 p.2 p.2 :=
          Finset.sum_le_univ_sum_of_nonneg hval_nn
        _ = ∑ x₁ : Fin (n k) → Bool, (2 : ℝ) ^ n k * avg0 k x₁ := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          dsimp only [avg0]
          rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
        _ ≤ ∑ _x₁ : Fin (n k) → Bool, (2 : ℝ) ^ n k * avg0 k (x₁Star k) :=
          Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left (hx1_max k x₁) (by positivity)
        _ = ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * avg0 k (x₁Star k) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
    have hI0_sum :
        avg0 k (x₁Star k) =
          (1 / (2 : ℝ) ^ n k) *
            ∑ x₀ : Fin (n k) → Bool, ∑ x' : Fin (n k) → Bool,
              (I₀.circuit k).outcomeProb (tensorPower (t k) (G.state k x₀)) x' *
                G.verProb k x' x₀ := by
      dsimp only [avg0, val0]
      congr 1
      refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [hI0_eq k x₀ x', OneWayStateGenerator.w0_eq_verProb]
      ring
    calc
      ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k), val0 k (bitZero (n k)) p.1 p.2 p.2
        ≤ (2 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k)) *
            (((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * avg0 k (x₁Star k)) :=
          mul_le_mul hw_le hsum_le (Finset.sum_nonneg fun p _ ↦ hval_nn p) (by positivity)
      _ = 2 * avg0 k (x₁Star k) := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ n k * (2 : ℝ) ^ n k := by positivity
          field_simp [ne_of_gt hpos]
      _ = 2 * ((1 / (2 : ℝ) ^ n k) *
            ∑ x₀ : Fin (n k) → Bool, ∑ x' : Fin (n k) → Bool,
              (I₀.circuit k).outcomeProb (tensorPower (t k) (G.state k x₀)) x' *
                G.verProb k x' x₀) := by rw [hI0_sum]
  -- Step 1d: OWSG `t`-copy security on `tag = 1` (bounding `w₁ ≤ verProb k x' x₁`).
  have howsg1 : Negligible fun k ↦ Real.toNNReal
      (((distinctPairs (n k)).card : ℝ)⁻¹ *
        ∑ p ∈ distinctPairs (n k), val1 k (bitZero (n k)) p.1 p.2 p.1) := by
    let val1Ub (k : ℕ) (x₀ x₁ : Fin (n k) → Bool) : ℝ :=
      ∑ x' : Fin (n k) → Bool,
        G.verProb k x' x₁ *
          (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
            (owsgInput (bitZero (n k)) (tensorPower (t k) (G.state k x₀))
              (tensorPower (t k) (G.state k x₁)) (pureState (ket x₀)))) x'
    let avg1 (k : ℕ) (x₀ : Fin (n k) → Bool) : ℝ :=
      (1 / (2 : ℝ) ^ n k) * ∑ x₁ : Fin (n k) → Bool, val1Ub k x₀ x₁
    have hne_fin (k : ℕ) : (Finset.univ : Finset (Fin (n k) → Bool)).Nonempty :=
      ⟨bitZero (n k), Finset.mem_univ _⟩
    let x₀Star (k : ℕ) : Fin (n k) → Bool :=
      Classical.choose (Finset.exists_max_image Finset.univ (avg1 k) (hne_fin k))
    have hx0_max (k : ℕ) : ∀ x₀, avg1 k x₀ ≤ avg1 k (x₀Star k) := fun x₀ ↦
      (Classical.choose_spec (Finset.exists_max_image Finset.univ (avg1 k) (hne_fin k))).2
        x₀ (Finset.mem_univ _)
    let prepX0 : QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) (fun k ↦ m k * t k) :=
      QPTFamily.prepTensorPower ht ((QPTFamily.constPrep G.poly_n x₀Star).comp G.stateGen)
    let slot1 : QPTFamily (fun k ↦ m k * t k) (fun _ ↦ 0)
        (fun k ↦ ((n k + m k * t k) + m k * t k) + n k) :=
      ((((QPTFamily.constPrep G.poly_n fun k ↦ bitZero (n k)).tensor prepX0).tensor
          (QPTFamily.id (G.poly_m.mul ht))).tensor
          (QPTFamily.constPrep G.poly_n x₀Star)).relabelIn
        (fun k ↦ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega))
    let I₁ : QPTFamily (fun k ↦ m k * t k) n (fun _ ↦ 0) :=
      (slot1.comp Z).comp A.dropQuantum
    have hI1_eq (k : ℕ) (x₁ x' : Fin (n k) → Bool) :
        (I₁.circuit k).outcomeProb (tensorPower (t k) (G.state k x₁)) x' =
          (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
            (owsgInput (bitZero (n k)) (tensorPower (t k) (G.state k (x₀Star k)))
              (tensorPower (t k) (G.state k x₁)) (pureState (ket (x₀Star k))))) x' := by
      have hslot : (slot1.circuit k).evalChannel (tensorPower (t k) (G.state k x₁)) =
          owsgInput (bitZero (n k)) (tensorPower (t k) (G.state k (x₀Star k)))
            (tensorPower (t k) (G.state k x₁)) (pureState (ket (x₀Star k))) := by
        simp only [slot1, prepX0, QPTFamily.relabelIn_circuit, QPTFamily.tensor_circuit,
          QPTFamily.constPrep_circuit, QPTFamily.id_circuit, QPTFamily.prepTensorPower_circuit,
          QPTFamily.comp_circuit]
        rw [evalChannel_relabelIn]
        have hpad :
            Matrix.of (fun u v ↦ (tensorPower (t k) (G.state k x₁))
              (u ∘ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega))
              (v ∘ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega))) =
            tensorBits (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
              (1 : Matrix (Fin 0 → Bool) _ ℂ)) (tensorPower (t k) (G.state k x₁)))
              (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
          ext u v
          have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
          simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
          rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, one_mul,
            mul_one]
          have hu : u ∘ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega) =
              (splitBits (0 + 0) (m k * t k) (splitBits ((0 + 0) + m k * t k) 0 u).1).2 :=
            funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
          have hv : v ∘ finCongr (show m k * t k = ((0 + 0) + m k * t k) + 0 by omega) =
              (splitBits (0 + 0) (m k * t k) (splitBits ((0 + 0) + m k * t k) 0 v).1).2 :=
            funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
          rw [hu, hv]
        rw [hpad, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
          QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_constPrep,
          QCircuit.evalChannel_prepTensorPower, QCircuit.evalChannel_comp,
          QCircuit.evalChannel_constPrep, QCircuit.evalChannel_id]
        rfl
      simp only [I₁, QPTFamily.comp_circuit, QPTFamily.dropQuantum_circuit]
      rw [QCircuit.outcomeProb_comp, QCircuit.evalChannel_comp, hslot,
        QCircuit.outcomeProb_dropQuantum]
    refine negligible_toNNReal_of_le
      (negligible_toNNReal_const_mul (show (0 : ℝ) ≤ 2 by norm_num) (G.security t ht I₁)) fun k ↦ ?_
    have hw_le : ((distinctPairs (n k)).card : ℝ)⁻¹ ≤ 2 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) :=
      (card_distinctPairs (G.n_pos k)).2
    have hle_ub (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
        val1 k (bitZero (n k)) p.1 p.2 p.1 ≤ val1Ub k p.1 p.2 :=
      Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right (G.w1_le_verProb k p.1 p.2 x')
        ((A.circuit k).outcomeProb_nonneg (QCircuit.isDensityMatrix_evalChannel _
          (isDensityMatrix_owsgInput _
            (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
            (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
            (isDensityMatrix_pureState (norm_ket _)))).posSemidef x')
    have hub_nn (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : 0 ≤ val1Ub k p.1 p.2 :=
      Finset.sum_nonneg fun x' _ ↦ mul_nonneg (G.verProb_nonneg k x' p.2)
        ((A.circuit k).outcomeProb_nonneg (QCircuit.isDensityMatrix_evalChannel _
          (isDensityMatrix_owsgInput _
            (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
            (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
            (isDensityMatrix_pureState (norm_ket _)))).posSemidef x')
    have hval1_nn (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
        0 ≤ val1 k (bitZero (n k)) p.1 p.2 p.1 :=
      Finset.sum_nonneg fun x' _ ↦ mul_nonneg (G.w1_nonneg k p.1 p.2 x')
        ((A.circuit k).outcomeProb_nonneg (QCircuit.isDensityMatrix_evalChannel _
          (isDensityMatrix_owsgInput _
            (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
            (isDensityMatrix_tensorPower _ (G.isDensityMatrix_state k _))
            (isDensityMatrix_pureState (norm_ket _)))).posSemidef x')
    have hsum_le :
        ∑ p ∈ distinctPairs (n k), val1 k (bitZero (n k)) p.1 p.2 p.1 ≤
          ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * avg1 k (x₀Star k) := by
      calc
        _ ≤ ∑ p ∈ distinctPairs (n k), val1Ub k p.1 p.2 :=
          Finset.sum_le_sum fun p _ ↦ hle_ub p
        _ ≤ ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool), val1Ub k p.1 p.2 :=
          Finset.sum_le_univ_sum_of_nonneg hub_nn
        _ = ∑ x₀ : Fin (n k) → Bool, (2 : ℝ) ^ n k * avg1 k x₀ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
          dsimp only [avg1]
          rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
        _ ≤ ∑ _x₀ : Fin (n k) → Bool, (2 : ℝ) ^ n k * avg1 k (x₀Star k) :=
          Finset.sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_left (hx0_max k x₀) (by positivity)
        _ = ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * avg1 k (x₀Star k) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
    have hI1_sum :
        avg1 k (x₀Star k) =
          (1 / (2 : ℝ) ^ n k) *
            ∑ x₁ : Fin (n k) → Bool, ∑ x' : Fin (n k) → Bool,
              (I₁.circuit k).outcomeProb (tensorPower (t k) (G.state k x₁)) x' *
                G.verProb k x' x₁ := by
      dsimp only [avg1, val1Ub]
      congr 1
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [hI1_eq k x₁ x']; ring
    calc
      ((distinctPairs (n k)).card : ℝ)⁻¹ *
          ∑ p ∈ distinctPairs (n k), val1 k (bitZero (n k)) p.1 p.2 p.1
        ≤ (2 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k)) *
            (((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * avg1 k (x₀Star k)) :=
          mul_le_mul hw_le hsum_le (Finset.sum_nonneg fun p _ ↦ hval1_nn p) (by positivity)
      _ = 2 * avg1 k (x₀Star k) := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ n k * (2 : ℝ) ^ n k := by positivity
          field_simp [ne_of_gt hpos]
      _ = 2 * ((1 / (2 : ℝ) ^ n k) *
            ∑ x₁ : Fin (n k) → Bool, ∑ x' : Fin (n k) → Bool,
              (I₁.circuit k).outcomeProb (tensorPower (t k) (G.state k x₁)) x' *
                G.verProb k x' x₁) := by rw [hI1_sum]
  -- Combine Steps 1a–1d into `Negligible (owsgAbortProb)` and apply `traceDistance_optionBlock`.
  have hab_negl : Negligible fun k ↦ Real.toNNReal (owsgAbortProb G Z A k) := by
    refine negligible_toNNReal_of_le
      (negligible_toNNReal_const_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (negligible_toNNReal_add (negligible_toNNReal_add hsem0 howsg0)
          (negligible_toNNReal_add hsem1 howsg1))) fun k ↦ ?_
    rw [owsgAbortProb_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hsplit :
        ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              ∑ x' : Fin (n k) → Bool,
                (G.w0 k p.1 x' *
                  (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
                    (owsgInput (bitXor p.1 p.2) (tensorPower (t k) (G.state k p.1))
                      (tensorPower (t k) (G.state k p.2)) (pureState (ket p.2)))) x' +
                 G.w1 k p.1 p.2 x' *
                  (A.circuit k).outcomeProb ((Z.circuit k).evalChannel
                    (owsgInput (bitXor p.1 p.2) (tensorPower (t k) (G.state k p.1))
                      (tensorPower (t k) (G.state k p.2)) (pureState (ket p.1)))) x') =
          ((distinctPairs (n k)).card : ℝ)⁻¹ *
            ∑ p ∈ distinctPairs (n k),
              (val0 k (bitXor p.1 p.2) p.1 p.2 p.2 + val1 k (bitXor p.1 p.2) p.1 p.2 p.1) := by
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_add_distrib
    rw [hsplit]
    have hle_sum :
        ∑ p ∈ distinctPairs (n k),
            (val0 k (bitXor p.1 p.2) p.1 p.2 p.2 + val1 k (bitXor p.1 p.2) p.1 p.2 p.1) ≤
          (∑ p ∈ distinctPairs (n k),
            |val0 k (bitXor p.1 p.2) p.1 p.2 p.2 - val0 k (bitZero (n k)) p.1 p.2 p.2|) +
          (∑ p ∈ distinctPairs (n k), val0 k (bitZero (n k)) p.1 p.2 p.2) +
          ((∑ p ∈ distinctPairs (n k),
            |val1 k (bitXor p.1 p.2) p.1 p.2 p.1 - val1 k (bitZero (n k)) p.1 p.2 p.1|) +
          (∑ p ∈ distinctPairs (n k), val1 k (bitZero (n k)) p.1 p.2 p.1)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have h0 := le_abs_self (val0 k (bitXor p.1 p.2) p.1 p.2 p.2 -
        val0 k (bitZero (n k)) p.1 p.2 p.2)
      have h1 := le_abs_self (val1 k (bitXor p.1 p.2) p.1 p.2 p.1 -
        val1 k (bitZero (n k)) p.1 p.2 p.1)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle_sum
      (by positivity : 0 ≤ ((distinctPairs (n k)).card : ℝ)⁻¹)
    linarith
  refine negligible_toNNReal_of_le
    (negligible_toNNReal_const_mul (show (0 : ℝ) ≤ 2 by norm_num)
      (negligible_toNNReal_sqrt hab_negl)) fun k ↦ ?_
  rw [owsgHyb1_eq_optionBlock, owsgHyb2_eq_optionBlock, traceDistance_optionBlock]
  have htr_le :
      |(owsgHyb1Main G Z A k b).trace.re - (owsgHyb2Main G Z A k b).trace.re| ≤
        traceNorm (owsgHyb1Main G Z A k b - owsgHyb2Main G Z A k b) := by
    have : (owsgHyb1Main G Z A k b).trace.re - (owsgHyb2Main G Z A k b).trace.re =
        (owsgHyb1Main G Z A k b - owsgHyb2Main G Z A k b).trace.re := by
      rw [Matrix.trace_sub, Complex.sub_re]
    rw [this]
    exact abs_re_trace_le_traceNorm _
  have htn := owsgHyb1_hyb2_traceNorm_le G Z A k b
  have hsub : (1 - (owsgHyb1Main G Z A k b).trace.re) - (1 - (owsgHyb2Main G Z A k b).trace.re) =
      -((owsgHyb1Main G Z A k b).trace.re - (owsgHyb2Main G Z A k b).trace.re) := by ring
  rw [hsub, abs_neg]
  unfold traceDistance
  linarith

/-! ### Multi-Copy and Single-Copy Main OWSG Theorems (`thm:main-OWSG`) -/

/-- **Multi-copy OWSG Deletion Theorem** (basis/stateGen-specialized hypothesis, covering Remark
`main.tex:1143` for any polynomial copy count `t(λ)`). -/
theorem main_theorem_owsg_multi_onStateGen {n m t outW resW : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (hZ : SemanticSecureOWSGOpOnStateGen G Z) (A : QPTFamily outW n resW) :
    Negligible fun k ↦ Real.toNNReal (traceDistance (owsgHyb0 G Z A k false)
      (owsgHyb0 G Z A k true)) := by
  have h01 := claim_owsg_hyb1 ht G Z hZ A false
  have h11 := claim_owsg_hyb1 ht G Z hZ A true
  refine negligible_toNNReal_of_le
    (negligible_toNNReal_const_mul (show (0 : ℝ) ≤ 2 by norm_num)
      (negligible_toNNReal_add h01 h11)) fun k ↦ ?_
  have hhyb2 := claim_owsg_hyb2 G Z A k
  have htri : traceDistance (owsgHyb1 G Z A k false) (owsgHyb1 G Z A k true) ≤
      traceDistance (owsgHyb1 G Z A k false) (owsgHyb2 G Z A k false) +
      traceDistance (owsgHyb1 G Z A k true) (owsgHyb2 G Z A k true) := by
    calc
      traceDistance (owsgHyb1 G Z A k false) (owsgHyb1 G Z A k true)
        ≤ traceDistance (owsgHyb1 G Z A k false) (owsgHyb2 G Z A k false) +
          traceDistance (owsgHyb2 G Z A k false) (owsgHyb1 G Z A k true) :=
          traceDistance_triangle _ _ _
      _ = traceDistance (owsgHyb1 G Z A k false) (owsgHyb2 G Z A k false) +
          traceDistance (owsgHyb1 G Z A k true) (owsgHyb2 G Z A k true) := by
          rw [hhyb2, traceDistance_comm (owsgHyb2 G Z A k true)]
  have hscale :
      traceDistance (owsgHyb0 G Z A k false) (owsgHyb0 G Z A k true) =
        2 * traceDistance (owsgHyb1 G Z A k false) (owsgHyb1 G Z A k true) := by
    simp_rw [owsgHyb0_eq_optionBlock, owsgHyb1_eq_optionBlock]
    rw [traceDistance_optionBlock, traceDistance_optionBlock,
      claim_owsg_hyb0_eq_two_mul_hyb1 G Z A k false,
      claim_owsg_hyb0_eq_two_mul_hyb1 G Z A k true]
    unfold traceDistance
    rw [← smul_sub, traceNorm_smul]
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by simp
    have htr (b : Bool) : ((2 : ℂ) • owsgHyb1Main G Z A k b).trace.re =
        2 * (owsgHyb1Main G Z A k b).trace.re := by
      rw [Matrix.trace_smul, smul_eq_mul]
      have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hnorm2, htr false, htr true]
    have habs :
        |(1 - 2 * (owsgHyb1Main G Z A k false).trace.re) -
          (1 - 2 * (owsgHyb1Main G Z A k true).trace.re)| =
        2 * |(1 - (owsgHyb1Main G Z A k false).trace.re) -
          (1 - (owsgHyb1Main G Z A k true).trace.re)| := by
      have : (1 - 2 * (owsgHyb1Main G Z A k false).trace.re) -
          (1 - 2 * (owsgHyb1Main G Z A k true).trace.re) =
        2 * ((1 - (owsgHyb1Main G Z A k false).trace.re) -
          (1 - (owsgHyb1Main G Z A k true).trace.re)) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs]
    ring
  linarith

/-- **Multi-copy OWSG Deletion Theorem** under full `SemanticSecureOWSGOp Z`. -/
theorem main_theorem_owsg_multi {n m t outW resW : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n (fun k ↦ m k * t k) outW)
    (hZ : SemanticSecureOWSGOp Z) (A : QPTFamily outW n resW) :
    Negligible fun k ↦ Real.toNNReal (traceDistance (owsgHyb0 G Z A k false)
      (owsgHyb0 G Z A k true)) :=
  main_theorem_owsg_multi_onStateGen ht G Z hZ.toOnStateGen A

/-- Single-copy (`t = 1`) non-aborting block matching `thm:main-OWSG` (`main.tex:1113-1116`)
verbatim on `Z : OWSGQuantumOp n m outW` taking `(z, φ_{x₀}, φ_{x₁}, |ψ⟩)`. -/
@[expose]
noncomputable def owsgSingleHyb0Main {n m outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n m outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ :=
  (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
    ∑ p ∈ distinctPairs (n k),
      ∑ x' : Fin (n k) → Bool,
        (G.pAccept k p.1 p.2 x' : ℂ) •
          (A.circuit k).evalBranch
            ((Z.circuit k).evalChannel
              (owsgInput (bitXor p.1 p.2) (G.state k p.1) (G.state k p.2)
                (pureState (deletionState p.1 p.2 b)))) x'

/-- Single-copy (`t = 1`) certified-deletion experiment output distribution
`\widetilde{\mathcal{Z}}_\lambda^{\mathcal{A}_\lambda}(b)` (`thm:main-OWSG`,
`main.tex:1113-1116`). -/
@[expose]
noncomputable def owsgSingleHyb0 {n m outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n m outW)
    (A : QPTFamily outW n resW) (k : ℕ) (b : Bool) :
    Matrix (Option (Fin (resW k) → Bool)) (Option (Fin (resW k) → Bool)) ℂ :=
  optionBlock (owsgSingleHyb0Main G Z A k b) ((1 - (owsgSingleHyb0Main G Z A k b).trace.re : ℝ) : ℂ)

/-- Equivalence identifying `((n + m * 1) + m * 1) + n` with `((n + m) + m) + n`. -/
def owsgOneCopyEquiv (n m : ℕ) :
    Fin (((n + m * 1) + m * 1) + n) ≃ Fin (((n + m) + m) + n) :=
  finCongr (by omega)

theorem matrix_of_owsgOneCopyEquiv {n m : ℕ} (z : Fin n → Bool)
    (φ₀ φ₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix.of (fun u v ↦
        owsgInput z (tensorPower 1 φ₀) (tensorPower 1 φ₁) ρ
          (u ∘ owsgOneCopyEquiv n m) (v ∘ owsgOneCopyEquiv n m)) =
      owsgInput z φ₀ φ₁ ρ := by
  ext u v
  simp only [Matrix.of_apply, owsgInput_eq_tensorBits, tensorBits_apply]
  have hblocks (w : Fin (((n + m) + m) + n) → Bool) :
      (splitBits n (m * 1) (splitBits (n + m * 1) (m * 1)
          (splitBits ((n + m * 1) + m * 1) n (w ∘ owsgOneCopyEquiv n m)).1).1).1 =
        (splitBits n m (splitBits (n + m) m (splitBits ((n + m) + m) n w).1).1).1 ∧
      (splitBits n (m * 1) (splitBits (n + m * 1) (m * 1)
          (splitBits ((n + m * 1) + m * 1) n (w ∘ owsgOneCopyEquiv n m)).1).1).2 =
        (splitBits n m (splitBits (n + m) m (splitBits ((n + m) + m) n w).1).1).2 ∘
          finCongr (Nat.zero_add m) ∧
      (splitBits (n + m * 1) (m * 1)
          (splitBits ((n + m * 1) + m * 1) n (w ∘ owsgOneCopyEquiv n m)).1).2 =
        (splitBits (n + m) m (splitBits ((n + m) + m) n w).1).2 ∘
          finCongr (Nat.zero_add m) ∧
      (splitBits ((n + m * 1) + m * 1) n (w ∘ owsgOneCopyEquiv n m)).2 =
        (splitBits ((n + m) + m) n w).2 := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · exact congrArg w (Fin.ext (by simp [owsgOneCopyEquiv, finCongr]))
    · exact congrArg w (Fin.ext (by simp [owsgOneCopyEquiv, finCongr]))
    · exact congrArg w (Fin.ext (by simp [owsgOneCopyEquiv, finCongr]))
    · exact congrArg w (Fin.ext (by simp [owsgOneCopyEquiv, finCongr]))
  rcases hblocks u with ⟨hu1, hu2, hu3, hu4⟩
  rcases hblocks v with ⟨hv1, hv2, hv3, hv4⟩
  rw [hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  have hp0 := congrFun (congrFun (tensorPower_one φ₀)
    (splitBits n m (splitBits (n + m) m (splitBits ((n + m) + m) n u).1).1).2)
    (splitBits n m (splitBits (n + m) m (splitBits ((n + m) + m) n v).1).1).2
  have hp1 := congrFun (congrFun (tensorPower_one φ₁)
    (splitBits (n + m) m (splitBits ((n + m) + m) n u).1).2)
    (splitBits (n + m) m (splitBits ((n + m) + m) n v).1).2
  simp only [Matrix.of_apply] at hp0 hp1
  rw [hp0, hp1]

/-- Single-copy (`t = 1`) specialization of `SemanticSecureOWSGOp` restricted to `G.state` and
computational basis states `|x⟩`. -/
@[expose]
def SemanticSecureOWSGOpSingleOnStateGen {n m outW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n m outW) : Prop :=
  ∀ (B : QPTFamily outW (fun _ ↦ 1) (fun _ ↦ 0))
    (z x₀ x₁ x : ∀ k, Fin (n k) → Bool),
    Negligible fun k ↦ Real.toNNReal
      |(B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owsgInput (z k) (G.state k (x₀ k)) (G.state k (x₁ k)) (pureState (ket (x k))))) -
       (B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owsgInput (bitZero (n k)) (G.state k (x₀ k)) (G.state k (x₁ k))
            (pureState (ket (x k)))))|

/-- **Theorem (`thm:main-OWSG`, `main.tex:1107-1124`)** (stateGen-specialized hypothesis):
certified deletion from any post-quantum one-way state generator `G`. -/
theorem main_theorem_owsg_onStateGen {n m outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n m outW)
    (hZ : SemanticSecureOWSGOpSingleOnStateGen G Z) (A : QPTFamily outW n resW) :
    Negligible fun k ↦ Real.toNNReal (traceDistance (owsgSingleHyb0 G Z A k false)
      (owsgSingleHyb0 G Z A k true)) := by
  let Z1 : OWSGQuantumOp n (fun k ↦ m k * 1) outW :=
    Z.relabelIn (fun k ↦ owsgOneCopyEquiv (n k) (m k))
  have hZ1_eval (k : ℕ) (z : Fin (n k) → Bool)
      (φ₀ φ₁ : Matrix (Fin (m k) → Bool) (Fin (m k) → Bool) ℂ)
      (ρ : Matrix (Fin (n k) → Bool) (Fin (n k) → Bool) ℂ) :
      (Z1.circuit k).evalChannel (owsgInput z (tensorPower 1 φ₀) (tensorPower 1 φ₁) ρ) =
        (Z.circuit k).evalChannel (owsgInput z φ₀ φ₁ ρ) := by
    simp only [Z1, QPTFamily.relabelIn_circuit]
    rw [evalChannel_relabelIn]
    congr 1
    exact matrix_of_owsgOneCopyEquiv z φ₀ φ₁ ρ
  have hZ1_sem : SemanticSecureOWSGOpOnStateGen G Z1 := by
    intro B z x₀ x₁ x
    refine negligible_toNNReal_of_le (hZ B z x₀ x₁ x) fun k ↦ ?_
    rw [hZ1_eval, hZ1_eval]
  have hmain := main_theorem_owsg_multi_onStateGen (PolynomiallyBounded.const 1) G Z1 hZ1_sem A
  have heq (k : ℕ) (b : Bool) : owsgSingleHyb0 G Z A k b = owsgHyb0 G Z1 A k b := by
    unfold owsgSingleHyb0
    rw [owsgHyb0_eq_optionBlock]
    suffices hm : owsgSingleHyb0Main G Z A k b = owsgHyb0Main G Z1 A k b by rw [hm]
    unfold owsgSingleHyb0Main
    rw [owsgHyb0Main_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    congr 1
    rw [evalBranch_owsgRunOp, hZ1_eval]
    rfl
  refine negligible_toNNReal_of_le hmain fun k ↦ ?_
  rw [heq k false, heq k true]

/-- **Theorem (`thm:main-OWSG`, `main.tex:1107-1124`)**: verbatim statement assuming full
`SemanticSecureOWSGOp Z`. -/
theorem main_theorem_owsg {n m outW resW : ℕ → ℕ}
    (G : OneWayStateGenerator n m) (Z : OWSGQuantumOp n m outW)
    (hZ : SemanticSecureOWSGOp Z) (A : QPTFamily outW n resW) :
    Negligible fun k ↦ Real.toNNReal (traceDistance (owsgSingleHyb0 G Z A k false)
      (owsgSingleHyb0 G Z A k true)) :=
  main_theorem_owsg_onStateGen G Z
    (fun B z x₀ x₁ x ↦ hZ B z (fun k ↦ G.state k (x₀ k)) (fun k ↦ G.state k (x₁ k))
      (fun k ↦ G.isDensityMatrix_state k (x₀ k)) (fun k ↦ G.isDensityMatrix_state k (x₁ k))
      (fun k ↦ ket (x k)) (fun k ↦ norm_ket (x k))) A

end Papers.arxiv_2304_09846
