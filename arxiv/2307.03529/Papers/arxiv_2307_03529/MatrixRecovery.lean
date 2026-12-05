module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03529.MatrixRIPRecovery
public import Papers.arxiv_2307_03529.MatrixWhiteBoxSIS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# White-Box Adversarially Robust Low-Rank Matrix Recovery (Section 4.1 & Theorem 1.3)

This module formalizes Section 4.1 and Theorem 1.3 (`thm:m-rec-1`) of Ying Feng and David P.
Woodruff, *"Improved Algorithms for White-Box Adversarial Streams"* (`arXiv:2307.03529`),
unconditionally under Assumption 2.3 (`Assumption2_3`) and standard Lean axioms:

- **Modular Bernoulli Sketch & RIP Failure Bound**: `bernSketchUpdate`, `centeredDecode`,
  `bernSketch_decode_eq_matSensingOp`, and `bernoulliRIP_failProb_le`.
- **Algorithm 4 (`alg:m-rec`, `recoverMatrixAlg`)**: maintains the `Õ(n k)`-bit Ajtai SIS sketch
  `v = H vec(X) mod q` together with the exact modular symmetric Bernoulli sketch
  `w = A_unscaled vec(X) mod (2 n² β + 1)` and recovers via `ripEllipsoidRecover`, followed by
  rank, entry-bound, and SIS hash verification.
- **Theorem 4.2 (`recoverMatrix_whiteBox_robust`) & Theorem 1.3 (`thm_m_rec_1`)**: proves `Õ(n k)`
  bit space and white-box robustness against `o(n^{n k})`-time adversaries.
- **Remark 4.3 (`lowRank_matrix_pigeonhole_lower_bound`)**: proves the `Ω(n k')`-bit state lower
  bound for white-box low-rank matrix recovery via pigeonhole on binary matrices supported on the
  first `k'` columns.
-/

open Filter Topology
open scoped NNReal ENNReal BigOperators Matrix
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace Papers.arxiv_2307_03529

public section

/-! ### Part 1: Modular Bernoulli Sketch and Exponential RIP Failure Bound -/

section BernSketchAndRIP

/-- One-step update of the unscaled modular Bernoulli sketch in `ZMod M`. -/
@[expose] def bernSketchUpdate {α n M : ℕ} (ω : Fin α → (Fin n × Fin n) → Bool)
    (w : Fin α → ZMod M) (u : TurnstileUpdate (n * n)) : Fin α → ZMod M :=
  let p := finProdFinEquiv.symm u.idx
  fun t ↦ w t + (u.delta : ZMod M) * (if ω t p then 1 else -1)

theorem bernSketchUpdate_foldl_eq {α n M : ℕ} (ω : Fin α → (Fin n × Fin n) → Bool)
    (s : List (TurnstileUpdate (n * n))) (t : Fin α) :
    s.foldl (bernSketchUpdate ω) (0 : Fin α → ZMod M) t =
      ((∑ i : Fin n, ∑ j : Fin n,
          (if ω t (i, j) then (1 : ℤ) else -1) * vecToMat (streamVec s) i j : ℤ) : ZMod M) := by
  induction s using List.reverseRecOn with
  | nil =>
    simp [streamVec_nil, vecToMat_apply]
  | append_singleton s u ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [bernSketchUpdate]
    rw [ih]
    let p := finProdFinEquiv.symm u.idx
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n,
          (if ω t (i, j) then (1 : ℤ) else -1) * vecToMat (streamVec (s ++ [u])) i j) =
        (∑ i : Fin n, ∑ j : Fin n,
          (if ω t (i, j) then (1 : ℤ) else -1) * vecToMat (streamVec s) i j) +
        (if ω t p then (1 : ℤ) else -1) * u.delta := by
      have hterm : ∀ i j : Fin n,
          (if ω t (i, j) then (1 : ℤ) else -1) * vecToMat (streamVec (s ++ [u])) i j =
          (if ω t (i, j) then (1 : ℤ) else -1) * vecToMat (streamVec s) i j +
            if (i, j) = p then (if ω t p then (1 : ℤ) else -1) * u.delta else 0 := by
        intro i j
        simp only [vecToMat_apply, streamVec_concat_apply]
        have hiff : finProdFinEquiv (i, j) = u.idx ↔ (i, j) = p :=
          (Equiv.eq_symm_apply finProdFinEquiv).symm
        by_cases hij : (i, j) = p
        · rw [ite_eq_left (hiff.mpr hij), ite_eq_left hij, hij, mul_add]
        · rw [ite_eq_right (mt hiff.mp hij), ite_eq_right hij, add_zero, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [← Fintype.sum_prod_type', Finset.sum_eq_single p]
      · simp
      · intro q _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hsum, Int.cast_add, Int.cast_mul]
    congr 1
    rw [mul_comm]
    congr 1
    change (if ω t p = true then (1 : ZMod M) else -1) =
      (((if ω t p = true then (1 : ℤ) else -1) : ℤ) : ZMod M)
    cases ω t p <;> simp

/-- Centered representative in `(-(M/2), M/2]` decoding an element of `ZMod M` back to `ℤ`. -/
@[expose] def centeredDecode {M : ℕ} (z : ZMod M) : ℤ :=
  if 2 * z.val < M then (z.val : ℤ) else (z.val : ℤ) - (M : ℤ)

theorem centeredDecode_intCast {M : ℕ} [NeZero M] {a : ℤ} (h : 2 * |a| < (M : ℤ)) :
    centeredDecode (a : ZMod M) = a := by
  have hMpos : 0 < M := NeZero.pos M
  have hMz : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hMpos
  have hval : ((a : ZMod M).val : ℤ) = a % (M : ℤ) := ZMod.val_intCast a
  dsimp only [centeredDecode]
  by_cases ha : 0 ≤ a
  · have ha_lt : a < (M : ℤ) := by rw [abs_of_nonneg ha] at h; omega
    have hmod : a % (M : ℤ) = a := Int.emod_eq_of_lt ha ha_lt
    have hv : ((a : ZMod M).val : ℤ) = a := hval.trans hmod
    have hcond : 2 * (a : ZMod M).val < M := by
      have : (2 * (a : ZMod M).val : ℤ) < (M : ℤ) := by
        rw [abs_of_nonneg ha] at h; linarith
      exact_mod_cast this
    rw [ite_eq_left hcond, hv]
  · push Not at ha
    have ha_neg : -(M : ℤ) < a := by rw [abs_of_neg ha] at h; omega
    have hmod : a % (M : ℤ) = a + (M : ℤ) := by
      have h1 : (a + (M : ℤ)) % (M : ℤ) = a + (M : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    have hv : ((a : ZMod M).val : ℤ) = a + (M : ℤ) := hval.trans hmod
    have hcond : ¬ 2 * (a : ZMod M).val < M := by
      intro hlt
      have : (2 * (a : ZMod M).val : ℤ) < (M : ℤ) := by exact_mod_cast hlt
      rw [abs_of_neg ha] at h
      linarith
    rw [ite_eq_right hcond, hv]; ring

/-- Exact reconstruction of the real sensing vector `matSensingOp (bernoulliSensingOp α n ω) X`
from the finite modular Bernoulli sketch whenever `MatInEntryBound β X`. -/
theorem bernSketch_decode_eq_matSensingOp {α n : ℕ} (β : ℕ)
    (ω : Fin α → (Fin n × Fin n) → Bool)
    {s : List (TurnstileUpdate (n * n))}
    (hXb : MatInEntryBound β (vecToMat (streamVec s))) :
    (fun t : Fin α ↦
      (Real.sqrt (α : ℝ))⁻¹ *
        (centeredDecode (s.foldl (bernSketchUpdate ω)
          (0 : Fin α → ZMod (2 * n * n * β + 1)) t) : ℝ)) =
      matSensingOp (bernoulliSensingOp α n ω)
        ((vecToMat (streamVec s)).map (Int.cast : ℤ → ℝ)) := by
  have : NeZero (2 * n * n * β + 1) := ⟨Nat.succ_ne_zero _⟩
  funext t
  rw [bernSketchUpdate_foldl_eq]
  let a : ℤ := ∑ i : Fin n, ∑ j : Fin n,
    (if ω t (i, j) then (1 : ℤ) else -1) * vecToMat (streamVec s) i j
  have habs : |a| ≤ ((n * n * β : ℕ) : ℤ) := by
    calc |a| ≤ ∑ i : Fin n, |∑ j : Fin n,
            (if ω t (i, j) then (1 : ℤ) else -1) * vecToMat (streamVec s) i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            |(if ω t (i, j) then (1 : ℤ) else -1) * vecToMat (streamVec s) i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (β : ℤ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hsign : |(if ω t (i, j) then (1 : ℤ) else -1)| = 1 := by
            cases ω t (i, j) <;> simp
          rw [hsign, one_mul]
          exact hXb i j
      _ = ((n * n * β : ℕ) : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have h2a : 2 * |a| < ((2 * n * n * β + 1 : ℕ) : ℤ) := by
    push_cast at habs ⊢; linarith
  change (Real.sqrt (α : ℝ))⁻¹ * (centeredDecode (a : ZMod (2 * n * n * β + 1)) : ℝ) = _
  rw [centeredDecode_intCast h2a, matSensingOp_apply, bernoulliSensingOp_apply,
    Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
    Matrix.frobenius_real_inner_eq_sum_mul]
  congr 1
  simp only [a, Int.cast_sum, Int.cast_mul, bernoulliUnscaledMat_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  cases ω t (i, j) <;> simp [bernoulliEntry_true, bernoulliEntry_false]

/-- Exponential decay `n ↦ exp (-n)` is `Negligible`. -/
theorem negligible_exp_neg : Negligible fun n : ℕ ↦ Real.toNNReal (Real.exp (-(n : ℝ))) := by
  refine negligible_of_le (negligible_geometric (show (1 / 2 : ℝ≥0) < 1 by norm_num)) fun n ↦ ?_
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
  have h1 : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  calc Real.exp (-(n : ℝ)) = Real.exp ((n : ℕ) * (-1 : ℝ)) := by congr 1; ring
    _ = (Real.exp (-1 : ℝ)) ^ n := Real.exp_nat_mul (-1) n
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) h1 n

/-- For every `n : ℕ` (including `n = 0` and `k n = 0`), the probability that a uniform Bernoulli
sensing family of `matRIPRows k n` measurements fails `IsMatRIP _ (min (5 * k n) n) (1 / 11)` is
at most `exp (-n)`. -/
theorem bernoulliRIP_failProb_le (k : ℕ → ℕ) (n : ℕ) :
    Game.succProbability (ProbComp.eval do
      let ω ← ProbComp.uniform (Fin (matRIPRows k n) → (Fin n × Fin n) → Bool)
      return @decide (¬ IsMatRIP (bernoulliSensingOp (matRIPRows k n) n ω)
        (min (5 * k n) n) (1 / 11)) (Classical.propDecidable _)) ≤
      Real.toNNReal (Real.exp (-(n : ℝ))) := by
  classical
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_nonneg _)]
  by_cases hq0 : min (5 * k n) n = 0
  · have halways : ∀ ω : Fin (matRIPRows k n) → (Fin n × Fin n) → Bool,
        IsMatRIP (bernoulliSensingOp (matRIPRows k n) n ω) (min (5 * k n) n) (1 / 11) := by
      intro ω
      rw [hq0]
      refine ⟨by norm_num, fun M hM ↦ ?_⟩
      have hM0 : M = 0 := by
        have hr0 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = 0 :=
          Nat.eq_zero_of_le_zero hM
        have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
        ext i j
        have hv : M.mulVecLin (Pi.single j (1 : ℝ)) ∈ (⊥ : Submodule ℝ (Fin n → ℝ)) := by
          rw [← hbot]; exact LinearMap.mem_range_self _ _
        have h0 : M.mulVecLin (Pi.single j (1 : ℝ)) = 0 := (Submodule.mem_bot ℝ).mp hv
        have hi := congrFun h0 i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi
      subst hM0
      simp [matSensingOp_zero, Matrix.frobenius_norm_def]
    have h0 : Game.succProbability (ProbComp.eval do
        let ω ← ProbComp.uniform (Fin (matRIPRows k n) → (Fin n × Fin n) → Bool)
        return @decide (¬ IsMatRIP (bernoulliSensingOp (matRIPRows k n) n ω)
          (min (5 * k n) n) (1 / 11)) (Classical.propDecidable _)) = 0 := by
      rw [Game.succProbability]
      have hzero : (ProbComp.eval do
          let ω ← ProbComp.uniform (Fin (matRIPRows k n) → (Fin n × Fin n) → Bool)
          return @decide (¬ IsMatRIP (bernoulliSensingOp (matRIPRows k n) n ω)
            (min (5 * k n) n) (1 / 11)) (Classical.propDecidable _)) true = 0 := by
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
        exact tsum_eq_zero_iff.mpr fun ω ↦ by
          have h := halways ω
          simp only [h, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte, mul_zero]
      rw [hzero]; simp
    rw [h0]; positivity
  · let q : ℕ := min (5 * k n) n
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hqn : q ≤ n := min_le_right _ _
    have hζ0 : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
    have hα : (bernoulliRIPConst : ℝ) *
        max ((q : ℝ) * (2 * n + 1)) (Real.log (Real.exp (-(n : ℝ)))⁻¹) ≤
        (matRIPRows k n : ℝ) := by
      rw [Real.log_inv, Real.log_exp, neg_neg]
      have hmax : max ((q : ℝ) * (2 * n + 1)) (n : ℝ) ≤
          (q : ℝ) * (2 * n + 1) + (n : ℝ) + 1 :=
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by have : (0 : ℝ) ≤ (q : ℝ) * (2 * n + 1) := by positivity
              linarith)
      have hrip_cast : (matRIPRows k n : ℝ) =
          (bernoulliRIPConst : ℝ) * ((q : ℝ) * (2 * (n : ℝ) + 1) + (n : ℝ) + 1) := by
        rw [matRIPRows_eq_mul]; dsimp only [q]; push_cast; ring
      rw [hrip_cast]
      exact mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _)
    have hcompl := bernoulliMatrix_isMatRIP_compl_le hq1 hqn hζ0 hα
    have hbridge := bernoulliMeasure_real_eq_uniform_succProbability (matRIPRows k n) n
      (fun ω ↦ ¬ IsMatRIP (bernoulliSensingOp (matRIPRows k n) n ω) q (1 / 11))
    dsimp only [q] at hbridge hcompl
    refine le_trans (le_of_eq ?_) hcompl
    convert hbridge.symm

end BernSketchAndRIP

/-! ### Part 2: Algorithm 4 (`alg:m-rec`), Theorem 4.2, Theorem 1.3, and Remark 4.3 -/

section Alg4AndTheorems

/-- Query correctness predicate for low-rank matrix recovery (Section 4.1, Theorem 4.2):
outputs `some X` when `matRank X ≤ k(n)`, and `none` otherwise. -/
@[expose] def LowRankRecoveryQ (k : ℕ → ℕ) (n : ℕ) (s : List (TurnstileUpdate (n * n)))
    (out : Option (Matrix (Fin n) (Fin n) ℤ)) : Prop :=
  out = if matRank (vecToMat (streamVec s)) ≤ k n then some (vecToMat (streamVec s)) else none

/-- **Algorithm 4 (`alg:m-rec`, `Recover-Matrix`)**: maintains the `Õ(n k)`-bit Ajtai SIS sketch
`v = H vec(X) mod q` together with the exact modular Bernoulli RIP sketch `w = A_unscaled vec(X)
mod (2 n² β_in + 1)`, runs ellipsoid nuclear-norm recovery `ripEllipsoidRecover`, and verifies
`rank(X₀) ≤ k(n)`, `X₀ ∈ [-β_in(n), β_in(n)]^{n × n}`, and `H vec(X₀) = v (mod q)`. -/
noncomputable def recoverMatrixAlg (k β_in : ℕ → ℕ) :
    WhiteBoxStreamingAlg
      (MatOracle k β_in)
      (fun n ↦
        (Fin (matSketchRows k n) → ZMod ((matSISParams k β_in).q (matSketchRows k n))) ×
          (Fin (matRIPRows k n) → ZMod (matBernMod β_in n)))
      (fun _ ↦ PUnit)
      (fun n ↦ TurnstileUpdate (n * n))
      (fun n ↦ Option (Matrix (Fin n) (Fin n) ℤ)) where
  init _ := (0, 0)
  step _ O st u _ := (sisVecUpdate O.1 st.1 u, bernSketchUpdate O.2 st.2 u)
  query n O st :=
    if hn : 0 < n then
      let b : Fin (matRIPRows k n) → ℝ := fun t ↦
        (Real.sqrt (matRIPRows k n : ℝ))⁻¹ * (centeredDecode (st.2 t) : ℝ)
      let X₀ := ripEllipsoidRecover hn (β_in n) (bernoulliSensingOp (matRIPRows k n) n O.2) b
      if @decide (MatInEntryBound (β_in n) X₀ ∧ matRank X₀ ≤ k n ∧
          ajtaiHash O.1 (matToVec X₀) = st.1) (Classical.propDecidable _) then
        some X₀
      else none
    else
      some 0

/-- **Space bound for Algorithm 4 (`alg:m-rec`)**: `recoverMatrixAlg` stores only
`(v, w) ∈ ℤ_q^{r(n)} × ℤ_{2 n² β + 1}^{α(n)}`. -/
theorem recoverMatrixAlg_spaceLE (k β_in : ℕ → ℕ) (n m : ℕ) :
    (recoverMatrixAlg k β_in).SpaceLE n m
      (matSketchRows k n * Nat.clog 2 ((matSISParams k β_in).q (matSketchRows k n)) +
        matRIPRows k n * Nat.clog 2 (matBernMod β_in n)) := by
  refine WhiteBoxStreamingAlg.spaceLE_of_card_le _ ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card, ZMod.card, pow_add]
  refine Nat.mul_le_mul ?_ ?_
  · calc ((matSISParams k β_in).q (matSketchRows k n)) ^ (matSketchRows k n)
        ≤ (2 ^ Nat.clog 2 ((matSISParams k β_in).q (matSketchRows k n))) ^ (matSketchRows k n) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
      _ = 2 ^ (matSketchRows k n * Nat.clog 2 ((matSISParams k β_in).q (matSketchRows k n))) := by
          rw [← pow_mul, Nat.mul_comm]
  · calc (matBernMod β_in n) ^ (matRIPRows k n)
        ≤ (2 ^ Nat.clog 2 (matBernMod β_in n)) ^ (matRIPRows k n) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
      _ = 2 ^ (matRIPRows k n * Nat.clog 2 (matBernMod β_in n)) := by
          rw [← pow_mul, Nat.mul_comm]

theorem recoverMatrixAlg_space_isTildeO {k β_in : ℕ → ℕ}
    (hk_le : ∀ n, k n ≤ n) (hβ : PolynomiallyBounded β_in) :
    IsTildeO
      (fun n ↦
        matSketchRows k n * Nat.clog 2 ((matSISParams k β_in).q (matSketchRows k n)) +
          matRIPRows k n * Nat.clog 2 (matBernMod β_in n))
      (fun n ↦ (n + 1) * (k n + 1)) := by
  have hP := isPolySISParams_matSISParams (k := k) hβ
  have hr_poly : PolynomiallyBounded (matSketchRows k) := by
    have hclog_le : ∀ n, Nat.clog 2 (n + 2) ≤ n + 2 := fun n ↦
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    exact polynomiallyBounded_of_le
      (((PolynomiallyBounded.id.add (.const 1)).mul (PolynomiallyBounded.id.add (.const 1))).mul
        ((PolynomiallyBounded.id.add (.const 2)).pow 2))
      fun n ↦ Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right (hk_le n) 1) le_rfl)
        (Nat.pow_le_pow_left (hclog_le n) 2)
  have hM_poly : PolynomiallyBounded (matBernMod β_in) := by
    have h1 : PolynomiallyBounded (fun n ↦ 2 * n * n * β_in n + 1) :=
      ((((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).mul
        PolynomiallyBounded.id).mul hβ).add (.const 1)
    exact h1
  obtain ⟨Cq, hCq⟩ := exists_clog_le_mul_log2 (hP.q_poly.comp hr_poly)
  obtain ⟨Cm, hCm⟩ := exists_clog_le_mul_log2 hM_poly
  refine ⟨4 * Cq + 12 * bernoulliRIPConst * Cm, 3, fun n ↦ ?_⟩
  have h1 := clog_two_add_two_le n
  have hsq : (Nat.clog 2 (n + 2)) ^ 2 ≤ 4 * (Nat.log2 n + 1) ^ 2 := by
    calc (Nat.clog 2 (n + 2)) ^ 2 ≤ (2 * (Nat.log2 n + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * (Nat.log2 n + 1) ^ 2 := by ring
  have hterm1 : matSketchRows k n * Nat.clog 2 ((matSISParams k β_in).q (matSketchRows k n)) ≤
      4 * Cq * ((n + 1) * (k n + 1)) * (Nat.log2 n + 1) ^ 3 := by
    rw [matSketchRows_eq_mul]
    calc (k n + 1) * (n + 1) * (Nat.clog 2 (n + 2)) ^ 2 *
          Nat.clog 2 ((matSISParams k β_in).q ((k n + 1) * (n + 1) * (Nat.clog 2 (n + 2)) ^ 2))
        ≤ (k n + 1) * (n + 1) * (4 * (Nat.log2 n + 1) ^ 2) * (Cq * (Nat.log2 n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) (hCq n)
      _ = 4 * Cq * ((n + 1) * (k n + 1)) * (Nat.log2 n + 1) ^ 3 := by ring
  have hrip_le : matRIPRows k n ≤ 12 * bernoulliRIPConst * ((n + 1) * (k n + 1)) := by
    rw [matRIPRows_eq_mul]
    have hmin : min (5 * k n) n ≤ 5 * k n := min_le_left _ _
    have hprod : min (5 * k n) n * (2 * n + 1) + n + 1 ≤ 12 * ((n + 1) * (k n + 1)) := by
      have : min (5 * k n) n * (2 * n + 1) ≤ (5 * k n) * (2 * n + 1) :=
        Nat.mul_le_mul_right _ hmin
      nlinarith
    calc bernoulliRIPConst * (min (5 * k n) n * (2 * n + 1) + n + 1)
        ≤ bernoulliRIPConst * (12 * ((n + 1) * (k n + 1))) := Nat.mul_le_mul_left _ hprod
      _ = 12 * bernoulliRIPConst * ((n + 1) * (k n + 1)) := by ring
  have hlog1 : Nat.log2 n + 1 ≤ (Nat.log2 n + 1) ^ 3 := by
    have : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
    nlinarith
  have hterm2 : matRIPRows k n * Nat.clog 2 (matBernMod β_in n) ≤
      12 * bernoulliRIPConst * Cm * ((n + 1) * (k n + 1)) * (Nat.log2 n + 1) ^ 3 := by
    calc matRIPRows k n * Nat.clog 2 (matBernMod β_in n)
        ≤ (12 * bernoulliRIPConst * ((n + 1) * (k n + 1))) * (Cm * (Nat.log2 n + 1)) :=
          Nat.mul_le_mul hrip_le (hCm n)
      _ = 12 * bernoulliRIPConst * Cm * ((n + 1) * (k n + 1)) * (Nat.log2 n + 1) := by ring
      _ ≤ 12 * bernoulliRIPConst * Cm * ((n + 1) * (k n + 1)) * (Nat.log2 n + 1) ^ 3 :=
          Nat.mul_le_mul_left _ hlog1
  calc matSketchRows k n * Nat.clog 2 ((matSISParams k β_in).q (matSketchRows k n)) +
        matRIPRows k n * Nat.clog 2 (matBernMod β_in n)
      ≤ 4 * Cq * ((n + 1) * (k n + 1)) * (Nat.log2 n + 1) ^ 3 +
          12 * bernoulliRIPConst * Cm * ((n + 1) * (k n + 1)) * (Nat.log2 n + 1) ^ 3 :=
        Nat.add_le_add hterm1 hterm2
    _ = (4 * Cq + 12 * bernoulliRIPConst * Cm) * ((n + 1) * (k n + 1)) *
          (Nat.log2 n + 1) ^ 3 := by ring
    _ ≤ (4 * Cq + 12 * bernoulliRIPConst * Cm) * ((n + 1) * (k n + 1)) *
          (Nat.log2 n + 1) ^ 3 + (4 * Cq + 12 * bernoulliRIPConst * Cm) := Nat.le_add_right _ _

/-- Deterministic soundness of Algorithm 4 (`recoverMatrixAlg`) on any stream prefix `pref`
whenever the Bernoulli oracle satisfies Matrix RIP: either `LowRankRecoveryQ` holds, or
`HasLowRankCollision` occurs at `vecToMat (streamVec pref)`. -/
theorem recoverMatrixAlg_sound_of_isMatRIP {k β_in : ℕ → ℕ} {n : ℕ}
    {O : MatOracle k β_in n}
    (hRIP : IsMatRIP (bernoulliSensingOp (matRIPRows k n) n O.2) (min (5 * k n) n) (1 / 11))
    {pref : List (TurnstileUpdate (n * n))}
    (hXb : MatInEntryBound (β_in n) (vecToMat (streamVec pref))) :
    LowRankRecoveryQ k n pref (((recoverMatrixAlg k β_in).toCslibAlg n O).run pref) ∨
      HasLowRankCollision O.1 (β_in n) (k n) (vecToMat (streamVec pref)) := by
  classical
  have hst_fold : ((recoverMatrixAlg k β_in).toCslibAlg n O).state pref =
      (pref.foldl (sisVecUpdate O.1) 0,
        pref.foldl (bernSketchUpdate O.2)
          (0 : Fin (matRIPRows k n) → ZMod (matBernMod β_in n))) := by
    have hgen : ∀ (l : List (TurnstileUpdate (n * n)))
        (st₁ : Fin (matSketchRows k n) → ZMod ((matSISParams k β_in).q (matSketchRows k n)))
        (st₂ : Fin (matRIPRows k n) → ZMod (matBernMod β_in n)),
        l.foldl (fun st u ↦ (sisVecUpdate O.1 st.1 u, bernSketchUpdate O.2 st.2 u)) (st₁, st₂) =
        (l.foldl (sisVecUpdate O.1) st₁, l.foldl (bernSketchUpdate O.2) st₂) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons u us ih => intro st₁ st₂; exact ih _ _
    exact hgen pref 0 0
  let X := vecToMat (streamVec pref)
  by_cases hn : 0 < n
  · have hrun : ((recoverMatrixAlg k β_in).toCslibAlg n O).run pref =
        let b : Fin (matRIPRows k n) → ℝ := fun t ↦
          (Real.sqrt (matRIPRows k n : ℝ))⁻¹ *
            (centeredDecode (pref.foldl (bernSketchUpdate O.2)
              (0 : Fin (matRIPRows k n) → ZMod (matBernMod β_in n)) t) : ℝ)
        let X₀ := ripEllipsoidRecover hn (β_in n)
          (bernoulliSensingOp (matRIPRows k n) n O.2) b
        if @decide (MatInEntryBound (β_in n) X₀ ∧ matRank X₀ ≤ k n ∧
            ajtaiHash O.1 (matToVec X₀) = ajtaiHash O.1 (matToVec X))
            (Classical.propDecidable _) then
          some X₀
        else none := by
      change (recoverMatrixAlg k β_in).query n O
        (((recoverMatrixAlg k β_in).toCslibAlg n O).state pref) = _
      rw [hst_fold, sisVecUpdate_foldl_eq]
      simp [recoverMatrixAlg, hn, X, matToVec_vecToMat]
    have hb_eq : (fun t : Fin (matRIPRows k n) ↦
        (Real.sqrt (matRIPRows k n : ℝ))⁻¹ *
          (centeredDecode (pref.foldl (bernSketchUpdate O.2)
            (0 : Fin (matRIPRows k n) → ZMod (matBernMod β_in n)) t) : ℝ)) =
        matSensingOp (bernoulliSensingOp (matRIPRows k n) n O.2)
          (X.map (Int.cast : ℤ → ℝ)) :=
      bernSketch_decode_eq_matSensingOp (β_in n) O.2 hXb
    by_cases hXr : matRank X ≤ k n
    · left
      rw [LowRankRecoveryQ, hrun]
      dsimp only
      rw [hb_eq, ripEllipsoidRecover_eq_of_isMatRIP hn (β_in n) hRIP
        (le_of_eq (bernoulliSensingOp_sum_norm_sq (matRIPRows_pos k n) O.2)) hXb hXr]
      have hok : MatInEntryBound (β_in n) X ∧ matRank X ≤ k n ∧
          ajtaiHash O.1 (matToVec X) = ajtaiHash O.1 (matToVec X) := ⟨hXb, hXr, rfl⟩
      simp [X, hXr, hok]
    · let X₀ := ripEllipsoidRecover hn (β_in n) (bernoulliSensingOp (matRIPRows k n) n O.2)
        (fun t ↦ (Real.sqrt (matRIPRows k n : ℝ))⁻¹ *
          (centeredDecode (pref.foldl (bernSketchUpdate O.2)
            (0 : Fin (matRIPRows k n) → ZMod (matBernMod β_in n)) t) : ℝ))
      by_cases hok : MatInEntryBound (β_in n) X₀ ∧ matRank X₀ ≤ k n ∧
          ajtaiHash O.1 (matToVec X₀) = ajtaiHash O.1 (matToVec X)
      · right
        have hne : X₀ ≠ X := fun heq ↦ hXr (heq ▸ hok.2.1)
        exact ⟨X₀, hok.1, hok.2.1, hne, hok.2.2.symm⟩
      · left
        rw [LowRankRecoveryQ, hrun]
        dsimp only
        have hfalse : @decide (MatInEntryBound (β_in n) X₀ ∧ matRank X₀ ≤ k n ∧
            ajtaiHash O.1 (matToVec X₀) = ajtaiHash O.1 (matToVec X))
            (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hok
        change (if @decide (MatInEntryBound (β_in n) X₀ ∧ matRank X₀ ≤ k n ∧
            ajtaiHash O.1 (matToVec X₀) = ajtaiHash O.1 (matToVec X))
            (Classical.propDecidable _) = true then some X₀ else none) =
          if matRank X ≤ k n then some X else none
        rw [hfalse]
        simp [hXr]
  · left
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hX0 : X = 0 := by ext i; exact Fin.elim0 i
    have hr0 : matRank X ≤ k 0 := by
      rw [hX0]
      have hm0 : (0 : Matrix (Fin 0) (Fin 0) ℤ).map (Int.cast : ℤ → ℝ) = 0 := by
        ext i; exact Fin.elim0 i
      have hlin0 : Matrix.mulVecLin (0 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := by
        ext x i; exact Fin.elim0 i
      change Module.finrank ℝ (LinearMap.range
        (((0 : Matrix (Fin 0) (Fin 0) ℤ).map (Int.cast : ℤ → ℝ)).mulVecLin)) ≤ k 0
      rw [hm0, hlin0, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le _
    rw [LowRankRecoveryQ, WhiteBoxStreamingAlg.toCslibAlg_run]
    dsimp only [recoverMatrixAlg]
    simp only [lt_self_iff_false, ↓reduceDIte, Nat.mul_zero,
      Option.some_eq_ite_none_right, Option.some.injEq]
    exact ⟨hr0, hX0.symm⟩

/-- Shared union bound splitting a white-box winning probability on `MatOracle k β_in` into
Bernoulli RIP failure plus low-rank SIS collisions. -/
theorem whiteBoxWinProb_le_rip_add_collision
    {k β_in rounds : ℕ → ℕ}
    {State Update Output : ℕ → Type}
    (Alg : WhiteBoxStreamingAlg (MatOracle k β_in) State (fun _ ↦ PUnit) Update Output)
    (Adv : WhiteBoxAdversary (MatOracle k β_in) State (fun _ ↦ PUnit) Update Output)
    (Valid : ∀ n, List (Update n) → Prop)
    (Q : ∀ n, List (Update n) → Output n → Prop)
    (toMat : ∀ n, List (Update n) → Matrix (Fin n) (Fin n) ℤ)
    (hsound : ∀ (n : ℕ) (O : MatOracle k β_in n) (s : List (Update n)) (i : ℕ),
      i < rounds n → s.length = rounds n →
      IsMatRIP (bernoulliSensingOp (matRIPRows k n) n O.2) (min (5 * k n) n) (1 / 11) →
      Valid n s →
      ¬ Q n (s.take (i + 1)) ((Alg.toCslibAlg n O).run (s.take (i + 1))) →
      HasLowRankCollision O.1 (β_in n) (k n) (toMat n (s.take (i + 1))))
    (hLen : ∀ n O s, s ∈ (ProbComp.eval (whiteBoxStreamGen Alg Adv rounds n O)).support →
      s.length = rounds n)
    (n : ℕ) :
    whiteBoxWinProb Alg Adv rounds Valid Q n ≤
      (rounds n : ℝ≥0) * Real.toNNReal (Real.exp (-(n : ℝ))) +
      ∑ i ∈ Finset.range (rounds n),
        Game.succProbability (ProbComp.eval do
          let O ← ProbComp.uniform (MatOracle k β_in n)
          let s ← whiteBoxStreamGen Alg Adv rounds n O
          return @decide (Valid n s ∧
            HasLowRankCollision O.1 (β_in n) (k n) (toMat n (s.take (i + 1))))
            (Classical.propDecidable _)) := by
  classical
  refine (whiteBoxWinProb_le_sum_rounds Alg Adv rounds Valid Q n).trans ?_
  have hround_le : ∀ i ∈ Finset.range (rounds n),
      Game.succProbability (ProbComp.eval do
        let O ← ProbComp.uniform (MatOracle k β_in n)
        let s ← whiteBoxStreamGen Alg Adv rounds n O
        return @decide (Valid n s ∧ ¬ Q n (s.take (i + 1))
          ((Alg.toCslibAlg n O).run (s.take (i + 1)))) (Classical.propDecidable _)) ≤
      Real.toNNReal (Real.exp (-(n : ℝ))) +
      Game.succProbability (ProbComp.eval do
        let O ← ProbComp.uniform (MatOracle k β_in n)
        let s ← whiteBoxStreamGen Alg Adv rounds n O
        return @decide (Valid n s ∧
          HasLowRankCollision O.1 (β_in n) (k n) (toMat n (s.take (i + 1))))
          (Classical.propDecidable _)) := by
    intro i hi
    have hi_lt : i < rounds n := Finset.mem_range.mp hi
    refine le_trans ?_ (add_le_add (bernoulliRIP_failProb_le k n) le_rfl)
    change ((ProbComp.eval _) true).toNNReal ≤
      ((ProbComp.eval _) true).toNNReal + ((ProbComp.eval _) true).toNNReal
    rw [← ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toNNReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
    have hbad_eq :
        (ProbComp.eval do
          let ω ← ProbComp.uniform (Fin (matRIPRows k n) → (Fin n × Fin n) → Bool)
          return @decide (¬ IsMatRIP (bernoulliSensingOp (matRIPRows k n) n ω)
            (min (5 * k n) n) (1 / 11)) (Classical.propDecidable _)) true =
        (ProbComp.eval do
          let O ← ProbComp.uniform (MatOracle k β_in n)
          let _s ← whiteBoxStreamGen Alg Adv rounds n O
          return @decide (¬ IsMatRIP (bernoulliSensingOp (matRIPRows k n) n O.2)
            (min (5 * k n) n) (1 / 11)) (Classical.propDecidable _)) true := by
      refine congrFun (congrArg DFunLike.coe ?_) true
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      rw [← PMF.uniformOfFintype_prod]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]
      exact (PMF.bind_const _ _).symm
    rw [hbad_eq]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun O ↦ ?_
    rw [← mul_add, ← tsum_add]
    refine mul_le_mul_right (tsum_le_tsum fun s ↦ ?_) _
    by_cases hs : s ∈ (whiteBoxStreamGen Alg Adv rounds n O).eval.support
    · rw [← mul_add]
      refine mul_le_mul_right ?_ _
      have hslen := hLen n O s hs
      by_cases hRIP : IsMatRIP (bernoulliSensingOp (matRIPRows k n) n O.2)
          (min (5 * k n) n) (1 / 11)
      · by_cases hfail : Valid n s ∧
            ¬ Q n (s.take (i + 1)) ((Alg.toCslibAlg n O).run (s.take (i + 1)))
        · have hcol := hsound n O s i hi_lt hslen hRIP hfail.1 hfail.2
          simp [hfail, hcol]
        · simp [hfail]
      · simp only [hRIP, not_false_eq_true, decide_true, ↓reduceIte]
        by_cases hfail : Valid n s ∧
            ¬ Q n (s.take (i + 1)) ((Alg.toCslibAlg n O).run (s.take (i + 1)))
        · simp [hfail]
        · simp [hfail]
    · have h0 : (whiteBoxStreamGen Alg Adv rounds n O).eval s = 0 := by
        by_contra hne; exact hs ((PMF.mem_support_iff _ _).mpr hne)
      simp [h0]
  calc ∑ i ∈ Finset.range (rounds n),
        Game.succProbability (ProbComp.eval do
          let O ← ProbComp.uniform (MatOracle k β_in n)
          let s ← whiteBoxStreamGen Alg Adv rounds n O
          return @decide (Valid n s ∧ ¬ Q n (s.take (i + 1))
            ((Alg.toCslibAlg n O).run (s.take (i + 1)))) (Classical.propDecidable _))
      ≤ ∑ i ∈ Finset.range (rounds n),
          (Real.toNNReal (Real.exp (-(n : ℝ))) +
            Game.succProbability (ProbComp.eval do
              let O ← ProbComp.uniform (MatOracle k β_in n)
              let s ← whiteBoxStreamGen Alg Adv rounds n O
              return @decide (Valid n s ∧
                HasLowRankCollision O.1 (β_in n) (k n) (toMat n (s.take (i + 1))))
                (Classical.propDecidable _))) :=
        Finset.sum_le_sum hround_le
    _ = (rounds n : ℝ≥0) * Real.toNNReal (Real.exp (-(n : ℝ))) +
          ∑ i ∈ Finset.range (rounds n),
            Game.succProbability (ProbComp.eval do
              let O ← ProbComp.uniform (MatOracle k β_in n)
              let s ← whiteBoxStreamGen Alg Adv rounds n O
              return @decide (Valid n s ∧
                HasLowRankCollision O.1 (β_in n) (k n) (toMat n (s.take (i + 1))))
                (Classical.propDecidable _)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Theorem 4.2 (`main.tex:750-752`)**: Under Assumption 2.3 (`Assumption2_3`), Algorithm 4
(`recoverMatrixAlg`) is robust against every `o(n^{n k(n)})`-time white-box adversary for low-rank
matrix recovery, using `Õ(n (k(n) + 1))` bits of space (`recoverMatrixAlg_spaceLE`,
`recoverMatrixAlg_space_isTildeO`) and polynomial-iteration ellipsoid recovery in the random oracle
model. -/
theorem recoverMatrix_whiteBox_robust
    (hAsm : Assumption2_3)
    {k β_in rounds : ℕ → ℕ}
    (hk_mono : Monotone k)
    (hk_le : ∀ n, k n ≤ n)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encUnary)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary)
    (Adv : WhiteBoxAdversary
      (MatOracle k β_in)
      (fun n ↦
        (Fin (matSketchRows k n) → ZMod ((matSISParams k β_in).q (matSketchRows k n))) ×
          (Fin (matRIPRows k n) → ZMod (matBernMod β_in n)))
      (fun _ ↦ PUnit)
      (fun n ↦ TurnstileUpdate (n * n))
      (fun n ↦ Option (Matrix (Fin n) (Fin n) ℤ)))
    (hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
      |u.delta| ≤ (β_in n : ℤ))
    {t_adv : ℕ → ℕ}
    (ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop,
      (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (n * k n))
    (hAdv_time : ComputesInTimeOn (encMatOracle k β_in)
      (encList (encPair encUnary encIntBin))
      (fun p ↦ t_adv p.1)
      (fun p ↦ (List.map encodeTurnstileUpdate) <$>
        whiteBoxStreamGen (recoverMatrixAlg k β_in) Adv rounds p.1 p.2)) :
    Negligible (whiteBoxWinProb (recoverMatrixAlg k β_in) Adv rounds
      (fun n ↦ StreamInEntryBound (β_in n)) (LowRankRecoveryQ k)) := by
  have hcoll := whiteBox_no_lowRank_collision_gen hAsm hk_mono hk_le hk_comp hβ_in_poly hβ_in_comp
    hrounds_poly hrounds_comp
    (whiteBoxStreamGen (recoverMatrixAlg k β_in) Adv rounds)
    (fun n O s hs ↦ by
      obtain ⟨hl, hu⟩ := whiteBoxStreamGen_length_and_mem (recoverMatrixAlg k β_in) Adv rounds
        (fun n u ↦ |u.delta| ≤ (β_in n : ℤ)) hAdv_upd n O s hs
      exact ⟨hl.le, hu⟩)
    (isLittleOOf_two_pow_matSketchRows ht_adv) hAdv_time
  have hrip_neg : Negligible fun n ↦
      (rounds n : ℝ≥0) * Real.toNNReal (Real.exp (-(n : ℝ))) :=
    negligible_exp_neg.polynomiallyBounded_mul hrounds_poly
  refine negligible_of_le (hrip_neg.add hcoll) fun n ↦
    whiteBoxWinProb_le_rip_add_collision (recoverMatrixAlg k β_in) Adv
      (fun n ↦ StreamInEntryBound (β_in n)) (LowRankRecoveryQ k)
      (fun _ l ↦ vecToMat (streamVec l))
      (fun m O s i hi hslen hRIP hvalid hfail ↦ by
        have hXb : MatInEntryBound (β_in m) (vecToMat (streamVec (s.take (i + 1)))) := by
          rw [matInEntryBound_iff_matToVec, matToVec_vecToMat]
          exact hvalid (i + 1) (by omega)
        exact (recoverMatrixAlg_sound_of_isMatRIP hRIP hXb).resolve_left hfail)
      (fun m O s hs ↦ (whiteBoxStreamGen_length_and_mem (recoverMatrixAlg k β_in) Adv rounds
        (fun m u ↦ |u.delta| ≤ (β_in m : ℤ)) hAdv_upd m O s hs).1)
      n

/-- **Theorem 1.3 (`thm:m-rec-1`, `main.tex:507-510`)**: Specialization of Theorem 4.2 to any fixed
integer rank parameter `k₀ : ℕ` (with `k(n) = min k₀ n`, which agrees with `rank(X) ≤ k₀` on all
`n × n` matrices since `rank(X) ≤ n`). -/
theorem thm_m_rec_1
    (hAsm : Assumption2_3)
    (k₀ : ℕ)
    {β_in rounds : ℕ → ℕ}
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encUnary)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary) :
    ∃ (space : ℕ → ℕ),
      IsTildeO space (fun n ↦ (n + 1) * (min k₀ n + 1)) ∧
      (∀ n m, (recoverMatrixAlg (fun n ↦ min k₀ n) β_in).SpaceLE n m (space n)) ∧
      ∀ (Adv : WhiteBoxAdversary
          (MatOracle (fun n ↦ min k₀ n) β_in)
          (fun n ↦
            (Fin (matSketchRows (fun n ↦ min k₀ n) n) →
              ZMod ((matSISParams (fun n ↦ min k₀ n) β_in).q
                (matSketchRows (fun n ↦ min k₀ n) n))) ×
              (Fin (matRIPRows (fun n ↦ min k₀ n) n) → ZMod (matBernMod β_in n)))
          (fun _ ↦ PUnit)
          (fun n ↦ TurnstileUpdate (n * n))
          (fun n ↦ Option (Matrix (Fin n) (Fin n) ℤ)))
        (_hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
          |u.delta| ≤ (β_in n : ℤ))
        (t_adv : ℕ → ℕ)
        (_ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop,
          (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (n * min k₀ n))
        (_hAdv_time : ComputesInTimeOn (encMatOracle (fun n ↦ min k₀ n) β_in)
          (encList (encPair encUnary encIntBin))
          (fun p ↦ t_adv p.1)
          (fun p ↦ (List.map encodeTurnstileUpdate) <$>
            whiteBoxStreamGen (recoverMatrixAlg (fun n ↦ min k₀ n) β_in) Adv rounds p.1 p.2)),
        Negligible (whiteBoxWinProb (recoverMatrixAlg (fun n ↦ min k₀ n) β_in) Adv rounds
          (fun n ↦ StreamInEntryBound (β_in n)) (LowRankRecoveryQ (fun _ ↦ k₀))) := by
  let k : ℕ → ℕ := fun n ↦ min k₀ n
  have hk_mono : Monotone k := fun a b hab ↦ min_le_min_left k₀ hab
  have hk_le : ∀ n, k n ≤ n := fun n ↦ min_le_right k₀ n
  have hk_comp : ComputableInPolyTime k encUnary encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.const k₀).prod (ComputableInPolyTime.id' (encIn := encUnary)))
  refine ⟨_, recoverMatrixAlg_space_isTildeO hk_le hβ_in_poly,
    recoverMatrixAlg_spaceLE k β_in, fun Adv hAdv_upd t_adv ht_adv hAdv_time ↦ ?_⟩
  have hQ_eq : LowRankRecoveryQ (fun _ ↦ k₀) = LowRankRecoveryQ k := by
    funext n s out
    dsimp only [LowRankRecoveryQ, k]
    have hrank_le : matRank (vecToMat (streamVec s)) ≤ n :=
      matRank_le_rows (vecToMat (streamVec s))
    have hiff : matRank (vecToMat (streamVec s)) ≤ k₀ ↔
        matRank (vecToMat (streamVec s)) ≤ min k₀ n :=
      ⟨fun h ↦ le_min h hrank_le, fun h ↦ h.trans (min_le_left _ _)⟩
    simp only [hiff]
  rw [hQ_eq]
  exact recoverMatrix_whiteBox_robust hAsm hk_mono hk_le hk_comp hβ_in_poly hβ_in_comp
    hrounds_poly hrounds_comp Adv hAdv_upd ht_adv hAdv_time

/-- **Remark 4.3 (`main.tex:785-787`)**: Any deterministic streaming algorithm with fewer than
`2^(n * k')` states (`k' ≤ n`) admits two turnstile matrix streams `s₁ = X ++ (-X)` and
`s₂ = X' ++ (-X)` (with `X ≠ X'` binary `n × n` matrices supported on the first `k'` columns) that
reach the identical state and output, yet `vecToMat (streamVec s₁) = 0` has rank `0 ≤ k` while
`vecToMat (streamVec s₂) = X' - X ≠ 0`. Hence no such algorithm can solve low-rank matrix recovery
(`LowRankRecoveryQ`). -/
theorem lowRank_matrix_pigeonhole_lower_bound {State : Type*} [Fintype State]
    {n k k' : ℕ} (hk' : k' ≤ n)
    (Alg : Cslib.Streaming.Algorithm State (TurnstileUpdate (n * n))
      (Option (Matrix (Fin n) (Fin n) ℤ)))
    (hcard : Fintype.card State < 2 ^ (n * k')) :
    ∃ s₁ s₂ : List (TurnstileUpdate (n * n)),
      StreamInEntryBound 1 s₁ ∧ StreamInEntryBound 1 s₂ ∧
      vecToMat (streamVec s₁) = 0 ∧ vecToMat (streamVec s₂) ≠ 0 ∧
      Alg.state s₁ = Alg.state s₂ ∧ Alg.run s₁ = Alg.run s₂ ∧
      ¬ (LowRankRecoveryQ (fun _ ↦ k) n s₁ (Alg.run s₁) ∧
        LowRankRecoveryQ (fun _ ↦ k) n s₂ (Alg.run s₂)) := by
  classical
  let idxOf (p : Fin n × Fin k') : Fin (n * n) :=
    finProdFinEquiv (p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt hk'⟩)
  have hidx_inj : Function.Injective idxOf := fun p₁ p₂ h ↦ by
    have hp := finProdFinEquiv.injective h
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hp).1
    have h2 : p₁.2 = p₂.2 := Fin.ext (congrArg (Fin.val (n := n)) (Prod.mk.inj hp).2)
    exact Prod.ext h1 h2
  have haux_gen : ∀ (c : ℤ) (l : List (Fin n × Fin k')) (idx : Fin (n * n)), l.Nodup →
      streamVec (l.map fun p ↦ ⟨idxOf p, c⟩) idx =
        if ∃ p ∈ l, idxOf p = idx then c else 0 := by
    intro c l idx
    induction l using List.reverseRecOn with
    | nil => intro _; simp [streamVec_nil]
    | append_singleton l a ih =>
      intro hnd
      have hnd' := List.nodup_append.mp hnd
      rw [List.map_append, List.map_singleton, streamVec_concat_apply, ih hnd'.1]
      by_cases hia : idx = idxOf a
      · subst hia
        have hnot : ¬ ∃ p ∈ l, idxOf p = idxOf a := by
          rintro ⟨p, hp, heq⟩
          exact hnd'.2.2 p hp a (by simp) (hidx_inj heq)
        have hex : ∃ p ∈ l ++ [a], idxOf p = idxOf a := ⟨a, by simp, rfl⟩
        rw [ite_eq_right hnot, ite_eq_left rfl, ite_eq_left hex, zero_add]
      · have hiff : (∃ p ∈ l ++ [a], idxOf p = idx) ↔ (∃ p ∈ l, idxOf p = idx) := by
          constructor
          · rintro ⟨p, hp, heq⟩
            rcases List.mem_append.mp hp with hpl | hpa
            · exact ⟨p, hpl, heq⟩
            · simp only [List.mem_singleton] at hpa
              exact absurd (hpa ▸ heq.symm) hia
          · rintro ⟨p, hpl, heq⟩
            exact ⟨p, List.mem_append_left _ hpl, heq⟩
        rw [ite_eq_right hia, add_zero]
        by_cases hmem : ∃ p ∈ l, idxOf p = idx
        · rw [ite_eq_left hmem, ite_eq_left (hiff.mpr hmem)]
        · rw [ite_eq_right hmem, ite_eq_right (mt hiff.mp hmem)]
  let streamOfSet : Finset (Fin n × Fin k') → List (TurnstileUpdate (n * n)) := fun S ↦
    S.toList.map fun p ↦ ⟨idxOf p, 1⟩
  have hvec_set : ∀ (S : Finset (Fin n × Fin k')) (idx : Fin (n * n)),
      streamVec (streamOfSet S) idx = if ∃ p ∈ S, idxOf p = idx then 1 else 0 := by
    intro S idx
    rw [haux_gen 1 S.toList idx S.nodup_toList]
    simp [Finset.mem_toList]
  have hbound_prefix : ∀ (S : Finset (Fin n × Fin k')) (t : ℕ),
      InEntryBound 1 (streamVec ((streamOfSet S).take t)) := by
    intro S t idx
    have hsub : (S.toList.take t).Nodup := S.nodup_toList.sublist (List.take_sublist t _)
    have htake : (streamOfSet S).take t = (S.toList.take t).map fun p ↦ ⟨idxOf p, 1⟩ := by
      simp [streamOfSet, List.map_take]
    rw [htake, haux_gen 1 _ idx hsub]
    split_ifs <;> norm_num
  have hDom_card : Fintype.card (Finset (Fin n × Fin k')) = 2 ^ (n * k') := by
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hlt : Fintype.card State < Fintype.card (Finset (Fin n × Fin k')) := by rwa [hDom_card]
  obtain ⟨S₁, S₂, hS_ne, hst_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun S : Finset (Fin n × Fin k') ↦ Alg.state (streamOfSet S)) hlt
  let negS₁ : List (TurnstileUpdate (n * n)) := S₁.toList.map fun p ↦ ⟨idxOf p, -1⟩
  have hneg_vec : ∀ (t : ℕ) (idx : Fin (n * n)),
      streamVec (negS₁.take t) idx =
        if ∃ p ∈ S₁.toList.take t, idxOf p = idx then -1 else 0 := by
    intro t idx
    have hsub : (S₁.toList.take t).Nodup := S₁.nodup_toList.sublist (List.take_sublist t _)
    have htake : negS₁.take t = (S₁.toList.take t).map fun p ↦ ⟨idxOf p, -1⟩ := by
      simp [negS₁, List.map_take]
    rw [htake, haux_gen (-1) _ idx hsub]
  have hneg_all : ∀ idx : Fin (n * n),
      streamVec negS₁ idx = if ∃ p ∈ S₁, idxOf p = idx then -1 else 0 := by
    intro idx
    have h1 := hneg_vec negS₁.length idx
    rw [List.take_of_length_le le_rfl, List.take_of_length_le (by simp [negS₁])] at h1
    simpa [Finset.mem_toList] using h1
  let s₁ := streamOfSet S₁ ++ negS₁
  let s₂ := streamOfSet S₂ ++ negS₁
  have hstream_bound : ∀ S : Finset (Fin n × Fin k'),
      StreamInEntryBound 1 (streamOfSet S ++ negS₁) := by
    intro S t _ idx
    by_cases ht : t ≤ (streamOfSet S).length
    · rw [List.take_append_of_le_length ht]
      exact hbound_prefix S t idx
    · push Not at ht
      rw [List.take_append, List.take_of_length_le ht.le, streamVec_append, hvec_set S idx,
        hneg_vec (t - (streamOfSet S).length) idx]
      split_ifs <;> norm_num
  have hs₁_zero : vecToMat (streamVec s₁) = 0 := by
    apply matToVec_injective
    funext idx
    rw [matToVec_vecToMat, streamVec_append, hvec_set S₁ idx, hneg_all idx, matToVec_zero]
    split_ifs <;> simp
  have hs₂_ne0 : vecToMat (streamVec s₂) ≠ 0 := by
    intro h0
    apply hS_ne
    ext p
    have hp := congrFun (congrArg matToVec h0) (idxOf p)
    rw [matToVec_vecToMat, streamVec_append, hvec_set S₂ (idxOf p), hneg_all (idxOf p),
      matToVec_zero] at hp
    have hiff1 : (∃ q ∈ S₁, idxOf q = idxOf p) ↔ p ∈ S₁ :=
      ⟨fun ⟨q, hq, heq⟩ ↦ hidx_inj heq ▸ hq, fun hp1 ↦ ⟨p, hp1, rfl⟩⟩
    have hiff2 : (∃ q ∈ S₂, idxOf q = idxOf p) ↔ p ∈ S₂ :=
      ⟨fun ⟨q, hq, heq⟩ ↦ hidx_inj heq ▸ hq, fun hp2 ↦ ⟨p, hp2, rfl⟩⟩
    simp only [hiff1, hiff2] at hp
    by_cases h1 : p ∈ S₁ <;> by_cases h2 : p ∈ S₂ <;> simp [h1, h2] at hp ⊢
  have hst_both : Alg.state s₁ = Alg.state s₂ := by
    rw [Alg.state_append, Alg.state_append, hst_eq]
  have hrun_both : Alg.run s₁ = Alg.run s₂ := by
    change Alg.output (Alg.state s₁) = Alg.output (Alg.state s₂)
    rw [hst_both]
  refine ⟨s₁, s₂, hstream_bound S₁, hstream_bound S₂, hs₁_zero, hs₂_ne0, hst_both, hrun_both, ?_⟩
  rintro ⟨hQ1, hQ2⟩
  have hr0 : matRank (vecToMat (streamVec s₁)) ≤ k := by
    rw [hs₁_zero]
    have hm0 : (0 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 0 := by ext i j; simp
    have hlin0 : Matrix.mulVecLin (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext x i; simp
    change Module.finrank ℝ (LinearMap.range
      (((0 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).mulVecLin)) ≤ k
    rw [hm0, hlin0, LinearMap.range_zero, finrank_bot]
    exact Nat.zero_le _
  rw [LowRankRecoveryQ, ite_eq_left hr0, hs₁_zero] at hQ1
  rw [LowRankRecoveryQ, ← hrun_both, hQ1] at hQ2
  by_cases hlr : matRank (vecToMat (streamVec s₂)) ≤ k
  · rw [ite_eq_left hlr] at hQ2
    exact hs₂_ne0 (Option.some.inj hQ2).symm
  · rw [ite_eq_right hlr] at hQ2
    cases hQ2

/-- Concrete non-degenerate joint-hypothesis witness for Theorems 4.2 and 1.3 (`k(n) = min 2 n`,
`β_in(n) = n + 1`, `rounds(n) = n + 1`). -/
theorem matrixRecovery_hypotheses_nonvacuous :
    Monotone (fun n : ℕ ↦ min 2 n) ∧
    (∀ n, min 2 n ≤ n) ∧
    ComputableInPolyTime (fun n : ℕ ↦ min 2 n) encUnary encUnary ∧
    PolynomiallyBounded (fun n : ℕ ↦ n + 1) ∧
    ComputableInPolyTime (fun n : ℕ ↦ n + 1) encUnary encUnary ∧
    matInvDim (fun n ↦ min 2 n) (matSketchRows (fun n ↦ min 2 n) 3) = 3 := by
  have hmono : Monotone (fun n : ℕ ↦ min 2 n) := fun a b hab ↦ min_le_min_left 2 hab
  refine ⟨hmono, fun n ↦ min_le_right 2 n,
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.id' (encIn := encUnary))),
    PolynomiallyBounded.id.add (.const 1),
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.const 1),
    matInvDim_matSketchRows hmono 3⟩

end Alg4AndTheorems

end

end Papers.arxiv_2307_03529
