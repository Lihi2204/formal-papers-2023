module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rockford Sison,
   "Computing the Coefficients for Non-Periodic Highly Oscillatory Orthonormal Functions",
   arXiv:2301.07538 (v1), https://arxiv.org/abs/2301.07538. Original paper copyright (c) 2023
   Rockford Sison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2301_07538.PolyTrig

/-!
# Paired Three-Term Recurrence and Oscillatory Span Basis

Formalizes, in `namespace Papers.«arxiv-2301.07538»`, the paired three-term recurrence
`(oscBasisP, oscBasisQ)` on `[-1, 1]`, its polynomial envelope decomposition
`(oscPolyPA, oscPolyPB, oscPolyQC, oscPolyQD)` and degree/monicity invariants, continuity, strict
self-inner-product positivity, alternating parity, linear independence, the explicit
`Module.Basis` `oscPairedBasis` of `oscTrigSpan ω N` for every nonzero frequency `ω`, and its
linear-independence and span bridge into the canonical Hilbert space `oscL2`.

## Main declarations (in `namespace Papers.«arxiv-2301.07538»`)

* `oscBasisPQ`, `oscBasisP`, `oscBasisQ`, `oscBasisP_zero`, `oscBasisQ_zero`, `oscBasisP_one`,
  `oscBasisQ_one`, `oscBasisP_succ_succ`, `oscBasisQ_succ_succ`, `oscBasisP_add_one`,
  `oscBasisQ_add_one`.
* `oscPolyTuple`, `oscPolyPA`, `oscPolyPB`, `oscPolyQC`, `oscPolyQD`, `oscBasisPQ_eq_oscPolyTrig`,
  `oscBasisP_eq_oscPolyTrig`, `oscBasisQ_eq_oscPolyTrig`, `oscPoly_monic_degree`,
  `oscPolyPA_monic`, `natDegree_oscPolyPA`, `degree_oscPolyPB_lt`, `oscPolyQC_monic`,
  `natDegree_oscPolyQC`, `degree_oscPolyQD_lt`.
* `continuous_oscBasisP`, `continuous_oscBasisQ`, `oscInner_oscBasisP_self_pos`,
  `oscInner_oscBasisQ_self_pos`, `oscBasisPQ_parity`, `even_oscBasisP`, `odd_oscBasisQ`,
  `odd_oscBasisP`, `even_oscBasisQ`.
* `oscPairedFun`, `oscPairedFun_def`, `oscPairedFun_two_mul`, `oscPairedFun_two_mul_add_one`,
  `oscBasisP_mem_oscTrigSpan`, `oscBasisQ_mem_oscTrigSpan`, `oscPairedFun_mem_oscTrigSpan`,
  `oscBasisPQ_linearIndependent`, `oscPairedBasis`, `coe_oscPairedBasis`,
  `linearIndependent_oscTrigSpanToOscL2_oscPairedBasis`,
  `range_oscTrigSpanToOscL2_eq_span_oscPairedBasis`.

## Source correspondence

Corresponds to Section 2 of Rockford Sison, "Computing the Coefficients for Non-Periodic Highly
Oscillatory Orthonormal Functions", arXiv:2301.07538v1
(`osc_int.tex`):
* Eqs. (2.3)-(2.8), Theorem 2.1, and the paired basis construction in $L^2([-1, 1])$:
  `oscBasisP`, `oscBasisQ`, `oscPolyTuple`, `oscPairedBasis`,
  `linearIndependent_oscTrigSpanToOscL2_oscPairedBasis`,
  `range_oscTrigSpanToOscL2_eq_span_oscPairedBasis`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07538

open MeasureTheory Set Polynomial
open scoped Real BigOperators Polynomial

section PairedRecurrence

/-- Paired three-term recurrence generating `(p_k, q_k)` for frequency `ω`. -/
def oscBasisPQ (ω : ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun x ↦ Real.cos (ω * x), fun x ↦ Real.sin (ω * x))
  | 1 =>
    let p0 := fun x ↦ Real.cos (ω * x); let q0 := fun x ↦ Real.sin (ω * x)
    (fun x ↦ x * p0 x + (1 / (2 * ω)) * q0 x, fun x ↦ x * q0 x + (1 / (2 * ω)) * p0 x)
  | m + 2 =>
    let pm := (oscBasisPQ ω (m + 1)).1; let qm := (oscBasisPQ ω (m + 1)).2
    let pprev := (oscBasisPQ ω m).1; let qprev := (oscBasisPQ ω m).2
    let αp := oscInner (fun t ↦ t * pm t) qm / oscInner qm qm
    let βp := oscInner (fun t ↦ t * pm t) pprev / oscInner pprev pprev
    let αq := oscInner (fun t ↦ t * qm t) pm / oscInner pm pm
    let βq := oscInner (fun t ↦ t * qm t) qprev / oscInner qprev qprev
    (fun x ↦ x * pm x - αp * qm x - βp * pprev x, fun x ↦ x * qm x - αq * pm x - βq * qprev x)

/-- First family `p_k` of the paired three-term recurrence. -/
def oscBasisP (ω : ℝ) (k : ℕ) : ℝ → ℝ := (oscBasisPQ ω k).1

/-- Second family `q_k` of the paired three-term recurrence. -/
def oscBasisQ (ω : ℝ) (k : ℕ) : ℝ → ℝ := (oscBasisPQ ω k).2

@[simp] theorem oscBasisP_zero (ω : ℝ) (x : ℝ) : oscBasisP ω 0 x = Real.cos (ω * x) := by rfl
@[simp] theorem oscBasisQ_zero (ω : ℝ) (x : ℝ) : oscBasisQ ω 0 x = Real.sin (ω * x) := by rfl
@[simp] theorem oscBasisP_one (ω : ℝ) (x : ℝ) :
    oscBasisP ω 1 x = x * oscBasisP ω 0 x + (1 / (2 * ω)) * oscBasisQ ω 0 x := by rfl
@[simp] theorem oscBasisQ_one (ω : ℝ) (x : ℝ) :
    oscBasisQ ω 1 x = x * oscBasisQ ω 0 x + (1 / (2 * ω)) * oscBasisP ω 0 x := by rfl

@[simp]
theorem oscBasisP_succ_succ (ω : ℝ) (m : ℕ) (x : ℝ) :
    oscBasisP ω (m + 2) x =
      x * oscBasisP ω (m + 1) x -
        (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisQ ω (m + 1)) /
          oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω (m + 1))) *
          oscBasisQ ω (m + 1) x -
        (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisP ω m) /
          oscInner (oscBasisP ω m) (oscBasisP ω m)) *
          oscBasisP ω m x := by rfl

@[simp]
theorem oscBasisQ_succ_succ (ω : ℝ) (m : ℕ) (x : ℝ) :
    oscBasisQ ω (m + 2) x =
      x * oscBasisQ ω (m + 1) x -
        (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisP ω (m + 1)) /
          oscInner (oscBasisP ω (m + 1)) (oscBasisP ω (m + 1))) *
          oscBasisP ω (m + 1) x -
        (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisQ ω m) /
          oscInner (oscBasisQ ω m) (oscBasisQ ω m)) *
          oscBasisQ ω m x := by rfl

/-- Three-term recurrence step for `oscBasisP ω (k + 1)` whenever `1 ≤ k`. -/
theorem oscBasisP_add_one (ω : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    oscBasisP ω (k + 1) x =
      x * oscBasisP ω k x -
        (oscInner (fun t ↦ t * oscBasisP ω k t) (oscBasisQ ω k) /
          oscInner (oscBasisQ ω k) (oscBasisQ ω k)) * oscBasisQ ω k x -
        (oscInner (fun t ↦ t * oscBasisP ω k t) (oscBasisP ω (k - 1)) /
          oscInner (oscBasisP ω (k - 1)) (oscBasisP ω (k - 1))) * oscBasisP ω (k - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp

/-- Three-term recurrence step for `oscBasisQ ω (k + 1)` whenever `1 ≤ k`. -/
theorem oscBasisQ_add_one (ω : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    oscBasisQ ω (k + 1) x =
      x * oscBasisQ ω k x -
        (oscInner (fun t ↦ t * oscBasisQ ω k t) (oscBasisP ω k) /
          oscInner (oscBasisP ω k) (oscBasisP ω k)) * oscBasisP ω k x -
        (oscInner (fun t ↦ t * oscBasisQ ω k t) (oscBasisQ ω (k - 1)) /
          oscInner (oscBasisQ ω (k - 1)) (oscBasisQ ω (k - 1))) * oscBasisQ ω (k - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp

/-- 4-tuple of polynomial envelopes `(A_k, B_k, C_k, D_k)` for `(p_k, q_k)`. -/
def oscPolyTuple (ω : ℝ) : ℕ → ℝ[X] × ℝ[X] × ℝ[X] × ℝ[X]
  | 0 => (1, 0, 1, 0)
  | 1 => (X, C (1 / (2 * ω)), X, C (1 / (2 * ω)))
  | m + 2 =>
    let pm := oscBasisP ω (m + 1); let qm := oscBasisQ ω (m + 1)
    let pprev := oscBasisP ω m; let qprev := oscBasisQ ω m
    let αp := oscInner (fun t ↦ t * pm t) qm / oscInner qm qm
    let βp := oscInner (fun t ↦ t * pm t) pprev / oscInner pprev pprev
    let αq := oscInner (fun t ↦ t * qm t) pm / oscInner pm pm
    let βq := oscInner (fun t ↦ t * qm t) qprev / oscInner qprev qprev
    let (Am, Bm, Cm, Dm) := oscPolyTuple ω (m + 1)
    let (Ap, Bp, Cp, Dp) := oscPolyTuple ω m
    (X * Am - C αp * Dm - C βp * Ap, X * Bm - C αp * Cm - C βp * Bp,
     X * Cm - C αq * Bm - C βq * Cp, X * Dm - C αq * Am - C βq * Dp)

/-- Polynomial cosine-envelope `A_k` of `oscBasisP ω k`. -/
def oscPolyPA (ω : ℝ) (k : ℕ) : ℝ[X] := (oscPolyTuple ω k).1

/-- Polynomial sine-envelope `B_k` of `oscBasisP ω k`. -/
def oscPolyPB (ω : ℝ) (k : ℕ) : ℝ[X] := (oscPolyTuple ω k).2.1

/-- Polynomial sine-envelope `C_k` of `oscBasisQ ω k`. -/
def oscPolyQC (ω : ℝ) (k : ℕ) : ℝ[X] := (oscPolyTuple ω k).2.2.1

/-- Polynomial cosine-envelope `D_k` of `oscBasisQ ω k`. -/
def oscPolyQD (ω : ℝ) (k : ℕ) : ℝ[X] := (oscPolyTuple ω k).2.2.2

private lemma oscPolyTuple_succ_succ (ω : ℝ) (m : ℕ) :
    oscPolyPA ω (m + 2) = X * oscPolyPA ω (m + 1) -
      C (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisQ ω (m + 1)) /
        oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω (m + 1))) * oscPolyQD ω (m + 1) -
      C (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisP ω m) /
        oscInner (oscBasisP ω m) (oscBasisP ω m)) * oscPolyPA ω m ∧
    oscPolyPB ω (m + 2) = X * oscPolyPB ω (m + 1) -
      C (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisQ ω (m + 1)) /
        oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω (m + 1))) * oscPolyQC ω (m + 1) -
      C (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisP ω m) /
        oscInner (oscBasisP ω m) (oscBasisP ω m)) * oscPolyPB ω m ∧
    oscPolyQC ω (m + 2) = X * oscPolyQC ω (m + 1) -
      C (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisP ω (m + 1)) /
        oscInner (oscBasisP ω (m + 1)) (oscBasisP ω (m + 1))) * oscPolyPB ω (m + 1) -
      C (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisQ ω m) /
        oscInner (oscBasisQ ω m) (oscBasisQ ω m)) * oscPolyQC ω m ∧
    oscPolyQD ω (m + 2) = X * oscPolyQD ω (m + 1) -
      C (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisP ω (m + 1)) /
        oscInner (oscBasisP ω (m + 1)) (oscBasisP ω (m + 1))) * oscPolyPA ω (m + 1) -
      C (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisQ ω m) /
        oscInner (oscBasisQ ω m) (oscBasisQ ω m)) * oscPolyQD ω m :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Joint polynomial-trigonometric envelope representation of `(oscBasisP ω k, oscBasisQ ω k)`. -/
theorem oscBasisPQ_eq_oscPolyTrig (ω : ℝ) (k : ℕ) :
    oscBasisP ω k = oscPolyTrig ω (oscPolyPA ω k) (oscPolyPB ω k) ∧
      oscBasisQ ω k = oscPolyTrig ω (oscPolyQD ω k) (oscPolyQC ω k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => constructor <;> ext x <;>
        simp [oscPolyPA, oscPolyPB, oscPolyQC, oscPolyQD, oscPolyTuple, oscPolyTrig_apply]
    | 1 =>
      constructor
      · ext x; simp [oscPolyPA, oscPolyPB, oscPolyTuple, oscPolyTrig_apply]
      · ext x; simp [oscPolyQC, oscPolyQD, oscPolyTuple, oscPolyTrig_apply]; ring
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega); have hm := ih m (by omega)
      constructor
      · ext x; rw [oscBasisP_succ_succ, congr_fun hm1.1 x, congr_fun hm1.2 x, congr_fun hm.1 x]
        simp only [oscPolyPA, oscPolyPB, oscPolyQC, oscPolyQD, oscPolyTuple, oscPolyTrig_apply,
          eval_sub, eval_mul, eval_X, eval_C]; ring
      · ext x; rw [oscBasisQ_succ_succ, congr_fun hm1.2 x, congr_fun hm1.1 x, congr_fun hm.2 x]
        simp only [oscPolyPA, oscPolyPB, oscPolyQC, oscPolyQD, oscPolyTuple, oscPolyTrig_apply,
          eval_sub, eval_mul, eval_X, eval_C]; ring

/-- Polynomial-trigonometric envelope representation of `oscBasisP ω k`. -/
theorem oscBasisP_eq_oscPolyTrig (ω : ℝ) (k : ℕ) :
    oscBasisP ω k = oscPolyTrig ω (oscPolyPA ω k) (oscPolyPB ω k) :=
  (oscBasisPQ_eq_oscPolyTrig ω k).1

/-- Polynomial-trigonometric envelope representation of `oscBasisQ ω k`. -/
theorem oscBasisQ_eq_oscPolyTrig (ω : ℝ) (k : ℕ) :
    oscBasisQ ω k = oscPolyTrig ω (oscPolyQD ω k) (oscPolyQC ω k) :=
  (oscBasisPQ_eq_oscPolyTrig ω k).2

private lemma degree_C_mul_lt {c : ℝ} {P : ℝ[X]} {n : ℕ}
    (h : P.degree < (n : WithBot ℕ)) : (C c * P).degree < (n : WithBot ℕ) :=
  (degree_mul_le (C c) P).trans_lt (add_lt_of_nonpos_of_lt degree_C_le h)

/-- Multiplication by `X` increases a strict polynomial degree bound by `1`. -/
lemma degree_mul_X_lt {P : ℝ[X]} {n : ℕ} (h : P.degree < (n : WithBot ℕ)) :
    (X * P).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  by_cases hP : P = 0
  · simp [hP]
  · refine (degree_mul_le X P).trans_lt ?_; rw [degree_X]
    have hlt : P.natDegree < n := by rwa [degree_eq_natDegree hP, Nat.cast_lt] at h
    rw [degree_eq_natDegree hP,
      show (1 : WithBot ℕ) + P.natDegree = ((P.natDegree + 1 : ℕ) : WithBot ℕ) by
        push_cast; ring, Nat.cast_lt]; omega

/-- Degree and monicity invariants for `(oscPolyPA, oscPolyPB, oscPolyQC, oscPolyQD)`. -/
theorem oscPoly_monic_degree (ω : ℝ) (k : ℕ) :
    (oscPolyPA ω k).Monic ∧ (oscPolyPA ω k).natDegree = k ∧
      (oscPolyPB ω k).degree < (k : WithBot ℕ) ∧
      (oscPolyQC ω k).Monic ∧ (oscPolyQC ω k).natDegree = k ∧
      (oscPolyQD ω k).degree < (k : WithBot ℕ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [oscPolyPA, oscPolyPB, oscPolyQC, oscPolyQD, oscPolyTuple]
    | 1 =>
      simp only [oscPolyPA, oscPolyPB, oscPolyQC, oscPolyQD, oscPolyTuple, monic_X, natDegree_X,
        Nat.cast_one, true_and]
      exact ⟨degree_C_le.trans_lt (by simp), degree_C_le.trans_lt (by simp)⟩
    | m + 2 =>
      obtain ⟨hAm, hAm_deg, hBm_deg, hCm, hCm_deg, hDm_deg⟩ := ih (m + 1) (by omega)
      obtain ⟨hAp, hAp_deg, hBp_deg, hCp, hCp_deg, hDp_deg⟩ := ih m (by omega)
      obtain ⟨hA_rec, hB_rec, hC_rec, hD_rec⟩ := oscPolyTuple_succ_succ ω m
      have hXAm_monic : (X * oscPolyPA ω (m + 1)).Monic := monic_X.mul hAm
      have hXAm_deg : (X * oscPolyPA ω (m + 1)).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hXAm_monic.ne_zero, monic_X.natDegree_mul' hAm.ne_zero,
          natDegree_X, hAm_deg]; push_cast; ring
      have hXCm_monic : (X * oscPolyQC ω (m + 1)).Monic := monic_X.mul hCm
      have hXCm_deg : (X * oscPolyQC ω (m + 1)).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hXCm_monic.ne_zero, monic_X.natDegree_mul' hCm.ne_zero,
          natDegree_X, hCm_deg]; push_cast; ring
      have hDm_lt : (oscPolyQD ω (m + 1)).degree < ((m + 2 : ℕ) : WithBot ℕ) :=
        hDm_deg.trans (Nat.cast_lt.mpr (by omega))
      have hAp_lt : (oscPolyPA ω m).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hAp.ne_zero, hAp_deg, Nat.cast_lt]; omega
      have hBm_lt : (oscPolyPB ω (m + 1)).degree < ((m + 2 : ℕ) : WithBot ℕ) :=
        hBm_deg.trans (Nat.cast_lt.mpr (by omega))
      have hCp_lt : (oscPolyQC ω m).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hCp.ne_zero, hCp_deg, Nat.cast_lt]; omega
      have hAm_lt : (oscPolyPA ω (m + 1)).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hAm.ne_zero, hAm_deg, Nat.cast_lt]; omega
      have hCm_lt : (oscPolyQC ω (m + 1)).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hCm.ne_zero, hCm_deg, Nat.cast_lt]; omega
      have hA_eq : oscPolyPA ω (m + 2) = X * oscPolyPA ω (m + 1) -
          (C (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisQ ω (m + 1)) /
            oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω (m + 1))) * oscPolyQD ω (m + 1) +
          C (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisP ω m) /
            oscInner (oscBasisP ω m) (oscBasisP ω m)) * oscPolyPA ω m) := by
        rw [hA_rec, sub_sub]
      have hC_eq : oscPolyQC ω (m + 2) = X * oscPolyQC ω (m + 1) -
          (C (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisP ω (m + 1)) /
            oscInner (oscBasisP ω (m + 1)) (oscBasisP ω (m + 1))) * oscPolyPB ω (m + 1) +
          C (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisQ ω m) /
            oscInner (oscBasisQ ω m) (oscBasisQ ω m)) * oscPolyQC ω m) := by
        rw [hC_rec, sub_sub]
      have hA_tail_deg :
          (C (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisQ ω (m + 1)) /
            oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω (m + 1))) * oscPolyQD ω (m + 1) +
          C (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisP ω m) /
            oscInner (oscBasisP ω m) (oscBasisP ω m)) * oscPolyPA ω m).degree <
          (X * oscPolyPA ω (m + 1)).degree := by
        rw [hXAm_deg]; exact (degree_add_le _ _).trans_lt
          (max_lt (degree_C_mul_lt hDm_lt) (degree_C_mul_lt hAp_lt))
      have hC_tail_deg :
          (C (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisP ω (m + 1)) /
            oscInner (oscBasisP ω (m + 1)) (oscBasisP ω (m + 1))) * oscPolyPB ω (m + 1) +
          C (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisQ ω m) /
            oscInner (oscBasisQ ω m) (oscBasisQ ω m)) * oscPolyQC ω m).degree <
          (X * oscPolyQC ω (m + 1)).degree := by
        rw [hXCm_deg]; exact (degree_add_le _ _).trans_lt
          (max_lt (degree_C_mul_lt hBm_lt) (degree_C_mul_lt hCp_lt))
      have hA_monic : (oscPolyPA ω (m + 2)).Monic := hA_eq ▸ hXAm_monic.sub_of_left hA_tail_deg
      have hC_monic : (oscPolyQC ω (m + 2)).Monic := hC_eq ▸ hXCm_monic.sub_of_left hC_tail_deg
      have hA_deg : (oscPolyPA ω (m + 2)).natDegree = m + 2 := by
        have hdeg := degree_sub_eq_left_of_degree_lt hA_tail_deg
        rw [← hA_eq, degree_eq_natDegree hA_monic.ne_zero, hXAm_deg] at hdeg
        exact Nat.cast_injective hdeg
      have hC_deg : (oscPolyQC ω (m + 2)).natDegree = m + 2 := by
        have hdeg := degree_sub_eq_left_of_degree_lt hC_tail_deg
        rw [← hC_eq, degree_eq_natDegree hC_monic.ne_zero, hXCm_deg] at hdeg
        exact Nat.cast_injective hdeg
      have hB_deg : (oscPolyPB ω (m + 2)).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [hB_rec]; exact (degree_sub_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt
          (max_lt (degree_mul_X_lt hBm_deg) (degree_C_mul_lt hCm_lt)))
          (degree_C_mul_lt (hBp_deg.trans (Nat.cast_lt.mpr (by omega)))))
      have hD_deg : (oscPolyQD ω (m + 2)).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [hD_rec]; exact (degree_sub_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt
          (max_lt (degree_mul_X_lt hDm_deg) (degree_C_mul_lt hAm_lt)))
          (degree_C_mul_lt (hDp_deg.trans (Nat.cast_lt.mpr (by omega)))))
      exact ⟨hA_monic, hA_deg, hB_deg, hC_monic, hC_deg, hD_deg⟩

/-- Monicity of the cosine-envelope polynomial `oscPolyPA ω k`. -/
theorem oscPolyPA_monic (ω : ℝ) (k : ℕ) : (oscPolyPA ω k).Monic :=
  (oscPoly_monic_degree ω k).1

/-- Exact degree `(oscPolyPA ω k).natDegree = k`. -/
theorem natDegree_oscPolyPA (ω : ℝ) (k : ℕ) : (oscPolyPA ω k).natDegree = k :=
  (oscPoly_monic_degree ω k).2.1

/-- Strict degree bound `(oscPolyPB ω k).degree < k`. -/
theorem degree_oscPolyPB_lt (ω : ℝ) (k : ℕ) : (oscPolyPB ω k).degree < (k : WithBot ℕ) :=
  (oscPoly_monic_degree ω k).2.2.1

/-- Monicity of the sine-envelope polynomial `oscPolyQC ω k`. -/
theorem oscPolyQC_monic (ω : ℝ) (k : ℕ) : (oscPolyQC ω k).Monic :=
  (oscPoly_monic_degree ω k).2.2.2.1

/-- Exact degree `(oscPolyQC ω k).natDegree = k`. -/
theorem natDegree_oscPolyQC (ω : ℝ) (k : ℕ) : (oscPolyQC ω k).natDegree = k :=
  (oscPoly_monic_degree ω k).2.2.2.2.1

/-- Strict degree bound `(oscPolyQD ω k).degree < k`. -/
theorem degree_oscPolyQD_lt (ω : ℝ) (k : ℕ) : (oscPolyQD ω k).degree < (k : WithBot ℕ) :=
  (oscPoly_monic_degree ω k).2.2.2.2.2

/-- Continuity of `oscBasisP ω k` on `ℝ`. -/
@[fun_prop]
theorem continuous_oscBasisP (ω : ℝ) (k : ℕ) : Continuous (oscBasisP ω k) := by
  rw [oscBasisP_eq_oscPolyTrig]; fun_prop

/-- Continuity of `oscBasisQ ω k` on `ℝ`. -/
@[fun_prop]
theorem continuous_oscBasisQ (ω : ℝ) (k : ℕ) : Continuous (oscBasisQ ω k) := by
  rw [oscBasisQ_eq_oscPolyTrig]; fun_prop

/-- Strict positivity of $\langle p_k, p_k \rangle$ for all nonzero frequencies `ω` and all `k`. -/
theorem oscInner_oscBasisP_self_pos {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) :
    0 < oscInner (oscBasisP ω k) (oscBasisP ω k) := by
  rw [oscBasisP_eq_oscPolyTrig]
  exact oscInner_oscPolyTrig_self_pos hω (Or.inl (oscPolyPA_monic ω k).ne_zero)

/-- Strict positivity of $\langle q_k, q_k \rangle$ for all nonzero frequencies `ω` and all `k`. -/
theorem oscInner_oscBasisQ_self_pos {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) :
    0 < oscInner (oscBasisQ ω k) (oscBasisQ ω k) := by
  rw [oscBasisQ_eq_oscPolyTrig]
  exact oscInner_oscPolyTrig_self_pos hω (Or.inr (oscPolyQC_monic ω k).ne_zero)

/-- Alternating parity of `oscBasisP` and `oscBasisQ` for every frequency `ω`. -/
theorem oscBasisPQ_parity (ω : ℝ) (k : ℕ) :
    (Even k → Function.Even (oscBasisP ω k) ∧ Function.Odd (oscBasisQ ω k)) ∧
      (Odd k → Function.Odd (oscBasisP ω k) ∧ Function.Even (oscBasisQ ω k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact ⟨fun _ ↦ ⟨fun x ↦ by simp [Real.cos_neg], fun x ↦ by simp [Real.sin_neg]⟩,
        fun hodd ↦ absurd hodd (by decide)⟩
    | 1 =>
      refine ⟨fun heven ↦ absurd heven (by decide), fun _ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
      · simp [Real.cos_neg, Real.sin_neg]; ring
      · simp [Real.cos_neg, Real.sin_neg]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega); have hm := ih m (by omega); constructor
      · intro heven
        have hm_even : Even m := by simpa [Nat.even_add] using heven
        have hm1_odd : Odd (m + 1) := by obtain ⟨r, rfl⟩ := hm_even; exact ⟨r, by ring⟩
        obtain ⟨hp_prev, hq_prev⟩ := hm.1 hm_even; obtain ⟨hp_m1, hq_m1⟩ := hm1.2 hm1_odd
        exact ⟨fun x ↦ by
          simp only [oscBasisP_succ_succ, hp_m1.eq x, hq_m1.eq x, hp_prev.eq x]; ring,
          fun x ↦ by simp only [oscBasisQ_succ_succ, hq_m1.eq x, hp_m1.eq x, hq_prev.eq x]; ring⟩
      · intro hodd
        have hm_odd : Odd m := by obtain ⟨r, hr⟩ := hodd; exact ⟨r - 1, by omega⟩
        have hm1_even : Even (m + 1) := by obtain ⟨r, rfl⟩ := hm_odd; exact ⟨r + 1, by ring⟩
        obtain ⟨hp_prev, hq_prev⟩ := hm.2 hm_odd; obtain ⟨hp_m1, hq_m1⟩ := hm1.1 hm1_even
        exact ⟨fun x ↦ by
          simp only [oscBasisP_succ_succ, hp_m1.eq x, hq_m1.eq x, hp_prev.eq x]; ring,
          fun x ↦ by simp only [oscBasisQ_succ_succ, hq_m1.eq x, hp_m1.eq x, hq_prev.eq x]; ring⟩

/-- `oscBasisP ω k` is an even function whenever `k` is even. -/
theorem even_oscBasisP {ω : ℝ} {k : ℕ} (hk : Even k) : Function.Even (oscBasisP ω k) :=
  (oscBasisPQ_parity ω k).1 hk |>.1

/-- `oscBasisQ ω k` is an odd function whenever `k` is even. -/
theorem odd_oscBasisQ {ω : ℝ} {k : ℕ} (hk : Even k) : Function.Odd (oscBasisQ ω k) :=
  (oscBasisPQ_parity ω k).1 hk |>.2

/-- `oscBasisP ω k` is an odd function whenever `k` is odd. -/
theorem odd_oscBasisP {ω : ℝ} {k : ℕ} (hk : Odd k) : Function.Odd (oscBasisP ω k) :=
  (oscBasisPQ_parity ω k).2 hk |>.1

/-- `oscBasisQ ω k` is an even function whenever `k` is odd. -/
theorem even_oscBasisQ {ω : ℝ} {k : ℕ} (hk : Odd k) : Function.Even (oscBasisQ ω k) :=
  (oscBasisPQ_parity ω k).2 hk |>.2

/-- Interleaved paired recurrence sequence: `oscBasisP ω (i/2)` at `2k` and `oscBasisQ ω (i/2)` at
`2k + 1`. -/
def oscPairedFun (ω : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if i % 2 = 0 then oscBasisP ω (i / 2) x else oscBasisQ ω (i / 2) x

lemma oscPairedFun_def (ω : ℝ) (i : ℕ) :
    oscPairedFun ω i = fun x ↦
      if i % 2 = 0 then oscBasisP ω (i / 2) x else oscBasisQ ω (i / 2) x := by rfl

@[simp, grind =]
theorem oscPairedFun_two_mul (ω : ℝ) (k : ℕ) (x : ℝ) :
    oscPairedFun ω (2 * k) x = oscBasisP ω k x := by simp [oscPairedFun]

@[simp, grind =]
theorem oscPairedFun_two_mul_add_one (ω : ℝ) (k : ℕ) (x : ℝ) :
    oscPairedFun ω (2 * k + 1) x = oscBasisQ ω k x := by
  simp [oscPairedFun, Nat.mul_add_mod_self_left, show (2 * k + 1) / 2 = k by omega]

/-- Membership of `oscBasisP ω k` (`k ≤ N`) in `oscTrigSpan ω N`. -/
lemma oscBasisP_mem_oscTrigSpan (ω : ℝ) {k N : ℕ} (hk : k ≤ N) :
    oscBasisP ω k ∈ oscTrigSpan ω N := by
  rw [oscBasisP_eq_oscPolyTrig]
  refine (mem_oscTrigSpan_iff ω N _).mpr ⟨oscPolyPA ω k, oscPolyPB ω k, ?_, ?_, rfl⟩
  · rw [degree_eq_natDegree (oscPolyPA_monic ω k).ne_zero, natDegree_oscPolyPA, Nat.cast_lt]; omega
  · exact (degree_oscPolyPB_lt ω k).trans (Nat.cast_lt.mpr (by omega))

/-- Membership of `oscBasisQ ω k` (`k ≤ N`) in `oscTrigSpan ω N`. -/
lemma oscBasisQ_mem_oscTrigSpan (ω : ℝ) {k N : ℕ} (hk : k ≤ N) :
    oscBasisQ ω k ∈ oscTrigSpan ω N := by
  rw [oscBasisQ_eq_oscPolyTrig]
  refine (mem_oscTrigSpan_iff ω N _).mpr ⟨oscPolyQD ω k, oscPolyQC ω k, ?_, ?_, rfl⟩
  · exact (degree_oscPolyQD_lt ω k).trans (Nat.cast_lt.mpr (by omega))
  · rw [degree_eq_natDegree (oscPolyQC_monic ω k).ne_zero, natDegree_oscPolyQC, Nat.cast_lt]; omega

/-- Membership of `oscPairedFun ω i` (`i < 2 * (N + 1)`) in `oscTrigSpan ω N`. -/
lemma oscPairedFun_mem_oscTrigSpan (ω : ℝ) {N i : ℕ} (hi : i < 2 * (N + 1)) :
    oscPairedFun ω i ∈ oscTrigSpan ω N := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [show oscPairedFun ω (2 * k) = oscBasisP ω k by ext x; simp]
    exact oscBasisP_mem_oscTrigSpan ω (by omega)
  · rw [show oscPairedFun ω (2 * k + 1) = oscBasisQ ω k by ext x; simp]
    exact oscBasisQ_mem_oscTrigSpan ω (by omega)

private lemma coeff_eq_zero_of_lt_deg {P : ℝ[X]} {n : ℕ} (h : P.degree < (n : WithBot ℕ)) :
    P.coeff n = 0 := by
  by_cases hpz : P = 0
  · simp [hpz]
  · exact coeff_eq_zero_of_natDegree_lt (by rwa [degree_eq_natDegree hpz, Nat.cast_lt] at h)

private lemma oscBasisPQ_step_coeff (N : ℕ) (c : Fin (2 * (N + 1)) → ℝ)
    (P Q : ℕ → ℝ[X]) (hP_deg : ∀ k ≤ N, (P k).Monic ∧ (P k).natDegree = k)
    (hQ_deg : ∀ k ≤ N, (Q k).degree < (k : WithBot ℕ))
    (hsum : ∑ k : Fin (N + 1),
      (c ⟨2 * k.val, by omega⟩ • P k.val + c ⟨2 * k.val + 1, by omega⟩ • Q k.val) = 0)
    (m : ℕ) (hm : m ≤ N) (hhi : ∀ j : Fin (N + 1), m < j.val →
      c ⟨2 * j.val, by omega⟩ = 0 ∧ c ⟨2 * j.val + 1, by omega⟩ = 0) :
    c ⟨2 * m, by omega⟩ = 0 := by
  have h1 := congr_arg (fun p : ℝ[X] ↦ p.coeff m) hsum
  simp only [finsetSum_coeff, coeff_add, smul_eq_C_mul, coeff_C_mul, coeff_zero] at h1
  let k : Fin (N + 1) := ⟨m, by omega⟩
  have hterm : ∑ j : Fin (N + 1),
      (c ⟨2 * j.val, by omega⟩ * (P j.val).coeff m +
        c ⟨2 * j.val + 1, by omega⟩ * (Q j.val).coeff m) = c ⟨2 * m, by omega⟩ := by
    rw [Finset.sum_eq_single k]
    · have hQ0 : (Q m).coeff m = 0 := coeff_eq_zero_of_lt_deg (hQ_deg m hm)
      have hP1 : (P m).coeff m = 1 := by
        have := (hP_deg m hm).1.leadingCoeff; rwa [leadingCoeff, (hP_deg m hm).2] at this
      change c ⟨2 * m, _⟩ * (P m).coeff m + c ⟨2 * m + 1, _⟩ * (Q m).coeff m = _
      rw [hQ0, hP1]; ring
    · intro j _ hjk; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hj_lt | hj_gt
      · have hP0 : (P j.val).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [(hP_deg j.val (by omega)).2]; exact hj_lt)
        have hQ0 : (Q j.val).coeff m = 0 :=
          coeff_eq_zero_of_lt_deg ((hQ_deg j.val (by omega)).trans (Nat.cast_lt.mpr hj_lt))
        rw [hP0, hQ0]; ring
      · obtain ⟨hc1, hc2⟩ := hhi j hj_gt; rw [hc1, hc2]; ring
    · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
  rwa [hterm] at h1

private lemma oscBasisPQ_coeff_zero_of_downward (ω : ℝ) (N : ℕ) (c : Fin (2 * (N + 1)) → ℝ)
    (hcos : ∑ k : Fin (N + 1),
      (c ⟨2 * k.val, by omega⟩ • oscPolyPA ω k.val +
        c ⟨2 * k.val + 1, by omega⟩ • oscPolyQD ω k.val) = 0)
    (hsin : ∑ k : Fin (N + 1),
      (c ⟨2 * k.val, by omega⟩ • oscPolyPB ω k.val +
        c ⟨2 * k.val + 1, by omega⟩ • oscPolyQC ω k.val) = 0) :
    ∀ d ≤ N, ∀ k : Fin (N + 1), N - d ≤ k.val →
      c ⟨2 * k.val, by omega⟩ = 0 ∧ c ⟨2 * k.val + 1, by omega⟩ = 0 := by
  let c' : Fin (2 * (N + 1)) → ℝ := fun i ↦
    if i.val % 2 = 0 then
      if h : i.val + 1 < 2 * (N + 1) then c ⟨i.val + 1, h⟩ else 0
    else c ⟨i.val - 1, by omega⟩
  have hsin' : ∑ j : Fin (N + 1),
      (c' ⟨2 * j.val, by omega⟩ • oscPolyQC ω j.val +
        c' ⟨2 * j.val + 1, by omega⟩ • oscPolyPB ω j.val) = 0 := by
    refine Eq.trans ?_ hsin; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hlt : 2 * j.val + 1 < 2 * (N + 1) := by omega
    simp only [c', Nat.mul_mod_right, ↓reduceIte, hlt, dite_true, hmod, add_tsub_cancel_right]
    rw [add_comm]
  intro d hd; induction d with
  | zero =>
    intro k hk; have hk_eq : k.val = N := by omega
    have h1 := oscBasisPQ_step_coeff N c (oscPolyPA ω) (oscPolyQD ω)
      (fun r _ ↦ ⟨oscPolyPA_monic ω r, natDegree_oscPolyPA ω r⟩)
      (fun r _ ↦ degree_oscPolyQD_lt ω r) hcos N le_rfl (fun j hj ↦ absurd hj (by omega))
    have h2 := oscBasisPQ_step_coeff N c' (oscPolyQC ω) (oscPolyPB ω)
      (fun r _ ↦ ⟨oscPolyQC_monic ω r, natDegree_oscPolyQC ω r⟩)
      (fun r _ ↦ degree_oscPolyPB_lt ω r) hsin' N le_rfl (fun j hj ↦ absurd hj (by omega))
    have hltN : 2 * N + 1 < 2 * (N + 1) := by omega
    simp only [c', Nat.mul_mod_right, ↓reduceIte, hltN, dite_true] at h2
    have hidx1 : (⟨2 * k.val, by omega⟩ : Fin (2 * (N + 1))) = ⟨2 * N, by omega⟩ :=
      Fin.ext (by simp [hk_eq])
    have hidx2 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * (N + 1))) = ⟨2 * N + 1, by omega⟩ :=
      Fin.ext (by simp [hk_eq])
    rw [hidx1, hidx2]; exact ⟨h1, h2⟩
  | succ d ih =>
    intro k hk; by_cases hgt : N - d ≤ k.val
    · exact ih (by omega) k hgt
    · have hk_le : k.val ≤ N := by omega
      have hhi : ∀ j : Fin (N + 1), k.val < j.val →
          c ⟨2 * j.val, by omega⟩ = 0 ∧ c ⟨2 * j.val + 1, by omega⟩ = 0 :=
        fun j hj ↦ ih (by omega) j (by omega)
      have hhi' : ∀ j : Fin (N + 1), k.val < j.val →
          c' ⟨2 * j.val, by omega⟩ = 0 ∧ c' ⟨2 * j.val + 1, by omega⟩ = 0 := fun j hj ↦ by
        obtain ⟨ha, hb⟩ := hhi j hj
        have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hltj : 2 * j.val + 1 < 2 * (N + 1) := by omega
        simp only [c', Nat.mul_mod_right, ↓reduceIte, hltj, dite_true, hmod, add_tsub_cancel_right]
        exact ⟨hb, ha⟩
      have h1 := oscBasisPQ_step_coeff N c (oscPolyPA ω) (oscPolyQD ω)
        (fun r _ ↦ ⟨oscPolyPA_monic ω r, natDegree_oscPolyPA ω r⟩)
        (fun r _ ↦ degree_oscPolyQD_lt ω r) hcos k.val hk_le hhi
      have h2 := oscBasisPQ_step_coeff N c' (oscPolyQC ω) (oscPolyPB ω)
        (fun r _ ↦ ⟨oscPolyQC_monic ω r, natDegree_oscPolyQC ω r⟩)
        (fun r _ ↦ degree_oscPolyPB_lt ω r) hsin' k.val hk_le hhi'
      have hltk : 2 * k.val + 1 < 2 * (N + 1) := by omega
      simp only [c', Nat.mul_mod_right, ↓reduceIte, hltk, dite_true] at h2; exact ⟨h1, h2⟩

/-- Linear independence of the paired recurrence family `{oscPairedFun ω i}_{i < 2(N + 1)}` in
`oscTrigSpan ω N` for every nonzero frequency `ω`. -/
lemma oscBasisPQ_linearIndependent {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    LinearIndependent ℝ (fun i : Fin (2 * (N + 1)) ↦
      (⟨oscPairedFun ω i.val, oscPairedFun_mem_oscTrigSpan ω i.isLt⟩ : oscTrigSpan ω N)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc' : ∑ i : Fin (2 * (N + 1)), c i • oscPairedFun ω i.val = 0 := by
    simpa [Submodule.coe_sum, SetLike.val_smul] using congr_arg (oscTrigSpan ω N).subtype hc
  have hsum : oscPolyTrig ω
      (∑ k : Fin (N + 1), (c ⟨2 * k.val, by omega⟩ • oscPolyPA ω k.val +
        c ⟨2 * k.val + 1, by omega⟩ • oscPolyQD ω k.val))
      (∑ k : Fin (N + 1), (c ⟨2 * k.val, by omega⟩ • oscPolyPB ω k.val +
        c ⟨2 * k.val + 1, by omega⟩ • oscPolyQC ω k.val)) = 0 := by
    ext x; have hx := congr_fun hc' x; rw [Finset.sum_apply, sum_fin_two_mul] at hx
    simp only [oscPolyTrig_apply, eval_finsetSum, eval_add, eval_smul, smul_eq_mul,
      Finset.sum_add_distrib, Pi.zero_apply]
    have hsum_eq :
        (∑ x_1 : Fin (N + 1), c ⟨2 * x_1.val, by omega⟩ * (oscPolyPA ω x_1.val).eval x +
          ∑ x_1 : Fin (N + 1), c ⟨2 * x_1.val + 1, by omega⟩ * (oscPolyQD ω x_1.val).eval x) *
            Real.cos (ω * x) +
          (∑ x_1 : Fin (N + 1), c ⟨2 * x_1.val, by omega⟩ * (oscPolyPB ω x_1.val).eval x +
          ∑ x_1 : Fin (N + 1), c ⟨2 * x_1.val + 1, by omega⟩ * (oscPolyQC ω x_1.val).eval x) *
            Real.sin (ω * x) =
        ∑ k : Fin (N + 1), ((c ⟨2 * k.val, by omega⟩ • oscPairedFun ω (2 * k.val)) x +
          (c ⟨2 * k.val + 1, by omega⟩ • oscPairedFun ω (2 * k.val + 1)) x) := by
      simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, oscPairedFun_two_mul, oscPairedFun_two_mul_add_one,
        oscBasisP_eq_oscPolyTrig, oscBasisQ_eq_oscPolyTrig, oscPolyTrig_apply]; ring
    exact hsum_eq.trans hx
  obtain ⟨hcos, hsin⟩ := (oscPolyTrig_eq_zero_iff hω _ _).mp hsum
  have hdown := oscBasisPQ_coeff_zero_of_downward ω N c hcos hsin N le_rfl
  intro i; rcases Nat.even_or_odd' i.val with ⟨k, hk | hk⟩
  · have hi : i = ⟨2 * k, by omega⟩ := Fin.ext hk
    simpa [hi] using (hdown ⟨k, by omega⟩ (by simp)).1
  · have hi : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
    simpa [hi] using (hdown ⟨k, by omega⟩ (by simp)).2

/-- Explicit `Module.Basis` of `oscTrigSpan ω N` given by the paired three-term recurrence family
$\{p_k, q_k\}_{k=0}^N$, valid for **every** nonzero frequency `ω ≠ 0`. -/
def oscPairedBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    Module.Basis (Fin (2 * (N + 1))) ℝ (oscTrigSpan ω N) :=
  Module.Basis.mk
    (v := fun i : Fin (2 * (N + 1)) ↦
      ⟨oscPairedFun ω i.val, oscPairedFun_mem_oscTrigSpan ω i.isLt⟩)
    (oscBasisPQ_linearIndependent hω N) (by
      have _ := Module.Finite.of_basis (legendreTrigBasis hω N)
      have hsp : Submodule.span ℝ (Set.range (fun i : Fin (2 * (N + 1)) ↦
          (⟨oscPairedFun ω i.val, oscPairedFun_mem_oscTrigSpan ω i.isLt⟩ :
            oscTrigSpan ω N))) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card (oscBasisPQ_linearIndependent hω N),
          Fintype.card_fin, finrank_oscTrigSpan hω N]
      exact hsp.ge)

@[simp]
theorem coe_oscPairedBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) (i : Fin (2 * (N + 1))) :
    (oscPairedBasis hω N i : ℝ → ℝ) = oscPairedFun ω i.val := by simp [oscPairedBasis]

/-- The image of `oscPairedBasis hω N` under the canonical embedding `oscTrigSpanToOscL2 ω N`
is linearly independent in the Hilbert space `oscL2`. -/
theorem linearIndependent_oscTrigSpanToOscL2_oscPairedBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    LinearIndependent ℝ
      (fun i : Fin (2 * (N + 1)) ↦ oscTrigSpanToOscL2 ω N (oscPairedBasis hω N i)) :=
  (oscPairedBasis hω N).linearIndependent.map' (oscTrigSpanToOscL2 ω N)
    (LinearMap.ker_eq_bot.mpr (oscTrigSpanToOscL2_injective hω N))

/-- The paired recurrence family spans the $L^2([-1, 1])$ image of `oscTrigSpan ω N` inside
`oscL2`. -/
theorem range_oscTrigSpanToOscL2_eq_span_oscPairedBasis {ω : ℝ} (hω : ω ≠ 0) (N : ℕ) :
    LinearMap.range (oscTrigSpanToOscL2 ω N) =
      Submodule.span ℝ
        (Set.range fun i : Fin (2 * (N + 1)) ↦ oscTrigSpanToOscL2 ω N (oscPairedBasis hω N i)) := by
  rw [LinearMap.range_eq_map, ← (oscPairedBasis hω N).span_eq, Submodule.map_span,
    ← Set.range_comp]
  rfl

end PairedRecurrence

end Papers.arxiv_2301_07538
