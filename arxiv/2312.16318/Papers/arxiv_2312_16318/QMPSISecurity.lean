module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapaswini Mohanty, Vikas Srivastava, Sumit
   Kumar Debnath, Pantelimon Stanica, "Quantum Secure Protocols for Multiparty Computations",
   arXiv:2312.16318, https://arxiv.org/abs/2312.16318. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16318.QMPSI
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Security Analysis of `qMPSI` (Theorems 4–6 and Refutation of Theorem 5)

This module formalizes Section 4.2 (`main.tex:322-344`) of *Quantum Secure Protocols for
Multiparty Computations* (`arXiv:2312.16318`):

- **Theorem 4 (`main.tex:323-329`, `A_1` privacy)**: When the common mask polynomial `u` shared by
  `A_2, …, A_m` is uniformly random of degree at most `3n`, its evaluations `(u(α_i))_i` form a
  uniform one-time pad on `(ZMod p)^(3n + 1)` via Lagrange interpolation (`evalPolyEquiv`).
  Consequently, `A_1`'s Step-4 message vector `R` (and `R - P'_{A_1} - u_{A_1}`) is uniformly
  distributed on `(ZMod p)^(3n + 1)`, completely independent of `(S_{A_2}, …, S_{A_m})`
  (`theorem_4_qMpsi_a1_privacy`), while `A_1`'s Step-1 `qOLE` views are already independent of
  `P'_{A_2}` by Theorem 2.
- **Theorem 5 (`main.tex:330-337`, Collusion resistance — REFUTED, Case 2)**: Under all standing
  hypotheses of `qMPSI` (prime `p ≥ 3n + 1`, distinct `α_i`, honest non-collusive `A_1` and `TP`,
  valid masks in `𝒮` of exact degree `n`, `deg u_{A_1} = n`, and arbitrary `u` of degree `≤ 3n`),
  collusion resistance fails deterministically with distinguishing advantage `1`:
  1. **Interior two-party attack (`m ≥ 4`, `theorem_5_refuted_interior_attack`,
     `theorem_5_refuted_no_simulator_m4`)**: For any interior victim `A_{k+1}` (`2 ≤ k < m - 1`),
     just `{A_k, A_{k+2}}` (excluding `A_1` and `TP`) interpolate `D = P_{k+2} - P_k` from their
     legitimate `qOLE` outputs and evaluate `D(γ)` at `γ ∈ S_{A_{k+2}}`, recovering the exact
     pairwise intersection `S_{A_{k+1}} ∩ S_{A_{k+2}}` with zero error regardless of `u_{A_1}` or
     `u`.
  2. **Coalition attack on `A_1` (`m ≥ 3`, `theorem_5_refuted_a1_attack`,
     `theorem_5_refuted_no_simulator_m3`)**: `{A_2, …, A_m}` (excluding `A_1` and `TP`) subtract
     `∑_{j=3}^m P'_{A_j} r_{j-1}` from `P_∩` and evaluate on `S_{A_2}`, deterministically
     recovering `S_{A_1} ∩ S_{A_2}` even when `⋂_j S_{A_j} = ∅`.
  3. **Euclidean-division attack on `A_m` (`m ≥ 3`,
     `theorem_5_refuted_last_party_division_attack`)**: `{A_2, …, A_{m-1}}` (just `A_2` alone when
     `m = 3`!) divide `P_∩ - P_{m-1} = P'_{A_m} r_{m-1} - u_{A_1}` by `r_{m-1}` (when
     `deg r_{m-1} = n ≥ deg u_{A_1}`), obtaining `q = P'_{A_m} - C(c)` which is constant on all of
     `S_{A_m}` and recovers exact membership in `S_{A_m}` whenever any intersection element is
     known.
- **Theorem 6 (`main.tex:338-343`, `TP` privacy)**: Even if `TP` intercepts both Step-4 (`R`) and
  Step-5 (`R' = R - u_{A_1}`) messages, under uniformly random `u` of degree `≤ 3n` the joint
  distribution of `(R, R')` depends solely on `u_{A_1}` and is completely independent of all
  parties' private sets and their intersection (`theorem_6_qMpsi_tp_privacy`), while `TP` learns
  nothing during the `(m - 1)(3n + 1)` `qOLE` executions by Theorem 3.

## Main definitions

- `Papers.arxiv_2312_16318.evalPolyEquiv`: bijection `(ZMod p)^(3n+1) ≃ (ZMod p)^(3n+1)` between
  degree-`≤ 3n` polynomial coefficients and their values at `3n + 1` distinct nodes.
- `Papers.arxiv_2312_16318.qMpsiA1Step4Dist`, `qMpsiA1ReducedDist`, `qMpsiTPInterceptDist`:
  exact `PMF` distributions of `A_1`'s and `TP`'s views over uniform degree-`≤ 3n` mask `u`.
- `Papers.arxiv_2312_16318.interiorAttackPoly`, `coalitionA1AttackPoly`,
  `lastPartyDivisionQuot`: explicit polynomial attacks refuting Theorem 5.

## Main results

- `Papers.arxiv_2312_16318.theorem_4_qMpsi_a1_privacy`: Theorem 4 (`main.tex:323-329`).
- `Papers.arxiv_2312_16318.qMpsi_standing_hypotheses_nonvacuous`: unconditional non-vacuity
  witness for all `qMPSI` standing hypotheses at `m = 3` and `m = 4`.
- `Papers.arxiv_2312_16318.theorem_5_refuted_interior_attack`,
  `theorem_5_refuted_no_simulator_m4`, `theorem_5_refuted_a1_attack`,
  `theorem_5_refuted_no_simulator_m3`, `theorem_5_refuted_last_party_division_attack`: Case-2
  refutations of Theorem 5 (`main.tex:330-337`).
- `Papers.arxiv_2312_16318.theorem_6_qMpsi_tp_privacy`: Theorem 6 (`main.tex:338-343`).
-/

public section

namespace Papers.arxiv_2312_16318

open Polynomial Finset Cslib Cslib.Probability

/-! ### Evaluation Bijection for Degree-`≤ 3n` Mask Polynomials -/

section MaskBijection

/-- Bijection between coefficient vectors `c : Fin (3n + 1) → ZMod p` (polynomials of degree at
most `3n`) and their evaluation vectors `(u(α_i))_i` at `3n + 1` distinct points `evalPts`. -/
noncomputable def evalPolyEquiv {p n : ℕ} [Fact p.Prime] (evalPts : Fin (3 * n + 1) ↪ ZMod p) :
    (Fin (3 * n + 1) → ZMod p) ≃ (Fin (3 * n + 1) → ZMod p) where
  toFun c i := (polyOfCoeffs c).eval (evalPts i)
  invFun v := coeffsOfPoly (3 * n) (Lagrange.interpolate Finset.univ evalPts v)
  left_inv c := by
    dsimp only
    rw [interpolate_eq_of_natDegree_le evalPts _ (natDegree_polyOfCoeffs_le c)]
    exact coeffsOfPoly_polyOfCoeffs c
  right_inv v := by
    have hinj : Set.InjOn evalPts (Finset.univ : Finset (Fin (3 * n + 1))) :=
      evalPts.injective.injOn
    have hdeg : (Lagrange.interpolate Finset.univ evalPts v).natDegree ≤ 3 * n := by
      by_cases h0 : Lagrange.interpolate Finset.univ evalPts v = 0
      · simp [h0]
      · have hlt : (Lagrange.interpolate Finset.univ evalPts v).degree <
            (Finset.univ : Finset (Fin (3 * n + 1))).card :=
          Lagrange.degree_interpolate_lt v hinj
        have hcard : (Finset.univ : Finset (Fin (3 * n + 1))).card = 3 * n + 1 := by simp
        rw [hcard, degree_eq_natDegree h0] at hlt
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
    funext i
    dsimp only
    rw [polyOfCoeffs_coeffsOfPoly hdeg]
    exact Lagrange.eval_interpolate_at_node v hinj (Finset.mem_univ i)

/-- Adding a fixed base vector `base` to `(polyOfCoeffs c).eval (evalPts ·)` is a bijection on
`Fin (3n + 1) → ZMod p`. -/
noncomputable def shiftedEvalEquiv {p n : ℕ} [Fact p.Prime] (evalPts : Fin (3 * n + 1) ↪ ZMod p)
    (base : Fin (3 * n + 1) → ZMod p) :
    (Fin (3 * n + 1) → ZMod p) ≃ (Fin (3 * n + 1) → ZMod p) :=
  (evalPolyEquiv evalPts).trans (Equiv.addLeft base)

end MaskBijection

/-! ### Theorem 4: Privacy Against `A_1` (`main.tex:323-329`) -/

section Theorem4

/-- Distribution of the Step-4 message vector `(R^1, …, R^{3n+1})` received by `A_1` from `A_m`
when the shared mask `u` is drawn uniformly over polynomials of degree at most `3n`. -/
noncomputable def qMpsiA1Step4Dist {p m n : ℕ} [Fact p.Prime] (run : QMPSIRun p m n)
    (hm : 0 < m) : PMF (Fin (3 * n + 1) → ZMod p) :=
  (PMF.uniformOfFintype (Fin (3 * n + 1) → ZMod p)).map fun c =>
    ({ run with uShared := polyOfCoeffs c }).step4Msg hm

/-- Distribution of the reduced vector `(R^i - P'_{A_1}(α_i) - u_{A_1}(α_i))_i` computed by `A_1`
in the proof of Theorem 4 (`main.tex:327`). -/
noncomputable def qMpsiA1ReducedDist {p m n : ℕ} [Fact p.Prime] (run : QMPSIRun p m n)
    (hm : 0 < m) : PMF (Fin (3 * n + 1) → ZMod p) :=
  (PMF.uniformOfFintype (Fin (3 * n + 1) → ZMod p)).map fun c i =>
    ({ run with uShared := polyOfCoeffs c }).step4Msg hm i -
      (run.party1Poly hm).eval (run.evalPts i)

/-- **Theorem 4 (`main.tex:323-329`): `A_1` cannot learn anything about the private sets of other
parties**.
When the common mask `u` shared by `A_2, …, A_m` is sampled uniformly from polynomials of degree
at most `3n` over the prime field `ZMod p`:
1. `A_1`'s Step-4 message vector `(R^1, …, R^{3n+1})` is uniformly distributed on
   `Fin (3n + 1) → ZMod p`, independent of all other parties' sets and masks.
2. `A_1`'s reduced vector `(R^i - P'_{A_1}(α_i) - u_{A_1}(α_i))_i` (`main.tex:327`) is likewise
   uniformly distributed on `Fin (3n + 1) → ZMod p`, revealing zero information about
   `S_{A_2}, …, S_{A_m}` or their intersection `S_{A_2} ∩ ⋯ ∩ S_{A_m}`.
3. For any two runs `run₁, run₂` (with arbitrary private sets for `A_2, …, A_m`), `A_1`'s Step-4
   and reduced view distributions are identical (and Step-1 `qOLE` Bob-views are independent of
   `P'_{A_2}` by `theorem_2_qole_bob_privacy`). -/
theorem theorem_4_qMpsi_a1_privacy {p m n : ℕ} [Fact p.Prime]
    (run₁ run₂ : QMPSIRun p m n) (hm : 0 < m) :
    qMpsiA1Step4Dist run₁ hm = PMF.uniformOfFintype (Fin (3 * n + 1) → ZMod p) ∧
      qMpsiA1ReducedDist run₁ hm = PMF.uniformOfFintype (Fin (3 * n + 1) → ZMod p) ∧
      qMpsiA1Step4Dist run₁ hm = qMpsiA1Step4Dist run₂ hm ∧
      qMpsiA1ReducedDist run₁ hm = qMpsiA1ReducedDist run₂ hm := by
  have hstep4 : ∀ run : QMPSIRun p m n,
      qMpsiA1Step4Dist run hm = PMF.uniformOfFintype (Fin (3 * n + 1) → ZMod p) := by
    intro run
    let base : Fin (3 * n + 1) → ZMod p := fun i => run.chainVal i (m - 1) (by omega)
    let e := shiftedEvalEquiv run.evalPts base
    have heq : (fun c => ({ run with uShared := polyOfCoeffs c }).step4Msg hm) = e := by
      funext c i
      have hchain := run.chainVal_with_uShared (polyOfCoeffs c) i (m - 1) (by omega)
      rw [QMPSIRun.step4Msg_eq, hchain]
      rfl
    rw [qMpsiA1Step4Dist, heq, ← PMF.bind_pure_comp]
    have h := Probability.PMF.uniformOfFintype_bind_bijective (f := e) e.bijective
      (k := PMF.pure) (k' := PMF.pure ∘ e) (fun _ => rfl)
    simpa only [PMF.bind_pure] using h
  have hred : ∀ run : QMPSIRun p m n,
      qMpsiA1ReducedDist run hm = PMF.uniformOfFintype (Fin (3 * n + 1) → ZMod p) := by
    intro run
    have hmap : qMpsiA1ReducedDist run hm =
        (qMpsiA1Step4Dist run hm).map
          (fun v => v + fun i => -(run.party1Poly hm).eval (run.evalPts i)) := by
      rw [qMpsiA1ReducedDist, qMpsiA1Step4Dist, PMF.map_comp]
      congr 1
      funext c i
      exact sub_eq_add_neg _ _
    rw [hmap, hstep4 run]
    exact Probability.PMF.uniformOfFintype_map_add_right
      (G := Fin (3 * n + 1) → ZMod p) (fun i => -(run.party1Poly hm).eval (run.evalPts i))
  exact ⟨hstep4 run₁, hred run₁, (hstep4 run₁).trans (hstep4 run₂).symm,
    (hred run₁).trans (hred run₂).symm⟩

end Theorem4

/-! ### Theorem 5 (Refuted, Case 2): Deterministic Collusion Attacks Excluding `A_1` and `TP` -/

section Theorem5Refuted

/-- Standing-hypothesis non-vacuity helper over `ZMod 7`: distinctness of small naturals mod 7. -/
private theorem zmod7_natCast_ne (a b : ℕ) (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
    (a : ZMod 7) ≠ (b : ZMod 7) := by
  intro h
  have hv := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hab hv

/-- Canonical 4 distinct evaluation points `0, 1, 2, 3 ∈ ZMod 7` (`3 * 1 + 1 = 4 ≤ 7`). -/
private def evalPts4Mod7 : Fin 4 ↪ ZMod 7 :=
  ⟨fun i => (i.1 : ZMod 7), fun i j hij => by
    have hv := congrArg ZMod.val hij
    simp only [ZMod.val_natCast] at hv
    exact Fin.ext (by omega)⟩

/-- **Standing-hypothesis non-vacuity witness for `qMPSI`**: all standing hypotheses of `qMPSI`
(`QMPSIRun.IsValid`, prime `p = 7 ≥ 3n + 1`, exact degree-`n` masks in `𝒮`, exact degree-`n`
`u_{A_1}`) are jointly inhabited on concrete non-degenerate instances for both `m = 3` and `m = 4`
parties. -/
theorem qMpsi_standing_hypotheses_nonvacuous :
    (∃ run : QMPSIRun 7 3 1, run.IsValid ∧
      (∀ j : Fin 3, (run.rA j).natDegree = 1 ∧ (run.rChain j).natDegree = 1) ∧
      run.u1.natDegree = 1) ∧
    (∃ run : QMPSIRun 7 4 1, run.IsValid ∧
      (∀ j : Fin 4, (run.rA j).natDegree = 1 ∧ (run.rChain j).natDegree = 1) ∧
      run.u1.natDegree = 1) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · rcases qMpsi_deterministic_soundness_counterexample with ⟨run, hval, hdeg, hu1, _, _⟩
    exact ⟨run, hval, hdeg, hu1⟩
  · let sets : Fin 4 → Finset (ZMod 7) := ![{1}, {2}, {3}, {3}]
    let run : QMPSIRun 7 4 1 :=
      { sets := sets
        rA := fun _ => X - C 5
        rChain := fun _ => X - C 6
        u1 := X
        uShared := 0
        evalPts := evalPts4Mod7 }
    have hZ : ∀ z ∈ allZeros sets, z = 1 ∨ z = 2 ∨ z = 3 := by
      intro z hz
      rcases (mem_allZeros_iff sets z).mp hz with ⟨j, hj⟩
      fin_cases j <;> simp [sets] at hj <;> simp [hj]
    have hlin : ∀ (c : ZMod 7), c ≠ 1 → c ≠ 2 → c ≠ 3 →
        IsValidMask (allZeros sets) 1 (X - C c) := by
      intro c hc1 hc2 hc3
      rw [isValidMask_iff]
      refine ⟨by simp, X_sub_C_ne_zero c, fun z hz hev => ?_⟩
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hev
      rcases hZ z hz with rfl | rfl | rfl
      · exact hc1 hev.symm
      · exact hc2 hev.symm
      · exact hc3 hev.symm
    refine ⟨run, ⟨?_, ?_, ?_, by simp [run], by simp [run]⟩, ?_, by simp [run]⟩
    · intro j; fin_cases j <;> simp [run, sets]
    · intro j
      exact hlin 5 (zmod7_natCast_ne 5 1 (by omega) (by omega) (by omega))
        (zmod7_natCast_ne 5 2 (by omega) (by omega) (by omega))
        (zmod7_natCast_ne 5 3 (by omega) (by omega) (by omega))
    · intro j
      exact hlin 6 (zmod7_natCast_ne 6 1 (by omega) (by omega) (by omega))
        (zmod7_natCast_ne 6 2 (by omega) (by omega) (by omega))
        (zmod7_natCast_ne 6 3 (by omega) (by omega) (by omega))
    · intro j
      simp [run]

/-- **Attack 1 polynomial (`m ≥ 4`, interior victim `A_{k+1}` with `2 ≤ k < m - 1`)**: the
two-party coalition `{A_k, A_{k+2}}` (0-indexed `{k - 1, k + 1}`, excluding both `A_1` and `TP`)
interpolates the difference of their legitimate `qOLE` chain outputs `P_{k+2}^i - P_k^i`. -/
noncomputable def interiorAttackPoly {p m n : ℕ} [Fact p.Prime] (run : QMPSIRun p m n)
    (k : ℕ) (hk : k + 1 < m) : (ZMod p)[X] :=
  Lagrange.interpolate Finset.univ run.evalPts fun i =>
    run.chainVal i (k + 1) hk - run.chainVal i (k - 1) (by omega)

/-- **Refutation of Theorem 5 (`main.tex:330-337`) — Attack 1 (Interior two-party attack,
`m ≥ 4`)**: for ANY valid `qMPSI` run with `m ≥ 4` and ANY interior victim `A_{k+1}`
(`2 ≤ k`, `k + 1 < m`, so neither `A_k` nor `A_{k+2}` is `A_1` or `TP`), the polynomial
`D = interiorAttackPoly run k hk` computed solely from `A_k`'s and `A_{k+2}`'s legitimate protocol
views satisfies:
1. `D = P'_{A_{k+2}} * r_{k+1} + P'_{A_{k+1}} * r_k` (independent of `A_1`, `u_{A_1}`, and `u`).
2. For every `γ ∈ S_{A_{k+2}}`, `D(γ) = 0 ↔ γ ∈ S_{A_{k+1}}`.
Thus `{A_k, A_{k+2}}` deterministically recovers the exact pairwise intersection
`S_{A_{k+1}} ∩ S_{A_{k+2}}` with zero error, even when `⋂_j S_{A_j} = ∅`. -/
theorem theorem_5_refuted_interior_attack {p m n : ℕ} [Fact p.Prime]
    {run : QMPSIRun p m n} (hval : run.IsValid) {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < m) :
    interiorAttackPoly run k hk =
      run.maskedPoly ⟨k + 1, hk⟩ * run.rChain ⟨k, by omega⟩ +
        run.maskedPoly ⟨k, by omega⟩ * run.rChain ⟨k - 1, by omega⟩ ∧
    ∀ γ ∈ run.sets ⟨k + 1, hk⟩,
      (interiorAttackPoly run k hk).eval γ = 0 ↔ γ ∈ run.sets ⟨k, by omega⟩ := by
  have hdiff : run.chainPoly (k + 1) hk - run.chainPoly (k - 1) (by omega) =
      run.maskedPoly ⟨k + 1, hk⟩ * run.rChain ⟨k, by omega⟩ +
        run.maskedPoly ⟨k, by omega⟩ * run.rChain ⟨k - 1, by omega⟩ := by
    have hstep1 : run.chainPoly (k + 1) hk =
        run.maskedPoly ⟨k + 1, hk⟩ * run.rChain ⟨k, by omega⟩ + run.chainPoly k (by omega) :=
      run.chainPoly_succ k hk
    have hstep2 : run.chainPoly k (by omega) =
        run.maskedPoly ⟨k, by omega⟩ * run.rChain ⟨k - 1, by omega⟩ +
          run.chainPoly (k - 1) (by omega) := by
      cases k with
      | zero => omega
      | succ k' => exact run.chainPoly_succ k' (by omega)
    rw [hstep1, hstep2]
    ring
  have hdeg : (run.chainPoly (k + 1) hk - run.chainPoly (k - 1) (by omega)).natDegree ≤ 3 * n := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact run.natDegree_chainPoly_le hval (k + 1) hk
    · exact run.natDegree_chainPoly_le hval (k - 1) (by omega)
  have hpoly : interiorAttackPoly run k hk =
      run.maskedPoly ⟨k + 1, hk⟩ * run.rChain ⟨k, by omega⟩ +
        run.maskedPoly ⟨k, by omega⟩ * run.rChain ⟨k - 1, by omega⟩ := by
    rw [interiorAttackPoly, ← hdiff]
    have hfun : (fun i => run.chainVal i (k + 1) hk - run.chainVal i (k - 1) (by omega)) =
        fun i => (run.chainPoly (k + 1) hk - run.chainPoly (k - 1) (by omega)).eval
          (run.evalPts i) := by
      funext i
      rw [run.chainVal_eq_eval_chainPoly, run.chainVal_eq_eval_chainPoly, eval_sub]
    rw [hfun]
    exact interpolate_eq_of_natDegree_le run.evalPts _ hdeg
  refine ⟨hpoly, fun γ hγ => ?_⟩
  rw [hpoly, eval_add, eval_mul, eval_mul, QMPSIRun.maskedPoly_eq, QMPSIRun.maskedPoly_eq,
    eval_mul, eval_mul, (eval_setPoly_eq_zero_iff _ _).mpr hγ, zero_mul, zero_mul, zero_add]
  have hγZ : γ ∈ allZeros run.sets := (mem_allZeros_iff _ _).mpr ⟨⟨k + 1, hk⟩, hγ⟩
  have hrA : (run.rA ⟨k, by omega⟩).eval γ ≠ 0 := (hval.rA_valid ⟨k, by omega⟩).eval_ne_zero hγZ
  have hrC : (run.rChain ⟨k - 1, by omega⟩).eval γ ≠ 0 :=
    (hval.rChain_valid ⟨k - 1, by omega⟩).eval_ne_zero hγZ
  rw [mul_eq_zero, mul_eq_zero, eval_setPoly_eq_zero_iff]
  simp only [hrA, hrC, or_false]

/-- **Refutation of Theorem 5 (`main.tex:330-337`) — No simulator exists (`m = 4`, advantage `1`)**:
there exist two valid `qMPSI` runs `run₁, run₂` over `ZMod 7` with `m = 4, n = 1` (both satisfying
`IsValid`, exact degree-`1` masks in `𝒮`, exact degree-`1` `u_{A_1}`) such that:
- `run₁` and `run₂` have **identical coalition inputs** (`S_{A_2}, S_{A_4}`) and **identical `A_1`
  input** (`S_{A_1}`), and **identical ideal MPSI intersection** (`⋂_j S_{A_j} = ∅`);
- the deterministic coalition `{A_2, A_4}` attack `interiorAttackPoly · 2 _` evaluates to `0` at
  `3 ∈ S_{A_4}` in `run₁` and to a nonzero value in `run₂`.
Consequently, NO simulator taking only `(S_{A_2}, S_{A_4}, ⋂_j S_{A_j})` can match the coalition's
real view distribution (the coalition distinguishes `run₁` from `run₂` with advantage `1`). -/
theorem theorem_5_refuted_no_simulator_m4 :
    ∃ (run₁ run₂ : QMPSIRun 7 4 1),
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      run₁.IsValid ∧ run₂.IsValid ∧
      run₁.sets 0 = run₂.sets 0 ∧
      run₁.sets 1 = run₂.sets 1 ∧
      run₁.sets 3 = run₂.sets 3 ∧
      (∀ x, ¬∀ j : Fin 4, x ∈ run₁.sets j) ∧
      (∀ x, ¬∀ j : Fin 4, x ∈ run₂.sets j) ∧
      (interiorAttackPoly run₁ 2 (by omega)).eval 3 = 0 ∧
      (interiorAttackPoly run₂ 2 (by omega)).eval 3 ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let sets₁ : Fin 4 → Finset (ZMod 7) := ![{1}, {2}, {3}, {3}]
  let sets₂ : Fin 4 → Finset (ZMod 7) := ![{1}, {2}, {4}, {3}]
  let run₁ : QMPSIRun 7 4 1 :=
    { sets := sets₁
      rA := fun _ => X - C 5
      rChain := fun _ => X - C 6
      u1 := X
      uShared := 0
      evalPts := evalPts4Mod7 }
  let run₂ : QMPSIRun 7 4 1 :=
    { sets := sets₂
      rA := fun _ => X - C 5
      rChain := fun _ => X - C 6
      u1 := X
      uShared := 0
      evalPts := evalPts4Mod7 }
  have hmkValid : ∀ (sets : Fin 4 → Finset (ZMod 7)),
      (∀ j, (sets j).card = 1) →
      (∀ z ∈ allZeros sets, z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) →
      ({ sets := sets, rA := fun _ => X - C 5, rChain := fun _ => X - C 6,
          u1 := X, uShared := 0, evalPts := evalPts4Mod7 } : QMPSIRun 7 4 1).IsValid := by
    intro sets hcard hZ
    have hlin : ∀ (c : ℕ), c < 7 → c ≠ 1 → c ≠ 2 → c ≠ 3 → c ≠ 4 →
        IsValidMask (allZeros sets) 1 (X - C (c : ZMod 7)) := by
      intro c hc h1 h2 h3 h4
      rw [isValidMask_iff]
      refine ⟨le_of_eq (natDegree_X_sub_C _), X_sub_C_ne_zero _, fun z hz hev => ?_⟩
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hev
      rcases hZ z hz with rfl | rfl | rfl | rfl
      · exact zmod7_natCast_ne c 1 hc (by omega) h1 hev.symm
      · exact zmod7_natCast_ne c 2 hc (by omega) h2 hev.symm
      · exact zmod7_natCast_ne c 3 hc (by omega) h3 hev.symm
      · exact zmod7_natCast_ne c 4 hc (by omega) h4 hev.symm
    exact ⟨hcard,
      fun _ => hlin 5 (by omega) (by omega) (by omega) (by omega) (by omega),
      fun _ => hlin 6 (by omega) (by omega) (by omega) (by omega) (by omega),
      by simp, by simp⟩
  have hval₁ : run₁.IsValid := hmkValid sets₁
    (fun j => by fin_cases j <;> simp [sets₁])
    (fun z hz => by
      rcases (mem_allZeros_iff sets₁ z).mp hz with ⟨j, hj⟩
      fin_cases j <;> simp [sets₁] at hj <;> simp [hj])
  have hval₂ : run₂.IsValid := hmkValid sets₂
    (fun j => by fin_cases j <;> simp [sets₂])
    (fun z hz => by
      rcases (mem_allZeros_iff sets₂ z).mp hz with ⟨j, hj⟩
      fin_cases j <;> simp [sets₂] at hj <;> simp [hj])
  have hatk₁ := (theorem_5_refuted_interior_attack hval₁ (le_refl 2) (by omega)).2 3
    (by simp [run₁, sets₁])
  have hatk₂ := (theorem_5_refuted_interior_attack hval₂ (le_refl 2) (by omega)).2 3
    (by simp [run₂, sets₂])
  refine ⟨run₁, run₂, hval₁, hval₂, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h0 : x = 1 := by simpa [run₁, sets₁] using hx 0
    have h1 : x = 2 := by simpa [run₁, sets₁] using hx 1
    exact zmod7_natCast_ne 1 2 (by omega) (by omega) (by omega) (h0.symm.trans h1)
  · intro x hx
    have h0 : x = 1 := by simpa [run₂, sets₂] using hx 0
    have h1 : x = 2 := by simpa [run₂, sets₂] using hx 1
    exact zmod7_natCast_ne 1 2 (by omega) (by omega) (by omega) (h0.symm.trans h1)
  · exact hatk₁.mpr (by simp [run₁, sets₁])
  · intro hzero
    have hmem : (3 : ZMod 7) ∈ run₂.sets 2 := hatk₂.mp hzero
    have heq : (3 : ZMod 7) = 4 := by simpa [run₂, sets₂] using hmem
    exact zmod7_natCast_ne 3 4 (by omega) (by omega) (by omega) heq

/-- **Attack 2 polynomial (`m ≥ 3`, coalition `{A_2, …, A_m}` attacking `A_1`)**: subtracting
the coalition's own known terms `∑_{j=3}^m P'_{A_j} r_{j-1}` from `A_2`'s interpolated `P_∩`. -/
noncomputable def coalitionA1AttackPoly {p m n : ℕ} [Fact p.Prime] (run : QMPSIRun p m n)
    (hm : 2 ≤ m) : (ZMod p)[X] :=
  run.a2InterpolatedPoly (by omega) -
    ∑ j : Fin (m - 2),
      run.maskedPoly ⟨j.1 + 2, by omega⟩ * run.rChain ⟨j.1 + 1, by omega⟩

/-- **Refutation of Theorem 5 (`main.tex:330-337`) — Attack 2 (Coalition `{A_2, …, A_m}` against
`A_1`, valid for ALL `m ≥ 3`)**: keeping both `A_1` and `TP` non-collusive, the coalition
`{A_2, …, A_m}` computes `H = coalitionA1AttackPoly run hm`, which satisfies:
1. `H = P'_{A_1} + P'_{A_2} * r_1`.
2. For every `γ ∈ S_{A_2}`, `H(γ) = 0 ↔ γ ∈ S_{A_1}`.
Thus `{A_2, …, A_m}` deterministically recovers `S_{A_1} ∩ S_{A_2}` with zero error regardless of
`u_{A_1}` or `u`. -/
theorem theorem_5_refuted_a1_attack {p m n : ℕ} [Fact p.Prime]
    {run : QMPSIRun p m n} (hval : run.IsValid) (hm : 2 ≤ m) :
    coalitionA1AttackPoly run hm =
      run.maskedPoly ⟨0, by omega⟩ +
        run.maskedPoly ⟨1, by omega⟩ * run.rChain ⟨0, by omega⟩ ∧
    ∀ γ ∈ run.sets ⟨1, by omega⟩,
      (coalitionA1AttackPoly run hm).eval γ = 0 ↔ γ ∈ run.sets ⟨0, by omega⟩ := by
  have hsum_split : ∑ j : Fin (m - 1),
      run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩ =
      run.maskedPoly ⟨1, by omega⟩ * run.rChain ⟨0, by omega⟩ +
        ∑ j : Fin (m - 2),
          run.maskedPoly ⟨j.1 + 2, by omega⟩ * run.rChain ⟨j.1 + 1, by omega⟩ := by
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    let f : ℕ → (ZMod p)[X] := fun t =>
      if ht : t + 1 < m then run.maskedPoly ⟨t + 1, ht⟩ * run.rChain ⟨t, by omega⟩ else 0
    have hL : (∑ j : Fin (m - 1),
        run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩) =
        ∑ j : Fin ((m - 2) + 1), f j.1 := by
      refine Fintype.sum_equiv (finCongr hm1) _ _ fun j => ?_
      simp [f, show j.1 + 1 < m by omega]
    rw [hL, Fin.sum_univ_succ]
    have h0 : f (0 : Fin ((m - 2) + 1)).1 =
        run.maskedPoly ⟨1, by omega⟩ * run.rChain ⟨0, by omega⟩ := by
      simp [f, show 0 + 1 < m by omega]
    have hrest : (∑ j : Fin (m - 2), f j.succ.1) =
        ∑ j : Fin (m - 2), run.maskedPoly ⟨j.1 + 2, by omega⟩ * run.rChain ⟨j.1 + 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.1 + 1 + 1 < m := by omega
      simp only [Fin.val_succ, f, hj, ↓reduceDIte]
    rw [h0, hrest]
  have hH : coalitionA1AttackPoly run hm =
      run.maskedPoly ⟨0, by omega⟩ +
        run.maskedPoly ⟨1, by omega⟩ * run.rChain ⟨0, by omega⟩ := by
    rw [coalitionA1AttackPoly, run.a2InterpolatedPoly_eq_intersectionPoly hval (by omega),
      QMPSIRun.intersectionPoly_eq, hsum_split]
    ring
  refine ⟨hH, fun γ hγ => ?_⟩
  rw [hH, eval_add, eval_mul, QMPSIRun.maskedPoly_eq, QMPSIRun.maskedPoly_eq, eval_mul, eval_mul,
    (eval_setPoly_eq_zero_iff _ _).mpr hγ, zero_mul, zero_mul, add_zero]
  have hγZ : γ ∈ allZeros run.sets := (mem_allZeros_iff _ _).mpr ⟨⟨1, by omega⟩, hγ⟩
  have hrA : (run.rA ⟨0, by omega⟩).eval γ ≠ 0 := (hval.rA_valid ⟨0, by omega⟩).eval_ne_zero hγZ
  rw [mul_eq_zero, eval_setPoly_eq_zero_iff]
  simp only [hrA, or_false]

/-- **Refutation of Theorem 5 (`main.tex:330-337`) — No simulator exists already at `m = 3`**:
two valid `QMPSIRun 7 3 1` runs share identical coalition inputs `(S_{A_2}, S_{A_3}) = ({2}, {3})`
and identical ideal intersection `∅`, yet the coalition `{A_2, A_3}` (excluding `A_1` and `TP`)
deterministically distinguishes `2 ∈ S_{A_1}` (`run₁`) from `2 ∉ S_{A_1}` (`run₂`) with
advantage `1`. -/
theorem theorem_5_refuted_no_simulator_m3 :
    ∃ (run₁ run₂ : QMPSIRun 7 3 1),
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      run₁.IsValid ∧ run₂.IsValid ∧
      run₁.sets 1 = run₂.sets 1 ∧
      run₁.sets 2 = run₂.sets 2 ∧
      (∀ x, ¬∀ j : Fin 3, x ∈ run₁.sets j) ∧
      (∀ x, ¬∀ j : Fin 3, x ∈ run₂.sets j) ∧
      (coalitionA1AttackPoly run₁ (by omega)).eval 2 = 0 ∧
      (coalitionA1AttackPoly run₂ (by omega)).eval 2 ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let sets₁ : Fin 3 → Finset (ZMod 7) := ![{2}, {2}, {3}]
  let sets₂ : Fin 3 → Finset (ZMod 7) := ![{1}, {2}, {3}]
  let run₁ : QMPSIRun 7 3 1 :=
    { sets := sets₁
      rA := fun _ => X - C 5
      rChain := fun _ => X - C 6
      u1 := X
      uShared := 0
      evalPts := evalPts4Mod7 }
  let run₂ : QMPSIRun 7 3 1 :=
    { sets := sets₂
      rA := fun _ => X - C 5
      rChain := fun _ => X - C 6
      u1 := X
      uShared := 0
      evalPts := evalPts4Mod7 }
  have hmkValid : ∀ (sets : Fin 3 → Finset (ZMod 7)),
      (∀ j, (sets j).card = 1) →
      (∀ z ∈ allZeros sets, z = 1 ∨ z = 2 ∨ z = 3) →
      ({ sets := sets, rA := fun _ => X - C 5, rChain := fun _ => X - C 6,
          u1 := X, uShared := 0, evalPts := evalPts4Mod7 } : QMPSIRun 7 3 1).IsValid := by
    intro sets hcard hZ
    have hlin : ∀ (c : ℕ), c < 7 → c ≠ 1 → c ≠ 2 → c ≠ 3 →
        IsValidMask (allZeros sets) 1 (X - C (c : ZMod 7)) := by
      intro c hc h1 h2 h3
      rw [isValidMask_iff]
      refine ⟨le_of_eq (natDegree_X_sub_C _), X_sub_C_ne_zero _, fun z hz hev => ?_⟩
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hev
      rcases hZ z hz with rfl | rfl | rfl
      · exact zmod7_natCast_ne c 1 hc (by omega) h1 hev.symm
      · exact zmod7_natCast_ne c 2 hc (by omega) h2 hev.symm
      · exact zmod7_natCast_ne c 3 hc (by omega) h3 hev.symm
    exact ⟨hcard,
      fun _ => hlin 5 (by omega) (by omega) (by omega) (by omega),
      fun _ => hlin 6 (by omega) (by omega) (by omega) (by omega),
      by simp, by simp⟩
  have hval₁ : run₁.IsValid := hmkValid sets₁
    (fun j => by fin_cases j <;> simp [sets₁])
    (fun z hz => by
      rcases (mem_allZeros_iff sets₁ z).mp hz with ⟨j, hj⟩
      fin_cases j <;> simp [sets₁] at hj <;> simp [hj])
  have hval₂ : run₂.IsValid := hmkValid sets₂
    (fun j => by fin_cases j <;> simp [sets₂])
    (fun z hz => by
      rcases (mem_allZeros_iff sets₂ z).mp hz with ⟨j, hj⟩
      fin_cases j <;> simp [sets₂] at hj <;> simp [hj])
  have hatk₁ := (theorem_5_refuted_a1_attack hval₁ (by omega)).2 2 (by simp [run₁, sets₁])
  have hatk₂ := (theorem_5_refuted_a1_attack hval₂ (by omega)).2 2 (by simp [run₂, sets₂])
  refine ⟨run₁, run₂, hval₁, hval₂, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : x = 2 := by simpa [run₁, sets₁] using hx 1
    have h2 : x = 3 := by simpa [run₁, sets₁] using hx 2
    exact zmod7_natCast_ne 2 3 (by omega) (by omega) (by omega) (h1.symm.trans h2)
  · intro x hx
    have h1 : x = 2 := by simpa [run₂, sets₂] using hx 1
    have h2 : x = 3 := by simpa [run₂, sets₂] using hx 2
    exact zmod7_natCast_ne 2 3 (by omega) (by omega) (by omega) (h1.symm.trans h2)
  · exact hatk₁.mpr (by simp [run₁, sets₁])
  · intro hzero
    have hmem : (2 : ZMod 7) ∈ run₂.sets 0 := hatk₂.mp hzero
    have heq : (2 : ZMod 7) = 1 := by simpa [run₂, sets₂] using hmem
    exact zmod7_natCast_ne 2 1 (by omega) (by omega) (by omega) heq

/-- **Attack 3 quotient (`m ≥ 3`, coalition `{A_2, A_{m-1}}` — or `A_2` alone for `m = 3`! —
attacking `A_m`)**: polynomial Euclidean quotient of `P_∩ - P_{m-1}` divided by `r_{m-1}`. -/
noncomputable def lastPartyDivisionQuot {p m n : ℕ} [Fact p.Prime] (run : QMPSIRun p m n)
    (hm : 3 ≤ m) : (ZMod p)[X] :=
  let Pprev := Lagrange.interpolate Finset.univ run.evalPts fun i =>
    run.chainVal i (m - 2) (by omega)
  (run.a2InterpolatedPoly (by omega) - Pprev) / run.rChain ⟨m - 2, by omega⟩

/-- **Refutation of Theorem 5 (`main.tex:330-337`) — Attack 3 (Euclidean-division attack on `A_m`
for `m ≥ 3`; requires zero collusion when `m = 3`)**: because `main.tex:288` specifies
`deg u_{A_1} = n` while `deg r_{m-1} ≤ n`, whenever `r_{m-1}` has degree `n`, the coalition
`{A_2, A_{m-1}}` (just `A_2` alone when `m = 3`!) computes `q = lastPartyDivisionQuot run hm` and
obtains `q = P'_{A_m} - C(c)` for a single scalar `c : ZMod p`. Consequently:
1. `q` takes the exact same value on every element of `S_{A_m}` (`∀ x y ∈ S_{A_m}, q(x) = q(y)`).
2. Whenever `S_{A_m}` contains any known element `s₀` (e.g. from the MPSI output `⋂_j S_{A_j}`),
   `∀ γ ∈ allZeros run.sets, q(γ) = q(s₀) ↔ γ ∈ S_{A_m}` — deterministically revealing every
   member of `S_{A_m} ∩ (S_{A_2} ∪ ⋯ ∪ S_{A_{m-1}})`. -/
theorem theorem_5_refuted_last_party_division_attack {p m n : ℕ} [Fact p.Prime]
    {run : QMPSIRun p m n} (hval : run.IsValid) (hm : 3 ≤ m)
    (hdegR : (run.rChain ⟨m - 2, by omega⟩).natDegree = n) :
    let q := lastPartyDivisionQuot run hm
    (∃ c : ZMod p, q = run.maskedPoly ⟨m - 1, by omega⟩ - C c) ∧
    (∀ x ∈ run.sets ⟨m - 1, by omega⟩, ∀ y ∈ run.sets ⟨m - 1, by omega⟩, q.eval x = q.eval y) ∧
    (∀ s₀ ∈ run.sets ⟨m - 1, by omega⟩, ∀ γ ∈ allZeros run.sets,
      q.eval γ = q.eval s₀ ↔ γ ∈ run.sets ⟨m - 1, by omega⟩) := by
  intro q
  let r := run.rChain ⟨m - 2, by omega⟩
  have hr_ne : r ≠ 0 := (hval.rChain_valid ⟨m - 2, by omega⟩).ne_zero
  have hPprev : Lagrange.interpolate Finset.univ run.evalPts
      (fun i => run.chainVal i (m - 2) (by omega)) = run.chainPoly (m - 2) (by omega) := by
    have hfun : (fun i => run.chainVal i (m - 2) (by omega)) =
        fun i => (run.chainPoly (m - 2) (by omega)).eval (run.evalPts i) :=
      funext fun i => run.chainVal_eq_eval_chainPoly i (m - 2) (by omega)
    rw [hfun]
    exact interpolate_eq_of_natDegree_le run.evalPts _
      (run.natDegree_chainPoly_le hval (m - 2) (by omega))
  have hdiff : run.a2InterpolatedPoly (by omega) -
      Lagrange.interpolate Finset.univ run.evalPts (fun i => run.chainVal i (m - 2) (by omega)) =
      run.maskedPoly ⟨m - 1, by omega⟩ * r - run.u1 := by
    rw [run.a2InterpolatedPoly_eq_intersectionPoly hval (by omega), hPprev]
    have hlast : run.chainPoly (m - 1) (by omega) =
        run.maskedPoly ⟨m - 1, by omega⟩ * r + run.chainPoly (m - 2) (by omega) := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      have hcast : ∀ (a b : ℕ) (ha : a < m) (hb : b < m) (h : a = b),
          run.chainPoly a ha = run.chainPoly b hb := by
        rintro a _ ha _ rfl; rfl
      rw [hcast (m - 1) ((m - 2) + 1) (by omega) (by omega) hm1, run.chainPoly_succ]
      have hidx : (⟨(m - 2) + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hm1.symm
      rw [hidx]
    have hlast2 := run.chainPoly_last_eq (by omega)
    linear_combination hlast2.symm + hlast
  -- Write `u1 = C c * r + rem` with `rem.degree < r.degree`
  let c : ZMod p := run.u1.coeff n / r.leadingCoeff
  let rem : (ZMod p)[X] := run.u1 - C c * r
  have hrem_deg : rem.degree < r.degree := by
    by_cases hrem0 : rem = 0
    · rw [hrem0, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hr_ne)
    · rw [degree_eq_natDegree hrem0, degree_eq_natDegree hr_ne]
      exact_mod_cast (show rem.natDegree < r.natDegree by
        rw [hdegR]
        have hle : rem.natDegree ≤ n := by
          refine le_trans (natDegree_sub_le _ _) (max_le hval.u1_deg ?_)
          exact le_trans (natDegree_C_mul_le c r) (le_of_eq hdegR)
        have hcn : rem.coeff n = 0 := by
          simp only [rem, coeff_sub, coeff_C_mul, c]
          have hrc : r.coeff n = r.leadingCoeff := by
            rw [← hdegR]; rfl
          rw [hrc, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hr_ne), sub_self]
        by_contra hge
        have heq : rem.natDegree = n := by omega
        exact leadingCoeff_ne_zero.mpr hrem0 (by rw [Polynomial.leadingCoeff, heq]; exact hcn))
  have hq_eq : q = run.maskedPoly ⟨m - 1, by omega⟩ - C c := by
    let W := run.a2InterpolatedPoly (by omega) -
      Lagrange.interpolate Finset.univ run.evalPts (fun i => run.chainVal i (m - 2) (by omega))
    let q₀ := run.maskedPoly ⟨m - 1, by omega⟩ - C c
    have hW : W = r * q₀ + (-rem) := by
      dsimp only [W, q₀]
      rw [hdiff]
      dsimp only [rem]
      ring
    have hdivmod : r * (W / r) + W % r = W := EuclideanDomain.div_add_mod W r
    have hsub : r * (W / r - q₀) = (-rem) - W % r := by
      linear_combination hdivmod + hW
    by_contra hne
    have hdne : W / r - q₀ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lhs : r.degree ≤ (r * (W / r - q₀)).degree := by
      rw [degree_mul, degree_eq_natDegree hr_ne, degree_eq_natDegree hdne]
      exact_mod_cast Nat.le_add_right r.natDegree (W / r - q₀).natDegree
    have hdeg_rhs : ((-rem) - W % r).degree < r.degree := by
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · rw [degree_neg]; exact hrem_deg
      · exact Polynomial.degree_mod_lt W hr_ne
    rw [hsub] at hdeg_lhs
    exact not_lt_of_ge hdeg_lhs hdeg_rhs
  refine ⟨⟨c, hq_eq⟩, ?_, ?_⟩
  · intro x hx y hy
    rw [hq_eq, eval_sub, eval_sub, eval_C, eval_C, QMPSIRun.maskedPoly_eq, eval_mul, eval_mul,
      (eval_setPoly_eq_zero_iff _ _).mpr hx, (eval_setPoly_eq_zero_iff _ _).mpr hy,
      zero_mul, zero_mul]
  · intro s₀ hs₀ γ hγZ
    rw [hq_eq, eval_sub, eval_sub, eval_C, eval_C, QMPSIRun.maskedPoly_eq, eval_mul, eval_mul,
      (eval_setPoly_eq_zero_iff _ _).mpr hs₀, zero_mul, sub_left_inj]
    have hrA : (run.rA ⟨m - 1, by omega⟩).eval γ ≠ 0 :=
      (hval.rA_valid ⟨m - 1, by omega⟩).eval_ne_zero hγZ
    rw [mul_eq_zero, eval_setPoly_eq_zero_iff]
    simp only [hrA, or_false]

end Theorem5Refuted

/-! ### Theorem 6: Privacy Against `TP` (`main.tex:338-343`) -/

section Theorem6

/-- Joint distribution of the Step-4 message vector `R` (`A_m → A_1`) and Step-5 message vector
`R' = R - u_{A_1}` (`A_1 → A_2`) intercepted by `TP` (`main.tex:342`), when the shared mask `u` is
drawn uniformly over polynomials of degree at most `3n`. -/
noncomputable def qMpsiTPInterceptDist {p m n : ℕ} [Fact p.Prime] (run : QMPSIRun p m n)
    (hm : 0 < m) : PMF ((Fin (3 * n + 1) → ZMod p) × (Fin (3 * n + 1) → ZMod p)) :=
  (PMF.uniformOfFintype (Fin (3 * n + 1) → ZMod p)).map fun c =>
    (({ run with uShared := polyOfCoeffs c }).step4Msg hm,
     ({ run with uShared := polyOfCoeffs c }).step5Msg hm)

/-- Fact noted in our formalization audit: if `TP` intercepts both `R` (`A_m → A_1`) and `R'`
(`A_1 → A_2`), their difference reveals `u_{A_1}(α_i)` directly; nevertheless, `u` alone still
perfectly masks `P_∩` (`theorem_6_qMpsi_tp_privacy`). -/
theorem qMpsi_tp_intercept_diff_eq_u1 {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (i : Fin (3 * n + 1)) :
    run.step4Msg hm i - run.step5Msg hm i = run.u1.eval (run.evalPts i) := by
  rw [QMPSIRun.step5Msg_eq, sub_sub_cancel]

/-- **Theorem 6 (`main.tex:338-343`): `TP` cannot get any information about the private set of any
party**.
When the shared mask `u` is uniformly random of degree at most `3n`:
1. Even if `TP` intercepts both `R` (`A_m → A_1`) and `R'` (`A_1 → A_2`), the joint distribution
   `qMpsiTPInterceptDist` equals `(uniform (Fin (3n + 1) → ZMod p)).map (fun y => (y + u1(α), y))`,
   depending ONLY on `u_{A_1}` and `evalPts` — completely independent of every party's private set
   `S_{A_j}` and masks `(r_{A_j}, r_j)`.
2. For any two runs `run₁, run₂` with matching `(u1, evalPts)` and arbitrary private sets
   `S_{A_1}, …, S_{A_m}`, `TP`'s intercepted distributions are identical (and `TP`'s views in all
   `(m - 1)(3n + 1)` `qOLE` instances reveal nothing by `theorem_3_qole_tp_privacy`). -/
theorem theorem_6_qMpsi_tp_privacy {p m n : ℕ} [Fact p.Prime]
    (run₁ run₂ : QMPSIRun p m n) (hm : 0 < m)
    (hu1 : run₁.u1 = run₂.u1) (heval : run₁.evalPts = run₂.evalPts) :
    qMpsiTPInterceptDist run₁ hm =
      (PMF.uniformOfFintype (Fin (3 * n + 1) → ZMod p)).map
        (fun y => (fun i => y i + run₁.u1.eval (run₁.evalPts i), y)) ∧
      qMpsiTPInterceptDist run₁ hm = qMpsiTPInterceptDist run₂ hm := by
  have hsim : ∀ run : QMPSIRun p m n,
      qMpsiTPInterceptDist run hm =
        (PMF.uniformOfFintype (Fin (3 * n + 1) → ZMod p)).map
          (fun y => (fun i => y i + run.u1.eval (run.evalPts i), y)) := by
    intro run
    let base : Fin (3 * n + 1) → ZMod p :=
      fun i => (run.intersectionPoly hm).eval (run.evalPts i)
    let e := shiftedEvalEquiv run.evalPts base
    have heq : (fun c =>
        (({ run with uShared := polyOfCoeffs c }).step4Msg hm,
         ({ run with uShared := polyOfCoeffs c }).step5Msg hm)) =
        fun c => (fun i => e c i + run.u1.eval (run.evalPts i), e c) := by
      funext c
      have h5 : ({ run with uShared := polyOfCoeffs c }).step5Msg hm = e c := by
        funext i
        have hstep5 : ({ run with uShared := polyOfCoeffs c }).step5Msg hm i =
            (run.intersectionPoly hm).eval (run.evalPts i) +
              (polyOfCoeffs c).eval (run.evalPts i) := by
          have ha2 := ({ run with uShared := polyOfCoeffs c }).a2InterpVals_eq_eval hm i
          have hP := run.intersectionPoly_with_uShared (polyOfCoeffs c) hm
          rw [QMPSIRun.a2InterpVals_eq, hP] at ha2
          exact eq_add_of_sub_eq ha2
        exact hstep5
      have h4 : ({ run with uShared := polyOfCoeffs c }).step4Msg hm =
          fun i => e c i + run.u1.eval (run.evalPts i) := by
        funext i
        have hd := qMpsi_tp_intercept_diff_eq_u1 { run with uShared := polyOfCoeffs c } hm i
        have h5i := congrFun h5 i
        linear_combination hd + h5i
      exact Prod.ext h4 h5
    rw [qMpsiTPInterceptDist, heq, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    exact Probability.PMF.uniformOfFintype_bind_bijective (f := e) e.bijective fun c => rfl
  refine ⟨hsim run₁, ?_⟩
  rw [hsim run₁, hsim run₂, hu1, heval]

end Theorem6

end Papers.arxiv_2312_16318
