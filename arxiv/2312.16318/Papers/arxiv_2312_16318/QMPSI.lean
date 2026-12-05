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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2312_16318.QOLE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Multiparty Private Set Intersection (`qMPSI`)

This module formalizes Section 4 (`main.tex:282-320, 345-362`) of *Quantum Secure Protocols for
Multiparty Computations* (`arXiv:2312.16318`):

- **Polynomial set encoding (`qMPSI.PrepStage`, `main.tex:287-288`)**: monic degree-`n` set
  polynomials `P_{A_j}(x) = ∏_{γ ∈ S_{A_j}} (x - γ)`, the union of zeros `Z = ⋃_j S_{A_j}`,
  and the non-vanishing mask class `𝒮` of nonzero polynomials of degree at most `n` with no roots
  in `Z`.
- **Iterative `qOLE`-based protocol execution (`qMPSI.Intersection`, `main.tex:290-301`)**:
  `(m - 1)(3n + 1)` calls to `qOLE` accumulating `P_j(α_i)`, followed by `u` / `u_{A_1}` masking,
  unmasking, Lagrange interpolation of `P_∩` at `3n + 1` distinct points, and root testing on
  `S_{A_2}`.
- **Correctness analysis (Section 4.1, `main.tex:303-320`)**:
  - Exact Lagrange recovery `a2InterpolatedPoly = P_∩` and **completeness** for all `m ≥ 2`
    (`qMpsi_completeness`).
  - Exact **deterministic soundness** in the 2-party case `m = 2` (`qMpsi_soundness_two_party`).
  - **Counterexample** refuting the literal deterministic soundness claim (`main.tex:316-319`) for
    `m ≥ 3` under all standing hypotheses (`qMpsi_deterministic_soundness_counterexample`, with
    prime `p = 7 ≥ 3n + 1`, `m = 3`, `n = 1`, exact degree-`1` masks in `𝒮`).
  - **Sharp probabilistic soundness repair** for `m ≥ 3` (`qMpsi_false_positive_prob_le_pointwise`,
    `qMpsi_false_positive_prob_le_union`): sampling a non-containing party's mask `r_{A_k}`
    uniformly from `𝒮` yields false-positive probability at most `1 / (p - 1)` per candidate and
    at most `n / (p - 1)` overall, via the free `(ZMod p)ˣ` scaling action on `𝒮`.
- **Efficiency analysis (Section 4.3, `main.tex:345-347`)**: exact `qOLE` call count
  `(m - 1)(3n + 1)` and payload qubit cost `7 (m - 1)(3n + 1) k = O(m n log₂ p)`.

## Main definitions

- `Papers.arxiv_2312_16318.setPoly`, `allZeros`, `IsValidMask`, `polyOfCoeffs`,
  `validMaskFinset`: polynomial set encoding and bounded-degree mask spaces.
- `Papers.arxiv_2312_16318.QMPSIRun`, `QMPSIRun.IsValid`, `chainVal`, `chainPoly`,
  `intersectionPoly`, `a2InterpolatedPoly`, `qMpsiOutput`: full `qMPSI` execution.

## Main results

- `Papers.arxiv_2312_16318.a2InterpolatedPoly_eq_intersectionPoly`, `qMpsi_completeness`:
  Lagrange recovery and completeness for all `m ≥ 2`.
- `Papers.arxiv_2312_16318.qMpsi_soundness_two_party`: exact soundness for `m = 2`.
- `Papers.arxiv_2312_16318.qMpsi_deterministic_soundness_counterexample`: refutation of the
  literal deterministic converse (`main.tex:316-319`) for `m ≥ 3`.
- `Papers.arxiv_2312_16318.qMpsi_false_positive_prob_le_pointwise`,
  `qMpsi_false_positive_prob_le_union`: sharp `1 / (p - 1)` and `n / (p - 1)` false-positive
  bounds under uniform sampling from `𝒮`.
-/

public section

namespace Papers.arxiv_2312_16318

open Polynomial Finset

/-! ### Polynomial Set Encoding and Bounded-Degree Mask Space `𝒮` -/

section PolynomialEncoding

/-- Monic set polynomial `P_S(x) = ∏_{γ ∈ S} (x - γ)` encoding a finite set `S` (`main.tex:287`). -/
noncomputable def setPoly {R : Type*} [CommRing R] (S : Finset R) : R[X] :=
  ∏ γ ∈ S, (X - C γ)

/-- Evaluating `setPoly S` at `x` gives `∏_{γ ∈ S} (x - γ)`. -/
theorem eval_setPoly {R : Type*} [CommRing R] (S : Finset R) (x : R) :
    (setPoly S).eval x = ∏ γ ∈ S, (x - γ) := by
  rw [setPoly, eval_prod]
  refine Finset.prod_congr rfl fun γ _ => ?_
  simp only [eval_sub, eval_X, eval_C]

/-- Over an integral domain, `P_S(x) = 0` if and only if `x ∈ S`. -/
theorem eval_setPoly_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] (S : Finset R) (x : R) :
    (setPoly S).eval x = 0 ↔ x ∈ S := by
  rw [eval_setPoly, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨γ, hγ, hsub⟩
    rwa [sub_eq_zero.mp hsub]
  · intro hx
    exact ⟨x, hx, sub_self x⟩

/-- `setPoly S` is monic. -/
theorem monic_setPoly {R : Type*} [CommRing R] (S : Finset R) : (setPoly S).Monic :=
  monic_prod_of_monic S _ fun γ _ => monic_X_sub_C γ

/-- The degree of `setPoly S` equals `S.card` over any nontrivial commutative ring. -/
theorem natDegree_setPoly {R : Type*} [CommRing R] [Nontrivial R] (S : Finset R) :
    (setPoly S).natDegree = S.card := by
  rw [setPoly, natDegree_prod_of_monic _ _ (fun γ _ => monic_X_sub_C γ)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

/-- The set `Z = ⋃_{j : Fin m} S_{A_j}` of all zeros of the parties' set polynomials
(`main.tex:287`). -/
def allZeros {p m : ℕ} (sets : Fin m → Finset (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.biUnion sets

/-- Membership characterization for `allZeros`. -/
theorem mem_allZeros_iff {p m : ℕ} (sets : Fin m → Finset (ZMod p)) (x : ZMod p) :
    x ∈ allZeros sets ↔ ∃ j : Fin m, x ∈ sets j := by
  simp only [allZeros, Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- Membership in the non-vanishing mask class `𝒮` of degree at most `n` (`main.tex:287-288`):
a nonzero polynomial `r` of degree `≤ n` having no roots in `Z`. -/
def IsValidMask {p : ℕ} (Z : Finset (ZMod p)) (n : ℕ) (r : (ZMod p)[X]) : Prop :=
  r.natDegree ≤ n ∧ r ≠ 0 ∧ ∀ z ∈ Z, r.eval z ≠ 0

/-- Expansion characterization of `IsValidMask`. -/
theorem isValidMask_iff {p : ℕ} {Z : Finset (ZMod p)} {n : ℕ} {r : (ZMod p)[X]} :
    IsValidMask Z n r ↔ r.natDegree ≤ n ∧ r ≠ 0 ∧ ∀ z ∈ Z, r.eval z ≠ 0 :=
  Iff.rfl

/-- A valid mask has degree at most `n`. -/
theorem IsValidMask.natDegree_le {p : ℕ} {Z : Finset (ZMod p)} {n : ℕ} {r : (ZMod p)[X]}
    (h : IsValidMask Z n r) : r.natDegree ≤ n :=
  h.1

/-- A valid mask is nonzero. -/
theorem IsValidMask.ne_zero {p : ℕ} {Z : Finset (ZMod p)} {n : ℕ} {r : (ZMod p)[X]}
    (h : IsValidMask Z n r) : r ≠ 0 :=
  h.2.1

/-- A valid mask does not vanish on `Z`. -/
theorem IsValidMask.eval_ne_zero {p : ℕ} {Z : Finset (ZMod p)} {n : ℕ} {r : (ZMod p)[X]}
    (h : IsValidMask Z n r) {z : ZMod p} (hz : z ∈ Z) : r.eval z ≠ 0 :=
  h.2.2 z hz

/-- Construct a polynomial of degree at most `d` from its coefficient vector
`c : Fin (d + 1) → R`. -/
noncomputable def polyOfCoeffs {R : Type*} [Semiring R] {d : ℕ} (c : Fin (d + 1) → R) : R[X] :=
  ∑ i : Fin (d + 1), C (c i) * X ^ (i : ℕ)

/-- Coefficient `k` of `polyOfCoeffs c`. -/
theorem coeff_polyOfCoeffs {R : Type*} [Semiring R] {d : ℕ} (c : Fin (d + 1) → R) (k : ℕ) :
    (polyOfCoeffs c).coeff k = if hk : k < d + 1 then c ⟨k, hk⟩ else 0 := by
  rw [polyOfCoeffs, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : k ≠ (i : ℕ) := fun h => hk (h ▸ i.isLt)
    simp [hne]

/-- `polyOfCoeffs c` has degree at most `d`. -/
theorem natDegree_polyOfCoeffs_le {R : Type*} [Semiring R] {d : ℕ} (c : Fin (d + 1) → R) :
    (polyOfCoeffs c).natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_polyOfCoeffs]
  split_ifs with hlt
  · omega
  · rfl

/-- Recover the coefficient vector of any polynomial `f` of degree at most `d`. -/
def coeffsOfPoly {R : Type*} [Semiring R] (d : ℕ) (f : R[X]) : Fin (d + 1) → R :=
  fun i => f.coeff i.1

/-- `coeffsOfPoly d (polyOfCoeffs c) = c`. -/
theorem coeffsOfPoly_polyOfCoeffs {R : Type*} [Semiring R] {d : ℕ} (c : Fin (d + 1) → R) :
    coeffsOfPoly d (polyOfCoeffs c) = c := by
  funext i
  simp only [coeffsOfPoly, coeff_polyOfCoeffs, i.isLt, ↓reduceDIte, Fin.eta]

/-- `polyOfCoeffs (coeffsOfPoly d f) = f` whenever `f.natDegree ≤ d`. -/
theorem polyOfCoeffs_coeffsOfPoly {R : Type*} [Semiring R] {d : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ d) :
    polyOfCoeffs (coeffsOfPoly d f) = f := by
  ext k
  rw [coeff_polyOfCoeffs]
  split_ifs with hk
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- `polyOfCoeffs` is injective. -/
theorem polyOfCoeffs_injective {R : Type*} [Semiring R] {d : ℕ} :
    Function.Injective (polyOfCoeffs (R := R) (d := d)) :=
  Function.LeftInverse.injective coeffsOfPoly_polyOfCoeffs

/-- Scaling coefficients scales `polyOfCoeffs`. -/
theorem polyOfCoeffs_smul {R : Type*} [CommRing R] {d : ℕ} (a : R) (c : Fin (d + 1) → R) :
    polyOfCoeffs (fun i => a * c i) = C a * polyOfCoeffs c := by
  simp only [polyOfCoeffs, Finset.mul_sum, map_mul, mul_assoc]

/-- Adding coefficient vectors adds `polyOfCoeffs`. -/
theorem polyOfCoeffs_add {R : Type*} [Semiring R] {d : ℕ} (c₁ c₂ : Fin (d + 1) → R) :
    polyOfCoeffs (c₁ + c₂) = polyOfCoeffs c₁ + polyOfCoeffs c₂ := by
  simp only [polyOfCoeffs, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- The finite set of coefficient vectors of all valid masks in `𝒮` of degree at most `n`. -/
noncomputable def validMaskFinset (p : ℕ) [NeZero p] (Z : Finset (ZMod p)) (n : ℕ) :
    Finset (Fin (n + 1) → ZMod p) := by
  classical
  exact Finset.univ.filter fun c => IsValidMask Z n (polyOfCoeffs c)

/-- Membership in `validMaskFinset` is equivalent to `IsValidMask Z n (polyOfCoeffs c)`. -/
theorem mem_validMaskFinset_iff {p : ℕ} [NeZero p] {Z : Finset (ZMod p)} {n : ℕ}
    (c : Fin (n + 1) → ZMod p) :
    c ∈ validMaskFinset p Z n ↔ IsValidMask Z n (polyOfCoeffs c) := by
  classical
  simp [validMaskFinset]

/-- Every prime field has a nonempty `validMaskFinset` (the constant polynomial `1` is always in
`𝒮`). -/
theorem validMaskFinset_nonempty {p : ℕ} [Fact p.Prime] (Z : Finset (ZMod p)) (n : ℕ) :
    (validMaskFinset p Z n).Nonempty := by
  refine ⟨fun i => if i.1 = 0 then 1 else 0, (mem_validMaskFinset_iff _).mpr ?_⟩
  have h1 : polyOfCoeffs (fun i : Fin (n + 1) => if i.1 = 0 then (1 : ZMod p) else 0) = 1 := by
    ext k
    rw [coeff_polyOfCoeffs, coeff_one]
    split_ifs with hk1 hk2 hk3
    · simp
    · simp
    · omega
    · rfl
  rw [h1]
  refine ⟨by simp, one_ne_zero, fun z _ => by simp⟩

end PolynomialEncoding

/-! ### `qMPSI` Protocol Execution (`main.tex:286-302`) -/

section ProtocolExecution

/-- Inputs and randomness for an execution of `qMPSI` (`main.tex:287-301`) with `m` parties over
`ZMod p`, private set size `n`, and `3n + 1` distinct public evaluation points. -/
@[ext]
structure QMPSIRun (p m n : ℕ) where
  /-- Private sets `S_{A_1}, …, S_{A_m} ⊆ ZMod p` (`0`-indexed: `A_1` is `0`, `A_2` is `1`, …). -/
  sets : Fin m → Finset (ZMod p)
  /-- Private masking polynomials `r_{A_j} ∈ 𝒮` of degree `≤ n`. -/
  rA : Fin m → (ZMod p)[X]
  /-- Chain masking polynomials `r_j ∈ 𝒮` of degree `≤ n`. -/
  rChain : Fin m → (ZMod p)[X]
  /-- Initiator `A_1`'s additive mask polynomial `u_{A_1}` of degree `≤ n`. -/
  u1 : (ZMod p)[X]
  /-- Common mask polynomial `u` shared by `A_2, …, A_m` (degree `≤ 3n`). -/
  uShared : (ZMod p)[X]
  /-- Publicly chosen `3n + 1` distinct evaluation points `α_1, …, α_{3n+1} ∈ ZMod p`. -/
  evalPts : Fin (3 * n + 1) ↪ ZMod p

/-- Standing validity conditions of `qMPSI.PrepStage` (`main.tex:287-288`). -/
structure QMPSIRun.IsValid {p m n : ℕ} (run : QMPSIRun p m n) : Prop where
  /-- Each private set has cardinality `n`. -/
  sets_card : ∀ j : Fin m, (run.sets j).card = n
  /-- Each private mask `r_{A_j}` lies in `𝒮` and has degree `≤ n`. -/
  rA_valid : ∀ j : Fin m, IsValidMask (allZeros run.sets) n (run.rA j)
  /-- Each chain mask `r_j` lies in `𝒮` and has degree `≤ n`. -/
  rChain_valid : ∀ j : Fin m, IsValidMask (allZeros run.sets) n (run.rChain j)
  /-- `A_1`'s mask polynomial `u_{A_1}` has degree at most `n`. -/
  u1_deg : run.u1.natDegree ≤ n
  /-- Shared mask polynomial `u` has degree at most `3n`. -/
  uShared_deg : run.uShared.natDegree ≤ 3 * n

/-- Masked set polynomial `P'_{A_j} = P_{A_j} * r_{A_j}` (`main.tex:288`). -/
noncomputable def QMPSIRun.maskedPoly {p m n : ℕ} (run : QMPSIRun p m n) (j : Fin m) :
    (ZMod p)[X] :=
  setPoly (run.sets j) * run.rA j

/-- Defining formula for `QMPSIRun.maskedPoly`. -/
theorem QMPSIRun.maskedPoly_eq {p m n : ℕ} (run : QMPSIRun p m n) (j : Fin m) :
    run.maskedPoly j = setPoly (run.sets j) * run.rA j := by
  rfl

/-- Initiator polynomial `P_1 = P'_{A_1} + u_{A_1}` (`main.tex:288`). -/
noncomputable def QMPSIRun.party1Poly {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m) :
    (ZMod p)[X] :=
  run.maskedPoly ⟨0, hm⟩ + run.u1

/-- Cumulative value `P_{k+1}^i` obtained by party `A_{k+1}` at evaluation point `α_i` via the
iterative `qOLE` chain (`main.tex:292-296`):
- `k = 0`: `P_1^i = P_1(α_i)`.
- `k + 1`: `P_{k+2}^i = qOLE((r_{k+1}(α_i), P_{k+1}^i), P'_{A_{k+2}}(α_i))`. -/
noncomputable def QMPSIRun.chainVal {p m n : ℕ} (run : QMPSIRun p m n) (i : Fin (3 * n + 1)) :
    (k : ℕ) → k < m → ZMod p
  | 0, hk => (run.party1Poly hk).eval (run.evalPts i)
  | k + 1, hk =>
      LinearFun.eval
        ⟨(run.rChain ⟨k, Nat.lt_of_succ_lt hk⟩).eval (run.evalPts i),
          run.chainVal i k (Nat.lt_of_succ_lt hk)⟩
        ((run.maskedPoly ⟨k + 1, hk⟩).eval (run.evalPts i))

/-- Changing the shared mask `uShared` does not affect any `qOLE` chain value `chainVal`. -/
theorem QMPSIRun.chainVal_with_uShared {p m n : ℕ} (run : QMPSIRun p m n) (u : (ZMod p)[X])
    (i : Fin (3 * n + 1)) :
    ∀ (k : ℕ) (hk : k < m), ({ run with uShared := u }).chainVal i k hk = run.chainVal i k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [chainVal, run.chainVal_with_uShared u i k (Nat.lt_of_succ_lt hk)]
      rfl

/-- Cumulative polynomial `P_{k+1}(x) = P'_{A_1}(x) + u_{A_1}(x) + ∑_{j=1}^k P'_{A_{j+1}} r_j`. -/
noncomputable def QMPSIRun.chainPoly {p m n : ℕ} (run : QMPSIRun p m n) :
    (k : ℕ) → k < m → (ZMod p)[X]
  | 0, hk => run.party1Poly hk
  | k + 1, hk =>
      run.maskedPoly ⟨k + 1, hk⟩ * run.rChain ⟨k, Nat.lt_of_succ_lt hk⟩ +
        run.chainPoly k (Nat.lt_of_succ_lt hk)

/-- One-step recurrence for `QMPSIRun.chainPoly`. -/
theorem QMPSIRun.chainPoly_succ {p m n : ℕ} (run : QMPSIRun p m n) (k : ℕ) (hk : k + 1 < m) :
    run.chainPoly (k + 1) hk =
      run.maskedPoly ⟨k + 1, hk⟩ * run.rChain ⟨k, Nat.lt_of_succ_lt hk⟩ +
        run.chainPoly k (Nat.lt_of_succ_lt hk) := by
  rfl

/-- Each iterative `qOLE` output `P_{k+1}^i` equals the evaluation `(chainPoly k)(α_i)`. -/
theorem QMPSIRun.chainVal_eq_eval_chainPoly {p m n : ℕ} (run : QMPSIRun p m n)
    (i : Fin (3 * n + 1)) :
    ∀ (k : ℕ) (hk : k < m), run.chainVal i k hk = (run.chainPoly k hk).eval (run.evalPts i)
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [chainVal, chainPoly, LinearFun.eval_mk, eval_add, eval_mul]
      rw [run.chainVal_eq_eval_chainPoly i k (Nat.lt_of_succ_lt hk), mul_comm]

/-- Explicit closed form of `chainPoly k` as `P_1 + ∑_{j : Fin k} P'_{A_{j+1}} * r_j`. -/
theorem QMPSIRun.chainPoly_eq_sum {p m n : ℕ} (run : QMPSIRun p m n) :
    ∀ (k : ℕ) (hk : k < m),
      run.chainPoly k hk =
        run.party1Poly (Nat.lt_of_le_of_lt (Nat.zero_le k) hk) +
          ∑ j : Fin k, run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩
  | 0, hk => by
      simp [chainPoly]
  | k + 1, hk => by
      rw [chainPoly, run.chainPoly_eq_sum k (Nat.lt_of_succ_lt hk), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

/-- The target intersection polynomial
`P_∩(x) = P_{A_1} r_{A_1} + ∑_{j=2}^m P_{A_j} r_{A_j} r_{j-1}` (`main.tex:306-308`). -/
noncomputable def QMPSIRun.intersectionPoly {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m) :
    (ZMod p)[X] :=
  run.maskedPoly ⟨0, hm⟩ +
    ∑ j : Fin (m - 1),
      run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩

/-- Defining formula for `QMPSIRun.intersectionPoly`. -/
theorem QMPSIRun.intersectionPoly_eq {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m) :
    run.intersectionPoly hm =
      run.maskedPoly ⟨0, hm⟩ +
        ∑ j : Fin (m - 1),
          run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩ := by
  rfl

/-- Changing `uShared` does not affect `intersectionPoly`. -/
theorem QMPSIRun.intersectionPoly_with_uShared {p m n : ℕ} (run : QMPSIRun p m n)
    (u : (ZMod p)[X]) (hm : 0 < m) :
    ({ run with uShared := u }).intersectionPoly hm = run.intersectionPoly hm := by
  rfl

/-- The final chain polynomial `P_m` equals `P_∩ + u_{A_1}`. -/
theorem QMPSIRun.chainPoly_last_eq {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m) :
    run.chainPoly (m - 1) (by omega) = run.intersectionPoly hm + run.u1 := by
  rw [run.chainPoly_eq_sum (m - 1) (by omega), intersectionPoly, party1Poly]
  ring

/-- Step 4 message `R^i = P_m^i + u(α_i)` sent from `A_m` to `A_1` (`main.tex:298`). -/
noncomputable def QMPSIRun.step4Msg {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (i : Fin (3 * n + 1)) : ZMod p :=
  run.chainVal i (m - 1) (by omega) + run.uShared.eval (run.evalPts i)

/-- Defining formula for `QMPSIRun.step4Msg`. -/
theorem QMPSIRun.step4Msg_eq {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (i : Fin (3 * n + 1)) :
    run.step4Msg hm i = run.chainVal i (m - 1) (by omega) + run.uShared.eval (run.evalPts i) := by
  rfl

/-- Step 5 message `R^i - u_{A_1}(α_i)` sent from `A_1` to `A_2` (`main.tex:299-300`). -/
noncomputable def QMPSIRun.step5Msg {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (i : Fin (3 * n + 1)) : ZMod p :=
  run.step4Msg hm i - run.u1.eval (run.evalPts i)

/-- Defining formula for `QMPSIRun.step5Msg`. -/
theorem QMPSIRun.step5Msg_eq {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (i : Fin (3 * n + 1)) :
    run.step5Msg hm i = run.step4Msg hm i - run.u1.eval (run.evalPts i) := by
  rfl

/-- Values `R^i - u_{A_1}(α_i) - u(α_i)` unmasked by `A_2` in Step 5 (`main.tex:300,304`). -/
noncomputable def QMPSIRun.a2InterpVals {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (i : Fin (3 * n + 1)) : ZMod p :=
  run.step5Msg hm i - run.uShared.eval (run.evalPts i)

/-- Defining formula for `QMPSIRun.a2InterpVals`. -/
theorem QMPSIRun.a2InterpVals_eq {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (i : Fin (3 * n + 1)) :
    run.a2InterpVals hm i = run.step5Msg hm i - run.uShared.eval (run.evalPts i) := by
  rfl

/-- Every value unmasked by `A_2` in Step 5 equals `P_∩(α_i)`. -/
theorem QMPSIRun.a2InterpVals_eq_eval {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (i : Fin (3 * n + 1)) :
    run.a2InterpVals hm i = (run.intersectionPoly hm).eval (run.evalPts i) := by
  simp only [a2InterpVals, step5Msg, step4Msg]
  rw [run.chainVal_eq_eval_chainPoly i (m - 1) (by omega), run.chainPoly_last_eq hm, eval_add]
  ring

/-- Polynomial interpolated by `A_2` from the `3n + 1` points `(α_i, a2InterpVals i)`
(`main.tex:300,304`). -/
noncomputable def QMPSIRun.a2InterpolatedPoly {p m n : ℕ} [Fact p.Prime]
    (run : QMPSIRun p m n) (hm : 0 < m) : (ZMod p)[X] :=
  Lagrange.interpolate Finset.univ run.evalPts (run.a2InterpVals hm)

/-- Final set output by `A_2`: `{γ ∈ S_{A_2} | P_∩(γ) = 0}` (`main.tex:300`). -/
noncomputable def QMPSIRun.output {p m n : ℕ} [Fact p.Prime]
    (run : QMPSIRun p m n) (hm : 2 ≤ m) : Finset (ZMod p) := by
  classical
  exact (run.sets ⟨1, by omega⟩).filter fun γ => (run.a2InterpolatedPoly (by omega)).eval γ = 0

end ProtocolExecution

/-! ### Section 4.1: Correctness, Counterexample for `m ≥ 3`, and Probabilistic Soundness -/

section Correctness

/-- Degree bound for each masked polynomial `P'_{A_j} = P_{A_j} * r_{A_j}`: degree `≤ 2n`. -/
theorem QMPSIRun.natDegree_maskedPoly_le {p m n : ℕ} [Nontrivial (ZMod p)]
    {run : QMPSIRun p m n} (hval : run.IsValid) (j : Fin m) :
    (run.maskedPoly j).natDegree ≤ 2 * n := by
  rw [maskedPoly]
  calc (setPoly (run.sets j) * run.rA j).natDegree
      ≤ (setPoly (run.sets j)).natDegree + (run.rA j).natDegree := natDegree_mul_le
    _ = n + (run.rA j).natDegree := by rw [natDegree_setPoly, hval.sets_card j]
    _ ≤ n + n := Nat.add_le_add_left (hval.rA_valid j).1 n
    _ = 2 * n := by omega

/-- Degree bound for each intermediate chain polynomial `P_{k+1}`: degree `≤ 3n`. -/
theorem QMPSIRun.natDegree_chainPoly_le {p m n : ℕ} [Nontrivial (ZMod p)]
    {run : QMPSIRun p m n} (hval : run.IsValid) :
    ∀ (k : ℕ) (hk : k < m), (run.chainPoly k hk).natDegree ≤ 3 * n
  | 0, hk => by
      rw [chainPoly, party1Poly]
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (run.natDegree_maskedPoly_le hval ⟨0, hk⟩) (by omega)
      · exact le_trans hval.u1_deg (by omega)
  | k + 1, hk => by
      rw [chainPoly]
      refine le_trans (natDegree_add_le _ _) (max_le ?_ (run.natDegree_chainPoly_le hval k _))
      calc (run.maskedPoly ⟨k + 1, hk⟩ * run.rChain ⟨k, Nat.lt_of_succ_lt hk⟩).natDegree
          ≤ (run.maskedPoly ⟨k + 1, hk⟩).natDegree +
              (run.rChain ⟨k, Nat.lt_of_succ_lt hk⟩).natDegree := natDegree_mul_le
        _ ≤ 2 * n + n :=
            Nat.add_le_add (run.natDegree_maskedPoly_le hval _) (hval.rChain_valid _).1
        _ = 3 * n := by omega

/-- Degree bound for the intersection polynomial `P_∩`: degree `≤ 3n`. -/
theorem QMPSIRun.natDegree_intersectionPoly_le {p m n : ℕ} [Nontrivial (ZMod p)]
    {run : QMPSIRun p m n} (hval : run.IsValid) (hm : 0 < m) :
    (run.intersectionPoly hm).natDegree ≤ 3 * n := by
  rw [intersectionPoly]
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans (run.natDegree_maskedPoly_le hval ⟨0, hm⟩) (by omega)
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    calc (run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩).natDegree
        ≤ (run.maskedPoly ⟨j.1 + 1, by omega⟩).natDegree +
            (run.rChain ⟨j.1, by omega⟩).natDegree := natDegree_mul_le
      _ ≤ 2 * n + n :=
          Nat.add_le_add (run.natDegree_maskedPoly_le hval _) (hval.rChain_valid _).1
      _ = 3 * n := by omega

/-- Helper: Lagrange interpolation at `3n + 1` distinct points recovers any polynomial `f` of
degree at most `3n`. -/
theorem interpolate_eq_of_natDegree_le {p n : ℕ} [Fact p.Prime]
    (evalPts : Fin (3 * n + 1) ↪ ZMod p) (f : (ZMod p)[X]) (hf : f.natDegree ≤ 3 * n) :
    Lagrange.interpolate Finset.univ evalPts (fun i => f.eval (evalPts i)) = f := by
  have hinj : Set.InjOn evalPts (Finset.univ : Finset (Fin (3 * n + 1))) :=
    evalPts.injective.injOn
  have hcard : (Finset.univ : Finset (Fin (3 * n + 1))).card = 3 * n + 1 := by simp
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj ?_ ?_ fun i hi => ?_
  · exact Lagrange.degree_interpolate_lt _ hinj
  · exact lt_of_le_of_lt degree_le_natDegree (by rw [hcard]; exact_mod_cast Nat.lt_succ_of_le hf)
  · exact Lagrange.eval_interpolate_at_node _ hinj hi

/-- Helper: evaluating a finite sum of polynomials equals the sum of evaluations. -/
private theorem eval_finset_sum_poly {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (evalRingHom x) f s

/-- **Exact polynomial recovery in Step 5 (`main.tex:304-308`)**: over a prime field `ZMod p`,
`A_2`'s Lagrange interpolant recovers `P_∩` identically. -/
theorem QMPSIRun.a2InterpolatedPoly_eq_intersectionPoly {p m n : ℕ} [Fact p.Prime]
    {run : QMPSIRun p m n} (hval : run.IsValid) (hm : 0 < m) :
    run.a2InterpolatedPoly hm = run.intersectionPoly hm := by
  rw [a2InterpolatedPoly]
  have hfun : run.a2InterpVals hm = fun i => (run.intersectionPoly hm).eval (run.evalPts i) :=
    funext fun i => run.a2InterpVals_eq_eval hm i
  rw [hfun]
  exact interpolate_eq_of_natDegree_le run.evalPts _ (run.natDegree_intersectionPoly_le hval hm)

/-- **Completeness of `qMPSI` (`main.tex:311-314`)**: every common element `x ∈ ⋂_j S_{A_j}`
vanishes under `P_∩` and is always included in `A_2`'s output set. -/
theorem qMpsi_completeness {p m n : ℕ} [Fact p.Prime]
    {run : QMPSIRun p m n} (hval : run.IsValid) (hm : 2 ≤ m) {x : ZMod p}
    (hx : ∀ j : Fin m, x ∈ run.sets j) :
    x ∈ run.output hm := by
  classical
  rw [QMPSIRun.output, Finset.mem_filter]
  refine ⟨hx ⟨1, by omega⟩, ?_⟩
  rw [run.a2InterpolatedPoly_eq_intersectionPoly hval (by omega), QMPSIRun.intersectionPoly,
    eval_add, eval_finset_sum_poly]
  have h0 : (run.maskedPoly ⟨0, by omega⟩).eval x = 0 := by
    rw [QMPSIRun.maskedPoly, eval_mul, (eval_setPoly_eq_zero_iff _ _).mpr (hx ⟨0, by omega⟩),
      zero_mul]
  have hsum : ∑ j : Fin (m - 1),
      (run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩).eval x = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [eval_mul, QMPSIRun.maskedPoly, eval_mul,
      (eval_setPoly_eq_zero_iff _ _).mpr (hx ⟨j.1 + 1, by omega⟩), zero_mul, zero_mul]
  rw [h0, hsum, add_zero]

/-- **Exact deterministic soundness for `m = 2` parties**: when `m = 2`, testing roots of `P_∩` on
`S_{A_2}` has zero false positives, so `A_2` outputs `S_{A_1} ∩ S_{A_2}` identically. -/
theorem qMpsi_soundness_two_party {p n : ℕ} [Fact p.Prime]
    {run : QMPSIRun p 2 n} (hval : run.IsValid) :
    run.output (le_refl 2) = run.sets 0 ∩ run.sets 1 := by
  classical
  ext x
  rw [QMPSIRun.output, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hx1, heval⟩
    rw [run.a2InterpolatedPoly_eq_intersectionPoly hval (by omega), QMPSIRun.intersectionPoly,
      eval_add, eval_finset_sum_poly] at heval
    have h1 : ∑ j : Fin (2 - 1),
        (run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩).eval x = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : (⟨j.1 + 1, by omega⟩ : Fin 2) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; have := j.isLt; omega)
      rw [hj, eval_mul, QMPSIRun.maskedPoly, eval_mul,
        (eval_setPoly_eq_zero_iff _ _).mpr hx1, zero_mul, zero_mul]
    rw [h1, add_zero, QMPSIRun.maskedPoly, eval_mul] at heval
    have hr0 : (run.rA 0).eval x ≠ 0 :=
      (hval.rA_valid 0).2.2 x ((mem_allZeros_iff _ _).mpr ⟨1, hx1⟩)
    have hp0 : (setPoly (run.sets 0)).eval x = 0 :=
      (mul_eq_zero.mp heval).resolve_right hr0
    exact ⟨(eval_setPoly_eq_zero_iff _ _).mp hp0, hx1⟩
  · rintro ⟨hx0, hx1⟩
    have hall : ∀ j : Fin 2, x ∈ run.sets j := fun j => by
      fin_cases j
      · exact hx0
      · exact hx1
    exact (Finset.mem_filter.mp (qMpsi_completeness hval (le_refl 2) hall))

/-- **Counterexample to the literal deterministic soundness claim (`main.tex:316-319`) for
`m ≥ 3`**: over the prime field `ZMod 7` with `m = 3` parties and `n = 1` (`3n + 1 = 4 ≤ 7`),
disjoint sets `S_{A_1} = {1}`, `S_{A_2} = {2}`, `S_{A_3} = {3}`, and exact degree-`1` masks
`r_{A_1}(x) = x - 4`, `r_{A_2}(x) = x - 4`, `r_{A_3}(x) = x - 5`, `r_1(x) = x - 4`,
`r_2(x) = x - 6`, `r_3(x) = x - 4` (none of which vanishes on `Z = {1, 2, 3}`), the candidate
`x = 2 ∈ S_{A_2}` satisfies `P_∩(2) = (-1)·4·3 + 0 + 1·5 = 0 (mod 7)` and is falsely output by
`A_2`, even though `2 ∉ S_{A_1} ∩ S_{A_2} ∩ S_{A_3} = ∅`. -/
theorem qMpsi_deterministic_soundness_counterexample :
    ∃ (run : QMPSIRun 7 3 1),
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      run.IsValid ∧
      (∀ j : Fin 3, (run.rA j).natDegree = 1 ∧ (run.rChain j).natDegree = 1) ∧
      run.u1.natDegree = 1 ∧
      (2 : ZMod 7) ∈ run.output (by omega) ∧
      ¬ (∀ j : Fin 3, (2 : ZMod 7) ∈ run.sets j) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let sets : Fin 3 → Finset (ZMod 7) := ![{1}, {2}, {3}]
  let rA : Fin 3 → (ZMod 7)[X] := ![X - C 4, X - C 4, X - C 5]
  let rChain : Fin 3 → (ZMod 7)[X] := ![X - C 4, X - C 6, X - C 4]
  let evalPts : Fin 4 ↪ ZMod 7 :=
    ⟨fun i => (i.1 : ZMod 7), fun i j hij => by
      have hval := congrArg ZMod.val hij
      simp only [ZMod.val_natCast] at hval
      exact Fin.ext (by omega)⟩
  let run : QMPSIRun 7 3 1 :=
    { sets := sets
      rA := rA
      rChain := rChain
      u1 := X
      uShared := 0
      evalPts := evalPts }
  have hZ : ∀ z ∈ allZeros sets, z = 1 ∨ z = 2 ∨ z = 3 := by
    intro z hz
    rcases (mem_allZeros_iff sets z).mp hz with ⟨j, hj⟩
    fin_cases j <;> simp [sets] at hj <;> simp [hj]
  have hlin : ∀ (c : ZMod 7), c ≠ 1 → c ≠ 2 → c ≠ 3 →
      IsValidMask (allZeros sets) 1 (X - C c) := by
    intro c hc1 hc2 hc3
    refine ⟨by simp, X_sub_C_ne_zero c, fun z hz hev => ?_⟩
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hev
    rcases hZ z hz with rfl | rfl | rfl
    · exact hc1 hev.symm
    · exact hc2 hev.symm
    · exact hc3 hev.symm
  have hne : ∀ (a b : ℕ), a < 7 → b < 7 → a ≠ b → (a : ZMod 7) ≠ (b : ZMod 7) := by
    intro a b ha hb hab heq
    have hval := congrArg ZMod.val heq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact hab hval
  have hval : run.IsValid := by
    refine ⟨?_, ?_, ?_, by simp [run], by simp [run]⟩
    · intro j; fin_cases j <;> simp [run, sets]
    · intro j; fin_cases j
      · exact hlin 4 (hne 4 1 (by omega) (by omega) (by omega))
          (hne 4 2 (by omega) (by omega) (by omega)) (hne 4 3 (by omega) (by omega) (by omega))
      · exact hlin 4 (hne 4 1 (by omega) (by omega) (by omega))
          (hne 4 2 (by omega) (by omega) (by omega)) (hne 4 3 (by omega) (by omega) (by omega))
      · exact hlin 5 (hne 5 1 (by omega) (by omega) (by omega))
          (hne 5 2 (by omega) (by omega) (by omega)) (hne 5 3 (by omega) (by omega) (by omega))
    · intro j; fin_cases j
      · exact hlin 4 (hne 4 1 (by omega) (by omega) (by omega))
          (hne 4 2 (by omega) (by omega) (by omega)) (hne 4 3 (by omega) (by omega) (by omega))
      · exact hlin 6 (hne 6 1 (by omega) (by omega) (by omega))
          (hne 6 2 (by omega) (by omega) (by omega)) (hne 6 3 (by omega) (by omega) (by omega))
      · exact hlin 4 (hne 4 1 (by omega) (by omega) (by omega))
          (hne 4 2 (by omega) (by omega) (by omega)) (hne 4 3 (by omega) (by omega) (by omega))
  refine ⟨run, hval, ?_, by simp [run], ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [run, rA, rChain]
  · classical
    rw [QMPSIRun.output, Finset.mem_filter]
    refine ⟨by simp [run, sets], ?_⟩
    rw [run.a2InterpolatedPoly_eq_intersectionPoly hval (by omega), QMPSIRun.intersectionPoly,
      eval_add, eval_finset_sum_poly, Fin.sum_univ_two]
    simp only [QMPSIRun.maskedPoly, eval_mul, eval_setPoly, Fin.val_zero, Fin.val_one]
    have h0 : run.sets 0 = {1} := rfl
    have h1 : run.sets 1 = {2} := rfl
    have h2 : run.sets 2 = {3} := rfl
    have hrA0 : run.rA 0 = X - C 4 := rfl
    have hrA1 : run.rA 1 = X - C 4 := rfl
    have hrA2 : run.rA 2 = X - C 5 := rfl
    have hrC0 : run.rChain 0 = X - C 4 := rfl
    have hrC1 : run.rChain 1 = X - C 6 := rfl
    change (∏ γ ∈ run.sets 0, ((2 : ZMod 7) - γ)) * (run.rA 0).eval 2 +
        ((∏ γ ∈ run.sets 1, ((2 : ZMod 7) - γ)) * (run.rA 1).eval 2 * (run.rChain 0).eval 2 +
          (∏ γ ∈ run.sets 2, ((2 : ZMod 7) - γ)) * (run.rA 2).eval 2 * (run.rChain 1).eval 2) = 0
    rw [h0, h1, h2, hrA0, hrA1, hrA2, hrC0, hrC1]
    simp only [Finset.prod_singleton, eval_sub, eval_X, eval_C]
    have hsum : ((2 : ZMod 7) - 1) * (2 - 4) +
        ((2 - 2) * (2 - 4) * (2 - 4) + (2 - 3) * (2 - 5) * (2 - 6)) =
        -(2 * ((7 : ℕ) : ZMod 7)) := by
      push_cast; ring
    rw [hsum, ZMod.natCast_self, mul_zero, neg_zero]
  · intro hall
    have hmem := hall 0
    simp only [run, sets, Matrix.cons_val_zero, Finset.mem_singleton] at hmem
    exact hne 2 1 (by omega) (by omega) (by omega) hmem

/-- Helper: replace the `k`-th party's mask `rA k` by `polyOfCoeffs c` and evaluate `P_∩` at `x`. -/
noncomputable def evalIntersectionWithMask {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (k : Fin m) (c : Fin (n + 1) → ZMod p) (x : ZMod p) : ZMod p :=
  ({ run with rA := Function.update run.rA k (polyOfCoeffs c) }.intersectionPoly hm).eval x

/-- Algebraic separation of party `k`'s mask contribution from all other terms in `P_∩(x)`. -/
private theorem evalIntersectionWithMask_eq_affine {p m n : ℕ} (run : QMPSIRun p m n) (hm : 0 < m)
    (k : Fin m) (x : ZMod p) :
    ∃ (coef const : ZMod p),
      coef = (setPoly (run.sets k)).eval x *
        (if hk : k.1 = 0 then 1 else (run.rChain ⟨k.1 - 1, by omega⟩).eval x) ∧
      ∀ c : Fin (n + 1) → ZMod p,
        evalIntersectionWithMask run hm k c x = coef * (polyOfCoeffs c).eval x + const := by
  by_cases hk0 : k.1 = 0
  · have hk : k = ⟨0, hm⟩ := Fin.ext hk0
    subst hk
    refine ⟨(setPoly (run.sets ⟨0, hm⟩)).eval x,
      ∑ j : Fin (m - 1), (run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩).eval x,
      by simp, fun c => ?_⟩
    simp only [evalIntersectionWithMask, QMPSIRun.intersectionPoly, QMPSIRun.maskedPoly,
      eval_add, eval_finset_sum_poly, eval_mul, Function.update_self]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    have hne : (⟨j.1 + 1, by omega⟩ : Fin m) ≠ ⟨0, hm⟩ := fun h => by
      have hval := congrArg Fin.val h; dsimp at hval; omega
    simp only [Function.update_of_ne hne]
  · let j₀ : Fin (m - 1) := ⟨k.1 - 1, by omega⟩
    have hj₀ : (⟨j₀.1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [j₀]; omega)
    refine ⟨(setPoly (run.sets k)).eval x * (run.rChain ⟨k.1 - 1, by omega⟩).eval x,
      (run.maskedPoly ⟨0, hm⟩).eval x +
        ∑ j ∈ Finset.univ.erase j₀,
          (run.maskedPoly ⟨j.1 + 1, by omega⟩ * run.rChain ⟨j.1, by omega⟩).eval x,
      by simp [hk0], fun c => ?_⟩
    simp only [evalIntersectionWithMask, QMPSIRun.intersectionPoly, QMPSIRun.maskedPoly,
      eval_add, eval_finset_sum_poly, eval_mul]
    have hne0 : (⟨0, hm⟩ : Fin m) ≠ k := fun h => hk0 (congrArg Fin.val h).symm
    rw [Function.update_of_ne hne0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hterm : (setPoly (run.sets ⟨j₀.1 + 1, by omega⟩)).eval x *
        (Function.update run.rA k (polyOfCoeffs c) ⟨j₀.1 + 1, by omega⟩).eval x *
        (run.rChain ⟨j₀.1, by omega⟩).eval x =
        (setPoly (run.sets k)).eval x * (run.rChain ⟨k.1 - 1, by omega⟩).eval x *
          (polyOfCoeffs c).eval x := by
      have hrc : (⟨j₀.1, by omega⟩ : Fin m) = ⟨k.1 - 1, by omega⟩ := Fin.ext rfl
      rw [hj₀, hrc, Function.update_self]
      ring
    have hrest : ∑ j ∈ Finset.univ.erase j₀,
        (setPoly (run.sets ⟨j.1 + 1, by omega⟩)).eval x *
          (Function.update run.rA k (polyOfCoeffs c) ⟨j.1 + 1, by omega⟩).eval x *
          (run.rChain ⟨j.1, by omega⟩).eval x =
        ∑ j ∈ Finset.univ.erase j₀,
          (setPoly (run.sets ⟨j.1 + 1, by omega⟩)).eval x *
            (run.rA ⟨j.1 + 1, by omega⟩).eval x *
            (run.rChain ⟨j.1, by omega⟩).eval x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : (⟨j.1 + 1, by omega⟩ : Fin m) ≠ k := by
        intro h
        have hval : j.1 + 1 = k.1 := congrArg Fin.val h
        exact (Finset.ne_of_mem_erase hj) (Fin.ext (by dsimp [j₀]; omega))
      rw [Function.update_of_ne hne]
    rw [hterm, hrest]
    ring

/-- **Sharp probabilistic soundness (pointwise false-positive bound) for `m ≥ 2`**: over a prime
field `ZMod p`, fix any valid `qMPSI` run and any candidate `x ∈ S_{A_2}` not in some party `k`'s
private set `S_{A_k}`. When party `k`'s mask `r_{A_k}` is drawn uniformly from `𝒮`
(`validMaskFinset`), the fraction of masks causing a false positive `P_∩(x) = 0` is at most
`1 / (p - 1)` (proved via the free `(ZMod p)ˣ` scaling action on `𝒮`). -/
theorem qMpsi_false_positive_prob_le_pointwise {p m n : ℕ} [Fact p.Prime]
    {run : QMPSIRun p m n} (hval : run.IsValid) (hm : 2 ≤ m)
    {x : ZMod p} (hxZ : x ∈ allZeros run.sets) {k : Fin m} (hxk : x ∉ run.sets k) :
    let S := validMaskFinset p (allZeros run.sets) n
    (S.filter fun c => evalIntersectionWithMask run (by omega) k c x = 0).card * (p - 1) ≤
      S.card := by
  classical
  intro S
  rcases evalIntersectionWithMask_eq_affine run (by omega) k x with ⟨coef, const, hcoef, haff⟩
  have hcoef_ne : coef ≠ 0 := by
    rw [hcoef]
    refine mul_ne_zero (fun h => hxk ((eval_setPoly_eq_zero_iff _ _).mp h)) ?_
    split_ifs with hk0
    · exact one_ne_zero
    · exact (hval.rChain_valid ⟨k.1 - 1, by omega⟩).2.2 x hxZ
  let bad := S.filter fun c => evalIntersectionWithMask run (by omega) k c x = 0
  let scale : (ZMod p)ˣ → (Fin (n + 1) → ZMod p) → (Fin (n + 1) → ZMod p) :=
    fun u c i => (u : ZMod p) * c i
  have hscale_mem : ∀ u : (ZMod p)ˣ, ∀ c ∈ S, scale u c ∈ S := by
    intro u c hc
    have hmc := (mem_validMaskFinset_iff c).mp hc
    rw [mem_validMaskFinset_iff]
    have hpoly : polyOfCoeffs (scale u c) = C (u : ZMod p) * polyOfCoeffs c :=
      polyOfCoeffs_smul (u : ZMod p) c
    refine ⟨natDegree_polyOfCoeffs_le _, ?_, fun z hz => ?_⟩
    · rw [hpoly]
      exact mul_ne_zero (C_ne_zero.mpr u.ne_zero) hmc.2.1
    · rw [hpoly, eval_mul, eval_C]
      exact mul_ne_zero u.ne_zero (hmc.2.2 z hz)
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_units, ZMod.card]
  rw [← hcard_units, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p' : (Fin (n + 1) → ZMod p) × (ZMod p)ˣ =>
      scale p'.2 p'.1) ?_ ?_
  · rintro ⟨c, u⟩ hcu
    rw [Finset.mem_coe, Finset.mem_product] at hcu
    exact Finset.mem_coe.mpr (hscale_mem u c (Finset.mem_filter.mp hcu.1).1)
  · rintro ⟨c₁, u₁⟩ h₁ ⟨c₂, u₂⟩ h₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hb₁ := Finset.mem_filter.mp h₁.1
    have hb₂ := Finset.mem_filter.mp h₂.1
    have hmc₁ := (mem_validMaskFinset_iff c₁).mp hb₁.1
    have hmc₂ := (mem_validMaskFinset_iff c₂).mp hb₂.1
    have hpoly_eq : C (u₁ : ZMod p) * polyOfCoeffs c₁ = C (u₂ : ZMod p) * polyOfCoeffs c₂ := by
      rw [← polyOfCoeffs_smul, ← polyOfCoeffs_smul]
      exact congrArg polyOfCoeffs heq
    have heval_eq : (u₁ : ZMod p) * (polyOfCoeffs c₁).eval x =
        (u₂ : ZMod p) * (polyOfCoeffs c₂).eval x := by
      have := congrArg (fun f : (ZMod p)[X] => f.eval x) hpoly_eq
      simpa only [eval_mul, eval_C] using this
    have hz₁ : coef * (polyOfCoeffs c₁).eval x + const = 0 := by
      rw [← haff c₁]; exact hb₁.2
    have hz₂ : coef * (polyOfCoeffs c₂).eval x + const = 0 := by
      rw [← haff c₂]; exact hb₂.2
    have hev_same : (polyOfCoeffs c₁).eval x = (polyOfCoeffs c₂).eval x := by
      have hdiff : coef * ((polyOfCoeffs c₁).eval x - (polyOfCoeffs c₂).eval x) = 0 := by
        linear_combination hz₁ - hz₂
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoef_ne)
    have hnz : (polyOfCoeffs c₂).eval x ≠ 0 := hmc₂.2.2 x hxZ
    have hu_val : (u₁ : ZMod p) = (u₂ : ZMod p) := by
      rw [hev_same] at heval_eq
      exact mul_right_cancel₀ hnz heval_eq
    have hu : u₁ = u₂ := Units.ext hu_val
    subst hu
    have hc_eq : c₁ = c₂ := by
      funext i
      have hi := congrFun heq i
      exact mul_left_cancel₀ u₁.ne_zero hi
    exact Prod.ext hc_eq rfl

/-- **Real-valued false-positive bound (`≤ 1 / (p - 1)`)** for any non-intersection
candidate `x`. -/
theorem qMpsi_false_positive_ratio_le {p m n : ℕ} [Fact p.Prime]
    {run : QMPSIRun p m n} (hval : run.IsValid) (hm : 2 ≤ m)
    {x : ZMod p} (hxZ : x ∈ allZeros run.sets) {k : Fin m} (hxk : x ∉ run.sets k) :
    let S := validMaskFinset p (allZeros run.sets) n
    ((S.filter fun c => evalIntersectionWithMask run (by omega) k c x = 0).card : ℝ) / S.card ≤
      1 / ((p : ℝ) - 1) := by
  intro S
  have hSpos : (0 : ℝ) < S.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (validMaskFinset_nonempty _ _))
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hle := qMpsi_false_positive_prob_le_pointwise hval hm hxZ hxk
  have hleR : ((S.filter fun c => evalIntersectionWithMask run (by omega) k c x = 0).card : ℝ) *
      ((p : ℝ) - 1) ≤ (S.card : ℝ) := by
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hle
  rw [div_le_div_iff₀ hSpos hp1, one_mul]
  exact hleR

/-- **Union-bound probabilistic soundness for `qMPSI`**: when party `k`'s mask `r_{A_k}` is sampled
uniformly from `𝒮`, the probability that ANY element of `S_{A_2} \ S_{A_k}` causes a false
positive is at most `n / (p - 1)` (which tends to `0` as `p → ∞`). -/
theorem qMpsi_false_positive_prob_le_union {p m n : ℕ} [Fact p.Prime]
    {run : QMPSIRun p m n} (hval : run.IsValid) (hm : 2 ≤ m) (k : Fin m) :
    let S := validMaskFinset p (allZeros run.sets) n
    let badCands := (run.sets ⟨1, by omega⟩).filter fun x => x ∉ run.sets k
    ((S.filter fun c => ∃ x ∈ badCands,
        evalIntersectionWithMask run (by omega) k c x = 0).card : ℝ) / S.card ≤
      (n : ℝ) / ((p : ℝ) - 1) := by
  classical
  intro S badCands
  have hSpos : (0 : ℝ) < S.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (validMaskFinset_nonempty _ _))
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hsub : (S.filter fun c => ∃ x ∈ badCands,
      evalIntersectionWithMask run (by omega) k c x = 0) ⊆
      badCands.biUnion fun x => S.filter fun c =>
        evalIntersectionWithMask run (by omega) k c x = 0 := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, x, hx, hev⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hcS, hev⟩⟩
  have hcard_le : ((S.filter fun c => ∃ x ∈ badCands,
      evalIntersectionWithMask run (by omega) k c x = 0).card : ℝ) ≤
      ∑ x ∈ badCands, ((S.filter fun c =>
        evalIntersectionWithMask run (by omega) k c x = 0).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  calc ((S.filter fun c => ∃ x ∈ badCands,
          evalIntersectionWithMask run (by omega) k c x = 0).card : ℝ) / S.card
      ≤ (∑ x ∈ badCands, ((S.filter fun c =>
          evalIntersectionWithMask run (by omega) k c x = 0).card : ℝ)) / S.card :=
        div_le_div_of_nonneg_right hcard_le (le_of_lt hSpos)
    _ = ∑ x ∈ badCands, ((S.filter fun c =>
          evalIntersectionWithMask run (by omega) k c x = 0).card : ℝ) / S.card :=
        Finset.sum_div ..
    _ ≤ ∑ _x ∈ badCands, (1 / ((p : ℝ) - 1)) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx1 : x ∈ run.sets ⟨1, by omega⟩ := (Finset.mem_filter.mp hx).1
        have hxk : x ∉ run.sets k := (Finset.mem_filter.mp hx).2
        have hxZ : x ∈ allZeros run.sets :=
          (mem_allZeros_iff _ _).mpr ⟨⟨1, by omega⟩, hx1⟩
        exact qMpsi_false_positive_ratio_le hval hm hxZ hxk
    _ = (badCands.card : ℝ) / ((p : ℝ) - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (n : ℝ) / ((p : ℝ) - 1) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hp1)
        have hc : badCands.card ≤ n := by
          calc badCands.card ≤ (run.sets ⟨1, by omega⟩).card := Finset.card_filter_le _ _
            _ = n := hval.sets_card ⟨1, by omega⟩
        exact_mod_cast hc

end Correctness

/-! ### Section 4.3: `qMPSI` Efficiency Analysis (`main.tex:345-347`) -/

section Efficiency

/-- Exact number of `qOLE` protocol executions in `qMPSI` for `m` parties and set size `n`
(`main.tex:346`): `(m - 1)(3n + 1)`. -/
def qMpsiQoleCalls (m n : ℕ) : ℕ :=
  (m - 1) * (3 * n + 1)

/-- Total payload qubits communicated across all `qOLE` calls in `qMPSI` for `k`-bit ring
elements (`main.tex:346`, `O(m n log₂ p)`). -/
def qMpsiPayloadQubits (m n k : ℕ) : ℕ :=
  qMpsiQoleCalls m n * qolePayloadQubits k

/-- Exact payload qubit count of `qMPSI`: `7 * (m - 1) * (3 * n + 1) * k`. -/
theorem qMpsiPayloadQubits_eq (m n k : ℕ) :
    qMpsiPayloadQubits m n k = 7 * (m - 1) * (3 * n + 1) * k := by
  rw [qMpsiPayloadQubits, qMpsiQoleCalls, qolePayloadQubits_eq]
  ring

end Efficiency

end Papers.arxiv_2312_16318
