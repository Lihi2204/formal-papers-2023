module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2302_11945.DarbouxFour
public import Papers.arxiv_2302_11945.DiffOps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Concrete Ladder Representation and Errata for the $D_{\mathrm{IV}}$ Cubic Algebra

Concrete infinite-dimensional representation of `DarbouxFourAlgebra ℂ q` on `(ℕ × ℕ) →₀ ℂ` and
compiling counterexamples for the Section 3.4 eigenvalue and Casimir formulas in
Marquette–Zhang–Zhang, *Infinite-dimensional representations of cubic and quintic algebras and
special functions* (`arXiv:2302.11945v2`).

## Main declarations

- `DarbouxFour.ladderRep`, `DarbouxFour.ladderRep_kVec_eq_single`: explicit non-vacuous
  infinite-dimensional representation on `(ℕ × ℕ) →₀ ℂ`.
- `DarbouxFour.erratum_darbouxFour_not_eigenvector`,
  `DarbouxFour.erratum_darbouxFour_X₂_not_eigenvector`,
  `DarbouxFour.erratum_darbouxFour_paper_hypotheses_inconsistent`,
  `DarbouxFour.paperCasimir`,
  `DarbouxFour.erratum_darbouxFour_paperCasimir_not_central`,
  `DarbouxFour.erratum_darbouxFour_paperCasimir_not_mem_center`: counterexamples and
  inconsistency witnesses for the literal Proposition and Casimir formula in Section 3.4.

## Source correspondence

- Source `.tex` (`arXiv:2302.11945`):
  Section 3.4, lines 686–735 (`\label{eq:44}` and Proposition on line 713).

## Formalization Notes

In `arXiv:2302.11945v2` Section 3.4:
1. `X₂^n F^m Ψ` is generally not an eigenvector of `X₁` (`erratum_darbouxFour_not_eigenvector`,
   `erratum_darbouxFour_X₂_not_eigenvector`); passing to `jPlus, jMinus = X₂ ± i F` gives
   `ladderRep`.
2. Simultaneously assuming `[X₁, X₂] = -X₂`, `[X₁, F] = -F`, and `[X₂, F] = 4 X₁³ + q X₁` forces
   `4 X₁³ + q X₁ = 0` (`erratum_darbouxFour_paper_hypotheses_inconsistent`).
3. `paperCasimir c` fails to commute with `X₁` (`erratum_darbouxFour_paperCasimir_not_central`,
   `erratum_darbouxFour_paperCasimir_not_mem_center`).
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxFour

section ConcreteLadderRep

open DarbouxFourAlgebra

private noncomputable def ladderX₁End (s : ℂ) : Module.End ℂ ((ℕ × ℕ) →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun nm : ℕ × ℕ ↦
    (s + Complex.I * ((nm.2 : ℂ) - (nm.1 : ℂ))) • Finsupp.single nm 1

private noncomputable def ladderjPlusEnd : Module.End ℂ ((ℕ × ℕ) →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun nm : ℕ × ℕ ↦ Finsupp.single (nm.1 + 1, nm.2) 1

private noncomputable def ladderjMinusEnd (q s : ℂ) : Module.End ℂ ((ℕ × ℕ) →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun nm : ℕ × ℕ ↦
    Finsupp.single (nm.1, nm.2 + 1) 1 +
      ladderCoeff q s nm.1 nm.2 • Finsupp.single (nm.1 - 1, nm.2) 1

private noncomputable def ladderX₂End (q s : ℂ) : Module.End ℂ ((ℕ × ℕ) →₀ ℂ) :=
  (1 / 2 : ℂ) • (ladderjPlusEnd + ladderjMinusEnd q s)

private noncomputable def ladderFEnd (q s : ℂ) : Module.End ℂ ((ℕ × ℕ) →₀ ℂ) :=
  (-(Complex.I / 2)) • (ladderjPlusEnd - ladderjMinusEnd q s)

private lemma ladderX₁End_single (s : ℂ) (n m : ℕ) :
    ladderX₁End s (Finsupp.single (n, m) 1) =
      (s + Complex.I * ((m : ℂ) - (n : ℂ))) • Finsupp.single (n, m) 1 := by
  simp [ladderX₁End]

private lemma ladderjPlusEnd_single (n m : ℕ) :
    ladderjPlusEnd (Finsupp.single (n, m) 1) = Finsupp.single (n + 1, m) 1 := by
  simp [ladderjPlusEnd]

private lemma ladderjMinusEnd_single (q s : ℂ) (n m : ℕ) :
    ladderjMinusEnd q s (Finsupp.single (n, m) 1) =
      Finsupp.single (n, m + 1) 1 + ladderCoeff q s n m • Finsupp.single (n - 1, m) 1 := by
  simp [ladderjMinusEnd]

private lemma sub_add_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a₁ b₁ a₂ b₂ : ℂ) (e₁ e₂ : V) :
    (a₁ • e₁ + b₁ • e₂) - (a₂ • e₁ + b₂ • e₂) = (a₁ - a₂) • e₁ + (b₁ - b₂) • e₂ := by
  simp only [sub_smul]
  abel

private lemma ladderEnd_comm_X₁_jPlus (s : ℂ) :
    ladderX₁End s * ladderjPlusEnd - ladderjPlusEnd * ladderX₁End s =
      -Complex.I • ladderjPlusEnd := by
  refine Finsupp.lhom_ext' fun ⟨n, m⟩ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
  rw [ladderjPlusEnd_single, ladderX₁End_single, ladderX₁End_single, map_smul,
    ladderjPlusEnd_single, ← sub_smul]
  congr 1
  push_cast
  ring

private lemma ladderEnd_comm_X₁_jMinus (q s : ℂ) :
    ladderX₁End s * ladderjMinusEnd q s - ladderjMinusEnd q s * ladderX₁End s =
      Complex.I • ladderjMinusEnd q s := by
  refine Finsupp.lhom_ext' fun ⟨n, m⟩ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
  rw [ladderjMinusEnd_single, map_add, map_smul, ladderX₁End_single, ladderX₁End_single,
    ladderX₁End_single, map_smul, ladderjMinusEnd_single]
  have hsub : ((s + Complex.I * (((m + 1 : ℕ) : ℂ) - (n : ℂ))) -
      (s + Complex.I * ((m : ℂ) - (n : ℂ)))) = Complex.I := by
    push_cast
    ring
  cases n with
  | zero =>
    simp only [ladderCoeff_zero, zero_smul, add_zero]
    rw [← sub_smul, hsub]
  | succ k =>
    have hcoeff : ladderCoeff q s (k + 1) m * (s + Complex.I * ((m : ℂ) - (k : ℂ))) -
        (s + Complex.I * ((m : ℂ) - ((k + 1 : ℕ) : ℂ))) * ladderCoeff q s (k + 1) m =
        Complex.I * ladderCoeff q s (k + 1) m := by
      push_cast
      ring
    simp only [Nat.add_sub_cancel, smul_add, smul_smul]
    rw [sub_add_smul, hsub, hcoeff]

private lemma ladderEnd_comm_jPlus_jMinus (q s : ℂ) :
    ladderjPlusEnd * ladderjMinusEnd q s - ladderjMinusEnd q s * ladderjPlusEnd =
      (-2 * Complex.I) • ((4 : ℂ) • ladderX₁End s ^ 3 + q • ladderX₁End s) := by
  refine Finsupp.lhom_ext' fun ⟨n, m⟩ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
  have hpow3 : (ladderX₁End s ^ 3) (Finsupp.single (n, m) 1) =
      (s + Complex.I * ((m : ℂ) - (n : ℂ))) ^ 3 • Finsupp.single (n, m) 1 := by
    rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [ladderX₁End_single, map_smul, smul_smul]
    congr 1
    ring
  rw [ladderjMinusEnd_single, ladderjPlusEnd_single, map_add, map_smul, ladderjPlusEnd_single,
    ladderjPlusEnd_single, ladderjMinusEnd_single, Nat.add_sub_cancel, hpow3, ladderX₁End_single]
  have hstep : ladderCoeff q s n m • Finsupp.single ((n - 1) + 1, m) (1 : ℂ) -
      ladderCoeff q s (n + 1) m • Finsupp.single (n, m) (1 : ℂ) =
      (-2 * Complex.I * (4 * (s + Complex.I * ((m : ℂ) - (n : ℂ))) ^ 3 +
        q * (s + Complex.I * ((m : ℂ) - (n : ℂ))))) • Finsupp.single (n, m) (1 : ℂ) := by
    cases n with
    | zero =>
      simp only [ladderCoeff_zero, zero_smul, zero_sub, ladderCoeff_succ, zero_add]
      rw [← neg_smul]
      congr 1
      ring
    | succ k =>
      rw [Nat.add_sub_cancel, ladderCoeff_succ q s (k + 1) m, add_smul, sub_add_cancel_left,
        ← neg_smul]
      congr 1
      ring
  calc
    Finsupp.single (n + 1, m + 1) (1 : ℂ) +
        ladderCoeff q s n m • Finsupp.single (n - 1 + 1, m) (1 : ℂ) -
        (Finsupp.single (n + 1, m + 1) (1 : ℂ) +
          ladderCoeff q s (n + 1) m • Finsupp.single (n, m) (1 : ℂ))
      = ladderCoeff q s n m • Finsupp.single (n - 1 + 1, m) (1 : ℂ) -
          ladderCoeff q s (n + 1) m • Finsupp.single (n, m) (1 : ℂ) := by abel
    _ = (-2 * Complex.I * (4 * (s + Complex.I * ((m : ℂ) - (n : ℂ))) ^ 3 +
          q * (s + Complex.I * ((m : ℂ) - (n : ℂ))))) • Finsupp.single (n, m) (1 : ℂ) := hstep
    _ = (-2 * Complex.I) • ((4 : ℂ) • ((s + Complex.I * ((m : ℂ) - (n : ℂ))) ^ 3 •
            Finsupp.single (n, m) (1 : ℂ)) +
          q • ((s + Complex.I * ((m : ℂ) - (n : ℂ))) • Finsupp.single (n, m) (1 : ℂ))) := by
        simp only [smul_add, smul_smul]
        rw [← add_smul]
        congr 1
        ring

private lemma isDarbouxFourTriple_ladderEnd (q s : ℂ) :
    IsDarbouxFourTriple q (ladderX₁End s) (ladderX₂End q s) (ladderFEnd q s) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := ladderEnd_comm_X₁_jPlus s
    have h2 := ladderEnd_comm_X₁_jMinus q s
    calc
      ladderX₁End s * ladderX₂End q s - ladderX₂End q s * ladderX₁End s
        = (1 / 2 : ℂ) • ((ladderX₁End s * ladderjPlusEnd - ladderjPlusEnd * ladderX₁End s) +
            (ladderX₁End s * ladderjMinusEnd q s - ladderjMinusEnd q s * ladderX₁End s)) := by
          simp only [ladderX₂End, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← smul_sub]
          congr 1
          abel
      _ = (1 / 2 : ℂ) • (-Complex.I • ladderjPlusEnd + Complex.I • ladderjMinusEnd q s) := by
          rw [h1, h2]
      _ = ladderFEnd q s := by
          simp only [ladderFEnd, neg_smul, smul_add, smul_neg, smul_sub, smul_smul]
          rw [show (1 / 2 * Complex.I : ℂ) = Complex.I / 2 by ring]
          abel
  · have h1 := ladderEnd_comm_X₁_jPlus s
    have h2 := ladderEnd_comm_X₁_jMinus q s
    calc
      ladderX₁End s * ladderFEnd q s - ladderFEnd q s * ladderX₁End s
        = (-(Complex.I / 2)) • ((ladderX₁End s * ladderjPlusEnd - ladderjPlusEnd * ladderX₁End s) -
            (ladderX₁End s * ladderjMinusEnd q s - ladderjMinusEnd q s * ladderX₁End s)) := by
          simp only [ladderFEnd, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← smul_sub]
          congr 1
          abel
      _ = (-(Complex.I / 2)) • (-Complex.I • ladderjPlusEnd - Complex.I • ladderjMinusEnd q s) := by
          rw [h1, h2]
      _ = -ladderX₂End q s := by
          simp only [ladderX₂End, smul_sub, smul_add, smul_smul]
          have hcoef1 : -(Complex.I / 2) * -Complex.I = -(1 / 2 : ℂ) := by
            calc
              -(Complex.I / 2) * -Complex.I = (Complex.I * Complex.I) / 2 := by ring
              _ = (-1) / 2 := by rw [Complex.I_mul_I]
              _ = -(1 / 2) := by ring
          have hcoef2 : -(Complex.I / 2) * Complex.I = (1 / 2 : ℂ) := by
            calc
              -(Complex.I / 2) * Complex.I = -(Complex.I * Complex.I) / 2 := by ring
              _ = -(-1) / 2 := by rw [Complex.I_mul_I]
              _ = 1 / 2 := by ring
          rw [hcoef1, hcoef2, neg_smul]
          abel
  · have h3 := ladderEnd_comm_jPlus_jMinus q s
    calc
      ladderX₂End q s * ladderFEnd q s - ladderFEnd q s * ladderX₂End q s
        = ((1 / 2 : ℂ) * (-(Complex.I / 2))) •
            ((ladderjPlusEnd + ladderjMinusEnd q s) * (ladderjPlusEnd - ladderjMinusEnd q s) -
              (ladderjPlusEnd - ladderjMinusEnd q s) * (ladderjPlusEnd + ladderjMinusEnd q s)) := by
          simp only [ladderX₂End, ladderFEnd, mul_smul_comm, smul_mul_assoc, smul_smul]
          rw [mul_comm (-(Complex.I / 2)) (1 / 2 : ℂ), ← smul_sub]
      _ = (Complex.I / 2 : ℂ) •
            (ladderjPlusEnd * ladderjMinusEnd q s - ladderjMinusEnd q s * ladderjPlusEnd) := by
          have hid :
              (ladderjPlusEnd + ladderjMinusEnd q s) * (ladderjPlusEnd - ladderjMinusEnd q s) -
                (ladderjPlusEnd - ladderjMinusEnd q s) * (ladderjPlusEnd + ladderjMinusEnd q s) =
                (-2 : ℂ) • (ladderjPlusEnd * ladderjMinusEnd q s -
                  ladderjMinusEnd q s * ladderjPlusEnd) := by
            rw [show (-2 : ℂ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]
            noncomm_ring
          rw [hid, smul_smul]
          congr 1
          ring
      _ = (Complex.I / 2 : ℂ) •
            ((-2 * Complex.I) • ((4 : ℂ) • ladderX₁End s ^ 3 + q • ladderX₁End s)) := by
          rw [h3]
      _ = (4 : ℂ) • ladderX₁End s ^ 3 + q • ladderX₁End s := by
          rw [smul_smul]
          have hcoef : (Complex.I / 2 : ℂ) * (-2 * Complex.I) = 1 := by
            calc
              (Complex.I / 2 : ℂ) * (-2 * Complex.I) = -(Complex.I * Complex.I) := by ring
              _ = -(-1) := by rw [Complex.I_mul_I]
              _ = 1 := by norm_num
          rw [hcoef, one_smul]

/-- Concrete infinite-dimensional ladder representation of `DarbouxFourAlgebra ℂ q` on
`(ℕ × ℕ) →₀ ℂ` determined by parameter `q : ℂ` and highest-weight eigenvalue `s : ℂ`. -/
noncomputable def ladderRep (q s : ℂ) :
    DarbouxFourAlgebra ℂ q →ₐ[ℂ] Module.End ℂ ((ℕ × ℕ) →₀ ℂ) :=
  DarbouxFourAlgebra.lift ⟨(ladderX₁End s, ladderX₂End q s, ladderFEnd q s),
    isDarbouxFourTriple_ladderEnd q s⟩

/-- Action of `ladderRep q s X₁` on the basis vector `Finsupp.single (n, m) 1`. -/
@[simp]
theorem ladderRep_X₁_single (q s : ℂ) (n m : ℕ) :
    ladderRep q s X₁ (Finsupp.single (n, m) 1) =
      (s + Complex.I * ((m : ℂ) - (n : ℂ))) • Finsupp.single (n, m) 1 := by
  simp [ladderRep, ladderX₁End_single]

/-- Action of `ladderRep q s jPlus` on the basis vector `Finsupp.single (n, m) 1`. -/
@[simp]
theorem ladderRep_jPlus_single (q s : ℂ) (n m : ℕ) :
    ladderRep q s jPlus (Finsupp.single (n, m) 1) = Finsupp.single (n + 1, m) 1 := by
  rw [jPlus_def, map_add, map_smul]
  have hcomb : ladderX₂End q s + Complex.I • ladderFEnd q s = ladderjPlusEnd := by
    have hcoef : Complex.I * -(Complex.I / 2) = 1 / 2 := by
      calc
        Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = -(-1) / 2 := by rw [Complex.I_mul_I]
        _ = 1 / 2 := by norm_num
    calc
      ladderX₂End q s + Complex.I • ladderFEnd q s
        = (1 / 2 : ℂ) • ladderjPlusEnd + (1 / 2 : ℂ) • ladderjMinusEnd q s +
            ((Complex.I * -(Complex.I / 2)) • ladderjPlusEnd -
              (Complex.I * -(Complex.I / 2)) • ladderjMinusEnd q s) := by
          simp only [ladderX₂End, ladderFEnd, smul_add, smul_sub, smul_smul]
      _ = ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • ladderjPlusEnd := by
          rw [hcoef, add_smul]
          abel
      _ = ladderjPlusEnd := by norm_num
  simp only [ladderRep, lift_X₂, lift_F, hcomb, ladderjPlusEnd_single]

/-- Action of `ladderRep q s jMinus` on the basis vector `Finsupp.single (n, m) 1`. -/
@[simp]
theorem ladderRep_jMinus_single (q s : ℂ) (n m : ℕ) :
    ladderRep q s jMinus (Finsupp.single (n, m) 1) =
      Finsupp.single (n, m + 1) 1 + ladderCoeff q s n m • Finsupp.single (n - 1, m) 1 := by
  rw [jMinus_def, map_sub, map_smul]
  have hcomb : ladderX₂End q s - Complex.I • ladderFEnd q s = ladderjMinusEnd q s := by
    have hcoef : Complex.I * -(Complex.I / 2) = 1 / 2 := by
      calc
        Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = -(-1) / 2 := by rw [Complex.I_mul_I]
        _ = 1 / 2 := by norm_num
    calc
      ladderX₂End q s - Complex.I • ladderFEnd q s
        = (1 / 2 : ℂ) • ladderjPlusEnd + (1 / 2 : ℂ) • ladderjMinusEnd q s -
            ((Complex.I * -(Complex.I / 2)) • ladderjPlusEnd -
              (Complex.I * -(Complex.I / 2)) • ladderjMinusEnd q s) := by
          simp only [ladderX₂End, ladderFEnd, smul_add, smul_sub, smul_smul]
      _ = ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • ladderjMinusEnd q s := by
          rw [hcoef, add_smul]
          abel
      _ = ladderjMinusEnd q s := by norm_num
  simp only [ladderRep, lift_X₂, lift_F, hcomb, ladderjMinusEnd_single]

/-- Action of `ladderRep q s X₂` on the basis vector `Finsupp.single (n, m) 1`. -/
theorem ladderRep_X₂_single (q s : ℂ) (n m : ℕ) :
    ladderRep q s X₂ (Finsupp.single (n, m) 1) =
      (1 / 2 : ℂ) • (Finsupp.single (n + 1, m) 1 + Finsupp.single (n, m + 1) 1 +
        ladderCoeff q s n m • Finsupp.single (n - 1, m) 1) := by
  rw [X₂_eq_half_jPlus_add_jMinus, map_smul, map_add]
  change (1 / 2 : ℂ) • (ladderRep q s jPlus (Finsupp.single (n, m) 1) +
      ladderRep q s jMinus (Finsupp.single (n, m) 1)) = _
  rw [ladderRep_jPlus_single, ladderRep_jMinus_single, add_assoc]

/-- Action of `ladderRep q s F` on the basis vector `Finsupp.single (n, m) 1`. -/
theorem ladderRep_F_single (q s : ℂ) (n m : ℕ) :
    ladderRep q s F (Finsupp.single (n, m) 1) =
      (-(Complex.I / 2)) • (Finsupp.single (n + 1, m) 1 -
        (Finsupp.single (n, m + 1) 1 + ladderCoeff q s n m • Finsupp.single (n - 1, m) 1)) := by
  rw [F_eq_neg_half_I_jPlus_sub_jMinus, map_smul, map_sub]
  change (-(Complex.I / 2)) • (ladderRep q s jPlus (Finsupp.single (n, m) 1) -
      ladderRep q s jMinus (Finsupp.single (n, m) 1)) = _
  rw [ladderRep_jPlus_single, ladderRep_jMinus_single]

/-- The highest-weight vector `Finsupp.single (0, 0) 1` is an `X₁`-eigenvector of eigenvalue `s`
under `ladderRep q s`. -/
theorem ladderRep_X₁_base (q s : ℂ) :
    ladderRep q s X₁ (Finsupp.single (0, 0) 1) = s • Finsupp.single (0, 0) 1 := by
  simp

/-- In `ladderRep q s`, the ladder monomial `(jPlus ^ n * jMinus ^ m)` acting on the
highest-weight vector `Finsupp.single (0, 0) 1` equals `Finsupp.single (n, m) 1`. -/
theorem ladderRep_kVec_eq_single (q s : ℂ) (n m : ℕ) :
    (ladderRep q s jPlus ^ n * ladderRep q s jMinus ^ m) (Finsupp.single (0, 0) 1) =
      Finsupp.single (n, m) 1 := by
  have hm : ∀ k : ℕ, (ladderRep q s jMinus ^ k) (Finsupp.single (0, 0) 1) =
      Finsupp.single (0, k) 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, ladderRep_jMinus_single]
      simp
  have hn : ∀ n : ℕ, (ladderRep q s jPlus ^ n) (Finsupp.single (0, m) 1) =
      Finsupp.single (n, m) 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, ladderRep_jPlus_single]
  rw [mul_apply_eq_comp, hm m, hn n]

end ConcreteLadderRep

section Errata

open DarbouxFourAlgebra

/-- Counterexample to the literal eigenvalue claim in Section 3.4 (Proposition on line 713 of
`arXiv:2302.11945v2`): in `ladderRep 1 2` on `(ℕ × ℕ) →₀ ℂ` with `Ψ = Finsupp.single (0, 0) 1`,
`X₂ Ψ` is not an `X₁`-eigenvector of eigenvalue `2 - 1`. -/
theorem erratum_darbouxFour_not_eigenvector :
    ladderRep 1 2 X₁ (ladderRep 1 2 X₂ (Finsupp.single (0, 0) 1)) ≠
      (2 - 1 : ℂ) • ladderRep 1 2 X₂ (Finsupp.single (0, 0) 1) := by
  intro h
  have h10 := congrArg (fun f : (ℕ × ℕ) →₀ ℂ ↦ f (1, 0)) h
  have hne : ((1, 0) : ℕ × ℕ) ≠ (0, 1) := by decide
  have hlhs : ladderRep 1 2 X₁ (ladderRep 1 2 X₂ (Finsupp.single (0, 0) 1)) (1, 0) =
      (2 - Complex.I) / 2 := by
    rw [ladderRep_X₂_single]
    simp only [ladderCoeff_zero, zero_smul, add_zero, map_smul, map_add, ladderRep_X₁_single,
      Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
    push_cast
    ring
  have hrhs : ((2 - 1 : ℂ) • ladderRep 1 2 X₂ (Finsupp.single (0, 0) 1)) (1, 0) = 1 / 2 := by
    rw [ladderRep_X₂_single]
    simp only [ladderCoeff_zero, zero_smul, add_zero, Finsupp.coe_smul, Finsupp.coe_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne]
    norm_num
  rw [hlhs, hrhs] at h10
  have him := congrArg Complex.im h10
  simp at him

/-- Stronger counterexample showing that in `ladderRep 1 2`, `X₂ (Finsupp.single (0, 0) 1)` is not
an eigenvector of `X₁` for any eigenvalue `μ : ℂ`. -/
theorem erratum_darbouxFour_X₂_not_eigenvector :
    ∀ μ : ℂ,
      ladderRep 1 2 X₁ (ladderRep 1 2 X₂ (Finsupp.single (0, 0) 1)) ≠
        μ • ladderRep 1 2 X₂ (Finsupp.single (0, 0) 1) := by
  intro μ h
  have h10 := congrArg (fun f : (ℕ × ℕ) →₀ ℂ ↦ f (1, 0)) h
  have h01 := congrArg (fun f : (ℕ × ℕ) →₀ ℂ ↦ f (0, 1)) h
  have hne1 : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
  have hne2 : ((1, 0) : ℕ × ℕ) ≠ (0, 1) := by decide
  rw [ladderRep_X₂_single] at h10 h01
  simp only [ladderCoeff_zero, zero_smul, add_zero, map_smul, map_add, ladderRep_X₁_single,
    Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2] at h10 h01
  push_cast at h10 h01
  have hμ1 : 2 - Complex.I = μ := by
    apply mul_left_cancel₀ (show (1 / 2 : ℂ) ≠ 0 by norm_num)
    linear_combination h10
  have hμ2 : 2 + Complex.I = μ := by
    apply mul_left_cancel₀ (show (1 / 2 : ℂ) ≠ 0 by norm_num)
    linear_combination h01
  have hI : (2 - Complex.I).im = (2 + Complex.I).im := congrArg Complex.im (hμ1.trans hμ2.symm)
  simp at hI
  linarith

/-- Jacobi-identity obstruction explaining why the eigenvalue assumption `X₁ (X₂^n F^m Ψ) =
(√s - (n + m)) X₂^n F^m Ψ` is incompatible with `eq:44`: in any associative `k`-algebra
(`Field k`, `CharZero k`), if `[x₁, x₂] = -x₂`, `[x₁, f] = -f`, and
`[x₂, f] = (4 : k) • x₁ ^ 3 + q • x₁`, then `(4 : k) • x₁ ^ 3 + q • x₁ = 0`. -/
theorem erratum_darbouxFour_paper_hypotheses_inconsistent {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {q : k} {x₁ x₂ f : A}
    (h₁₂ : x₁ * x₂ - x₂ * x₁ = -x₂)
    (h₁f : x₁ * f - f * x₁ = -f)
    (h₂f : x₂ * f - f * x₂ = (4 : k) • x₁ ^ 3 + q • x₁) :
    (4 : k) • x₁ ^ 3 + q • x₁ = 0 := by
  have hjac : x₁ * (x₂ * f - f * x₂) - (x₂ * f - f * x₂) * x₁ =
      ((x₁ * x₂ - x₂ * x₁) * f - f * (x₁ * x₂ - x₂ * x₁)) +
        (x₂ * (x₁ * f - f * x₁) - (x₁ * f - f * x₁) * x₂) := by
    noncomm_ring
  have hlhs : x₁ * (x₂ * f - f * x₂) - (x₂ * f - f * x₂) * x₁ = 0 := by
    rw [h₂f]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    have hx3 : x₁ * x₁ ^ 3 = x₁ ^ 3 * x₁ := by simp [pow_succ, mul_assoc]
    rw [hx3]
    abel
  have hrhs : ((x₁ * x₂ - x₂ * x₁) * f - f * (x₁ * x₂ - x₂ * x₁)) +
      (x₂ * (x₁ * f - f * x₁) - (x₁ * f - f * x₁) * x₂) =
      (-2 : k) • ((4 : k) • x₁ ^ 3 + q • x₁) := by
    rw [h₁₂, h₁f]
    have hneg2 : (-2 : k) • (x₂ * f - f * x₂) =
        ((-x₂ * f - f * (-x₂)) + (x₂ * (-f) - (-f) * x₂)) := by
      rw [show (-2 : k) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]
      noncomm_ring
    rw [← h₂f, hneg2]
  have hzero : (-2 : k) • ((4 : k) • x₁ ^ 3 + q • x₁) = 0 := by
    rw [← hrhs, ← hjac, hlhs]
  have hne : (-2 : k) ≠ 0 := neg_ne_zero.mpr two_ne_zero
  calc
    (4 : k) • x₁ ^ 3 + q • x₁
      = ((-2 : k)⁻¹ * (-2 : k)) • ((4 : k) • x₁ ^ 3 + q • x₁) := by
          rw [inv_mul_cancel₀ hne, one_smul]
    _ = (-2 : k)⁻¹ • ((-2 : k) • ((4 : k) • x₁ ^ 3 + q • x₁)) := by rw [smul_smul]
    _ = 0 := by rw [hzero, smul_zero]

/-- The literal Casimir expression $K_4 = -\frac{1}{2}\{X_2, F\} + X_1^4 + c X_1^2$ from
Section 3.4 (line 691 of `arXiv:2302.11945v2`, where $c = \beta E + 5 + 4 c_4$) over `[Field k]`. -/
@[expose] def paperCasimir {k : Type*} [Field k] {q : k} (c : k) : DarbouxFourAlgebra k q :=
  -(1 / 2 : k) • (X₂ * F + F * X₂) + X₁ ^ 4 + c • X₁ ^ 2

/-- Definitional equality for `paperCasimir`. -/
theorem paperCasimir_def {k : Type*} [Field k] {q : k} (c : k) :
    (paperCasimir c : DarbouxFourAlgebra k q) =
      -(1 / 2 : k) • (X₂ * F + F * X₂) + X₁ ^ 4 + c • X₁ ^ 2 :=
  rfl

/-- Counterexample showing that for every `c : ℂ`, `paperCasimir c` fails to commute with `X₁`
in the representation `ladderRep 1 2`. -/
theorem erratum_darbouxFour_paperCasimir_not_central (c : ℂ) :
    ladderRep 1 2 X₁ * ladderRep 1 2 (paperCasimir c) ≠
      ladderRep 1 2 (paperCasimir c) * ladderRep 1 2 X₁ := by
  have hcomm : (X₁ : DarbouxFourAlgebra ℂ 1) * paperCasimir c - paperCasimir c * X₁ =
      X₂ ^ 2 - F ^ 2 := by
    have h12 : (X₁ : DarbouxFourAlgebra ℂ 1) * X₂ = X₂ * X₁ + F :=
      eq_add_of_sub_eq' X₁_mul_X₂_sub
    have h1f : (X₁ : DarbouxFourAlgebra ℂ 1) * F = F * X₁ - X₂ := by
      calc (X₁ : DarbouxFourAlgebra ℂ 1) * F = (X₁ * F - F * X₁) + F * X₁ := by abel
        _ = -X₂ + F * X₁ := by rw [X₁_mul_F_sub (k := ℂ) (q := 1)]
        _ = F * X₁ - X₂ := by abel
    have hanti : (X₁ : DarbouxFourAlgebra ℂ 1) * (X₂ * F + F * X₂) -
        (X₂ * F + F * X₂) * X₁ = (-2 : ℂ) • (X₂ ^ 2 - F ^ 2) := by
      have h₂₁ : (X₂ : DarbouxFourAlgebra ℂ 1) * X₁ = X₁ * X₂ - F := by
        rw [h12]; noncomm_ring
      have hF₁ : (F : DarbouxFourAlgebra ℂ 1) * X₁ = X₁ * F + X₂ := by
        rw [h1f]; noncomm_ring
      have hterm1 : (X₁ : DarbouxFourAlgebra ℂ 1) * (X₂ * F) = X₂ * (X₁ * F) + F * F := by
        calc
          (X₁ : DarbouxFourAlgebra ℂ 1) * (X₂ * F) = (X₁ * X₂) * F := by noncomm_ring
          _ = (X₂ * X₁ + F) * F := by rw [h12]
          _ = X₂ * (X₁ * F) + F * F := by noncomm_ring
      have hterm2 : (X₁ : DarbouxFourAlgebra ℂ 1) * (F * X₂) = (F * X₁) * X₂ - X₂ * X₂ := by
        calc
          (X₁ : DarbouxFourAlgebra ℂ 1) * (F * X₂) = (X₁ * F) * X₂ := by noncomm_ring
          _ = (F * X₁ - X₂) * X₂ := by rw [h1f]
          _ = (F * X₁) * X₂ - X₂ * X₂ := by noncomm_ring
      have hterm3 : (X₂ : DarbouxFourAlgebra ℂ 1) * (F * X₁) = X₂ * (X₁ * F) + X₂ * X₂ := by
        rw [hF₁]; noncomm_ring
      have hterm4 : (F : DarbouxFourAlgebra ℂ 1) * (X₂ * X₁) = F * (X₁ * X₂) - F * F := by
        rw [h₂₁]; noncomm_ring
      have h2 : (-2 : ℂ) • ((X₂ : DarbouxFourAlgebra ℂ 1) ^ 2 - F ^ 2) =
          -(X₂ * X₂ - F * F + (X₂ * X₂ - F * F)) := by
        rw [show (-2 : ℂ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul, sq, sq]
      calc
        (X₁ : DarbouxFourAlgebra ℂ 1) * (X₂ * F + F * X₂) - (X₂ * F + F * X₂) * X₁
          = X₁ * (X₂ * F) + X₁ * (F * X₂) - X₂ * (F * X₁) - F * (X₂ * X₁) := by noncomm_ring
        _ = (X₂ * (X₁ * F) + F * F) + ((F * X₁) * X₂ - X₂ * X₂) -
              (X₂ * (X₁ * F) + X₂ * X₂) - (F * (X₁ * X₂) - F * F) := by
            rw [hterm1, hterm2, hterm3, hterm4]
        _ = -(X₂ * X₂ - F * F + (X₂ * X₂ - F * F)) := by noncomm_ring
        _ = (-2 : ℂ) • (X₂ ^ 2 - F ^ 2) := h2.symm
    have hpol : (X₁ : DarbouxFourAlgebra ℂ 1) * (X₁ ^ 4 + c • X₁ ^ 2) -
        (X₁ ^ 4 + c • X₁ ^ 2) * X₁ = 0 := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      have hx2 : (X₁ : DarbouxFourAlgebra ℂ 1) * X₁ ^ 2 = X₁ ^ 2 * X₁ := by simp [sq, mul_assoc]
      have hx4 : (X₁ : DarbouxFourAlgebra ℂ 1) * X₁ ^ 4 = X₁ ^ 4 * X₁ := by
        simp [pow_succ, mul_assoc]
      rw [hx2, hx4, sub_self]
    calc
      (X₁ : DarbouxFourAlgebra ℂ 1) * paperCasimir c - paperCasimir c * X₁
        = -(1 / 2 : ℂ) • (X₁ * (X₂ * F + F * X₂) - (X₂ * F + F * X₂) * X₁) +
            (X₁ * (X₁ ^ 4 + c • X₁ ^ 2) - (X₁ ^ 4 + c • X₁ ^ 2) * X₁) := by
          rw [paperCasimir_def]
          simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
            smul_sub, neg_smul]
          abel
      _ = -(1 / 2 : ℂ) • ((-2 : ℂ) • (X₂ ^ 2 - F ^ 2)) + 0 := by rw [hanti, hpol]
      _ = X₂ ^ 2 - F ^ 2 := by
          rw [add_zero, neg_smul, smul_smul]
          norm_num
  have hsq : (X₂ : DarbouxFourAlgebra ℂ 1) ^ 2 - F ^ 2 =
      (1 / 2 : ℂ) • ((jPlus : DarbouxFourAlgebra ℂ 1) ^ 2 + jMinus ^ 2) := by
    rw [X₂_eq_half_jPlus_add_jMinus, F_eq_neg_half_I_jPlus_sub_jMinus, sq, sq, sq, sq]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hc1 : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
    have hc2 : -(Complex.I / 2) * -(Complex.I / 2) = -(1 / 4 : ℂ) := by
      calc
        -(Complex.I / 2) * -(Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
        _ = (-1) / 4 := by rw [Complex.I_mul_I]
        _ = -(1 / 4) := by ring
    rw [hc1, hc2, neg_smul, sub_neg_eq_add, ← smul_add]
    have hid : ((jPlus : DarbouxFourAlgebra ℂ 1) + jMinus) * (jPlus + jMinus) +
        (jPlus - jMinus) * (jPlus - jMinus) =
        (2 : ℂ) • (jPlus * jPlus + jMinus * jMinus) := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      noncomm_ring
    rw [hid, smul_smul]
    norm_num
  intro heq
  have hzero : ladderRep 1 2 ((X₁ : DarbouxFourAlgebra ℂ 1) * paperCasimir c - paperCasimir c * X₁)
      (Finsupp.single (0, 0) 1) = 0 := by
    rw [map_sub, map_mul, map_mul, heq, sub_self]
    rfl
  rw [hcomm, hsq, map_smul, map_add, map_pow, map_pow] at hzero
  have h20 : ((1 / 2 : ℂ) • ((ladderRep 1 2 jPlus ^ 2) (Finsupp.single (0, 0) 1) +
      (ladderRep 1 2 jMinus ^ 2) (Finsupp.single (0, 0) 1))) (2, 0) = 0 :=
    congrArg (fun f : (ℕ × ℕ) →₀ ℂ ↦ f (2, 0)) hzero
  have hj2p : (ladderRep 1 2 jPlus ^ 2) (Finsupp.single (0, 0) 1) = Finsupp.single (2, 0) 1 := by
    simpa using ladderRep_kVec_eq_single 1 2 2 0
  have hj2m : (ladderRep 1 2 jMinus ^ 2) (Finsupp.single (0, 0) 1) = Finsupp.single (0, 2) 1 := by
    simpa using ladderRep_kVec_eq_single 1 2 0 2
  rw [hj2p, hj2m] at h20
  have hne : ((2, 0) : ℕ × ℕ) ≠ (0, 2) := by decide
  simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h20
  norm_num at h20

/-- For every `c : ℂ`, `paperCasimir c` does not belong to
`Subalgebra.center ℂ (DarbouxFourAlgebra ℂ 1)`. -/
theorem erratum_darbouxFour_paperCasimir_not_mem_center (c : ℂ) :
    (paperCasimir c : DarbouxFourAlgebra ℂ 1) ∉ Subalgebra.center ℂ (DarbouxFourAlgebra ℂ 1) := by
  intro hmem
  rw [Subalgebra.mem_center_iff] at hmem
  have hcomm := congrArg (ladderRep 1 2) (hmem X₁)
  rw [map_mul, map_mul] at hcomm
  exact erratum_darbouxFour_paperCasimir_not_central c hcomm

end Errata

end Papers.arxiv_2302_11945.DarbouxFour
