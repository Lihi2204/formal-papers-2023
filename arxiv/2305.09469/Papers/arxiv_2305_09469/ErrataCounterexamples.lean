module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.Cl03Coords
public import Papers.arxiv_2305_09469.Cl30Blades
public import Papers.arxiv_2305_09469.Cl21Cases
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Counterexamples and Refutations for Sections 2–4 Errata in `arXiv:2305.09469`

Formalizes compiling counterexamples on canonical `CliffordAlgebra (realCliffordForm p q)` and
`ℝ` carriers for the mathematical errata in Sections 2–4 of `arXiv:2305.09469` (Sections 5–8
appear in `ErrataSec5To8`):

* **Section 2.1 Eq. `(logFormulas)`** (`logarithm3D.tex:293`): `Commute A B` alone does not imply
  `log(A * B) = log(A) + log(B)` for either `log03Generic · 0 0` or `NormedSpace.log`.
* **Section 2.2 Eq. `(logSeries)`** (`logarithm3D.tex:309`): `detNorm rfl (A - 1) < 1` does not
  imply Mercator series convergence.
* **Section 2.3 Eq. `(441–447)`** (`logarithm3D.tex:442-443`): swapped `-π` / `+π` signs in the
  `x < 0` branches disagree with `Real.arctan2` and lines `432, 434`.
* **Section 3.1/3.2 footnotes & typos** (`logarithm3D.tex:505-506, 515-517, 579, 724, 743`):
  `1 + volI ≠ 0` has `detCoeff = 0` and lies outside `Set.range NormedSpace.exp`; `u₂³` typo in
  `unitVec03Paper`; spurious `+ e₃` in Example 4; `a₀ + a₁₂₃ = 8 ≠ 9` in Example 5.
* **Section 4 basis table** (`logarithm3D.tex:892-896`): `cl30ToCl12Paper` fails multiplicativity
  on `e₁ * e₁₂ = e₂`.
* **Section 4.1 Eq. `(log30GenericArctan)`** (`logarithm3D.tex:933-934`): negated second arctan
  argument fails `exp (log30Paper) = A` on `example7A`.
* **Section 4.2 Eq. `(log30AllI)` branch 1** (`logarithm3D.tex:1027`): `arctan(-a₋, a₊)` produces
  `-A ≠ A` on antipolar multivectors `e₁ ± e₂₃`.
* **Section 4.2 Example 9** (`logarithm3D.tex:1129-1141`): printed `(-6 + 13 I)` and missing `-π`
  fail `𝓝[>] 0` convergence to `example9A` for all integers `c₁, c₂`, plus stray `6(ba + cA)`.
* **Section 4.4 `RotorCl30`** (`logarithm3D.tex:1195-1197`): `0 ∉ Set.range exp` and branch 3
  `2π(c₁ + 1)I` exponentiates to `-a₀ ≠ a₀` when `a₀ < 0`.

## Main declarations

* `arctanPaper`, `unitVec03Paper`, `cl30ToCl12Paper`, `log30ArctanYPaper`, `log30Paper`,
  `example9LogRegPaper`: literal paper expressions exhibiting the printed errata.
* `erratum_sec2_1_logFormulas`, `erratum_sec2_2_logSeries`, `erratum_sec2_3_arctanPaper`,
  `erratum_sec3_footnotes_and_typos`, `erratum_sec4_cl30ToCl12Paper`,
  `erratum_sec4_1_log30GenericArctan`, `erratum_sec4_2_log30AllI_antipolar`,
  `erratum_sec4_2_example9`, `erratum_sec4_4_rotorCl30`: formal refutations on canonical carriers.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti Filter Topology
open scoped Quaternion

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

private theorem qsmul_eq_real_smul_e {p q : ℕ} (c : ℚ)
    (x : CliffordAlgebra (realCliffordForm p q)) : c • x = (c : ℝ) • x := rfl

private theorem c0_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff0 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a0 := by
  rw [Subsingleton.elim h1 h2, coeff0_ofCoeffs]
private theorem c1_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff1 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a1 := by
  rw [Subsingleton.elim h1 h2, coeff1_ofCoeffs]
private theorem c2_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff2 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a2 := by
  rw [Subsingleton.elim h1 h2, coeff2_ofCoeffs]
private theorem c3_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff3 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a3 := by
  rw [Subsingleton.elim h1 h2, coeff3_ofCoeffs]
private theorem c12_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff12 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a12 := by
  rw [Subsingleton.elim h1 h2, coeff12_ofCoeffs]
private theorem c13_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff13 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a13 := by
  rw [Subsingleton.elim h1 h2, coeff13_ofCoeffs]
private theorem c23_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff23 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a23 := by
  rw [Subsingleton.elim h1 h2, coeff23_ofCoeffs]
private theorem c123_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff123 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a123 := by
  rw [Subsingleton.elim h1 h2, coeff123_ofCoeffs]

private theorem norm_e1_cl03_le_one : ‖e1 (p := 0) (q := 3) rfl‖ ≤ 1 := by
  let Q := realCliffordForm 0 3; let bV := Pi.basisFun ℝ (Fin (0 + 3))
  let b := CliffordAlgebra.basis Q bV; let idx : Fin (0 + 3) := Fin.cast (rfl : 3 = 0 + 3) 0
  have hb := isOrthoᵢ_associated_realCliffordForm 0 3
  have hbv : e1 (p := 0) (q := 3) rfl = ι Q (bV idx) := by
    simp [e1_def, basisVec_def, bV, Q, idx, Pi.basisFun_apply]
  let c : Finset (Fin (0 + 3)) → ℝ := fun t ↦
    (-1 : ℝ) ^ (t.filter (· < idx)).card * if idx ∈ t then Q (bV idx) else 1
  have hc_abs : ∀ t, |c t| = 1 := fun t ↦ by
    have hsq : Q (bV idx) = realCliffordWeight 0 3 idx := by
      simp only [Q, bV, Pi.basisFun_apply, realCliffordForm_apply]
      rw [Finset.sum_eq_single idx (fun x _ hx ↦ by simp [hx])
        (fun hm ↦ absurd (Finset.mem_univ idx) hm)]; simp
    have hq : |Q (bV idx)| = 1 := by
      rw [hsq, realCliffordWeight_of_le (Nat.zero_le _)]; norm_num
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; split_ifs <;> simp [hq]
  rw [CliffordAlgebra.norm_def, Matrix.linfty_opNorm_def]; norm_cast
  refine Finset.sup_le fun i _ ↦ ?_
  have hentry : ∀ j : Finset (Fin (0 + 3)),
      ‖Algebra.leftMulMatrix b (e1 (p := 0) (q := 3) rfl) i j‖₊ =
        if j = symmDiff i {idx} then (1 : NNReal) else 0 := fun j ↦ by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hbv, CliffordAlgebra.ι_mul_basis hb idx j,
      map_smul, Finsupp.smul_apply, smul_eq_mul,
      show b.repr (b (symmDiff j {idx})) i = if symmDiff j {idx} = i then (1 : ℝ) else 0 by
        simp [Module.Basis.repr_self, Finsupp.single_apply]]
    have hij : symmDiff j {idx} = i ↔ j = symmDiff i {idx} :=
      ⟨by rintro rfl; ext x; simp, by rintro rfl; ext x; simp⟩
    by_cases h : j = symmDiff i {idx}
    · rw [h, show symmDiff (symmDiff i {idx}) {idx} = i by ext x; simp]
      simp only [↓reduceIte, mul_one]; apply NNReal.coe_injective
      rw [coe_nnNorm, Real.norm_eq_abs]; exact hc_abs (symmDiff i {idx})
    · simp [h, show ¬(symmDiff j {idx} = i) from fun hc ↦ h (hij.mp hc)]
  rw [Finset.sum_congr rfl fun j _ ↦ hentry j]; simp

private theorem not_summable_quat_of_normSq_ge
    (πq : CliffordAlgebra (realCliffordForm 0 3) →ₐ[ℝ] ℍ[ℝ])
    (x : CliffordAlgebra (realCliffordForm 0 3))
    {r : ℝ} (hr_def : Quaternion.normSq (πq (1 - x)) = r) (hr_lb : 11 / 10 ≤ r) :
    ¬ Summable (fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - x) ^ (j + 1)) := by
  intro hsum
  have htend0 : Tendsto (fun j : ℕ ↦ πq (((j + 1 : ℚ)⁻¹) • (1 - x) ^ (j + 1))) atTop (𝓝 0) :=
    (hsum.map πq.toAddMonoidHom πq.toLinearMap.continuous_of_finiteDimensional).tendsto_atTop_zero
  have htend_norm : Tendsto
      (fun j : ℕ ↦ Quaternion.normSq (πq (((j + 1 : ℚ)⁻¹) • (1 - x) ^ (j + 1))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      Quaternion.continuous_normSq.continuousAt.tendsto.comp htend0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend_norm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hquad : ∀ k : ℕ, 14 ≤ k → (64 : ℝ) * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have : (14 : ℝ) ≤ m := by exact_mod_cast hm
      rw [pow_succ (2 : ℝ)]; push_cast; nlinarith only [ih, this]
  let k := max N 14; let j := 8 * k - 1
  have hj_succ : j + 1 = 8 * k := by omega
  have hlt1 := hN j (by have : N ≤ k := le_max_left N 14; omega)
  have hterm : Quaternion.normSq (πq (((j + 1 : ℚ)⁻¹) • (1 - x) ^ (j + 1))) =
      ((j : ℝ) + 1)⁻¹ ^ 2 * r ^ (j + 1) := by
    rw [qsmul_eq_real_smul_e, map_smul, map_pow]; push_cast
    rw [Algebra.smul_def, map_mul, map_pow, hr_def]; simp [Quaternion.normSq_def']
  have hge1 : 1 ≤ ((j : ℝ) + 1)⁻¹ ^ 2 * r ^ (j + 1) := by
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hpow8 : (2 : ℝ) ≤ (11 / 10 : ℝ) ^ 8 := by norm_num
    have hk_sq_le : ((j : ℝ) + 1) ^ 2 ≤ r ^ (j + 1) := by
      rw [show (j : ℝ) + 1 = 8 * (k : ℝ) by exact_mod_cast hj_succ,
        show (8 * (k : ℝ)) ^ 2 = 64 * (k : ℝ) ^ 2 by ring]
      calc (64 : ℝ) * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := hquad k (le_max_right N 14)
        _ ≤ ((11 / 10 : ℝ) ^ 8) ^ k := by gcongr
        _ = (11 / 10 : ℝ) ^ (8 * k) := by rw [← pow_mul]
        _ ≤ r ^ (j + 1) := by rw [hj_succ]; gcongr
    calc (1 : ℝ) = ((j : ℝ) + 1)⁻¹ ^ 2 * ((j : ℝ) + 1) ^ 2 := by field_simp [hj_pos.ne']
      _ ≤ ((j : ℝ) + 1)⁻¹ ^ 2 * r ^ (j + 1) := by gcongr
  linarith only [hterm, hlt1, hge1]

/-! ### Section 2 Errata: Multiplication Law, Mercator Series, and `arctan2` -/

section Section2Errata

/-- **Section 2.1 Eq. `(logFormulas)` (`logarithm3D.tex:293`)**: commutativity `A * B = B * A`
does not imply `log(A * B) = log(A) + log(B)` for either the principal `Cl(0, 3)` logarithm
`log03Generic · 0 0` (`A = B = -3/5 + (4/5) e₁`) or Banach-algebra `NormedSpace.log`
(`B = 1/2 + (9/20) e₁`, where `‖B - 1‖ < 1` yet `log (B * B)` diverges to `0`). -/
theorem erratum_sec2_1_logFormulas :
    let A : CliffordAlgebra (realCliffordForm 0 3) :=
      (-3 / 5 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) + (4 / 5 : ℝ) • e1 rfl
    let B : CliffordAlgebra (realCliffordForm 0 3) :=
      (1 / 2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) + (9 / 20 : ℝ) • e1 rfl
    (Commute A A ∧ aPlus03 A ≠ 0 ∧ aMinus03 A ≠ 0 ∧
        aPlus03 (A * A) ≠ 0 ∧ aMinus03 (A * A) ≠ 0 ∧
        NormedSpace.exp (log03Generic A 0 0) = A ∧
        NormedSpace.exp (log03Generic (A * A) 0 0) = A * A ∧
        log03Generic (A * A) 0 0 ≠ log03Generic A 0 0 + log03Generic A 0 0) ∧
      (Commute B B ∧ B ∈ Metric.ball (1 : CliffordAlgebra (realCliffordForm 0 3)) 1 ∧
        NormedSpace.exp (NormedSpace.log B) = B ∧ NormedSpace.log B ≠ 0 ∧
        ¬ Summable (fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - B * B) ^ (j + 1)) ∧
        NormedSpace.log (B * B) ≠ NormedSpace.log B + NormedSpace.log B) := by
  intro A B
  have he1 : e1 (p := 0) (q := 3) rfl * e1 rfl = -1 := by
    rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
  have haPM : ∀ r s : ℝ,
      aPlus03 (ofCoeffs (p := 0) (q := 3) rfl r s 0 0 0 0 0 0) = |s| ∧
      aMinus03 (ofCoeffs (p := 0) (q := 3) rfl r s 0 0 0 0 0 0) = |s| := fun r s ↦
    ⟨by rw [aPlus03_def, aPlusSq03_eq]
        simp only [c3_ofC, c12_ofC, c2_ofC, c13_ofC, c1_ofC, c23_ofC]
        rw [show (0 - 0 : ℝ) ^ 2 + (0 + 0) ^ 2 + (s - 0) ^ 2 = s ^ 2 by ring,
          Real.sqrt_sq_eq_abs],
     by rw [aMinus03_def, aMinusSq03_eq]
        simp only [c3_ofC, c12_ofC, c2_ofC, c13_ofC, c1_ofC, c23_ofC]
        rw [show (0 + 0 : ℝ) ^ 2 + (0 - 0) ^ 2 + (s + 0) ^ 2 = s ^ 2 by ring,
          Real.sqrt_sq_eq_abs]⟩
  have hA_coe : A = ofCoeffs rfl (-3 / 5) (4 / 5) 0 0 0 0 0 0 := by
    simp [A, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  have hAA_coe : A * A = ofCoeffs rfl (-7 / 25) (-24 / 25) 0 0 0 0 0 0 := by
    have hAA : A * A = (-7 / 25 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
        (-24 / 25 : ℝ) • e1 rfl := by
      dsimp [A]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        he1, smul_neg]; module
    rw [hAA]; simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  have hapA : aPlus03 A = 4 / 5 := by rw [hA_coe, (haPM _ _).1, abs_of_pos (by norm_num)]
  have hamA : aMinus03 A = 4 / 5 := by rw [hA_coe, (haPM _ _).2, abs_of_pos (by norm_num)]
  have hapAA : aPlus03 (A * A) = 24 / 25 := by rw [hAA_coe, (haPM _ _).1]; norm_num
  have hamAA : aMinus03 (A * A) = 24 / 25 := by rw [hAA_coe, (haPM _ _).2]; norm_num
  have hc1A_pos : 0 < coeff1 rfl (log03Generic A 0 0) := by
    rw [← log03Coord_eq_log03Generic, log03Coord_def]; dsimp only; rw [hA_coe]
    simp only [c0_ofC, c1_ofC, c23_ofC, c123_ofC, add_zero, sub_zero]
    rw [← hA_coe, hapA, hamA,
      show (1 / 2 : ℝ) * (4 / 5 * (Real.arctan2 (4 / 5) (-3 / 5) / (4 / 5)) +
          4 / 5 * (Real.arctan2 (4 / 5) (-3 / 5) / (4 / 5))) =
        Real.arctan2 (4 / 5) (-3 / 5) by ring,
      arctan2_of_neg_of_nonneg (by norm_num) (by norm_num)]
    linarith only [Real.neg_pi_div_two_lt_arctan ((4 / 5 : ℝ) / (-3 / 5)), Real.pi_pos]
  have hc1AA_neg : coeff1 rfl (log03Generic (A * A) 0 0) < 0 := by
    rw [← log03Coord_eq_log03Generic, log03Coord_def]; dsimp only; rw [hAA_coe]
    simp only [c0_ofC, c1_ofC, c23_ofC, c123_ofC, add_zero, sub_zero]
    rw [← hAA_coe, hapAA, hamAA,
      show (1 / 2 : ℝ) * (-24 / 25 * (Real.arctan2 (24 / 25) (-7 / 25) / (24 / 25)) +
          -24 / 25 * (Real.arctan2 (24 / 25) (-7 / 25) / (24 / 25))) =
        -Real.arctan2 (24 / 25) (-7 / 25) by ring,
      arctan2_of_neg_of_nonneg (by norm_num) (by norm_num)]
    linarith only [Real.neg_pi_div_two_lt_arctan ((24 / 25 : ℝ) / (-7 / 25)), Real.pi_pos]
  have hlogA_neq : log03Generic (A * A) 0 0 ≠ log03Generic A 0 0 + log03Generic A 0 0 := by
    intro h; have h1 := congrArg (coeff1 rfl) h; rw [map_add] at h1
    linarith only [h1, hc1A_pos, hc1AA_neg]
  have hB_ball : B ∈ Metric.ball (1 : CliffordAlgebra (realCliffordForm 0 3)) 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : B - 1 = (-1 / 2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
        (9 / 20 : ℝ) • e1 rfl := by dsimp [B]; module
    have he1_le := norm_e1_cl03_le_one
    calc ‖B - 1‖ ≤ ‖(-1 / 2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3))‖ +
          ‖(9 / 20 : ℝ) • e1 rfl‖ := hsub ▸ norm_add_le _ _
      _ = 1 / 2 + (9 / 20 : ℝ) * ‖e1 (p := 0) (q := 3) rfl‖ := by
          rw [norm_smul, norm_smul, norm_one, mul_one]; norm_num
      _ ≤ 1 / 2 + (9 / 20) * 1 := by gcongr
      _ < 1 := by norm_num
  have hexp_B := NormedSpace.exp_log_of_mem_ball hB_ball
  have hlogB_ne : NormedSpace.log B ≠ 0 := fun h0 ↦ by
    have h1 : B = 1 := by rw [← hexp_B, h0, NormedSpace.exp_zero]
    rw [show B = ofCoeffs rfl (1 / 2) (9 / 20) 0 0 0 0 0 0 by
        simp [B, ofCoeffs_def, Algebra.algebraMap_eq_smul_one],
      show (1 : CliffordAlgebra (realCliffordForm 0 3)) = ofCoeffs rfl 1 0 0 0 0 0 0 0 by
        simp [ofCoeffs_def], ofCoeffs_inj] at h1; norm_num at h1
  let π₁ : CliffordAlgebra (realCliffordForm 0 3) →ₐ[ℝ] ℍ[ℝ] :=
    (AlgHom.fst ℝ ℍ[ℝ] ℍ[ℝ]).comp cl03EquivQuatProd.toAlgHom
  have hπ_val : π₁ (1 - B * B) = (⟨381 / 400, -9 / 20, 0, 0⟩ : ℍ[ℝ]) := by
    have hBB : B * B = (19 / 400 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
        (9 / 20 : ℝ) • e1 rfl := by
      dsimp [B]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        he1, smul_neg]; module
    have h1BB : 1 - B * B = (381 / 400 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
        (-9 / 20 : ℝ) • e1 rfl := by rw [hBB]; module
    change (cl03EquivQuatProd (1 - B * B)).1 = _
    rw [h1BB]; simp only [map_add, map_smul, map_one, cl03EquivQuatProd_e1, Prod.fst_add,
      Prod.smul_fst, Prod.fst_one]; ext <;> simp
  have hnsum_BB := not_summable_quat_of_normSq_ge π₁ (B * B)
    (by rw [hπ_val]) (by simp [Quaternion.normSq_def']; norm_num)
  have hlogBB_eq_zero : NormedSpace.log (B * B) = 0 := by
    rw [NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow, tsum_eq_zero_of_not_summable, neg_zero]
    intro h; apply hnsum_BB; refine h.congr fun j ↦ ?_
    rw [Algebra.smul_def, qsmul_eq_real_smul_e, IsScalarTower.algebraMap_apply ℚ ℝ,
      ← Algebra.smul_def]; rfl
  exact ⟨⟨Commute.refl A, by rw [hapA]; norm_num, by rw [hamA]; norm_num,
      by rw [hapAA]; norm_num, by rw [hamAA]; norm_num,
      theoremCl03_generic A (by rw [hapA]; norm_num) (by rw [hamA]; norm_num) 0 0,
      theoremCl03_generic (A * A) (by rw [hapAA]; norm_num) (by rw [hamAA]; norm_num) 0 0,
      hlogA_neq⟩,
    ⟨Commute.refl B, hB_ball, hexp_B, hlogB_ne, hnsum_BB, by
      rw [hlogBB_eq_zero, ← two_smul ℝ (NormedSpace.log B)]
      exact Ne.symm (smul_ne_zero (by norm_num) hlogB_ne)⟩⟩

/-- **Section 2.2 Eq. `(logSeries)` (`logarithm3D.tex:309`)**: determinant norm
`detNorm (A - 1) < 1` is insufficient for Mercator series convergence; `A = 41/20 + (19/20) I`
in `Cl(0, 3)` has `detNorm (A - 1) = 1 / √5 < 1`, yet both forms of the series diverge. -/
theorem erratum_sec2_2_logSeries :
    let A : CliffordAlgebra (realCliffordForm 0 3) :=
      ofCoeffs rfl (41 / 20) 0 0 0 0 0 0 (19 / 20)
    detNorm rfl (A - 1) = 1 / Real.sqrt 5 ∧ detNorm rfl (A - 1) < 1 ∧
      ¬ Summable (fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1)) ∧
      ¬ Summable (fun j : ℕ ↦ ((-1 : ℝ) ^ j / ((j : ℝ) + 1)) • (A - 1) ^ (j + 1)) := by
  intro A
  have hA1 : A - 1 = ofCoeffs rfl (21 / 20) 0 0 0 0 0 0 (19 / 20) := by
    simp only [A, ofCoeffs_def, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]; module
  have hdet_eq : detCoeff rfl (A - 1) = 1 / 25 := by
    rw [cl03_detCoeff_eq_normSq_mul, cl03_equiv_coeffs, hA1]
    simp only [c0_ofC, c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC, c123_ofC,
      Quaternion.normSq_def']; norm_num
  have hdetNorm : detNorm rfl (A - 1) = 1 / Real.sqrt 5 := by
    rw [detNorm_def, hdet_eq, abs_of_pos (by positivity), one_div, Real.inv_rpow (by norm_num),
      show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (5 : ℝ) 2,
      ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, one_div]
  have hdet_lt : detNorm rfl (A - 1) < 1 := by
    rw [hdetNorm, div_lt_one (by positivity), Real.lt_sqrt (by norm_num)]; norm_num
  let π₂ : CliffordAlgebra (realCliffordForm 0 3) →ₐ[ℝ] ℍ[ℝ] :=
    (AlgHom.snd ℝ ℍ[ℝ] ℍ[ℝ]).comp cl03EquivQuatProd.toAlgHom
  have hπ2_val : π₂ (1 - A) = (⟨-2, 0, 0, 0⟩ : ℍ[ℝ]) := by
    have h1A : 1 - A = (-21 / 20 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
        (-19 / 20 : ℝ) • volI rfl := by
      simp only [A, ofCoeffs_def, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]; module
    change (cl03EquivQuatProd (1 - A)).2 = _
    rw [h1A]; simp only [map_add, map_smul, map_one, cl03EquivQuatProd_volI, Prod.snd_add,
      Prod.smul_snd, Prod.snd_one]; ext <;> simp; norm_num
  have hnsum1 := not_summable_quat_of_normSq_ge π₂ A
    (by rw [hπ2_val]) (by simp [Quaternion.normSq_def']; norm_num)
  refine ⟨hdetNorm, hdet_lt, hnsum1, fun hsum ↦ hnsum1 <| hsum.neg.congr fun j ↦ ?_⟩
  rw [qsmul_eq_real_smul_e, show 1 - A = (-1 : ℝ) • (A - 1) by simp [neg_smul],
    smul_pow, ← neg_smul, smul_smul]
  congr 1; push_cast; rw [pow_succ]; ring

/-- Paper's piecewise double-argument arctangent from Eq. `(441–447)` (`logarithm3D.tex:441-447`),
with the printed `-π` and `+π` signs in the `x < 0` branches. -/
noncomputable def arctanPaper (x y : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y / x)
  else if x < 0 then
    if 0 ≤ y then Real.arctan (y / x) - Real.pi else Real.arctan (y / x) + Real.pi
  else if 0 < y then Real.pi / 2 else if y < 0 then -(Real.pi / 2) else 0

/-- Definitional unfolding of `arctanPaper`. -/
theorem arctanPaper_def (x y : ℝ) :
    arctanPaper x y =
      if 0 < x then Real.arctan (y / x)
      else if x < 0 then
        if 0 ≤ y then Real.arctan (y / x) - Real.pi else Real.arctan (y / x) + Real.pi
      else if 0 < y then Real.pi / 2 else if y < 0 then -(Real.pi / 2) else 0 := (rfl)

/-- **Section 2.3 Eq. `(441–447)` (`logarithm3D.tex:442-443`)**: `arctanPaper` disagrees with
`Real.arctan2` (and lines `432, 434`) on `(-17, 10)` and `(-17, -10)`. -/
theorem erratum_sec2_3_arctanPaper :
    arctanPaper (-17) 10 = -(Real.pi + Real.arctan (10 / 17)) ∧
      arctanPaper (-17) 10 ≠ Real.arctan2 10 (-17) ∧
      arctanPaper (-17) (-10) = Real.pi + Real.arctan (10 / 17) ∧
      arctanPaper (-17) (-10) ≠ Real.arctan2 (-10) (-17) := by
  have h1 : arctanPaper (-17) 10 = -(Real.pi + Real.arctan (10 / 17)) := by
    rw [arctanPaper_def]; simp only [show ¬ ((0 : ℝ) < -17) by norm_num,
      show (-17 : ℝ) < 0 by norm_num, show (0 : ℝ) ≤ 10 by norm_num, ↓reduceIte,
      show (10 : ℝ) / -17 = -(10 / 17) by ring, Real.arctan_neg]; ring
  have h2 : arctanPaper (-17) (-10) = Real.pi + Real.arctan (10 / 17) := by
    rw [arctanPaper_def]; simp only [show ¬ ((0 : ℝ) < -17) by norm_num,
      show (-17 : ℝ) < 0 by norm_num, show ¬ ((0 : ℝ) ≤ -10) by norm_num, ↓reduceIte,
      show (-10 : ℝ) / -17 = 10 / 17 by ring]; ring
  obtain ⟨_, hq2, _, hq3⟩ := arctan2_examples_mathematica
  exact ⟨h1, fun h ↦ by linarith only [Real.pi_pos, h.symm.trans h1, hq2],
    h2, fun h ↦ by linarith only [Real.pi_pos, h.symm.trans h2, hq3]⟩

end Section2Errata

/-! ### Section 3 Errata: Zero-Divisors, `u₂³` Typo, and Examples 4–5 -/

section Section3Errata

/-- Paper's unit-vector formula (`logarithm3D.tex:579`) with the `u₂³` exponent typo in the
denominator. -/
noncomputable def unitVec03Paper (u1 u2 u3 : ℝ) : CliffordAlgebra (realCliffordForm 0 3) :=
  (Real.sqrt (u1 ^ 2 + u2 ^ 2 + u2 ^ 3))⁻¹ •
    (u1 • e1 rfl + u2 • e2 rfl + u3 • e3 rfl)

/-- Definitional unfolding of `unitVec03Paper`. -/
theorem unitVec03Paper_def (u1 u2 u3 : ℝ) :
    unitVec03Paper u1 u2 u3 =
      (Real.sqrt (u1 ^ 2 + u2 ^ 2 + u2 ^ 3))⁻¹ •
        (u1 • e1 rfl + u2 • e2 rfl + u3 • e3 rfl) := (rfl)

/-- **Section 3.1/3.2 footnotes & typos (`logarithm3D.tex:505-506, 515-517, 579, 724, 743`)**:
`1 + volI` in `Cl(0, 3)` is nonzero with `detCoeff = 0` and admits no logarithm;
`unitVec03Paper 1 2 3` does not square to `-1`; Example 4's `(1 + I)(ba + e₃ + cA)` is nonzero;
Example 5's `a₀ + a₁₂₃` equals `8`, not `9`. -/
theorem erratum_sec3_footnotes_and_typos :
    let z : CliffordAlgebra (realCliffordForm 0 3) := 1 + volI rfl
    let ex4A : CliffordAlgebra (realCliffordForm 0 3) := ofCoeffs rfl 1 3 (-2) 1 1 2 3 7
    let ex5A : CliffordAlgebra (realCliffordForm 0 3) := ofCoeffs rfl 1 (-3) 2 (-1) 1 2 3 7
    (z ≠ 0 ∧ detCoeff rfl z = 0 ∧ z ∉ Set.range NormedSpace.exp) ∧
      unitVec03Paper 1 2 3 * unitVec03Paper 1 2 3 ≠ -1 ∧
      (1 + volI rfl) * (vbvPart rfl ex4A + e3 rfl) ≠ 0 ∧
      coeff0 rfl ex5A + coeff123 rfl ex5A ≠ 9 := by
  intro z ex4A ex5A
  refine ⟨one_add_volI_cl03_notMem_range_exp, fun hneg ↦ ?_, fun hzero ↦ ?_, ?_⟩
  · have hmul : ofCoeffs (p := 0) (q := 3) rfl 0 1 2 3 0 0 0 0 *
        ofCoeffs rfl 0 1 2 3 0 0 0 0 =
        (-(14 : ℝ)) • (1 : CliffordAlgebra (realCliffordForm 0 3)) := by
      apply cl03EquivQuatProd.injective
      simp only [ofCoeffs_def, map_add, map_smul, map_mul, map_one, map_zero,
        cl03EquivQuatProd_e1, cl03EquivQuatProd_e2, cl03EquivQuatProd_e3]
      ext <;> simp <;> norm_num
    have hsq : unitVec03Paper 1 2 3 * unitVec03Paper 1 2 3 =
        (-(14 / 13 : ℝ)) • (1 : CliffordAlgebra (realCliffordForm 0 3)) := by
      rw [unitVec03Paper_def, smul_mul_assoc, mul_smul_comm, smul_smul,
        show (1 : ℝ) • e1 (p := 0) (q := 3) rfl + (2 : ℝ) • e2 rfl + (3 : ℝ) • e3 rfl =
          ofCoeffs rfl 0 1 2 3 0 0 0 0 by simp [ofCoeffs_def], hmul, smul_smul]
      congr 1; field_simp [show Real.sqrt ((1 : ℝ) ^ 2 + 2 ^ 2 + 2 ^ 3) ≠ 0 by positivity]
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, show (-(14 / 13 : ℝ)) • (1 : CliffordAlgebra (realCliffordForm 0 3)) =
        ofCoeffs rfl (-(14 / 13)) 0 0 0 0 0 0 0 by
          simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one],
      show (-1 : CliffordAlgebra (realCliffordForm 0 3)) = ofCoeffs rfl (-1) 0 0 0 0 0 0 0 by
        simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one], ofCoeffs_inj] at hneg
    norm_num at hneg
  · have hap0 : aPlus03 ex4A = 0 := by
      rw [aPlus03_def, aPlusSq03_eq]
      simp only [ex4A, c3_ofC, c12_ofC, c2_ofC, c13_ofC, c1_ofC, c23_ofC]; norm_num
    have hkill := (aPlus03_eq_zero_iff ex4A).mp hap0
    have hve3 : volI (p := 0) (q := 3) rfl * e3 rfl = -e12 rfl := by
      rw [volI_mul_e3 rfl, sigWeight_of_le rfl (by decide), neg_one_smul]
    have hterm : (1 + volI (p := 0) (q := 3) rfl) * (vbvPart rfl ex4A + e3 rfl) =
        ofCoeffs rfl 0 0 0 1 (-1) 0 0 0 := by
      calc (1 + volI (p := 0) (q := 3) rfl) * (vbvPart rfl ex4A + e3 rfl)
          = (1 + volI rfl) * vbvPart rfl ex4A + (1 + volI rfl) * e3 rfl := mul_add _ _ _
        _ = 0 + (e3 rfl + (-e12 rfl)) := by rw [hkill, add_mul, one_mul, hve3]
        _ = ofCoeffs rfl 0 0 0 1 (-1) 0 0 0 := by simp [ofCoeffs_def]
    have hc3 := congrArg (coeff3 rfl) (hterm.symm.trans hzero)
    rw [coeff3_ofCoeffs, map_zero] at hc3; norm_num at hc3
  · simp only [ex5A, c0_ofC, c123_ofC]; norm_num

end Section3Errata

/-! ### Section 4 Errata: Basis Table, `log30GenericArctan`, Antipolar, Ex 9, `RotorCl30` -/

section Section4Errata

/-- Paper's printed linear map `Cl(3, 0) →ₗ[ℝ] Cl(1, 2)` from Section 4
(`logarithm3D.tex:892-896`): `{1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, I} ↦
{1, -e₁, -e₁₂, -e₁₃, -e₂, -e₃, e₂₃, -I}`. -/
noncomputable def cl30ToCl12Paper :
    CliffordAlgebra (realCliffordForm 3 0) →ₗ[ℝ] CliffordAlgebra (realCliffordForm 1 2) where
  toFun A := ofCoeffs rfl (coeff0 rfl A) (-coeff1 rfl A) (-coeff12 rfl A)
    (-coeff13 rfl A) (-coeff2 rfl A) (-coeff3 rfl A) (coeff23 rfl A) (-coeff123 rfl A)
  map_add' A B := by simp only [map_add, neg_add, ofCoeffs_def, add_smul]; abel
  map_smul' r A := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_neg, ofCoeffs_def,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]

/-- Definitional unfolding of `cl30ToCl12Paper`. -/
theorem cl30ToCl12Paper_def (A : CliffordAlgebra (realCliffordForm 3 0)) :
    cl30ToCl12Paper A =
      ofCoeffs rfl (coeff0 rfl A) (-coeff1 rfl A) (-coeff12 rfl A)
        (-coeff13 rfl A) (-coeff2 rfl A) (-coeff3 rfl A) (coeff23 rfl A)
        (-coeff123 rfl A) := (rfl)

/-- **Section 4 basis correspondence (`logarithm3D.tex:892-896`)**: `cl30ToCl12Paper` fails
multiplicativity on `e₁ * e₁₂ = e₂`, yielding `-e₁₂ ≠ e₁₂`. -/
theorem erratum_sec4_cl30ToCl12Paper :
    cl30ToCl12Paper (e1 rfl * e12 rfl) ≠
      cl30ToCl12Paper (e1 rfl) * cl30ToCl12Paper (e12 rfl) := by
  have hmap : ∀ a1 a2 a12 : ℝ,
      cl30ToCl12Paper (ofCoeffs rfl 0 a1 a2 0 a12 0 0 0) =
        ofCoeffs rfl 0 (-a1) (-a12) 0 (-a2) 0 0 0 := fun a1 a2 a12 ↦ by
    rw [cl30ToCl12Paper_def]
    simp only [c0_ofC, c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC, c123_ofC, neg_zero]
  have hlhs : cl30ToCl12Paper (e1 rfl * e12 rfl) = -e12 (p := 1) (q := 2) rfl := by
    rw [e1_mul_e12 rfl, sigWeight_of_lt rfl (by decide), one_smul,
      show e2 (p := 3) (q := 0) rfl = ofCoeffs rfl 0 0 1 0 0 0 0 0 by simp [ofCoeffs_def], hmap]
    simp [ofCoeffs_def]
  have h1 : cl30ToCl12Paper (e1 rfl) = -e1 (p := 1) (q := 2) rfl := by
    rw [show e1 (p := 3) (q := 0) rfl = ofCoeffs rfl 0 1 0 0 0 0 0 0 by simp [ofCoeffs_def], hmap]
    simp [ofCoeffs_def]
  have h12 : cl30ToCl12Paper (e12 rfl) = -e2 (p := 1) (q := 2) rfl := by
    rw [show e12 (p := 3) (q := 0) rfl = ofCoeffs rfl 0 0 0 0 1 0 0 0 by
      simp [ofCoeffs_def], hmap]
    simp [ofCoeffs_def]
  rw [hlhs, h1, h12, neg_mul_neg, ← e12_def rfl]; intro h
  have hc := congrArg (coeff12 (p := 1) (q := 2) rfl) h
  rw [map_neg, show e12 (p := 1) (q := 2) rfl = ofCoeffs rfl 0 0 0 0 1 0 0 0 by
    simp [ofCoeffs_def], coeff12_ofCoeffs] at hc; norm_num at hc

/-- Paper's negated second arctangent argument in Eq. `(log30GenericArctan)`
(`logarithm3D.tex:933-934`). -/
noncomputable def log30ArctanYPaper {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (aPlus30 hpq A - coeff0 hpq A) * (aMinus30 hpq A + coeff123 hpq A) -
    (aPlus30 hpq A + coeff0 hpq A) * (aMinus30 hpq A - coeff123 hpq A)

/-- Definitional unfolding of `log30ArctanYPaper`. -/
theorem log30ArctanYPaper_def {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    log30ArctanYPaper hpq A =
      (aPlus30 hpq A - coeff0 hpq A) * (aMinus30 hpq A + coeff123 hpq A) -
        (aPlus30 hpq A + coeff0 hpq A) * (aMinus30 hpq A - coeff123 hpq A) := (rfl)

/-- Paper's generic `Cl(3, 0)` / `Cl(1, 2)` logarithm formula from Theorem `theoremCl30`
(`logarithm3D.tex:915-944`), using `log30ArctanYPaper`. -/
noncomputable def log30Paper {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm p q) :=
  log30GenericS hpq A + log30GenericLog hpq A +
    ((1 / 2 : ℝ) * Real.arctan2 (log30ArctanYPaper hpq A) (log30ArctanX hpq A) +
      2 * Real.pi * (c1 : ℝ)) • (volI hpq * unitVbv30 hpq A) +
    log30GenericI hpq A c2

/-- Definitional unfolding of `log30Paper`. -/
theorem log30Paper_def {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    log30Paper hpq A c1 c2 =
      log30GenericS hpq A + log30GenericLog hpq A +
        ((1 / 2 : ℝ) * Real.arctan2 (log30ArctanYPaper hpq A) (log30ArctanX hpq A) +
          2 * Real.pi * (c1 : ℝ)) • (volI hpq * unitVbv30 hpq A) +
        log30GenericI hpq A c2 := (rfl)

/-- **Section 4.1 Eq. `(log30GenericArctan)` (`logarithm3D.tex:933-934`)**: the paper's sign
error fails `exp (log30Paper) = example7A`. -/
theorem erratum_sec4_1_log30GenericArctan :
    NormedSpace.exp (log30Paper rfl example7A 0 0) ≠ example7A := by
  obtain ⟨haP, haM, _, _, _, hIu⟩ := example7A_invariants
  have hax : log30ArctanX rfl example7A = 11 := by
    rw [log30ArctanX_def, haP, haM, example7A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hay_p : log30ArctanYPaper rfl example7A = -2 := by
    rw [log30ArctanYPaper_def, haP, haM, example7A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]
    norm_num
  have hay : log30ArctanY rfl example7A = 2 := by
    rw [log30ArctanY_def, haP, haM, example7A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have harc_p : Real.arctan2 (log30ArctanYPaper rfl example7A)
      (log30ArctanX rfl example7A) = -Real.arctan (2 / 11) := by
    rw [hax, hay_p, Real.arctan2_of_pos (by norm_num),
      show (-2 : ℝ) / 11 = -(2 / 11) by ring, Real.arctan_neg]
  have harc_c : Real.arctan2 (log30ArctanY rfl example7A)
      (log30ArctanX rfl example7A) = Real.arctan (2 / 11) := by
    rw [hax, hay, Real.arctan2_of_pos (by norm_num)]
  have hdiff : log30Paper rfl example7A 0 0 =
      example7Log 0 0 + (-Real.arctan (2 / 11)) • e23 rfl := by
    rw [example7Log_eq_log30Generic, log30Paper_def, log30Generic_def,
      log30GenericArctan_def, hIu, harc_p, harc_c]
    simp only [Int.cast_zero, mul_zero, add_zero, neg_zero]
    rw [show ((1 / 2 : ℝ) * -Real.arctan (2 / 11)) • e23 (p := 3) (q := 0) rfl =
      ((1 / 2 : ℝ) * Real.arctan (2 / 11)) • e23 rfl + (-Real.arctan (2 / 11)) • e23 rfl by
        rw [← add_smul]; congr 1; ring]; abel
  have hcomm : Commute (example7Log 0 0) ((-Real.arctan (2 / 11)) • e23 rfl) := by
    have hce1 : Commute (e1 (p := 3) (q := 0) rfl) (e23 rfl) :=
      (e1_mul_e23 rfl).trans (e23_mul_e1 rfl).symm
    rw [example7Log_def]; simp only [Int.cast_zero, zero_smul, sub_zero, smul_zero, add_zero]
    exact (((((Commute.one_left _).smul_left _).sub_left hce1).smul_left _).add_left
      ((Commute.refl _).smul_left _)).add_left ((commute_volI rfl _).smul_left _) |>.smul_right _
  intro hexp
  rw [hdiff, NormedSpace.exp_add_of_commute hcomm, example7_cl30 0 0] at hexp
  have h1 : NormedSpace.exp ((-Real.arctan (2 / 11)) • e23 (p := 3) (q := 0) rfl) = 1 := by
    have hmul := congrArg (NormedSpace.exp (-example7Log 0 0) * ·) hexp
    rwa [← mul_assoc, exp_neg_mul_eq_one (example7_cl30 0 0), one_mul] at hmul
  rw [exp_smul_of_sq_eq_neg_one (e23_sq_neg_one rfl hI_30)] at h1
  have hc23 := congrArg (coeff23 (p := 3) (q := 0) rfl) h1
  rw [show Real.cos (-Real.arctan (2 / 11)) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      Real.sin (-Real.arctan (2 / 11)) • e23 rfl =
    ofCoeffs rfl (Real.cos (-Real.arctan (2 / 11))) 0 0 0 0 0
      (Real.sin (-Real.arctan (2 / 11))) 0 by
        simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one],
    show (1 : CliffordAlgebra (realCliffordForm 3 0)) = ofCoeffs rfl 1 0 0 0 0 0 0 0 by
      simp [ofCoeffs_def], coeff23_ofCoeffs, coeff23_ofCoeffs, Real.sin_neg] at hc23
  have hsin_pos : 0 < Real.sin (Real.arctan (2 / 11)) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arctan_pos.mpr (by norm_num))
      ((Real.arctan_lt_pi_div_two _).trans (by linarith only [Real.pi_pos]))
  linarith only [hc23, hsin_pos]

private lemma antipolar_ex_invariants (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let A : CliffordAlgebra (realCliffordForm 3 0) := ofCoeffs rfl 0 1 0 0 0 0 s 0
    aPlus30 rfl A = 1 ∧ aMinus30 rfl A = s ∧
      kPlusSq30 rfl A = 2 ∧ kMinusSq30 rfl A = 2 ∧
      log30BisectorX rfl A = 0 ∧ log30BisectorY rfl A = 0 := by
  intro A
  have hw : ∀ k : Fin 3, sigWeight 3 0 rfl k = 1 := fun k ↦ sigWeight_of_lt rfl (by omega)
  have hd : dotPart rfl A = 0 := by
    dsimp [A]; rw [dotPart_eq]
    simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC, hw]
    rcases hs with rfl | rfl <;> norm_num
  have hwedge : wedgeScalar rfl A = s := by
    dsimp [A]; rw [wedgeScalar_def]
    simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC]; ring
  have hw_ne : (2 : ℝ) * s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsq4 : Real.sqrt ((0 : ℝ) ^ 2 + (2 * s) ^ 2) = 2 := by
    rw [show (0 : ℝ) ^ 2 + (2 * s) ^ 2 = 2 ^ 2 by rcases hs with rfl | rfl <;> norm_num,
      Real.sqrt_sq (by norm_num)]
  have haP : aPlus30 rfl A = 1 := by
    rw [aPlus30_def]; dsimp only; rw [hd, hwedge]; simp only [hw_ne, ↓reduceIte, hsq4, zero_add]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.sqrt_one]
  have haM : aMinus30 rfl A = s := by
    rw [aMinus30_def]; dsimp only; rw [hd, hwedge]
    simp only [hw_ne, ↓reduceIte, hsq4, zero_add, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hkP : kPlusSq30 rfl A = 2 := by
    rw [kPlusSq30_def, haP, haM]; dsimp [A]; rw [coeff0_ofCoeffs, coeff123_ofCoeffs]
    rcases hs with rfl | rfl <;> norm_num
  have hkM : kMinusSq30 rfl A = 2 := by
    rw [kMinusSq30_def, haP, haM]; dsimp [A]; rw [coeff0_ofCoeffs, coeff123_ofCoeffs]
    rcases hs with rfl | rfl <;> norm_num
  refine ⟨haP, haM, hkP, hkM, ?_, ?_⟩
  · rw [log30BisectorX_def, kPlus30_def, kMinus30_def, hkP, hkM, haP]; dsimp [A]
    rw [coeff0_ofCoeffs]; ring
  · rw [log30BisectorY_def, kPlus30_def, kMinus30_def, hkP, hkM, haM]; dsimp [A]
    rw [coeff123_ofCoeffs]; ring

/-- **Section 4.2 Eq. `(log30AllI)` branch 1 (`logarithm3D.tex:1027`)**: on the antipolar
multivector `A = e₁ + e₂₃` (`a₊ = 1, a₋ = 1`), the paper's Mathematica-order `arctan(-a₋, a₊)`
gives `exp (...) = -A ≠ A`; on `A' = e₁ - e₂₃` (`a₊ = 1, a₋ = -1`), both `Real.arctan2 a₊ (-a₋)`
and `Real.arctan2 (-a₋) a₊` yield `-A' ≠ A'`. -/
theorem erratum_sec4_2_log30AllI_antipolar (c1 c2 : ℤ) :
    let A : CliffordAlgebra (realCliffordForm 3 0) := e1 rfl + e23 rfl
    let A' : CliffordAlgebra (realCliffordForm 3 0) := e1 rfl - e23 rfl
    let logWith := fun B θ ↦ log30FullS rfl B + log30FullLog rfl B +
      log30FullArctan rfl B (e23 rfl) c1 + (θ + 2 * Real.pi * (c2 : ℝ)) • volI rfl
    NormedSpace.exp (logWith A (Real.arctan2 (aPlus30 rfl A) (-aMinus30 rfl A))) = -A ∧
      (-A ≠ A) ∧
      NormedSpace.exp (logWith A' (Real.arctan2 (aPlus30 rfl A') (-aMinus30 rfl A'))) = -A' ∧
      NormedSpace.exp (logWith A' (Real.arctan2 (-aMinus30 rfl A') (aPlus30 rfl A'))) = -A' ∧
      (-A' ≠ A') := by
  intro A A' logWith
  have hA_coe : A = ofCoeffs rfl 0 1 0 0 0 0 1 0 := by simp [A, ofCoeffs_def]
  have hA'_coe : A' = ofCoeffs rfl 0 1 0 0 0 0 (-1) 0 := by
    simp [A', ofCoeffs_def, sub_eq_add_neg]
  have hneg_ne : ∀ (B : CliffordAlgebra (realCliffordForm 3 0)) (s : ℝ),
      B = ofCoeffs rfl 0 1 0 0 0 0 s 0 → -B ≠ B := fun B s hB h ↦ by
    have hc := congrArg (coeff1 rfl) h; rw [hB, map_neg, coeff1_ofCoeffs] at hc; norm_num at hc
  have hshift : ∀ (B : CliffordAlgebra (realCliffordForm 3 0)) (θ_p θ_c : ℝ),
      θ_p = θ_c + Real.pi → aPlus30 rfl B ^ 2 + aMinus30 rfl B ^ 2 ≠ 0 →
      kPlusSq30 rfl B ≠ 0 → kMinusSq30 rfl B ≠ 0 →
      log30BisectorX rfl B = 0 → log30BisectorY rfl B = 0 →
      θ_c = Real.arctan2 (-aPlus30 rfl B) (aMinus30 rfl B) →
      NormedSpace.exp (logWith B θ_p) = -B := by
    intro B θ_p θ_c hθ ha hkP hkM hbx hby hθc
    have hnot : ¬ (log30BisectorX rfl B ≠ 0 ∨ log30BisectorY rfl B ≠ 0) :=
      fun h ↦ h.elim (· hbx) (· hby)
    have hI_c : log30FullI rfl B c2 = (θ_c + 2 * Real.pi * (c2 : ℝ)) • volI rfl := by
      rw [log30FullI_def, hθc]; simp only [eq_true ha, eq_false hnot, ↓reduceIte]
    have hlog_eq : logWith B θ_p = log30Full rfl B (e23 rfl) c1 c2 + Real.pi • volI rfl := by
      dsimp [logWith]; rw [log30Full_def, hI_c, hθ]; simp only [add_smul]; abel
    rw [hlog_eq, NormedSpace.exp_add_of_commute ((commute_volI rfl _).symm.smul_right Real.pi),
      theoremCl30_antipolar rfl hI_30 (e23 rfl) ha hkP hkM hbx hby c1 c2,
      exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30), Real.cos_pi, Real.sin_pi]; simp
  obtain ⟨haP, haM, hkP, hkM, hbx, hby⟩ := antipolar_ex_invariants 1 (Or.inl rfl)
  rw [← hA_coe] at haP haM hkP hkM hbx hby
  obtain ⟨haP', haM', hkP', hkM', hbx', hby'⟩ := antipolar_ex_invariants (-1) (Or.inr rfl)
  rw [← hA'_coe] at haP' haM' hkP' hkM' hbx' hby'
  have h1 : Real.arctan2 (aPlus30 rfl A) (-aMinus30 rfl A) =
      Real.arctan2 (-aPlus30 rfl A) (aMinus30 rfl A) + Real.pi := by
    rw [haP, haM, arctan2_of_neg_of_nonneg (by norm_num) (by norm_num),
      Real.arctan2_of_pos (by norm_num)]; norm_num
  have h2 : Real.arctan2 (1 : ℝ) (1 : ℝ) = Real.arctan2 (-1 : ℝ) (-1 : ℝ) + Real.pi := by
    rw [Real.arctan2_of_pos (by norm_num), arctan2_of_neg_of_neg (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hshift A _ _ h1 (by rw [haP, haM]; norm_num) (by rw [hkP]; norm_num)
      (by rw [hkM]; norm_num) hbx hby rfl, hneg_ne A 1 hA_coe,
    hshift A' _ _ (by rw [haP', haM', neg_neg, h2]) (by rw [haP', haM']; norm_num)
      (by rw [hkP']; norm_num) (by rw [hkM']; norm_num) hbx' hby' rfl,
    hshift A' _ _ (by rw [haP', haM', neg_neg, h2]) (by rw [haP', haM']; norm_num)
      (by rw [hkP']; norm_num) (by rw [hkM']; norm_num) hbx' hby' rfl,
    hneg_ne A' (-1) hA'_coe⟩

/-- Paper's printed regularized logarithm family for Example 9 (`logarithm3D.tex:1138-1141`),
with `(-6 + 13 I)` instead of `(-13 + 6 I)` and `arctan(6/13)` without `-π`. -/
noncomputable def example9LogRegPaper (c1 c2 : ℤ) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  let vbv := vbvPart (p := 3) (q := 0) rfl example9A
  ((1 / 2 : ℝ) * (Real.log (2 * Real.sqrt 205) + Real.log x)) •
      (1 : CliffordAlgebra (realCliffordForm 3 0)) +
    (((1 / 410 : ℝ) * (Real.log (2 * Real.sqrt 205) - Real.log x)) •
        ((6 : ℝ) • 1 + (13 : ℝ) • volI (p := 3) (q := 0) rfl) +
      ((Real.pi / 205 : ℝ) * (1 / 2 + 2 * (c1 : ℝ))) •
        ((-6 : ℝ) • 1 + (13 : ℝ) • volI (p := 3) (q := 0) rfl)) * vbv +
    (Real.arctan (6 / 13) + 2 * Real.pi * (c2 : ℝ)) • volI (p := 3) (q := 0) rfl

/-- Definitional unfolding of `example9LogRegPaper`. -/
theorem example9LogRegPaper_def (c1 c2 : ℤ) (x : ℝ) :
    let vbv := vbvPart (p := 3) (q := 0) rfl example9A
    example9LogRegPaper c1 c2 x =
      ((1 / 2 : ℝ) * (Real.log (2 * Real.sqrt 205) + Real.log x)) •
          (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        (((1 / 410 : ℝ) * (Real.log (2 * Real.sqrt 205) - Real.log x)) •
            ((6 : ℝ) • 1 + (13 : ℝ) • volI (p := 3) (q := 0) rfl) +
          ((Real.pi / 205 : ℝ) * (1 / 2 + 2 * (c1 : ℝ))) •
            ((-6 : ℝ) • 1 + (13 : ℝ) • volI (p := 3) (q := 0) rfl)) * vbv +
        (Real.arctan (6 / 13) + 2 * Real.pi * (c2 : ℝ)) •
          volI (p := 3) (q := 0) rfl := (rfl)

/-- **Section 4.2 Example 9 (`logarithm3D.tex:1129-1141`)**: for every `c₁, c₂ : ℤ`,
`exp (example9LogRegPaper c₁ c₂ x)` fails to converge to `example9A` as `x → 0₊`, and the stray
`6(ba + cA)` terms on lines `1131, 1133` are nonzero. -/
theorem erratum_sec4_2_example9 (c1 c2 : ℤ) :
    ¬ Tendsto (fun x : ℝ ↦ NormedSpace.exp (example9LogRegPaper c1 c2 x))
        (𝓝[>] 0) (𝓝 example9A) ∧
      (6 : ℝ) • vbvPart rfl example9A ≠ 0 := by
  obtain ⟨haP, haM, _, _⟩ := example9A_invariants
  have ha_ne : aPlus30 rfl example9A ^ 2 + aMinus30 rfl example9A ^ 2 ≠ 0 := by
    rw [haP, haM]; norm_num
  let u : CliffordAlgebra (realCliffordForm 3 0) := unitVbv30 rfl example9A
  let I3 : CliffordAlgebra (realCliffordForm 3 0) := volI rfl
  let p : CliffordAlgebra (realCliffordForm 3 0) := idemPlus30 rfl example9A
  have hvbv_eq : vbvPart rfl example9A = ((6 : ℝ) • 1 - (13 : ℝ) • I3) * u := by
    have h := aPM_mul_unitVbv30 rfl hI_30 ha_ne; rw [haP, haM] at h
    convert h.symm using 2; simp only [I3]; module
  have hIu : Commute I3 u := commute_volI rfl u
  have hI_sq : I3 * I3 = -1 := volI_sq_neg_one rfl hI_30
  have hm_mul : ∀ a b : ℝ, (a • 1 + b • I3) * ((6 : ℝ) • 1 - (13 : ℝ) • I3) =
      (6 * a + 13 * b) • (1 : CliffordAlgebra (realCliffordForm 3 0)) + (6 * b - 13 * a) • I3 :=
    fun a b ↦ by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hI_sq,
        smul_neg]
      module
  have hm_a : ((-13 : ℝ) • 1 + (6 : ℝ) • I3) * ((6 : ℝ) • 1 - (13 : ℝ) • I3) =
      (205 : ℝ) • I3 := by
    rw [hm_mul]; module
  have hm_b : ((-6 : ℝ) • 1 + (13 : ℝ) • I3) * ((6 : ℝ) • 1 - (13 : ℝ) • I3) =
      (133 : ℝ) • 1 + (156 : ℝ) • I3 := by rw [hm_mul]; norm_num
  have hm_c : ((6 : ℝ) • 1 + (13 : ℝ) • I3) * ((6 : ℝ) • 1 - (13 : ℝ) • I3) =
      (205 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
    rw [hm_mul]; module
  let γ : ℝ := Real.pi * (1 / 2 + 2 * (c1 : ℝ))
  let α : ℝ := (133 / 205 : ℝ) * γ
  let β : ℝ := -(49 / 205 : ℝ) * γ
  let Δ : CliffordAlgebra (realCliffordForm 3 0) := α • u + β • (I3 * u) + Real.pi • I3
  have hsplit : ∀ x : ℝ, example9LogRegPaper c1 c2 x = example9LogReg c1 c2 x + Δ := fun x ↦ by
    have hdiff_vbv :
        ((Real.pi / 205 : ℝ) * (1 / 2 + 2 * (c1 : ℝ))) • ((-6 : ℝ) • 1 + (13 : ℝ) • I3) *
          vbvPart rfl example9A -
        ((Real.pi / 205 : ℝ) * (1 / 2 + 2 * (c1 : ℝ))) • ((-13 : ℝ) • 1 + (6 : ℝ) • I3) *
          vbvPart rfl example9A = α • u + β • (I3 * u) := by
      rw [hvbv_eq, smul_mul_assoc, smul_mul_assoc,
        ← mul_assoc _ ((6 : ℝ) • 1 - (13 : ℝ) • I3),
        ← mul_assoc _ ((6 : ℝ) • 1 - (13 : ℝ) • I3), hm_b, hm_a]
      simp only [add_mul, smul_add, smul_mul_assoc, smul_smul, one_mul]
      dsimp only [α, β, γ]; module
    have hsub : example9LogRegPaper c1 c2 x - example9LogReg c1 c2 x = Δ := by
      rw [example9LogRegPaper_def, example9LogReg_def]; simp only [add_mul]
      rw [show ∀ a b1 b2 c d1 d2 : CliffordAlgebra (realCliffordForm 3 0),
          (a + (b1 + b2) + c) - (a + (b1 + d1) + d2) = (b2 - d1) + (c - d2) from
          fun _ _ _ _ _ _ ↦ by abel, hdiff_vbv, ← sub_smul,
        show Real.arctan (6 / 13) + 2 * Real.pi * (c2 : ℝ) -
          (Real.arctan (6 / 13) - Real.pi + 2 * Real.pi * (c2 : ℝ)) = Real.pi by ring]
    rw [← hsub]; abel
  have hcomm_all : ∀ x : ℝ, Commute (example9LogReg c1 c2 x) Δ := fun x ↦ by
    have hc_uI : Commute u (I3 * u) := hIu.symm.mul_right (Commute.refl u)
    have hc_IuI : Commute (I3 * u) I3 := (Commute.refl I3).mul_left hIu.symm
    have hc_Δ : ∀ {y : CliffordAlgebra (realCliffordForm 3 0)},
        Commute y u → Commute y (I3 * u) → Commute y I3 → Commute y Δ := fun h1 h2 h3 ↦
      ((h1.smul_right α).add_right (h2.smul_right β)).add_right (h3.smul_right Real.pi)
    rw [example9LogReg_def, hvbv_eq, add_mul, smul_mul_assoc, smul_mul_assoc, ← mul_assoc,
      ← mul_assoc, hm_c, hm_a]
    simp only [smul_mul_assoc, one_mul, smul_smul]
    exact (((Commute.one_left Δ).smul_left _).add_left
      (((hc_Δ (Commute.refl u) hc_uI hIu.symm).smul_left _).add_left
        ((hc_Δ hc_uI.symm (Commute.refl _) hc_IuI).smul_left _))).add_left
      ((hc_Δ hIu hc_IuI.symm (Commute.refl I3)).smul_left _)
  refine ⟨?_, ?_⟩
  · intro hlim
    have hlim2 : Tendsto
        (fun x : ℝ ↦ NormedSpace.exp (example9LogReg c1 c2 x) * NormedSpace.exp Δ)
        (𝓝[>] 0) (𝓝 (example9A * NormedSpace.exp Δ)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp (example9_cl30 c1 c2)
    have hcongr : (fun x : ℝ ↦ NormedSpace.exp (example9LogRegPaper c1 c2 x)) =
        (fun x : ℝ ↦ NormedSpace.exp (example9LogReg c1 c2 x) * NormedSpace.exp Δ) := by
      ext1 x; rw [hsplit x, NormedSpace.exp_add_of_commute (hcomm_all x)]
    have heq : example9A * NormedSpace.exp Δ = example9A :=
      tendsto_nhds_unique hlim2 (hcongr ▸ hlim)
    have hp_sq : p * p = p := idemPlus30_mul_idemPlus30 rfl hI_30 ha_ne
    have hp_m : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp_sq, sub_self]
    let xP := ofComplex30 (p := 3) (q := 0) rfl ((α : ℂ) + ((Real.pi + β : ℝ) : ℂ) * Complex.I)
    let xM := ofComplex30 (p := 3) (q := 0) rfl ((-α : ℂ) + ((Real.pi - β : ℝ) : ℂ) * Complex.I)
    have hΔ_split : Δ = p * xP + (1 - p) * xM := by
      rw [one_sub_idemPlus30]
      simp only [Δ, p, xP, xM, idemPlus30_def, idemMinus30_def, ofComplex30_def,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add, Complex.neg_re, Complex.neg_im, neg_zero, smul_mul_assoc, add_mul,
        sub_mul, mul_add, mul_smul_comm, one_mul, mul_one, hIu.eq, smul_add, smul_sub, smul_smul]
      module
    have hexp_Δ : NormedSpace.exp Δ = p * NormedSpace.exp xP + (1 - p) * NormedSpace.exp xM :=
      hΔ_split ▸ exp_idem_split hp_sq (commute_idemPlus30_ofComplex30 rfl _ _)
        (commute_idemPlus30_ofComplex30 rfl _ _)
    let zA : ℂ := (12 : ℂ) - 26 * Complex.I
    let zE : ℂ := (Real.exp α : ℂ) * Complex.exp (((Real.pi + β : ℝ) : ℂ) * Complex.I)
    have hA_split : example9A = p * ofComplex30 rfl zA := by
      have hdecomp : example9A = (6 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          (-13 : ℝ) • I3 + vbvPart rfl example9A := by
        conv_lhs => rw [grade_decomp rfl example9A]
        rw [example9A_def, scalPart_apply, pseudoPart_apply, vbvPart_apply, coeff0_ofCoeffs,
          coeff123_ofCoeffs, Algebra.algebraMap_eq_smul_one]; abel
      rw [hdecomp, hvbv_eq]; dsimp only [p, I3, u]
      rw [idemPlus30_def, ofComplex30_def, show zA.re = 12 by simp [zA],
        show zA.im = -26 by simp [zA]]
      simp only [smul_mul_assoc, add_mul, sub_mul, mul_add, mul_smul_comm, one_mul, mul_one,
        (commute_volI rfl (unitVbv30 rfl example9A)).symm.eq, smul_add, smul_smul]; module
    have hmul_ofC : ∀ z1 z2 : ℂ, ofComplex30 (p := 3) (q := 0) rfl z1 *
        ofComplex30 rfl z2 = ofComplex30 rfl (z1 * z2) := fun z1 z2 ↦ by
      simp only [ofComplex30_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, volI_sq_neg_one rfl hI_30, Complex.mul_re, Complex.mul_im]; module
    have hprod : example9A * NormedSpace.exp Δ = p * ofComplex30 rfl (zA * zE) := by
      rw [hA_split, hexp_Δ, exp_ofComplex30 rfl hI_30 α (Real.pi + β), mul_add]
      have h1 : p * ofComplex30 rfl zA * (p * ofComplex30 rfl zE) =
          p * ofComplex30 rfl (zA * zE) := by
        rw [mul_assoc p, ← mul_assoc (ofComplex30 rfl zA) p, (commute_ofComplex30 rfl zA p).eq,
          mul_assoc, ← mul_assoc p p, hp_sq, ← mul_assoc, mul_assoc p, hmul_ofC]
      have h2 : p * ofComplex30 rfl zA * ((1 - p) * NormedSpace.exp xM) = 0 := by
        rw [mul_assoc p, ← mul_assoc (ofComplex30 rfl zA),
          (commute_ofComplex30 rfl zA (1 - p)).eq, ← mul_assoc, ← mul_assoc p, hp_m,
          zero_mul, zero_mul]
      rw [show (Real.exp α : ℂ) * Complex.exp (((Real.pi + β : ℝ) : ℂ) * Complex.I) = zE from
        rfl, h1, h2]
      exact add_zero _
    have hp_zero : p * ofComplex30 rfl (zA * (zE - 1)) = 0 := by
      have hd0 : p * ofComplex30 rfl (zA * zE) - p * ofComplex30 rfl zA = 0 := by
        rw [← hprod, ← hA_split, heq, sub_self]
      rw [← mul_sub, show ∀ u v : ℂ, ofComplex30 (p := 3) (q := 0) rfl u -
          ofComplex30 rfl v = ofComplex30 rfl (u - v) from fun u v ↦ by
            simp only [ofComplex30_def, Complex.sub_re, Complex.sub_im]; module] at hd0
      convert hd0 using 2; ring_nf
    have hw_zero : zA * (zE - 1) = 0 := by
      by_contra hne
      have hp0 : p = 0 := by
        have hmi := congrArg (· * ofComplex30 (p := 3) (q := 0) rfl (zA * (zE - 1))⁻¹) hp_zero
        rwa [zero_mul, mul_assoc, hmul_ofC, mul_inv_cancel₀ hne, ofComplex30_one, mul_one] at hmi
      have hc0 := congrArg (coeff0 rfl) (show example9A = 0 by rw [hA_split, hp0, zero_mul])
      rw [example9A_def, coeff0_ofCoeffs, map_zero] at hc0; norm_num at hc0
    have hzA_ne : zA ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [zA] at hre
    have hzE1 : zE = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hw_zero).resolve_left hzA_ne)
    have hnorm := congrArg norm hzE1
    rw [show norm zE = Real.exp α by
        dsimp [zE]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos α).le,
          Complex.norm_exp_ofReal_mul_I, mul_one], norm_one] at hnorm
    have hα0 : α = 0 := by rw [← Real.log_exp α, hnorm, Real.log_one]
    have hγ0 : γ = 0 := by dsimp [α] at hα0; linarith only [hα0]
    have hc1_int : (1 : ℤ) + 4 * c1 = 0 := by
      exact_mod_cast show (1 : ℝ) + 4 * (c1 : ℝ) = 0 by
        linarith only [(mul_eq_zero.mp hγ0).resolve_left Real.pi_ne_zero]
    omega
  · intro h0; have hc1 := congrArg (coeff1 rfl) h0
    rw [map_smul, show vbvPart rfl example9A = ofCoeffs rfl 0 (-8) 0 (-2) (-1) 10 10 0 by
      rw [example9A_def, vbvPart_ofCoeffs]; simp [ofCoeffs_def]; abel,
      coeff1_ofCoeffs, map_zero] at hc1; norm_num at hc1

/-- **Section 4.4 `RotorCl30` (`logarithm3D.tex:1195-1197`)**: `0` admits no finite logarithm,
and branch 3's `2π(c₁ + 1)I` exponentiates to `-a₀ • 1 ≠ a₀ • 1` for every `a₀ < 0` and
`c₁ : ℤ`. -/
theorem erratum_sec4_4_rotorCl30 {a0 : ℝ} (ha0 : a0 < 0) (c1 : ℤ) :
    (0 : CliffordAlgebra (realCliffordForm 3 0)) ∉ Set.range NormedSpace.exp ∧
      NormedSpace.exp (Real.log (-a0) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          (2 * Real.pi * ((c1 : ℝ) + 1)) • volI rfl) =
        (-a0) • (1 : CliffordAlgebra (realCliffordForm 3 0)) ∧
      (-a0) • (1 : CliffordAlgebra (realCliffordForm 3 0)) ≠
        a0 • (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
  have hcomm : Commute (Real.log (-a0) • (1 : CliffordAlgebra (realCliffordForm 3 0)))
      ((2 * Real.pi * ((c1 : ℝ) + 1)) • volI rfl) :=
    ((Commute.one_left _).smul_left _).smul_right _
  have hpi : 2 * Real.pi * ((c1 : ℝ) + 1) = 0 + ((c1 + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  refine ⟨(zero_notMem_range_exp_and_tendsto_logRotorReg c1).1, ?_, fun h ↦ ?_⟩
  · rw [NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
      Real.exp_log (neg_pos.mpr ha0), exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30),
      hpi, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_zero, Real.sin_zero]
    simp
  · have hc := congrArg (coeff0 rfl) h
    have hcoe : ∀ r : ℝ, coeff0 rfl (r • (1 : CliffordAlgebra (realCliffordForm 3 0))) = r :=
      fun r ↦ by
        rw [show r • (1 : CliffordAlgebra (realCliffordForm 3 0)) =
          ofCoeffs rfl r 0 0 0 0 0 0 0 by simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one],
          coeff0_ofCoeffs]
    rw [hcoe, hcoe] at hc; linarith only [ha0, hc]

end Section4Errata

end Papers.arxiv_2305_09469

end
