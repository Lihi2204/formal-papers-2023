module

public import PaperLib.Analysis.OrthogonalPolynomials.CircleSecondKind
public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircleKernel
public import TauCeti.Analysis.Complex.Herglotz

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Polynomial

/-!
# Compatibility Re-export for Second-Kind OPUC

Restores `public` visibility for `Polynomial.opucOrthonormalPsi`,
`Polynomial.opucOrthonormalPsiStar`, `Polynomial.opucPerturbedPsi`,
`Polynomial.opucPerturbedPsiStar`, and their Wronskian/Herglotz identities, which were left
private in `PaperLib.Analysis.OrthogonalPolynomials.CircleSecondKind`.
-/

@[expose] public section
noncomputable section

open Complex Finset MeasureTheory Metric Polynomial
open scoped ComplexOrder ComplexConjugate

namespace Polynomial

private lemma opucPsi_monic_and_star (μ : Measure Circle) (n : ℕ) :
    (opucPsi μ n).Monic ∧ (opucPsi μ n).degree = (n : WithBot ℕ) ∧
      opucPsiStar μ n = circleStar n (opucPsi μ n) := by
  induction n with
  | zero => exact ⟨monic_one, degree_one, by simp⟩
  | succ n ih =>
    rcases ih with ⟨hm, hdeg, hstar⟩
    have hX_monic : (X * opucPsi μ n).Monic := monic_X.mul hm
    have hX_deg : (X * opucPsi μ n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X, hdeg, add_comm]; simp [Nat.cast_add]
    have hC_deg : (C (verblunskyAlpha μ (n + 1)) * opucPsiStar μ n).degree ≤ (n : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ?_
      rw [hstar]
      simpa using add_le_add degree_C_le (degree_circleStar_le n _)
    have hlt :
        (C (verblunskyAlpha μ (n + 1)) * opucPsiStar μ n).degree < (X * opucPsi μ n).degree :=
      lt_of_le_of_lt hC_deg (hX_deg ▸ WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    refine ⟨?_, ?_, ?_⟩
    · rw [opucPsi_succ]
      exact hX_monic.sub_of_left hlt
    · rw [opucPsi_succ, degree_sub_eq_left_of_degree_lt hlt, hX_deg]
    · rw [opucPsiStar_succ, opucPsi_succ, circleStar_sub, circleStar_succ_X_mul, ← hstar,
        circleStar_C_mul, hstar, circleStar_succ_of_degree_le (degree_circleStar_le n _),
        circleStar_circleStar hdeg.le, ← hstar, mul_assoc]

/-- Every `opucPsi μ n` is monic. -/
theorem opucPsi_monic (μ : Measure Circle) (n : ℕ) : (opucPsi μ n).Monic :=
  (opucPsi_monic_and_star μ n).1

/-- Every `opucPsi μ n` has exact degree `n`. -/
theorem degree_opucPsi (μ : Measure Circle) (n : ℕ) : (opucPsi μ n).degree = (n : WithBot ℕ) :=
  (opucPsi_monic_and_star μ n).2.1

/-- `opucPsiStar μ n` equals `circleStar n (opucPsi μ n)`. -/
theorem opucPsiStar_eq_circleStar (μ : Measure Circle) (n : ℕ) :
    opucPsiStar μ n = circleStar n (opucPsi μ n) :=
  (opucPsi_monic_and_star μ n).2.2

/-- The degree of `opucPsiStar μ n` is at most `n`. -/
theorem degree_opucPsiStar_le (μ : Measure Circle) (n : ℕ) :
    (opucPsiStar μ n).degree ≤ (n : WithBot ℕ) := by
  rw [opucPsiStar_eq_circleStar]
  exact degree_circleStar_le n _

/-- Evaluating `opucPsiStar μ n` at `0` gives `1`. -/
@[simp, grind =]
theorem eval_zero_opucPsiStar (μ : Measure Circle) (n : ℕ) : (opucPsiStar μ n).eval 0 = 1 := by
  rw [opucPsiStar_eq_circleStar, eval_circleStar_zero]
  have hc : (opucPsi μ n).coeff n = 1 := by
    have hlc := (opucPsi_monic μ n).coeff_natDegree
    rwa [natDegree_eq_of_degree_eq_some (degree_opucPsi μ n)] at hlc
  rw [hc, map_one]

/-- The `n`-th normalized second-kind orthogonal polynomial
`ψ_n(μ) = (opucNormSq μ 0 / √(opucNormSq μ n)) • opucPsi μ n`.
For a probability measure, `opucNormSq μ 0 = 1`, so this equals `(opucNormSq μ n)^(-1/2) • Ψ_n(μ)`,
and for any finite measure with infinite support it satisfies `ψ_n^* φ_n + ψ_n φ_n^* = 2 X^n`
and the Herglotz integral representation. -/
def opucOrthonormalPsi (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  ((opucNormSq μ 0 / Real.sqrt (opucNormSq μ n)) : ℂ) • opucPsi μ n

/-- The `n`-th reversed normalized second-kind orthogonal polynomial
`ψ_n^*(μ) = (opucNormSq μ 0 / √(opucNormSq μ n)) • opucPsiStar μ n`. -/
def opucOrthonormalPsiStar (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  ((opucNormSq μ 0 / Real.sqrt (opucNormSq μ n)) : ℂ) • opucPsiStar μ n

/-- Definitional unfolding of `Polynomial.opucOrthonormalPsi`. -/
theorem opucOrthonormalPsi_def (μ : Measure Circle) (n : ℕ) :
    opucOrthonormalPsi μ n =
      ((opucNormSq μ 0 / Real.sqrt (opucNormSq μ n)) : ℂ) • opucPsi μ n := rfl

/-- Definitional unfolding of `Polynomial.opucOrthonormalPsiStar`. -/
theorem opucOrthonormalPsiStar_def (μ : Measure Circle) (n : ℕ) :
    opucOrthonormalPsiStar μ n =
      ((opucNormSq μ 0 / Real.sqrt (opucNormSq μ n)) : ℂ) • opucPsiStar μ n := rfl

/-- `opucOrthonormalPsiStar μ n = circleStar n (opucOrthonormalPsi μ n)`. -/
theorem opucOrthonormalPsiStar_eq_circleStar (μ : Measure Circle) (n : ℕ) :
    opucOrthonormalPsiStar μ n = circleStar n (opucOrthonormalPsi μ n) := by
  rw [opucOrthonormalPsiStar_def, opucOrthonormalPsi_def, circleStar_smul,
    ← opucPsiStar_eq_circleStar, ← Complex.ofReal_div, Complex.conj_ofReal]

/-- The degree of `opucOrthonormalPsi μ n` is at most `n`. -/
theorem degree_opucOrthonormalPsi_le (μ : Measure Circle) (n : ℕ) :
    (opucOrthonormalPsi μ n).degree ≤ (n : WithBot ℕ) := by
  rw [opucOrthonormalPsi_def, smul_eq_C_mul]
  exact (degree_mul_le _ _).trans (by
    simpa [degree_opucPsi] using add_le_add degree_C_le le_rfl)

/-- The degree of `opucOrthonormalPsiStar μ n` is at most `n`. -/
theorem degree_opucOrthonormalPsiStar_le (μ : Measure Circle) (n : ℕ) :
    (opucOrthonormalPsiStar μ n).degree ≤ (n : WithBot ℕ) := by
  rw [opucOrthonormalPsiStar_eq_circleStar]
  exact degree_circleStar_le n _

/-- At `n = 0`, `opucOrthonormalPsi μ 0 = C (Real.sqrt (μ.real Set.univ))`. -/
@[simp, grind =]
theorem opucOrthonormalPsi_zero (μ : Measure Circle) :
    opucOrthonormalPsi μ 0 = C (Real.sqrt (μ.real Set.univ) : ℂ) := by
  rw [opucOrthonormalPsi_def, opucNormSq_zero, opucPsi_zero, smul_eq_C_mul, mul_one,
    ← Complex.ofReal_div, Real.div_sqrt]

/-- At `n = 0`, `opucOrthonormalPsiStar μ 0 = C (Real.sqrt (μ.real Set.univ))`. -/
@[simp, grind =]
theorem opucOrthonormalPsiStar_zero (μ : Measure Circle) :
    opucOrthonormalPsiStar μ 0 = C (Real.sqrt (μ.real Set.univ) : ℂ) := by
  rw [opucOrthonormalPsiStar_def, opucNormSq_zero, opucPsiStar_zero, smul_eq_C_mul, mul_one,
    ← Complex.ofReal_div, Real.div_sqrt]

/-- When `μ` is a probability measure, `opucOrthonormalPsi μ 0 = 1`. -/
theorem opucOrthonormalPsi_zero_of_isProbabilityMeasure (μ : Measure Circle)
    [IsProbabilityMeasure μ] :
    opucOrthonormalPsi μ 0 = 1 := by
  simp [Measure.real, measure_univ]

/-- When `μ` is a probability measure, `opucOrthonormalPsiStar μ 0 = 1`. -/
theorem opucOrthonormalPsiStar_zero_of_isProbabilityMeasure (μ : Measure Circle)
    [IsProbabilityMeasure μ] :
    opucOrthonormalPsiStar μ 0 = 1 := by
  simp [Measure.real, measure_univ]

private lemma psi_scale_succ {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    let a := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))
    ((opucNormSq μ 0 : ℂ) / (Real.sqrt (opucNormSq μ (n + 1)) : ℂ)) =
      ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) *
        ((opucNormSq μ 0 : ℂ) / (Real.sqrt (opucNormSq μ n) : ℂ)) := by
  intro a
  have h1 : ((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℂ) =
      ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) :=
    inv_sqrt_opucNormSq_succ hsupp n
  calc
    ((opucNormSq μ 0 : ℂ) / (Real.sqrt (opucNormSq μ (n + 1)) : ℂ))
        = (opucNormSq μ 0 : ℂ) * ((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℂ) := div_eq_mul_inv _ _
    _ = (opucNormSq μ 0 : ℂ) *
          (((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ)) := by
          rw [h1]
    _ = ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) *
          ((opucNormSq μ 0 : ℂ) / (Real.sqrt (opucNormSq μ n) : ℂ)) := by
          rw [div_eq_mul_inv]; ring

/-- Normalized forward recurrence for `opucOrthonormalPsi`:
with `a = -conj(verblunskyAlpha μ (n + 1))`,
`ψ_{n+1} = (1 - ‖a‖^2)^(-1/2) • (X * ψ_n + conj a * ψ_n^*)`. -/
theorem opucOrthonormalPsi_succ_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    let a := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))
    opucOrthonormalPsi μ (n + 1) =
      ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
        (X * opucOrthonormalPsi μ n + C (starRingEnd ℂ a) * opucOrthonormalPsiStar μ n) := by
  intro a
  have ha : verblunskyAlpha μ (n + 1) = -starRingEnd ℂ a := by simp [a]
  rw [opucOrthonormalPsi_def, opucPsi_succ, ha, map_neg, neg_mul, sub_neg_eq_add,
    psi_scale_succ hsupp n, mul_smul, smul_add, opucOrthonormalPsi_def, opucOrthonormalPsiStar_def,
    smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
  dsimp [a]; ring

/-- Normalized forward recurrence for `opucOrthonormalPsiStar`:
with `a = -conj(verblunskyAlpha μ (n + 1))`,
`ψ_{n+1}^* = (1 - ‖a‖^2)^(-1/2) • (ψ_n^* + a * X * ψ_n)`. -/
theorem opucOrthonormalPsiStar_succ_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    let a := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))
    opucOrthonormalPsiStar μ (n + 1) =
      ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
        (opucOrthonormalPsiStar μ n + C a * X * opucOrthonormalPsi μ n) := by
  intro a
  have ha : starRingEnd ℂ (verblunskyAlpha μ (n + 1)) = -a := by simp [a]
  rw [opucOrthonormalPsiStar_def, opucPsiStar_succ, ha, C_neg, neg_mul, neg_mul, sub_neg_eq_add,
    psi_scale_succ hsupp n, mul_smul, smul_add, ← opucOrthonormalPsiStar_def, smul_eq_C_mul,
    smul_eq_C_mul, smul_eq_C_mul, opucOrthonormalPsi_def, smul_eq_C_mul]
  congr 2; ring

private lemma wronskian_step_identity {a : ℂ} (ha : ‖a‖ < 1) (φ φs ψ ψs : ℂ[X]) :
    let s : ℂ := ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ)
    (s • (ψs + C a * X * ψ)) * (s • (X * φ - C (starRingEnd ℂ a) * φs)) +
        (s • (X * ψ + C (starRingEnd ℂ a) * ψs)) * (s • (φs - C a * X * φ)) =
      X * (ψs * φ + ψ * φs) := by
  intro s
  have h1_pos : 0 < 1 - ‖a‖ ^ 2 := by
    have : ‖a‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ha (norm_nonneg _) (by norm_num)
    linarith
  have hs_sq : s * s = (((1 - ‖a‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h1_pos.le]
  have haa : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hring :
      (ψs + C a * X * ψ) * (X * φ - C (starRingEnd ℂ a) * φs) +
        (X * ψ + C (starRingEnd ℂ a) * ψs) * (φs - C a * X * φ) =
      C ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (X * (ψs * φ + ψ * φs)) := by
    have hC : C ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - C a * C (starRingEnd ℂ a) := by
      rw [← map_mul, haa]; simp [map_sub]
    rw [hC]; ring
  calc
    (s • (ψs + C a * X * ψ)) * (s • (X * φ - C (starRingEnd ℂ a) * φs)) +
        (s • (X * ψ + C (starRingEnd ℂ a) * ψs)) * (s • (φs - C a * X * φ))
        = (s * s) • ((ψs + C a * X * ψ) * (X * φ - C (starRingEnd ℂ a) * φs) +
            (X * ψ + C (starRingEnd ℂ a) * ψs) * (φs - C a * X * φ)) := by
          rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add]
    _ = (((1 - ‖a‖ ^ 2)⁻¹ : ℝ) : ℂ) •
          (C ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (X * (ψs * φ + ψ * φs))) := by
          rw [hs_sq, hring]
    _ = X * (ψs * φ + ψ * φs) := by
          rw [smul_eq_C_mul, ← mul_assoc, ← map_mul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ h1_pos.ne', Complex.ofReal_one, map_one, one_mul]

/-- **OPUC Wronskian identity**: for every finite measure `μ` with infinite support and every `n`,
`ψ_n^*(μ) * φ_n(μ) + ψ_n(μ) * φ_n^*(μ) = 2 * X ^ n`. -/
theorem opucOrthonormalPsi_wronskian {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucOrthonormalPsiStar μ n * opucOrthonormalPhi μ n +
        opucOrthonormalPsi μ n * opucOrthonormalPhiStar μ n =
      2 * X ^ n := by
  induction n with
  | zero =>
    have hm_pos : 0 < μ.real Set.univ := by
      simpa [opucNormSq_zero] using opucNormSq_pos hsupp 0
    have hsq : (Real.sqrt (μ.real Set.univ) : ℂ) * ((Real.sqrt (μ.real Set.univ))⁻¹ : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hm_pos), Complex.ofReal_one]
    rw [opucOrthonormalPsiStar_zero, opucOrthonormalPhi_zero, opucOrthonormalPsi_zero,
      opucOrthonormalPhiStar_zero, pow_zero, mul_one, ← C_mul, hsq, map_one]
    ring
  | succ n ih =>
    let a := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))
    have ha : ‖a‖ < 1 := by simpa [a] using norm_verblunskyAlpha_lt_one hsupp n
    rw [opucOrthonormalPsiStar_succ_eq hsupp n, opucOrthonormalPhi_succ_eq hsupp n,
      opucOrthonormalPsi_succ_eq hsupp n, opucOrthonormalPhiStar_succ_eq hsupp n,
      wronskian_step_identity ha, ih, pow_succ']
    ring

/-! ### Perturbed Second-Kind OPUC -/

/-- The `n`-th perturbed normalized second-kind polynomial with parameter `a : ℂ`:
at `n = 0`, `opucOrthonormalPsi μ 0`; at `n = m + 1`,
`(1 - ‖a‖^2)^(-1/2) • (X * ψ_m(μ) + conj a * ψ_m^*(μ))`. -/
def opucPerturbedPsi (μ : Measure Circle) (n : ℕ) (a : ℂ) : ℂ[X] :=
  match n with
  | 0 => opucOrthonormalPsi μ 0
  | m + 1 => ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
      (X * opucOrthonormalPsi μ m + C (starRingEnd ℂ a) * opucOrthonormalPsiStar μ m)

/-- The `n`-th perturbed reversed normalized second-kind polynomial with parameter `a : ℂ`:
at `n = 0`, `opucOrthonormalPsiStar μ 0`; at `n = m + 1`,
`(1 - ‖a‖^2)^(-1/2) • (ψ_m^*(μ) + a * X * ψ_m(μ))`. -/
def opucPerturbedPsiStar (μ : Measure Circle) (n : ℕ) (a : ℂ) : ℂ[X] :=
  match n with
  | 0 => opucOrthonormalPsiStar μ 0
  | m + 1 => ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
      (opucOrthonormalPsiStar μ m + C a * X * opucOrthonormalPsi μ m)

/-- Definitional unfolding of `Polynomial.opucPerturbedPsi`. -/
theorem opucPerturbedPsi_def (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    opucPerturbedPsi μ n a =
      match n with
      | 0 => opucOrthonormalPsi μ 0
      | m + 1 => ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
          (X * opucOrthonormalPsi μ m + C (starRingEnd ℂ a) * opucOrthonormalPsiStar μ m) := rfl

/-- Definitional unfolding of `Polynomial.opucPerturbedPsiStar`. -/
theorem opucPerturbedPsiStar_def (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    opucPerturbedPsiStar μ n a =
      match n with
      | 0 => opucOrthonormalPsiStar μ 0
      | m + 1 => ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
          (opucOrthonormalPsiStar μ m + C a * X * opucOrthonormalPsi μ m) := rfl

@[simp, grind =]
theorem opucPerturbedPsi_zero (μ : Measure Circle) (a : ℂ) :
    opucPerturbedPsi μ 0 a = opucOrthonormalPsi μ 0 := rfl

@[simp, grind =]
theorem opucPerturbedPsiStar_zero (μ : Measure Circle) (a : ℂ) :
    opucPerturbedPsiStar μ 0 a = opucOrthonormalPsiStar μ 0 := rfl

@[simp, grind =]
theorem opucPerturbedPsi_succ (μ : Measure Circle) (m : ℕ) (a : ℂ) :
    opucPerturbedPsi μ (m + 1) a = ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
      (X * opucOrthonormalPsi μ m + C (starRingEnd ℂ a) * opucOrthonormalPsiStar μ m) := rfl

@[simp, grind =]
theorem opucPerturbedPsiStar_succ (μ : Measure Circle) (m : ℕ) (a : ℂ) :
    opucPerturbedPsiStar μ (m + 1) a = ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
      (opucOrthonormalPsiStar μ m + C a * X * opucOrthonormalPsi μ m) := rfl

/-- `opucPerturbedPsiStar μ n a = circleStar n (opucPerturbedPsi μ n a)`. -/
theorem opucPerturbedPsiStar_eq_circleStar (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    opucPerturbedPsiStar μ n a = circleStar n (opucPerturbedPsi μ n a) := by
  cases n with
  | zero => exact opucOrthonormalPsiStar_eq_circleStar μ 0
  | succ m =>
    rw [opucPerturbedPsiStar_succ, opucPerturbedPsi_succ, circleStar_smul, circleStar_add,
      circleStar_succ_X_mul, ← opucOrthonormalPsiStar_eq_circleStar, circleStar_C_mul]
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [opucOrthonormalPsiStar_eq_circleStar,
      circleStar_succ_of_degree_le (degree_circleStar_le m _),
      circleStar_circleStar (degree_opucOrthonormalPsi_le μ m), mul_assoc]
    have hconj : starRingEnd ℂ ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) =
        ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [hconj]

/-- **Perturbed OPUC Wronskian identity**: for every finite measure `μ` with infinite support,
every `n`, and every `a` with `‖a‖ < 1`,
`ψ̃_n^* φ̃_n + ψ̃_n φ̃_n^* = 2 * X ^ n`. -/
theorem opucPerturbedPsi_wronskian {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {a : ℂ} (ha : ‖a‖ < 1) :
    opucPerturbedPsiStar μ n a * opucPerturbedPhi μ n a +
        opucPerturbedPsi μ n a * opucPerturbedPhiStar μ n a =
      2 * X ^ n := by
  cases n with
  | zero => simpa using opucOrthonormalPsi_wronskian hsupp 0
  | succ m =>
    rw [opucPerturbedPsiStar_succ, opucPerturbedPhi_succ, opucPerturbedPsi_succ,
      opucPerturbedPhiStar_succ, wronskian_step_identity ha,
      opucOrthonormalPsi_wronskian hsupp m, pow_succ']
    ring

/-! ### Herglotz Integral Representations and Herglotz–Wronskian Remainder Identities -/

private lemma continuous_circle_coe : Continuous ((↑) : Circle → ℂ) :=
  (Isometry.of_dist_eq (fun (_ _ : Circle) ↦ rfl) : Isometry ((↑) : Circle → ℂ)).continuous

private lemma integrable_herglotz_mul_continuous {μ : Measure Circle} [IsFiniteMeasure μ]
    {z : ℂ} (hz : ‖z‖ < 1) {g : Circle → ℂ} (hg : Continuous g) :
    Integrable (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) * g ξ) μ := by
  have hcont : Continuous fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) * g ξ := by
    refine ((continuous_circle_coe.add continuous_const).div
      (continuous_circle_coe.sub continuous_const) fun ξ ↦ ?_).mul hg
    intro h0
    have hnorm : ‖(ξ : ℂ)‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
    have h1 : ‖(ξ : ℂ)‖ = 1 := Circle.norm_coe ξ
    linarith
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_opucOrthonormalPhi_zero_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ξ : Circle, (opucOrthonormalPhi μ n).eval (ξ : ℂ) ∂μ = 0 := by
  have hlt : (1 : ℂ[X]).degree < (n : WithBot ℕ) := by
    rw [degree_one]
    exact WithBot.coe_lt_coe.mpr hn
  have h := opucOrthonormalPhi_orthog_of_degree_lt hsupp n hlt
  simpa [circlePolyInner_def] using h

private lemma integral_X_mul_opucOrthonormalPhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    ∫ ξ : Circle, (ξ : ℂ) * (opucOrthonormalPhi μ n).eval (ξ : ℂ) ∂μ =
      (-verblunskyAlpha μ (n + 1)) * Real.sqrt (opucNormSq μ n) := by
  let a := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))
  have ha : starRingEnd ℂ a = -verblunskyAlpha μ (n + 1) := by simp [a]
  have hrec := opucOrthonormalPhi_succ_eq hsupp n
  have hX : X * opucOrthonormalPhi μ n =
      ((Real.sqrt (1 - ‖a‖ ^ 2)) : ℂ) • opucOrthonormalPhi μ (n + 1) +
        C (starRingEnd ℂ a) * opucOrthonormalPhiStar μ n := by
    have h1_pos : 0 < 1 - ‖a‖ ^ 2 := by
      have : ‖a‖ < 1 := by simpa [a] using norm_verblunskyAlpha_lt_one hsupp n
      have : ‖a‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ this (norm_nonneg _) (by norm_num)
      linarith
    have hsq_ne : Real.sqrt (1 - ‖a‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
    have hs : ((Real.sqrt (1 - ‖a‖ ^ 2)) : ℂ) • opucOrthonormalPhi μ (n + 1) =
        X * opucOrthonormalPhi μ n - C (starRingEnd ℂ a) * opucOrthonormalPhiStar μ n := by
      rw [hrec]
      rw [← mul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq_ne,
        Complex.ofReal_one, one_smul]
    exact eq_add_of_sub_eq hs.symm
  have h1 : ∫ ξ : Circle, (opucOrthonormalPhi μ (n + 1)).eval (ξ : ℂ) ∂μ = 0 :=
    integral_opucOrthonormalPhi_zero_eq hsupp (Nat.succ_pos n)
  have h2 : ∫ ξ : Circle, (opucOrthonormalPhiStar μ n).eval (ξ : ℂ) ∂μ =
      (Real.sqrt (opucNormSq μ n) : ℂ) := by
    have hstar1 : circlePolyInner μ (opucOrthonormalPhiStar μ n) 1 =
        (Real.sqrt (opucNormSq μ n) : ℂ) := by
      rw [opucOrthonormalPhiStar_def, circlePolyInner_smul_left, opucPhiStar_def, ← pow_zero X,
        circlePolyInner_circleStar_X_pow μ (degree_opucPhi μ n).le (Nat.zero_le n), Nat.sub_zero,
        circlePolyInner_conj_symm, ← opucPhi_inner_self_eq_X_pow hsupp n, ← coe_opucNormSq μ n,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      have hpos : 0 < opucNormSq μ n := opucNormSq_pos hsupp n
      norm_cast
      rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hpos), Real.mul_self_sqrt hpos.le]
    simpa [circlePolyInner_def] using hstar1
  have hint1 : Integrable (fun ξ : Circle ↦ (opucOrthonormalPhi μ (n + 1)).eval (ξ : ℂ)) μ :=
    integrable_eval_circle μ _
  have hint2 : Integrable (fun ξ : Circle ↦ (opucOrthonormalPhiStar μ n).eval (ξ : ℂ)) μ :=
    integrable_eval_circle μ _
  have hfun : (fun ξ : Circle ↦ (ξ : ℂ) * (opucOrthonormalPhi μ n).eval (ξ : ℂ)) =
      fun ξ : Circle ↦ (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) *
          (opucOrthonormalPhi μ (n + 1)).eval (ξ : ℂ) +
        starRingEnd ℂ a * (opucOrthonormalPhiStar μ n).eval (ξ : ℂ) := by
    ext ξ
    have hx := congrArg (fun p : ℂ[X] ↦ p.eval (ξ : ℂ)) hX
    simpa [smul_eq_C_mul] using hx
  rw [hfun, integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul, h1, mul_zero, zero_add, h2, ha]

private lemma herglotz_kernel_opuc_step {μ : Measure Circle} [IsFiniteMeasure μ]
    {z : ℂ} (hz : ‖z‖ < 1) (p : ℂ[X]) :
    ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
        ((X * p).eval (ξ : ℂ) - (X * p).eval z) ∂μ =
      z * ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
          (p.eval (ξ : ℂ) - p.eval z) ∂μ +
        ∫ ξ : Circle, (ξ : ℂ) * p.eval (ξ : ℂ) ∂μ +
        z * ∫ ξ : Circle, p.eval (ξ : ℂ) ∂μ := by
  have hne : ∀ ξ : Circle, (ξ : ℂ) - z ≠ 0 := fun ξ h0 ↦ by
    have hnorm : ‖(ξ : ℂ)‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
    rw [Circle.norm_coe] at hnorm
    linarith
  have heq : (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
      ((X * p).eval (ξ : ℂ) - (X * p).eval z)) =
      fun ξ : Circle ↦
        z * ((((ξ : ℂ) + z) / ((ξ : ℂ) - z)) * (p.eval (ξ : ℂ) - p.eval z)) +
          ((ξ : ℂ) * p.eval (ξ : ℂ) + z * p.eval (ξ : ℂ)) := by
    ext ξ
    simp only [eval_mul, eval_X]
    field_simp [hne ξ]
    ring
  have hint1 : Integrable (fun ξ : Circle ↦
      z * ((((ξ : ℂ) + z) / ((ξ : ℂ) - z)) * (p.eval (ξ : ℂ) - p.eval z))) μ :=
    (integrable_herglotz_mul_continuous hz
      ((p.continuous.comp continuous_circle_coe).sub continuous_const)).const_mul z
  have hint2 : Integrable (fun ξ : Circle ↦ (ξ : ℂ) * p.eval (ξ : ℂ)) μ :=
    (integrable_eval_circle μ (X * p)).congr
      (Filter.Eventually.of_forall fun ξ ↦ by simp only [eval_mul, eval_X])
  have hint3 : Integrable (fun ξ : Circle ↦ z * p.eval (ξ : ℂ)) μ :=
    (integrable_eval_circle μ p).const_mul z
  have hint23 : Integrable (fun ξ : Circle ↦ (ξ : ℂ) * p.eval (ξ : ℂ) + z * p.eval (ξ : ℂ)) μ :=
    hint2.add hint3
  rw [heq, integral_add hint1 hint23, integral_add hint2 hint3,
    integral_const_mul, integral_const_mul]
  ring

private lemma eval_opucOrthonormalPsi_and_star_of_norm_lt_one {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 ≤ n → (opucOrthonormalPsi μ n).eval z =
      ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
        ((opucOrthonormalPhi μ n).eval (ξ : ℂ) - (opucOrthonormalPhi μ n).eval z) ∂μ) ∧
    ((opucOrthonormalPsiStar μ n).eval z = (Real.sqrt (opucNormSq μ n) : ℂ) -
      ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
        ((opucOrthonormalPhiStar μ n).eval (ξ : ℂ) - (opucOrthonormalPhiStar μ n).eval z) ∂μ) := by
  induction n with
  | zero =>
    refine ⟨fun h0 ↦ absurd h0 (by omega), ?_⟩
    rw [opucOrthonormalPsiStar_zero, eval_C, opucNormSq_zero]
    simp [opucOrthonormalPhiStar_zero]
  | succ k ih =>
    rcases ih with ⟨ih_psi, ih_star⟩
    let a := -starRingEnd ℂ (verblunskyAlpha μ (k + 1))
    let s : ℂ := ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ)
    have ha_conj : starRingEnd ℂ a = -verblunskyAlpha μ (k + 1) := by simp [a]
    have hphi_rec := opucOrthonormalPhi_succ_eq hsupp k
    have hstar_rec := opucOrthonormalPhiStar_succ_eq hsupp k
    have hpsi_rec := opucOrthonormalPsi_succ_eq hsupp k
    have hpsis_rec := opucOrthonormalPsiStar_succ_eq hsupp k
    have hint_phi : Integrable (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
        ((X * opucOrthonormalPhi μ k).eval (ξ : ℂ) -
          (X * opucOrthonormalPhi μ k).eval z)) μ :=
      integrable_herglotz_mul_continuous hz
        (((X * opucOrthonormalPhi μ k).continuous.comp continuous_circle_coe).sub continuous_const)
    have hint_star : Integrable (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
        ((opucOrthonormalPhiStar μ k).eval (ξ : ℂ) -
          (opucOrthonormalPhiStar μ k).eval z)) μ :=
      integrable_herglotz_mul_continuous hz
        (((opucOrthonormalPhiStar μ k).continuous.comp continuous_circle_coe).sub continuous_const)
    have hXphi_int : ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
        ((X * opucOrthonormalPhi μ k).eval (ξ : ℂ) -
          (X * opucOrthonormalPhi μ k).eval z) ∂μ =
        z * (opucOrthonormalPsi μ k).eval z +
          starRingEnd ℂ a * (Real.sqrt (opucNormSq μ k) : ℂ) := by
      rw [herglotz_kernel_opuc_step hz (opucOrthonormalPhi μ k),
        integral_X_mul_opucOrthonormalPhi hsupp k, ← ha_conj]
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0 : ∫ ξ : Circle, (opucOrthonormalPhi μ 0).eval (ξ : ℂ) ∂μ =
            (Real.sqrt (μ.real Set.univ) : ℂ) := by
          have hm_pos : 0 < μ.real Set.univ := by
            simpa [opucNormSq_zero] using opucNormSq_pos hsupp 0
          rw [opucOrthonormalPhi_zero]
          simp only [eval_C, integral_const, Complex.real_smul, Measure.real]
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
          congr 1
          change μ.real Set.univ * (Real.sqrt (μ.real Set.univ))⁻¹ = Real.sqrt (μ.real Set.univ)
          rw [← div_eq_mul_inv, Real.div_sqrt]
        have hker0 : ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
            ((opucOrthonormalPhi μ 0).eval (ξ : ℂ) - (opucOrthonormalPhi μ 0).eval z) ∂μ = 0 := by
          simp [opucOrthonormalPhi_zero]
        rw [hker0, mul_zero, zero_add, h0, opucNormSq_zero, opucOrthonormalPsi_zero, eval_C]
        ring
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rw [← ih_psi hk1, integral_opucOrthonormalPhi_zero_eq hsupp hk1, mul_zero, add_zero]
    have hT_phi_succ : ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
        ((opucOrthonormalPhi μ (k + 1)).eval (ξ : ℂ) -
          (opucOrthonormalPhi μ (k + 1)).eval z) ∂μ =
        (opucOrthonormalPsi μ (k + 1)).eval z := by
      have hfun : (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
          ((opucOrthonormalPhi μ (k + 1)).eval (ξ : ℂ) -
            (opucOrthonormalPhi μ (k + 1)).eval z)) =
          fun ξ : Circle ↦ s * ((((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
              ((X * opucOrthonormalPhi μ k).eval (ξ : ℂ) -
                (X * opucOrthonormalPhi μ k).eval z)) -
            (s * starRingEnd ℂ a) * ((((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
              ((opucOrthonormalPhiStar μ k).eval (ξ : ℂ) -
                (opucOrthonormalPhiStar μ k).eval z)) := by
        ext ξ
        rw [hphi_rec, smul_eq_C_mul]
        simp only [eval_mul, eval_C, eval_sub]
        ring
      have hstar_int : ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
          ((opucOrthonormalPhiStar μ k).eval (ξ : ℂ) -
            (opucOrthonormalPhiStar μ k).eval z) ∂μ =
          (Real.sqrt (opucNormSq μ k) : ℂ) - (opucOrthonormalPsiStar μ k).eval z := by
        rw [ih_star]; ring
      rw [hfun, integral_sub (hint_phi.const_mul _) (hint_star.const_mul _),
        integral_const_mul, integral_const_mul, hXphi_int, hstar_int,
        hpsi_rec, smul_eq_C_mul, eval_mul, eval_C, eval_add, eval_mul, eval_X, eval_mul, eval_C]
      dsimp [s]
      ring
    have hT_star_succ : (opucOrthonormalPsiStar μ (k + 1)).eval z =
        (Real.sqrt (opucNormSq μ (k + 1)) : ℂ) -
          ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
            ((opucOrthonormalPhiStar μ (k + 1)).eval (ξ : ℂ) -
              (opucOrthonormalPhiStar μ (k + 1)).eval z) ∂μ := by
      have hfun : (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
          ((opucOrthonormalPhiStar μ (k + 1)).eval (ξ : ℂ) -
            (opucOrthonormalPhiStar μ (k + 1)).eval z)) =
          fun ξ : Circle ↦ s * ((((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
              ((opucOrthonormalPhiStar μ k).eval (ξ : ℂ) -
                (opucOrthonormalPhiStar μ k).eval z)) -
            (s * a) * ((((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
              ((X * opucOrthonormalPhi μ k).eval (ξ : ℂ) -
                (X * opucOrthonormalPhi μ k).eval z)) := by
        ext ξ
        rw [hstar_rec, smul_eq_C_mul]
        simp only [eval_mul, eval_C, eval_sub, mul_assoc]
        ring
      have ha_norm : ‖a‖ = ‖verblunskyAlpha μ (k + 1)‖ := by simp [a]
      have hρ_pos : 0 < 1 - ‖a‖ ^ 2 := by
        rw [ha_norm, ← opucRho_def]; exact opucRho_succ_pos hsupp k
      have hsqrt_succ : (Real.sqrt (opucNormSq μ (k + 1)) : ℂ) =
          ((Real.sqrt (1 - ‖a‖ ^ 2)) : ℂ) * (Real.sqrt (opucNormSq μ k) : ℂ) := by
        rw [opucNormSq_succ hsupp k, ← ha_norm, Real.sqrt_mul hρ_pos.le, Complex.ofReal_mul]
      have h1_eq : (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) = s * ((1 - a * starRingEnd ℂ a) : ℂ) := by
        have haa : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [haa, show (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
        dsimp [s]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_eq_div]
        congr 1
        rw [eq_div_iff (Real.sqrt_pos.mpr hρ_pos).ne', Real.mul_self_sqrt hρ_pos.le]
      have hstar_int : ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
          ((opucOrthonormalPhiStar μ k).eval (ξ : ℂ) -
            (opucOrthonormalPhiStar μ k).eval z) ∂μ =
          (Real.sqrt (opucNormSq μ k) : ℂ) - (opucOrthonormalPsiStar μ k).eval z := by
        rw [ih_star]; ring
      have hsub_star :
          s * ((Real.sqrt (opucNormSq μ k) : ℂ) - (opucOrthonormalPsiStar μ k).eval z) -
            s * a * (z * (opucOrthonormalPsi μ k).eval z +
              starRingEnd ℂ a * (Real.sqrt (opucNormSq μ k) : ℂ)) =
          ((Real.sqrt (1 - ‖a‖ ^ 2)) : ℂ) * (Real.sqrt (opucNormSq μ k) : ℂ) -
            s * ((opucOrthonormalPsiStar μ k).eval z +
              a * z * (opucOrthonormalPsi μ k).eval z) := by
        rw [h1_eq]; ring
      rw [hfun, integral_sub (hint_star.const_mul _) (hint_phi.const_mul _),
        integral_const_mul, integral_const_mul, hXphi_int, hstar_int,
        hpsis_rec, smul_eq_C_mul, eval_mul, eval_C, eval_add, eval_mul, eval_mul, eval_C, eval_X,
        hsqrt_succ, hsub_star]
      simp only [s, a, sub_sub_cancel]
    exact ⟨fun _ ↦ hT_phi_succ.symm, hT_star_succ⟩

/-- **Herglotz integral representation for `opucOrthonormalPsi`**: for `n ≥ 1` and `‖z‖ < 1`,
`ψ_n(z) = ∫ ξ : Circle, ((ξ + z) / (ξ - z)) * (φ_n(ξ) - φ_n(z)) ∂μ`. -/
theorem eval_opucOrthonormalPsi_of_norm_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    (opucOrthonormalPsi μ n).eval z =
      ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
        ((opucOrthonormalPhi μ n).eval (ξ : ℂ) - (opucOrthonormalPhi μ n).eval z) ∂μ :=
  (eval_opucOrthonormalPsi_and_star_of_norm_lt_one hsupp n hz).1 hn

/-- **Herglotz integral representation for `opucOrthonormalPsiStar`**: for all `n : ℕ` and
`‖z‖ < 1`,
`ψ_n^*(z) = √(opucNormSq μ n) - ∫ ξ : Circle, ((ξ + z) / (ξ - z)) * (φ_n^*(ξ) - φ_n^*(z)) ∂μ`.
-/
theorem eval_opucOrthonormalPsiStar_of_norm_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (opucOrthonormalPsiStar μ n).eval z = (Real.sqrt (opucNormSq μ n) : ℂ) -
      ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
        ((opucOrthonormalPhiStar μ n).eval (ξ : ℂ) - (opucOrthonormalPhiStar μ n).eval z) ∂μ :=
  (eval_opucOrthonormalPsi_and_star_of_norm_lt_one hsupp n hz).2

private lemma herglotz_kernel_geom_expansion (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (ξ : Circle) :
    (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) =
      1 + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), z ^ k * (starRingEnd ℂ (ξ : ℂ)) ^ k +
        2 * z ^ (m + 1) * (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) := by
  have hne : (ξ : ℂ) - z ≠ 0 := fun h0 ↦ by
    have hnorm : ‖(ξ : ℂ)‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
    rw [Circle.norm_coe] at hnorm; linarith
  have hξ : (ξ : ℂ) * starRingEnd ℂ (ξ : ℂ) = 1 := by rw [Complex.mul_conj]; simp
  induction m with
  | zero =>
    simp only [zero_add, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, pow_zero, pow_one,
      mul_one]
    field_simp [hne]
    ring
  | succ m ih =>
    rw [ih]
    have hico : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      have hm1 : 1 ≤ m + 1 := by omega
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    rw [hico, Finset.sum_insert hnot, mul_add]
    have hstep :
        2 * z ^ (m + 1) * (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) =
          2 * (z ^ (m + 1) * (starRingEnd ℂ (ξ : ℂ)) ^ (m + 1)) +
            2 * z ^ (m + 1 + 1) * (starRingEnd ℂ (ξ : ℂ)) ^ (m + 1) / ((ξ : ℂ) - z) := by
      field_simp [hne]
      have hpow : z ^ (m + 1) * starRingEnd ℂ (ξ : ℂ) ^ m *
          ((ξ : ℂ) * starRingEnd ℂ (ξ : ℂ)) =
          z ^ (m + 1) * starRingEnd ℂ (ξ : ℂ) ^ (m + 1) * ((ξ : ℂ) - z) +
            z ^ (m + 1 + 1) * starRingEnd ℂ (ξ : ℂ) ^ (m + 1) := by
        rw [pow_succ, pow_succ]; ring
      calc
        z ^ (m + 1) * starRingEnd ℂ (ξ : ℂ) ^ m
            = z ^ (m + 1) * starRingEnd ℂ (ξ : ℂ) ^ m *
                ((ξ : ℂ) * starRingEnd ℂ (ξ : ℂ)) := by rw [hξ, mul_one]
        _ = (starRingEnd ℂ (ξ : ℂ)) ^ (m + 1) * (z ^ (m + 1) * ((ξ : ℂ) - z) +
              z ^ (m + 1 + 1)) := by rw [hpow]; ring
    rw [hstep]; ring

private lemma integrable_inv_sub_mul_continuous {μ : Measure Circle} [IsFiniteMeasure μ]
    {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) {g : Circle → ℂ} (hg : Continuous g) :
    Integrable (fun ξ : Circle ↦ (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) * g ξ) μ := by
  have hcont : Continuous fun ξ : Circle ↦
      (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) * g ξ := by
    refine ((((continuous_star.comp continuous_circle_coe).pow m).div
      (continuous_circle_coe.sub continuous_const) fun ξ h0 ↦ ?_)).mul hg
    have hnorm : ‖(ξ : ℂ)‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
    have h1 : ‖(ξ : ℂ)‖ = 1 := Circle.norm_coe ξ
    linarith
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_herglotz_mul_poly_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) (p : ℂ[X]) (c0 : ℂ)
    (h0 : ∫ ξ : Circle, p.eval (ξ : ℂ) ∂μ = c0)
    (hk : ∀ k ∈ Finset.Ico 1 (m + 1), circlePolyInner μ p (X ^ k) = 0) :
    ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) * p.eval (ξ : ℂ) ∂μ =
      c0 + 2 * z ^ (m + 1) * ∫ ξ : Circle,
        (starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) * p.eval (ξ : ℂ) ∂μ := by
  have hexp : (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) * p.eval (ξ : ℂ)) =
      fun ξ : Circle ↦ p.eval (ξ : ℂ) +
        (∑ k ∈ Finset.Ico 1 (m + 1),
          (2 * z ^ k) * (p.eval (ξ : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ k)) +
        (2 * z ^ (m + 1)) * ((starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) * p.eval (ξ : ℂ)) := by
    ext ξ
    rw [herglotz_kernel_geom_expansion m hz ξ, add_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · rw [one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  have h0_int : Integrable (fun ξ : Circle ↦ p.eval (ξ : ℂ)) μ := integrable_eval_circle μ p
  have hk_int : ∀ k : ℕ, Integrable (fun ξ : Circle ↦
      (2 * z ^ k) * (p.eval (ξ : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ k)) μ := fun k ↦
    ((integrable_mul_star_eval_circle μ p (X ^ k)).congr
      (Filter.Eventually.of_forall fun ξ ↦ by simp)).const_mul _
  have hgen_int : ∀ s : Finset ℕ, Integrable (fun ξ : Circle ↦ ∑ k ∈ s,
      (2 * z ^ k) * (p.eval (ξ : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ k)) μ := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert k s hks ihs =>
      simp_rw [Finset.sum_insert hks]
      exact (hk_int k).add ihs
  have hsum_int : Integrable (fun ξ : Circle ↦ ∑ k ∈ Finset.Ico 1 (m + 1),
      (2 * z ^ k) * (p.eval (ξ : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ k)) μ :=
    hgen_int (Finset.Ico 1 (m + 1))
  have hrem_int : Integrable (fun ξ : Circle ↦
      (2 * z ^ (m + 1)) * ((starRingEnd ℂ (ξ : ℂ)) ^ m / ((ξ : ℂ) - z) * p.eval (ξ : ℂ))) μ :=
    (integrable_inv_sub_mul_continuous hz m (p.continuous.comp continuous_circle_coe)).const_mul _
  have h0sum_int : Integrable (fun ξ : Circle ↦ p.eval (ξ : ℂ) +
      ∑ k ∈ Finset.Ico 1 (m + 1),
        (2 * z ^ k) * (p.eval (ξ : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ k)) μ :=
    h0_int.add hsum_int
  have hsum0 : ∫ ξ : Circle, ∑ k ∈ Finset.Ico 1 (m + 1),
      (2 * z ^ k) * (p.eval (ξ : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ k) ∂μ = 0 := by
    have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, circlePolyInner μ p (X ^ k) = 0) →
        ∫ ξ : Circle, ∑ k ∈ s,
          (2 * z ^ k) * (p.eval (ξ : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ k) ∂μ = 0 := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp
      | @insert k s hks ihs =>
        have hk0 : ∫ ξ : Circle,
            (2 * z ^ k) * (p.eval (ξ : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ k) ∂μ = 0 := by
          rw [integral_const_mul]
          have heq : ∫ ξ : Circle, p.eval (ξ : ℂ) * (starRingEnd ℂ (ξ : ℂ)) ^ k ∂μ = 0 := by
            simpa [circlePolyInner_def] using hs k (Finset.mem_insert_self k s)
          rw [heq, mul_zero]
        simp_rw [Finset.sum_insert hks]
        rw [integral_add (hk_int k) (hgen_int s), hk0,
          ihs (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)), zero_add]
    exact hgen (Finset.Ico 1 (m + 1)) hk
  rw [hexp, integral_add h0sum_int hrem_int, integral_add h0_int hsum_int,
    h0, hsum0, add_zero, integral_const_mul]

/-- **Herglotz–Wronskian identity for `opucOrthonormalPhi` and `opucOrthonormalPsi`**:
for `n ≥ 1` and `‖z‖ < 1`,
`F(z) φ_n(z) + ψ_n(z) = 2 * z ^ n * ∫ ξ, conj(ξ)^(n-1) / (ξ - z) * φ_n(ξ) ∂μ`,
where `F = μ.herglotzTransform`. -/
theorem herglotzTransform_mul_opucOrthonormalPhi_add_opucOrthonormalPsi
    {μ : Measure Circle} [IsFiniteMeasure μ] (hsupp : μ.support.Infinite)
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    μ.herglotzTransform z * (opucOrthonormalPhi μ n).eval z +
        (opucOrthonormalPsi μ n).eval z =
      2 * z ^ n * ∫ ξ : Circle,
        (starRingEnd ℂ (ξ : ℂ)) ^ (n - 1) / ((ξ : ℂ) - z) *
          (opucOrthonormalPhi μ n).eval (ξ : ℂ) ∂μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [eval_opucOrthonormalPsi_of_norm_lt_one hsupp hn hz, Measure.herglotzTransform_def]
  have hint_herg : Integrable (fun ξ : Circle ↦ ((ξ : ℂ) + z) / ((ξ : ℂ) - z)) μ := by
    simpa using integrable_herglotz_mul_continuous hz (continuous_const (y := (1 : ℂ)))
  have hint_phi : Integrable (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
      (opucOrthonormalPhi μ (m + 1)).eval (ξ : ℂ)) μ :=
    integrable_herglotz_mul_continuous hz ((opucOrthonormalPhi μ (m + 1)).continuous.comp
      continuous_circle_coe)
  have hint_const : Integrable (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
      (opucOrthonormalPhi μ (m + 1)).eval z) μ := hint_herg.mul_const _
  have hsplit : (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
      ((opucOrthonormalPhi μ (m + 1)).eval (ξ : ℂ) - (opucOrthonormalPhi μ (m + 1)).eval z)) =
      fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
          (opucOrthonormalPhi μ (m + 1)).eval (ξ : ℂ) -
        (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) * (opucOrthonormalPhi μ (m + 1)).eval z := by
    ext ξ; ring
  rw [hsplit, integral_sub hint_phi hint_const, integral_mul_const, add_sub_cancel]
  have h := integral_herglotz_mul_poly_eq hz m (opucOrthonormalPhi μ (m + 1)) 0
    (integral_opucOrthonormalPhi_zero_eq hsupp (Nat.succ_pos m)) fun k hkm ↦
    opucOrthonormalPhi_orthog_of_degree_lt hsupp (m + 1)
      (by
        have hlt : k < m + 1 := (Finset.mem_Ico.mp hkm).2
        rw [degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hlt)
  simpa [zero_add] using h

/-- **Herglotz–Wronskian identity for `opucOrthonormalPhiStar` and `opucOrthonormalPsiStar`**:
for every `n : ℕ` and `‖z‖ < 1`,
`F(z) φ_n^*(z) - ψ_n^*(z) = 2 * z ^ (n + 1) * ∫ ξ, conj(ξ)^n / (ξ - z) * φ_n^*(ξ) ∂μ`,
where `F = μ.herglotzTransform`. -/
theorem herglotzTransform_mul_opucOrthonormalPhiStar_sub_opucOrthonormalPsiStar
    {μ : Measure Circle} [IsFiniteMeasure μ] (hsupp : μ.support.Infinite)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    μ.herglotzTransform z * (opucOrthonormalPhiStar μ n).eval z -
        (opucOrthonormalPsiStar μ n).eval z =
      2 * z ^ (n + 1) * ∫ ξ : Circle,
        (starRingEnd ℂ (ξ : ℂ)) ^ n / ((ξ : ℂ) - z) *
          (opucOrthonormalPhiStar μ n).eval (ξ : ℂ) ∂μ := by
  rw [eval_opucOrthonormalPsiStar_of_norm_lt_one hsupp n hz, Measure.herglotzTransform_def]
  have hint_herg : Integrable (fun ξ : Circle ↦ ((ξ : ℂ) + z) / ((ξ : ℂ) - z)) μ := by
    simpa using integrable_herglotz_mul_continuous hz (continuous_const (y := (1 : ℂ)))
  have hint_phi : Integrable (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
      (opucOrthonormalPhiStar μ n).eval (ξ : ℂ)) μ :=
    integrable_herglotz_mul_continuous hz ((opucOrthonormalPhiStar μ n).continuous.comp
      continuous_circle_coe)
  have hint_const : Integrable (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
      (opucOrthonormalPhiStar μ n).eval z) μ := hint_herg.mul_const _
  have hsplit : (fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
      ((opucOrthonormalPhiStar μ n).eval (ξ : ℂ) - (opucOrthonormalPhiStar μ n).eval z)) =
      fun ξ : Circle ↦ (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
          (opucOrthonormalPhiStar μ n).eval (ξ : ℂ) -
        (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) * (opucOrthonormalPhiStar μ n).eval z := by
    ext ξ; ring
  rw [hsplit, integral_sub hint_phi hint_const, integral_mul_const]
  have hsub : (∫ ξ : Circle, ((ξ : ℂ) + z) / ((ξ : ℂ) - z) ∂μ) *
        (opucOrthonormalPhiStar μ n).eval z -
      ((Real.sqrt (opucNormSq μ n) : ℂ) -
        (∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
            (opucOrthonormalPhiStar μ n).eval (ξ : ℂ) ∂μ -
          (∫ ξ : Circle, ((ξ : ℂ) + z) / ((ξ : ℂ) - z) ∂μ) *
            (opucOrthonormalPhiStar μ n).eval z)) =
      ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)) *
          (opucOrthonormalPhiStar μ n).eval (ξ : ℂ) ∂μ -
        (Real.sqrt (opucNormSq μ n) : ℂ) := by ring
  rw [hsub]
  have h0_eq : ∫ ξ : Circle, (opucOrthonormalPhiStar μ n).eval (ξ : ℂ) ∂μ =
      (Real.sqrt (opucNormSq μ n) : ℂ) := by
    have hstar1 : circlePolyInner μ (opucOrthonormalPhiStar μ n) 1 =
        (Real.sqrt (opucNormSq μ n) : ℂ) := by
      rw [opucOrthonormalPhiStar_def, circlePolyInner_smul_left, opucPhiStar_def, ← pow_zero X,
        circlePolyInner_circleStar_X_pow μ (degree_opucPhi μ n).le (Nat.zero_le n), Nat.sub_zero,
        circlePolyInner_conj_symm, ← opucPhi_inner_self_eq_X_pow hsupp n, ← coe_opucNormSq μ n,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      have hpos : 0 < opucNormSq μ n := opucNormSq_pos hsupp n
      norm_cast
      rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hpos), Real.mul_self_sqrt hpos.le]
    simpa [circlePolyInner_def] using hstar1
  have h := integral_herglotz_mul_poly_eq hz n (opucOrthonormalPhiStar μ n)
      (Real.sqrt (opucNormSq μ n) : ℂ) h0_eq fun k hkm ↦ by
    have hk_mem := Finset.mem_Ico.mp hkm
    rw [opucOrthonormalPhiStar_def, circlePolyInner_smul_left,
      opucPhiStar_orthog_X_pow hsupp n hk_mem.1 (Nat.lt_succ_iff.mp hk_mem.2), mul_zero]
  rw [h, add_sub_cancel_left]

end Polynomial

end
