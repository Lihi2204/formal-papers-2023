module

public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import Papers.arxiv_2305_08618.Defs
public import Papers.arxiv_2305_08618.ThetaQuotients

/-!
# Modular $S$- and $T$-Transformations of $f_i, g_i, h_i$

This module formalizes Proposition 4.1 (lines 1332–1473) of Minoru Wakimoto's paper
*A note on Appell's functions related to the denominators of affine Lie superalgebras
$\widehat{sl}(2|1)$ and $\widehat{osp}(3|2)$* (`arXiv:2305.08618`):

- **Modular $S$-transformations** (Proposition 4.1 `1)`, lines 1335–1443):
  `Papers.arxiv_2305_08618.wakimotoF1_S` .. `Papers.arxiv_2305_08618.wakimotoF4_S`,
  `Papers.arxiv_2305_08618.wakimotoG1_S` .. `Papers.arxiv_2305_08618.wakimotoG4_S`, and
  `Papers.arxiv_2305_08618.wakimotoH1_S` .. `Papers.arxiv_2305_08618.wakimotoH4_S`
  under `ModularGroup.S • τ = -1 / τ`.
- **Modular $T$-transformations** (Proposition 4.1 `2)`, lines 1445–1471):
  `Papers.arxiv_2305_08618.wakimotoF1_T` .. `Papers.arxiv_2305_08618.wakimotoF4_T`,
  `Papers.arxiv_2305_08618.wakimotoG1_T` .. `Papers.arxiv_2305_08618.wakimotoG4_T`, and
  `Papers.arxiv_2305_08618.wakimotoH1_T` .. `Papers.arxiv_2305_08618.wakimotoH4_T`
  under `ModularGroup.T • τ = τ + 1`.

## Source correspondence

- Minoru Wakimoto, *A note on Appell's functions related to the denominators of affine Lie
  superalgebras $\widehat{\mathfrak{sl}}(2|1)$ and $\widehat{\mathfrak{osp}}(3|2)$*,
  `main.tex` (`arXiv:2305.08618`), Section `\label{sec:fi:gi:hi}`,
  Proposition 4.1 (lines 1332–1473).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex PeriodPair UpperHalfPlane PaperLib.UpperHalfPlane
open scoped Real UpperHalfPlane

namespace Papers.arxiv_2305_08618

/-! ### 1. Modular $S$-Transformations (Proposition 4.1 `1)`) -/

private lemma coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [modular_S_smul, coe_mk, neg_div, one_div, inv_neg]

private lemma notMem_S_smul_lattice_iff (τ : ℍ) (z : ℂ) :
    z / (τ : ℂ) ∉ (ModularGroup.S • τ).periodPair.lattice ↔ z ∉ τ.periodPair.lattice := by
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
    simp only [periodPair_ω₁, periodPair_ω₂, coe_S_smul, mul_one] at hmn
    refine PeriodPair.mem_lattice.mpr ⟨n, -m, ?_⟩
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one, Int.cast_neg]
    have hτ := τ.ne_zero
    have hm := congrArg (· * (τ : ℂ)) hmn
    field_simp [hτ] at hm ⊢
    rw [← hm]; ring
  · obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    simp only [periodPair_ω₁, periodPair_ω₂, coe_S_smul, mul_one, Int.cast_neg]
    have hτ := τ.ne_zero
    rw [← hmn]; field_simp [hτ]; ring

private lemma notMem_S_smul_lattice_add_half_iff (τ : ℍ) (z : ℂ) :
    z / (τ : ℂ) + 1 / 2 ∉ (ModularGroup.S • τ).periodPair.lattice ↔
      z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice := by
  have heq : z / (τ : ℂ) + 1 / 2 = (z + (τ : ℂ) / 2) / (τ : ℂ) := by
    field_simp [τ.ne_zero]
  rw [heq]; exact notMem_S_smul_lattice_iff τ (z + (τ : ℂ) / 2)

private lemma notMem_S_smul_lattice_add_half_tau_iff (τ : ℍ) (z : ℂ) :
    z / (τ : ℂ) + ((ModularGroup.S • τ : ℍ) : ℂ) / 2 ∉ (ModularGroup.S • τ).periodPair.lattice ↔
      z + 1 / 2 ∉ τ.periodPair.lattice := by
  have heq : z / (τ : ℂ) + ((ModularGroup.S • τ : ℍ) : ℂ) / 2 = (z - 1 / 2) / (τ : ℂ) := by
    rw [coe_S_smul]; field_simp [τ.ne_zero]; ring
  rw [heq, notMem_S_smul_lattice_iff]
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert τ.periodPair.lattice.add_mem h τ.one_mem_lattice_periodPair using 1; ring
  · convert τ.periodPair.lattice.sub_mem h τ.one_mem_lattice_periodPair using 1; ring

private lemma notMem_S_smul_lattice_add_one_add_tau_div_two_iff (τ : ℍ) (z : ℂ) :
    z / (τ : ℂ) + (1 + ((ModularGroup.S • τ : ℍ) : ℂ)) / 2 ∉
        (ModularGroup.S • τ).periodPair.lattice ↔
      z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice := by
  have heq : z / (τ : ℂ) + (1 + ((ModularGroup.S • τ : ℍ) : ℂ)) / 2 =
      (z + ((τ : ℂ) - 1) / 2) / (τ : ℂ) := by
    rw [coe_S_smul]; field_simp [τ.ne_zero]; ring
  rw [heq, notMem_S_smul_lattice_iff]
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert τ.periodPair.lattice.add_mem h τ.one_mem_lattice_periodPair using 1; ring
  · convert τ.periodPair.lattice.sub_mem h τ.one_mem_lattice_periodPair using 1; ring

private lemma theta00_S_zero (τ : ℍ) :
    (ModularGroup.S • τ).theta00 0 = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta00 0 := by
  simpa only [zero_div, sq, zero_mul, mul_zero, Complex.exp_zero, mul_one] using theta00_S τ 0

private lemma theta01_S_zero (τ : ℍ) :
    (ModularGroup.S • τ).theta01 0 = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta10 0 := by
  simpa only [zero_div, sq, zero_mul, mul_zero, Complex.exp_zero, mul_one] using theta01_S τ 0

private lemma theta10_S_zero (τ : ℍ) :
    (ModularGroup.S • τ).theta10 0 = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta01 0 := by
  simpa only [zero_div, sq, zero_mul, mul_zero, Complex.exp_zero, mul_one] using theta10_S τ 0

private lemma neg_I_mul_cpow_half_ne_zero (τ : ℍ) : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero)

private lemma neg_I_mul_cpow_half_sq (τ : ℍ) :
    ((-(Complex.I * (τ : ℂ))) ^ (1 / 2 : ℂ)) ^ 2 = -(Complex.I * (τ : ℂ)) := by
  have hne : -(Complex.I * (τ : ℂ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero τ.ne_zero)
  rw [sq, ← Complex.cpow_add _ _ hne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

private lemma exp_neg_pi_I_S_div_four_mul (τ : ℍ) (z : ℂ) :
    cexp (-π * Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ) / 4) *
        cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) =
      cexp (π * Complex.I / (τ : ℂ) * (z ^ 2 + 1 / 4)) := by
  rw [← Complex.exp_add, coe_S_smul]; congr 1; field_simp [τ.ne_zero]; ring

/-- Modular $S$-transformation of $f_1(\tau, z)$ (Proposition 4.1 `1)`, line 1340). -/
theorem wakimotoF1_S (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    wakimotoF1 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        ((τ : ℂ) * wakimotoF1 τ z - 1 / 2 * (τ : ℂ) * τ.theta00 z +
          1 / 2 * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta00 z) := by
  have h11 : τ.theta11 z ≠ 0 := mt (theta11_eq_zero_iff τ z).mp hz
  rw [wakimotoF1_eq_theta (ModularGroup.S • τ) ((notMem_S_smul_lattice_iff τ z).mpr hz),
    wakimotoF1_eq_theta τ hz, theta00_S_zero τ, theta01_S τ z, theta10_S τ z, theta11_S τ z,
    theta00_S τ z]
  field_simp [Complex.I_ne_zero, neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h11]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf

/-- Modular $S$-transformation of $f_2(\tau, z)$ (Proposition 4.1 `1)`, line 1347). -/
theorem wakimotoF2_S (τ : ℍ) {z : ℂ} (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    wakimotoF2 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        (-Complex.I * (τ : ℂ) * wakimotoF2 τ z + 1 / 2 * (τ : ℂ) * τ.theta11 z -
          1 / 2 * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta11 z) := by
  have h00 : τ.theta00 z ≠ 0 := mt (theta00_eq_zero_iff τ z).mp hz
  rw [wakimotoF2_eq_theta (ModularGroup.S • τ)
      ((notMem_S_smul_lattice_add_one_add_tau_div_two_iff τ z).mpr hz),
    wakimotoF2_eq_theta τ hz, theta00_S_zero τ, theta01_S τ z, theta10_S τ z, theta11_S τ z,
    theta00_S τ z]
  field_simp [neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h00]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf; simp only [Complex.I_sq]; ring

/-- Modular $S$-transformation of $f_3(\tau, z)$ (Proposition 4.1 `1)`, line 1354). -/
theorem wakimotoF3_S (τ : ℍ) {z : ℂ} (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    wakimotoF3 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        ((τ : ℂ) * wakimotoF4 τ z - 1 / 2 * (τ : ℂ) * τ.theta10 z +
          1 / 2 * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta10 z) := by
  have h01 : τ.theta01 z ≠ 0 := mt (theta01_eq_zero_iff τ z).mp hz
  rw [wakimotoF3_eq_theta (ModularGroup.S • τ) ((notMem_S_smul_lattice_add_half_iff τ z).mpr hz),
    wakimotoF4_eq_theta τ hz, theta00_S_zero τ, theta01_S τ z, theta10_S τ z, theta11_S τ z,
    theta00_S τ z]
  field_simp [neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h01]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf; simp only [I_pow_three]; ring

/-- Modular $S$-transformation of $f_4(\tau, z)$ (Proposition 4.1 `1)`, line 1361). -/
theorem wakimotoF4_S (τ : ℍ) {z : ℂ} (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    wakimotoF4 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        ((τ : ℂ) * wakimotoF3 τ z - 1 / 2 * (τ : ℂ) * τ.theta01 z +
          1 / 2 * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta01 z) := by
  have h10 : τ.theta10 z ≠ 0 := mt (theta10_eq_zero_iff τ z).mp hz
  rw [wakimotoF4_eq_theta (ModularGroup.S • τ)
      ((notMem_S_smul_lattice_add_half_tau_iff τ z).mpr hz),
    wakimotoF3_eq_theta τ hz, theta00_S_zero τ, theta01_S τ z, theta10_S τ z, theta11_S τ z,
    theta00_S τ z]
  field_simp [neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h10]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf; simp only [I_pow_three]; ring

/-- Modular $S$-transformation of $g_1(\tau, z)$ (Proposition 4.1 `1)`, line 1372). -/
theorem wakimotoG1_S (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    wakimotoG1 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        ((τ : ℂ) * wakimotoH1 τ z - 1 / 2 * (τ : ℂ) * τ.theta01 z) +
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I / (τ : ℂ) * (z ^ 2 + 1 / 4)) * τ.theta01 z := by
  have h11 : τ.theta11 z ≠ 0 := mt (theta11_eq_zero_iff τ z).mp hz
  rw [wakimotoG1_eq_theta (ModularGroup.S • τ) ((notMem_S_smul_lattice_iff τ z).mpr hz),
    wakimotoH1_eq_theta τ hz, theta10_S_zero τ, theta01_S τ z, theta00_S τ z, theta11_S τ z,
    theta10_S τ z, ← exp_neg_pi_I_S_div_four_mul τ z]
  field_simp [Complex.I_ne_zero, neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h11]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf

/-- Modular $S$-transformation of $g_2(\tau, z)$ (Proposition 4.1 `1)`, line 1379). -/
theorem wakimotoG2_S (τ : ℍ) {z : ℂ} (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    wakimotoG2 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        (Complex.I * (τ : ℂ) * wakimotoH2 τ z - 1 / 2 * (τ : ℂ) * τ.theta11 z) +
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I / (τ : ℂ) * (z ^ 2 + 1 / 4)) * τ.theta11 z := by
  have h01 : τ.theta01 z ≠ 0 := mt (theta01_eq_zero_iff τ z).mp hz
  rw [wakimotoG2_eq_theta (ModularGroup.S • τ) ((notMem_S_smul_lattice_add_half_iff τ z).mpr hz),
    wakimotoH2_eq_theta τ hz, theta10_S_zero τ, theta01_S τ z, theta00_S τ z, theta10_S τ z,
    theta11_S τ z, ← exp_neg_pi_I_S_div_four_mul τ z]
  field_simp [neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h01]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf; simp only [Complex.I_sq]; ring

/-- Modular $S$-transformation of $g_3(\tau, z)$ (Proposition 4.1 `1)`, line 1387). -/
theorem wakimotoG3_S (τ : ℍ) {z : ℂ} (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    wakimotoG3 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        ((τ : ℂ) * wakimotoH3 τ z - 1 / 2 * (τ : ℂ) * τ.theta00 z) +
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I / (τ : ℂ) * (z ^ 2 + 1 / 4)) * τ.theta00 z := by
  have h10 : τ.theta10 z ≠ 0 := mt (theta10_eq_zero_iff τ z).mp hz
  rw [wakimotoG3_eq_theta (ModularGroup.S • τ)
      ((notMem_S_smul_lattice_add_half_tau_iff τ z).mpr hz),
    wakimotoH3_eq_theta τ hz, theta10_S_zero τ, theta10_S τ z, theta11_S τ z, theta01_S τ z,
    theta00_S τ z, ← exp_neg_pi_I_S_div_four_mul τ z]
  field_simp [neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h10]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf; simp only [I_pow_three]; ring

/-- Modular $S$-transformation of $g_4(\tau, z)$ (Proposition 4.1 `1)`, line 1395). -/
theorem wakimotoG4_S (τ : ℍ) {z : ℂ} (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    wakimotoG4 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        ((τ : ℂ) * wakimotoH4 τ z - 1 / 2 * (τ : ℂ) * τ.theta10 z) +
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I / (τ : ℂ) * (z ^ 2 + 1 / 4)) * τ.theta10 z := by
  have h00 : τ.theta00 z ≠ 0 := mt (theta00_eq_zero_iff τ z).mp hz
  rw [wakimotoG4_eq_theta (ModularGroup.S • τ)
      ((notMem_S_smul_lattice_add_one_add_tau_div_two_iff τ z).mpr hz),
    wakimotoH4_eq_theta τ hz, theta10_S_zero τ, theta11_S τ z, theta10_S τ z, theta00_S τ z,
    theta01_S τ z, ← exp_neg_pi_I_S_div_four_mul τ z]
  field_simp [neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h00]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf; simp only [I_pow_three]; ring

/-- Modular $S$-transformation of $h_1(\tau, z)$ (Proposition 4.1 `1)`, line 1407). -/
theorem wakimotoH1_S (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    wakimotoH1 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        ((τ : ℂ) * wakimotoG1 τ z -
          (τ : ℂ) * cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta10 z +
          1 / 2 * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta10 z) := by
  have h11 : τ.theta11 z ≠ 0 := mt (theta11_eq_zero_iff τ z).mp hz
  rw [wakimotoH1_eq_theta (ModularGroup.S • τ) ((notMem_S_smul_lattice_iff τ z).mpr hz),
    wakimotoG1_eq_theta τ hz, theta01_S_zero τ, theta10_S τ z, theta00_S τ z, theta11_S τ z,
    theta01_S τ z]
  field_simp [Complex.I_ne_zero, neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h11]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf

/-- Modular $S$-transformation of $h_2(\tau, z)$ (Proposition 4.1 `1)`, line 1416). -/
theorem wakimotoH2_S (τ : ℍ) {z : ℂ} (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    wakimotoH2 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        (Complex.I * (τ : ℂ) * wakimotoG2 τ z +
          (τ : ℂ) * cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta11 z -
          1 / 2 * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta11 z) := by
  have h10 : τ.theta10 z ≠ 0 := mt (theta10_eq_zero_iff τ z).mp hz
  rw [wakimotoH2_eq_theta (ModularGroup.S • τ)
      ((notMem_S_smul_lattice_add_half_tau_iff τ z).mpr hz),
    wakimotoG2_eq_theta τ hz, theta01_S_zero τ, theta00_S τ z, theta10_S τ z, theta01_S τ z,
    theta11_S τ z]
  field_simp [neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h10]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf; simp only [Complex.I_sq]; ring

/-- Modular $S$-transformation of $h_3(\tau, z)$ (Proposition 4.1 `1)`, line 1425). -/
theorem wakimotoH3_S (τ : ℍ) {z : ℂ} (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    wakimotoH3 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        ((τ : ℂ) * wakimotoG3 τ z -
          (τ : ℂ) * cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta00 z +
          1 / 2 * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta00 z) := by
  have h01 : τ.theta01 z ≠ 0 := mt (theta01_eq_zero_iff τ z).mp hz
  rw [wakimotoH3_eq_theta (ModularGroup.S • τ) ((notMem_S_smul_lattice_add_half_iff τ z).mpr hz),
    wakimotoG3_eq_theta τ hz, theta01_S_zero τ, theta11_S τ z, theta01_S τ z, theta10_S τ z,
    theta00_S τ z]
  field_simp [neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h01]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf; simp only [I_pow_three]; ring

/-- Modular $S$-transformation of $h_4(\tau, z)$ (Proposition 4.1 `1)`, line 1434). -/
theorem wakimotoH4_S (τ : ℍ) {z : ℂ} (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    wakimotoH4 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        ((τ : ℂ) * wakimotoG4 τ z -
          (τ : ℂ) * cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta01 z +
          1 / 2 * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * τ.theta01 z) := by
  have h00 : τ.theta00 z ≠ 0 := mt (theta00_eq_zero_iff τ z).mp hz
  rw [wakimotoH4_eq_theta (ModularGroup.S • τ)
      ((notMem_S_smul_lattice_add_one_add_tau_div_two_iff τ z).mpr hz),
    wakimotoG4_eq_theta τ hz, theta01_S_zero τ, theta01_S τ z, theta11_S τ z, theta00_S τ z,
    theta10_S τ z]
  field_simp [neg_I_mul_cpow_half_ne_zero τ, Complex.exp_ne_zero _, h00]
  ring_nf; rw [neg_I_mul_cpow_half_sq]; ring_nf; simp only [I_pow_three]; ring

/-! ### 2. Modular $T$-Transformations (Proposition 4.1 `2)`) -/

private lemma coe_T_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [modular_T_smul, coe_vadd, add_comm, Complex.ofReal_one]

private lemma exp_pi_I_int_sq (j : ℤ) : cexp (π * Complex.I * (j : ℂ) ^ 2) = (-1 : ℂ) ^ j := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self j
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  have hm' : (j : ℂ) * ((j : ℂ) - 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  linear_combination (π * Complex.I) * hm'

private lemma exp_pi_I_int_mul_sub_one (j : ℤ) :
    cexp (π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1))) = 1 := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self j
  rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  have hm' : (j : ℂ) * ((j : ℂ) - 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  rw [Complex.exp_zero]; linear_combination (π * Complex.I) * hm'

private lemma exp_pi_I_add_half_sq (j : ℤ) :
    cexp (π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2) = cexp (π * Complex.I / 4) := by
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self j
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  have hm' : (j : ℂ) * ((j : ℂ) + 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  linear_combination (π * Complex.I) * hm'

private lemma exp_pi_I_sq_sub_quarter (j : ℤ) :
    cexp (π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4)) = (-1 : ℂ) ^ j * cexp (-π * Complex.I / 4) := by
  rw [show π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) =
      π * Complex.I * (j : ℂ) ^ 2 + (-π * Complex.I / 4) by ring,
    Complex.exp_add, exp_pi_I_int_sq]

private lemma neg_one_zpow_two_mul_c (j : ℤ) : (-1 : ℂ) ^ (2 * j) = 1 := by
  rw [zpow_mul, zpow_two]; norm_num

private lemma exp_two_pi_I_int_mul_T (τ : ℍ) (j : ℤ) :
    cexp (2 * π * Complex.I * (j : ℂ) * ((ModularGroup.T • τ : ℍ) : ℂ)) =
      cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) := by
  rw [coe_T_smul, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨j, by ring⟩

private lemma exp_two_pi_I_add_half_mul_T (τ : ℍ) (j : ℤ) :
    cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * ((ModularGroup.T • τ : ℍ) : ℂ)) =
      -cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)) := by
  rw [coe_T_smul, show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * ((τ : ℂ) + 1) =
      (2 * π * Complex.I * (j : ℂ) + π * Complex.I) +
        2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ) by ring,
    Complex.exp_add, Complex.exp_add,
    show 2 * π * Complex.I * (j : ℂ) = (j : ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring

/-- Modular $T$-transformation $f_1(\tau + 1, z) = h_1(\tau, z)$
(Proposition 4.1 `2)`, line 1451). -/
theorem wakimotoF1_T (τ : ℍ) (z : ℂ) :
    wakimotoF1 (ModularGroup.T • τ) z = wakimotoH1 τ z := by
  refine (hasSum_wakimotoF1 (ModularGroup.T • τ) z).unique
    ((hasSum_wakimotoH1 τ z).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_int_mul_T, coe_T_smul,
    show 2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * ((τ : ℂ) + 1) =
      π * Complex.I * (j : ℂ) ^ 2 +
        (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_int_sq]

/-- Modular $T$-transformation $f_2(\tau + 1, z) = e^{\pi i / 4}\,h_2(\tau, z)$
(Proposition 4.1 `2)`, line 1452). -/
theorem wakimotoF2_T (τ : ℍ) (z : ℂ) :
    wakimotoF2 (ModularGroup.T • τ) z = cexp (π * Complex.I / 4) * wakimotoH2 τ z := by
  refine (hasSum_wakimotoF2 (ModularGroup.T • τ) z).unique
    (((hasSum_wakimotoH2 τ z).mul_left _).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_add_half_mul_T, mul_neg, ← sub_eq_add_neg, coe_T_smul]
  have hexp : cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * ((τ : ℂ) + 1)) =
      cexp (π * Complex.I / 4) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
    rw [show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * ((τ : ℂ) + 1) =
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 +
          (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
            π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
      Complex.exp_add, exp_pi_I_add_half_sq]
  rw [hexp]; ring

/-- Modular $T$-transformation $f_3(\tau + 1, z) = h_3(\tau, z)$
(Proposition 4.1 `2)`, line 1453). -/
theorem wakimotoF3_T (τ : ℍ) (z : ℂ) :
    wakimotoF3 (ModularGroup.T • τ) z = wakimotoH3 τ z := by
  refine (hasSum_wakimotoF3 (ModularGroup.T • τ) z).unique
    ((hasSum_wakimotoH3 τ z).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_int_mul_T, coe_T_smul,
    show 2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * ((τ : ℂ) + 1) =
      π * Complex.I * (j : ℂ) ^ 2 +
        (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_int_sq, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show j + j = 2 * j by ring, neg_one_zpow_two_mul_c, one_mul]

/-- Modular $T$-transformation $f_4(\tau + 1, z) = e^{\pi i / 4}\,h_4(\tau, z)$
(Proposition 4.1 `2)`, line 1454). -/
theorem wakimotoF4_T (τ : ℍ) (z : ℂ) :
    wakimotoF4 (ModularGroup.T • τ) z = cexp (π * Complex.I / 4) * wakimotoH4 τ z := by
  refine (hasSum_wakimotoF4 (ModularGroup.T • τ) z).unique
    (((hasSum_wakimotoH4 τ z).mul_left _).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_add_half_mul_T, mul_neg, sub_neg_eq_add, coe_T_smul,
    show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * ((τ : ℂ) + 1) =
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 +
        (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_add_half_sq]; ring

/-- Modular $T$-transformation $g_1(\tau + 1, z) = g_1(\tau, z)$
(Proposition 4.1 `2)`, line 1457). -/
theorem wakimotoG1_T (τ : ℍ) (z : ℂ) :
    wakimotoG1 (ModularGroup.T • τ) z = wakimotoG1 τ z := by
  refine (hasSum_wakimotoG1 (ModularGroup.T • τ) z).unique
    ((hasSum_wakimotoG1 τ z).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_int_mul_T, coe_T_smul,
    show 2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
        π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * ((τ : ℂ) + 1) =
      π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) +
        (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
          π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_int_mul_sub_one, one_mul]

/-- Modular $T$-transformation $g_2(\tau + 1, z) = g_2(\tau, z)$
(Proposition 4.1 `2)`, line 1458). -/
theorem wakimotoG2_T (τ : ℍ) (z : ℂ) :
    wakimotoG2 (ModularGroup.T • τ) z = wakimotoG2 τ z := by
  refine (hasSum_wakimotoG2 (ModularGroup.T • τ) z).unique
    ((hasSum_wakimotoG2 τ z).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_int_mul_T, coe_T_smul,
    show 2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
        π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * ((τ : ℂ) + 1) =
      π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) +
        (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
          π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_int_mul_sub_one]; ring

/-- Modular $T$-transformation $g_3(\tau + 1, z) = e^{-\pi i / 4}\,g_4(\tau, z)$
(Proposition 4.1 `2)`, line 1459). -/
theorem wakimotoG3_T (τ : ℍ) (z : ℂ) :
    wakimotoG3 (ModularGroup.T • τ) z = cexp (-π * Complex.I / 4) * wakimotoG4 τ z := by
  refine (hasSum_wakimotoG3 (ModularGroup.T • τ) z).unique
    (((hasSum_wakimotoG4 τ z).mul_left _).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_add_half_mul_T, mul_neg, sub_neg_eq_add, coe_T_smul,
    show 2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * ((τ : ℂ) + 1) =
      π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) +
        (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_sq_sub_quarter]; ring

/-- Modular $T$-transformation $g_4(\tau + 1, z) = e^{-\pi i / 4}\,g_3(\tau, z)$
(Proposition 4.1 `2)`, line 1460). -/
theorem wakimotoG4_T (τ : ℍ) (z : ℂ) :
    wakimotoG4 (ModularGroup.T • τ) z = cexp (-π * Complex.I / 4) * wakimotoG3 τ z := by
  refine (hasSum_wakimotoG4 (ModularGroup.T • τ) z).unique
    (((hasSum_wakimotoG3 τ z).mul_left _).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_add_half_mul_T, mul_neg, ← sub_eq_add_neg, coe_T_smul,
    show 2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * ((τ : ℂ) + 1) =
      π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) +
        (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_sq_sub_quarter,
    show (-1 : ℂ) ^ j * ((-1 : ℂ) ^ j * cexp (-π * Complex.I / 4) *
        cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ))) =
      ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (cexp (-π * Complex.I / 4) *
        cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ))) by ring,
    ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show j + j = 2 * j by ring,
    neg_one_zpow_two_mul_c, one_mul]; ring

/-- Modular $T$-transformation $h_1(\tau + 1, z) = f_1(\tau, z)$
(Proposition 4.1 `2)`, line 1466). -/
theorem wakimotoH1_T (τ : ℍ) (z : ℂ) :
    wakimotoH1 (ModularGroup.T • τ) z = wakimotoF1 τ z := by
  refine (hasSum_wakimotoH1 (ModularGroup.T • τ) z).unique
    ((hasSum_wakimotoF1 τ z).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_int_mul_T, coe_T_smul,
    show 2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * ((τ : ℂ) + 1) =
      π * Complex.I * (j : ℂ) ^ 2 +
        (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_int_sq, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show j + j = 2 * j by ring, neg_one_zpow_two_mul_c, one_mul]

/-- Modular $T$-transformation $h_2(\tau + 1, z) = e^{\pi i / 4}\,f_2(\tau, z)$
(Proposition 4.1 `2)`, line 1467). -/
theorem wakimotoH2_T (τ : ℍ) (z : ℂ) :
    wakimotoH2 (ModularGroup.T • τ) z = cexp (π * Complex.I / 4) * wakimotoF2 τ z := by
  refine (hasSum_wakimotoH2 (ModularGroup.T • τ) z).unique
    (((hasSum_wakimotoF2 τ z).mul_left _).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_add_half_mul_T, mul_neg, sub_neg_eq_add, coe_T_smul,
    show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * ((τ : ℂ) + 1) =
      π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 +
        (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_add_half_sq]; ring

/-- Modular $T$-transformation $h_3(\tau + 1, z) = f_3(\tau, z)$
(Proposition 4.1 `2)`, line 1468). -/
theorem wakimotoH3_T (τ : ℍ) (z : ℂ) :
    wakimotoH3 (ModularGroup.T • τ) z = wakimotoF3 τ z := by
  refine (hasSum_wakimotoH3 (ModularGroup.T • τ) z).unique
    ((hasSum_wakimotoF3 τ z).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_int_mul_T, coe_T_smul,
    show 2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * ((τ : ℂ) + 1) =
      π * Complex.I * (j : ℂ) ^ 2 +
        (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) by ring,
    Complex.exp_add, exp_pi_I_int_sq]

/-- Modular $T$-transformation $h_4(\tau + 1, z) = e^{\pi i / 4}\,f_4(\tau, z)$
(Proposition 4.1 `2)`, line 1469). -/
theorem wakimotoH4_T (τ : ℍ) (z : ℂ) :
    wakimotoH4 (ModularGroup.T • τ) z = cexp (π * Complex.I / 4) * wakimotoF4 τ z := by
  refine (hasSum_wakimotoH4 (ModularGroup.T • τ) z).unique
    (((hasSum_wakimotoF4 τ z).mul_left _).congr_fun fun j ↦ ?_)
  rw [exp_two_pi_I_add_half_mul_T, mul_neg, ← sub_eq_add_neg, coe_T_smul]
  have hexp : cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * ((τ : ℂ) + 1)) =
      cexp (π * Complex.I / 4) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
    rw [show 2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
          π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * ((τ : ℂ) + 1) =
        π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 +
          (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * z +
            π * Complex.I * ((j : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) by ring,
      Complex.exp_add, exp_pi_I_add_half_sq]
  rw [hexp]; ring

end Papers.arxiv_2305_08618

end
