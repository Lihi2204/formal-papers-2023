module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09276.Defs
public import Papers.arxiv_2303_09276.PotentialFlow
public import Papers.arxiv_2303_09276.EnvelopeCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Harmonic Separation of Wave Fields and Nonlinear Forcing Terms

Formalization of Section 4.3 (`sub:sep_harm`: `sub:cees_m12`, `sub:cees_orderM`, `sub:cees_wt`) of
Yan Li, *On coupled envelope evolution equations in the Hamiltonian theory of nonlinear surface
gravity waves* (`arXiv:2303.09276v1`).
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory
open scoped InnerProductSpace

public section
noncomputable section

/-! ### 1. Harmonic reconstruction helper -/

/-- Real harmonic reconstruction `(c * Ξ ^ j).re = ((1 / 2) * (c * Ξ ^ j + c.c.)).re`. -/
def harmRe (c Ξ : ℂ) (j : ℕ) : ℝ := (c * Ξ ^ j).re
theorem harmRe_def : harmRe = fun c Ξ j ↦ (c * Ξ ^ j).re := by
  funext c Ξ j; unfold harmRe; rfl
@[simp] theorem harmRe_apply (c Ξ : ℂ) (j : ℕ) : harmRe c Ξ j = (c * Ξ ^ j).re := by
  rw [harmRe_def]

theorem harmRe_eq_half_re (c Ξ : ℂ) (j : ℕ) :
    harmRe c Ξ j = ((1 / 2 : ℂ) * (c * Ξ ^ j + star (c * Ξ ^ j))).re := by
  rw [harmRe_apply, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring

theorem ofReal_harmRe (c Ξ : ℂ) (j : ℕ) :
    ((harmRe c Ξ j : ℝ) : ℂ) = (1 / 2 : ℂ) * (c * Ξ ^ j + star (c * Ξ ^ j)) := by
  rw [harmRe_apply, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  · rw [Complex.ofReal_im, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.star_def, Complex.conj_im]; ring

theorem harmRe_zero (c Ξ : ℂ) : harmRe c Ξ 0 = c.re := by simp [harmRe_apply]
theorem harmRe_ofReal_zero (r : ℝ) (Ξ : ℂ) : harmRe (r : ℂ) Ξ 0 = r := by
  simp [harmRe_apply]

private lemma star_ofReal_c (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
private lemma star_inv_of_unit {Ξ : ℂ} (hΞ : Ξ * star Ξ = 1) : Ξ ≠ 0 ∧ star Ξ = Ξ⁻¹ :=
  ⟨left_ne_zero_of_mul_eq_one hΞ, eq_inv_of_mul_eq_one_right hΞ⟩
private lemma ofReal_normSq_eq (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = z * star z := by
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp; ring
private lemma ofReal_re_eq (z : ℂ) : ((z.re : ℝ) : ℂ) = (1 / 2 : ℂ) * (z + star z) := by
  simpa using ofReal_harmRe z 1 0
private lemma contDiff_harmRe {f : ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ k f) (Ξ : ℂ) (j : ℕ) :
    ContDiff ℝ k (fun z ↦ harmRe (f z) Ξ j) :=
  Complex.reCLM.contDiff.comp (hf.mul contDiff_const)

private lemma iteratedDeriv_harmRe {f : ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ k f)
    (Ξ : ℂ) (j : ℕ) (z : ℝ) :
    iteratedDeriv k (fun y ↦ harmRe (f y) Ξ j) z = harmRe (iteratedDeriv k f z) Ξ j := by
  induction k generalizing f z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']; rw [Nat.cast_succ] at hf
    rcases contDiff_succ_iff_deriv.mp hf with ⟨hf1, hf_deriv⟩
    have hfun : (deriv fun y ↦ harmRe (f y) Ξ j) = fun y ↦ harmRe (deriv f y) Ξ j := by
      ext y
      have hd : HasDerivAt (fun w ↦ Complex.reCLM (f w * Ξ ^ j))
          (Complex.reCLM (deriv f y * Ξ ^ j)) y :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt y ((hf1 y).hasDerivAt.mul_const (Ξ ^ j))
      simpa [harmRe_apply] using hd.deriv
    rw [hfun]; exact ih hf_deriv.2 z

private lemma iteratedDeriv_harmRe_two {f g : ℝ → ℂ} {k : ℕ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (Ξ : ℂ) (j₁ j₂ : ℕ) :
    iteratedDeriv k (fun z ↦ harmRe (f z) Ξ j₁ + harmRe (g z) Ξ j₂) 0 =
      harmRe (iteratedDeriv k f 0) Ξ j₁ + harmRe (iteratedDeriv k g 0) Ξ j₂ := by
  rw [show (fun z ↦ harmRe (f z) Ξ j₁ + harmRe (g z) Ξ j₂) =
      (fun z ↦ harmRe (f z) Ξ j₁) + (fun z ↦ harmRe (g z) Ξ j₂) from rfl,
    iteratedDeriv_add (contDiff_harmRe hf Ξ j₁).contDiffAt (contDiff_harmRe hg Ξ j₂).contDiffAt,
    iteratedDeriv_harmRe hf Ξ j₁ 0, iteratedDeriv_harmRe hg Ξ j₂ 0]

private lemma iteratedDeriv_harmRe_three {f g h : ℝ → ℂ} {k : ℕ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (hh : ContDiff ℝ k h)
    (Ξ : ℂ) (j₁ j₂ j₃ : ℕ) :
    iteratedDeriv k (fun z ↦ harmRe (f z) Ξ j₁ + harmRe (g z) Ξ j₂ + harmRe (h z) Ξ j₃) 0 =
      harmRe (iteratedDeriv k f 0) Ξ j₁ + harmRe (iteratedDeriv k g 0) Ξ j₂ +
        harmRe (iteratedDeriv k h 0) Ξ j₃ := by
  rw [show (fun z ↦ harmRe (f z) Ξ j₁ + harmRe (g z) Ξ j₂ + harmRe (h z) Ξ j₃) =
      (fun z ↦ harmRe (f z) Ξ j₁ + harmRe (g z) Ξ j₂) + (fun z ↦ harmRe (h z) Ξ j₃) from rfl,
    iteratedDeriv_add ((contDiff_harmRe hf Ξ j₁).add (contDiff_harmRe hg Ξ j₂)).contDiffAt
      (contDiff_harmRe hh Ξ j₃).contDiffAt,
    iteratedDeriv_harmRe_two hf hg Ξ j₁ j₂, iteratedDeriv_harmRe hh Ξ j₃ 0]

/-! ### 2. Velocity potential harmonic envelopes (`L1055–1115`) -/

/-- Second-order `(2,0)` still-water velocity potential envelope (`L1055`). -/
def phiBar0_20 (A B_z : ℂ) : ℂ := -(1 / 2) * star A * B_z
theorem phiBar0_20_def : phiBar0_20 = fun A B_z ↦ -(1 / 2) * star A * B_z := by
  funext A B_z; unfold phiBar0_20; rfl
@[simp] theorem phiBar0_20_apply (A B_z : ℂ) :
    phiBar0_20 A B_z = -(1 / 2) * star A * B_z := by rw [phiBar0_20_def]
/-- Second-order `(2,2)` still-water velocity potential envelope (`L1058`). -/
def phiBar0_22 (A B_z : ℂ) : ℂ := -(1 / 2) * A * B_z
theorem phiBar0_22_def : phiBar0_22 = fun A B_z ↦ -(1 / 2) * A * B_z := by
  funext A B_z; unfold phiBar0_22; rfl
@[simp] theorem phiBar0_22_apply (A B_z : ℂ) :
    phiBar0_22 A B_z = -(1 / 2) * A * B_z := by rw [phiBar0_22_def]
/-- Third-order `(3,1)` still-water velocity potential envelope (`L1062–1065`). -/
def phiBar0_31 (A B_zz B20_z B22_z : ℂ) : ℂ := -(1 / 2) * (B22_z * star A +
  2 * (B20_z.re : ℂ) * A + (1 / 2) * (Complex.normSq A : ℂ) * B_zz + (1 / 4) * A ^ 2 * star B_zz)
theorem phiBar0_31_def : phiBar0_31 = fun A B_zz B20_z B22_z ↦ -(1 / 2) * (B22_z * star A +
    2 * (B20_z.re : ℂ) * A + (1 / 2) * (Complex.normSq A : ℂ) * B_zz +
    (1 / 4) * A ^ 2 * star B_zz) := by funext A B_zz B20_z B22_z; unfold phiBar0_31; rfl
@[simp] theorem phiBar0_31_apply (A B_zz B20_z B22_z : ℂ) : phiBar0_31 A B_zz B20_z B22_z =
    -(1 / 2) * (B22_z * star A + 2 * (B20_z.re : ℂ) * A +
      (1 / 2) * (Complex.normSq A : ℂ) * B_zz + (1 / 4) * A ^ 2 * star B_zz) := by
  rw [phiBar0_31_def]
/-- Third-order `(3,3)` still-water velocity potential envelope (`L1068`). -/
def phiBar0_33 (A B_zz B22_z : ℂ) : ℂ := -(1 / 8) * A ^ 2 * B_zz - (1 / 2) * A * B22_z
theorem phiBar0_33_def :
    phiBar0_33 = fun A B_zz B22_z ↦ -(1 / 8) * A ^ 2 * B_zz - (1 / 2) * A * B22_z := by
  funext A B_zz B22_z; unfold phiBar0_33; rfl
@[simp] theorem phiBar0_33_apply (A B_zz B22_z : ℂ) :
    phiBar0_33 A B_zz B22_z = -(1 / 8) * A ^ 2 * B_zz - (1 / 2) * A * B22_z := by
  rw [phiBar0_33_def]

/-- Fourth-order `(4,0)` still-water velocity potential envelope (`L1070–1075`). -/
def phiBar0_40 (A B_zzz B20_zz B22_zz B31_z : ℂ) : ℂ := -(1 / 2) * (B31_z * star A +
  (1 / 2) * B20_zz * (Complex.normSq A : ℂ) + (1 / 4) * B22_zz * star (A ^ 2) +
  (1 / 8) * (Complex.normSq A : ℂ) * star A * B_zzz)
theorem phiBar0_40_def : phiBar0_40 = fun A B_zzz B20_zz B22_zz B31_z ↦ -(1 / 2) *
    (B31_z * star A + (1 / 2) * B20_zz * (Complex.normSq A : ℂ) + (1 / 4) * B22_zz *
      star (A ^ 2) + (1 / 8) * (Complex.normSq A : ℂ) * star A * B_zzz) := by
  funext A B_zzz B20_zz B22_zz B31_z; unfold phiBar0_40; rfl
@[simp] theorem phiBar0_40_apply (A B_zzz B20_zz B22_zz B31_z : ℂ) :
    phiBar0_40 A B_zzz B20_zz B22_zz B31_z = -(1 / 2) * (B31_z * star A +
      (1 / 2) * B20_zz * (Complex.normSq A : ℂ) + (1 / 4) * B22_zz * star (A ^ 2) +
      (1 / 8) * (Complex.normSq A : ℂ) * star A * B_zzz) := by rw [phiBar0_40_def]
/-- Fourth-order `(4,2)` still-water velocity potential envelope (`L1078–1085`). -/
def phiBar0_42 (A B_zzz B20_zz B22_zz B31_z B33_z : ℂ) : ℂ := -(1 / 2) * B31_z * A -
  (1 / 2) * B33_z * star A - (1 / 4) * B22_zz * (Complex.normSq A : ℂ) -
  (1 / 4) * (B20_zz.re : ℂ) * A ^ 2 - (1 / 16) * (Complex.normSq A : ℂ) * A * B_zzz -
  (1 / 48) * A ^ 3 * star B_zzz
theorem phiBar0_42_def : phiBar0_42 = fun A B_zzz B20_zz B22_zz B31_z B33_z ↦ -(1 / 2) *
    B31_z * A - (1 / 2) * B33_z * star A - (1 / 4) * B22_zz * (Complex.normSq A : ℂ) -
    (1 / 4) * (B20_zz.re : ℂ) * A ^ 2 - (1 / 16) * (Complex.normSq A : ℂ) * A * B_zzz -
    (1 / 48) * A ^ 3 * star B_zzz := by
  funext A B_zzz B20_zz B22_zz B31_z B33_z; unfold phiBar0_42; rfl
@[simp] theorem phiBar0_42_apply (A B_zzz B20_zz B22_zz B31_z B33_z : ℂ) :
    phiBar0_42 A B_zzz B20_zz B22_zz B31_z B33_z = -(1 / 2) * B31_z * A -
      (1 / 2) * B33_z * star A - (1 / 4) * B22_zz * (Complex.normSq A : ℂ) -
      (1 / 4) * (B20_zz.re : ℂ) * A ^ 2 - (1 / 16) * (Complex.normSq A : ℂ) * A * B_zzz -
      (1 / 48) * A ^ 3 * star B_zzz := by rw [phiBar0_42_def]
/-- Repaired fourth-order `(4,4)` still-water velocity potential envelope (`L1090`). -/
def phiBar0_44 (A B_zzz B22_zz B33_z : ℂ) : ℂ :=
  -(1 / 48) * A ^ 3 * B_zzz - (1 / 8) * A ^ 2 * B22_zz - (1 / 2) * A * B33_z
theorem phiBar0_44_def : phiBar0_44 = fun A B_zzz B22_zz B33_z ↦
    -(1 / 48) * A ^ 3 * B_zzz - (1 / 8) * A ^ 2 * B22_zz - (1 / 2) * A * B33_z := by
  funext A B_zzz B22_zz B33_z; unfold phiBar0_44; rfl
@[simp] theorem phiBar0_44_apply (A B_zzz B22_zz B33_z : ℂ) : phiBar0_44 A B_zzz B22_zz B33_z =
    -(1 / 48) * A ^ 3 * B_zzz - (1 / 8) * A ^ 2 * B22_zz - (1 / 2) * A * B33_z := by
  rw [phiBar0_44_def]
/-- Literal printed `(4,4)` velocity potential envelope from `L1090`/`L1113` with `A^2`. -/
def phiBar0_44_L1090_literal (A B_zzz B22_zz B33_z : ℂ) : ℂ :=
  -(1 / 48) * A ^ 3 * B_zzz - (1 / 8) * A ^ 2 * B22_zz - (1 / 2) * A ^ 2 * B33_z
theorem phiBar0_44_L1090_literal_def : phiBar0_44_L1090_literal = fun A B_zzz B22_zz B33_z ↦
    -(1 / 48) * A ^ 3 * B_zzz - (1 / 8) * A ^ 2 * B22_zz - (1 / 2) * A ^ 2 * B33_z := by
  funext A B_zzz B22_zz B33_z; unfold phiBar0_44_L1090_literal; rfl
@[simp] theorem phiBar0_44_L1090_literal_apply (A B_zzz B22_zz B33_z : ℂ) :
    phiBar0_44_L1090_literal A B_zzz B22_zz B33_z =
      -(1 / 48) * A ^ 3 * B_zzz - (1 / 8) * A ^ 2 * B22_zz - (1 / 2) * A ^ 2 * B33_z := by
  rw [phiBar0_44_L1090_literal_def]

/-- Pointwise harmonic separation of `-ζ ∂_z Φ^{(1)}` at second order (`L927–930`, `L1055–1058`). -/
theorem phi0_m2_harmRe (A B_z Ξ : ℂ) (hΞ : Ξ * star Ξ = 1) :
    -harmRe A Ξ 1 * harmRe B_z Ξ 1 =
      harmRe (phiBar0_20 A B_z) Ξ 0 + harmRe (phiBar0_22 A B_z) Ξ 2 := by
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [phiBar0_20_apply, phiBar0_22_apply, star_mul, star_neg, star_div₀, star_one,
    star_ofNat, star_pow, star_star, hΞ_star]
  field_simp; ring

/-- Pointwise harmonic separation of `-ζ ∂_z Φ^{(2)} - (1/2) ζ² ∂_{zz} Φ^{(1)}` (`L1061–1068`). -/
theorem phi0_m3_harmRe (A B_zz B20_z B22_z Ξ : ℂ) (hΞ : Ξ * star Ξ = 1) :
    -harmRe A Ξ 1 * (harmRe B20_z Ξ 0 + harmRe B22_z Ξ 2) -
        (1 / 2 : ℝ) * (harmRe A Ξ 1) ^ 2 * harmRe B_zz Ξ 1 =
      harmRe (phiBar0_31 A B_zz B20_z B22_z) Ξ 1 + harmRe (phiBar0_33 A B_zz B22_z) Ξ 3 := by
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [phiBar0_31_apply, phiBar0_33_apply, ofReal_normSq_eq, ofReal_re_eq, star_add,
    star_sub, star_mul, star_neg, star_div₀, star_one, star_ofNat, star_pow, star_star, hΞ_star]
  field_simp; ring

/-- Pointwise harmonic separation of `-ζ ∂_z Φ^{(3)} - (1/2) ζ² ∂_{zz} Φ^{(2)} - (1/6) ζ³
∂_{zzz} Φ^{(1)}` (`L1070–1090`). -/
theorem phi0_m4_harmRe (A B_zzz B20_zz B22_zz B31_z B33_z Ξ : ℂ) (hΞ : Ξ * star Ξ = 1) :
    -harmRe A Ξ 1 * (harmRe B31_z Ξ 1 + harmRe B33_z Ξ 3) -
        (1 / 2 : ℝ) * (harmRe A Ξ 1) ^ 2 * (harmRe B20_zz Ξ 0 + harmRe B22_zz Ξ 2) -
        (1 / 6 : ℝ) * (harmRe A Ξ 1) ^ 3 * harmRe B_zzz Ξ 1 =
      harmRe (phiBar0_40 A B_zzz B20_zz B22_zz B31_z) Ξ 0 +
        harmRe (phiBar0_42 A B_zzz B20_zz B22_zz B31_z B33_z) Ξ 2 +
        harmRe (phiBar0_44 A B_zzz B22_zz B33_z) Ξ 4 := by
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [phiBar0_40_apply, phiBar0_42_apply, phiBar0_44_apply, ofReal_normSq_eq,
    ofReal_re_eq, star_add, star_sub, star_mul, star_neg, star_div₀, star_one, star_ofNat,
    star_pow, star_star, hΞ_star]
  field_simp; ring

/-- Exact harmonic separation of `hosPhi0Rec` at orders `m = 2, 3, 4` (`L1041–1090`). -/
theorem hosPhi0Rec_eq_harmRe_two (Φ_series : ℕ → ℝ → ℝ) (ψ : ℝ) (A Ξ : ℂ) (hΞ : Ξ * star Ξ = 1)
    (B11 : ℝ → ℂ) (hB11 : ContDiff ℝ 1 B11) (h1 : Φ_series 1 = fun z ↦ harmRe (B11 z) Ξ 1) :
    hosPhi0Rec Φ_series ψ (harmRe A Ξ 1) 2 =
      harmRe (phiBar0_20 A (iteratedDeriv 1 B11 0)) Ξ 0 +
        harmRe (phiBar0_22 A (iteratedDeriv 1 B11 0)) Ξ 2 := by
  rw [hosPhi0Rec_of_two_le _ _ _ (by omega), Finset.Icc_self, Finset.sum_singleton, h1,
    iteratedDeriv_harmRe hB11 Ξ 1 0]
  simpa [← neg_mul] using phi0_m2_harmRe A (iteratedDeriv 1 B11 0) Ξ hΞ

theorem hosPhi0Rec_eq_harmRe_three (Φ_series : ℕ → ℝ → ℝ) (ψ : ℝ) (A Ξ : ℂ)
    (hΞ : Ξ * star Ξ = 1) (B11 B20 B22 : ℝ → ℂ) (hB11 : ContDiff ℝ 2 B11)
    (hB20 : ContDiff ℝ 1 B20) (hB22 : ContDiff ℝ 1 B22)
    (h1 : Φ_series 1 = fun z ↦ harmRe (B11 z) Ξ 1)
    (h2 : Φ_series 2 = fun z ↦ harmRe (B20 z) Ξ 0 + harmRe (B22 z) Ξ 2) :
    hosPhi0Rec Φ_series ψ (harmRe A Ξ 1) 3 =
      harmRe (phiBar0_31 A (iteratedDeriv 2 B11 0) (iteratedDeriv 1 B20 0)
          (iteratedDeriv 1 B22 0)) Ξ 1 +
        harmRe (phiBar0_33 A (iteratedDeriv 2 B11 0) (iteratedDeriv 1 B22 0)) Ξ 3 := by
  rw [hosPhi0Rec_of_two_le _ _ _ (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.Icc_self, Finset.sum_singleton, h2, h1,
    iteratedDeriv_harmRe_two hB20 hB22 Ξ 0 2, iteratedDeriv_harmRe hB11 Ξ 1 0]
  have halg := phi0_m3_harmRe A (iteratedDeriv 2 B11 0) (iteratedDeriv 1 B20 0)
    (iteratedDeriv 1 B22 0) Ξ hΞ
  norm_num [Nat.factorial] at halg ⊢; linarith

theorem hosPhi0Rec_eq_harmRe_four (Φ_series : ℕ → ℝ → ℝ) (ψ : ℝ) (A Ξ : ℂ)
    (hΞ : Ξ * star Ξ = 1) (B11 B20 B22 B31 B33 : ℝ → ℂ) (hB11 : ContDiff ℝ 3 B11)
    (hB20 : ContDiff ℝ 2 B20) (hB22 : ContDiff ℝ 2 B22) (hB31 : ContDiff ℝ 1 B31)
    (hB33 : ContDiff ℝ 1 B33) (h1 : Φ_series 1 = fun z ↦ harmRe (B11 z) Ξ 1)
    (h2 : Φ_series 2 = fun z ↦ harmRe (B20 z) Ξ 0 + harmRe (B22 z) Ξ 2)
    (h3 : Φ_series 3 = fun z ↦ harmRe (B31 z) Ξ 1 + harmRe (B33 z) Ξ 3) :
    hosPhi0Rec Φ_series ψ (harmRe A Ξ 1) 4 =
      harmRe (phiBar0_40 A (iteratedDeriv 3 B11 0) (iteratedDeriv 2 B20 0)
          (iteratedDeriv 2 B22 0) (iteratedDeriv 1 B31 0)) Ξ 0 +
        harmRe (phiBar0_42 A (iteratedDeriv 3 B11 0) (iteratedDeriv 2 B20 0)
          (iteratedDeriv 2 B22 0) (iteratedDeriv 1 B31 0) (iteratedDeriv 1 B33 0)) Ξ 2 +
        harmRe (phiBar0_44 A (iteratedDeriv 3 B11 0) (iteratedDeriv 2 B22 0)
          (iteratedDeriv 1 B33 0)) Ξ 4 := by
  rw [hosPhi0Rec_of_two_le _ _ _ (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton, h3, h2, h1,
    iteratedDeriv_harmRe_two hB31 hB33 Ξ 1 3, iteratedDeriv_harmRe_two hB20 hB22 Ξ 0 2,
    iteratedDeriv_harmRe hB11 Ξ 1 0]
  have halg := phi0_m4_harmRe A (iteratedDeriv 3 B11 0) (iteratedDeriv 2 B20 0)
    (iteratedDeriv 2 B22 0) (iteratedDeriv 1 B31 0) (iteratedDeriv 1 B33 0) Ξ hΞ
  norm_num [Nat.factorial] at halg ⊢; linarith

/-- **Erratum L1090 / L1113 disproof**: literal `-(1/2) A^2 ∂_z B^{(33)}` fails to match
`hosPhi0Rec Φ_series ψ ζ 4` (for `A = 2`, `B^{(33)}(z) = z`, `Ξ = 1`). -/
theorem erratum_phiBar0_44_L1090_false :
    let A : ℂ := 2
    let Ξ : ℂ := 1
    let B33 : ℝ → ℂ := fun z ↦ (z : ℂ)
    let Φ_series : ℕ → ℝ → ℝ := fun r z ↦ if r = 3 then harmRe (B33 z) Ξ 3 else 0
    Ξ * star Ξ = 1 ∧
      hosPhi0Rec Φ_series 0 (harmRe A Ξ 1) 4 ≠
        harmRe (phiBar0_40 A 0 0 0 0) Ξ 0 +
          harmRe (phiBar0_42 A 0 0 0 0 (deriv B33 0)) Ξ 2 +
          harmRe (phiBar0_44_L1090_literal A 0 0 (deriv B33 0)) Ξ 4 := by
  intro A Ξ B33 Φ_series; refine ⟨by simp [Ξ], ?_⟩
  have hB33 : deriv B33 0 = 1 := by simpa [B33] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).deriv
  have hΦ1 : iteratedDeriv 3 (Φ_series 1) 0 = 0 := by
    rw [show Φ_series 1 = fun _ ↦ (0 : ℝ) from by ext _; simp [Φ_series],
      iteratedDeriv_const]; simp
  have hΦ2 : iteratedDeriv 2 (Φ_series 2) 0 = 0 := by
    rw [show Φ_series 2 = fun _ ↦ (0 : ℝ) from by ext _; simp [Φ_series],
      iteratedDeriv_const]; simp
  have hΦ3 : iteratedDeriv 1 (Φ_series 3) 0 = 1 := by
    rw [iteratedDeriv_one, show Φ_series 3 = fun z : ℝ ↦ z from by
      ext z; simp [Φ_series, B33, Ξ, harmRe_apply], deriv_id'']
  rw [hosPhi0Rec_of_two_le _ _ _ (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton,
    hΦ1, hΦ2, hΦ3, hB33]
  norm_num [A, Ξ, harmRe_apply]

/-! ### 3. Fourier-space `B̂_0^{(mj)}` (`eqs:hBmj`, `L1123–1133`) & `B_0^{(mm)}` (`L1096–1115`) -/

/-- Repaired Fourier-space relation `eqs:hBmj` (`L1123–1133`) for `B̂_0^{(mj)}(k, t)`. -/
def hBmjRepaired (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (phiBar0Hat : Vec2 → ℂ) (t : ℝ) (k : Vec2) : ℂ :=
  (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) *
    (phiBar0Hat k + Complex.exp (2 * Complex.I * ((j : ℂ) * β * ω₀ * t)) *
      star (phiBar0Hat (-k - (2 * j : ℝ) • (α • k₀))))
theorem hBmjRepaired_def : hBmjRepaired = fun (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (phiBar0Hat : Vec2 → ℂ) (t : ℝ) (k : Vec2) ↦
    (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) * (phiBar0Hat k +
      Complex.exp (2 * Complex.I * ((j : ℂ) * β * ω₀ * t)) *
        star (phiBar0Hat (-k - (2 * j : ℝ) • (α • k₀)))) := by
  funext k₀ ω₀ α β j phiBar0Hat t k; unfold hBmjRepaired; rfl
@[simp] theorem hBmjRepaired_apply (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (phiBar0Hat : Vec2 → ℂ) (t : ℝ) (k : Vec2) : hBmjRepaired k₀ ω₀ α β j phiBar0Hat t k =
    (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) * (phiBar0Hat k +
      Complex.exp (2 * Complex.I * ((j : ℂ) * β * ω₀ * t)) *
        star (phiBar0Hat (-k - (2 * j : ℝ) • (α • k₀)))) := by rw [hBmjRepaired_def]

/-- Literal right-hand side of `eqs:hBmj` (`L1125–1133`) with `k + j α k₀` and `-k - j α k₀`. -/
def hBmj_L1123_literal_rhs (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (phiBar0Hat : Vec2 → ℂ) (t : ℝ) (k : Vec2) : ℂ :=
  (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) *
    (phiBar0Hat (k + (j : ℝ) • (α • k₀)) * Complex.exp (-Complex.I * ((j : ℂ) * β * ω₀ * t)) +
      star (phiBar0Hat (-k - (j : ℝ) • (α • k₀)) *
        Complex.exp (-Complex.I * ((j : ℂ) * β * ω₀ * t))))
theorem hBmj_L1123_literal_rhs_def :
    hBmj_L1123_literal_rhs = fun (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
        (phiBar0Hat : Vec2 → ℂ) (t : ℝ) (k : Vec2) ↦
      (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) *
        (phiBar0Hat (k + (j : ℝ) • (α • k₀)) * Complex.exp (-Complex.I * ((j : ℂ) * β * ω₀ * t)) +
          star (phiBar0Hat (-k - (j : ℝ) • (α • k₀)) *
            Complex.exp (-Complex.I * ((j : ℂ) * β * ω₀ * t)))) := by
  funext k₀ ω₀ α β j phiBar0Hat t k; unfold hBmj_L1123_literal_rhs; rfl
@[simp] theorem hBmj_L1123_literal_rhs_apply (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (phiBar0Hat : Vec2 → ℂ) (t : ℝ) (k : Vec2) :
    hBmj_L1123_literal_rhs k₀ ω₀ α β j phiBar0Hat t k =
      (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) *
        (phiBar0Hat (k + (j : ℝ) • (α • k₀)) * Complex.exp (-Complex.I * ((j : ℂ) * β * ω₀ * t)) +
          star (phiBar0Hat (-k - (j : ℝ) • (α • k₀)) *
            Complex.exp (-Complex.I * ((j : ℂ) * β * ω₀ * t)))) := by
  rw [hBmj_L1123_literal_rhs_def]

private lemma norm_cexp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = (((-r : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma integrable_cexp_inner_mul {f : Vec2 → ℂ} (hf : Integrable f) (q : Vec2) :
    Integrable (fun x : Vec2 ↦ Complex.exp (-Complex.I * (⟪q, x⟫_ℝ : ℂ)) * f x) := by
  refine Integrable.mono' hf.norm ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.1) ?_
  filter_upwards with x; rw [norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul]

/-- Exact Fourier-space envelope identity (`eqs:hBmj` repaired). -/
theorem envSpectrum_harmRe_eq_hBmj (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    {phiBar : Vec2 → ℂ} (hInt : Integrable phiBar) (t : ℝ) (k : Vec2) :
    let phi0 : Vec2 → ℝ := fun x ↦ harmRe (phiBar x) (carrierPhase k₀ ω₀ α β x t) j
    envSpectrum k₀ ω₀ α β j (fun x ↦ (phi0 x : ℂ)) t k =
      hBmjRepaired k₀ ω₀ α β j (physFourier phiBar) t k := by
  intro phi0; rw [envSpectrum_apply, hBmjRepaired_apply, physFourier_apply]
  let q : Vec2 := k + (j : ℝ) • (α • k₀)
  let q' : Vec2 := -k - (2 * j : ℝ) • (α • k₀)
  let θ : ℂ := (j : ℂ) * β * ω₀ * t
  let g₁ : Vec2 → ℂ := fun x ↦ ((1 / 2 : ℂ) * Complex.exp (-Complex.I * θ)) *
    (Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * phiBar x)
  let g₂ : Vec2 → ℂ := fun x ↦ ((1 / 2 : ℂ) * Complex.exp (Complex.I * θ)) *
    star (Complex.exp (-Complex.I * (⟪q', x⟫_ℝ : ℂ)) * phiBar x)
  have hg₁ : Integrable g₁ := (integrable_cexp_inner_mul hInt k).const_mul _
  have hg₂ : Integrable g₂ := by
    refine Integrable.mono'
      (hInt.norm.const_mul ‖(1 / 2 : ℂ) * Complex.exp (Complex.I * θ)‖)
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul hInt.1))) ?_
    filter_upwards with x
    simp only [g₂, norm_mul, norm_star, norm_cexp_neg_I_mul_ofReal, one_mul, le_refl]
  have hsplit : (fun x : Vec2 ↦ Complex.exp (-Complex.I * (⟪q, x⟫_ℝ : ℂ)) * (phi0 x : ℂ)) =
      fun x : Vec2 ↦ g₁ x + g₂ x := by
    ext x
    have hexp1 : Complex.exp (-Complex.I * (⟪q, x⟫_ℝ : ℂ)) * carrierPhase k₀ ω₀ α β x t ^ j =
        Complex.exp (-Complex.I * θ) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
      rw [carrierPhase_apply, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; simp only [q, θ, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      push_cast; ring
    have hexp2 :
        Complex.exp (-Complex.I * (⟪q, x⟫_ℝ : ℂ)) * star (carrierPhase k₀ ω₀ α β x t) ^ j =
          Complex.exp (Complex.I * θ) * star (Complex.exp (-Complex.I * (⟪q', x⟫_ℝ : ℂ))) := by
      rw [carrierPhase_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul,
        ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      simp only [q, q', θ, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        inner_add_left, inner_sub_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
      push_cast; ring
    rw [show (phi0 x : ℂ) = (1 / 2 : ℂ) * (phiBar x * carrierPhase k₀ ω₀ α β x t ^ j +
      star (phiBar x) * star (carrierPhase k₀ ω₀ α β x t) ^ j) by
      simpa [phi0] using ofReal_harmRe (phiBar x) (carrierPhase k₀ ω₀ α β x t) j]
    simp only [g₁, g₂, star_mul]; linear_combination
      (1 / 2 : ℂ) * phiBar x * hexp1 + (1 / 2 : ℂ) * star (phiBar x) * hexp2
  have hint2 : ∫ x : Vec2, g₂ x = ((1 / 2 : ℂ) * Complex.exp (Complex.I * θ)) *
      star (∫ x : Vec2, Complex.exp (-Complex.I * (⟪q', x⟫_ℝ : ℂ)) * phiBar x) := by
    rw [integral_const_mul, Complex.star_def, ← integral_conj]
  rw [hsplit, integral_add hg₁ hg₂, integral_const_mul, hint2, physFourier_apply, physFourier_apply]
  have h1 : Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  have h2 : Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * θ) =
      Complex.exp (2 * Complex.I * θ) := by rw [← Complex.exp_add]; congr 1; ring
  simp only [q', θ, star_mul, star_inv₀, star_ofReal_c]
  linear_combination
    (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) * (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
      ∫ x : Vec2, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * phiBar x) * h1 +
    (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) * (((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
      star (∫ x : Vec2, Complex.exp (-Complex.I *
        (⟪-k - (2 * j : ℝ) • (α • k₀), x⟫_ℝ : ℂ)) * phiBar x)) * h2

/-- Phase-shifted `exp (-I * j * β * ω₀ * t)` form of `envSpectrum_harmRe_eq_hBmj`
(`L1123–1133`). -/
theorem envSpectrum_harmRe_mul_neg_exp (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    {phiBar : Vec2 → ℂ} (hInt : Integrable phiBar) (t : ℝ) (k : Vec2) :
    let phi0 : Vec2 → ℝ := fun x ↦ harmRe (phiBar x) (carrierPhase k₀ ω₀ α β x t) j
    envSpectrum k₀ ω₀ α β j (fun x ↦ (phi0 x : ℂ)) t k *
        Complex.exp (-Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) =
      (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) *
        (physFourier phiBar k *
            Complex.exp (-Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) +
          star (physFourier phiBar (-k - (2 * j : ℝ) • (α • k₀)) *
            Complex.exp (-Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))))) := by
  intro phi0; rw [envSpectrum_harmRe_eq_hBmj k₀ ω₀ α β j hInt t k, hBmjRepaired_apply]
  let θ : ℂ := (j : ℂ) * β * ω₀ * t
  have hconj : star (Complex.exp (-Complex.I * θ)) = Complex.exp (Complex.I * θ) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [θ, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]; ring
  have hdouble : Complex.exp (2 * Complex.I * θ) * Complex.exp (-Complex.I * θ) =
      Complex.exp (Complex.I * θ) := by rw [← Complex.exp_add]; congr 1; ring
  change _ = (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) * (physFourier phiBar k *
    Complex.exp (-Complex.I * θ) + star (physFourier phiBar (-k - (2 * j : ℝ) • (α • k₀)) *
      Complex.exp (-Complex.I * θ)))
  rw [star_mul, hconj]
  linear_combination (heaviside ⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ : ℂ) *
    star (physFourier phiBar (-k - (2 * j : ℝ) • (α • k₀))) * hdouble

/-- Superharmonic `m = j` Fourier identity (`eqs:Bmm`, `L1096–1115`). -/
theorem envSpectrum_diag_eq_physFourier (k₀ : Vec2) (ω₀ α β : ℝ) (m : ℕ)
    {phiBar : Vec2 → ℂ} (hInt : Integrable phiBar)
    (hsupp : ∀ q : Vec2, ⟪q + (m : ℝ) • (α • k₀), k₀⟫_ℝ ≤ 0 → physFourier phiBar q = 0)
    (t : ℝ) (k : Vec2) :
    let phi0 : Vec2 → ℝ := fun x ↦ harmRe (phiBar x) (carrierPhase k₀ ω₀ α β x t) m
    envSpectrum k₀ ω₀ α β m (fun x ↦ (phi0 x : ℂ)) t k = physFourier phiBar k := by
  intro phi0; rw [envSpectrum_harmRe_eq_hBmj k₀ ω₀ α β m hInt t k, hBmjRepaired_apply]
  by_cases hk : 0 < ⟪k + (m : ℝ) • (α • k₀), k₀⟫_ℝ
  · rw [heaviside_pos hk]
    have hneg : ⟪(-k - (2 * m : ℝ) • (α • k₀)) + (m : ℝ) • (α • k₀), k₀⟫_ℝ ≤ 0 := by
      have hid : (-k - (2 * m : ℝ) • (α • k₀)) + (m : ℝ) • (α • k₀) =
          -(k + (m : ℝ) • (α • k₀)) := by
        rw [show (2 * m : ℝ) = (m : ℝ) + (m : ℝ) by ring, add_smul]; abel
      rw [hid, inner_neg_left]; linarith
    rw [hsupp _ hneg, star_zero, mul_zero, add_zero, Complex.ofReal_one, one_mul]
  · have hle := not_lt.mp hk; rw [heaviside_nonpos hle, hsupp k hle]; simp

/-- Physical-space superharmonic identity `B_0^{(mm)}(x, t) = Φ̄_0^{(mm)}(x, t)` (`eqs:Bmm`). -/
theorem envTransform_diag_eq (k₀ : Vec2) (ω₀ α β : ℝ) (m : ℕ)
    {phiBar : Vec2 → ℂ} (hc : Continuous phiBar) (hInt : Integrable phiBar)
    (hF : Integrable (physFourier phiBar))
    (hsupp : ∀ q : Vec2, ⟪q + (m : ℝ) • (α • k₀), k₀⟫_ℝ ≤ 0 → physFourier phiBar q = 0)
    (t : ℝ) (x : Vec2) :
    let phi0 : Vec2 → ℝ := fun y ↦ harmRe (phiBar y) (carrierPhase k₀ ω₀ α β y t) m
    envTransform k₀ ω₀ α β m (fun y ↦ (phi0 y : ℂ)) t x = phiBar x := by
  intro phi0
  rw [envTransform_apply, show envSpectrum k₀ ω₀ α β m (fun y ↦ (phi0 y : ℂ)) t =
    physFourier phiBar from funext fun k ↦
      envSpectrum_diag_eq_physFourier k₀ ω₀ α β m hInt hsupp t k]
  exact physFourierInv_physFourier hc hInt hF x

private lemma gaussian_cexp_integrable :
    Integrable (fun x : Vec2 ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)) := by
  have hfn : (fun x : Vec2 ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)) =
      fun x : Vec2 ↦ Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 + 0 * ⟪(0 : Vec2), x⟫_ℝ) := by
    ext x; rw [show (-(1 : ℂ) * ‖x‖ ^ 2 + 0 * ⟪(0 : Vec2), x⟫_ℝ) = ((-‖x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp]
  rw [hfn]; exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Vec2) (b := (1 : ℂ)) zero_lt_one 0 0

private lemma gaussian_cexp_physFourier (q : Vec2) :
    physFourier (fun x : Vec2 ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)) q =
      ((4 * Real.pi : ℝ)⁻¹ : ℂ) * Complex.exp ((-(‖q‖ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [physFourier_apply]
  have hint := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec2)
    (b := (1 : ℂ)) zero_lt_one (-Complex.I) q
  rw [finrank_euclideanSpace_fin] at hint
  have heq :
      (fun x : Vec2 ↦ Complex.exp (-Complex.I * (⟪q, x⟫_ℝ : ℂ)) * (Real.exp (-‖x‖ ^ 2) : ℂ)) =
        fun x : Vec2 ↦ Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 + (-Complex.I) * ⟪q, x⟫_ℝ) := by
    ext x; simp only [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [heq, hint]
  have hmul_pi : ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * ((Real.pi : ℂ) / 1) ^ (((2 : ℕ) : ℂ) / 2) =
      ((4 * Real.pi : ℝ)⁻¹ : ℂ) := by
    rw [show (((2 : ℕ) : ℂ) / 2) = 1 by norm_num, div_one, Complex.cpow_one]
    push_cast; field_simp [Real.pi_ne_zero]
  rw [← mul_assoc, hmul_pi]; congr 2; simp [Complex.I_sq]; ring

/-- **Erratum `eqs:hBmj` (`L1123–1133`) disproof**: literal `eqs:hBmj` fails for the Gaussian
`Φ̄_0^{(mj)}(x) = exp(-‖x‖²)` (`j = 1, α = 1, β = 0, t = 0, k₀ = (1, 0), k = 0`), both as
literally written (`k + j α k₀` on the LHS) and with `k` on the LHS. -/
theorem erratum_hBmj_L1123_false :
    let k₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let phiBar : Vec2 → ℂ := fun x ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)
    let phi0 : Vec2 → ℝ := fun x ↦ harmRe (phiBar x) (carrierPhase k₀ 1 1 0 x 0) 1
    Continuous phiBar ∧ Integrable phiBar ∧
      envSpectrum k₀ 1 1 0 (1 : ℕ) (fun x ↦ (phi0 x : ℂ)) 0
          (0 + ((1 : ℕ) : ℝ) • ((1 : ℝ) • k₀)) *
          Complex.exp (-Complex.I * (((1 : ℕ) : ℂ) * (0 : ℂ) * (1 : ℂ) * (0 : ℂ))) ≠
        hBmj_L1123_literal_rhs k₀ 1 1 0 (1 : ℕ) (physFourier phiBar) 0 0 ∧
      envSpectrum k₀ 1 1 0 (1 : ℕ) (fun x ↦ (phi0 x : ℂ)) 0 0 *
          Complex.exp (-Complex.I * (((1 : ℕ) : ℂ) * (0 : ℂ) * (1 : ℂ) * (0 : ℂ))) ≠
        hBmj_L1123_literal_rhs k₀ 1 1 0 (1 : ℕ) (physFourier phiBar) 0 0 := by
  intro k₀ phiBar phi0
  have hInt := gaussian_cexp_integrable
  have hk1 : ⟪k₀, k₀⟫_ℝ = 1 := by simp [k₀]
  have hn1 : ‖k₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hk1]
  have hn_neg1 : ‖-k₀‖ ^ 2 = 1 := by rw [norm_neg, hn1]
  have hpi : ((4 * Real.pi : ℝ)⁻¹ : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨by fun_prop, hInt, ?_, ?_⟩
  · have hL := envSpectrum_harmRe_mul_neg_exp k₀ 1 1 0 1 hInt 0 k₀
    simp only [phi0, Nat.cast_one, one_smul, zero_add, hBmj_L1123_literal_rhs_apply,
      Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hL ⊢
    have hk0 : ⟪k₀ + k₀, k₀⟫_ℝ = 2 := by rw [inner_add_left, hk1]; norm_num
    have hn_neg3 : ‖-k₀ - (2 : ℝ) • k₀‖ ^ 2 = 9 := by
      rw [show -k₀ - (2 : ℝ) • k₀ = (-3 : ℝ) • k₀ from by module, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hn1]; norm_num
    rw [hL, hk0, hk1, heaviside_pos (by norm_num), heaviside_pos (by norm_num),
      gaussian_cexp_physFourier, gaussian_cexp_physFourier, gaussian_cexp_physFourier,
      zero_sub, hn1, hn_neg1, hn_neg3]
    simp only [Complex.ofReal_one, one_mul, ← Complex.ofReal_exp, star_mul, star_inv₀,
      star_ofReal_c]
    intro heq
    have heq' : ((4 * Real.pi : ℝ)⁻¹ : ℂ) * (Real.exp (-(9 / 4 : ℝ)) : ℂ) =
        ((4 * Real.pi : ℝ)⁻¹ : ℂ) * (Real.exp (-(1 / 4 : ℝ)) : ℂ) := by
      linear_combination heq
    have hre := congrArg Complex.re (mul_left_cancel₀ hpi heq')
    simp only [Complex.ofReal_re] at hre
    linarith [Real.exp_lt_exp.mpr (by norm_num : -(9 / 4 : ℝ) < -(1 / 4 : ℝ))]
  · have hL := envSpectrum_harmRe_mul_neg_exp k₀ 1 1 0 1 hInt 0 0
    simp only [phi0, Nat.cast_one, one_smul, zero_add, hBmj_L1123_literal_rhs_apply,
      Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hL ⊢
    have hn0 : ‖(0 : Vec2)‖ ^ 2 = 0 := by simp
    have hn_neg2 : ‖-((2 : ℝ) • k₀)‖ ^ 2 = 4 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn1]; norm_num
    rw [hL, hk1, heaviside_pos (by norm_num), gaussian_cexp_physFourier, gaussian_cexp_physFourier,
      gaussian_cexp_physFourier, gaussian_cexp_physFourier, zero_sub, zero_sub,
      hn0, hn1, hn_neg1, hn_neg2]
    simp only [neg_zero, Complex.ofReal_one, one_mul, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, ← Complex.ofReal_exp, star_mul, star_inv₀, star_ofReal_c]
    rw [show (4 / 4 : ℝ) = 1 by norm_num]
    intro heq
    have heq' : ((4 * Real.pi : ℝ)⁻¹ : ℂ) * ((1 : ℂ) + (Real.exp (-1 : ℝ) : ℂ)) =
        ((4 * Real.pi : ℝ)⁻¹ : ℂ) * (2 * (Real.exp (-(1 / 4 : ℝ)) : ℂ)) := by
      linear_combination heq
    have hre := congrArg Complex.re (mul_left_cancel₀ hpi heq')
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have h_neg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have h_neg_qtr : (3 / 4 : ℝ) < Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)]
    linarith

/-! ### 4. Vertical velocity harmonic envelopes (`eq:wdefs`, `L1183–1217`) -/

/-- Second-order `(2,0)` vertical velocity harmonic envelope (`L1183`). -/
def wBar_20 (A B_zz B20_z : ℂ) : ℂ := B20_z + (1 / 2) * star A * B_zz
theorem wBar_20_def : wBar_20 = fun A B_zz B20_z ↦ B20_z + (1 / 2) * star A * B_zz := by
  funext A B_zz B20_z; unfold wBar_20; rfl
@[simp] theorem wBar_20_apply (A B_zz B20_z : ℂ) :
    wBar_20 A B_zz B20_z = B20_z + (1 / 2) * star A * B_zz := by rw [wBar_20_def]
/-- Second-order `(2,2)` vertical velocity harmonic envelope (`L1185`). -/
def wBar_22 (A B_zz B22_z : ℂ) : ℂ := B22_z + (1 / 2) * A * B_zz
theorem wBar_22_def : wBar_22 = fun A B_zz B22_z ↦ B22_z + (1 / 2) * A * B_zz := by
  funext A B_zz B22_z; unfold wBar_22; rfl
@[simp] theorem wBar_22_apply (A B_zz B22_z : ℂ) :
    wBar_22 A B_zz B22_z = B22_z + (1 / 2) * A * B_zz := by rw [wBar_22_def]
/-- Third-order `(3,1)` vertical velocity harmonic envelope (`L1187–1190`). -/
def wBar_31 (A B_zzz B20_zz B22_zz B31_z : ℂ) : ℂ := B31_z +
  (1 / 2) * star A * B22_zz + A * (B20_zz.re : ℂ) + (1 / 8) * A ^ 2 * star B_zzz +
  (1 / 4) * (Complex.normSq A : ℂ) * B_zzz
theorem wBar_31_def : wBar_31 = fun A B_zzz B20_zz B22_zz B31_z ↦
    B31_z + (1 / 2) * star A * B22_zz + A * (B20_zz.re : ℂ) +
      (1 / 8) * A ^ 2 * star B_zzz + (1 / 4) * (Complex.normSq A : ℂ) * B_zzz := by
  funext A B_zzz B20_zz B22_zz B31_z; unfold wBar_31; rfl
@[simp] theorem wBar_31_apply (A B_zzz B20_zz B22_zz B31_z : ℂ) :
    wBar_31 A B_zzz B20_zz B22_zz B31_z = B31_z + (1 / 2) * star A * B22_zz +
      A * (B20_zz.re : ℂ) + (1 / 8) * A ^ 2 * star B_zzz +
      (1 / 4) * (Complex.normSq A : ℂ) * B_zzz := by rw [wBar_31_def]
/-- Third-order `(3,3)` vertical velocity harmonic envelope (`L1194`). -/
def wBar_33 (A B_zzz B22_zz B33_z : ℂ) : ℂ := B33_z + (1 / 2) * A * B22_zz + (1 / 8) * A ^ 2 * B_zzz
theorem wBar_33_def :
    wBar_33 = fun A B_zzz B22_zz B33_z ↦ B33_z + (1 / 2) * A * B22_zz +
      (1 / 8) * A ^ 2 * B_zzz := by
  funext A B_zzz B22_zz B33_z; unfold wBar_33; rfl
@[simp] theorem wBar_33_apply (A B_zzz B22_zz B33_z : ℂ) :
    wBar_33 A B_zzz B22_zz B33_z = B33_z + (1 / 2) * A * B22_zz + (1 / 8) * A ^ 2 * B_zzz := by
  rw [wBar_33_def]

/-- Fourth-order `(4,0)` vertical velocity harmonic envelope (`L1197–1201`). -/
def wBar_40 (A B_zzzz B20_zzz B22_zzz B31_zz B40_z : ℂ) : ℂ := B40_z +
  (1 / 2) * star A * B31_zz + (1 / 4) * (Complex.normSq A : ℂ) * B20_zzz +
  (1 / 8) * star A ^ 2 * B22_zzz + (1 / 16) * (Complex.normSq A : ℂ) * star A * B_zzzz
theorem wBar_40_def : wBar_40 = fun A B_zzzz B20_zzz B22_zzz B31_zz B40_z ↦ B40_z +
    (1 / 2) * star A * B31_zz + (1 / 4) * (Complex.normSq A : ℂ) * B20_zzz +
    (1 / 8) * star A ^ 2 * B22_zzz + (1 / 16) * (Complex.normSq A : ℂ) * star A * B_zzzz := by
  funext A B_zzzz B20_zzz B22_zzz B31_zz B40_z; unfold wBar_40; rfl
@[simp] theorem wBar_40_apply (A B_zzzz B20_zzz B22_zzz B31_zz B40_z : ℂ) :
    wBar_40 A B_zzzz B20_zzz B22_zzz B31_zz B40_z = B40_z + (1 / 2) * star A * B31_zz +
      (1 / 4) * (Complex.normSq A : ℂ) * B20_zzz + (1 / 8) * star A ^ 2 * B22_zzz +
      (1 / 16) * (Complex.normSq A : ℂ) * star A * B_zzzz := by rw [wBar_40_def]
/-- Fourth-order `(4,2)` vertical velocity harmonic envelope (`L1204–1211`). -/
def wBar_42 (A B_zzzz B20_zzz B22_zzz B31_zz B33_zz B42_z : ℂ) : ℂ := B42_z +
  (1 / 2) * B31_zz * A + (1 / 2) * B33_zz * star A +
  (1 / 4) * (Complex.normSq A : ℂ) * B22_zzz + (1 / 4) * A ^ 2 * (B20_zzz.re : ℂ) +
  (1 / 16) * (Complex.normSq A : ℂ) * A * B_zzzz + (1 / 48) * A ^ 3 * star B_zzzz
theorem wBar_42_def : wBar_42 = fun A B_zzzz B20_zzz B22_zzz B31_zz B33_zz B42_z ↦ B42_z +
    (1 / 2) * B31_zz * A + (1 / 2) * B33_zz * star A +
    (1 / 4) * (Complex.normSq A : ℂ) * B22_zzz + (1 / 4) * A ^ 2 * (B20_zzz.re : ℂ) +
    (1 / 16) * (Complex.normSq A : ℂ) * A * B_zzzz + (1 / 48) * A ^ 3 * star B_zzzz := by
  funext A B_zzzz B20_zzz B22_zzz B31_zz B33_zz B42_z; unfold wBar_42; rfl
@[simp] theorem wBar_42_apply (A B_zzzz B20_zzz B22_zzz B31_zz B33_zz B42_z : ℂ) :
    wBar_42 A B_zzzz B20_zzz B22_zzz B31_zz B33_zz B42_z = B42_z + (1 / 2) * B31_zz * A +
      (1 / 2) * B33_zz * star A + (1 / 4) * (Complex.normSq A : ℂ) * B22_zzz +
      (1 / 4) * A ^ 2 * (B20_zzz.re : ℂ) + (1 / 16) * (Complex.normSq A : ℂ) * A * B_zzzz +
      (1 / 48) * A ^ 3 * star B_zzzz := by rw [wBar_42_def]
/-- Fourth-order `(4,4)` vertical velocity harmonic envelope (`L1214–1217`). -/
def wBar_44 (A B_zzzz B22_zzz B33_zz B44_z : ℂ) : ℂ :=
  B44_z + (1 / 2) * A * B33_zz + (1 / 8) * A ^ 2 * B22_zzz + (1 / 48) * A ^ 3 * B_zzzz
theorem wBar_44_def : wBar_44 = fun A B_zzzz B22_zzz B33_zz B44_z ↦
    B44_z + (1 / 2) * A * B33_zz + (1 / 8) * A ^ 2 * B22_zzz + (1 / 48) * A ^ 3 * B_zzzz := by
  funext A B_zzzz B22_zzz B33_zz B44_z; unfold wBar_44; rfl
@[simp] theorem wBar_44_apply (A B_zzzz B22_zzz B33_zz B44_z : ℂ) :
    wBar_44 A B_zzzz B22_zzz B33_zz B44_z = B44_z + (1 / 2) * A * B33_zz +
      (1 / 8) * A ^ 2 * B22_zzz + (1 / 48) * A ^ 3 * B_zzzz := by rw [wBar_44_def]

/-- Pointwise harmonic separation of `W^{(2)} = ∂_z Φ^{(2)} + ζ ∂_{zz} Φ^{(1)}` (`L1183–1185`). -/
theorem w_m2_harmRe (A B_zz B20_z B22_z Ξ : ℂ) (hΞ : Ξ * star Ξ = 1) :
    (harmRe B20_z Ξ 0 + harmRe B22_z Ξ 2) + harmRe A Ξ 1 * harmRe B_zz Ξ 1 =
      harmRe (wBar_20 A B_zz B20_z) Ξ 0 + harmRe (wBar_22 A B_zz B22_z) Ξ 2 := by
  have hphi := phi0_m2_harmRe A B_zz Ξ hΞ
  have h0 : wBar_20 A B_zz B20_z = B20_z - phiBar0_20 A B_zz := by simp
  have h2 : wBar_22 A B_zz B22_z = B22_z - phiBar0_22 A B_zz := by simp
  simp only [h0, h2, harmRe_apply, sub_mul, Complex.sub_re] at *; linarith

/-- Pointwise harmonic separation of `W^{(3)}` (`L1187–1194`). -/
theorem w_m3_harmRe (A B_zzz B20_zz B22_zz B31_z B33_z Ξ : ℂ) (hΞ : Ξ * star Ξ = 1) :
    (harmRe B31_z Ξ 1 + harmRe B33_z Ξ 3) +
        harmRe A Ξ 1 * (harmRe B20_zz Ξ 0 + harmRe B22_zz Ξ 2) +
        (1 / 2 : ℝ) * (harmRe A Ξ 1) ^ 2 * harmRe B_zzz Ξ 1 =
      harmRe (wBar_31 A B_zzz B20_zz B22_zz B31_z) Ξ 1 +
        harmRe (wBar_33 A B_zzz B22_zz B33_z) Ξ 3 := by
  have hphi := phi0_m3_harmRe A B_zzz B20_zz B22_zz Ξ hΞ
  have h1 : wBar_31 A B_zzz B20_zz B22_zz B31_z = B31_z - phiBar0_31 A B_zzz B20_zz B22_zz := by
    simp; ring
  have h3 : wBar_33 A B_zzz B22_zz B33_z = B33_z - phiBar0_33 A B_zzz B22_zz := by simp; ring
  simp only [h1, h3, harmRe_apply, sub_mul, Complex.sub_re] at *; linarith

/-- Pointwise harmonic separation of `W^{(4)}` (`L1197–1217`). -/
theorem w_m4_harmRe (A B_zzzz B20_zzz B22_zzz B31_zz B33_zz B40_z B42_z B44_z Ξ : ℂ)
    (hΞ : Ξ * star Ξ = 1) :
    (harmRe B40_z Ξ 0 + harmRe B42_z Ξ 2 + harmRe B44_z Ξ 4) +
        harmRe A Ξ 1 * (harmRe B31_zz Ξ 1 + harmRe B33_zz Ξ 3) +
        (1 / 2 : ℝ) * (harmRe A Ξ 1) ^ 2 * (harmRe B20_zzz Ξ 0 + harmRe B22_zzz Ξ 2) +
        (1 / 6 : ℝ) * (harmRe A Ξ 1) ^ 3 * harmRe B_zzzz Ξ 1 =
      harmRe (wBar_40 A B_zzzz B20_zzz B22_zzz B31_zz B40_z) Ξ 0 +
        harmRe (wBar_42 A B_zzzz B20_zzz B22_zzz B31_zz B33_zz B42_z) Ξ 2 +
        harmRe (wBar_44 A B_zzzz B22_zzz B33_zz B44_z) Ξ 4 := by
  have hphi := phi0_m4_harmRe A B_zzzz B20_zzz B22_zzz B31_zz B33_zz Ξ hΞ
  have h0 : wBar_40 A B_zzzz B20_zzz B22_zzz B31_zz B40_z =
      B40_z - phiBar0_40 A B_zzzz B20_zzz B22_zzz B31_zz := by simp [star_pow]; ring
  have h2 : wBar_42 A B_zzzz B20_zzz B22_zzz B31_zz B33_zz B42_z =
      B42_z - phiBar0_42 A B_zzzz B20_zzz B22_zzz B31_zz B33_zz := by simp; ring
  have h4 : wBar_44 A B_zzzz B22_zzz B33_zz B44_z =
      B44_z - phiBar0_44 A B_zzzz B22_zzz B33_zz := by simp; ring
  simp only [h0, h2, h4, harmRe_apply, sub_mul, Complex.sub_re] at *; linarith

/-- Exact harmonic separation of `hosWDef` at orders `m = 2, 3, 4` (`eq:wdefs`, `L1183–1217`). -/
theorem hosWDef_eq_harmRe_two (Φ_series : ℕ → ℝ → ℝ) (A Ξ : ℂ) (hΞ : Ξ * star Ξ = 1)
    (B11 B20 B22 : ℝ → ℂ) (hB11 : ContDiff ℝ 2 B11) (hB20 : ContDiff ℝ 1 B20)
    (hB22 : ContDiff ℝ 1 B22) (h1 : Φ_series 1 = fun z ↦ harmRe (B11 z) Ξ 1)
    (h2 : Φ_series 2 = fun z ↦ harmRe (B20 z) Ξ 0 + harmRe (B22 z) Ξ 2) :
    hosWDef Φ_series (harmRe A Ξ 1) 2 =
      harmRe (wBar_20 A (iteratedDeriv 2 B11 0) (iteratedDeriv 1 B20 0)) Ξ 0 +
        harmRe (wBar_22 A (iteratedDeriv 2 B11 0) (iteratedDeriv 1 B22 0)) Ξ 2 := by
  rw [hosWDef_apply, Finset.sum_range_succ, Finset.sum_range_one, h2, h1]
  simp only [Nat.zero_add, Nat.reduceAdd, iteratedDeriv_harmRe_two hB20 hB22 Ξ 0 2,
    iteratedDeriv_harmRe hB11 Ξ 1 0]
  simpa using w_m2_harmRe A (iteratedDeriv 2 B11 0) (iteratedDeriv 1 B20 0)
    (iteratedDeriv 1 B22 0) Ξ hΞ

theorem hosWDef_eq_harmRe_three (Φ_series : ℕ → ℝ → ℝ) (A Ξ : ℂ) (hΞ : Ξ * star Ξ = 1)
    (B11 B20 B22 B31 B33 : ℝ → ℂ) (hB11 : ContDiff ℝ 3 B11) (hB20 : ContDiff ℝ 2 B20)
    (hB22 : ContDiff ℝ 2 B22) (hB31 : ContDiff ℝ 1 B31) (hB33 : ContDiff ℝ 1 B33)
    (h1 : Φ_series 1 = fun z ↦ harmRe (B11 z) Ξ 1)
    (h2 : Φ_series 2 = fun z ↦ harmRe (B20 z) Ξ 0 + harmRe (B22 z) Ξ 2)
    (h3 : Φ_series 3 = fun z ↦ harmRe (B31 z) Ξ 1 + harmRe (B33 z) Ξ 3) :
    hosWDef Φ_series (harmRe A Ξ 1) 3 =
      harmRe (wBar_31 A (iteratedDeriv 3 B11 0) (iteratedDeriv 2 B20 0)
          (iteratedDeriv 2 B22 0) (iteratedDeriv 1 B31 0)) Ξ 1 +
        harmRe (wBar_33 A (iteratedDeriv 3 B11 0) (iteratedDeriv 2 B22 0)
          (iteratedDeriv 1 B33 0)) Ξ 3 := by
  rw [hosWDef_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h3, h2, h1]
  simp only [Nat.zero_add, Nat.reduceAdd, iteratedDeriv_harmRe_two hB31 hB33 Ξ 1 3,
    iteratedDeriv_harmRe_two hB20 hB22 Ξ 0 2, iteratedDeriv_harmRe hB11 Ξ 1 0]
  have halg := w_m3_harmRe A (iteratedDeriv 3 B11 0) (iteratedDeriv 2 B20 0)
    (iteratedDeriv 2 B22 0) (iteratedDeriv 1 B31 0) (iteratedDeriv 1 B33 0) Ξ hΞ
  norm_num [Nat.factorial] at halg ⊢; linarith

theorem hosWDef_eq_harmRe_four (Φ_series : ℕ → ℝ → ℝ) (A Ξ : ℂ) (hΞ : Ξ * star Ξ = 1)
    (B11 B20 B22 B31 B33 B40 B42 B44 : ℝ → ℂ)
    (hB11 : ContDiff ℝ 4 B11) (hB20 : ContDiff ℝ 3 B20) (hB22 : ContDiff ℝ 3 B22)
    (hB31 : ContDiff ℝ 2 B31) (hB33 : ContDiff ℝ 2 B33) (hB40 : ContDiff ℝ 1 B40)
    (hB42 : ContDiff ℝ 1 B42) (hB44 : ContDiff ℝ 1 B44)
    (h1 : Φ_series 1 = fun z ↦ harmRe (B11 z) Ξ 1)
    (h2 : Φ_series 2 = fun z ↦ harmRe (B20 z) Ξ 0 + harmRe (B22 z) Ξ 2)
    (h3 : Φ_series 3 = fun z ↦ harmRe (B31 z) Ξ 1 + harmRe (B33 z) Ξ 3)
    (h4 : Φ_series 4 = fun z ↦ harmRe (B40 z) Ξ 0 + harmRe (B42 z) Ξ 2 + harmRe (B44 z) Ξ 4) :
    hosWDef Φ_series (harmRe A Ξ 1) 4 =
      harmRe (wBar_40 A (iteratedDeriv 4 B11 0) (iteratedDeriv 3 B20 0)
          (iteratedDeriv 3 B22 0) (iteratedDeriv 2 B31 0) (iteratedDeriv 1 B40 0)) Ξ 0 +
        harmRe (wBar_42 A (iteratedDeriv 4 B11 0) (iteratedDeriv 3 B20 0)
          (iteratedDeriv 3 B22 0) (iteratedDeriv 2 B31 0) (iteratedDeriv 2 B33 0)
          (iteratedDeriv 1 B42 0)) Ξ 2 +
        harmRe (wBar_44 A (iteratedDeriv 4 B11 0) (iteratedDeriv 3 B22 0)
          (iteratedDeriv 2 B33 0) (iteratedDeriv 1 B44 0)) Ξ 4 := by
  rw [hosWDef_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h4, h3, h2, h1]
  simp only [Nat.zero_add, Nat.reduceAdd, iteratedDeriv_harmRe_three hB40 hB42 hB44 Ξ 0 2 4,
    iteratedDeriv_harmRe_two hB31 hB33 Ξ 1 3, iteratedDeriv_harmRe_two hB20 hB22 Ξ 0 2,
    iteratedDeriv_harmRe hB11 Ξ 1 0]
  have halg := w_m4_harmRe A (iteratedDeriv 4 B11 0) (iteratedDeriv 3 B20 0)
    (iteratedDeriv 3 B22 0) (iteratedDeriv 2 B31 0) (iteratedDeriv 2 B33 0)
    (iteratedDeriv 1 B40 0) (iteratedDeriv 1 B42 0) (iteratedDeriv 1 B44 0) Ξ hΞ
  norm_num [Nat.factorial] at halg ⊢; linarith

/-! ### 5. Nonlinear forcing harmonic envelopes (`sub:cees_wt`: `eq:bmws` & `eq:bmts`,
  `L1264–1316`) -/

/-- Second-order `(2,0)` kinematic nonlinear forcing harmonic envelope (`eq:bmws`, `L1264`). -/
def scriptWBar_20 (wBar20 : ℂ) (dA dB : Fin 2 → ℂ) : ℂ :=
  wBar20 - (1 / 2) * cdot2 (fun l ↦ star (dB l)) dA
theorem scriptWBar_20_def : scriptWBar_20 = fun wBar20 dA dB ↦
    wBar20 - (1 / 2) * cdot2 (fun l ↦ star (dB l)) dA := by
  funext wBar20 dA dB; unfold scriptWBar_20; rfl
@[simp] theorem scriptWBar_20_apply (wBar20 : ℂ) (dA dB : Fin 2 → ℂ) :
    scriptWBar_20 wBar20 dA dB = wBar20 - (1 / 2) * cdot2 (fun l ↦ star (dB l)) dA := by
  rw [scriptWBar_20_def]
/-- Second-order `(2,2)` kinematic nonlinear forcing harmonic envelope (`eq:bmws`, `L1266`). -/
def scriptWBar_22 (wBar22 : ℂ) (dA dB : Fin 2 → ℂ) : ℂ := wBar22 - (1 / 2) * cdot2 dB dA
theorem scriptWBar_22_def : scriptWBar_22 = fun wBar22 dA dB ↦ wBar22 - (1 / 2) * cdot2 dB dA := by
  funext wBar22 dA dB; unfold scriptWBar_22; rfl
@[simp] theorem scriptWBar_22_apply (wBar22 : ℂ) (dA dB : Fin 2 → ℂ) :
    scriptWBar_22 wBar22 dA dB = wBar22 - (1 / 2) * cdot2 dB dA := by rw [scriptWBar_22_def]
/-- Third-order `(3,1)` kinematic nonlinear forcing harmonic envelope (`eq:bmws`, `L1268`). -/
def scriptWBar_31 (wBar31 B_z : ℂ) (dA : Fin 2 → ℂ) : ℂ :=
  wBar31 + (1 / 4) * star B_z * cdot2 dA dA + (1 / 2) * B_z * (cnormSq2 dA : ℂ)
theorem scriptWBar_31_def : scriptWBar_31 = fun wBar31 B_z dA ↦
    wBar31 + (1 / 4) * star B_z * cdot2 dA dA + (1 / 2) * B_z * (cnormSq2 dA : ℂ) := by
  funext wBar31 B_z dA; unfold scriptWBar_31; rfl
@[simp] theorem scriptWBar_31_apply (wBar31 B_z : ℂ) (dA : Fin 2 → ℂ) :
    scriptWBar_31 wBar31 B_z dA =
      wBar31 + (1 / 4) * star B_z * cdot2 dA dA + (1 / 2) * B_z * (cnormSq2 dA : ℂ) := by
  rw [scriptWBar_31_def]
/-- Third-order `(3,3)` kinematic nonlinear forcing harmonic envelope (`eq:bmws`, `L1270`). -/
def scriptWBar_33 (wBar33 B_z : ℂ) (dA : Fin 2 → ℂ) : ℂ := wBar33 + (1 / 4) * B_z * cdot2 dA dA
theorem scriptWBar_33_def :
    scriptWBar_33 = fun wBar33 B_z dA ↦ wBar33 + (1 / 4) * B_z * cdot2 dA dA := by
  funext wBar33 B_z dA; unfold scriptWBar_33; rfl
@[simp] theorem scriptWBar_33_apply (wBar33 B_z : ℂ) (dA : Fin 2 → ℂ) :
    scriptWBar_33 wBar33 B_z dA = wBar33 + (1 / 4) * B_z * cdot2 dA dA := by rw [scriptWBar_33_def]
/-- Fourth-order `(4,0)` kinematic nonlinear forcing harmonic envelope (`eq:bmws`, `L1272–1274`). -/
def scriptWBar_40 (wBar40 wBar20 wBar22 : ℂ) (dA : Fin 2 → ℂ) : ℂ := wBar40 +
  (1 / 2) * wBar20 * (cnormSq2 dA : ℂ) +
  (1 / 4) * wBar22 * cdot2 (fun l ↦ star (dA l)) (fun l ↦ star (dA l))
theorem scriptWBar_40_def : scriptWBar_40 = fun wBar40 wBar20 wBar22 dA ↦ wBar40 +
    (1 / 2) * wBar20 * (cnormSq2 dA : ℂ) +
    (1 / 4) * wBar22 * cdot2 (fun l ↦ star (dA l)) (fun l ↦ star (dA l)) := by
  funext wBar40 wBar20 wBar22 dA; unfold scriptWBar_40; rfl
@[simp] theorem scriptWBar_40_apply (wBar40 wBar20 wBar22 : ℂ) (dA : Fin 2 → ℂ) :
    scriptWBar_40 wBar40 wBar20 wBar22 dA = wBar40 + (1 / 2) * wBar20 * (cnormSq2 dA : ℂ) +
      (1 / 4) * wBar22 * cdot2 (fun l ↦ star (dA l)) (fun l ↦ star (dA l)) := by
  rw [scriptWBar_40_def]
/-- Fourth-order `(4,2)` kinematic nonlinear forcing harmonic envelope (`eq:bmws`, `L1276–1279`). -/
def scriptWBar_42 (wBar42 wBar20 wBar22 : ℂ) (dA : Fin 2 → ℂ) : ℂ :=
  wBar42 + (1 / 2) * (wBar20.re : ℂ) * cdot2 dA dA + (1 / 2) * wBar22 * (cnormSq2 dA : ℂ)
theorem scriptWBar_42_def : scriptWBar_42 = fun wBar42 wBar20 wBar22 dA ↦
    wBar42 + (1 / 2) * (wBar20.re : ℂ) * cdot2 dA dA + (1 / 2) * wBar22 * (cnormSq2 dA : ℂ) := by
  funext wBar42 wBar20 wBar22 dA; unfold scriptWBar_42; rfl
@[simp] theorem scriptWBar_42_apply (wBar42 wBar20 wBar22 : ℂ) (dA : Fin 2 → ℂ) :
    scriptWBar_42 wBar42 wBar20 wBar22 dA = wBar42 + (1 / 2) * (wBar20.re : ℂ) * cdot2 dA dA +
      (1 / 2) * wBar22 * (cnormSq2 dA : ℂ) := by rw [scriptWBar_42_def]
/-- Fourth-order `(4,4)` kinematic nonlinear forcing harmonic envelope (`eq:bmws`, `L1281–1283`). -/
def scriptWBar_44 (wBar44 wBar22 : ℂ) (dA : Fin 2 → ℂ) : ℂ :=
    wBar44 + (1 / 4) * wBar22 * cdot2 dA dA
theorem scriptWBar_44_def :
    scriptWBar_44 = fun wBar44 wBar22 dA ↦ wBar44 + (1 / 4) * wBar22 * cdot2 dA dA := by
  funext wBar44 wBar22 dA; unfold scriptWBar_44; rfl
@[simp] theorem scriptWBar_44_apply (wBar44 wBar22 : ℂ) (dA : Fin 2 → ℂ) :
    scriptWBar_44 wBar44 wBar22 dA = wBar44 + (1 / 4) * wBar22 * cdot2 dA dA := by
  rw [scriptWBar_44_def]

/-- Second-order `(2,0)` dynamic nonlinear forcing harmonic envelope (`eq:bmts`, `L1292`). -/
def scriptTBar_20 (B_z : ℂ) (dB : Fin 2 → ℂ) : ℂ :=
  -(1 / 4) * (cnormSq2 dB : ℂ) + (1 / 4) * (Complex.normSq B_z : ℂ)
theorem scriptTBar_20_def : scriptTBar_20 = fun B_z dB ↦
    -(1 / 4) * (cnormSq2 dB : ℂ) + (1 / 4) * (Complex.normSq B_z : ℂ) := by
  funext B_z dB; unfold scriptTBar_20; rfl
@[simp] theorem scriptTBar_20_apply (B_z : ℂ) (dB : Fin 2 → ℂ) :
    scriptTBar_20 B_z dB = -(1 / 4) * (cnormSq2 dB : ℂ) + (1 / 4) * (Complex.normSq B_z : ℂ) := by
  rw [scriptTBar_20_def]
/-- Second-order `(2,2)` dynamic nonlinear forcing harmonic envelope (`eq:bmts`, `L1294`). -/
def scriptTBar_22 (B_z : ℂ) (dB : Fin 2 → ℂ) : ℂ := -(1 / 4) * cdot2 dB dB + (1 / 4) * B_z ^ 2
theorem scriptTBar_22_def :
    scriptTBar_22 = fun B_z dB ↦ -(1 / 4) * cdot2 dB dB + (1 / 4) * B_z ^ 2 := by
  funext B_z dB; unfold scriptTBar_22; rfl
@[simp] theorem scriptTBar_22_apply (B_z : ℂ) (dB : Fin 2 → ℂ) :
    scriptTBar_22 B_z dB = -(1 / 4) * cdot2 dB dB + (1 / 4) * B_z ^ 2 := by rw [scriptTBar_22_def]
/-- Third-order `(3,1)` dynamic nonlinear forcing harmonic envelope (`eq:bmts`, `L1296`). -/
def scriptTBar_31 (wBar20 wBar22 B_z : ℂ) : ℂ :=
  (1 / 2) * wBar22 * star B_z + (wBar20.re : ℂ) * B_z
theorem scriptTBar_31_def :
    scriptTBar_31 =
      fun wBar20 wBar22 B_z ↦ (1 / 2) * wBar22 * star B_z + (wBar20.re : ℂ) * B_z := by
  funext wBar20 wBar22 B_z; unfold scriptTBar_31; rfl
@[simp] theorem scriptTBar_31_apply (wBar20 wBar22 B_z : ℂ) :
    scriptTBar_31 wBar20 wBar22 B_z = (1 / 2) * wBar22 * star B_z + (wBar20.re : ℂ) * B_z := by
  rw [scriptTBar_31_def]
/-- Third-order `(3,3)` dynamic nonlinear forcing harmonic envelope (`eq:bmts`, `L1298`). -/
def scriptTBar_33 (wBar22 B_z : ℂ) : ℂ := (1 / 2) * wBar22 * B_z
theorem scriptTBar_33_def : scriptTBar_33 = fun wBar22 B_z ↦ (1 / 2) * wBar22 * B_z := by
  funext wBar22 B_z; unfold scriptTBar_33; rfl
@[simp] theorem scriptTBar_33_apply (wBar22 B_z : ℂ) :
    scriptTBar_33 wBar22 B_z = (1 / 2) * wBar22 * B_z := by rw [scriptTBar_33_def]
/-- Fourth-order `(4,0)` dynamic nonlinear forcing harmonic envelope (`eq:bmts`, `L1300–1304`). -/
def scriptTBar_40 (wBar11 wBar20 wBar22 wBar31 : ℂ) (dA : Fin 2 → ℂ) : ℂ :=
  (1 / 2) * ((wBar20.re ^ 2 : ℝ) : ℂ) + (1 / 4) * (Complex.normSq wBar22 : ℂ) +
    (1 / 2) * wBar11 * star wBar31 + (1 / 8) * (Complex.normSq wBar11 : ℂ) * (cnormSq2 dA : ℂ) +
    (1 / 16) * wBar11 ^ 2 * cdot2 (fun l ↦ star (dA l)) (fun l ↦ star (dA l))
theorem scriptTBar_40_def : scriptTBar_40 = fun wBar11 wBar20 wBar22 wBar31 dA ↦
    (1 / 2) * ((wBar20.re ^ 2 : ℝ) : ℂ) + (1 / 4) * (Complex.normSq wBar22 : ℂ) +
      (1 / 2) * wBar11 * star wBar31 + (1 / 8) * (Complex.normSq wBar11 : ℂ) * (cnormSq2 dA : ℂ) +
      (1 / 16) * wBar11 ^ 2 * cdot2 (fun l ↦ star (dA l)) (fun l ↦ star (dA l)) := by
  funext wBar11 wBar20 wBar22 wBar31 dA; unfold scriptTBar_40; rfl
@[simp] theorem scriptTBar_40_apply (wBar11 wBar20 wBar22 wBar31 : ℂ) (dA : Fin 2 → ℂ) :
    scriptTBar_40 wBar11 wBar20 wBar22 wBar31 dA = (1 / 2) * ((wBar20.re ^ 2 : ℝ) : ℂ) +
      (1 / 4) * (Complex.normSq wBar22 : ℂ) + (1 / 2) * wBar11 * star wBar31 +
      (1 / 8) * (Complex.normSq wBar11 : ℂ) * (cnormSq2 dA : ℂ) +
      (1 / 16) * wBar11 ^ 2 * cdot2 (fun l ↦ star (dA l)) (fun l ↦ star (dA l)) := by
  rw [scriptTBar_40_def]
/-- Fourth-order `(4,2)` dynamic nonlinear forcing harmonic envelope (`eq:bmts`, `L1306–1311`). -/
def scriptTBar_42 (wBar11 wBar20 wBar22 wBar31 wBar33 : ℂ) (dA : Fin 2 → ℂ) : ℂ :=
  (wBar20.re : ℂ) * wBar22 + (1 / 2) * wBar11 * wBar31 + (1 / 2) * star wBar11 * wBar33 +
    (1 / 8) * (Complex.normSq wBar11 : ℂ) * cdot2 dA dA + (1 / 8) * wBar11 ^ 2 * (cnormSq2 dA : ℂ)
theorem scriptTBar_42_def : scriptTBar_42 = fun wBar11 wBar20 wBar22 wBar31 wBar33 dA ↦
    (wBar20.re : ℂ) * wBar22 + (1 / 2) * wBar11 * wBar31 + (1 / 2) * star wBar11 * wBar33 +
      (1 / 8) * (Complex.normSq wBar11 : ℂ) * cdot2 dA dA +
      (1 / 8) * wBar11 ^ 2 * (cnormSq2 dA : ℂ) := by
  funext wBar11 wBar20 wBar22 wBar31 wBar33 dA; unfold scriptTBar_42; rfl
@[simp] theorem scriptTBar_42_apply (wBar11 wBar20 wBar22 wBar31 wBar33 : ℂ) (dA : Fin 2 → ℂ) :
    scriptTBar_42 wBar11 wBar20 wBar22 wBar31 wBar33 dA = (wBar20.re : ℂ) * wBar22 +
      (1 / 2) * wBar11 * wBar31 + (1 / 2) * star wBar11 * wBar33 +
      (1 / 8) * (Complex.normSq wBar11 : ℂ) * cdot2 dA dA +
      (1 / 8) * wBar11 ^ 2 * (cnormSq2 dA : ℂ) := by rw [scriptTBar_42_def]
/-- Fourth-order `(4,4)` dynamic nonlinear forcing harmonic envelope (`eq:bmts`, `L1313–1315`). -/
def scriptTBar_44 (wBar11 wBar22 wBar33 : ℂ) (dA : Fin 2 → ℂ) : ℂ :=
  (1 / 4) * wBar22 ^ 2 + (1 / 2) * wBar11 * wBar33 + (1 / 16) * wBar11 ^ 2 * cdot2 dA dA
theorem scriptTBar_44_def : scriptTBar_44 = fun wBar11 wBar22 wBar33 dA ↦
    (1 / 4) * wBar22 ^ 2 + (1 / 2) * wBar11 * wBar33 + (1 / 16) * wBar11 ^ 2 * cdot2 dA dA := by
  funext wBar11 wBar22 wBar33 dA; unfold scriptTBar_44; rfl
@[simp] theorem scriptTBar_44_apply (wBar11 wBar22 wBar33 : ℂ) (dA : Fin 2 → ℂ) :
    scriptTBar_44 wBar11 wBar22 wBar33 dA = (1 / 4) * wBar22 ^ 2 +
      (1 / 2) * wBar11 * wBar33 + (1 / 16) * wBar11 ^ 2 * cdot2 dA dA := by rw [scriptTBar_44_def]

private lemma fderiv_harmRe_one_single (k₀ : Vec2) (ω₀ α β t : ℝ) (l : Fin 2)
    {A : Vec2 → ℂ} {x : Vec2} (hA : DifferentiableAt ℝ A x) :
    let ζ : Vec2 → ℝ := fun y ↦ harmRe (A y) (carrierPhase k₀ ω₀ α β y t) 1
    fderiv ℝ ζ x (EuclideanSpace.single l (1 : ℝ)) =
      harmRe (shiftedPartial k₀ α l A x) (carrierPhase k₀ ω₀ α β x t) 1 := by
  intro ζ
  let B : Vec2 → ℂ := fun y ↦ star (carrierPhase k₀ ω₀ α β y t)
  have hprod := product_grad_envelope_pointwise k₀ ω₀ α β t l (B := B) hA
  set Ξ := carrierPhase k₀ ω₀ α β x t
  have hχ_eq : (fun y : Vec2 ↦ (((1 / 2 : ℂ) * (A y * carrierPhase k₀ ω₀ α β y t +
      star (A y * carrierPhase k₀ ω₀ α β y t))).re : ℂ)) = fun y ↦ (ζ y : ℂ) := by
    ext y; simp only [ζ, harmRe_eq_half_re, pow_one]
  have hξ_val : ((1 / 2 : ℂ) * (B x * Ξ + star (B x * Ξ))).re = 1 := by
    rw [show B x * Ξ = 1 from star_mul_carrierPhase k₀ ω₀ α β x t]; norm_num
  have hp_eq := partialVec2_ofReal l ζ x
  dsimp only at hprod; rw [hχ_eq, hξ_val, hp_eq, Complex.ofReal_one, mul_one] at hprod
  apply Complex.ofReal_injective; rw [hprod, ofReal_harmRe]
  change (1 / 4 : ℂ) * (shiftedPartial k₀ α l A x * star Ξ * Ξ ^ 2 +
      star (shiftedPartial k₀ α l A x * star Ξ * Ξ ^ 2)) +
    (1 / 4 : ℂ) * (shiftedPartial k₀ α l A x * star (star Ξ) +
      star (shiftedPartial k₀ α l A x * star (star Ξ))) =
    (1 / 2 : ℂ) * (shiftedPartial k₀ α l A x * Ξ ^ 1 + star (shiftedPartial k₀ α l A x * Ξ ^ 1))
  rw [star_star, show shiftedPartial k₀ α l A x * star Ξ * Ξ ^ 2 =
    shiftedPartial k₀ α l A x * (star Ξ * Ξ) * Ξ by ring, star_mul_carrierPhase, mul_one, pow_one]
  ring

private lemma grad_dot_harmRe (k₀ : Vec2) (ω₀ α β t : ℝ) {A B_s : Vec2 → ℂ} {x : Vec2}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B_s x) :
    let ζ : Vec2 → ℝ := fun y ↦ harmRe (A y) (carrierPhase k₀ ω₀ α β y t) 1
    let ψ : Vec2 → ℝ := fun y ↦ harmRe (B_s y) (carrierPhase k₀ ω₀ α β y t) 1
    let Ξ := carrierPhase k₀ ω₀ α β x t
    let dA := shiftedGrad k₀ α A x
    let dB := shiftedGrad k₀ α B_s x
    (∑ l : Fin 2, fderiv ℝ ψ x (EuclideanSpace.single l (1 : ℝ)) *
        fderiv ℝ ζ x (EuclideanSpace.single l (1 : ℝ))) =
      harmRe ((1 / 2 : ℂ) * cdot2 (fun l ↦ star (dB l)) dA) Ξ 0 +
        harmRe ((1 / 2 : ℂ) * cdot2 dB dA) Ξ 2 := by
  intro ζ ψ Ξ dA dB; dsimp only [ζ, ψ]
  rw [Fin.sum_univ_two, fderiv_harmRe_one_single k₀ ω₀ α β t 0 hB,
    fderiv_harmRe_one_single k₀ ω₀ α β t 1 hB, fderiv_harmRe_one_single k₀ ω₀ α β t 0 hA,
    fderiv_harmRe_one_single k₀ ω₀ α β t 1 hA]
  have hΞ := carrierPhase_mul_star k₀ ω₀ α β x t
  dsimp only [Ξ, dA, dB]; generalize carrierPhase k₀ ω₀ α β x t = Ξ' at hΞ ⊢
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [cdot2_apply, shiftedGrad_apply, star_add, star_mul, star_div₀, star_one,
    star_ofNat, star_pow, star_star, hΞ_star]
  field_simp; ring

private lemma grad_normSq_harmRe (k₀ : Vec2) (ω₀ α β t : ℝ)
    {A : Vec2 → ℂ} {x : Vec2} (hA : DifferentiableAt ℝ A x) :
    let ζ : Vec2 → ℝ := fun y ↦ harmRe (A y) (carrierPhase k₀ ω₀ α β y t) 1
    let Ξ := carrierPhase k₀ ω₀ α β x t
    let dA := shiftedGrad k₀ α A x
    ‖fderiv ℝ ζ x‖ ^ 2 = (1 / 2 : ℝ) * cnormSq2 dA + harmRe ((1 / 2 : ℂ) * cdot2 dA dA) Ξ 2 := by
  intro ζ Ξ dA; dsimp only [ζ]
  rw [fderiv_vec2_norm_sq, fderiv_harmRe_one_single k₀ ω₀ α β t 0 hA,
    fderiv_harmRe_one_single k₀ ω₀ α β t 1 hA]
  have hΞ := carrierPhase_mul_star k₀ ω₀ α β x t
  dsimp only [Ξ, dA]; generalize carrierPhase k₀ ω₀ α β x t = Ξ' at hΞ ⊢
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [cnormSq2_apply, cdot2_apply, shiftedGrad_apply, Complex.ofReal_add, ofReal_normSq_eq,
    star_add, star_mul, star_div₀, star_one, star_ofNat, star_pow, hΞ_star]
  field_simp; ring

/-- Harmonic separation of `hosScriptW` at order `m = 2` (`eq:bmws`, `L1264–1266`). -/
theorem hosScriptW_eq_harmRe_two (k₀ : Vec2) (ω₀ α β t : ℝ)
    {A B_s : Vec2 → ℂ} {x : Vec2} (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B_s x)
    (W_seq : ℕ → ℝ) (wBar20 wBar22 : ℂ)
    (hW2 : W_seq 2 = harmRe wBar20 (carrierPhase k₀ ω₀ α β x t) 0 +
      harmRe wBar22 (carrierPhase k₀ ω₀ α β x t) 2) :
    let ζ : Vec2 → ℝ := fun y ↦ harmRe (A y) (carrierPhase k₀ ω₀ α β y t) 1
    let ψ : Vec2 → ℝ := fun y ↦ harmRe (B_s y) (carrierPhase k₀ ω₀ α β y t) 1
    let Ξ := carrierPhase k₀ ω₀ α β x t
    let dA := shiftedGrad k₀ α A x
    let dB := shiftedGrad k₀ α B_s x
    let gradPsiDotZeta := ∑ l : Fin 2,
      fderiv ℝ ψ x (EuclideanSpace.single l (1 : ℝ)) *
        fderiv ℝ ζ x (EuclideanSpace.single l (1 : ℝ))
    hosScriptW W_seq gradPsiDotZeta (‖fderiv ℝ ζ x‖ ^ 2) 2 =
      harmRe (scriptWBar_20 wBar20 dA dB) Ξ 0 + harmRe (scriptWBar_22 wBar22 dA dB) Ξ 2 := by
  intro ζ ψ Ξ dA dB gradPsiDotZeta; dsimp only [ζ, ψ, Ξ, dA, dB, gradPsiDotZeta]
  rw [hosScriptW_two, hW2, grad_dot_harmRe k₀ ω₀ α β t hA hB]
  simp only [scriptWBar_20_apply, scriptWBar_22_apply, harmRe_apply, sub_mul, Complex.sub_re]; ring

/-- Harmonic separation of `hosScriptW` at order `m = 3` (`eq:bmws`, `L1269–1272`). -/
theorem hosScriptW_eq_harmRe_three (k₀ : Vec2) (ω₀ α β t : ℝ)
    {A : Vec2 → ℂ} {x : Vec2} (hA : DifferentiableAt ℝ A x)
    (W_seq : ℕ → ℝ) (B_z wBar31 wBar33 : ℂ)
    (hW1 : W_seq 1 = harmRe B_z (carrierPhase k₀ ω₀ α β x t) 1)
    (hW3 : W_seq 3 = harmRe wBar31 (carrierPhase k₀ ω₀ α β x t) 1 +
      harmRe wBar33 (carrierPhase k₀ ω₀ α β x t) 3) :
    let ζ : Vec2 → ℝ := fun y ↦ harmRe (A y) (carrierPhase k₀ ω₀ α β y t) 1
    let Ξ := carrierPhase k₀ ω₀ α β x t
    let dA := shiftedGrad k₀ α A x
    hosScriptW W_seq 0 (‖fderiv ℝ ζ x‖ ^ 2) 3 =
      harmRe (scriptWBar_31 wBar31 B_z dA) Ξ 1 + harmRe (scriptWBar_33 wBar33 B_z dA) Ξ 3 := by
  intro ζ Ξ dA; dsimp only [ζ, Ξ, dA]
  rw [hosScriptW_three, hW3, hW1, grad_normSq_harmRe k₀ ω₀ α β t hA]
  have hΞ := carrierPhase_mul_star k₀ ω₀ α β x t
  generalize carrierPhase k₀ ω₀ α β x t = Ξ' at hΞ ⊢
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [scriptWBar_31_apply, scriptWBar_33_apply, star_ofReal_c, star_add, star_mul,
    star_div₀, star_one, star_ofNat, star_pow, star_star, hΞ_star]
  field_simp; ring

/-- Harmonic separation of `hosScriptW` at order `m = 4` (`eq:bmws`, `L1275–1283`). -/
theorem hosScriptW_eq_harmRe_four (k₀ : Vec2) (ω₀ α β t : ℝ)
    {A : Vec2 → ℂ} {x : Vec2} (hA : DifferentiableAt ℝ A x)
    (W_seq : ℕ → ℝ) (wBar20 wBar22 wBar40 wBar42 wBar44 : ℂ)
    (hW2 : W_seq 2 = harmRe wBar20 (carrierPhase k₀ ω₀ α β x t) 0 +
      harmRe wBar22 (carrierPhase k₀ ω₀ α β x t) 2)
    (hW4 : W_seq 4 = harmRe wBar40 (carrierPhase k₀ ω₀ α β x t) 0 +
      harmRe wBar42 (carrierPhase k₀ ω₀ α β x t) 2 +
      harmRe wBar44 (carrierPhase k₀ ω₀ α β x t) 4) :
    let ζ : Vec2 → ℝ := fun y ↦ harmRe (A y) (carrierPhase k₀ ω₀ α β y t) 1
    let Ξ := carrierPhase k₀ ω₀ α β x t
    let dA := shiftedGrad k₀ α A x
    hosScriptW W_seq 0 (‖fderiv ℝ ζ x‖ ^ 2) 4 =
      harmRe (scriptWBar_40 wBar40 wBar20 wBar22 dA) Ξ 0 +
        harmRe (scriptWBar_42 wBar42 wBar20 wBar22 dA) Ξ 2 +
        harmRe (scriptWBar_44 wBar44 wBar22 dA) Ξ 4 := by
  intro ζ Ξ dA; dsimp only [ζ, Ξ, dA]
  rw [hosScriptW_four, hW4, hW2, grad_normSq_harmRe k₀ ω₀ α β t hA]
  have hΞ := carrierPhase_mul_star k₀ ω₀ α β x t
  generalize carrierPhase k₀ ω₀ α β x t = Ξ' at hΞ ⊢
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [scriptWBar_40_apply, scriptWBar_42_apply, scriptWBar_44_apply, cdot2_apply,
    ofReal_re_eq, star_ofReal_c, star_add, star_mul, star_div₀, star_one, star_ofNat, star_pow,
    star_star, hΞ_star]
  field_simp; ring

/-- Harmonic separation of `hosScriptT` at order `m = 2` (`eq:bmts`, `L1292–1295`). -/
theorem hosScriptT_eq_harmRe_two (k₀ : Vec2) (ω₀ α β t : ℝ)
    {B_s : Vec2 → ℂ} {x : Vec2} (hB : DifferentiableAt ℝ B_s x)
    (W_seq : ℕ → ℝ) (B_z : ℂ) (hW1 : W_seq 1 = harmRe B_z (carrierPhase k₀ ω₀ α β x t) 1) :
    let ψ : Vec2 → ℝ := fun y ↦ harmRe (B_s y) (carrierPhase k₀ ω₀ α β y t) 1
    let Ξ := carrierPhase k₀ ω₀ α β x t
    let dB := shiftedGrad k₀ α B_s x
    hosScriptT W_seq (‖fderiv ℝ ψ x‖ ^ 2) 0 2 =
      harmRe (scriptTBar_20 B_z dB) Ξ 0 + harmRe (scriptTBar_22 B_z dB) Ξ 2 := by
  intro ψ Ξ dB; dsimp only [ψ, Ξ, dB]
  rw [hosScriptT_two, hW1, grad_normSq_harmRe k₀ ω₀ α β t hB]
  have hΞ := carrierPhase_mul_star k₀ ω₀ α β x t
  generalize carrierPhase k₀ ω₀ α β x t = Ξ' at hΞ ⊢
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [scriptTBar_20_apply, scriptTBar_22_apply, ofReal_normSq_eq, star_ofReal_c, star_add,
    star_mul, star_neg, star_div₀, star_one, star_ofNat, star_pow, star_star, hΞ_star]
  field_simp; ring

/-- Harmonic separation of `hosScriptT` at order `m = 3` (`eq:bmts`, `L1298–1301`). -/
theorem hosScriptT_eq_harmRe_three (W_seq : ℕ → ℝ) (B_z wBar20 wBar22 Ξ : ℂ)
    (hΞ : Ξ * star Ξ = 1) (hW1 : W_seq 1 = harmRe B_z Ξ 1)
    (hW2 : W_seq 2 = harmRe wBar20 Ξ 0 + harmRe wBar22 Ξ 2) :
    hosScriptT W_seq 0 0 3 =
      harmRe (scriptTBar_31 wBar20 wBar22 B_z) Ξ 1 + harmRe (scriptTBar_33 wBar22 B_z) Ξ 3 := by
  rw [hosScriptT_three, hW1, hW2]
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [scriptTBar_31_apply, scriptTBar_33_apply, ofReal_re_eq, star_add, star_mul,
    star_div₀, star_one, star_ofNat, star_pow, star_star, hΞ_star]
  field_simp; ring

/-- Harmonic separation of `hosScriptT` at order `m = 4` (`eq:bmts`, `L1304–1315`). -/
theorem hosScriptT_eq_harmRe_four (k₀ : Vec2) (ω₀ α β t : ℝ)
    {A : Vec2 → ℂ} {x : Vec2} (hA : DifferentiableAt ℝ A x)
    (W_seq : ℕ → ℝ) (wBar11 wBar20 wBar22 wBar31 wBar33 : ℂ)
    (hW1 : W_seq 1 = harmRe wBar11 (carrierPhase k₀ ω₀ α β x t) 1)
    (hW2 : W_seq 2 = harmRe wBar20 (carrierPhase k₀ ω₀ α β x t) 0 +
      harmRe wBar22 (carrierPhase k₀ ω₀ α β x t) 2)
    (hW3 : W_seq 3 = harmRe wBar31 (carrierPhase k₀ ω₀ α β x t) 1 +
      harmRe wBar33 (carrierPhase k₀ ω₀ α β x t) 3) :
    let ζ : Vec2 → ℝ := fun y ↦ harmRe (A y) (carrierPhase k₀ ω₀ α β y t) 1
    let Ξ := carrierPhase k₀ ω₀ α β x t
    let dA := shiftedGrad k₀ α A x
    hosScriptT W_seq 0 (‖fderiv ℝ ζ x‖ ^ 2) 4 =
      harmRe (scriptTBar_40 wBar11 wBar20 wBar22 wBar31 dA) Ξ 0 +
        harmRe (scriptTBar_42 wBar11 wBar20 wBar22 wBar31 wBar33 dA) Ξ 2 +
        harmRe (scriptTBar_44 wBar11 wBar22 wBar33 dA) Ξ 4 := by
  intro ζ Ξ dA; dsimp only [ζ, Ξ, dA]
  rw [hosScriptT_four, hW1, hW2, hW3, grad_normSq_harmRe k₀ ω₀ α β t hA]
  have hΞ := carrierPhase_mul_star k₀ ω₀ α β x t
  generalize carrierPhase k₀ ω₀ α β x t = Ξ' at hΞ ⊢
  obtain ⟨hΞ_ne, hΞ_star⟩ := star_inv_of_unit hΞ
  apply Complex.ofReal_injective; push_cast [ofReal_harmRe]
  simp only [scriptTBar_40_apply, scriptTBar_42_apply, scriptTBar_44_apply, cdot2_apply,
    ofReal_normSq_eq, ofReal_re_eq, Complex.ofReal_pow, star_ofReal_c, star_add, star_mul,
    star_div₀, star_one, star_ofNat, star_pow, star_star, hΞ_star]
  field_simp; ring

/-- **Erratum `L1264–1316` (`eq:bmws`, `eq:bmts`) disproof**: omitting `α` in `(∇ + i k₀)`
(`shiftedGrad k₀ 1` instead of `shiftedGrad k₀ α`) fails to match `hosScriptW` and `hosScriptT`
when `α ≠ 1` (witness: `α = 2`, `k₀ = (1, 0)`, `A = B_s = i`, `x = 0`, `t = 0`). -/
theorem erratum_bmws_omitted_alpha_L1264 :
    let k₀ : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
    let A : Vec2 → ℂ := fun _ ↦ Complex.I
    let B_s : Vec2 → ℂ := fun _ ↦ Complex.I
    let ζ : Vec2 → ℝ := fun y ↦ harmRe (A y) (carrierPhase k₀ 1 2 0 y 0) 1
    let ψ : Vec2 → ℝ := fun y ↦ harmRe (B_s y) (carrierPhase k₀ 1 2 0 y 0) 1
    let Ξ := carrierPhase k₀ 1 2 0 0 0
    let dA_lit := shiftedGrad k₀ 1 A 0
    let dB_lit := shiftedGrad k₀ 1 B_s 0
    let gradPsiDotZeta := ∑ l : Fin 2,
      fderiv ℝ ψ 0 (EuclideanSpace.single l (1 : ℝ)) *
        fderiv ℝ ζ 0 (EuclideanSpace.single l (1 : ℝ))
    hosScriptW (fun _ ↦ 0) gradPsiDotZeta (‖fderiv ℝ ζ 0‖ ^ 2) 2 ≠
        harmRe (scriptWBar_20 0 dA_lit dB_lit) Ξ 0 +
          harmRe (scriptWBar_22 0 dA_lit dB_lit) Ξ 2 ∧
      hosScriptT (fun _ ↦ 0) (‖fderiv ℝ ψ 0‖ ^ 2) 0 2 ≠
        harmRe (scriptTBar_20 0 dB_lit) Ξ 0 +
          harmRe (scriptTBar_22 0 dB_lit) Ξ 2 := by
  intro k₀ A B_s ζ ψ Ξ dA_lit dB_lit gradPsiDotZeta
  have hA : DifferentiableAt ℝ A 0 := differentiableAt_const _
  have hB : DifferentiableAt ℝ B_s 0 := differentiableAt_const _
  have hW := hosScriptW_eq_harmRe_two k₀ 1 2 0 0 hA hB (fun _ ↦ 0) 0 0 (by simp)
  have hT := hosScriptT_eq_harmRe_two k₀ 1 2 0 0 hB (fun _ ↦ 0) 0 (by simp)
  dsimp only at hW hT
  have hΞ : Ξ = 1 := by simp [Ξ, carrierPhase_apply]
  have hdA : ∀ c : ℝ, shiftedGrad k₀ c (fun _ : Vec2 ↦ Complex.I) 0 =
      fun l ↦ if l = 0 then (-c : ℂ) else 0 := by
    intro c; ext l; fin_cases l
    · simp [shiftedGrad_apply, shiftedPartial_apply, partialVec2_apply, k₀]
      ring_nf; rw [Complex.I_sq]; norm_num
    · simp [shiftedGrad_apply, shiftedPartial_apply, partialVec2_apply, k₀]
  constructor
  · rw [hW]; dsimp only [ζ, ψ, Ξ, gradPsiDotZeta, dA_lit, dB_lit, A, B_s] at hΞ ⊢
    rw [hΞ, hdA 2, hdA 1]; norm_num [cdot2_apply, harmRe_apply]
  · rw [hT]; dsimp only [ψ, Ξ, dB_lit, B_s] at hΞ ⊢
    rw [hΞ, hdA 2, hdA 1]; norm_num [cnormSq2_apply, cdot2_apply, Complex.normSq_apply,
      harmRe_apply]

end
end

end Papers.arxiv_2303_09276
