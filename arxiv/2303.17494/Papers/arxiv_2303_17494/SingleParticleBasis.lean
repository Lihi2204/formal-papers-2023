module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v2), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2303_17494.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Single-Particle Ring and Wavelet Hilbert Bases on `[0, L]`

Formalizes the single-particle change-of-basis theory (§2.1–§2.2, §3.1–§3.2) of Etienne Granet,
*"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v2`, under standard Lean axioms:

1. **Single-particle ring and wavelet modes**: normalized antiperiodic plane waves `ringModeFun`,
   odd-`N` periodic plane waves `ringModeOddFun`, box-localized wavelets `waveletModeFun`, and the
   exact `L²((0, L], ℂ)` inner product `overlapKernel L (ringMomentum L m) w`.
2. **Orthonormality and completeness**: `ringHilbertBasis` and `waveletHilbertBasis` of
   `Lp ℂ 2 (volume.restrict (Set.Ioc 0 L))` via twisted and piecewise box Fourier completeness.
3. **Parseval identities and unitary equivalence**: row and column orthogonality of `overlapKernel`,
   norm-square summability to `1`, `freeGreen_zero`, and the linear isometry equivalence
   `overlapIsometryEquiv : WaveletSpace n ≃ₗᵢ[ℂ] RingSpace`.

## Source correspondence

In `main.tex` (`arXiv:2303.17494v2`):
* `\label{kbar}` (L222–L226): `ringModeFun`, `ringModeOddFun`, `ringHilbertBasis`.
* `\label{k}` (L249–L260): `waveletModeFun`, `waveletHilbertBasis`.
* Lemma 1 (`\label{overlap}`, L410) and L543 (`t = 0`), L551:
  `integral_conj_ringModeFun_mul_waveletModeFun`, `tsum_conj_overlapKernel_mul_wavelet`,
  `tsum_conj_overlapKernel_mul_ring`, `freeGreen_zero`, `overlapIsometryEquiv`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2303_17494

/-! ### 1. Single-Particle Ring and Wavelet Modes on `[0, L]` -/

/-- Normalized single-particle antiperiodic plane wave `(1 / √L) exp(i x λ_m)` on `[0, L]`. -/
def ringModeFun (L : ℝ) (m : ℤ) (x : ℝ) : ℂ :=
  ((1 / Real.sqrt L : ℝ) : ℂ) * Complex.exp (Complex.I * ((x * ringMomentum L m : ℝ) : ℂ))

theorem ringModeFun_def (L : ℝ) (m : ℤ) (x : ℝ) :
    ringModeFun L m x =
      ((1 / Real.sqrt L : ℝ) : ℂ) * Complex.exp (Complex.I * ((x * ringMomentum L m : ℝ) : ℂ)) :=
  by rfl

@[simp, grind =]
theorem ringModeFun_apply (L : ℝ) (m : ℤ) (x : ℝ) :
    ringModeFun L m x =
      ((1 / Real.sqrt L : ℝ) : ℂ) * Complex.exp (Complex.I * ((x * ringMomentum L m : ℝ) : ℂ)) :=
  by rfl

/-- Normalized periodic plane wave `(1 / √L) exp(i x ringMomentumOdd L m)` (`N` odd, L226). -/
def ringModeOddFun (L : ℝ) (m : ℤ) (x : ℝ) : ℂ :=
  ((1 / Real.sqrt L : ℝ) : ℂ) * Complex.exp (Complex.I * ((x * ringMomentumOdd L m : ℝ) : ℂ))

theorem ringModeOddFun_def (L : ℝ) (m : ℤ) (x : ℝ) :
    ringModeOddFun L m x =
      ((1 / Real.sqrt L : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((x * ringMomentumOdd L m : ℝ) : ℂ)) :=
  by rfl

@[simp, grind =]
theorem ringModeOddFun_apply (L : ℝ) (m : ℤ) (x : ℝ) :
    ringModeOddFun L m x =
      ((1 / Real.sqrt L : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((x * ringMomentumOdd L m : ℝ) : ℂ)) :=
  by rfl

/-- Normalized single-particle wavelet mode `(√n / √L) exp(i x α) 1_{boxIoo L b}(x)` on `[0, L]`. -/
def waveletModeFun (L : ℝ) {n : ℕ} (w : WaveletMode n) (x : ℝ) : ℂ := by
  classical
  exact if x ∈ boxIoo L w.box then
    ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((x * modeMomentum L w : ℝ) : ℂ))
  else 0

theorem waveletModeFun_of_mem (L : ℝ) {n : ℕ} (w : WaveletMode n) {x : ℝ}
    (hx : x ∈ boxIoo L w.box) :
    waveletModeFun L w x =
      ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((x * modeMomentum L w : ℝ) : ℂ)) := by
  unfold waveletModeFun; split_ifs; rfl

theorem waveletModeFun_of_not_mem (L : ℝ) {n : ℕ} (w : WaveletMode n) {x : ℝ}
    (hx : x ∉ boxIoo L w.box) :
    waveletModeFun L w x = 0 := by
  unfold waveletModeFun; split_ifs; rfl

lemma measurableSet_boxIoo (L : ℝ) {n : ℕ} (b : Fin n) : MeasurableSet (boxIoo L b) := by
  rw [boxIoo_def]; exact measurableSet_Ioo

private lemma conj_cexp_I_ofReal (r : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma box_endpoints_lt {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (b : Fin n) :
    (b.val : ℝ) * L / (n : ℝ) < ((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ) := by
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr hn); push_cast; nlinarith

private lemma boxIoo_subset_Ioc {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (b : Fin n) :
    boxIoo L b ⊆ Set.Ioc 0 L := fun x hx ↦ by
  rw [mem_boxIoo_iff] at hx
  have h1 : (((b.val + 1 : ℕ) : ℝ) * L) / (n : ℝ) ≤ L := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    have hb : ((b.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt b.isLt
    nlinarith
  exact ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.le.trans h1⟩

lemma box_lt_imp_coord_lt {L : ℝ} (hL : 0 < L) {n : ℕ} {b₁ b₂ : Fin n} (hb : b₁ < b₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ boxIoo L b₁) (hx₂ : x₂ ∈ boxIoo L b₂) : x₁ < x₂ := by
  rw [mem_boxIoo_iff] at hx₁ hx₂
  have hle : (((b₁.val + 1 : ℕ) : ℝ) * L) / (n : ℝ) ≤ (b₂.val : ℝ) * L / (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hb' : ((b₁.val + 1 : ℕ) : ℝ) ≤ (b₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hb
    nlinarith
  exact hx₁.2.trans_le (hle.trans hx₂.1.le)

lemma disjoint_boxIoo_of_ne {L : ℝ} (hL : 0 < L) {n : ℕ} {b₁ b₂ : Fin n}
    (hne : b₁ ≠ b₂) : Disjoint (boxIoo L b₁) (boxIoo L b₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_irrefl x (box_lt_imp_coord_lt hL h hx₁ hx₂)
  · exact lt_irrefl x (box_lt_imp_coord_lt hL h hx₂ hx₁)

private lemma setIntegral_boxIoo_indicator {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (b : Fin n) (g : ℝ → ℂ) :
    ∫ x in Set.Ioc 0 L, (boxIoo L b).indicator g x =
      ∫ x in ((b.val : ℝ) * L / (n : ℝ))..(((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ)), g x := by
  rw [MeasureTheory.setIntegral_indicator (measurableSet_boxIoo L b),
    Set.inter_eq_right.mpr (boxIoo_subset_Ioc hL hn b), boxIoo_def,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (box_endpoints_lt hL hn b).le]

private lemma exp_I_mul_modeMomentum_endpoint {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (w : WaveletMode n) (k : ℕ) :
    Complex.exp (Complex.I * (((k : ℝ) * L / (n : ℝ) * modeMomentum L w : ℝ) : ℂ)) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hexp : Complex.I * (((k : ℝ) * L / (n : ℝ) * modeMomentum L w : ℝ) : ℂ) =
      (((k : ℤ) * w.freq : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [modeMomentum_apply, boxMomentum_apply]; push_cast; field_simp [hL, hnR]
  rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I _

private lemma intervalIntegral_cexp_I_mul {a c ω : ℝ} (hω : ω ≠ 0) :
    ∫ x in a..c, Complex.exp (Complex.I * ((x * ω : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((c * ω : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((a * ω : ℝ) : ℂ))) / (Complex.I * (ω : ℂ)) := by
  let z : ℂ := Complex.I * (ω : ℂ)
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  let F : ℝ → ℂ := fun x ↦ Complex.exp (z * (x : ℂ)) / z
  have hderiv : ∀ x ∈ Set.uIcc a c, HasDerivAt F (Complex.exp (z * (x : ℂ))) x := fun x _ ↦
    (((Complex.hasDerivAt_exp _).comp x
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z)).div_const z).congr_deriv
      (mul_div_cancel_right₀ _ hz)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a c)
  have heq : (fun x : ℝ ↦ Complex.exp (Complex.I * ((x * ω : ℝ) : ℂ))) =
      fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) := by ext x; dsimp [z]; push_cast; ring_nf
  rw [heq, hint]; dsimp [F, z]; rw [← sub_div]; congr 1; congr 1 <;> · congr 1; push_cast; ring

/-- Single-particle `L²([0, L])` inner product between ring mode `m` and wavelet mode `w` equals
`overlapKernel L (ringMomentum L m) w`. -/
theorem integral_conj_ringModeFun_mul_waveletModeFun {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (m : ℤ) (w : WaveletMode n) :
    ∫ x in Set.Ioc 0 L, starRingEnd ℂ (ringModeFun L m x) * waveletModeFun L w x =
      overlapKernel L (ringMomentum L m) w := by
  set a : ℝ := (w.box.val : ℝ) * L / (n : ℝ)
  set c : ℝ := ((w.box.val + 1 : ℕ) : ℝ) * L / (n : ℝ)
  set lam : ℝ := ringMomentum L m
  set α : ℝ := modeMomentum L w
  have hLne : L ≠ 0 := hL.ne'
  have hnne : n ≠ 0 := hn.ne'
  have hpre : ((1 / Real.sqrt L : ℝ) : ℂ) * ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) =
      ((Real.sqrt n / L : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hL.le]
  let g : ℝ → ℂ := fun x ↦
    ((Real.sqrt n / L : ℝ) : ℂ) * Complex.exp (Complex.I * ((x * (α - lam) : ℝ) : ℂ))
  have hind : ∀ x : ℝ, starRingEnd ℂ (ringModeFun L m x) * waveletModeFun L w x =
      (boxIoo L w.box).indicator g x := fun x ↦ by
    by_cases hx : x ∈ boxIoo L w.box
    · rw [waveletModeFun_of_mem L w hx, Set.indicator_of_mem hx, ringModeFun_apply, map_mul,
        Complex.conj_ofReal, conj_cexp_I_ofReal, mul_mul_mul_comm, hpre, ← Complex.exp_add]
      dsimp [g]; congr 2; push_cast; ring
    · rw [waveletModeFun_of_not_mem L w hx, mul_zero, Set.indicator_of_notMem hx]
  simp_rw [hind]; rw [setIntegral_boxIoo_indicator hL hn w.box g]
  change ∫ x in a..c, ((Real.sqrt n / L : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((x * (α - lam) : ℝ) : ℂ)) = _
  have hlam_ne : lam ≠ α := by
    dsimp [lam, α]; rw [modeMomentum_apply]; exact ringMomentum_ne_boxMomentum hLne n m w.freq
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_cexp_I_mul (sub_ne_zero.mpr hlam_ne.symm)]
  have hc_exp : Complex.exp (Complex.I * ((c * (α - lam) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * L * ((boxIndex w : ℝ) / n) * lam) := by
    have hsplit : Complex.I * ((c * (α - lam) : ℝ) : ℂ) =
        Complex.I * ((c * α : ℝ) : ℂ) + (-Complex.I * L * ((boxIndex w : ℝ) / n) * lam) := by
      dsimp [c]; rw [boxIndex_apply]; push_cast; ring
    rw [hsplit, Complex.exp_add, exp_I_mul_modeMomentum_endpoint hLne hnne w (w.box.val + 1),
      one_mul]
  have ha_exp : Complex.exp (Complex.I * ((a * (α - lam) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * L * lam / n) *
        Complex.exp (-Complex.I * L * ((boxIndex w : ℝ) / n) * lam) := by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnne
    have hsplit : Complex.I * ((a * (α - lam) : ℝ) : ℂ) =
        Complex.I * ((a * α : ℝ) : ℂ) +
          (Complex.I * L * lam / n + (-Complex.I * L * ((boxIndex w : ℝ) / n) * lam)) := by
      dsimp [a]; rw [boxIndex_apply]; push_cast; field_simp [hnC]; ring
    rw [hsplit, Complex.exp_add, exp_I_mul_modeMomentum_endpoint hLne hnne w w.box.val,
      one_mul, Complex.exp_add]
  rw [hc_exp, ha_exp, overlapKernel_apply]
  change ((Real.sqrt n / L : ℝ) : ℂ) * _ =
    (Complex.I * Real.sqrt n / L) *
      ((1 - Complex.exp (Complex.I * L * lam / n)) / ((lam : ℂ) - (α : ℂ))) * _
  have h1 : (lam : ℂ) - (α : ℂ) ≠ 0 := sub_ne_zero.mpr (mod_cast hlam_ne)
  have h2 : (α : ℂ) - (lam : ℂ) ≠ 0 := sub_ne_zero.mpr (mod_cast hlam_ne.symm)
  rw [Complex.ofReal_div, Complex.ofReal_sub]
  field_simp [hLne, Complex.I_ne_zero, h1, h2]; rw [Complex.I_sq]; ring

/-- Orthonormality of the antiperiodic plane waves `ringModeFun L m` on `[0, L]`. -/
theorem integral_conj_ringModeFun_mul_ringModeFun {L : ℝ} (hL : 0 < L) (m₁ m₂ : ℤ) :
    ∫ x in Set.Ioc 0 L, starRingEnd ℂ (ringModeFun L m₁ x) * ringModeFun L m₂ x =
      if m₁ = m₂ then 1 else 0 := by
  have hLne : L ≠ 0 := hL.ne'
  have hpre : ((1 / Real.sqrt L : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ) = ((1 / L : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hL.le]
  have hpt : ∀ x : ℝ, starRingEnd ℂ (ringModeFun L m₁ x) * ringModeFun L m₂ x =
      ((1 / L : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((x * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℝ) / L) : ℝ) : ℂ)) := by
    intro x; rw [ringModeFun_apply, ringModeFun_apply, map_mul, Complex.conj_ofReal,
      conj_cexp_I_ofReal, mul_mul_mul_comm, hpre, ← Complex.exp_add, ringMomentum_apply,
      ringMomentum_apply]; congr 2; push_cast; field_simp [hLne]; ring
  simp_rw [hpt, ← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_const_mul]
  by_cases hm : m₁ = m₂
  · subst hm; simp [hLne]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    have hω : 2 * Real.pi * ((m₂ - m₁ : ℤ) : ℝ) / L ≠ 0 :=
      div_ne_zero
        (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hm)))) hLne
    rw [intervalIntegral_cexp_I_mul hω]
    have hexpL : Complex.exp
        (Complex.I * ((L * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℝ) / L) : ℝ) : ℂ)) = 1 := by
      have heq : Complex.I * ((L * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℝ) / L) : ℝ) : ℂ) =
          ((m₂ - m₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hLne]
      rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I _
    rw [hexpL]; simp

/-- Orthonormality of the periodic odd-`N` plane waves `ringModeOddFun L m` on `[0, L]`. -/
theorem integral_conj_ringModeOddFun_mul_ringModeOddFun {L : ℝ} (hL : 0 < L) (m₁ m₂ : ℤ) :
    ∫ x in Set.Ioc 0 L, starRingEnd ℂ (ringModeOddFun L m₁ x) * ringModeOddFun L m₂ x =
      if m₁ = m₂ then 1 else 0 := by
  have hLne : L ≠ 0 := hL.ne'
  have hpre : ((1 / Real.sqrt L : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ) = ((1 / L : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hL.le]
  have hpt : ∀ x : ℝ, starRingEnd ℂ (ringModeOddFun L m₁ x) * ringModeOddFun L m₂ x =
      ((1 / L : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((x * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℝ) / L) : ℝ) : ℂ)) := by
    intro x; rw [ringModeOddFun_apply, ringModeOddFun_apply, map_mul, Complex.conj_ofReal,
      conj_cexp_I_ofReal, mul_mul_mul_comm, hpre, ← Complex.exp_add, ringMomentumOdd_apply,
      ringMomentumOdd_apply]; congr 2; push_cast; field_simp [hLne]; ring
  simp_rw [hpt, ← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_const_mul]
  by_cases hm : m₁ = m₂
  · subst hm; simp [hLne]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    have hω : 2 * Real.pi * ((m₂ - m₁ : ℤ) : ℝ) / L ≠ 0 :=
      div_ne_zero
        (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hm)))) hLne
    rw [intervalIntegral_cexp_I_mul hω]
    have hexpL : Complex.exp
        (Complex.I * ((L * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℝ) / L) : ℝ) : ℂ)) = 1 := by
      have heq : Complex.I * ((L * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℝ) / L) : ℝ) : ℂ) =
          ((m₂ - m₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hLne]
      rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I _
    rw [hexpL]; simp

/-- Orthonormality of the box-localized wavelet modes `waveletModeFun L w` on `[0, L]`. -/
theorem integral_conj_waveletModeFun_mul_waveletModeFun {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (u w : WaveletMode n) :
    ∫ x in Set.Ioc 0 L, starRingEnd ℂ (waveletModeFun L u x) * waveletModeFun L w x =
      if u = w then 1 else 0 := by
  by_cases hbox : u.box = w.box
  · set b := u.box
    have hLne : L ≠ 0 := hL.ne'
    have hnne : n ≠ 0 := hn.ne'
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnne
    have hpre : ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) * ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) =
        (((n : ℝ) / L : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), Real.mul_self_sqrt hL.le]
    let g : ℝ → ℂ := fun x ↦ (((n : ℝ) / L : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((x * (modeMomentum L w - modeMomentum L u) : ℝ) : ℂ))
    have hind : ∀ x : ℝ, starRingEnd ℂ (waveletModeFun L u x) * waveletModeFun L w x =
        (boxIoo L b).indicator g x := fun x ↦ by
      by_cases hx : x ∈ boxIoo L b
      · rw [waveletModeFun_of_mem L u hx, waveletModeFun_of_mem L w (hbox ▸ hx),
          Set.indicator_of_mem hx, map_mul, Complex.conj_ofReal, conj_cexp_I_ofReal,
          mul_mul_mul_comm, hpre, ← Complex.exp_add]; dsimp [g]; congr 2; push_cast; ring
      · rw [waveletModeFun_of_not_mem L u hx, map_zero, zero_mul, Set.indicator_of_notMem hx]
    simp_rw [hind]; rw [setIntegral_boxIoo_indicator hL hn b g]; dsimp only [g]
    rw [intervalIntegral.integral_const_mul]
    by_cases hfreq : u.freq = w.freq
    · have huw : u = w := WaveletMode.ext hbox hfreq
      subst huw
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnne
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLne
      simp only [sub_self, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
        intervalIntegral.integral_const, real_smul, mul_one, ↓reduceIte]
      push_cast; field_simp [hLC, hnC]; ring
    · have huw : u ≠ w := fun h ↦ hfreq (congrArg WaveletMode.freq h)
      rw [ite_eq_right_iff.mpr fun h ↦ (huw h).elim]
      have hω : modeMomentum L w - modeMomentum L u ≠ 0 := sub_ne_zero.mpr fun h ↦
        hfreq (boxMomentum_injective hLne hnne (by simpa [modeMomentum_apply] using h.symm))
      rw [intervalIntegral_cexp_I_mul hω]
      have hend : ∀ k : ℕ, Complex.exp (Complex.I *
          (((k : ℝ) * L / (n : ℝ) * (modeMomentum L w - modeMomentum L u) : ℝ) : ℂ)) = 1 := by
        intro k
        have heq : Complex.I * (((k : ℝ) * L / (n : ℝ) *
            (modeMomentum L w - modeMomentum L u) : ℝ) : ℂ) =
            (((k : ℤ) * (w.freq - u.freq) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [modeMomentum_apply, modeMomentum_apply, boxMomentum_apply, boxMomentum_apply]
          push_cast; field_simp [hLne, hnR]
        rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I _
      rw [hend (b.val + 1), hend b.val, sub_self, zero_div, mul_zero]
  · have huw : u ≠ w := fun h ↦ hbox (congrArg WaveletMode.box h)
    rw [ite_eq_right_iff.mpr fun h ↦ (huw h).elim]
    have hdisj := disjoint_boxIoo_of_ne hL hbox
    have hzero : ∀ x : ℝ, starRingEnd ℂ (waveletModeFun L u x) * waveletModeFun L w x = 0 := by
      intro x; by_cases hx : x ∈ boxIoo L u.box
      · rw [waveletModeFun_of_not_mem L w (Set.disjoint_left.mp hdisj hx), mul_zero]
      · rw [waveletModeFun_of_not_mem L u hx, map_zero, zero_mul]
    simp [hzero]

/-! ### 2. `HilbertBasis` Completeness and Unitary Change of Basis -/

lemma memLp_ringModeFun (L : ℝ) (m : ℤ) :
    MemLp (ringModeFun L m) 2 (volume.restrict (Set.Ioc 0 L)) := by
  have hcont : Continuous (ringModeFun L m) := by unfold ringModeFun; fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable ‖((1 / Real.sqrt L : ℝ) : ℂ)‖
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [ringModeFun_apply, norm_mul,
    show Complex.I * ((x * ringMomentum L m : ℝ) : ℂ) =
      ((x * ringMomentum L m : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma memLp_waveletModeFun (L : ℝ) {n : ℕ} (w : WaveletMode n) :
    MemLp (waveletModeFun L w) 2 (volume.restrict (Set.Ioc 0 L)) := by
  let g : ℝ → ℂ := fun x ↦ ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((x * modeMomentum L w : ℝ) : ℂ))
  have hg : Continuous g := by fun_prop
  have heq : waveletModeFun L w = (boxIoo L w.box).indicator g := by
    ext x; by_cases hx : x ∈ boxIoo L w.box
    · rw [waveletModeFun_of_mem L w hx, Set.indicator_of_mem hx]
    · rw [waveletModeFun_of_not_mem L w hx, Set.indicator_of_notMem hx]
  rw [heq]
  refine MemLp.of_bound (hg.aestronglyMeasurable.indicator (measurableSet_boxIoo L w.box))
    ‖((Real.sqrt n / Real.sqrt L : ℝ) : ℂ)‖ (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ boxIoo L w.box
  · rw [Set.indicator_of_mem hx]; dsimp [g]; rw [norm_mul,
      show Complex.I * ((x * modeMomentum L w : ℝ) : ℂ) =
        ((x * modeMomentum L w : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _

/-- Antiperiodic plane wave `ringModeFun L m` embedded in `L²((0, L], ℂ)`. -/
def ringModeLp (L : ℝ) (m : ℤ) : Lp ℂ 2 (volume.restrict (Set.Ioc 0 L)) :=
  (memLp_ringModeFun L m).toLp (ringModeFun L m)

/-- Wavelet mode `waveletModeFun L w` embedded in `L²((0, L], ℂ)`. -/
def waveletModeLp (L : ℝ) {n : ℕ} (w : WaveletMode n) :
    Lp ℂ 2 (volume.restrict (Set.Ioc 0 L)) :=
  (memLp_waveletModeFun L w).toLp (waveletModeFun L w)

private lemma coeFn_ringModeLp (L : ℝ) (m : ℤ) :
    (ringModeLp L m : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioc 0 L)] ringModeFun L m :=
  (memLp_ringModeFun L m).coeFn_toLp

private lemma coeFn_waveletModeLp (L : ℝ) {n : ℕ} (w : WaveletMode n) :
    (waveletModeLp L w : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioc 0 L)] waveletModeFun L w :=
  (memLp_waveletModeFun L w).coeFn_toLp

private lemma inner_ringModeLp_waveletModeLp {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (m : ℤ) (w : WaveletMode n) :
    ⟪ringModeLp L m, waveletModeLp L w⟫_ℂ = overlapKernel L (ringMomentum L m) w := by
  rw [MeasureTheory.L2.inner_def, ← integral_conj_ringModeFun_mul_waveletModeFun hL hn m w]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ringModeLp L m, coeFn_waveletModeLp L w] with x hxm hxw
  rw [RCLike.inner_apply', hxm, hxw]

private lemma orthonormal_ringModeLp {L : ℝ} (hL : 0 < L) : Orthonormal ℂ (ringModeLp L) := by
  rw [orthonormal_iff_ite]; intro m₁ m₂
  rw [MeasureTheory.L2.inner_def, ← integral_conj_ringModeFun_mul_ringModeFun hL m₁ m₂]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ringModeLp L m₁, coeFn_ringModeLp L m₂] with x hx₁ hx₂
  rw [RCLike.inner_apply', hx₁, hx₂]

private lemma orthonormal_waveletModeLp {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    Orthonormal ℂ (waveletModeLp L (n := n)) := by
  rw [orthonormal_iff_ite]; intro u w
  rw [MeasureTheory.L2.inner_def, ← integral_conj_waveletModeFun_mul_waveletModeFun hL hn u w]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_waveletModeLp L u, coeFn_waveletModeLp L w] with x hxu hxw
  rw [RCLike.inner_apply', hxu, hxw]

private lemma norm_sq_eq_setIntegral_norm_sq {s : Set ℝ} (f : Lp ℂ 2 (volume.restrict s)) :
    ‖f‖ ^ 2 = ∫ x in s, ‖f x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner f f)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (norm_sq_eq_re_inner (f x)).symm)

private lemma iUnion_boxIoc_aux {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    ∀ k : ℕ,
      (⋃ j : Fin k, Set.Ioc ((j.val : ℝ) * L / (n : ℝ)) (((j.val + 1 : ℕ) : ℝ) * L / (n : ℝ))) =
        Set.Ioc 0 ((k : ℝ) * L / (n : ℝ))
  | 0 => by simp
  | k + 1 => by
      have h0 : 0 ≤ (k : ℝ) * L / (n : ℝ) := by positivity
      have h1 : (k : ℝ) * L / (n : ℝ) ≤ (((k + 1 : ℕ) : ℝ) * L) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n); push_cast; nlinarith
      rw [← Set.Ioc_union_Ioc_eq_Ioc h0 h1, ← iUnion_boxIoc_aux hL hn k]
      ext x; simp only [Set.mem_union, Set.mem_iUnion]; constructor
      · rintro ⟨j, hj⟩
        by_cases hjk : j.val < k
        · exact Or.inl ⟨⟨j.val, hjk⟩, hj⟩
        · exact Or.inr ((show j.val = k by omega) ▸ hj)
      · rintro (⟨i, hi⟩ | hk)
        · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
        · exact ⟨⟨k, Nat.lt_succ_self k⟩, hk⟩

private lemma iUnion_boxIoc_eq_Ioc {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    (⋃ b : Fin n, Set.Ioc ((b.val : ℝ) * L / (n : ℝ)) (((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ))) =
      Set.Ioc 0 L := by
  rw [iUnion_boxIoc_aux hL hn n, mul_div_cancel_left₀ L (Nat.cast_ne_zero.mpr hn.ne')]

private lemma ringModeLp_orthogonal_eq_bot {L : ℝ} (hL : 0 < L) :
    (Submodule.span ℂ (Set.range (ringModeLp L)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have horth : ∀ m : ℤ, ⟪ringModeLp L m, f⟫_ℂ = 0 := fun m ↦
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨m, rfl⟩)
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * Real.pi * (x : ℂ) / L) * f x
  have htwist : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * Real.pi * (x : ℂ) / L) :=
    by fun_prop
  have hnorm_g : ∀ x : ℝ, ‖g x‖ = ‖f x‖ := fun x ↦ by
    dsimp [g]; rw [norm_mul, show -Complex.I * (Real.pi : ℂ) * (x : ℂ) / (L : ℂ) =
      ((-Real.pi * x / L : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hg_mem : MemLp g 2 (volume.restrict (Set.Ioc 0 L)) :=
    (Lp.memLp f).of_le_mul (htwist.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun x ↦ by rw [hnorm_g, one_mul])
  have hpre : ((1 / L : ℝ) : ℂ) = ((1 / Real.sqrt L : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hL.le]
  have hfc : ∀ m : ℤ,
      fourierCoeffOn hL g m = ((1 / Real.sqrt L : ℝ) : ℂ) * ⟪ringModeLp L m, f⟫_ℂ := fun m ↦ by
    rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hL.le,
      real_smul, ← integral_const_mul, MeasureTheory.L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ringModeLp L m] with x hxm
    rw [smul_eq_mul, fourier_coe_apply, RCLike.inner_apply', hxm, ringModeFun_apply,
      map_mul, Complex.conj_ofReal, conj_cexp_I_ofReal, hpre]; dsimp [g]
    have hexp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (L : ℂ)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (x : ℂ) / (L : ℂ)) =
        Complex.exp (-Complex.I * ((x * ringMomentum L m : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ringMomentum_apply]; congr 1; push_cast; field_simp [hL.ne']; ring
    linear_combination ((1 / Real.sqrt L : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ) * f x * hexp
  have hparseval := tsum_sq_fourierCoeffOn hL hg_mem
  simp only [hfc, horth, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, tsum_zero, sub_zero, smul_eq_mul,
    intervalIntegral.integral_of_le hL.le, hnorm_g] at hparseval
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((norm_sq_eq_setIntegral_norm_sq f).trans
    ((mul_eq_zero.mp hparseval.symm).resolve_left (inv_ne_zero hL.ne'))))

private lemma waveletModeLp_orthogonal_eq_bot {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    (Submodule.span ℂ (Set.range (waveletModeLp L (n := n))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have horth : ∀ w : WaveletMode n, ⟪waveletModeLp L w, f⟫_ℂ = 0 := fun w ↦
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨w, rfl⟩)
  have hpre : ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) *
      ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) = (((n : ℝ) / L : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), Real.mul_self_sqrt hL.le]
  have hbox_zero : ∀ b : Fin n,
      ∫ x in Set.Ioc ((b.val : ℝ) * L / (n : ℝ)) (((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ)),
        ‖f x‖ ^ 2 = 0 := fun b ↦ by
    set a : ℝ := (b.val : ℝ) * L / (n : ℝ)
    set c : ℝ := ((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ)
    have hac : a < c := box_endpoints_lt hL hn b
    have hca : c - a = L / (n : ℝ) := by dsimp [a, c]; push_cast; ring
    have hsub_Ioc : Set.Ioc a c ⊆ Set.Ioc 0 L := fun x hx ↦ by
      rw [← iUnion_boxIoc_eq_Ioc hL hn]; exact Set.mem_iUnion.mpr ⟨b, hx⟩
    have hf_box : MemLp f 2 (volume.restrict (Set.Ioc a c)) :=
      (Lp.memLp f).mono_measure (Measure.restrict_mono hsub_Ioc le_rfl)
    have hfc : ∀ m : ℤ, fourierCoeffOn hac f m =
        ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) * ⟪waveletModeLp L ⟨b, m⟩, f⟫_ℂ := fun m ↦ by
      rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hac.le, hca, one_div_div,
        real_smul, ← integral_const_mul, MeasureTheory.L2.inner_def, ← integral_const_mul]
      let hfun : ℝ → ℂ := fun x ↦ (((n : ℝ) / L : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((x * modeMomentum L ⟨b, m⟩ : ℝ) : ℂ)) * f x)
      have hae : (fun x ↦ ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) *
          ⟪waveletModeLp L ⟨b, m⟩ x, f x⟫_ℂ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
          (boxIoo L b).indicator hfun := by
        filter_upwards [coeFn_waveletModeLp L ⟨b, m⟩] with x hxw
        rw [RCLike.inner_apply', hxw]
        by_cases hx : x ∈ boxIoo L b
        · rw [waveletModeFun_of_mem L ⟨b, m⟩ hx, Set.indicator_of_mem hx, map_mul,
            Complex.conj_ofReal, conj_cexp_I_ofReal]; dsimp [hfun]; rw [← hpre]; ring
        · rw [waveletModeFun_of_not_mem L ⟨b, m⟩ hx, map_zero, zero_mul, mul_zero,
            Set.indicator_of_notMem hx]
      rw [integral_congr_ae hae, setIntegral_boxIoo_indicator hL hn b hfun,
        intervalIntegral.integral_of_le hac.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [smul_eq_mul, fourier_coe_apply]; dsimp [hfun]; congr 2
      rw [modeMomentum_apply, boxMomentum_apply]; congr 1
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      push_cast; field_simp [hL.ne', hnC]
    have hparseval := tsum_sq_fourierCoeffOn hac hf_box
    simp only [hfc, horth, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, tsum_zero, smul_eq_mul, intervalIntegral.integral_of_le hac.le] at hparseval
    exact (mul_eq_zero.mp hparseval.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hac.ne'))
  let φ : ℝ → ℝ := fun x ↦ ‖f x‖ ^ 2
  let B : Fin n → Set ℝ := fun b ↦
    Set.Ioc ((b.val : ℝ) * L / (n : ℝ)) (((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ))
  have hpwd : Pairwise fun b₁ b₂ : Fin n ↦ Disjoint (B b₁) (B b₂) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with h | h
    · have hle : (((b₁.val + 1 : ℕ) : ℝ) * L) / (n : ℝ) ≤ (b₂.val : ℝ) * L / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        have hb' : ((b₁.val + 1 : ℕ) : ℝ) ≤ (b₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith
      linarith [hx₁.2, hx₂.1]
    · have hle : (((b₂.val + 1 : ℕ) : ℝ) * L) / (n : ℝ) ≤ (b₁.val : ℝ) * L / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        have hb' : ((b₂.val + 1 : ℕ) : ℝ) ≤ (b₁.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith
      linarith [hx₂.2, hx₁.1]
  have hf_int : IntegrableOn φ (Set.Ioc 0 L) volume := (Lp.memLp f).norm.integrable_sq
  have hint_total : ∫ x in Set.Ioc 0 L, φ x = 0 := by
    have hU : (⋃ b : Fin n, B b) = Set.Ioc 0 L := iUnion_boxIoc_eq_Ioc hL hn
    rw [← hU] at hf_int ⊢
    rw [MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hpwd
      (fun b ↦ hf_int.mono_set (Set.subset_iUnion B b))]
    exact Finset.sum_eq_zero fun b _ ↦ hbox_zero b
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((norm_sq_eq_setIntegral_norm_sq f).trans hint_total))

/-- Complete orthonormal `HilbertBasis` of `L²((0, L], ℂ)` formed by the antiperiodic ring modes. -/
def ringHilbertBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioc 0 L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_ringModeLp hL) (ringModeLp_orthogonal_eq_bot hL)

@[simp]
theorem coe_ringHilbertBasis {L : ℝ} (hL : 0 < L) :
    ⇑(ringHilbertBasis hL) = ringModeLp L :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Complete orthonormal `HilbertBasis` of `L²((0, L], ℂ)` formed by the box-localized wavelets. -/
def waveletHilbertBasis {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    HilbertBasis (WaveletMode n) ℂ (Lp ℂ 2 (volume.restrict (Set.Ioc 0 L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_waveletModeLp hL hn)
    (waveletModeLp_orthogonal_eq_bot hL hn)

@[simp]
theorem coe_waveletHilbertBasis {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    ⇑(waveletHilbertBasis hL hn) = waveletModeLp L (n := n) :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- `L²((0, L], ℂ)` inner product between `ringHilbertBasis` and `waveletHilbertBasis`. -/
theorem inner_ringHilbertBasis_waveletHilbertBasis {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (m : ℤ) (w : WaveletMode n) :
    ⟪ringHilbertBasis hL m, waveletHilbertBasis hL hn w⟫_ℂ =
      overlapKernel L (ringMomentum L m) w := by
  rw [coe_ringHilbertBasis, coe_waveletHilbertBasis]; exact inner_ringModeLp_waveletModeLp hL hn m w

/-- **Row orthogonality (`HasSum`)**: summing `conj(φ(λ_{m₁}, γ)) φ(λ_{m₂}, γ)` over `γ ∈ K_⊗`. -/
theorem hasSum_conj_overlapKernel_mul_wavelet {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (m₁ m₂ : ℤ) :
    HasSum (fun γ : WaveletMode n ↦
      starRingEnd ℂ (overlapKernel L (ringMomentum L m₁) γ) *
        overlapKernel L (ringMomentum L m₂) γ) (if m₁ = m₂ then 1 else 0) := by
  have hsum := (waveletHilbertBasis hL hn).hasSum_inner_mul_inner
    (ringHilbertBasis hL m₂) (ringHilbertBasis hL m₁)
  have hortho : ⟪ringHilbertBasis hL m₂, ringHilbertBasis hL m₁⟫_ℂ = if m₁ = m₂ then 1 else 0 := by
    rw [orthonormal_iff_ite.mp (ringHilbertBasis hL).orthonormal m₂ m₁]
    by_cases h : m₁ = m₂ <;> simp [h, eq_comm]
  rw [hortho] at hsum
  refine hsum.congr_fun fun γ ↦ ?_
  rw [inner_ringHilbertBasis_waveletHilbertBasis hL hn m₂ γ, ← inner_conj_symm,
    inner_ringHilbertBasis_waveletHilbertBasis hL hn m₁ γ, mul_comm]

/-- Summability of the wavelet-mode row inner product of `overlapKernel`. -/
theorem summable_conj_overlapKernel_mul_wavelet {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (m₁ m₂ : ℤ) :
    Summable fun γ : WaveletMode n ↦
      starRingEnd ℂ (overlapKernel L (ringMomentum L m₁) γ) *
        overlapKernel L (ringMomentum L m₂) γ :=
  (hasSum_conj_overlapKernel_mul_wavelet hL hn m₁ m₂).summable

/-- **Row orthogonality**: `∑' γ : WaveletMode n, conj(φ(λ_{m₁}, γ)) φ(λ_{m₂}, γ) = δ_{m₁, m₂}`. -/
theorem tsum_conj_overlapKernel_mul_wavelet {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (m₁ m₂ : ℤ) :
    (∑' γ : WaveletMode n,
      starRingEnd ℂ (overlapKernel L (ringMomentum L m₁) γ) *
        overlapKernel L (ringMomentum L m₂) γ) = if m₁ = m₂ then 1 else 0 :=
  (hasSum_conj_overlapKernel_mul_wavelet hL hn m₁ m₂).tsum_eq

/-- **Column orthogonality (`HasSum`)**: summing `conj(φ(λ_m, u)) φ(λ_m, w)` over `m ∈ ℤ`. -/
theorem hasSum_conj_overlapKernel_mul_ring {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (u w : WaveletMode n) :
    HasSum (fun m : ℤ ↦
      starRingEnd ℂ (overlapKernel L (ringMomentum L m) u) *
        overlapKernel L (ringMomentum L m) w) (if u = w then 1 else 0) := by
  have hsum := (ringHilbertBasis hL).hasSum_inner_mul_inner
    (waveletHilbertBasis hL hn u) (waveletHilbertBasis hL hn w)
  rw [orthonormal_iff_ite.mp (waveletHilbertBasis hL hn).orthonormal u w] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [← inner_conj_symm, inner_ringHilbertBasis_waveletHilbertBasis hL hn m u,
    inner_ringHilbertBasis_waveletHilbertBasis hL hn m w]

/-- Summability of the ring-momentum column inner product of `overlapKernel`. -/
theorem summable_conj_overlapKernel_mul_ring {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (u w : WaveletMode n) :
    Summable fun m : ℤ ↦
      starRingEnd ℂ (overlapKernel L (ringMomentum L m) u) *
        overlapKernel L (ringMomentum L m) w :=
  (hasSum_conj_overlapKernel_mul_ring hL hn u w).summable

/-- **Column orthogonality**: `∑' m : ℤ, conj(φ(λ_m, u)) φ(λ_m, w) = δ_{u, w}`. -/
theorem tsum_conj_overlapKernel_mul_ring {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (u w : WaveletMode n) :
    (∑' m : ℤ,
      starRingEnd ℂ (overlapKernel L (ringMomentum L m) u) *
        overlapKernel L (ringMomentum L m) w) = if u = w then 1 else 0 :=
  (hasSum_conj_overlapKernel_mul_ring hL hn u w).tsum_eq

/-- Parseval identity (`HasSum`) for `overlapKernel` summed over ring momenta `m : ℤ`. -/
theorem hasSum_norm_overlapKernel_sq_ring {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (w : WaveletMode n) :
    HasSum (fun m : ℤ ↦ ‖overlapKernel L (ringMomentum L m) w‖ ^ 2) 1 := by
  have h := (hasSum_conj_overlapKernel_mul_ring hL hn w w).mapL Complex.reCLM
  simp only [↓reduceIte, Complex.reCLM_apply, Complex.one_re] at h
  exact h.congr_fun fun m ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Summability of `‖overlapKernel L (ringMomentum L m) w‖ ^ 2` over `m : ℤ`. -/
theorem summable_norm_overlapKernel_sq_ring {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (w : WaveletMode n) :
    Summable fun m : ℤ ↦ ‖overlapKernel L (ringMomentum L m) w‖ ^ 2 :=
  (hasSum_norm_overlapKernel_sq_ring hL hn w).summable

/-- Parseval identity `∑' m : ℤ, ‖overlapKernel L (ringMomentum L m) w‖ ^ 2 = 1`. -/
theorem tsum_norm_overlapKernel_sq_ring {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (w : WaveletMode n) :
    (∑' m : ℤ, ‖overlapKernel L (ringMomentum L m) w‖ ^ 2) = 1 :=
  (hasSum_norm_overlapKernel_sq_ring hL hn w).tsum_eq

/-- Parseval identity (`HasSum`) for `overlapKernel` of a fixed ring mode summed over `K_⊗`. -/
theorem hasSum_norm_overlapKernel_sq_wavelet {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (m : ℤ) :
    HasSum (fun w : WaveletMode n ↦ ‖overlapKernel L (ringMomentum L m) w‖ ^ 2) 1 := by
  have h := (hasSum_conj_overlapKernel_mul_wavelet hL hn m m).mapL Complex.reCLM
  simp only [↓reduceIte, Complex.reCLM_apply, Complex.one_re] at h
  exact h.congr_fun fun w ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Summability of `‖overlapKernel L (ringMomentum L m) w‖ ^ 2` over `w : WaveletMode n`. -/
theorem summable_norm_overlapKernel_sq_wavelet {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (m : ℤ) :
    Summable fun w : WaveletMode n ↦ ‖overlapKernel L (ringMomentum L m) w‖ ^ 2 :=
  (hasSum_norm_overlapKernel_sq_wavelet hL hn m).summable

/-- Parseval identity `∑' w : WaveletMode n, ‖overlapKernel L (ringMomentum L m) w‖ ^ 2 = 1`. -/
theorem tsum_norm_overlapKernel_sq_wavelet {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (m : ℤ) :
    (∑' w : WaveletMode n, ‖overlapKernel L (ringMomentum L m) w‖ ^ 2) = 1 :=
  (hasSum_norm_overlapKernel_sq_wavelet hL hn m).tsum_eq

/-- At `t = 0`, `freeGreen L 0 u w` reduces to the Kronecker delta `δ_{u, w}`. -/
@[simp]
theorem freeGreen_zero {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (u w : WaveletMode n) :
    freeGreen L 0 u w = if u = w then 1 else 0 := by
  rw [freeGreen_def]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  exact tsum_conj_overlapKernel_mul_ring hL hn u w

/-- Unitary Hilbert-space equivalence `WaveletSpace n ≃ₗᵢ[ℂ] RingSpace` induced by the change of
basis between box-localized wavelets and ring plane waves on `L²((0, L], ℂ)`. -/
def overlapIsometryEquiv {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    WaveletSpace n ≃ₗᵢ[ℂ] RingSpace :=
  (waveletHilbertBasis hL hn).repr.symm.trans (ringHilbertBasis hL).repr

theorem overlapIsometryEquiv_def {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    overlapIsometryEquiv hL hn =
      (waveletHilbertBasis hL hn).repr.symm.trans (ringHilbertBasis hL).repr := by rfl

/-- Summability of the wavelet-to-ring coordinate series `∑' w, φ(λ_m, w) ψ_w`. -/
theorem summable_overlapKernel_mul_waveletSpace {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (ψ : WaveletSpace n) (m : ℤ) :
    Summable fun w : WaveletMode n ↦ overlapKernel L (ringMomentum L m) w * ψ w := by
  refine (((waveletHilbertBasis hL hn).hasSum_repr_symm ψ).mapL
    (innerSL ℂ (ringHilbertBasis hL m))).summable.congr fun w ↦ ?_
  rw [innerSL_apply_apply, inner_smul_right, inner_ringHilbertBasis_waveletHilbertBasis, mul_comm]

/-- Summability of the ring-to-wavelet coordinate series `∑' m, conj(φ(λ_m, w)) c_m`. -/
theorem summable_conj_overlapKernel_mul_ringSpace {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (c : RingSpace) (w : WaveletMode n) :
    Summable fun m : ℤ ↦ starRingEnd ℂ (overlapKernel L (ringMomentum L m) w) * c m := by
  refine (((ringHilbertBasis hL).hasSum_repr_symm c).mapL
    (innerSL ℂ (waveletHilbertBasis hL hn w))).summable.congr fun m ↦ ?_
  rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm,
    inner_ringHilbertBasis_waveletHilbertBasis, mul_comm]

@[simp, grind =]
theorem overlapIsometryEquiv_apply {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (ψ : WaveletSpace n) (m : ℤ) :
    overlapIsometryEquiv hL hn ψ m =
      ∑' w : WaveletMode n, overlapKernel L (ringMomentum L m) w * ψ w := by
  rw [overlapIsometryEquiv_def, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_apply_apply]
  have h := ((waveletHilbertBasis hL hn).hasSum_repr_symm ψ).mapL
    (innerSL ℂ (ringHilbertBasis hL m))
  rw [innerSL_apply_apply] at h
  refine h.tsum_eq.symm.trans (tsum_congr fun w ↦ ?_)
  rw [innerSL_apply_apply, inner_smul_right, inner_ringHilbertBasis_waveletHilbertBasis, mul_comm]

@[simp, grind =]
theorem overlapIsometryEquiv_symm_apply {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (c : RingSpace) (w : WaveletMode n) :
    (overlapIsometryEquiv hL hn).symm c w =
      ∑' m : ℤ, starRingEnd ℂ (overlapKernel L (ringMomentum L m) w) * c m := by
  rw [overlapIsometryEquiv_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, HilbertBasis.repr_apply_apply]
  have h := ((ringHilbertBasis hL).hasSum_repr_symm c).mapL
    (innerSL ℂ (waveletHilbertBasis hL hn w))
  rw [innerSL_apply_apply] at h
  refine h.tsum_eq.symm.trans (tsum_congr fun m ↦ ?_)
  rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm,
    inner_ringHilbertBasis_waveletHilbertBasis, mul_comm]

end Papers.arxiv_2303_17494

end
