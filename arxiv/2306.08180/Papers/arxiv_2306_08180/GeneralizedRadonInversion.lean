module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08180.GeneralizedRadonReduction

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Generalized Radon Transform Inversion and Figure 3 Examples

This module formalizes the main results of Section 4.2 of `arXiv:2306.08180v1`: Theorem 4.5,
Remark 4.6 on compact-support localization, all eight curve and surface
examples of Figure 3 (`\label{fig_surfaces}`, `(A)`–`(H)`), and the counterexample
`fig3G_boundary_counterexample` for Figure 3(G).

## Main declarations

* Main uniqueness & localization theorems: `generalizedRadon_injective_ae`,
  `generalizedRadon_injective` (Theorem 4.5), `generalizedRadon_cube_vanish`,
  `generalizedRadon_compact_support` (Remark 4.6).
* Figure 3 examples & boundary erratum: `fig3A_circ2D_injective`, `fig3B_tear12D_injective`,
  `fig3C_elliptic2D_injective`, `fig3D_cos2D_injective`, `fig3E_spin3D_injective`,
  `fig3F_tear3D_injective`, `fig3G_spheroid_injective`, `fig3H_cos3D_injective`,
  `fig3G_boundary_counterexample`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`, Section 4.2):
  - `\label{gen_thm}` (Theorem 4.5): `generalizedRadon_injective_ae`,
    `generalizedRadon_injective`.
  - Remark 4.6: `generalizedRadon_cube_vanish`, `generalizedRadon_compact_support`.
  - `\label{fig_surfaces}` (Figure 3 `(A)`–`(H)`): `fig3A_circ2D_injective` through
    `fig3H_cos3D_injective`.

## Formalization Notes

* In `arXiv:2306.08180v1`, the caption of Figure 3 states $a \ge c$
  with $c = 0.5$ for Figure 3(G), whereas `paper_5.tex` L977 requires $c < a < b$; when $a = c$
  one has $\nu(c, c) = 0$ (`fig3G_boundary_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Main Theorem 4.5 and Remark 4.6 -/

/-- **Theorem 4.5 (`\label{gen_thm}`, a.e. injectivity)**: for `2 ≤ n`, `0 ≤ a < b`, `1 ≤ q`,
`HasSmoothOnVolterra a b ν` with `ν (p, p) ≠ 0` on `[a, b]`, and `r (p, ω) = (p - ω)^(q/2) ν(p, ω)`,
if `f₁, f₂ ∈ L^2_c({a ≤ x_n ≤ b})` have equal `\mathcal{R} f_i (p, y)` for a.e. `p ∈ [a, b]` and
a.e. `y ∈ ℝ^{n-1}`, then `f₁ = f₂` a.e. on `ℝ^n`. -/
theorem generalizedRadon_injective_ae {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a b : ℝ}
    (_ha : 0 ≤ a) (hab : a < b) {ν : ℝ × ℝ → ℝ} (hν : HasSmoothOnVolterra a b ν)
    (hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ᵐ p ∂(volume.restrict (Icc a b)), ∀ᵐ y : EuclideanSpace ℝ (Fin (n - 1)),
      generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f₁ p y =
        generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  let r : ℝ × ℝ → ℝ := fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x
  let m : ℕ := generalizedRadonOrder n q
  let β : ℝ := generalizedRadonBeta n q
  have hβ0 : 0 ≤ β := generalizedRadonBeta_nonneg n q
  have hβ1 : β < 1 := generalizedRadonBeta_lt_one n q
  have hmβ : (m : ℝ) - β = generalizedRadonAlpha n q :=
    (generalizedRadonAlpha_eq_order_sub_beta hn).symm
  have hslice : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)),
      (∀ᵐ ω ∂(volume.restrict (Icc a b)),
        (partialFourierSlice (by omega) (f₁ - f₂) ξ ω).re = 0) ∧
      (∀ᵐ ω ∂(volume.restrict (Icc a b)),
        (partialFourierSlice (by omega) (f₁ - f₂) ξ ω).im = 0) := by
    intro ξ
    have hf_eq : ∀ᵐ p ∂(volume.restrict (Icc a b)),
        (∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (generalizedRadon hn a r f₁ p y : ℂ)) =
        ∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (generalizedRadon hn a r f₂ p y : ℂ) :=
      heq.mono fun p hp ↦ integral_congr_ae (hp.mono fun y hy ↦ by dsimp only; rw [hy])
    obtain ⟨h1r, h1i⟩ := partialFourier_generalizedRadon_eq hn hq hab hν hdiag hf₁ ξ
    obtain ⟨h2r, h2i⟩ := partialFourier_generalizedRadon_eq hn hq hab hν hdiag hf₂ ξ
    have hK := hasSmoothVolterraDerivs_generalizedRadonKernel n q hν hdiag m ξ
    have hKd : ∀ p ∈ Icc a b, generalizedRadonKernel n q ν ξ (p, p) ≠ 0 :=
      fun p hp ↦ generalizedRadonKernel_diag_ne_zero hn hq hdiag ξ hp
    have hre_im : (fun ω ↦ (partialFourierSlice (by omega) f₁ ξ ω).re) =ᵐ[volume.restrict (Icc a b)]
          (fun ω ↦ (partialFourierSlice (by omega) f₂ ξ ω).re) ∧
        (fun ω ↦ (partialFourierSlice (by omega) f₁ ξ ω).im) =ᵐ[volume.restrict (Icc a b)]
          (fun ω ↦ (partialFourierSlice (by omega) f₂ ξ ω).im) :=
      ⟨generalizedAbel_injective_ae_of_smooth (Or.inl rfl) hab.le hβ0 hβ1 hK hKd
          (memLp_partialFourierSlice_re (by omega) a b hf₁ ξ)
          (memLp_partialFourierSlice_re (by omega) a b hf₂ ξ)
          (by rw [hmβ]; filter_upwards [h1r, h2r, hf_eq] with _ h1 h2 he
              exact h1.symm.trans ((congrArg Complex.re he).trans h2)),
        generalizedAbel_injective_ae_of_smooth (Or.inl rfl) hab.le hβ0 hβ1 hK hKd
          (memLp_partialFourierSlice_im (by omega) a b hf₁ ξ)
          (memLp_partialFourierSlice_im (by omega) a b hf₂ ξ)
          (by rw [hmβ]; filter_upwards [h1i, h2i, hf_eq] with _ h1 h2 he
              exact h1.symm.trans ((congrArg Complex.im he).trans h2))⟩
    have hsub := ae_restrict_of_ae (s := Icc a b)
      (partialFourierSlice_sub_radon (by omega) hf₁ hf₂ ξ)
    exact ⟨by filter_upwards [hsub, hre_im.1] with ω h1 h2; rw [h1, Complex.sub_re, h2, sub_self],
      by filter_upwards [hsub, hre_im.2] with ω h1 h2; rw [h1, Complex.sub_im, h2, sub_self]⟩
  exact (ae_eq_zero_of_forall_partialFourierSlice_re_im_ae_eq_zero (by omega) (hf₁.sub hf₂)
    (fun ξ ↦ (hslice ξ).1) (fun ξ ↦ (hslice ξ).2)).mono fun x hx ↦ sub_eq_zero.mp hx

/-- **Theorem 4.5**: `\mathcal{R}` is injective on `L^2_c({a ≤ x_n ≤ b})` for
`2 ≤ n`, `0 ≤ a < b`, `1 ≤ q`, `HasSmoothOnVolterra a b ν`, and `ν (p, p) ≠ 0` on `[a, b]`. -/
theorem generalizedRadon_injective {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) {ν : ℝ × ℝ → ℝ} (hν : HasSmoothOnVolterra a b ν)
    (hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f₁ p y =
        generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f₂ p y) :
    f₁ =ᵐ[volume] f₂ :=
  generalizedRadon_injective_ae hn hq ha hab hν hdiag hf₁ hf₂
    ((ae_restrict_mem measurableSet_Icc).mono fun p hp ↦ .of_forall fun y ↦ heq p hp y)

/-- **Remark 4.6 (vanishing outside
`[-(c + (b - a)^(q/2) M), c + (b - a)^(q/2) M]^{n-1}`)**: if
`f ∈ L^2_c([-c, c]^{n-1} × [a, b])` (`0 ≤ M`) and `|ν| ≤ M` on `T_0`, then
`\mathcal{R} f (p, y) = 0` for `p ∈ [a, b]` and `∃ i, c + (b - a)^(q/2) * M < |y i|`. -/
theorem generalizedRadon_cube_vanish {n q : ℕ} (hn : 2 ≤ n) {c a b M p : ℝ} (hM : 0 ≤ M)
    (hab : a < b) {ν : ℝ × ℝ → ℝ} (hν_bd : ∀ x ∈ volterraTriangle 0 a b, |ν x| ≤ M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn {x : EuclideanSpace ℝ (Fin n) |
      (∀ i : Fin (n - 1), x ⟨i.1, by omega⟩ ∈ Icc (-c) c) ∧ lastCoord (by omega) x ∈ Icc a b} f)
    (hp : p ∈ Icc a b) {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : ∃ i : Fin (n - 1), c + (b - a) ^ ((q : ℝ) / 2) * M < |y i|) :
    generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f p y = 0 := by
  obtain ⟨i, hi⟩ := hy
  let r : ℝ × ℝ → ℝ := fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x
  have hr_bd : ∀ ω ∈ Icc a p, |r (p, ω)| ≤ (b - a) ^ ((q : ℝ) / 2) * M := fun ω hω ↦ by
    have htri : (p, ω) ∈ volterraTriangle 0 a b :=
      mem_volterraTriangle_zero.mpr ⟨hp.1, hp.2, hω.1, hω.2⟩
    have hrpow : (p - ω) ^ ((q : ℝ) / 2) ≤ (b - a) ^ ((q : ℝ) / 2) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hω.2) (by linarith [hp.2, hω.1]) (by positivity)
    rw [show r (p, ω) = (p - ω) ^ ((q : ℝ) / 2) * ν (p, ω) from rfl, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hω.2) _)]
    exact mul_le_mul hrpow (hν_bd (p, ω) htri) (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [generalizedRadon_two]
    refine Finset.sum_eq_zero fun Θ hΘ ↦ setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
    have hΘ1 : |Θ| = 1 := by
      rcases Finset.mem_insert.mp hΘ with rfl | h1 <;> [norm_num;
        rw [Finset.mem_singleton.mp h1, abs_one]]
    have hgt : c < |y i + Θ * r (p, ω)| := by
      have htri := abs_sub_abs_le_abs_sub (y i) (-(Θ * r (p, ω)))
      rw [sub_neg_eq_add, abs_neg, abs_mul, hΘ1, one_mul] at htri; linarith [hr_bd ω hω]
    have h0 : f (snocVec (by omega : 1 ≤ 2) (y + finOneEquivReal.symm (Θ * r (p, ω))) ω) = 0 := by
      by_contra hne
      have hm := (hf.support_subset (Function.mem_support.mpr hne)).1 i
      simp only [snocVec_apply, show i.1 < 2 - 1 by omega, ↓reduceDIte, PiLp.add_apply,
        finOneEquivReal_symm_apply, mem_Icc, Fin.eta] at hm
      exact absurd (abs_le.mpr hm) (not_le.mpr (Fin.eq_zero i ▸ hgt))
    rw [show ((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)) = r (p, ω) from rfl, h0, mul_zero]
  · rw [generalizedRadon_of_three_le hn3]
    refine integral_eq_zero_of_ae (.of_forall fun Θ ↦ setIntegral_eq_zero_of_forall_eq_zero
      fun ω hω ↦ ?_)
    have hΘi : |((Θ : EuclideanSpace ℝ (Fin (n - 1))) i)| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere Θ] using
        PiLp.norm_apply_le (Θ : EuclideanSpace ℝ (Fin (n - 1))) i
    have hri : |r (p, ω) * (Θ : EuclideanSpace ℝ (Fin (n - 1))) i| ≤
        (b - a) ^ ((q : ℝ) / 2) * M := by
      rw [abs_mul]
      exact (mul_le_mul (hr_bd ω hω) hΘi (abs_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) hM)).trans_eq (mul_one _)
    have hgt : c < |r (p, ω) * (Θ : EuclideanSpace ℝ (Fin (n - 1))) i + y i| := by
      have htri := abs_sub_abs_le_abs_sub (y i)
        (-(r (p, ω) * (Θ : EuclideanSpace ℝ (Fin (n - 1))) i))
      rw [sub_neg_eq_add, add_comm, abs_neg] at htri; linarith
    have h0 : f (snocVec (by omega)
        (r (p, ω) • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y) ω) = 0 := by
      by_contra hne
      have hm := (hf.support_subset (Function.mem_support.mpr hne)).1 i
      simp only [snocVec_apply, show i.1 < n - 1 by omega, ↓reduceDIte, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, mem_Icc, Fin.eta] at hm
      exact absurd (abs_le.mpr hm) (not_le.mpr hgt)
    rw [show ((p - ω) ^ ((q : ℝ) / 2) * ν (p, ω)) = r (p, ω) from rfl, h0, mul_zero]

/-- **Remark 4.6 (compact-support restricted-center injectivity)**: if
`f₁, f₂ ∈ L^2_c([-c, c]^{n-1} × [a, b])`, `|ν| ≤ M` on `T_0`, `ν (p, p) ≠ 0` on `[a, b]`, and
`\mathcal{R} f₁ (p, y) = \mathcal{R} f₂ (p, y)` for `p ∈ [a, b]` and
`y ∈ [-(c + (b - a)^(q/2) M), c + (b - a)^(q/2) M]^{n-1}`, then `f₁ = f₂` a.e. on `ℝ^n`. -/
theorem generalizedRadon_compact_support {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) {c a b M : ℝ}
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hab : a < b) {ν : ℝ × ℝ → ℝ} (hν : HasSmoothOnVolterra a b ν)
    (hν_bd : ∀ x ∈ volterraTriangle 0 a b, |ν x| ≤ M) (hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn {x : EuclideanSpace ℝ (Fin n) |
      (∀ i : Fin (n - 1), x ⟨i.1, by omega⟩ ∈ Icc (-c) c) ∧ lastCoord (by omega) x ∈ Icc a b} f₁)
    (hf₂ : IsL2CompactSupportOn {x : EuclideanSpace ℝ (Fin n) |
      (∀ i : Fin (n - 1), x ⟨i.1, by omega⟩ ∈ Icc (-c) c) ∧ lastCoord (by omega) x ∈ Icc a b} f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      (∀ i : Fin (n - 1), |y i| ≤ c + (b - a) ^ ((q : ℝ) / 2) * M) →
      generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f₁ p y =
        generalizedRadon hn a (fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x) f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  refine generalizedRadon_injective hn hq ha hab hν hdiag
    ((isL2CompactSupportOn_iff _ _).mpr ⟨hf₁.memLp, hf₁.hasCompactSupport,
      fun _ hx ↦ (mem_slabSet_iff (by omega)).mpr (hf₁.support_subset hx).2⟩)
    ((isL2CompactSupportOn_iff _ _).mpr ⟨hf₂.memLp, hf₂.hasCompactSupport,
      fun _ hx ↦ (mem_slabSet_iff (by omega)).mpr (hf₂.support_subset hx).2⟩)
    fun p hp y ↦ ?_
  by_cases hy : ∀ i : Fin (n - 1), |y i| ≤ c + (b - a) ^ ((q : ℝ) / 2) * M
  · exact heq p hp y hy
  · push Not at hy
    rw [generalizedRadon_cube_vanish hn hM hab hν_bd hf₁ hp hy,
      generalizedRadon_cube_vanish hn hM hab hν_bd hf₂ hp hy]

/-! ### 2. Figure 3 examples and Figure 3(G) boundary erratum -/

private lemma sqrt_sq_sub_sq_eq {p ω : ℝ} (hωp : ω ≤ p) :
    Real.sqrt (p ^ 2 - ω ^ 2) = (p - ω) ^ (((1 : ℕ) : ℝ) / 2) * Real.sqrt (p + ω) := by
  rw [Nat.cast_one, ← Real.sqrt_eq_rpow, show p ^ 2 - ω ^ 2 = (p - ω) * (p + ω) by ring,
    Real.sqrt_mul (sub_nonneg.mpr hωp)]

private lemma generalizedRadon_injective_of_congr {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {ν r_ex : ℝ × ℝ → ℝ}
    (hν : HasSmoothOnVolterra a b ν) (hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0)
    (hr_eq : ∀ x ∈ volterraTriangle 0 a b, r_ex x = (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      generalizedRadon hn a r_ex f₁ p y = generalizedRadon hn a r_ex f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  let r_can : ℝ × ℝ → ℝ := fun x ↦ (x.1 - x.2) ^ ((q : ℝ) / 2) * ν x
  have hcongr : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}, p ∈ Icc a b →
      ∀ (y : EuclideanSpace ℝ (Fin (n - 1))),
      generalizedRadon hn a r_ex f p y = generalizedRadon hn a r_can f p y := by
    intro f p hp y
    rcases eq_or_lt_of_le hp.1 with rfl | _
    · rcases eq_or_lt_of_le hn with rfl | hn3
      · simp [generalizedRadon_two]
      · simp [generalizedRadon_of_three_le hn3]
    · have hind : ∀ ω ∈ Ioo a p, r_ex (p, ω) = r_can (p, ω) ∧
          deriv (fun u ↦ r_ex (p, u)) ω = deriv (fun u ↦ r_can (p, u)) ω := fun ω hω ↦ by
        have hev : (fun u ↦ r_ex (p, u)) =ᶠ[𝓝 ω] fun u ↦ r_can (p, u) :=
          mem_of_superset (Ioo_mem_nhds hω.1 hω.2) fun u hu ↦
            hr_eq (p, u) (mem_volterraTriangle_zero.mpr ⟨hp.1, hp.2, hu.1.le, hu.2.le⟩)
        exact ⟨hev.eq_of_nhds, hev.deriv_eq⟩
      rcases eq_or_lt_of_le hn with rfl | hn3
      · rw [generalizedRadon_two, generalizedRadon_two]
        refine Finset.sum_congr rfl fun Θ _ ↦ ?_
        rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]
        conv_rhs => rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]
        exact setIntegral_congr_fun measurableSet_Ioo fun ω hω ↦ by
          rw [(hind ω hω).1, (hind ω hω).2]
      · rw [generalizedRadon_of_three_le hn3, generalizedRadon_of_three_le hn3]
        refine integral_congr_ae (.of_forall fun Θ ↦ ?_)
        dsimp only
        rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]
        conv_rhs => rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]
        exact setIntegral_congr_fun measurableSet_Ioo fun ω hω ↦ by
          rw [(hind ω hω).1, (hind ω hω).2]
  exact generalizedRadon_injective hn hq ha hab hν hdiag hf₁ hf₂ fun p hp y ↦ by
    rw [← hcongr f₁ hp y, ← hcongr f₂ hp y, heq p hp y]

/-- **Figure 3(A)**: 2D circular-arc transform with
`r(p, ω) = √(p - ω) * √((p ω + 1) / p)` is injective on `L^2_c({a ≤ x_2 ≤ b})` for `0 < a < b`. -/
theorem fig3A_circ2D_injective {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 1),
      generalizedRadon (le_refl 2) a
        (fun x ↦ Real.sqrt (x.1 - x.2) * Real.sqrt ((x.1 * x.2 + 1) / x.1)) f₁ p y =
      generalizedRadon (le_refl 2) a
        (fun x ↦ Real.sqrt (x.1 - x.2) * Real.sqrt ((x.1 * x.2 + 1) / x.1)) f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  let ν : ℝ × ℝ → ℝ := fun x ↦ Real.sqrt ((x.1 * x.2 + 1) / x.1)
  have hν : HasSmoothOnVolterra a b ν :=
    ((((HasSmoothOnVolterra.fst a b).mul (HasSmoothOnVolterra.snd a b)).add
      (HasSmoothOnVolterra.const a b 1)).div (HasSmoothOnVolterra.fst a b) fun x hx ↦ by
        rw [mem_volterraTriangle_zero] at hx; linarith).sqrt fun x hx ↦ by
      rw [mem_volterraTriangle_zero] at hx
      exact div_pos (by nlinarith) (by linarith)
  refine generalizedRadon_injective_of_congr (le_refl 2) (le_refl 1) ha.le hab hν
    (fun p hp ↦ (Real.sqrt_pos.mpr (div_pos (by nlinarith [ha.trans_le hp.1])
      (ha.trans_le hp.1))).ne')
    (fun x _ ↦ by dsimp only [ν]; rw [Nat.cast_one, ← Real.sqrt_eq_rpow]) hf₁ hf₂ heq

/-- **Figure 3(B)**: 2D teardrop-1 transform with
`r(p, ω) = √(3/4) * √(p^2 - ω^2) - √(p - ω) * √((3/4) p - (1/4) ω)` is injective on
`L^2_c({a ≤ x_2 ≤ b})` for `0 < a < b`. -/
theorem fig3B_tear12D_injective {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 1),
      generalizedRadon (le_refl 2) a (fun x ↦
        Real.sqrt (3 / 4) * Real.sqrt (x.1 ^ 2 - x.2 ^ 2) -
          Real.sqrt (x.1 - x.2) * Real.sqrt ((3 / 4 : ℝ) * x.1 - (1 / 4 : ℝ) * x.2)) f₁ p y =
      generalizedRadon (le_refl 2) a (fun x ↦
        Real.sqrt (3 / 4) * Real.sqrt (x.1 ^ 2 - x.2 ^ 2) -
          Real.sqrt (x.1 - x.2) * Real.sqrt ((3 / 4 : ℝ) * x.1 - (1 / 4 : ℝ) * x.2)) f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  let ν : ℝ × ℝ → ℝ := fun x ↦
    Real.sqrt (3 / 4) * Real.sqrt (x.1 + x.2) - Real.sqrt ((3 / 4 : ℝ) * x.1 - (1 / 4 : ℝ) * x.2)
  have hν : HasSmoothOnVolterra a b ν :=
    ((HasSmoothOnVolterra.const a b (Real.sqrt (3 / 4))).mul
      (((HasSmoothOnVolterra.fst a b).add (HasSmoothOnVolterra.snd a b)).sqrt fun x hx ↦ by
        rw [mem_volterraTriangle_zero] at hx; linarith)).sub
      ((((HasSmoothOnVolterra.const a b (3 / 4)).mul (HasSmoothOnVolterra.fst a b)).sub
        ((HasSmoothOnVolterra.const a b (1 / 4)).mul (HasSmoothOnVolterra.snd a b))).sqrt
        fun x hx ↦ by rw [mem_volterraTriangle_zero] at hx; linarith)
  have hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0 := fun p hp h0 ↦ by
    have hp0 : 0 < p := ha.trans_le hp.1
    have hsq : (Real.sqrt (3 / 4) * Real.sqrt (p + p)) ^ 2 =
        (Real.sqrt ((3 / 4 : ℝ) * p - (1 / 4 : ℝ) * p)) ^ 2 := by rw [sub_eq_zero.mp h0]
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith)] at hsq
    linarith
  refine generalizedRadon_injective_of_congr (le_refl 2) (le_refl 1) ha.le hab hν hdiag
    (fun x hx ↦ ?_) hf₁ hf₂ heq
  rw [mem_volterraTriangle_zero] at hx
  rw [sqrt_sq_sub_sq_eq hx.2.2.2, Nat.cast_one, ← Real.sqrt_eq_rpow]
  dsimp only [ν]; ring

/-- **Figure 3(C)**: 2D multistatic SAR elliptic-arc transform with
`r(p, ω) = √(p^2 - ω^2) * √((p^2 + h^2) / (p^2 + h^2 + d^2))` is injective on
`L^2_c({a ≤ x_2 ≤ b})` for `0 < a < b`. -/
theorem fig3C_elliptic2D_injective {a b h d : ℝ} (ha : 0 < a) (hab : a < b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 1),
      generalizedRadon (le_refl 2) a (fun x ↦ Real.sqrt (x.1 ^ 2 - x.2 ^ 2) *
        Real.sqrt ((x.1 ^ 2 + h ^ 2) / (x.1 ^ 2 + h ^ 2 + d ^ 2))) f₁ p y =
      generalizedRadon (le_refl 2) a (fun x ↦ Real.sqrt (x.1 ^ 2 - x.2 ^ 2) *
        Real.sqrt ((x.1 ^ 2 + h ^ 2) / (x.1 ^ 2 + h ^ 2 + d ^ 2))) f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  let ν : ℝ × ℝ → ℝ := fun x ↦
    Real.sqrt (x.1 + x.2) * Real.sqrt ((x.1 ^ 2 + h ^ 2) / (x.1 ^ 2 + h ^ 2 + d ^ 2))
  have hden : ∀ x : ℝ × ℝ, x ∈ volterraTriangle 0 a b → x.1 ^ 2 + h ^ 2 + d ^ 2 ≠ 0 := fun x hx ↦ by
    rw [mem_volterraTriangle_zero] at hx
    linarith [sq_pos_of_pos (ha.trans_le hx.1), sq_nonneg h, sq_nonneg d]
  have hν : HasSmoothOnVolterra a b ν :=
    (((HasSmoothOnVolterra.fst a b).add (HasSmoothOnVolterra.snd a b)).sqrt fun x hx ↦ by
      rw [mem_volterraTriangle_zero] at hx; linarith).mul
      ((((((HasSmoothOnVolterra.fst a b).pow 2).add (HasSmoothOnVolterra.const a b (h ^ 2))).div
        ((((HasSmoothOnVolterra.fst a b).pow 2).add (HasSmoothOnVolterra.const a b (h ^ 2))).add
          (HasSmoothOnVolterra.const a b (d ^ 2))) hden)).sqrt fun x hx ↦ by
        rw [mem_volterraTriangle_zero] at hx
        exact div_pos (by nlinarith [sq_nonneg h])
          (by nlinarith [sq_nonneg h, sq_nonneg d]))
  have hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0 := fun p hp ↦ by
    have hp0 : 0 < p := ha.trans_le hp.1
    exact mul_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne'
      (Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))).ne'
  refine generalizedRadon_injective_of_congr (le_refl 2) (le_refl 1) ha.le hab hν hdiag
    (fun x hx ↦ ?_) hf₁ hf₂ heq
  rw [mem_volterraTriangle_zero] at hx; rw [sqrt_sq_sub_sq_eq hx.2.2.2]; dsimp only [ν]; ring

/-- **Figure 3(E)**: spinning surface transform (`2 ≤ n`, including `n = 3`) with
`r(p, ω) = p * ω * (p - ω)` is injective on `L^2_c({a ≤ x_n ≤ b})` for `0 < a < b`. -/
theorem fig3E_spin3D_injective {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      generalizedRadon hn a (fun x ↦ x.1 * x.2 * (x.1 - x.2)) f₁ p y =
      generalizedRadon hn a (fun x ↦ x.1 * x.2 * (x.1 - x.2)) f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  let ν : ℝ × ℝ → ℝ := fun x ↦ x.1 * x.2
  have hν : HasSmoothOnVolterra a b ν :=
    (HasSmoothOnVolterra.fst a b).mul (HasSmoothOnVolterra.snd a b)
  refine generalizedRadon_injective_of_congr hn (by norm_num : 1 ≤ 2) ha.le hab hν
    (fun p hp ↦ mul_ne_zero (ha.trans_le hp.1).ne' (ha.trans_le hp.1).ne')
    (fun x _ ↦ by
      dsimp only [ν]; rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]; ring)
    hf₁ hf₂ heq

/-- **Figure 3(F)**: teardrop surface transform (`2 ≤ n`, including `n = 3`)
with `r(p, ω) = ω * sinc (p - ω) * √(p - ω)` is injective on `L^2_c({a ≤ x_n ≤ b})` for
`0 < a < b`. -/
theorem fig3F_tear3D_injective {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      generalizedRadon hn a
        (fun x ↦ x.2 * Real.sinc (x.1 - x.2) * Real.sqrt (x.1 - x.2)) f₁ p y =
      generalizedRadon hn a
        (fun x ↦ x.2 * Real.sinc (x.1 - x.2) * Real.sqrt (x.1 - x.2)) f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  let ν : ℝ × ℝ → ℝ := fun x ↦ x.2 * Real.sinc (x.1 - x.2)
  have hν : HasSmoothOnVolterra a b ν :=
    (HasSmoothOnVolterra.snd a b).mul
      (((HasSmoothOnVolterra.fst a b).sub (HasSmoothOnVolterra.snd a b)).comp_sinc)
  refine generalizedRadon_injective_of_congr hn (le_refl 1) ha.le hab hν
    (fun p hp ↦ by simp [ν, (ha.trans_le hp.1).ne'])
    (fun x _ ↦ by dsimp only [ν]; rw [Nat.cast_one, ← Real.sqrt_eq_rpow, mul_comm]) hf₁ hf₂ heq

/-- **Figure 3(G)**: fixed-foci spheroid transform (`2 ≤ n`, including `n = 3`)
with `r(p, ω) = √((p^2 - c^2) / p^2) * √(p^2 - ω^2)` is injective on `L^2_c({a ≤ x_n ≤ b})` for
`0 < c < a < b`. -/
theorem fig3G_spheroid_injective {n : ℕ} (hn : 2 ≤ n) {c a b : ℝ} (hc : 0 < c) (hca : c < a)
    (hab : a < b) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      generalizedRadon hn a (fun x ↦
        Real.sqrt ((x.1 ^ 2 - c ^ 2) / x.1 ^ 2) * Real.sqrt (x.1 ^ 2 - x.2 ^ 2)) f₁ p y =
      generalizedRadon hn a (fun x ↦
        Real.sqrt ((x.1 ^ 2 - c ^ 2) / x.1 ^ 2) * Real.sqrt (x.1 ^ 2 - x.2 ^ 2)) f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  have ha : 0 < a := hc.trans hca
  let ν : ℝ × ℝ → ℝ := fun x ↦
    Real.sqrt ((x.1 ^ 2 - c ^ 2) / x.1 ^ 2) * Real.sqrt (x.1 + x.2)
  have hν : HasSmoothOnVolterra a b ν :=
    (((((HasSmoothOnVolterra.fst a b).pow 2).sub (HasSmoothOnVolterra.const a b (c ^ 2))).div
      ((HasSmoothOnVolterra.fst a b).pow 2) fun x hx ↦ by
        rw [mem_volterraTriangle_zero] at hx; exact (sq_pos_of_pos (ha.trans_le hx.1)).ne').sqrt
      fun x hx ↦ by
        rw [mem_volterraTriangle_zero] at hx
        exact div_pos (by nlinarith) (sq_pos_of_pos (ha.trans_le hx.1))).mul
      (((HasSmoothOnVolterra.fst a b).add (HasSmoothOnVolterra.snd a b)).sqrt fun x hx ↦ by
        rw [mem_volterraTriangle_zero] at hx; linarith)
  have hdiag : ∀ p ∈ Icc a b, ν (p, p) ≠ 0 := fun p hp ↦ by
    have hp0 : 0 < p := ha.trans_le hp.1
    exact mul_ne_zero (Real.sqrt_pos.mpr (div_pos (by nlinarith [hp.1]) (sq_pos_of_pos hp0))).ne'
      (Real.sqrt_pos.mpr (by linarith)).ne'
  refine generalizedRadon_injective_of_congr hn (le_refl 1) ha.le hab hν hdiag
    (fun x hx ↦ ?_) hf₁ hf₂ heq
  rw [mem_volterraTriangle_zero] at hx; rw [sqrt_sq_sub_sq_eq hx.2.2.2]; dsimp only [ν]; ring

/-- **Figure 3(H)**: oscillating surface transform (`2 ≤ n`, including `n = 3`)
with `r(p, ω) = √(p - ω) * cos (2 π (p - ω))` is injective on `L^2_c({a ≤ x_n ≤ b})` for
`0 ≤ a < b`. -/
theorem fig3H_cos3D_injective {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      generalizedRadon hn a
        (fun x ↦ Real.sqrt (x.1 - x.2) * Real.cos (2 * Real.pi * (x.1 - x.2))) f₁ p y =
      generalizedRadon hn a
        (fun x ↦ Real.sqrt (x.1 - x.2) * Real.cos (2 * Real.pi * (x.1 - x.2))) f₂ p y) :
    f₁ =ᵐ[volume] f₂ := by
  let ν : ℝ × ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * (x.1 - x.2))
  have hν : HasSmoothOnVolterra a b ν :=
    ((HasSmoothOnVolterra.const a b (2 * Real.pi)).mul
      ((HasSmoothOnVolterra.fst a b).sub (HasSmoothOnVolterra.snd a b))).comp_cos
  refine generalizedRadon_injective_of_congr hn (le_refl 1) ha hab hν
    (fun p _ ↦ by simp [ν]) (fun x _ ↦ by dsimp only [ν]; rw [Nat.cast_one, ← Real.sqrt_eq_rpow])
    hf₁ hf₂ heq

/-- **Figure 3(D)**: 2D oscillating cosine-curve transform with
`r(p, ω) = √(p - ω) * cos (2 π (p - ω))` is injective on `L^2_c({a ≤ x_2 ≤ b})` for `0 ≤ a < b`. -/
theorem fig3D_cos2D_injective {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin 1),
      generalizedRadon (le_refl 2) a
        (fun x ↦ Real.sqrt (x.1 - x.2) * Real.cos (2 * Real.pi * (x.1 - x.2))) f₁ p y =
      generalizedRadon (le_refl 2) a
        (fun x ↦ Real.sqrt (x.1 - x.2) * Real.cos (2 * Real.pi * (x.1 - x.2))) f₂ p y) :
    f₁ =ᵐ[volume] f₂ :=
  fig3H_cos3D_injective (le_refl 2) ha hab hf₁ hf₂ heq

/-- **Figure 3(G) boundary erratum (`README.md`, Formalization Notes)**: for `c = 0.5`, `a = c`,
`a < b`, the spheroid kernel factor `ν (p, ω) = √((p^2 - c^2) / p^2) * √(p + ω)` vanishes on the
diagonal at `p = c` (`ν (c, c) = 0`), refuting the Figure 3 caption's `a ≥ c` claim
(`paper_5.tex` L971 vs. L977). -/
theorem fig3G_boundary_counterexample {b : ℝ} (hb : (0.5 : ℝ) < b) :
    let c : ℝ := 0.5
    let ν : ℝ × ℝ → ℝ := fun x ↦
      Real.sqrt ((x.1 ^ 2 - c ^ 2) / x.1 ^ 2) * Real.sqrt (x.1 + x.2)
    c ∈ Icc c b ∧ ν (c, c) = 0 := ⟨⟨le_rfl, hb.le⟩, by simp⟩

end Papers.arxiv_2306_08180

end
end
