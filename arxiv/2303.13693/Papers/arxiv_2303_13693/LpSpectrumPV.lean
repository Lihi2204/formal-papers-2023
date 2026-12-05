module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.CotangentMellin
public import Papers.arxiv_2303_13693.LpSpectrum

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Principal Value Eigenfunction Action in $L^p(\Omega)$ (Section 2.2)

This module proves that the endpoint-singular functions `lpEigenfun` and generalized
eigenfunctions `genEigenfun` of Section 2.2 satisfy the singular integral
eigenvalue equation $A_\Omega u = \lambda u$ pointwise on $(a, b)$ in Martin Costabel's
*Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. `tendsto_cauchyPV_lpEigenfun` and `finiteHilbertApply_lpEigenfun`:
   $(A_\Omega u)(x) = -i \cot(\pi\alpha)\, u(x)$ for
   $u(x) = (x - a)^{-\alpha}(b - x)^{\alpha - 1}$ with $0 < \mathrm{Re}\,\alpha < 1$ and
   $x \in (a, b)$.
2. `lpEigenfun_satisfies_sie` and `lpEigenfun_satisfies_sie_of_cayley`: homogeneous singular
   integral eigenvalue equation $(\lambda I - A_\Omega) u = 0$ on $(a, b)$.
3. `tendsto_cauchyPV_genEigenfun`, `finiteHilbertApply_genEigenfun`, and
   `genEigenfun_memLp_and_eigen`:
   $\mathrm{p.v.}\int_a^b \frac{g_\xi(y)}{y - x}\,dy = i\pi \xi g_\xi(x)$,
   $A_\Omega g_\xi = \xi g_\xi$ on $(a, b)$, and $g_\xi \in L^p(a, b) \iff p < 2$ for
   $\xi \in (-1, 1)$ and $1 \le p < \infty$.

## Main declarations

- `Papers.arxiv_2303_13693.tendsto_cauchyPV_lpEigenfun`,
  `Papers.arxiv_2303_13693.finiteHilbertApply_lpEigenfun`,
  `Papers.arxiv_2303_13693.lpEigenfun_satisfies_sie`,
  `Papers.arxiv_2303_13693.lpEigenfun_satisfies_sie_of_cayley`,
  `Papers.arxiv_2303_13693.genEigenfun_eq_mul_lpEigenfun`,
  `Papers.arxiv_2303_13693.tendsto_cauchyPV_genEigenfun`,
  `Papers.arxiv_2303_13693.finiteHilbertApply_genEigenfun`,
  `Papers.arxiv_2303_13693.genEigenfun_memLp_and_eigen`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.2: all declarations above.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Interval
open Complex MeasureTheory Set Filter Topology

namespace Papers.arxiv_2303_13693

/-- Principal-value limit for `lpEigenfun` (Section 2.2 ): for $a < b$,
$0 < \mathrm{Re}\,\alpha < 1$, and $x \in (a, b)$,
$\mathrm{p.v.}\int_a^b \frac{u(y)}{y - x}\,dy = \pi \cot(\pi\alpha)\,u(x)$. -/
theorem tendsto_cauchyPV_lpEigenfun {a b : ℝ} (hab : a < b) {α : ℂ}
    (h0 : 0 < α.re) (h1 : α.re < 1) {x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), lpEigenfun a b α y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, lpEigenfun a b α y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (lpEigenfun a b α x * (Real.pi * Complex.cot (Real.pi * α)))) := by
  have hp : 0 < x - a := sub_pos.mpr hx.1
  have hq : 0 < b - x := sub_pos.mpr hx.2
  have hba : 0 < b - a := sub_pos.mpr hab
  set p : ℝ := x - a
  set q : ℝ := b - x
  have hpq : p + q = b - a := by simp only [p, q]; ring
  let D : ℝ → ℝ := fun w ↦ q + p * w
  let φ : ℝ → ℝ := fun w ↦ (a * q + b * p * w) / D w
  let φ' : ℝ → ℝ := fun w ↦ (b - a) * p * q / (D w) ^ 2
  have hD_pos : ∀ {w : ℝ}, 0 ≤ w → 0 < D w := fun {w} hw ↦ by
    dsimp [D]; nlinarith
  have hφ_sub_a : ∀ {w : ℝ}, 0 ≤ w → φ w - a = (b - a) * p * w / D w := fun {w} hw ↦ by
    have hDne : D w ≠ 0 := (hD_pos hw).ne'
    dsimp [φ, D]; field_simp [hDne]; simp only [p, q]; ring
  have hφ_b_sub : ∀ {w : ℝ}, 0 ≤ w → b - φ w = (b - a) * q / D w := fun {w} hw ↦ by
    have hDne : D w ≠ 0 := (hD_pos hw).ne'
    dsimp [φ, D]; field_simp [hDne]; simp only [p, q]; ring
  have hφ_sub_x : ∀ {w : ℝ}, 0 ≤ w → φ w - x = p * q * (w - 1) / D w := fun {w} hw ↦ by
    have hDne : D w ≠ 0 := (hD_pos hw).ne'
    dsimp [φ, D]; field_simp [hDne]
    simp only [p, q]; ring
  have hφ_deriv : ∀ {w : ℝ}, 0 ≤ w → HasDerivAt φ (φ' w) w := fun {w} hw ↦ by
    have hDne : D w ≠ 0 := (hD_pos hw).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ a * q + b * p * t) (b * p) w := by
      simpa using ((hasDerivAt_id' w).const_mul (b * p)).const_add (a * q)
    have h2 : HasDerivAt D p w := by
      convert ((hasDerivAt_id' w).const_mul p).const_add q using 1
      ring
    convert h1.div h2 hDne using 1
    dsimp [φ', D]
    have hba' : b - a = p + q := hpq.symm
    rw [hba']
    ring
  have hφ_mono : StrictMonoOn φ (Ici (0 : ℝ)) := by
    intro w₁ hw₁ w₂ hw₂ hlt
    have hD1 : 0 < D w₁ := hD_pos hw₁
    have hD2 : 0 < D w₂ := hD_pos hw₂
    have hsub : φ w₂ - φ w₁ = (b - a) * p * q * (w₂ - w₁) / (D w₁ * D w₂) := by
      dsimp [φ]
      rw [div_sub_div _ _ hD2.ne' hD1.ne']
      congr 1
      · dsimp [D]; simp only [p, q]; ring
      · ring
    have hpos_diff : 0 < φ w₂ - φ w₁ := by
      rw [hsub]
      exact div_pos (mul_pos (mul_pos (mul_pos hba hp) hq) (sub_pos.mpr hlt)) (mul_pos hD1 hD2)
    linarith
  have h_integrand_eq : ∀ {w : ℝ}, 0 < w → w ≠ 1 →
      (φ' w : ℂ) * (lpEigenfun a b α (φ w) / ((φ w : ℂ) - x)) =
        lpEigenfun a b α x * ((w : ℂ) ^ (-α) / ((w : ℂ) - 1)) := by
    intro w hw0 hw1
    have hDw : 0 < D w := hD_pos hw0.le
    have h_a_eq : ((φ w - a : ℝ) : ℂ) ^ (-α) =
        ((b - a : ℝ) : ℂ) ^ (-α) * (p : ℂ) ^ (-α) * (w : ℂ) ^ (-α) /
          ((D w : ℝ) : ℂ) ^ (-α) := by
      rw [hφ_sub_a hw0.le, Complex.ofReal_div,
        Complex.div_cpow_ofReal_nonneg (mul_nonneg (mul_nonneg hba.le hp.le) hw0.le) hDw.le,
        Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (mul_nonneg hba.le hp.le) hw0.le,
        Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hba.le hp.le]
    have h_b_eq : ((b - φ w : ℝ) : ℂ) ^ (α - 1) =
        ((b - a : ℝ) : ℂ) ^ (α - 1) * (q : ℂ) ^ (α - 1) /
          ((D w : ℝ) : ℂ) ^ (α - 1) := by
      rw [hφ_b_sub hw0.le, Complex.ofReal_div,
        Complex.div_cpow_ofReal_nonneg (mul_nonneg hba.le hq.le) hDw.le,
        Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hba.le hq.le]
    have hba_cpow : ((b - a : ℝ) : ℂ) ^ (-α) * ((b - a : ℝ) : ℂ) ^ (α - 1) =
        ((b - a : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hba.ne')]
      have hexp : -α + (α - 1) = -1 := by ring
      rw [hexp, Complex.cpow_neg_one]
    have hD_cpow : ((D w : ℝ) : ℂ) ^ (-α) * ((D w : ℝ) : ℂ) ^ (α - 1) =
        ((D w : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hDw.ne')]
      have hexp : -α + (α - 1) = -1 := by ring
      rw [hexp, Complex.cpow_neg_one]
    have hφ'_C : (φ' w : ℂ) =
        ((b - a : ℝ) : ℂ) * (p : ℂ) * (q : ℂ) / ((D w : ℝ) : ℂ) ^ 2 := by
      dsimp [φ']; push_cast; ring
    have hφx_C : (φ w : ℂ) - x =
        (p : ℂ) * (q : ℂ) * ((w : ℂ) - 1) / ((D w : ℝ) : ℂ) := by
      have hr : φ w - x = p * q * (w - 1) / D w := hφ_sub_x hw0.le
      exact_mod_cast hr
    have hbaC : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hba.ne'
    have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hDwC : ((D w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDw.ne'
    have hw1C : (w : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hw1
    rw [lpEigenfun_def, lpEigenfun_def, h_a_eq, h_b_eq, hφ'_C, hφx_C]
    calc (((b - a : ℝ) : ℂ) * (p : ℂ) * (q : ℂ) / ((D w : ℝ) : ℂ) ^ 2) *
          ((((b - a : ℝ) : ℂ) ^ (-α) * (p : ℂ) ^ (-α) * (w : ℂ) ^ (-α) /
              ((D w : ℝ) : ℂ) ^ (-α) *
            (((b - a : ℝ) : ℂ) ^ (α - 1) * (q : ℂ) ^ (α - 1) /
              ((D w : ℝ) : ℂ) ^ (α - 1))) /
           ((p : ℂ) * (q : ℂ) * ((w : ℂ) - 1) / ((D w : ℝ) : ℂ)))
        = (((b - a : ℝ) : ℂ) * (p : ℂ) * (q : ℂ) / ((D w : ℝ) : ℂ) ^ 2) *
            ((((((b - a : ℝ) : ℂ) ^ (-α) * ((b - a : ℝ) : ℂ) ^ (α - 1)) *
                ((p : ℂ) ^ (-α) * (q : ℂ) ^ (α - 1) * (w : ℂ) ^ (-α))) /
              (((D w : ℝ) : ℂ) ^ (-α) * ((D w : ℝ) : ℂ) ^ (α - 1))) /
             ((p : ℂ) * (q : ℂ) * ((w : ℂ) - 1) / ((D w : ℝ) : ℂ))) := by ring
      _ = (((b - a : ℝ) : ℂ) * (p : ℂ) * (q : ℂ) / ((D w : ℝ) : ℂ) ^ 2) *
            (((((b - a : ℝ) : ℂ)⁻¹ *
                ((p : ℂ) ^ (-α) * (q : ℂ) ^ (α - 1) * (w : ℂ) ^ (-α))) /
              ((D w : ℝ) : ℂ)⁻¹) /
             ((p : ℂ) * (q : ℂ) * ((w : ℂ) - 1) / ((D w : ℝ) : ℂ))) := by
          rw [hba_cpow, hD_cpow]
      _ = (p : ℂ) ^ (-α) * (q : ℂ) ^ (α - 1) * ((w : ℂ) ^ (-α) / ((w : ℂ) - 1)) := by
          field_simp [hbaC, hpC, hqC, hDwC, hw1C]
  let ψ : ℝ → ℝ := fun y ↦ q * (y - a) / (p * (b - y))
  have hφψ : ∀ {y : ℝ}, y < b → φ (ψ y) = y := by
    intro y hy
    have hby : 0 < b - y := sub_pos.mpr hy
    have hDψ : D (ψ y) = q * (b - a) / (b - y) := by
      dsimp [D, ψ]; field_simp [hp.ne', hby.ne']; ring
    have hnumψ : a * q + b * p * ψ y = q * y * (b - a) / (b - y) := by
      dsimp [ψ]; field_simp [hp.ne', hby.ne']; ring
    dsimp [φ]; rw [hDψ, hnumψ]; field_simp [hq.ne', hba.ne', hby.ne']
  have hψ_nonneg : ∀ {y : ℝ}, a ≤ y → y < b → 0 ≤ ψ y := fun hay hyb ↦ by
    dsimp [ψ]
    exact div_nonneg (mul_nonneg hq.le (sub_nonneg.mpr hay))
      (mul_nonneg hp.le (sub_pos.mpr hyb).le)
  let η₁ : ℝ → ℝ := fun ε ↦ (b - a) * ε / (p * (q + ε))
  let η₂ : ℝ → ℝ := fun ε ↦ (b - a) * ε / (p * (q - ε))
  set δ : ℝ := min (p / 2) (min (q / 2) (p * q / (4 * (b - a))))
  have hδ_pos : 0 < δ := lt_min (half_pos hp) (lt_min (half_pos hq) (by positivity))
  have hη₁_mem : ∀ {ε : ℝ}, ε ∈ Ioo 0 δ →
      0 < η₁ ε ∧ η₁ ε < η₂ ε ∧ η₂ ε < 1 / 2 := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hεq : ε < q / 2 := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hεpq : ε < p * q / (4 * (b - a)) :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    have h1_pos : 0 < η₁ ε := by dsimp [η₁]; positivity
    have h1_lt_2 : η₁ ε < η₂ ε := by
      dsimp [η₁, η₂]
      refine div_lt_div_of_pos_left (mul_pos hba hε0) (mul_pos hp (by linarith)) ?_
      exact mul_lt_mul_of_pos_left (by linarith) hp
    have h2_lt : η₂ ε < 1 / 2 := by
      dsimp [η₂]
      rw [div_lt_iff₀ (mul_pos hp (by linarith))]
      have hnum : (b - a) * ε < (b - a) * (p * q / (4 * (b - a))) :=
        mul_lt_mul_of_pos_left hεpq hba
      have hnum_eq : (b - a) * (p * q / (4 * (b - a))) = p * q / 4 := by field_simp [hba.ne']
      have hden_ge : p * q / 4 ≤ 1 / 2 * (p * (q - ε)) := by nlinarith
      linarith
    exact ⟨h1_pos, h1_lt_2, h2_lt⟩
  have hφ_wL : ∀ {ε : ℝ}, ε ∈ Ioo 0 δ → φ (1 - η₁ ε) = x - ε := by
    intro ε hε
    have hεq : ε < q / 2 := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hη_mem := hη₁_mem hε
    have hwL_nn : 0 ≤ 1 - η₁ ε := by linarith [hη_mem.1, hη_mem.2.1, hη_mem.2.2]
    have hqp : q + ε ≠ 0 := by linarith [hε.1]
    have hDL : D (1 - η₁ ε) = (b - a) * q / (q + ε) := by
      dsimp [D, η₁]; field_simp [hp.ne', hqp]; linarith
    have hsubx := hφ_sub_x hwL_nn
    rw [hDL] at hsubx
    have hcalc : φ (1 - η₁ ε) - x = -ε := by
      rw [hsubx, show (1 - η₁ ε) - 1 = -η₁ ε by ring]
      dsimp [η₁]; field_simp [hp.ne', hq.ne', hba.ne', hqp]
    linarith
  have hφ_wR : ∀ {ε : ℝ}, ε ∈ Ioo 0 δ → φ (1 + η₂ ε) = x + ε := by
    intro ε hε
    have hεq : ε < q / 2 := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hη_mem := hη₁_mem hε
    have hwR_nn : 0 ≤ 1 + η₂ ε := by linarith [hη_mem.1, hη_mem.2.1]
    have hqm : q - ε ≠ 0 := by linarith
    have hDR : D (1 + η₂ ε) = (b - a) * q / (q - ε) := by
      dsimp [D, η₂]; field_simp [hp.ne', hqm]; linarith
    have hsubx := hφ_sub_x hwR_nn
    rw [hDR] at hsubx
    have hcalc : φ (1 + η₂ ε) - x = ε := by
      rw [hsubx, show (1 + η₂ ε) - 1 = η₂ ε by ring]
      dsimp [η₂]; field_simp [hp.ne', hq.ne', hba.ne', hqm]
    linarith
  have hint_tail : ∀ {c : ℝ}, 0 < c →
      IntegrableOn (fun w : ℝ ↦ (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) (Ioi (1 + c)) volume := by
    intro c hc
    have hmeas : AEStronglyMeasurable (fun w : ℝ ↦ (w : ℂ) ^ (-α) / ((w : ℂ) - 1))
        (volume.restrict (Ioi (1 + c))) := by
      refine ContinuousOn.aestronglyMeasurable (fun w hw ↦ ?_) measurableSet_Ioi
      have hw1 : (1 : ℝ) < w := lt_trans (by linarith) hw
      have h1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (-α)) w :=
        (Complex.continuousAt_ofReal_cpow_const w (-α) (Or.inr (by linarith))).comp
          continuous_id.continuousAt
      have hden : (w : ℂ) - 1 ≠ 0 := by exact_mod_cast (show w - 1 ≠ 0 by linarith)
      exact (h1.div (Complex.continuous_ofReal.continuousAt.sub continuousAt_const)
        hden).continuousWithinAt
    have hrpow : IntegrableOn (fun w : ℝ ↦ ((1 + c) / c) * w ^ (-α.re - 1))
        (Ioi (1 + c)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : 0 < 1 + c)).const_mul _
    refine hrpow.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw_gt : 1 + c < w := hw
    have hw_pos : 0 < w := by linarith
    have hden_pos : 0 < w - 1 := by linarith
    have hden_ge : (c / (1 + c)) * w ≤ w - 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    have hden_eq : ‖(w : ℂ) - 1‖ = w - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hden_pos.le]
    rw [norm_div, hden_eq, Complex.norm_cpow_eq_rpow_re_of_pos hw_pos, Complex.neg_re,
      div_le_iff₀ hden_pos]
    calc w ^ (-α.re)
        = w ^ (-α.re - 1) * w := by
          rw [sub_eq_add_neg, Real.rpow_add hw_pos, Real.rpow_neg_one, mul_assoc,
            inv_mul_cancel₀ hw_pos.ne', mul_one]
      _ = ((1 + c) / c) * w ^ (-α.re - 1) * ((c / (1 + c)) * w) := by
          field_simp [hc.ne', (show 1 + c ≠ 0 by linarith)]
      _ ≤ ((1 + c) / c) * w ^ (-α.re - 1) * (w - 1) := by gcongr
  have hev_eq : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ y in a..(x - ε), lpEigenfun a b α y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, lpEigenfun a b α y / ((y : ℂ) - x)) =
      lpEigenfun a b α x *
        (((∫ w in (0 : ℝ)..(1 - η₁ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) +
            (∫ w in Ioi (1 + η₁ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1))) -
          (∫ w in Ioc (1 + η₁ ε) (1 + η₂ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1))) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    obtain ⟨hη₁_pos, hη₁_lt, _⟩ := hη₁_mem hε
    have hwL_pos : 0 < 1 - η₁ ε := by linarith [hη₁_mem hε]
    have hwL_eq : φ (1 - η₁ ε) = x - ε := hφ_wL hε
    have hwR_eq : φ (1 + η₂ ε) = x + ε := hφ_wR hε
    have himL : φ '' Ioo (0 : ℝ) (1 - η₁ ε) = Ioo a (x - ε) := by
      ext y; simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
        have hya : a < φ w := by
          have : 0 < φ w - a := by rw [hφ_sub_a hw0.le]; positivity
          linarith
        exact ⟨hya, hwL_eq ▸ hφ_mono hw0.le hwL_pos.le hw1⟩
      · rintro ⟨hya, hyx⟩
        have hyb : y < b := by linarith [hε.1]
        refine ⟨ψ y, ⟨?_, ?_⟩, hφψ hyb⟩
        · dsimp [ψ]; exact div_pos (mul_pos hq (sub_pos.mpr hya)) (mul_pos hp (sub_pos.mpr hyb))
        · by_contra hge
          push Not at hge
          have hle := hφ_mono.le_iff_le hwL_pos.le (hψ_nonneg hya.le hyb) |>.mpr hge
          rw [hwL_eq, hφψ hyb] at hle; linarith
    have himR : φ '' Ioi (1 + η₂ ε) = Ioo (x + ε) b := by
      ext y; simp only [mem_image, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_nn : 0 ≤ w := by linarith
        have hyb : φ w < b := by
          have : 0 < b - φ w := by rw [hφ_b_sub hw_nn]; positivity
          linarith
        have hη₂_nn : 0 ≤ 1 + η₂ ε := add_nonneg zero_le_one (hη₁_pos.trans hη₁_lt).le
        exact ⟨hwR_eq ▸ hφ_mono hη₂_nn hw_nn hw, hyb⟩
      · rintro ⟨hyx, hyb⟩
        have hay : a < y := by linarith [hε.1]
        refine ⟨ψ y, ?_, hφψ hyb⟩
        by_contra hle
        push Not at hle
        have hη₂_nn : 0 ≤ 1 + η₂ ε := add_nonneg zero_le_one (hη₁_pos.trans hη₁_lt).le
        have hle' := hφ_mono.le_iff_le (hψ_nonneg hay.le hyb) hη₂_nn |>.mpr hle
        rw [hwR_eq, hφψ hyb] at hle'; linarith
    have hL : ∫ y in a..(x - ε), lpEigenfun a b α y / ((y : ℂ) - x) =
        lpEigenfun a b α x * ∫ w in (0 : ℝ)..(1 - η₁ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1) := by
      have hε_p : ε < (x - a) / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
      rw [intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, ← himL,
        MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
          measurableSet_Ioo
          (fun w (hw : w ∈ Ioo (0 : ℝ) (1 - η₁ ε)) ↦ (hφ_deriv hw.1.le).hasDerivWithinAt)
          ((hφ_mono.mono fun _ (hw : _ ∈ Ioo (0 : ℝ) (1 - η₁ ε)) ↦ hw.1.le).monotoneOn)]
      have hcongr : (∫ w in Ioo (0 : ℝ) (1 - η₁ ε),
            φ' w • (lpEigenfun a b α (φ w) / ((φ w : ℂ) - x))) =
          ∫ w in Ioo (0 : ℝ) (1 - η₁ ε),
            lpEigenfun a b α x * ((w : ℂ) ^ (-α) / ((w : ℂ) - 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
        rw [Complex.real_smul]; exact h_integrand_eq hw.1 (by linarith [hw.2])
      rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hwL_pos.le]
    have hR : ∫ y in (x + ε)..b, lpEigenfun a b α y / ((y : ℂ) - x) =
        lpEigenfun a b α x * ∫ w in Ioi (1 + η₂ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1) := by
      have hε_q : ε < (b - x) / 2 :=
        lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
      rw [intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, ← himR,
        MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
          measurableSet_Ioi
          (fun w (hw : w ∈ Ioi (1 + η₂ ε)) ↦
            (hφ_deriv (by linarith [mem_Ioi.mp hw, hη₁_pos, hη₁_lt])).hasDerivWithinAt)
          ((hφ_mono.mono fun w (hw : w ∈ Ioi (1 + η₂ ε)) ↦
            (show 0 ≤ w by linarith [mem_Ioi.mp hw, hη₁_pos, hη₁_lt])).monotoneOn)]
      have hcongr : (∫ w in Ioi (1 + η₂ ε),
            φ' w • (lpEigenfun a b α (φ w) / ((φ w : ℂ) - x))) =
          ∫ w in Ioi (1 + η₂ ε),
            lpEigenfun a b α x * ((w : ℂ) ^ (-α) / ((w : ℂ) - 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
        rw [Complex.real_smul]
        exact h_integrand_eq (by linarith [mem_Ioi.mp hw, hη₁_pos, hη₁_lt])
          (by linarith [mem_Ioi.mp hw, hη₁_pos, hη₁_lt])
      rw [hcongr, integral_const_mul]
    have hfull_int := hint_tail hη₁_pos
    have hsplit_tail : ∫ w in Ioi (1 + η₁ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1) =
        (∫ w in Ioc (1 + η₁ ε) (1 + η₂ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) +
          (∫ w in Ioi (1 + η₂ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) := by
      have hη_le : 1 + η₁ ε ≤ 1 + η₂ ε := add_le_add_right hη₁_lt.le 1
      rw [← Ioc_union_Ioi_eq_Ioi hη_le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hfull_int.mono_set Ioc_subset_Ioi_self)
          (hfull_int.mono_set (Ioi_subset_Ioi (by linarith)))]
    rw [hL, hR, hsplit_tail]
    ring
  have hη₁_tend : Tendsto η₁ (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt η₁ 0 :=
        (continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
          (by simp [hp.ne', hq.ne'])
      have h0' : η₁ 0 = 0 := by simp [η₁]
      simpa [h0'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      dsimp [η₁]
      exact div_pos (mul_pos hba hε) (mul_pos hp (add_pos hq (mem_Ioi.mp hε)))
  have h_pv_main : Tendsto (fun ε : ℝ ↦
        (∫ w in (0 : ℝ)..(1 - η₁ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) +
          (∫ w in Ioi (1 + η₁ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.pi * Complex.cot (Real.pi * α))) :=
    (pv_rpow_div_sub_one h0 h1).comp hη₁_tend
  have h_gap_lim : Tendsto (fun ε : ℝ ↦
        ∫ w in Ioc (1 + η₁ ε) (1 + η₂ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
        ‖∫ w in Ioc (1 + η₁ ε) (1 + η₂ ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)‖ ≤
          (4 / q) * ε := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hε0 : 0 < ε := hε.1
      have hεq : ε < q / 2 := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨hη₁_pos, _, _⟩ := hη₁_mem hε
      have hpt : ∀ w ∈ Ioc (1 + η₁ ε) (1 + η₂ ε),
          ‖(w : ℂ) ^ (-α) / ((w : ℂ) - 1)‖ ≤ (η₁ ε)⁻¹ := by
        intro w hw
        have hw1 : 1 < w := by linarith [hw.1]
        have hden_pos : 0 < w - 1 := by linarith
        have hden_ge : η₁ ε < w - 1 := by linarith [hw.1]
        have hden_eq : ‖(w : ℂ) - 1‖ = w - 1 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg hden_pos.le]
        have hnum_le : ‖(w : ℂ) ^ (-α)‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos hw1.le (by linarith)
        rw [norm_div, hden_eq]
        exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
          (by simpa [one_div] using inv_anti₀ hη₁_pos hden_ge.le)
      have hnorm_int := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (s := Ioc (1 + η₁ ε) (1 + η₂ ε)) (C := (η₁ ε)⁻¹) (measure_Ioc_lt_top (μ := volume)) hpt
      rw [Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [(hη₁_mem hε).2.1])] at hnorm_int
      have hgap_eq : (η₁ ε)⁻¹ * ((1 + η₂ ε) - (1 + η₁ ε)) = 2 * ε / (q - ε) := by
        dsimp [η₁, η₂]
        have hqm : q - ε ≠ 0 := by linarith
        have hqp : q + ε ≠ 0 := by linarith
        field_simp [hba.ne', hε0.ne', hp.ne', hqm, hqp]; ring
      have hle_q : 2 * ε / (q - ε) ≤ (4 / q) * ε := by
        rw [div_le_iff₀ (by linarith)]
        have : (q / 2 : ℝ) < q - ε := by linarith
        calc 2 * ε = (4 / q) * ε * (q / 2) := by field_simp [hq.ne']; ring
          _ ≤ (4 / q) * ε * (q - ε) := mul_le_mul_of_nonneg_left this.le (by positivity)
      exact hnorm_int.trans (hgap_eq ▸ hle_q)
    have h4lim : Tendsto (fun ε : ℝ ↦ (4 / q) * ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have h0' : Tendsto (fun ε : ℝ ↦ (4 / q) * ε) (𝓝 0) (𝓝 ((4 / q) * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at h0'
      exact tendsto_nhdsWithin_of_tendsto_nhds h0'
    exact squeeze_zero_norm' (by
      filter_upwards [hbd] with ε hε; simpa [Real.norm_of_nonneg (norm_nonneg _)] using hε)
      h4lim
  have hsub := (h_pv_main.sub h_gap_lim).const_mul (lpEigenfun a b α x)
  rw [sub_zero] at hsub
  exact hsub.congr' (Filter.EventuallyEq.symm hev_eq)

/-- Eigenfunction action for `lpEigenfun` (Section 2.2 ): for $a < b$,
$0 < \mathrm{Re}\,\alpha < 1$, and $x \in (a, b)$,
$(A_\Omega u)(x) = -i \cot(\pi\alpha)\,u(x)$ where
$u(x) = (x - a)^{-\alpha}(b - x)^{\alpha - 1}$. -/
theorem finiteHilbertApply_lpEigenfun {a b : ℝ} (hab : a < b) {α : ℂ}
    (h0 : 0 < α.re) (h1 : α.re < 1) {x : ℝ} (hx : x ∈ Ioo a b) :
    finiteHilbertApply a b (lpEigenfun a b α) x =
      (-Complex.I * Complex.cot (Real.pi * α)) * lpEigenfun a b α x := by
  rw [finiteHilbertApply_def, cauchyPV_def,
    (tendsto_cauchyPV_lpEigenfun hab h0 h1 hx).limUnder_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [Complex.I_ne_zero, hpi]
  linear_combination Complex.cot (Real.pi * α) * lpEigenfun a b α x * Complex.I_sq

/-- Homogeneous singular integral eigenvalue equation $(\lambda I - A_\Omega) u = 0$ on
$(a, b)$ for `lpEigenfun a b α` when $\lambda = -i\cot(\pi\alpha)$ and
$0 < \mathrm{Re}\,\alpha < 1$. -/
theorem lpEigenfun_satisfies_sie {a b : ℝ} (hab : a < b) {α : ℂ}
    (h0 : 0 < α.re) (h1 : α.re < 1) {lam : ℂ}
    (hlam : lam = -Complex.I * Complex.cot (Real.pi * α)) {x : ℝ} (hx : x ∈ Ioo a b) :
    lam * lpEigenfun a b α x - finiteHilbertApply a b (lpEigenfun a b α) x = 0 := by
  rw [finiteHilbertApply_lpEigenfun hab h0 h1 hx, ← hlam, sub_self]

/-- Cayley-parametrized homogeneous SIE on $(a, b)$: if $\frac{\lambda + 1}{\lambda - 1} =
e^{2\pi i \alpha}$ with $\lambda \ne 1$ and $0 < \mathrm{Re}\,\alpha < 1$, then
$(\lambda I - A_\Omega) u = 0$ pointwise on $(a, b)$ for `lpEigenfun a b α`. -/
theorem lpEigenfun_satisfies_sie_of_cayley {a b : ℝ} (hab : a < b) {lam α : ℂ}
    (hlam1 : lam ≠ 1) (h0 : 0 < α.re) (h1 : α.re < 1)
    (hcayley : (lam + 1) / (lam - 1) = Complex.exp (2 * Real.pi * Complex.I * α))
    {x : ℝ} (hx : x ∈ Ioo a b) :
    lam * lpEigenfun a b α x - finiteHilbertApply a b (lpEigenfun a b α) x = 0 := by
  have hsin := sin_pi_mul_ne_zero_of_re_Ioo h0 h1
  have hlam := (eq_neg_I_mul_cot_iff hlam1 hsin).mp hcayley
  exact lpEigenfun_satisfies_sie hab h0 h1 hlam hx

/-- Proportionality identity expressing `genEigenfun a b ξ x` on `(a, b)` as a constant
multiple of `lpEigenfun a b (1/2 - i γ) x` with
$\gamma = \frac{1}{2\pi}\log\frac{\xi + 1}{1 - \xi}$. -/
theorem genEigenfun_eq_mul_lpEigenfun {a b ξ x : ℝ} (hx : x ∈ Ioo a b) :
    genEigenfun a b ξ x =
      (((1 / Real.pi) * Real.sqrt ((b - a) / 2) : ℝ) : ℂ) *
        lpEigenfun a b ((1 / 2 : ℂ) -
          Complex.I * ((Real.log ((ξ + 1) / (1 - ξ)) / (2 * Real.pi) : ℝ) : ℂ)) x := by
  set γ : ℝ := Real.log ((ξ + 1) / (1 - ξ)) / (2 * Real.pi)
  set α : ℂ := (1 / 2 : ℂ) - Complex.I * (γ : ℂ)
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hba : 0 < b - a := sub_pos.mpr (hx.1.trans hx.2)
  have hxaC : ((x - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxa.ne'
  have hbxC : ((b - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbx.ne'
  have hcpow_split :
      lpEigenfun a b α x =
        (((x - a) ^ (-1 / 2 : ℝ) * (b - x) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (γ : ℂ) * ((Real.log ((x - a) / (b - x)) : ℝ) : ℂ)) := by
    rw [lpEigenfun_def,
      Complex.cpow_def_of_ne_zero hxaC, Complex.cpow_def_of_ne_zero hbxC,
      ← Complex.exp_add, ← Complex.ofReal_log hxa.le, ← Complex.ofReal_log hbx.le]
    have hlog_div : (Real.log ((x - a) / (b - x)) : ℝ) = Real.log (x - a) - Real.log (b - x) :=
      Real.log_div hxa.ne' hbx.ne'
    have hrpow_a : ((x - a) ^ (-1 / 2 : ℝ) : ℝ) = Real.exp ((-1 / 2 : ℝ) * Real.log (x - a)) := by
      rw [Real.rpow_def_of_pos hxa, mul_comm]
    have hrpow_b : ((b - x) ^ (-1 / 2 : ℝ) : ℝ) = Real.exp ((-1 / 2 : ℝ) * Real.log (b - x)) := by
      rw [Real.rpow_def_of_pos hbx, mul_comm]
    rw [hrpow_a, hrpow_b, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add, hlog_div]
    congr 1; simp only [α]; push_cast; ring
  have hsqrt_eq :
      1 / Real.pi * Real.sqrt ((b - a) / (2 * (x - a) * (b - x))) =
        ((1 / Real.pi) * Real.sqrt ((b - a) / 2)) *
          ((x - a) ^ (-1 / 2 : ℝ) * (b - x) ^ (-1 / 2 : ℝ)) := by
    have hsplit_div : (b - a) / (2 * (x - a) * (b - x)) =
        ((b - a) / 2) * ((x - a)⁻¹ * (b - x)⁻¹) := by
      field_simp [hxa.ne', hbx.ne']
    rw [hsplit_div, Real.sqrt_mul (by linarith),
      Real.sqrt_mul (inv_nonneg.mpr hxa.le),
      Real.sqrt_eq_rpow (x - a)⁻¹, Real.sqrt_eq_rpow (b - x)⁻¹,
      Real.inv_rpow hxa.le, Real.inv_rpow hbx.le,
      ← Real.rpow_neg hxa.le, ← Real.rpow_neg hbx.le]
    ring_nf
  have hexp_arg :
      Complex.I / (2 * Real.pi) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
          (Real.log ((x - a) / (b - x)) : ℂ) =
        Complex.I * (γ : ℂ) * ((Real.log ((x - a) / (b - x)) : ℝ) : ℂ) := by
    dsimp [γ]; push_cast; ring
  rw [genEigenfun_def, hcpow_split, hsqrt_eq, hexp_arg]
  push_cast; ring

/-- Principal-value limit for `genEigenfun` (Section 2.2 ): for $\xi \in (-1, 1)$
and $x \in (a, b)$,
$\mathrm{p.v.}\int_a^b \frac{g_\xi(y)}{y - x}\,dy = i\pi\,\xi\,g_\xi(x)$. -/
theorem tendsto_cauchyPV_genEigenfun {a b ξ x : ℝ} (hξ1 : -1 < ξ) (hξ2 : ξ < 1)
    (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), genEigenfun a b ξ y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, genEigenfun a b ξ y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (Complex.I * Real.pi * ((ξ : ℂ) * genEigenfun a b ξ x))) := by
  have hab : a < b := hx.1.trans hx.2
  set γ : ℝ := Real.log ((ξ + 1) / (1 - ξ)) / (2 * Real.pi)
  set α : ℂ := (1 / 2 : ℂ) - Complex.I * (γ : ℂ)
  set c : ℂ := (((1 / Real.pi) * Real.sqrt ((b - a) / 2) : ℝ) : ℂ)
  have hα0 : 0 < α.re := by simp [α]
  have hα1 : α.re < 1 := by simp [α]; norm_num
  have hcot_eq : -Complex.I * Complex.cot (Real.pi * α) = (ξ : ℂ) := by
    have hexp_γ : Complex.exp (2 * Real.pi * Complex.I * α) =
        ((-(ξ + 1) / (1 - ξ) : ℝ) : ℂ) := by
      have hsplit : 2 * Real.pi * Complex.I * α =
          ((Real.log ((ξ + 1) / (1 - ξ)) : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
        dsimp [α, γ]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
        linear_combination -(Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * Complex.I_sq
      have hpos : 0 < (ξ + 1) / (1 - ξ) := div_pos (by linarith) (by linarith)
      rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hpos]
      push_cast; ring
    have hcayley : ((-Complex.I * Complex.cot (Real.pi * α) + 1) /
        (-Complex.I * Complex.cot (Real.pi * α) - 1)) = (ξ + 1) / (ξ - 1) := by
      rw [neg_I_mul_cot_cayley (sin_pi_mul_ne_zero_of_re_Ioo hα0 hα1), hexp_γ]
      have h1ξ : (1 - (ξ : ℂ)) ≠ 0 := by exact_mod_cast (show 1 - ξ ≠ 0 by linarith)
      have hξ1' : ((ξ : ℂ) - 1) ≠ 0 := by exact_mod_cast (show ξ - 1 ≠ 0 by linarith)
      push_cast; field_simp [h1ξ, hξ1']; ring
    have hμ1 : -Complex.I * Complex.cot (Real.pi * α) ≠ 1 :=
      (mem_circleArc_of_eq_neg_I_mul_cot (sin_pi_mul_ne_zero_of_re_Ioo hα0 hα1)).1
    have hξ1C : (ξ : ℂ) ≠ 1 := by exact_mod_cast hξ2.ne
    rw [div_eq_div_iff (sub_ne_zero.mpr hμ1) (sub_ne_zero.mpr hξ1C)] at hcayley
    have hdiff : 2 * (-Complex.I * Complex.cot (Real.pi * α) - (ξ : ℂ)) = 0 := by
      linear_combination -hcayley
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero)
  have hcongr_eps : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ y in a..(x - ε), genEigenfun a b ξ y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, genEigenfun a b ξ y / ((y : ℂ) - x)) =
      c * ((∫ y in a..(x - ε), lpEigenfun a b α y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, lpEigenfun a b α y / ((y : ℂ) - x))) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))] with ε hε
    have hεL : ε < x - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεR : ε < b - x := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hL : (∫ y in a..(x - ε), genEigenfun a b ξ y / ((y : ℂ) - x)) =
        c * ∫ y in a..(x - ε), lpEigenfun a b α y / ((y : ℂ) - x) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy_ioo : y ∈ Ioo a b := ⟨hy.1, by linarith [hy.2, hε.1, hx.2]⟩
      rw [genEigenfun_eq_mul_lpEigenfun hy_ioo]
      ring
    have hR : (∫ y in (x + ε)..b, genEigenfun a b ξ y / ((y : ℂ) - x)) =
        c * ∫ y in (x + ε)..b, lpEigenfun a b α y / ((y : ℂ) - x) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy_ioo : y ∈ Ioo a b := ⟨by linarith [hy.1, hε.1, hx.1], hy.2⟩
      rw [genEigenfun_eq_mul_lpEigenfun hy_ioo]
      ring
    rw [hL, hR]; ring
  have hlim_lp := tendsto_cauchyPV_lpEigenfun hab hα0 hα1 hx
  have hlim_gen := (hlim_lp.const_mul c).congr' (Filter.EventuallyEq.symm hcongr_eps)
  have htarget : c * (lpEigenfun a b α x * (Real.pi * Complex.cot (Real.pi * α))) =
      Complex.I * Real.pi * ((ξ : ℂ) * genEigenfun a b ξ x) := by
    have hcot' : Complex.cot (Real.pi * α) = Complex.I * (ξ : ℂ) := by
      have h : Complex.I * (-Complex.I * Complex.cot (Real.pi * α)) = Complex.I * (ξ : ℂ) :=
        congrArg (Complex.I * ·) hcot_eq
      linear_combination h + Complex.cot (Real.pi * α) * Complex.I_sq
    rw [hcot', genEigenfun_eq_mul_lpEigenfun hx]
    change c * (lpEigenfun a b α x * (Real.pi * (Complex.I * (ξ : ℂ)))) =
      Complex.I * Real.pi * ((ξ : ℂ) * (c * lpEigenfun a b α x))
    ring
  rwa [htarget] at hlim_gen

/-- Pointwise generalized eigenfunction action $(A_\Omega g_\xi)(x) = \xi\,g_\xi(x)$ for
$\xi \in (-1, 1)$ and $x \in (a, b)$ (Section 2.2 ). -/
theorem finiteHilbertApply_genEigenfun {a b ξ x : ℝ} (hξ1 : -1 < ξ) (hξ2 : ξ < 1)
    (hx : x ∈ Ioo a b) :
    finiteHilbertApply a b (genEigenfun a b ξ) x = (ξ : ℂ) * genEigenfun a b ξ x := by
  rw [finiteHilbertApply_def, cauchyPV_def,
    (tendsto_cauchyPV_genEigenfun hξ1 hξ2 hx).limUnder_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [Complex.I_ne_zero, hpi]

/-- For $1 \le p < \infty$ and $\xi \in (-1, 1)$, the generalized eigenfunction $g_\xi$ belongs to
$L^p(a, b)$ if and only if $p < 2$, and satisfies $(A_\Omega g_\xi)(x) = \xi\,g_\xi(x)$ for
every $x \in (a, b)$ (Section 2.2 ). -/
theorem genEigenfun_memLp_and_eigen {a b ξ : ℝ} (hab : a < b) (hξ1 : -1 < ξ) (hξ2 : ξ < 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    (MemLp (genEigenfun a b ξ) p (volume.restrict (Ioo a b)) ↔ p < 2) ∧
      ∀ x ∈ Ioo a b,
        finiteHilbertApply a b (genEigenfun a b ξ) x = (ξ : ℂ) * genEigenfun a b ξ x := by
  refine ⟨?_, fun x hx ↦ finiteHilbertApply_genEigenfun hξ1 hξ2 hx⟩
  set γ : ℝ := Real.log ((ξ + 1) / (1 - ξ)) / (2 * Real.pi)
  set α : ℂ := (1 / 2 : ℂ) - Complex.I * (γ : ℂ)
  set c : ℂ := (((1 / Real.pi) * Real.sqrt ((b - a) / 2) : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by
    have hpos : 0 < (1 / Real.pi) * Real.sqrt ((b - a) / 2) :=
      mul_pos (one_div_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr (by linarith))
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hae : genEigenfun a b ξ =ᵐ[volume.restrict (Ioo a b)] (c • lpEigenfun a b α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact genEigenfun_eq_mul_lpEigenfun hx
  have hmem_iff : MemLp (genEigenfun a b ξ) p (volume.restrict (Ioo a b)) ↔
      MemLp (lpEigenfun a b α) p (volume.restrict (Ioo a b)) := by
    constructor
    · intro h
      have h1 : MemLp (c⁻¹ • genEigenfun a b ξ) p (volume.restrict (Ioo a b)) := h.const_smul c⁻¹
      refine MeasureTheory.MemLp.ae_eq ?_ h1
      filter_upwards [hae] with x hx
      rw [Pi.smul_apply, smul_eq_mul, hx, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc_ne]
    · intro h
      exact MeasureTheory.MemLp.ae_eq hae.symm (h.const_smul c)
  rw [hmem_iff, memLp_lpEigenfun_iff hab hp1 hp_top α]
  have hre : α.re = 1 / 2 := by simp [α]
  rw [hre]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp_top
  have hp_lt_iff : p < 2 ↔ p.toReal < 2 := by
    rw [← ENNReal.toReal_ofNat (n := 2)]
    exact (ENNReal.toReal_lt_toReal hp_top (by norm_num)).symm
  rw [hp_lt_iff]
  constructor
  · rintro ⟨_, h2⟩
    have hmul := (lt_div_iff₀ hp_pos).mp h2
    linarith
  · intro hp2
    exact ⟨by linarith [one_div_lt_one_div_of_lt hp_pos hp2],
      one_div_lt_one_div_of_lt hp_pos hp2⟩

end Papers.arxiv_2303_13693
