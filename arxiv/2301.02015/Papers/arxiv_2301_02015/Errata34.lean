module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.ErrataBase
public import Papers.arxiv_2301_02015.HyperbolicScaling
public import Papers.arxiv_2301_02015.LRNDScaling
public import Papers.arxiv_2301_02015.Realization
public import Papers.arxiv_2301_02015.WitnessesAndRemarks

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Counterexamples for Source-Paper Discrepancies (Notes 3--4) in `arXiv:2301.02015`

Constructs compiling counterexamples on concrete `canonicalLinearRandomField2D` realizations over
`canonicalGaussMeasure` refuting the remaining two literal discrepancies in Donatas Surgailis,
*Scaling transition for singular linear random fields on $\mathbb{Z}^2$: spectral approach*
(`arXiv:2301.02015`):

3. **Erratum 3** (Theorem 3, `\label{thmGaussLRND}`, TeX line 1578): refutes Theorem 3 under the
   critical typo $\upsilon_1 + \upsilon_2/\upsilon_1 \ne 1$ (counterexample at
   $\upsilon_1 = \upsilon_2 = \mu = 1/2$), when $\upsilon_2 = 1$ with $\gamma < \gamma_0$
   (counterexample at $\upsilon_1 = 2, \upsilon_2 = 1$), and without the off-origin axis-decay
   bound $f(\mathbf{u}) \le M |u_2|^\mu$ (counterexample via a bump near $(\pm 2, 0)$).
4. **Erratum 4** (`\eqref{fhyp}`--`\eqref{Lhyp}` and Theorem 4, `\label{farimaLM}`, TeX lines
   1726--1805): shows that `\eqref{fhyp}` without an off-origin axis-domination hypothesis away
   from $\mathbf{0}$ permits an even continuous bump near $(\pm 2, 0)$ preserving `(5.8)`--`(5.9)`
   while violating `bdd_axes` and causing `scaledCov` under `hypNorm` to diverge polynomially
   ($\ge \frac{1}{512}\lambda^{1/2} \to \infty$), refuting `TendstoFDD`.

## Main declarations
- `erratum3_crit_typo_counterexample`, `erratum3_v2_eq_one_counterexample`,
  `erratum3_axis_decay_counterexample`
- `erratum4_hyp_axis_decay_counterexample`

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: lines 1578, 1726--1805.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

local instance instIsProbabilityMeasureCanonicalGaussErrata34 :
    IsProbabilityMeasure canonicalGaussMeasure :=
  isProbabilityMeasure_canonicalGaussMeasure

private lemma anisoRadial_continuous_errata34 (v₁ v₂ : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Continuous (anisoRadial v₁ v₂) := by
  have h : anisoRadial v₁ v₂ = fun x : ℝ × ℝ ↦ |x.1| ^ v₁ + |x.2| ^ v₂ :=
    funext (anisoRadial_def _ _)
  rw [h]
  exact ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hv₁.le).add
    ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂.le)

private lemma witnessLRNDL_measurable_errata (v₁ v₂ mu : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Measurable (witnessLRNDL v₁ v₂ mu) := by
  have h : witnessLRNDL v₁ v₂ mu =
      fun u : ℝ × ℝ ↦ (|u.2| / (anisoRadial v₁ v₂ u) ^ (1 / v₂)) ^ mu :=
    funext (witnessLRNDL_def v₁ v₂ mu)
  rw [h]
  exact ((continuous_abs.comp continuous_snd).measurable.div
    ((anisoRadial_continuous_errata34 v₁ v₂ hv₁ hv₂).measurable.pow_const _)).pow_const _

private lemma witnessLRNDF_nonneg_errata (v₁ v₂ mu : ℝ) (u : ℝ × ℝ) :
    0 ≤ witnessLRNDF v₁ v₂ mu u := by
  rw [witnessLRNDF_def, witnessLRNDL_def]
  exact div_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (anisoRadial_nonneg v₁ v₂ u) _)) _) (anisoRadial_nonneg v₁ v₂ u)

private lemma witnessLRNDF_integrable_errata {v₁ v₂ mu : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hup : 1 < anisoOrder v₁ v₂) (hmu : 0 ≤ mu) :
    IntegrableOn (witnessLRNDF v₁ v₂ mu) piBox volume := by
  have hf_meas : AEStronglyMeasurable (witnessLRNDF v₁ v₂ mu) (volume.restrict piBox) := by
    have h : witnessLRNDF v₁ v₂ mu =
        fun u : ℝ × ℝ ↦ witnessLRNDL v₁ v₂ mu u / anisoRadial v₁ v₂ u :=
      funext (witnessLRNDF_def v₁ v₂ mu)
    rw [h]
    exact ((witnessLRNDL_measurable_errata v₁ v₂ mu hv₁ hv₂).div
      (anisoRadial_continuous_errata34 v₁ v₂ hv₁ hv₂).measurable).aestronglyMeasurable
  exact integrableOn_piBox_of_le_anisoRadial_inv hv₁ hv₂ hup hf_meas
    (witnessLRNDF_nonneg_errata v₁ v₂ mu) fun u _ ↦ by
      rw [witnessLRNDF_def, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u))
        (witnessLRNDL_le_one hv₂ hmu u)

private lemma witnessLRNDF_even_errata (v₁ v₂ mu : ℝ) :
    ∀ u ∈ piBox, witnessLRNDF v₁ v₂ mu (-u.1, -u.2) = witnessLRNDF v₁ v₂ mu u := fun u _ ↦ by
  simp [witnessLRNDF_def, witnessLRNDL_def, anisoRadial_def, abs_neg]

private lemma not_tendstoFDD_lrndNorm_of_scaledCov_atTop
    {v₁ v₂ mu gamma : ℝ} (hgamma : 0 < gamma)
    {f : ℝ × ℝ → ℝ} (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume)
    (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u) (x : PosQuad)
    (hdiv : Tendsto
      (fun lam ↦ scaledCov (canonicalLinearRandomField2D f hf_nn hf_int hf_even).f
        (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma x x)
      atTop atTop) :
    ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (V : PosQuad → Ω' → ℝ),
      ¬ TendstoFDD
        (fun lam y ω ↦ (lrndNorm v₁ v₂ mu gamma lam)⁻¹ *
          partialSum (canonicalLinearRandomField2D f hf_nn hf_int hf_even).X lam gamma y ω)
        canonicalGaussMeasure V P' := by
  have hd_ne : ∀ᶠ lam in atTop, lrndNorm v₁ v₂ mu gamma lam ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
      rw [lrndNorm_def]; exact (Real.rpow_pos_of_pos hlam _).ne'
  exact not_tendstoFDD_of_scaledCov_tendsto_atTop f hf_nn hf_int hf_even hgamma hd_ne x
    (by simpa only [canonicalLinearRandomField2D_f] using hdiv)

private lemma tentBump_nonneg (u : ℝ × ℝ) :
    0 ≤ max 0 (1 - 2 * |(|u.1| - 2)|) * max 0 (1 - 2 * |u.2|) :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

private lemma tentBump_le_one (u : ℝ × ℝ) :
    max 0 (1 - 2 * |(|u.1| - 2)|) * max 0 (1 - 2 * |u.2|) ≤ 1 := by
  have h1 : max 0 (1 - 2 * |(|u.1| - 2)|) ≤ 1 :=
    max_le zero_le_one (by linarith [abs_nonneg (|u.1| - 2)])
  have h2 : max 0 (1 - 2 * |u.2|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg u.2])
  exact (mul_le_of_le_one_left (le_max_left _ _) h1).trans h2

private lemma tentBump_continuous :
    Continuous (fun u : ℝ × ℝ ↦ max 0 (1 - 2 * |(|u.1| - 2)|) * max 0 (1 - 2 * |u.2|)) :=
  (continuous_const.max (continuous_const.sub (continuous_const.mul
    ((continuous_abs.comp continuous_fst).sub continuous_const |>.abs)))).mul
    (continuous_const.max (continuous_const.sub (continuous_const.mul
      (continuous_abs.comp continuous_snd))))

private lemma tentBump_zero_of_dist_lt_one {x : ℝ × ℝ} (hx : dist x (0, 0) < 1) :
    max 0 (1 - 2 * |(|x.1| - 2)|) * max 0 (1 - 2 * |x.2|) = 0 := by
  have hx1 : |x.1| < 1 := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero] at hx
    exact lt_of_le_of_lt (le_max_left _ _) hx
  have hle : 1 - 2 * |(|x.1| - 2)| ≤ 0 := by
    have : 1 ≤ |(|x.1| - 2)| := by rw [le_abs]; right; linarith [hx1]
    linarith
  rw [max_eq_left hle, zero_mul]

private lemma tentBump_ge_quarter {u₁ u₂ : ℝ} (h1l : 7 / 4 ≤ u₁) (h1r : u₁ ≤ 9 / 4)
    (h2l : 0 ≤ u₂) (h2r : u₂ ≤ 1 / 4) :
    (1 / 4 : ℝ) ≤ max 0 (1 - 2 * |(|u₁| - 2)|) * max 0 (1 - 2 * |u₂|) := by
  have hu1_abs : |u₁| = u₁ := abs_of_pos (by linarith)
  have hb1 : (1 / 2 : ℝ) ≤ max 0 (1 - 2 * |(|u₁| - 2)|) := by
    rw [hu1_abs]
    have habs : |u₁ - 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact le_trans (by linarith) (le_max_right _ _)
  have hb2 : (1 / 2 : ℝ) ≤ max 0 (1 - 2 * |u₂|) := by
    rw [abs_of_nonneg h2l]
    exact le_trans (by linarith) (le_max_right _ _)
  exact (by norm_num : (1 / 4 : ℝ) = (1 / 2) * (1 / 2)) ▸
    mul_le_mul hb1 hb2 (by positivity) (le_max_left _ _)

private lemma scaledCov_tentBump_box_ge {f : ℝ × ℝ → ℝ} (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (d : ℝ → ℝ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam8 : 8 ≤ lam)
    (hf_box : ∀ u₁ ∈ Set.Icc (7 / 4 : ℝ) (9 / 4),
      ∀ u₂ ∈ Set.Icc (0 : ℝ) (lam ^ (-(k : ℝ))), (1 / 4 : ℝ) ≤ f (u₁, u₂)) :
    d lam (k : ℝ) ^ (-2 : ℤ) * ((1 / 512 : ℝ) * lam ^ k) ≤
      scaledCov f d lam (k : ℝ)
        (mkPosQuad 1 1 zero_lt_one zero_lt_one) (mkPosQuad 1 1 zero_lt_one zero_lt_one) := by
  let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
  have hlam_pos : 0 < lam := by linarith
  have hlam_mk_pos : 0 < lam ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hlam_pos _
  have hlam_mk_eq : lam ^ (-(k : ℝ)) = (lam ^ k)⁻¹ := by
    rw [Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
  have hmk_le : lam ^ (-(k : ℝ)) ≤ 1 / 4 := by
    rw [hlam_mk_eq, inv_le_iff_one_le_mul₀ (by positivity)]
    have h8k : (8 : ℝ) ^ 1 ≤ lam ^ k :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hk).trans
        (pow_le_pow_left₀ (by norm_num) hlam8 k)
    linarith
  have h1_sub : Set.Icc (7 / 4 : ℝ) (9 / 4) ⊆ Set.Icc (-Real.pi) Real.pi := fun u hu ↦
    ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_gt_three]⟩
  have h2_sub : Set.Icc (0 : ℝ) (lam ^ (-(k : ℝ))) ⊆ Set.Icc (-Real.pi) Real.pi := fun u hu ↦
    ⟨by linarith [hu.1, Real.pi_pos],
      hu.2.trans (hmk_le.trans (by linarith [Real.pi_gt_three]))⟩
  let n₁ := ⌊lam * one.1.1⌋.toNat
  let n₂ := ⌊lam ^ (k : ℝ) * one.1.2⌋.toNat
  have hn1_ge8 : 8 ≤ n₁ := by
    have h0 : (0 : ℤ) ≤ ⌊lam⌋ := Int.floor_nonneg.mpr hlam_pos.le
    have hle : (8 : ℤ) ≤ ⌊lam⌋ := Int.le_floor.mpr (by exact_mod_cast hlam8)
    have hcast : (n₁ : ℤ) = ⌊lam⌋ := by
      dsimp only [n₁, one, mkPosQuad_fst]
      rw [mul_one, Int.toNat_of_nonneg h0]
    exact_mod_cast hcast ▸ hle
  have hn2_cast : (n₂ : ℝ) = (⌊lam ^ k⌋ : ℝ) := by
    have h0 : (0 : ℤ) ≤ ⌊lam ^ k⌋ := Int.floor_nonneg.mpr (pow_nonneg hlam_pos.le k)
    dsimp only [n₂, one, mkPosQuad_snd]
    rw [mul_one, Real.rpow_natCast, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have h8_k : (8 : ℝ) ^ k ≤ lam ^ k := pow_le_pow_left₀ (by norm_num) hlam8 k
  have h8_ge8 : (8 : ℝ) ≤ (8 : ℝ) ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hk
  have hn2_ge : lam ^ k / 2 ≤ (n₂ : ℝ) := by
    rw [hn2_cast]
    linarith [Int.sub_one_lt_floor (lam ^ k)]
  have hn2_pos1 : 1 ≤ n₂ := by
    have : (1 : ℝ) ≤ (n₂ : ℝ) := by linarith
    exact_mod_cast this
  have hn2_le : (n₂ : ℝ) ≤ lam ^ k := by
    rw [hn2_cast]
    exact Int.floor_le _
  let g₁ : ℝ → ℝ := fun u₁ ↦ (1 / 2 : ℝ) * Complex.normSq (dirichletSum n₁ u₁)
  let g₂ : ℝ → ℝ := fun _ ↦ lam ^ (2 * k) / 32
  have hg1_int : IntegrableOn g₁ (Set.Icc (7 / 4 : ℝ) (9 / 4)) volume := by
    have hD_cont : Continuous (dirichletSum n₁) := by
      rw [show dirichletSum n₁ = fun u : ℝ ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n₁,
          Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) from funext (dirichletSum_def n₁)]
      fun_prop
    exact (continuous_const.mul
      (Complex.continuous_normSq.comp hD_cont)).continuousOn.integrableOn_Icc
  have hg2_int : IntegrableOn g₂ (Set.Icc (0 : ℝ) (lam ^ (-(k : ℝ)))) volume :=
    continuousOn_const.integrableOn_Icc
  have hpt : ∀ u₁ ∈ Set.Icc (7 / 4 : ℝ) (9 / 4),
      ∀ u₂ ∈ Set.Icc (0 : ℝ) (lam ^ (-(k : ℝ))),
      g₁ u₁ * g₂ u₂ ≤
        Complex.normSq (dirichletSum n₁ u₁) * Complex.normSq (dirichletSum n₂ u₂) *
          f (u₁, u₂) := by
    intro u₁ hu₁ u₂ hu₂
    have hD2 : lam ^ (2 * k) / 16 ≤ Complex.normSq (dirichletSum n₂ u₂) := by
      have hmul2 : (n₂ : ℝ) * u₂ ≤ 1 := by
        calc (n₂ : ℝ) * u₂ ≤ lam ^ k * lam ^ (-(k : ℝ)) :=
              mul_le_mul hn2_le hu₂.2 hu₂.1 (pow_nonneg hlam_pos.le k)
          _ = 1 := by rw [hlam_mk_eq, mul_inv_cancel₀ (pow_pos hlam_pos k).ne']
      have hb2 := normSq_dirichletSum_ge_of_mul_le_one hn2_pos1 hu₂.1 hmul2
      have hsq : lam ^ (2 * k) / 16 ≤ ((n₂ : ℝ) / 2) ^ 2 := by
        have : lam ^ k / 4 ≤ (n₂ : ℝ) / 2 := by linarith
        calc lam ^ (2 * k) / 16 = (lam ^ k / 4) ^ 2 := by rw [div_pow, ← pow_mul]; ring
          _ ≤ ((n₂ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      exact hsq.trans hb2
    have hf_ge : (1 / 4 : ℝ) ≤ f (u₁, u₂) := hf_box u₁ hu₁ u₂ hu₂
    calc g₁ u₁ * g₂ u₂
          = Complex.normSq (dirichletSum n₁ u₁) * (lam ^ (2 * k) / 16) * (1 / 4 : ℝ) := by
              dsimp only [g₁, g₂]; ring
      _ ≤ (Complex.normSq (dirichletSum n₁ u₁) * Complex.normSq (dirichletSum n₂ u₂)) *
            f (u₁, u₂) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD2 (Complex.normSq_nonneg _)) hf_ge
            (by positivity) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have hbox := le_scaledCov_self_of_prod_Icc hf_nn hf_int d lam (k : ℝ) one h1_sub h2_sub
    hg1_int hg2_int (by simpa only [n₁, n₂] using hpt)
  have hint1 : (1 / 16 : ℝ) ≤ ∫ u₁ in Set.Icc (7 / 4 : ℝ) (9 / 4), g₁ u₁ := by
    dsimp only [g₁]
    rw [integral_const_mul]
    linarith [integral_normSq_dirichletSum_Icc_ge hn1_ge8]
  have hint2 : ∫ u₂ in Set.Icc (0 : ℝ) (lam ^ (-(k : ℝ))), g₂ u₂ = lam ^ k / 32 := by
    dsimp only [g₂]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hlam_mk_pos.le, hlam_mk_eq, mul_comm 2 k, pow_mul, sq]
    field_simp [(pow_pos hlam_pos k).ne']
  rw [hint2] at hbox
  have hd_nn : 0 ≤ d lam (k : ℝ) ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two]
    exact inv_nonneg.mpr (mul_self_nonneg _)
  have hmul_ge : d lam (k : ℝ) ^ (-2 : ℤ) * ((1 / 16 : ℝ) * (lam ^ k / 32)) ≤
      d lam (k : ℝ) ^ (-2 : ℤ) * ((∫ u₁ in Set.Icc (7 / 4) (9 / 4), g₁ u₁) * (lam ^ k / 32)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hint1 (by positivity)) hd_nn
  have heval : d lam (k : ℝ) ^ (-2 : ℤ) * ((1 / 16 : ℝ) * (lam ^ k / 32)) =
      d lam (k : ℝ) ^ (-2 : ℤ) * ((1 / 512 : ℝ) * lam ^ k) := by ring
  exact heval ▸ (hmul_ge.trans hbox)

section Erratum3

/-- **Erratum 3(a)** (Theorem 3, `\label{thmGaussLRND}`, TeX line 1578): at $\upsilon_1 = 1/2$,
$\upsilon_2 = 1/2$, $\mu = 1/2$, $\ell = 1$, $L = \mathrm{witnessLRNDL}$, and
$f = \mathrm{witnessLRNDF}$, all standing hypotheses of Theorem 3 hold including the off-origin
axis-decay bound and the literal TeX condition $\upsilon_1 + \upsilon_2/\upsilon_1 = 3/2 \ne 1$,
yet $\upsilon_1 + \mu\upsilon_1/\upsilon_2 = 1$, causing `scaledCov` under `lrndNorm` at
$\gamma = 2 > \gamma_0 = 1$ to diverge logarithmically ($\ge c \log \lambda \to \infty$) and
refuting `TendstoFDD` to any limit process. -/
theorem erratum3_crit_typo_counterexample :
    let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
    let v₁ : ℝ := 1 / 2
    let v₂ : ℝ := 1 / 2
    let mu : ℝ := 1 / 2
    let ell : ℝ := 1
    let gamma : ℝ := 2
    let L := witnessLRNDL v₁ v₂ mu
    let f := witnessLRNDF v₁ v₂ mu
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox,
      f (-u.1, -u.2) = f u), let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ _ : AssumptionFLRND2 v₁ v₂ mu ell L X.f,
        (∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
          ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) ∧
        v₁ ≠ 1 ∧ v₁ + v₂ / v₁ ≠ 1 ∧ v₁ + mu * v₁ / v₂ = 1 ∧
        lrndGamma0 v₁ v₂ < gamma ∧ Tendsto (fun lam ↦
          scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma one one) atTop atTop ∧
        (∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
          (V : PosQuad → Ω' → ℝ), ¬ TendstoFDD (fun lam x ω ↦ (lrndNorm v₁ v₂ mu gamma lam)⁻¹ *
            partialSum X.X lam gamma x ω) canonicalGaussMeasure V P') := by
  intro one v₁ v₂ mu ell gamma L f
  have ⟨hv₁, hv₂, hup, hmu0, hmu1⟩ :
      0 < v₁ ∧ 0 < v₂ ∧ 1 < anisoOrder v₁ v₂ ∧ 0 < mu ∧ mu < 1 := by
    norm_num [anisoOrder_def, v₁, v₂, mu]
  obtain ⟨hF, hf_axis⟩ := assumptionFLRND2_witnessLRND hv₁ hv₂ hup hmu0 hmu1
  have hf_nn : ∀ u, 0 ≤ f u := witnessLRNDF_nonneg_errata v₁ v₂ mu
  have hf_int : IntegrableOn f piBox volume :=
    witnessLRNDF_integrable_errata hv₁ hv₂ hup hmu0.le
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := witnessLRNDF_even_errata v₁ v₂ mu
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF' : AssumptionFLRND2 v₁ v₂ mu ell L X.f := by
    simpa only [X, canonicalLinearRandomField2D_f] using hF
  have hf_axis' : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu := by
    simpa only [X, canonicalLinearRandomField2D_f] using hf_axis
  have hH_val : lrndH v₁ v₂ mu gamma = 3 / 2 := by
    rw [lrndH_def, lrndHp1_def, lrndHp2_def]
    norm_num [v₁, v₂, mu, gamma]
  have hcov_div : Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l)
      lam gamma one one) atTop atTop := by
    have hlog_lim : Tendsto (fun lam : ℝ ↦ (1 / 4096 : ℝ) * Real.log lam) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hlog_lim
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with lam hlam4
    have hlam_pos : 0 < lam := by linarith
    have hlam2_pos : 0 < lam ^ (2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
    have hlam_m2_pos : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    have hlam_m2_eq : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
      rw [Real.rpow_neg hlam_pos.le, Real.rpow_two]
    have hm2_le_m1 : lam ^ (-2 : ℝ) ≤ lam⁻¹ := by
      rw [hlam_m2_eq]
      exact inv_anti₀ hlam_pos (by nlinarith)
    have h1_sub : Set.Icc (lam ^ (-2 : ℝ)) lam⁻¹ ⊆ Set.Icc (-Real.pi) Real.pi := fun u hu ↦
      ⟨by linarith [hu.1, Real.pi_pos],
        hu.2.trans (le_trans (inv_le_one_of_one_le₀ (by linarith))
          (by linarith [Real.pi_gt_three]))⟩
    have h2_sub : Set.Icc (lam ^ (-2 : ℝ) / 2) (lam ^ (-2 : ℝ)) ⊆
        Set.Icc (-Real.pi) Real.pi := fun u hu ↦
      ⟨by linarith [hu.1, Real.pi_pos],
        hu.2.trans (hm2_le_m1.trans (le_trans (inv_le_one_of_one_le₀ (by linarith))
          (by linarith [Real.pi_gt_three])))⟩
    let n₁ := ⌊lam * one.1.1⌋.toNat
    let n₂ := ⌊lam ^ gamma * one.1.2⌋.toNat
    have hn1_ge : lam / 2 ≤ (n₁ : ℝ) := by
      have hfl : lam - 1 < (⌊lam⌋ : ℝ) := Int.sub_one_lt_floor lam
      have h0 : (0 : ℤ) ≤ ⌊lam⌋ := Int.floor_nonneg.mpr hlam_pos.le
      have hcast : (n₁ : ℝ) = (⌊lam⌋ : ℝ) := by
        dsimp only [n₁, one, mkPosQuad_fst]
        rw [mul_one, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
      linarith
    have hn1_pos1 : 1 ≤ n₁ := by
      have : (1 : ℝ) ≤ (n₁ : ℝ) := by linarith
      exact_mod_cast this
    have hn1_le : (n₁ : ℝ) ≤ lam := by
      have h0 : (0 : ℤ) ≤ ⌊lam⌋ := Int.floor_nonneg.mpr hlam_pos.le
      dsimp only [n₁, one, mkPosQuad_fst]
      rw [mul_one, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
      exact Int.floor_le lam
    have hlg_eq : lam ^ gamma = lam ^ 2 := by
      dsimp only [gamma]; exact Real.rpow_two lam
    have hn2_ge : lam ^ 2 / 2 ≤ (n₂ : ℝ) := by
      have hfl : lam ^ 2 - 1 < (⌊lam ^ 2⌋ : ℝ) := Int.sub_one_lt_floor _
      have h0 : (0 : ℤ) ≤ ⌊lam ^ 2⌋ := Int.floor_nonneg.mpr (sq_nonneg lam)
      have hcast : (n₂ : ℝ) = (⌊lam ^ 2⌋ : ℝ) := by
        dsimp only [n₂, one, mkPosQuad_snd]
        rw [mul_one, hlg_eq, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
      nlinarith
    have hn2_pos1 : 1 ≤ n₂ := by
      have : (1 : ℝ) ≤ (n₂ : ℝ) := by nlinarith
      exact_mod_cast this
    have hn2_le : (n₂ : ℝ) ≤ lam ^ 2 := by
      have h0 : (0 : ℤ) ≤ ⌊lam ^ 2⌋ := Int.floor_nonneg.mpr (sq_nonneg lam)
      dsimp only [n₂, one, mkPosQuad_snd]
      rw [mul_one, hlg_eq, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
      exact Int.floor_le _
    let g₁ : ℝ → ℝ := fun u₁ ↦ (lam ^ 2 / 16) * (lam⁻¹ / 8) * u₁⁻¹
    let g₂ : ℝ → ℝ := fun _ ↦ lam ^ 4 / 16
    have hg1_int : IntegrableOn g₁ (Set.Icc (lam ^ (-2 : ℝ)) lam⁻¹) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun u hu h0 ↦ by
        rw [h0] at hu; linarith [hu.1])
    have hg2_int : IntegrableOn g₂ (Set.Icc (lam ^ (-2 : ℝ) / 2) (lam ^ (-2 : ℝ))) volume :=
      continuousOn_const.integrableOn_Icc
    have hpt : ∀ u₁ ∈ Set.Icc (lam ^ (-2 : ℝ)) lam⁻¹,
        ∀ u₂ ∈ Set.Icc (lam ^ (-2 : ℝ) / 2) (lam ^ (-2 : ℝ)),
        g₁ u₁ * g₂ u₂ ≤
          Complex.normSq (dirichletSum n₁ u₁) * Complex.normSq (dirichletSum n₂ u₂) *
            X.f (u₁, u₂) := by
      intro u₁ hu₁ u₂ hu₂
      have hu1_pos : 0 < u₁ := lt_of_lt_of_le hlam_m2_pos hu₁.1
      have hu2_pos : 0 < u₂ := lt_of_lt_of_le (half_pos hlam_m2_pos) hu₂.1
      have hD1 : lam ^ 2 / 16 ≤ Complex.normSq (dirichletSum n₁ u₁) := by
        have hmul1 : (n₁ : ℝ) * u₁ ≤ 1 := by
          calc (n₁ : ℝ) * u₁ ≤ lam * lam⁻¹ :=
                mul_le_mul hn1_le hu₁.2 hu1_pos.le hlam_pos.le
            _ = 1 := mul_inv_cancel₀ hlam_pos.ne'
        have hb1 := normSq_dirichletSum_ge_of_mul_le_one hn1_pos1 hu1_pos.le hmul1
        have hsq : lam ^ 2 / 16 ≤ ((n₁ : ℝ) / 2) ^ 2 := by
          have : lam / 4 ≤ (n₁ : ℝ) / 2 := by linarith
          calc lam ^ 2 / 16 = (lam / 4) ^ 2 := by ring
            _ ≤ ((n₁ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        exact hsq.trans hb1
      have hD2 : lam ^ 4 / 16 ≤ Complex.normSq (dirichletSum n₂ u₂) := by
        have hmul2 : (n₂ : ℝ) * u₂ ≤ 1 := by
          calc (n₂ : ℝ) * u₂ ≤ lam ^ 2 * lam ^ (-2 : ℝ) :=
                mul_le_mul hn2_le hu₂.2 hu2_pos.le (sq_nonneg lam)
            _ = 1 := by rw [hlam_m2_eq, mul_inv_cancel₀ (pow_pos hlam_pos 2).ne']
        have hb2 := normSq_dirichletSum_ge_of_mul_le_one hn2_pos1 hu2_pos.le hmul2
        have hsq : lam ^ 4 / 16 ≤ ((n₂ : ℝ) / 2) ^ 2 := by
          have : lam ^ 2 / 4 ≤ (n₂ : ℝ) / 2 := by linarith
          calc lam ^ 4 / 16 = (lam ^ 2 / 4) ^ 2 := by ring
            _ ≤ ((n₂ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        exact hsq.trans hb2
      have hu2_le_u1 : u₂ ≤ u₁ := hu₂.2.trans hu₁.1
      have hρ_le : anisoRadial v₁ v₂ (u₁, u₂) ≤ 2 * u₁ ^ (1 / 2 : ℝ) := by
        rw [anisoRadial_def, abs_of_pos hu1_pos, abs_of_pos hu2_pos]
        dsimp only [v₁, v₂]
        have hr : u₂ ^ (1 / 2 : ℝ) ≤ u₁ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hu2_pos.le hu2_le_u1 (by norm_num)
        linarith
      have hρ_pos : 0 < anisoRadial v₁ v₂ (u₁, u₂) :=
        anisoRadial_pos_of_ne_zero hv₁ hv₂ (fun h0 ↦ hu1_pos.ne' (congrArg Prod.fst h0))
      have hρ_sq_le : (anisoRadial v₁ v₂ (u₁, u₂)) ^ 2 ≤ 4 * u₁ := by
        calc (anisoRadial v₁ v₂ (u₁, u₂)) ^ 2
            ≤ (2 * u₁ ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_le 2
          _ = 4 * (u₁ ^ (1 / 2 : ℝ)) ^ 2 := by ring
          _ = 4 * u₁ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hu1_pos.le]
              norm_num
      have hf_eq : X.f (u₁, u₂) = u₂ ^ (1 / 2 : ℝ) / (anisoRadial v₁ v₂ (u₁, u₂)) ^ 2 := by
        rw [canonicalLinearRandomField2D_f]
        dsimp only [f]
        rw [witnessLRNDF_def, witnessLRNDL_def]
        dsimp only [v₁, v₂, mu]
        rw [abs_of_pos hu2_pos, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num,
          Real.div_rpow hu2_pos.le (Real.rpow_nonneg hρ_pos.le _),
          ← Real.rpow_mul hρ_pos.le,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, div_div, sq]
      have hu2_sqrt : lam⁻¹ / 2 ≤ u₂ ^ (1 / 2 : ℝ) := by
        have hsqrt2 : (lam⁻¹ / 2) ^ 2 ≤ u₂ := by
          calc (lam⁻¹ / 2) ^ 2 = (lam ^ 2)⁻¹ / 4 := by ring
            _ = lam ^ (-2 : ℝ) / 4 := by rw [hlam_m2_eq]
            _ ≤ lam ^ (-2 : ℝ) / 2 := by linarith [hlam_m2_pos]
            _ ≤ u₂ := hu₂.1
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le hsqrt2
      have hf_ge : (lam⁻¹ / 8) * u₁⁻¹ ≤ X.f (u₁, u₂) := by
        rw [hf_eq]
        calc (lam⁻¹ / 8) * u₁⁻¹ = (lam⁻¹ / 2) / (4 * u₁) := by ring
          _ ≤ u₂ ^ (1 / 2 : ℝ) / (anisoRadial v₁ v₂ (u₁, u₂)) ^ 2 :=
              div_le_div₀ (by positivity) hu2_sqrt (pow_pos hρ_pos 2) hρ_sq_le
      calc g₁ u₁ * g₂ u₂ = (lam ^ 2 / 16) * (lam ^ 4 / 16) * ((lam⁻¹ / 8) * u₁⁻¹) := by
            dsimp only [g₁, g₂]; ring
        _ ≤ (Complex.normSq (dirichletSum n₁ u₁) * Complex.normSq (dirichletSum n₂ u₂)) *
              X.f (u₁, u₂) :=
            mul_le_mul (mul_le_mul hD1 hD2 (by positivity) (Complex.normSq_nonneg _)) hf_ge
              (by positivity) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    have hbox := le_scaledCov_self_of_prod_Icc X.nonneg_f X.integrable_f
      (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma one h1_sub h2_sub hg1_int hg2_int
      (by simpa only [n₁, n₂] using hpt)
    have hint1 : ∫ u₁ in Set.Icc (lam ^ (-2 : ℝ)) lam⁻¹, g₁ u₁ =
        (lam ^ 2 / 16) * (lam⁻¹ / 8) * Real.log lam := by
      dsimp only [g₁]
      rw [integral_const_mul, setIntegral_inv_Icc hlam_m2_pos hm2_le_m1]
      have hdiv : lam⁻¹ / lam ^ (-2 : ℝ) = lam := by
        rw [hlam_m2_eq, div_inv_eq_mul, sq, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      rw [hdiv]
    have hint2 : ∫ u₂ in Set.Icc (lam ^ (-2 : ℝ) / 2) (lam ^ (-2 : ℝ)), g₂ u₂ =
        (lam ^ 4 / 16) * (lam ^ (-2 : ℝ) / 2) := by
      dsimp only [g₂]
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [hlam_m2_pos])]
      ring
    have hd_eq : (lrndNorm v₁ v₂ mu gamma lam) ^ (-2 : ℤ) = lam ^ (-3 : ℝ) := by
      rw [lrndNorm_def, hH_val, ← Real.rpow_intCast, ← Real.rpow_mul hlam_pos.le]
      norm_num
    rw [hint1, hint2, hd_eq] at hbox
    have heval : lam ^ (-3 : ℝ) *
          ((lam ^ 2 / 16 * (lam⁻¹ / 8) * Real.log lam) * (lam ^ 4 / 16 * (lam ^ (-2 : ℝ) / 2))) =
        (1 / 4096 : ℝ) * Real.log lam := by
      rw [show lam ^ (-3 : ℝ) = (lam ^ 3)⁻¹ by
        rw [Real.rpow_neg hlam_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast], hlam_m2_eq]
      field_simp [hlam_pos.ne']
      ring
    exact heval ▸ hbox
  exact ⟨hF', hf_axis', by norm_num [v₁], by norm_num [v₁, v₂], by norm_num [v₁, v₂, mu],
    by norm_num [lrndGamma0_def, v₁, v₂, gamma], hcov_div,
    not_tendstoFDD_lrndNorm_of_scaledCov_atTop (by norm_num [gamma]) hf_nn hf_int hf_even one
      hcov_div⟩

/-- **Erratum 3(b)** (Theorem 3, `\label{thmGaussLRND}`, TeX line 1578): at $\upsilon_1 = 2$,
$\upsilon_2 = 1$, $\mu = 1/2$, $\ell = 1$, $L = \mathrm{witnessLRNDL}$, and
$f = \mathrm{witnessLRNDF}$, all standing hypotheses of Theorem 3 hold including
$\upsilon_1 \ne 1$, $\upsilon_1 + \upsilon_2/\upsilon_1 \ne 1$,
$\upsilon_1 + \mu\upsilon_1/\upsilon_2 \ne 1$, and the axis-decay bound, yet for
$\gamma = 1 < \gamma_0 = 2$, `scaledCov` under `lrndNorm` diverges logarithmically because
Theorem 3 requires $\upsilon_2 \ne 1$ (matching Theorem 1). -/
theorem erratum3_v2_eq_one_counterexample :
    let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
    let v₁ : ℝ := 2
    let v₂ : ℝ := 1
    let mu : ℝ := 1 / 2
    let ell : ℝ := 1
    let gamma : ℝ := 1
    let L := witnessLRNDL v₁ v₂ mu
    let f := witnessLRNDF v₁ v₂ mu
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox,
      f (-u.1, -u.2) = f u), let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ _ : AssumptionFLRND2 v₁ v₂ mu ell L X.f,
        (∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
          ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) ∧
        v₁ ≠ 1 ∧ v₁ + v₂ / v₁ ≠ 1 ∧ v₁ + mu * v₁ / v₂ ≠ 1 ∧
        0 < gamma ∧ gamma < lrndGamma0 v₁ v₂ ∧ Tendsto (fun lam ↦
          scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma one one) atTop atTop ∧
        (∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
          (V : PosQuad → Ω' → ℝ), ¬ TendstoFDD (fun lam x ω ↦ (lrndNorm v₁ v₂ mu gamma lam)⁻¹ *
            partialSum X.X lam gamma x ω) canonicalGaussMeasure V P') := by
  intro one v₁ v₂ mu ell gamma L f
  have ⟨hv₁, hv₂, hup, hmu0, hmu1⟩ :
      0 < v₁ ∧ 0 < v₂ ∧ 1 < anisoOrder v₁ v₂ ∧ 0 < mu ∧ mu < 1 := by
    norm_num [anisoOrder_def, v₁, v₂, mu]
  obtain ⟨hF, hf_axis⟩ := assumptionFLRND2_witnessLRND hv₁ hv₂ hup hmu0 hmu1
  have hf_nn : ∀ u, 0 ≤ f u := witnessLRNDF_nonneg_errata v₁ v₂ mu
  have hf_int : IntegrableOn f piBox volume :=
    witnessLRNDF_integrable_errata hv₁ hv₂ hup hmu0.le
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := witnessLRNDF_even_errata v₁ v₂ mu
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF' : AssumptionFLRND2 v₁ v₂ mu ell L X.f := by
    simpa only [X, canonicalLinearRandomField2D_f] using hF
  have hf_axis' : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu := by
    simpa only [X, canonicalLinearRandomField2D_f] using hf_axis
  have hH_val : lrndH v₁ v₂ mu gamma = 3 / 2 := by
    rw [lrndH_def, lrndHm1_def, lrndHm2_def]
    norm_num [v₁, v₂, mu, gamma]
  have hcov_div : Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l)
      lam gamma one one) atTop atTop := by
    have hlog_lim : Tendsto (fun lam : ℝ ↦ (1 / 2048 : ℝ) * Real.log lam) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hlog_lim
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with lam hlam4
    have hlam_pos : 0 < lam := by linarith
    have hlam_m2_pos : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
    have hlam_m2_eq : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
      rw [Real.rpow_neg hlam_pos.le, Real.rpow_two]
    have hm2_le_m1 : lam ^ (-2 : ℝ) ≤ lam⁻¹ := by
      rw [hlam_m2_eq]; exact inv_anti₀ hlam_pos (by nlinarith)
    have h1_sub : Set.Icc (lam⁻¹ / 2) lam⁻¹ ⊆ Set.Icc (-Real.pi) Real.pi := fun u hu ↦
      ⟨by linarith [hu.1, Real.pi_pos],
        hu.2.trans (le_trans (inv_le_one_of_one_le₀ (by linarith))
          (by linarith [Real.pi_gt_three]))⟩
    have h2_sub : Set.Icc (lam ^ (-2 : ℝ)) lam⁻¹ ⊆ Set.Icc (-Real.pi) Real.pi := fun u hu ↦
      ⟨by linarith [hu.1, Real.pi_pos],
        hu.2.trans (le_trans (inv_le_one_of_one_le₀ (by linarith))
          (by linarith [Real.pi_gt_three]))⟩
    let n₁ := ⌊lam * one.1.1⌋.toNat
    let n₂ := ⌊lam ^ gamma * one.1.2⌋.toNat
    have hn1_ge : lam / 2 ≤ (n₁ : ℝ) := by
      have hfl : lam - 1 < (⌊lam⌋ : ℝ) := Int.sub_one_lt_floor lam
      have h0 : (0 : ℤ) ≤ ⌊lam⌋ := Int.floor_nonneg.mpr hlam_pos.le
      dsimp only [n₁, one, mkPosQuad_fst]
      rw [mul_one, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
      linarith
    have hn1_pos1 : 1 ≤ n₁ := by
      have : (1 : ℝ) ≤ (n₁ : ℝ) := by linarith
      exact_mod_cast this
    have hn1_le : (n₁ : ℝ) ≤ lam := by
      have h0 : (0 : ℤ) ≤ ⌊lam⌋ := Int.floor_nonneg.mpr hlam_pos.le
      dsimp only [n₁, one, mkPosQuad_fst]
      rw [mul_one, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
      exact Int.floor_le lam
    have hn2_eq : n₂ = n₁ := by
      dsimp only [n₂, n₁, gamma, one, mkPosQuad_fst, mkPosQuad_snd]
      rw [Real.rpow_one]
    let g₁ : ℝ → ℝ := fun _ ↦ lam ^ 2 / 16
    let g₂ : ℝ → ℝ := fun u₂ ↦ (lam ^ 2 / 16) * (1 / 4 : ℝ) * u₂⁻¹
    have hg1_int : IntegrableOn g₁ (Set.Icc (lam⁻¹ / 2) lam⁻¹) volume :=
      continuousOn_const.integrableOn_Icc
    have hg2_int : IntegrableOn g₂ (Set.Icc (lam ^ (-2 : ℝ)) lam⁻¹) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun u hu h0 ↦ by
        rw [h0] at hu; linarith [hu.1])
    have hpt : ∀ u₁ ∈ Set.Icc (lam⁻¹ / 2) lam⁻¹,
        ∀ u₂ ∈ Set.Icc (lam ^ (-2 : ℝ)) lam⁻¹,
        g₁ u₁ * g₂ u₂ ≤
          Complex.normSq (dirichletSum n₁ u₁) * Complex.normSq (dirichletSum n₂ u₂) *
            X.f (u₁, u₂) := by
      intro u₁ hu₁ u₂ hu₂
      have hu1_pos : 0 < u₁ := lt_of_lt_of_le (half_pos (inv_pos.mpr hlam_pos)) hu₁.1
      have hu2_pos : 0 < u₂ := lt_of_lt_of_le hlam_m2_pos hu₂.1
      have hD1 : lam ^ 2 / 16 ≤ Complex.normSq (dirichletSum n₁ u₁) := by
        have hmul1 : (n₁ : ℝ) * u₁ ≤ 1 := by
          calc (n₁ : ℝ) * u₁ ≤ lam * lam⁻¹ :=
                mul_le_mul hn1_le hu₁.2 hu1_pos.le hlam_pos.le
            _ = 1 := mul_inv_cancel₀ hlam_pos.ne'
        have hb1 := normSq_dirichletSum_ge_of_mul_le_one hn1_pos1 hu1_pos.le hmul1
        have hsq : lam ^ 2 / 16 ≤ ((n₁ : ℝ) / 2) ^ 2 := by
          have : lam / 4 ≤ (n₁ : ℝ) / 2 := by linarith
          calc lam ^ 2 / 16 = (lam / 4) ^ 2 := by ring
            _ ≤ ((n₁ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        exact hsq.trans hb1
      have hD2 : lam ^ 2 / 16 ≤ Complex.normSq (dirichletSum n₂ u₂) := by
        rw [hn2_eq]
        have hmul2 : (n₁ : ℝ) * u₂ ≤ 1 := by
          calc (n₁ : ℝ) * u₂ ≤ lam * lam⁻¹ :=
                mul_le_mul hn1_le hu₂.2 hu2_pos.le hlam_pos.le
            _ = 1 := mul_inv_cancel₀ hlam_pos.ne'
        have hb2 := normSq_dirichletSum_ge_of_mul_le_one hn1_pos1 hu2_pos.le hmul2
        have hsq : lam ^ 2 / 16 ≤ ((n₁ : ℝ) / 2) ^ 2 := by
          have : lam / 4 ≤ (n₁ : ℝ) / 2 := by linarith
          calc lam ^ 2 / 16 = (lam / 4) ^ 2 := by ring
            _ ≤ ((n₁ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        exact hsq.trans hb2
      have hu1_sq_le : u₁ ^ 2 ≤ u₂ := by
        calc u₁ ^ 2 ≤ (lam⁻¹) ^ 2 := pow_le_pow_left₀ hu1_pos.le hu₁.2 2
          _ = lam ^ (-2 : ℝ) := by rw [hlam_m2_eq]; ring
          _ ≤ u₂ := hu₂.1
      have hρ_pos : 0 < anisoRadial v₁ v₂ (u₁, u₂) :=
        anisoRadial_pos_of_ne_zero hv₁ hv₂ (fun h0 ↦ hu1_pos.ne' (congrArg Prod.fst h0))
      have hρ_le : anisoRadial v₁ v₂ (u₁, u₂) ≤ 2 * u₂ := by
        rw [anisoRadial_def, abs_of_pos hu1_pos, abs_of_pos hu2_pos]
        dsimp only [v₁, v₂]
        rw [Real.rpow_two, Real.rpow_one]
        linarith
      have hL_ge : (1 / 2 : ℝ) ≤ L (u₁, u₂) := by
        dsimp only [L]
        rw [witnessLRNDL_def]
        dsimp only [v₁, v₂, mu]
        rw [abs_of_pos hu2_pos, div_one, Real.rpow_one]
        have hdiv : (1 / 2 : ℝ) ≤ u₂ / anisoRadial 2 1 (u₁, u₂) := by
          rw [le_div_iff₀ hρ_pos]; linarith
        have hsq_half : (1 / 2 : ℝ) ^ 2 ≤ u₂ / anisoRadial 2 1 (u₁, u₂) := by
          linarith [show (1 / 2 : ℝ) ^ 2 ≤ 1 / 2 by norm_num]
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le hsq_half
      have hf_ge : (1 / 4 : ℝ) * u₂⁻¹ ≤ X.f (u₁, u₂) := by
        rw [canonicalLinearRandomField2D_f]
        dsimp only [f]
        rw [witnessLRNDF_def]
        calc (1 / 4 : ℝ) * u₂⁻¹ = (1 / 2 : ℝ) / (2 * u₂) := by ring
          _ ≤ L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂) :=
              div_le_div₀ (by positivity) hL_ge hρ_pos hρ_le
      calc g₁ u₁ * g₂ u₂ = (lam ^ 2 / 16) * (lam ^ 2 / 16) * ((1 / 4 : ℝ) * u₂⁻¹) := by
            dsimp only [g₁, g₂]; ring
        _ ≤ (Complex.normSq (dirichletSum n₁ u₁) * Complex.normSq (dirichletSum n₂ u₂)) *
              X.f (u₁, u₂) :=
            mul_le_mul (mul_le_mul hD1 hD2 (by positivity) (Complex.normSq_nonneg _)) hf_ge
              (by positivity) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    have hbox := le_scaledCov_self_of_prod_Icc X.nonneg_f X.integrable_f
      (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma one h1_sub h2_sub hg1_int hg2_int
      (by simpa only [n₁, n₂] using hpt)
    have hint1 : ∫ u₁ in Set.Icc (lam⁻¹ / 2) lam⁻¹, g₁ u₁ =
        (lam ^ 2 / 16) * (lam⁻¹ / 2) := by
      dsimp only [g₁]
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hlam_pos])]
      ring
    have hint2 : ∫ u₂ in Set.Icc (lam ^ (-2 : ℝ)) lam⁻¹, g₂ u₂ =
        (lam ^ 2 / 16) * (1 / 4 : ℝ) * Real.log lam := by
      dsimp only [g₂]
      rw [integral_const_mul, setIntegral_inv_Icc hlam_m2_pos hm2_le_m1]
      have hdiv : lam⁻¹ / lam ^ (-2 : ℝ) = lam := by
        rw [hlam_m2_eq, div_inv_eq_mul, sq, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      rw [hdiv]
    have hd_eq : (lrndNorm v₁ v₂ mu gamma lam) ^ (-2 : ℤ) = lam ^ (-3 : ℝ) := by
      rw [lrndNorm_def, hH_val, ← Real.rpow_intCast, ← Real.rpow_mul hlam_pos.le]
      norm_num
    rw [hint1, hint2, hd_eq] at hbox
    have heval : lam ^ (-3 : ℝ) *
          ((lam ^ 2 / 16 * (lam⁻¹ / 2)) * (lam ^ 2 / 16 * (1 / 4 : ℝ) * Real.log lam)) =
        (1 / 2048 : ℝ) * Real.log lam := by
      rw [show lam ^ (-3 : ℝ) = (lam ^ 3)⁻¹ by
        rw [Real.rpow_neg hlam_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]]
      field_simp [hlam_pos.ne']
      ring
    exact heval ▸ hbox
  exact ⟨hF', hf_axis', by norm_num [v₁], by norm_num [v₁, v₂], by norm_num [v₁, v₂, mu],
    by norm_num [gamma], by norm_num [lrndGamma0_def, v₁, v₂, gamma], hcov_div,
    not_tendstoFDD_lrndNorm_of_scaledCov_atTop (by norm_num [gamma]) hf_nn hf_int hf_even one
      hcov_div⟩

/-- **Erratum 3(c)** (Theorem 3, `\label{thmGaussLRND}`): without the off-origin axis-decay
bound $f(\mathbf{u}) \le M |u_2|^\mu$ away from $\mathbf{0}$ on $\Pi^2$, adding an even smooth
bump near $(\pm 2, 0)$ preserves `AssumptionFLRND2`, $\upsilon_1 \ne 1$, $\upsilon_2 \ne 1$,
$\upsilon_1 + \upsilon_2/\upsilon_1 \ne 1$, and $\upsilon_1 + \mu\upsilon_1/\upsilon_2 \ne 1$,
yet violates $f(\mathbf{u}) \le M |u_2|^\mu$ at $(2, 0)$ and causes `scaledCov` under `lrndNorm`
at $\gamma = 10$ to diverge polynomially ($\ge \frac{1}{512} \lambda^{7/2} \to \infty$), refuting
`TendstoFDD`. -/
theorem erratum3_axis_decay_counterexample :
    let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
    let v₁ : ℝ := 1 / 4
    let v₂ : ℝ := 1 / 2
    let mu : ℝ := 1 / 2
    let ell : ℝ := 1
    let gamma : ℝ := 10
    let L := witnessLRNDL v₁ v₂ mu
    let bump : ℝ × ℝ → ℝ := fun u ↦ max 0 (1 - 2 * |(|u.1| - 2)|) * max 0 (1 - 2 * |u.2|)
    let f : ℝ × ℝ → ℝ := fun u ↦ witnessLRNDF v₁ v₂ mu u + bump u
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox,
      f (-u.1, -u.2) = f u), let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      ∃ _ : AssumptionFLRND2 v₁ v₂ mu ell L X.f,
        v₁ ≠ 1 ∧ v₂ ≠ 1 ∧ v₁ + v₂ / v₁ ≠ 1 ∧ v₁ + mu * v₁ / v₂ ≠ 1 ∧
        lrndGamma0 v₁ v₂ < gamma ∧
        ¬ (∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
          ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) ∧
        Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma one one)
          atTop atTop ∧
        (∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
          (V : PosQuad → Ω' → ℝ), ¬ TendstoFDD (fun lam x ω ↦ (lrndNorm v₁ v₂ mu gamma lam)⁻¹ *
            partialSum X.X lam gamma x ω) canonicalGaussMeasure V P') := by
  intro one v₁ v₂ mu ell gamma L bump f
  have ⟨hv₁, hv₂, hup, hmu0, hmu1⟩ :
      0 < v₁ ∧ 0 < v₂ ∧ 1 < anisoOrder v₁ v₂ ∧ 0 < mu ∧ mu < 1 := by
    norm_num [anisoOrder_def, v₁, v₂, mu]
  obtain ⟨hF0, _⟩ := assumptionFLRND2_witnessLRND hv₁ hv₂ hup hmu0 hmu1
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦
    add_nonneg (witnessLRNDF_nonneg_errata v₁ v₂ mu u) (tentBump_nonneg u)
  have hw_int : IntegrableOn (witnessLRNDF v₁ v₂ mu) piBox volume :=
    witnessLRNDF_integrable_errata hv₁ hv₂ hup hmu0.le
  have hf_int : IntegrableOn f piBox volume :=
    hw_int.add (tentBump_continuous.continuousOn.integrableOn_compact
      (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc))
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u hu ↦ by
    dsimp only [f, bump]
    rw [witnessLRNDF_even_errata v₁ v₂ mu u hu, abs_neg, abs_neg]
  refine ⟨hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hF : AssumptionFLRND2 v₁ v₂ mu ell L X.f :=
    { v₁_pos := hv₁
      v₂_pos := hv₂
      upsilon_gt_one := hup
      mu_pos := hmu0
      mu_lt_one := hmu1
      ell_pos := zero_lt_one
      cont_L := hF0.cont_L
      nonneg_L := hF0.nonneg_L
      pos_L_off_axis := hF0.pos_L_off_axis
      even_L := hF0.even_L
      inv_L := hF0.inv_L
      asymp_L_axis := hF0.asymp_L_axis
      asymp_f := hF0.asymp_f.congr' (by
        rw [eventuallyEq_iff_exists_mem]
        refine ⟨{x : ℝ × ℝ | x.2 ≠ 0} ∩ Metric.ball (0, 0) 1,
          inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ zero_lt_one), fun x hx ↦ ?_⟩
        rw [canonicalLinearRandomField2D_f]
        dsimp only [f, L]
        rw [show bump x = 0 from tentBump_zero_of_dist_lt_one hx.2, add_zero])
      bdd_away := fun delta hdelta ↦ by
        obtain ⟨M, hM⟩ := hF0.bdd_away delta hdelta
        refine ⟨M + 1, fun x hxpi hdel ↦ ?_⟩
        rw [canonicalLinearRandomField2D_f]
        dsimp only [f]
        exact add_le_add (hM x hxpi hdel) (tentBump_le_one x) }
  have hno_axis : ¬ (∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → X.f u ≤ M * |u.2| ^ mu) := by
    intro hax
    obtain ⟨M, hM⟩ := hax 1 zero_lt_one
    have hmem : ((2 : ℝ), (0 : ℝ)) ∈ piBox := by
      rw [mem_piBox_iff]
      exact ⟨⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩,
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩⟩
    have hdel : (1 : ℝ) < l1Norm2 (2, 0) := by simp
    have hbd := hM (2, 0) hmem hdel
    rw [canonicalLinearRandomField2D_f] at hbd
    simp only [abs_zero, Real.zero_rpow hmu0.ne', mul_zero] at hbd
    have hbump1 : bump (2, 0) = 1 := by dsimp only [bump]; norm_num
    have hw0 : 0 ≤ witnessLRNDF v₁ v₂ mu (2, 0) := witnessLRNDF_nonneg_errata v₁ v₂ mu (2, 0)
    dsimp only [f] at hbd
    linarith
  have hH_val : lrndH v₁ v₂ mu gamma = 13 / 4 := by
    rw [lrndH_def, lrndHp1_def, lrndHp2_def]
    norm_num [v₁, v₂, mu, gamma]
  have hcov_div : Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l)
      lam gamma one one) atTop atTop := by
    have hpow_lim : Tendsto (fun lam : ℝ ↦ (1 / 512 : ℝ) * lam ^ (7 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 2)).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hpow_lim
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with lam hlam8
    have hlam_pos : 0 < lam := by linarith
    have hbox := scaledCov_tentBump_box_ge X.nonneg_f X.integrable_f
      (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) (k := 10) (by norm_num) hlam8 fun u₁ hu₁ u₂ hu₂ ↦ by
        rw [canonicalLinearRandomField2D_f]
        dsimp only [f]
        have hw0 : 0 ≤ witnessLRNDF v₁ v₂ mu (u₁, u₂) :=
          witnessLRNDF_nonneg_errata v₁ v₂ mu (u₁, u₂)
        have hm10_le : lam ^ (-(10 : ℕ) : ℝ) ≤ 1 / 4 := by
          rw [Real.rpow_neg hlam_pos.le, show ((10 : ℕ) : ℝ) = (10 : ℝ) by norm_num,
            show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            inv_le_iff_one_le_mul₀ (by positivity)]
          nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hlam8 10]
        linarith [tentBump_ge_quarter hu₁.1 hu₁.2 hu₂.1 (hu₂.2.trans hm10_le)]
    have hd_eq : (lrndNorm v₁ v₂ mu gamma lam) ^ (-2 : ℤ) = lam ^ (-13 / 2 : ℝ) := by
      rw [lrndNorm_def, hH_val, ← Real.rpow_intCast, ← Real.rpow_mul hlam_pos.le]
      norm_num
    have heval : lam ^ (-13 / 2 : ℝ) * ((1 / 512 : ℝ) * lam ^ 10) =
        (1 / 512 : ℝ) * lam ^ (7 / 2 : ℝ) := by
      have hrp : lam ^ (-13 / 2 : ℝ) * lam ^ 10 = lam ^ (7 / 2 : ℝ) := by
        rw [← Real.rpow_natCast lam 10, ← Real.rpow_add hlam_pos]
        norm_num
      calc lam ^ (-13 / 2 : ℝ) * ((1 / 512 : ℝ) * lam ^ 10)
          = (1 / 512 : ℝ) * (lam ^ (-13 / 2 : ℝ) * lam ^ 10) := by ring
        _ = (1 / 512 : ℝ) * lam ^ (7 / 2 : ℝ) := by rw [hrp]
    have hbox' : lam ^ (-13 / 2 : ℝ) * ((1 / 512 : ℝ) * lam ^ 10) ≤
        scaledCov X.f (fun l _ ↦ lrndNorm v₁ v₂ mu gamma l) lam gamma one one := by
      have hg10 : ((10 : ℕ) : ℝ) = gamma := by norm_num [gamma]
      rw [hg10, hd_eq] at hbox
      exact hbox
    exact heval ▸ hbox'
  exact ⟨hF, by norm_num [v₁], by norm_num [v₂], by norm_num [v₁, v₂],
    by norm_num [v₁, v₂, mu], by norm_num [lrndGamma0_def, v₁, v₂, gamma], hno_axis, hcov_div,
    not_tendstoFDD_lrndNorm_of_scaledCov_atTop (by norm_num [gamma]) hf_nn hf_int hf_even one
      hcov_div⟩

end Erratum3

section Erratum4

/-- **Erratum 4** (`\eqref{fhyp}`--`\eqref{Lhyp}` and Theorem 4, `\label{farimaLM}`, TeX lines
1726--1805): `\eqref{fhyp}` specifies only the local asymptotic as $|\mathbf{u}| \to 0$, omitting
a global off-origin axis-domination hypothesis away from $\mathbf{0}$ on $\Pi^2$. At
$\upsilon_1 = \upsilon_2 = -1/2$, $L \equiv 1$, and $\gamma = 2 > \gamma_0 = 1$, adding an even
continuous bump near $(\pm 2, 0)$ satisfies `(5.8)`--`(5.9)` with $\upsilon_1, \upsilon_2 \ne 0$,
yet violates `bdd_axes` and causes `scaledCov` under `hypNorm` to diverge polynomially
($\ge \frac{1}{512}\lambda^{1/2} \to \infty$), refuting `TendstoFDD`. -/
theorem erratum4_hyp_axis_decay_counterexample :
    let one : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
    let v₁ : ℝ := -1 / 2
    let v₂ : ℝ := -1 / 2
    let gamma : ℝ := 2
    let L : ℝ × ℝ → ℝ := fun _ ↦ 1
    let bump : ℝ × ℝ → ℝ := fun u ↦ max 0 (1 - 2 * |(|u.1| - 2)|) * max 0 (1 - 2 * |u.2|)
    let f : ℝ × ℝ → ℝ := fun u ↦ |u.1| ^ (-v₁) * |u.2| ^ (-v₂) + bump u
    (-1 < v₁) ∧ v₁ < 1 ∧ v₁ ≠ 0 ∧ -1 < v₂ ∧ v₂ < 1 ∧ v₂ ≠ 0 ∧
    0 < gamma ∧ gamma ≠ hypGamma0 v₁ v₂ ∧
    ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)} ∧
    (∀ x : ℝ × ℝ, x ≠ (0, 0) → 0 < L x) ∧
    IsEven2D L ∧
    IsGeneralizedInvariant |v₁| |v₂| L ∧
    ∃ (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox,
      f (-u.1, -u.2) = f u),
      let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
      Tendsto (fun x : ℝ × ℝ ↦ X.f x / (L x * |x.1| ^ (-v₁) * |x.2| ^ (-v₂)))
        (nhdsWithin (0, 0) {x : ℝ × ℝ | x.1 ≠ 0 ∧ x.2 ≠ 0}) (𝓝 1) ∧
      ¬ (∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
        ∀ x ∈ piBox, x.1 ≠ 0 → x.2 ≠ 0 → delta < l1Norm2 x →
          X.f x ≤ M * |x.1| ^ (-v₁) * |x.2| ^ (-v₂)) ∧
      Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ hypNorm v₁ v₂ gamma l) lam gamma one one)
        atTop atTop ∧
      (∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (V : PosQuad → Ω' → ℝ), ¬ TendstoFDD (fun lam x ω ↦ (hypNorm v₁ v₂ gamma lam)⁻¹ *
          partialSum X.X lam gamma x ω) canonicalGaussMeasure V P') := by
  intro one v₁ v₂ gamma L bump f
  have hneg1 : -v₁ = 1 / 2 := by norm_num [v₁]
  have hneg2 : -v₂ = 1 / 2 := by norm_num [v₂]
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦ add_nonneg
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    (tentBump_nonneg u)
  have hf_cont : Continuous f := by
    have hpow1 : Continuous fun u : ℝ × ℝ ↦ |u.1| ^ (-v₁) :=
      (continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr (by norm_num [v₁])
    have hpow2 : Continuous fun u : ℝ × ℝ ↦ |u.2| ^ (-v₂) :=
      (continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr (by norm_num [v₂])
    exact (hpow1.mul hpow2).add tentBump_continuous
  have hf_int : IntegrableOn f piBox volume :=
    hf_cont.continuousOn.integrableOn_compact
      (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc)
  have hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u := fun u _ ↦ by
    simp [f, bump, abs_neg]
  refine ⟨by norm_num [v₁], by norm_num [v₁], by norm_num [v₁],
    by norm_num [v₂], by norm_num [v₂], by norm_num [v₂],
    by norm_num [gamma], by norm_num [hypGamma0_def, v₁, v₂, gamma],
    continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    hf_nn, hf_int, hf_even, ?_⟩
  let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
  have hasymp : Tendsto (fun x : ℝ × ℝ ↦ X.f x / (L x * |x.1| ^ (-v₁) * |x.2| ^ (-v₂)))
      (nhdsWithin (0, 0) {x : ℝ × ℝ | x.1 ≠ 0 ∧ x.2 ≠ 0}) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨{x : ℝ × ℝ | x.1 ≠ 0 ∧ x.2 ≠ 0} ∩ Metric.ball (0, 0) 1,
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ zero_lt_one), fun x hx ↦ ?_⟩
    have hbump0 : bump x = 0 := tentBump_zero_of_dist_lt_one hx.2
    have hpos : 0 < |x.1| ^ (-v₁) * |x.2| ^ (-v₂) :=
      mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.1.1) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hx.1.2) _)
    rw [canonicalLinearRandomField2D_f]
    dsimp only [f, L]
    rw [hbump0, add_zero, one_mul, div_self hpos.ne']
  have hno_axes : ¬ (∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ x ∈ piBox, x.1 ≠ 0 → x.2 ≠ 0 → delta < l1Norm2 x →
        X.f x ≤ M * |x.1| ^ (-v₁) * |x.2| ^ (-v₂)) := by
    intro hax
    obtain ⟨M, hM⟩ := hax 1 zero_lt_one
    let M1 : ℝ := max M 1
    let eps : ℝ := min (1 / 4) (1 / (8 * M1) ^ 2)
    have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have heps_pos : 0 < eps := lt_min (by positivity) (by positivity)
    have heps_le_q : eps ≤ 1 / 4 := min_le_left _ _
    have heps_le_sq : eps ≤ 1 / (8 * M1) ^ 2 := min_le_right _ _
    have hmem : ((2 : ℝ), eps) ∈ piBox := by
      rw [mem_piBox_iff]
      exact ⟨⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩,
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩⟩
    have hdel : (1 : ℝ) < l1Norm2 (2, eps) := by
      rw [l1Norm2_apply, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos heps_pos]
      linarith
    have hbd := hM (2, eps) hmem (by norm_num) heps_pos.ne' hdel
    dsimp only at hbd
    have hsqrt2 : |(2 : ℝ)| ^ (-v₁) ≤ 2 := by
      rw [hneg1, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    have hsqrte : |eps| ^ (-v₂) ≤ 1 / (8 * M1) := by
      rw [hneg2, abs_of_pos heps_pos, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, one_pow]
      exact heps_le_sq
    have hrhs : M * |(2 : ℝ)| ^ (-v₁) * |eps| ^ (-v₂) ≤ 1 / 4 := by
      have h1 : M * |(2 : ℝ)| ^ (-v₁) * |eps| ^ (-v₂) ≤ M1 * 2 * (1 / (8 * M1)) := by
        have hM_le : M ≤ M1 := le_max_left M 1
        have hprod1 : M * |(2 : ℝ)| ^ (-v₁) ≤ M1 * 2 := by
          rcases le_or_gt M 0 with hM0 | hM0
          · exact (mul_nonpos_of_nonpos_of_nonneg hM0 (by positivity)).trans (by positivity)
          · exact mul_le_mul hM_le hsqrt2 (by positivity) hM1_pos.le
        exact mul_le_mul hprod1 hsqrte (by positivity) (by positivity)
      have h2 : M1 * 2 * (1 / (8 * M1)) = 1 / 4 := by
        field_simp [hM1_pos.ne']; ring
      linarith
    have hbump_ge : (1 / 2 : ℝ) ≤ bump (2, eps) := by
      dsimp only [bump]
      have hb1 : max 0 (1 - 2 * |(|(2 : ℝ)| - 2)|) = 1 := by norm_num
      have hb2 : (1 / 2 : ℝ) ≤ max 0 (1 - 2 * |eps|) := by
        rw [abs_of_pos heps_pos]
        exact le_trans (by linarith) (le_max_right _ _)
      rw [hb1, one_mul]
      exact hb2
    have hfx_ge : (1 / 2 : ℝ) ≤ X.f (2, eps) := by
      rw [canonicalLinearRandomField2D_f]
      dsimp only [f]
      have hp0 : 0 ≤ |(2 : ℝ)| ^ (-v₁) * |eps| ^ (-v₂) :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      exact le_add_of_nonneg_of_le hp0 hbump_ge
    exact absurd (hfx_ge.trans (hbd.trans hrhs)) (by norm_num)
  have hH_val : hypH v₁ v₂ gamma = 3 / 4 := by
    rw [hypH_def, hypH1_def, hypH2_def]
    norm_num [v₁, v₂, gamma]
  have hcov_div : Tendsto (fun lam ↦ scaledCov X.f (fun l _ ↦ hypNorm v₁ v₂ gamma l)
      lam gamma one one) atTop atTop := by
    have hpow_lim : Tendsto (fun lam : ℝ ↦ (1 / 512 : ℝ) * lam ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hpow_lim
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with lam hlam8
    have hlam_pos : 0 < lam := by linarith
    have hbox := scaledCov_tentBump_box_ge X.nonneg_f X.integrable_f
      (fun l _ ↦ hypNorm v₁ v₂ gamma l) (k := 2) (by norm_num) hlam8 fun u₁ hu₁ u₂ hu₂ ↦ by
        rw [canonicalLinearRandomField2D_f]
        dsimp only [f, bump]
        have hp0 : 0 ≤ |u₁| ^ (-v₁) * |u₂| ^ (-v₂) :=
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
        have hm2_le : lam ^ (-(2 : ℕ) : ℝ) ≤ 1 / 4 := by
          rw [Real.rpow_neg hlam_pos.le, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two,
            inv_le_iff_one_le_mul₀ (by positivity)]
          nlinarith
        have hle' : u₂ ≤ 1 / 4 := hu₂.2.trans hm2_le
        exact le_add_of_nonneg_of_le hp0 (tentBump_ge_quarter hu₁.1 hu₁.2 hu₂.1 hle')
    have hd_eq : (hypNorm v₁ v₂ gamma lam) ^ (-2 : ℤ) = lam ^ (-3 / 2 : ℝ) := by
      rw [hypNorm_def, hH_val, ← Real.rpow_intCast, ← Real.rpow_mul hlam_pos.le]
      norm_num
    have heval : lam ^ (-3 / 2 : ℝ) * ((1 / 512 : ℝ) * lam ^ 2) =
        (1 / 512 : ℝ) * lam ^ (1 / 2 : ℝ) := by
      have hrp : lam ^ (-3 / 2 : ℝ) * lam ^ 2 = lam ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast lam 2, ← Real.rpow_add hlam_pos]
        norm_num
      calc lam ^ (-3 / 2 : ℝ) * ((1 / 512 : ℝ) * lam ^ 2)
          = (1 / 512 : ℝ) * (lam ^ (-3 / 2 : ℝ) * lam ^ 2) := by ring
        _ = (1 / 512 : ℝ) * lam ^ (1 / 2 : ℝ) := by rw [hrp]
    have hbox' : lam ^ (-3 / 2 : ℝ) * ((1 / 512 : ℝ) * lam ^ 2) ≤
        scaledCov X.f (fun l _ ↦ hypNorm v₁ v₂ gamma l) lam gamma one one := by
      have hg2 : ((2 : ℕ) : ℝ) = gamma := by norm_num [gamma]
      rw [hg2, hd_eq] at hbox
      exact hbox
    exact heval ▸ hbox'
  have hnot_fdd : ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (V : PosQuad → Ω' → ℝ),
      ¬ TendstoFDD (fun lam x ω ↦ (hypNorm v₁ v₂ gamma lam)⁻¹ * partialSum X.X lam gamma x ω)
        canonicalGaussMeasure V P' := by
    have hd_ne : ∀ᶠ lam in atTop, hypNorm v₁ v₂ gamma lam ≠ 0 :=
      (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
        rw [hypNorm_def]; exact (Real.rpow_pos_of_pos hlam _).ne'
    exact not_tendstoFDD_of_scaledCov_tendsto_atTop f hf_nn hf_int hf_even (by norm_num [gamma])
      hd_ne one (by simpa only [X, canonicalLinearRandomField2D_f] using hcov_div)
  exact ⟨hasymp, hno_axes, hcov_div, hnot_fdd⟩

end Erratum4

end Papers.arxiv_2301_02015
