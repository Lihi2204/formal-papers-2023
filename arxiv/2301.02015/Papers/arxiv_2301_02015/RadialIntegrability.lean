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

public import Papers.arxiv_2301_02015.Defs
import PaperLib.Analysis.SpecialFunctions.RieszMellin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Anisotropic Radial Functions and Integrability Criteria

Formalizes generalized homogeneity (`(2.5)`), the projection representation (`\eqref{tildeL}`),
$\ell^p$-equivalence (`\eqref{rhosp2}`), anisotropic integrability criteria (`(2.6)`), and kernel
integrability bounds used in Theorems 1–3 for Donatas Surgailis, *Scaling transition for singular
linear random fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `anisoRadial_nonneg`, `anisoRadial_pos_of_ne_zero`, `anisoRadial_scaling`,
  `anisoRadial_proj_eq_one`, `IsGeneralizedInvariant.eq_proj`,
  `IsGeneralizedInvariant.bdd_of_continuousOn`.
- `anisoRadialP`, `anisoRadialP_def`, `anisoRadialP_apply`, `anisoRadialP_equiv` (`\eqref{rhosp2}`).
- `integrableOn_anisoRadial_rpow_nhds_iff`, `integrableOn_anisoRadial_rpow_compl_iff` (`(2.6)`).
- `integrable_anisoRadial_inv_mul_sinc_bound`, `integrable_anisoRadial_mul_sinc_bound`,
  `integrable_rpow_mul_one_add_sq_inv`, `integrable_one_add_abs_log_mul_one_add_sq_inv`,
  `integrable_inv_anisoRadial_slice_mu`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `(2.5)`, `(2.6)`, `\eqref{rhosp2}`,
  `\eqref{tildeL}`, Theorems 1–3.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped ENNReal Topology

/-! ### 3. Anisotropic Radial Properties -/

/-- Nonnegativity of $\rho(\mathbf{x}) = |x_1|^{\upsilon_1} + |x_2|^{\upsilon_2}$. -/
theorem anisoRadial_nonneg (v₁ v₂ : ℝ) (x : ℝ × ℝ) : 0 ≤ anisoRadial v₁ v₂ x :=
  add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Strict positivity $\rho(\mathbf{x}) > 0$ for $\mathbf{x} \ne \mathbf{0}$ and
$\upsilon_1, \upsilon_2 > 0$. -/
theorem anisoRadial_pos_of_ne_zero {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {x : ℝ × ℝ} (hx : x ≠ (0, 0)) : 0 < anisoRadial v₁ v₂ x := by
  refine lt_of_le_of_ne (anisoRadial_nonneg v₁ v₂ x) fun heq ↦ hx ?_
  have h0 := (add_eq_zero_iff_of_nonneg (Real.rpow_nonneg (abs_nonneg x.1) v₁)
    (Real.rpow_nonneg (abs_nonneg x.2) v₂)).mp (by rw [← anisoRadial_def]; exact heq.symm)
  simp only [Real.rpow_eq_zero (abs_nonneg _) hv₁.ne',
    Real.rpow_eq_zero (abs_nonneg _) hv₂.ne', abs_eq_zero] at h0
  exact Prod.ext h0.1 h0.2

/-- Generalized homogeneity `(2.5)` of $\rho$:
$\rho(\lambda^{1/\upsilon_1} x_1, \lambda^{1/\upsilon_2} x_2) = \lambda \rho(\mathbf{x})$. -/
theorem anisoRadial_scaling {v₁ v₂ lam : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hlam : 0 < lam)
    (x : ℝ × ℝ) :
    anisoRadial v₁ v₂ (lam ^ (1 / v₁) * x.1, lam ^ (1 / v₂) * x.2) =
      lam * anisoRadial v₁ v₂ x := by
  simp only [anisoRadial_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam (1 / v₁)),
    abs_of_pos (Real.rpow_pos_of_pos hlam (1 / v₂)),
    Real.mul_rpow (Real.rpow_nonneg hlam.le _) (abs_nonneg _), ← Real.rpow_mul hlam.le,
    one_div_mul_cancel hv₁.ne', one_div_mul_cancel hv₂.ne', Real.rpow_one]
  ring

/-- Projection onto the anisotropic unit level set $\mathcal{S}_1 = \{\rho = 1\}$ has
$\rho$-value $1$. -/
theorem anisoRadial_proj_eq_one {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    anisoRadial v₁ v₂
      (x.1 / (anisoRadial v₁ v₂ x) ^ (1 / v₁), x.2 / (anisoRadial v₁ v₂ x) ^ (1 / v₂)) = 1 := by
  have hr := anisoRadial_pos_of_ne_zero hv₁ hv₂ hx
  have hsc := anisoRadial_scaling hv₁ hv₂ hr
    (x.1 / (anisoRadial v₁ v₂ x) ^ (1 / v₁), x.2 / (anisoRadial v₁ v₂ x) ^ (1 / v₂))
  simp only [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne'] at hsc
  exact mul_left_cancel₀ hr.ne' (hsc.symm.trans (mul_one _).symm)

/-- Representation `\eqref{tildeL}` of a generalized invariant function on $\mathbb{R}^2_0$:
$L(\mathbf{x}) = L(x_1 / \rho(\mathbf{x})^{1/\upsilon_1},
x_2 / \rho(\mathbf{x})^{1/\upsilon_2})$. -/
theorem IsGeneralizedInvariant.eq_proj {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hL : IsGeneralizedInvariant v₁ v₂ L) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    L x = L (x.1 / (anisoRadial v₁ v₂ x) ^ (1 / v₁), x.2 / (anisoRadial v₁ v₂ x) ^ (1 / v₂)) := by
  have hr := anisoRadial_pos_of_ne_zero hv₁ hv₂ hx
  have hy_ne : (x.1 / (anisoRadial v₁ v₂ x) ^ (1 / v₁),
      x.2 / (anisoRadial v₁ v₂ x) ^ (1 / v₂)) ≠ (0, 0) := fun hy ↦ by
    have h1 := congrArg Prod.fst hy; have h2 := congrArg Prod.snd hy
    simp only [div_eq_zero_iff, (Real.rpow_pos_of_pos hr _).ne', or_false] at h1 h2
    exact hx (Prod.ext h1 h2)
  have hsc := hL (anisoRadial v₁ v₂ x) hr
    (x.1 / (anisoRadial v₁ v₂ x) ^ (1 / v₁), x.2 / (anisoRadial v₁ v₂ x) ^ (1 / v₂)) hy_ne
  simpa only [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne'] using hsc

/-- Boundedness of a continuous generalized invariant function on $\mathbb{R}^2_0$ via
compactness of the unit level set $\mathcal{S}_1 = \{\rho(\mathbf{x}) = 1\}$. -/
theorem IsGeneralizedInvariant.bdd_of_continuousOn {v₁ v₂ : ℝ} {L : ℝ × ℝ → ℝ}
    (hL : IsGeneralizedInvariant v₁ v₂ L)
    (hcont : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)}) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ × ℝ, x ≠ (0, 0) → |L x| ≤ C := by
  let S₁ : Set (ℝ × ℝ) := {x : ℝ × ℝ | anisoRadial v₁ v₂ x = 1}
  have hcont_rho : Continuous (anisoRadial v₁ v₂) :=
    ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hv₁.le).add
      ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂.le)
  have hsub_ne : S₁ ⊆ {x : ℝ × ℝ | x ≠ (0, 0)} := fun y hy hy0 ↦ by
    simp only [S₁, Set.mem_ofPred_eq, hy0, anisoRadial_apply, abs_zero,
      Real.zero_rpow hv₁.ne', Real.zero_rpow hv₂.ne', add_zero] at hy; norm_num at hy
  have hsub_box : S₁ ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := fun y hy ↦ by
    simp only [S₁, Set.mem_ofPred_eq, anisoRadial_def] at hy
    have hbd : ∀ {a v : ℝ}, 0 < v → a ^ v ≤ 1 → a ≤ 1 := fun hv hle ↦ by
      by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt hv]
    exact ⟨abs_le.mp (hbd hv₁ (by linarith [Real.rpow_nonneg (abs_nonneg y.2) v₂])),
      abs_le.mp (hbd hv₂ (by linarith [Real.rpow_nonneg (abs_nonneg y.1) v₁]))⟩
  rcases ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_eq hcont_rho continuous_const) hsub_box).exists_bound_of_continuousOn
    (hcont.mono hsub_ne) with ⟨C, hC⟩
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun x hx ↦ ?_⟩
  let y := (x.1 / (anisoRadial v₁ v₂ x) ^ (1 / v₁), x.2 / (anisoRadial v₁ v₂ x) ^ (1 / v₂))
  rw [hL.eq_proj hv₁ hv₂ hx, ← Real.norm_eq_abs]
  exact le_trans (hC y (anisoRadial_proj_eq_one hv₁ hv₂ hx)) (le_max_left C 1)

/-! ### $\ell^p$-Equivalence (`\eqref{rhosp2}`) -/

/-- The $\ell^p$-type anisotropic radial function
$\rho_p(\mathbf{x}) := (|x_1|^{p\upsilon_1} + |x_2|^{p\upsilon_2})^{1/p}$ (`\eqref{rhosp2}`). -/
noncomputable def anisoRadialP (p v₁ v₂ : ℝ) (x : ℝ × ℝ) : ℝ :=
  (|x.1| ^ (p * v₁) + |x.2| ^ (p * v₂)) ^ (1 / p)

/-- Definitional unfolding of `anisoRadialP`. -/
theorem anisoRadialP_def (p v₁ v₂ : ℝ) (x : ℝ × ℝ) :
    anisoRadialP p v₁ v₂ x = (|x.1| ^ (p * v₁) + |x.2| ^ (p * v₂)) ^ (1 / p) := by
  unfold anisoRadialP; rfl

/-- Evaluation of `anisoRadialP` on a pair `(x₁, x₂)`. -/
@[simp]
theorem anisoRadialP_apply (p v₁ v₂ x₁ x₂ : ℝ) :
    anisoRadialP p v₁ v₂ (x₁, x₂) = (|x₁| ^ (p * v₁) + |x₂| ^ (p * v₂)) ^ (1 / p) := by
  unfold anisoRadialP; rfl

/-- Equivalence of $\rho_p$ and $\rho$ (`\eqref{rhosp2}`): for every $p > 0$, there exist
$0 < C_1 \le C_2$ such that $C_1 \rho(\mathbf{x}) \le \rho_p(\mathbf{x}) \le C_2 \rho(\mathbf{x})$
for all $\mathbf{x} \in \mathbb{R}^2$. -/
theorem anisoRadialP_equiv {p : ℝ} (v₁ v₂ : ℝ) (hp : 0 < p) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ x : ℝ × ℝ,
      C₁ * anisoRadial v₁ v₂ x ≤ anisoRadialP p v₁ v₂ x ∧
      anisoRadialP p v₁ v₂ x ≤ C₂ * anisoRadial v₁ v₂ x := by
  refine ⟨1 / 2, (2 : ℝ) ^ (1 / p), by norm_num,
    le_trans (by norm_num) (Real.one_le_rpow one_le_two (by positivity)), fun x ↦ ?_⟩
  let a : ℝ := |x.1| ^ v₁; let b : ℝ := |x.2| ^ v₂
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  rw [show anisoRadialP p v₁ v₂ x = (a ^ p + b ^ p) ^ (1 / p) by
      rw [anisoRadialP_def, mul_comm p v₁, mul_comm p v₂,
        Real.rpow_mul (abs_nonneg x.1), Real.rpow_mul (abs_nonneg x.2)], anisoRadial_def]
  have hsingle : ∀ {u : ℝ}, 0 ≤ u → u ^ p ≤ a ^ p + b ^ p → u ≤ (a ^ p + b ^ p) ^ (1 / p) :=
    fun {u} hu hle ↦ (by rw [← Real.rpow_mul hu, mul_one_div_cancel hp.ne', Real.rpow_one] :
      u = (u ^ p) ^ (1 / p)).trans_le (Real.rpow_le_rpow (by positivity) hle (by positivity))
  have ha_le := hsingle ha (le_add_of_nonneg_right (Real.rpow_nonneg hb p))
  have hb_le := hsingle hb (le_add_of_nonneg_left (Real.rpow_nonneg ha p))
  have hsum_le : a ^ p + b ^ p ≤ 2 * (a + b) ^ p := by
    have := Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) hp.le
    have := Real.rpow_le_rpow hb (le_add_of_nonneg_left ha) hp.le; linarith
  exact ⟨by change (1 / 2) * (a + b) ≤ _; linarith,
    (Real.rpow_le_rpow (by positivity) hsum_le (by positivity)).trans_eq (by
      rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (add_nonneg ha hb),
        mul_one_div_cancel hp.ne', Real.rpow_one])⟩

/-! ### Anisotropic Dyadic Shells and Integrability Criteria (`(2.6)`) -/

private def posOpenQuad : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2}
private noncomputable def anisoBox (v₁ v₂ r : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioc 0 (r ^ (1 / v₁)) ×ˢ Set.Ioc 0 (r ^ (1 / v₂))
private noncomputable def dyadicShell (v₁ v₂ : ℝ) (k : ℤ) : Set (ℝ × ℝ) :=
  anisoBox v₁ v₂ ((2 : ℝ) ^ (k + 1)) \ anisoBox v₁ v₂ ((2 : ℝ) ^ k)

private lemma measurableSet_dyadicShell (v₁ v₂ : ℝ) (k : ℤ) :
    MeasurableSet (dyadicShell v₁ v₂ k) :=
  (measurableSet_Ioc.prod measurableSet_Ioc).diff (measurableSet_Ioc.prod measurableSet_Ioc)

private lemma mem_anisoBox_iff {v₁ v₂ r : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hr : 0 < r)
    {x : ℝ × ℝ} :
    x ∈ anisoBox v₁ v₂ r ↔ 0 < x.1 ∧ 0 < x.2 ∧ max (x.1 ^ v₁) (x.2 ^ v₂) ≤ r := by
  have hinv : ∀ {a v : ℝ}, 0 < a → 0 < v → (a ≤ r ^ (1 / v) ↔ a ^ v ≤ r) := fun {a v} ha hv ↦
    ⟨fun h ↦ (Real.rpow_le_rpow ha.le h hv.le).trans_eq
        (by rw [← Real.rpow_mul hr.le, one_div_mul_cancel hv.ne', Real.rpow_one]),
     fun h ↦ (by rw [← Real.rpow_mul ha.le, mul_one_div_cancel hv.ne', Real.rpow_one] :
        a = (a ^ v) ^ (1 / v)).trans_le (Real.rpow_le_rpow (by positivity) h (by positivity))⟩
  simp only [anisoBox, Set.mem_prod, Set.mem_Ioc, max_le_iff]
  exact ⟨fun ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦ ⟨h1a, h2a, (hinv h1a hv₁).1 h1b, (hinv h2a hv₂).1 h2b⟩,
    fun ⟨h1a, h2a, h1b, h2b⟩ ↦ ⟨⟨h1a, (hinv h1a hv₁).2 h1b⟩, ⟨h2a, (hinv h2a hv₂).2 h2b⟩⟩⟩

private lemma anisoBox_mono {v₁ v₂ r₁ r₂ : ℝ} (_ : 0 < v₁) (_ : 0 < v₂)
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) : anisoBox v₁ v₂ r₁ ⊆ anisoBox v₁ v₂ r₂ :=
  Set.prod_mono (Set.Ioc_subset_Ioc_right (Real.rpow_le_rpow hr₁ hr (by positivity)))
    (Set.Ioc_subset_Ioc_right (Real.rpow_le_rpow hr₁ hr (by positivity)))

private lemma pairwise_disjoint_dyadicShell {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Pairwise fun k₁ k₂ ↦ Disjoint (dyadicShell v₁ v₂ k₁) (dyadicShell v₁ v₂ k₂) := by
  intro k₁ k₂ hne; wlog hlt : k₁ < k₂
  · exact (this hv₁ hv₂ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hsub := anisoBox_mono hv₁ hv₂ (by positivity)
    (zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hlt))
  exact Set.disjoint_iff.mpr fun _ ⟨hx₁, hx₂⟩ ↦ hx₂.2 (hsub hx₁.1)

private lemma volume_anisoBox {v₁ v₂ r : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hr : 0 ≤ r) :
    volume (anisoBox v₁ v₂ r) = ENNReal.ofReal (r ^ anisoOrder v₁ v₂) := by
  have hord : 0 < anisoOrder v₁ v₂ := by
    rw [anisoOrder_def]; exact add_pos (one_div_pos.mpr hv₁) (one_div_pos.mpr hv₂)
  rw [anisoBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    sub_zero, sub_zero, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr _), ← Real.rpow_add' hr,
    ← anisoOrder_def]; exact hord.ne'

private lemma volume_dyadicShell {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (k : ℤ) :
    volume (dyadicShell v₁ v₂ k) =
      ENNReal.ofReal (((2 : ℝ) ^ anisoOrder v₁ v₂ - 1) * ((2 : ℝ) ^ k) ^ anisoOrder v₁ v₂) := by
  have hsub := anisoBox_mono hv₁ hv₂ (by positivity)
    (zpow_le_zpow_right₀ one_le_two (by omega : k ≤ k + 1))
  have hfin : volume (anisoBox v₁ v₂ ((2 : ℝ) ^ k)) ≠ ⊤ := by
    rw [volume_anisoBox hv₁ hv₂ (by positivity)]; exact ENNReal.ofReal_ne_top
  rw [dyadicShell, measure_sdiff hsub (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet
    hfin, volume_anisoBox hv₁ hv₂ (by positivity), volume_anisoBox hv₁ hv₂ (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), mul_comm ((2 : ℝ) ^ k),
    Real.mul_rpow zero_le_two (by positivity)]; ring

private lemma anisoRadial_bounds_of_mem_dyadicShell {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {k : ℤ} {x : ℝ × ℝ} (hx : x ∈ dyadicShell v₁ v₂ k) :
    (2 : ℝ) ^ k < anisoRadial v₁ v₂ x ∧ anisoRadial v₁ v₂ x ≤ 4 * (2 : ℝ) ^ k := by
  rcases (mem_anisoBox_iff hv₁ hv₂ (by positivity)).mp hx.1 with ⟨h1, h2, hmax⟩
  have hgt : (2 : ℝ) ^ k < max (x.1 ^ v₁) (x.2 ^ v₂) := by
    by_contra hle; push Not at hle
    exact hx.2 ((mem_anisoBox_iff hv₁ hv₂ (by positivity)).mpr ⟨h1, h2, hle⟩)
  rw [anisoRadial_def, abs_of_pos h1, abs_of_pos h2]
  have h2k : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := zpow_add_one₀ two_ne_zero k
  exact ⟨hgt.trans_le (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity))),
    by linarith [(max_le_iff.mp hmax).1, (max_le_iff.mp hmax).2]⟩

private lemma exists_dyadicShell_of_mem_posOpenQuad {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {x : ℝ × ℝ} (hx : x ∈ posOpenQuad) : ∃ k : ℤ, x ∈ dyadicShell v₁ v₂ k := by
  let y := Real.logb 2 (max (x.1 ^ v₁) (x.2 ^ v₂)); let k : ℤ := ⌈y⌉ - 1
  have hm_eq := Real.rpow_logb zero_lt_two one_lt_two.ne'
    (lt_max_of_lt_left (Real.rpow_pos_of_pos hx.1 v₁) : 0 < max (x.1 ^ v₁) (x.2 ^ v₂))
  have hhi : max (x.1 ^ v₁) (x.2 ^ v₂) ≤ (2 : ℝ) ^ (k + 1) := by
    rw [← hm_eq, ← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (by have := Int.le_ceil y; dsimp [k]; push_cast; linarith)
  have hlo : (2 : ℝ) ^ k < max (x.1 ^ v₁) (x.2 ^ v₂) := by
    rw [← hm_eq, ← Real.rpow_intCast]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (by have := Int.ceil_lt_add_one y; dsimp [k]; push_cast; linarith)
  exact ⟨k, (mem_anisoBox_iff hv₁ hv₂ (by positivity)).mpr ⟨hx.1, hx.2, hhi⟩, fun hb ↦ by
    rcases (mem_anisoBox_iff hv₁ hv₂ (by positivity)).mp hb with ⟨_, _, hbad⟩; linarith⟩

private lemma anisoBox_eq_iUnion_dyadicShell {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (k₀ : ℤ) :
    anisoBox v₁ v₂ ((2 : ℝ) ^ (k₀ + 1)) =
      ⋃ n : ℕ, dyadicShell v₁ v₂ (k₀ + (-1 : ℤ) * (n : ℤ)) := by
  ext x; simp only [Set.mem_iUnion]; refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦
    anisoBox_mono hv₁ hv₂ (by positivity) (zpow_le_zpow_right₀ one_le_two (by omega)) hn.1⟩
  have h := (mem_anisoBox_iff hv₁ hv₂ (by positivity)).mp hx
  obtain ⟨k, hk⟩ := exists_dyadicShell_of_mem_posOpenQuad hv₁ hv₂ ⟨h.1, h.2.1⟩
  have hle : k ≤ k₀ := by
    by_contra hgt; push Not at hgt; exact hk.2 (anisoBox_mono hv₁ hv₂ (by positivity)
      (zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hgt)) hx)
  exact ⟨(k₀ - k).toNat, by rwa [show k₀ + (-1 : ℤ) * ((k₀ - k).toNat : ℤ) = k by omega]⟩

private lemma compl_anisoBox_eq_iUnion_dyadicShell {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (k₀ : ℤ) :
    posOpenQuad \ anisoBox v₁ v₂ ((2 : ℝ) ^ k₀) =
      ⋃ n : ℕ, dyadicShell v₁ v₂ (k₀ + (1 : ℤ) * (n : ℤ)) := by
  ext x; simp only [Set.mem_sdiff, Set.mem_iUnion]; constructor
  · rintro ⟨hx_quad, hx_not⟩
    obtain ⟨k, hk⟩ := exists_dyadicShell_of_mem_posOpenQuad hv₁ hv₂ hx_quad
    have hle : k₀ ≤ k := by
      by_contra hlt; push Not at hlt; exact hx_not (anisoBox_mono hv₁ hv₂ (by positivity)
        (zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hlt)) hk.1)
    exact ⟨(k - k₀).toNat, by rwa [show k₀ + (1 : ℤ) * ((k - k₀).toNat : ℤ) = k by omega]⟩
  · rintro ⟨n, hn⟩
    have h := (mem_anisoBox_iff hv₁ hv₂ (by positivity)).mp hn.1
    exact ⟨⟨h.1, h.2.1⟩, fun hmem ↦ hn.2 (anisoBox_mono hv₁ hv₂ (by positivity)
      (zpow_le_zpow_right₀ one_le_two (by omega : k₀ ≤ k₀ + (1 : ℤ) * (n : ℤ))) hmem)⟩

private lemma measurable_anisoRadial_rpow (v₁ v₂ w : ℝ) :
    Measurable (fun x : ℝ × ℝ ↦ (anisoRadial v₁ v₂ x) ^ w) := by
  have h1 := (continuous_abs.comp (continuous_fst : Continuous fun x : ℝ × ℝ ↦ x.1)).measurable
  have h2 := (continuous_abs.comp (continuous_snd : Continuous fun x : ℝ × ℝ ↦ x.2)).measurable
  simpa only [Function.comp_apply, Pi.add_apply, anisoRadial_def] using
    ((h1.pow_const v₁).add (h2.pow_const v₂)).pow_const w

private lemma integrableOn_iUnion_dyadicShell_iff {v₁ v₂ w : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hw : 0 < w) (k₀ : ℤ) {dir : ℤ} (hdir : dir = 1 ∨ dir = -1) :
    IntegrableOn (fun x : ℝ × ℝ ↦ (anisoRadial v₁ v₂ x) ^ (-w))
      (⋃ n : ℕ, dyadicShell v₁ v₂ (k₀ + dir * (n : ℤ))) volume ↔
      (dir : ℝ) * (anisoOrder v₁ v₂ - w) < 0 := by
  let υ := anisoOrder v₁ v₂
  have hυ : 0 < υ := by dsimp [υ]; rw [anisoOrder_def]; positivity
  let cυ : ℝ := (2 : ℝ) ^ υ - 1; have hcυ : 0 < cυ := sub_pos.mpr (Real.one_lt_rpow one_lt_two hυ)
  let C₀ : ℝ := cυ * (2 : ℝ) ^ ((k₀ : ℝ) * (υ - w)); let r : ℝ := (2 : ℝ) ^ ((dir : ℝ) * (υ - w))
  let g : ℝ × ℝ → ℝ := fun x ↦ (anisoRadial v₁ v₂ x) ^ (-w)
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      dyadicShell v₁ v₂ (k₀ + dir * (n : ℤ))) := fun m n hmn ↦
    pairwise_disjoint_dyadicShell hv₁ hv₂ fun heq ↦ hmn (by rcases hdir with rfl | rfl <;> omega)
  have hshell_eq : ∀ n : ℕ, let k := k₀ + dir * (n : ℤ)
      ((2 : ℝ) ^ k) ^ (-w) * (cυ * ((2 : ℝ) ^ k) ^ υ) = C₀ * r ^ n := fun n ↦ by
    dsimp only; rw [mul_left_comm, ← Real.rpow_add (by positivity), ← Real.rpow_intCast,
      ← Real.rpow_mul zero_le_two, show ((k₀ + dir * (n : ℤ) : ℤ) : ℝ) * (-w + υ) =
        (k₀ : ℝ) * (υ - w) + (n : ℝ) * ((dir : ℝ) * (υ - w)) by push_cast; ring,
      Real.rpow_add zero_lt_two]
    dsimp [C₀, r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ)]; ring
  have hlint_eq := lintegral_iUnion (μ := volume) (fun n : ℕ ↦
    measurableSet_dyadicShell v₁ v₂ (k₀ + dir * (n : ℤ))) hdisj (fun x ↦ ENNReal.ofReal (g x))
  have hterm_le : ∀ n : ℕ, ∫⁻ x in dyadicShell v₁ v₂ (k₀ + dir * (n : ℤ)),
      ENNReal.ofReal (g x) ∂volume ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal r) ^ n := fun n ↦ by
    let k := k₀ + dir * (n : ℤ)
    refine (setLIntegral_mono_ae' (measurableSet_dyadicShell v₁ v₂ k) (ae_of_all _ fun x hx ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
        (anisoRadial_bounds_of_mem_dyadicShell hv₁ hv₂ hx).1.le
        (neg_nonpos.mpr hw.le)))).trans_eq ?_
    rw [setLIntegral_const, volume_dyadicShell hv₁ hv₂ k, ← ENNReal.ofReal_mul (by positivity),
      hshell_eq n, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  have hterm_ge : ∀ n : ℕ, ENNReal.ofReal ((4 : ℝ) ^ (-w) * C₀) * (ENNReal.ofReal r) ^ n ≤
      ∫⁻ x in dyadicShell v₁ v₂ (k₀ + dir * (n : ℤ)), ENNReal.ofReal (g x) ∂volume := fun n ↦ by
    let k := k₀ + dir * (n : ℤ)
    have h1 : ENNReal.ofReal ((4 : ℝ) ^ (-w) * C₀) * (ENNReal.ofReal r) ^ n =
        ENNReal.ofReal ((4 : ℝ) ^ (-w) * ((2 : ℝ) ^ k) ^ (-w)) * volume (dyadicShell v₁ v₂ k) := by
      rw [volume_dyadicShell hv₁ hv₂ k, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
        hshell_eq n, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        mul_assoc]
    rw [h1, ← setLIntegral_const]
    refine setLIntegral_mono_ae' (measurableSet_dyadicShell v₁ v₂ k) (ae_of_all _ fun x hx ↦
      ENNReal.ofReal_le_ofReal (by
        have hb := anisoRadial_bounds_of_mem_dyadicShell hv₁ hv₂ hx
        rw [← Real.mul_rpow zero_le_four (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (lt_trans (by positivity) hb.1) hb.2
          (neg_nonpos.mpr hw.le)))
  constructor
  · intro hint; by_contra hnot; push Not at hnot
    have hr_enn : 1 ≤ ENNReal.ofReal r := by
      simpa using ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two hnot)
    let c₀ : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ (-w) * C₀)
    have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr (by positivity)
    have hlt_top := hint.setLIntegral_lt_top; rw [hlint_eq] at hlt_top
    let I := ∑' n : ℕ, ∫⁻ x in dyadicShell v₁ v₂ (k₀ + dir * (n : ℤ)),
      ENNReal.ofReal (g x) ∂volume
    obtain ⟨N, hN⟩ := exists_nat_gt (I.toReal / c₀.toReal)
    have hsum_le : (N : ℝ≥0∞) * c₀ ≤ I := calc
      (N : ℝ≥0∞) * c₀ = ∑ _ ∈ Finset.range N, c₀ := by simp [nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range N, ∫⁻ x in dyadicShell v₁ v₂ (k₀ + dir * (n : ℤ)),
            ENNReal.ofReal (g x) ∂volume := Finset.sum_le_sum fun n _ ↦
          (le_mul_of_one_le_right' (one_le_pow₀ hr_enn)).trans (hterm_ge n)
      _ ≤ I := sum_le_tsum (Finset.range N)
    have := ENNReal.toReal_mono hlt_top.ne hsum_le
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    linarith [(div_lt_iff₀ (ENNReal.toReal_pos hc₀_pos.ne' ENNReal.ofReal_ne_top)).mp hN]
  · intro hlt
    have hr_enn := ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hlt)
    refine ⟨(measurable_anisoRadial_rpow v₁ v₂ (-w)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (setLIntegral_mono_ae'
      (MeasurableSet.iUnion fun _ ↦ measurableSet_dyadicShell v₁ v₂ _)
      (ae_of_all _ fun x _ ↦ by
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (anisoRadial_nonneg v₁ v₂ x) _)])).trans_lt ?_
    rw [hlint_eq]; refine (tsum_le_tsum hterm_le).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_enn))

private lemma integrableOn_quadrantSymmetric_iff {g : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hg1 : ∀ x : ℝ × ℝ, g (-x.1, x.2) = g x) (hg2 : ∀ x : ℝ × ℝ, g (x.1, -x.2) = g x)
    (hS1 : ∀ x : ℝ × ℝ, (-x.1, x.2) ∈ S ↔ x ∈ S)
    (hS2 : ∀ x : ℝ × ℝ, (x.1, -x.2) ∈ S ↔ x ∈ S) :
    IntegrableOn g S volume ↔ IntegrableOn g (S ∩ posOpenQuad) volume := by
  refine ⟨fun h ↦ h.mono_set Set.inter_subset_left, fun hpp ↦ ?_⟩
  let e1 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)).toMeasurableEquiv
  let e2 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.neg ℝ)).toMeasurableEquiv
  have hmp1 : MeasurePreserving e1 volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hmp2 : MeasurePreserving e2 volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hnp : IntegrableOn g (S ∩ {x : ℝ × ℝ | x.1 < 0 ∧ 0 < x.2}) volume := by
    have hpre := (hmp1.integrableOn_comp_preimage e1.measurableEmbedding).mpr hpp
    rw [show e1 ⁻¹' (S ∩ posOpenQuad) = S ∩ {x : ℝ × ℝ | x.1 < 0 ∧ 0 < x.2} from by
      ext x; change (-x.1, x.2) ∈ S ∩ posOpenQuad ↔ _; simp [posOpenQuad, hS1 x],
      show g ∘ e1 = g from funext hg1] at hpre; exact hpre
  have hpos2 : IntegrableOn g (S ∩ {x : ℝ × ℝ | x.1 ≠ 0 ∧ 0 < x.2}) volume :=
    (hpp.union hnp).mono_set fun x ⟨hx, h1, h2⟩ ↦ (lt_or_gt_of_ne h1).elim
      (fun h ↦ Or.inr ⟨hx, h, h2⟩) (fun h ↦ Or.inl ⟨hx, h, h2⟩)
  have hneg2 : IntegrableOn g (S ∩ {x : ℝ × ℝ | x.1 ≠ 0 ∧ x.2 < 0}) volume := by
    have hpre := (hmp2.integrableOn_comp_preimage e2.measurableEmbedding).mpr hpos2
    rw [show e2 ⁻¹' (S ∩ {x : ℝ × ℝ | x.1 ≠ 0 ∧ 0 < x.2}) =
        S ∩ {x : ℝ × ℝ | x.1 ≠ 0 ∧ x.2 < 0} from by
      ext x; change (x.1, -x.2) ∈ S ∩ {x : ℝ × ℝ | x.1 ≠ 0 ∧ 0 < x.2} ↔ _; simp [hS2 x],
      show g ∘ e2 = g from funext hg2] at hpre; exact hpre
  have hall : IntegrableOn g (S ∩ {x : ℝ × ℝ | x.1 ≠ 0 ∧ x.2 ≠ 0}) volume :=
    (hpos2.union hneg2).mono_set fun x ⟨hx, h1, h2⟩ ↦ (lt_or_gt_of_ne h2).elim
      (fun h ↦ Or.inr ⟨hx, h1, h⟩) (fun h ↦ Or.inl ⟨hx, h1, h⟩)
  have haxes : volume {x : ℝ × ℝ | x.1 = 0 ∨ x.2 = 0} = 0 := by
    rw [show {x : ℝ × ℝ | x.1 = 0 ∨ x.2 = 0} =
        (({0} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set ℝ)) by ext x; simp]
    exact measure_union_null
      (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul])
      (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero])
  refine hall.congr_set_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr haxes] with x (hx : ¬ (x.1 = 0 ∨ x.2 = 0))
  rw [not_or] at hx
  exact ⟨fun h ↦ ⟨h, hx.1, hx.2⟩, fun h ↦ h.1⟩

private lemma exists_anisoBox_sandwich {v₁ v₂ delta : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hdelta : 0 < delta) :
    (∃ k₁ : ℤ, anisoBox v₁ v₂ ((2 : ℝ) ^ k₁) ⊆ {x : ℝ × ℝ | l1Norm2 x < delta} ∩ posOpenQuad) ∧
    (∃ k₂ : ℤ, {x : ℝ × ℝ | l1Norm2 x ≤ delta} ∩ posOpenQuad ⊆ anisoBox v₁ v₂ ((2 : ℝ) ^ k₂)) := by
  have hm_pos : 0 < min ((delta / 2) ^ v₁) ((delta / 2) ^ v₂) := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hm_pos (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (max (delta ^ v₁) (delta ^ v₂)) one_lt_two
  refine ⟨⟨-(n₁ : ℤ), fun x hx ↦ ?_⟩, ⟨(n₂ : ℤ), fun x ⟨hx_norm, h1p, h2p⟩ ↦ ?_⟩⟩
  · have hk₁ : (2 : ℝ) ^ (-(n₁ : ℤ)) < min ((delta / 2) ^ v₁) ((delta / 2) ^ v₂) := by
      simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using hn₁
    rcases (mem_anisoBox_iff hv₁ hv₂ (by positivity)).mp hx with ⟨h1p, h2p, hmax⟩
    have hinv : ∀ {a v : ℝ}, 0 < a → a ^ v < (delta / 2) ^ v → 0 < v → a < delta / 2 :=
      fun {a v} ha hlt hv ↦ (by rw [← Real.rpow_mul ha.le, mul_one_div_cancel hv.ne',
        Real.rpow_one] : a = (a ^ v) ^ (1 / v)).trans_lt
        ((Real.rpow_lt_rpow (by positivity) hlt (by positivity)).trans_eq
          (by rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hv.ne', Real.rpow_one]))
    refine ⟨?_, h1p, h2p⟩
    simp only [Set.mem_ofPred_eq, l1Norm2_def, abs_of_pos h1p, abs_of_pos h2p]
    linarith [hinv h1p ((max_le_iff.mp hmax).1.trans_lt (hk₁.trans_le (min_le_left _ _))) hv₁,
      hinv h2p ((max_le_iff.mp hmax).2.trans_lt (hk₁.trans_le (min_le_right _ _))) hv₂]
  · have hx_le : x.1 + x.2 ≤ delta := by
      simpa only [Set.mem_ofPred_eq, l1Norm2_def, abs_of_pos h1p, abs_of_pos h2p] using hx_norm
    have h1le : x.1 ^ v₁ ≤ delta ^ v₁ := Real.rpow_le_rpow h1p.le (by linarith) hv₁.le
    have h2le : x.2 ^ v₂ ≤ delta ^ v₂ := Real.rpow_le_rpow h2p.le (by linarith) hv₂.le
    exact (mem_anisoBox_iff hv₁ hv₂ (by positivity)).mpr
      ⟨h1p, h2p, (max_le_max h1le h2le).trans (by simpa [zpow_natCast] using hn₂.le)⟩

/-- Anisotropic integrability criterion `(2.6)` near the origin: for $\upsilon_1, \upsilon_2 > 0$,
$\delta > 0$, and $w > 0$, $\rho(\mathbf{x})^{-w}$ is integrable on $\{|\mathbf{x}| < \delta\}$
iff $w < \Upsilon = \upsilon_1^{-1} + \upsilon_2^{-1}$. -/
theorem integrableOn_anisoRadial_rpow_nhds_iff {v₁ v₂ delta w : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hdelta : 0 < delta) (hw : 0 < w) :
    IntegrableOn (fun x : ℝ × ℝ ↦ (anisoRadial v₁ v₂ x) ^ (-w)) {x | l1Norm2 x < delta} volume ↔
      w < anisoOrder v₁ v₂ := by
  rw [integrableOn_quadrantSymmetric_iff (fun _ ↦ by simp [anisoRadial_def])
    (fun _ ↦ by simp [anisoRadial_def]) (fun _ ↦ by simp [l1Norm2_def])
    (fun _ ↦ by simp [l1Norm2_def])]
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := exists_anisoBox_sandwich hv₁ hv₂ hdelta
  have hk₂' : {x : ℝ × ℝ | l1Norm2 x < delta} ∩ posOpenQuad ⊆
      anisoBox v₁ v₂ ((2 : ℝ) ^ (k₂ + 1)) := fun x ⟨hx, hq⟩ ↦
    anisoBox_mono hv₁ hv₂ (by positivity) (zpow_le_zpow_right₀ one_le_two (by omega))
      (hk₂ ⟨le_of_lt (show l1Norm2 x < delta from hx), hq⟩)
  constructor
  · intro hS; have hbox := hS.mono_set (by simpa [sub_add_cancel] using hk₁ :
      anisoBox v₁ v₂ ((2 : ℝ) ^ ((k₁ - 1) + 1)) ⊆ _)
    rw [anisoBox_eq_iUnion_dyadicShell hv₁ hv₂ (k₁ - 1),
      integrableOn_iUnion_dyadicShell_iff hv₁ hv₂ hw (k₁ - 1) (Or.inr rfl)] at hbox
    norm_num at hbox; linarith
  · intro hw_lt; refine IntegrableOn.mono_set ?_ hk₂'
    rw [anisoBox_eq_iUnion_dyadicShell hv₁ hv₂ k₂,
      integrableOn_iUnion_dyadicShell_iff hv₁ hv₂ hw k₂ (Or.inr rfl)]
    norm_num; linarith

/-- Anisotropic integrability criterion `(2.6)` at infinity: for $\upsilon_1, \upsilon_2 > 0$,
$\delta > 0$, and $w > 0$, $\rho(\mathbf{x})^{-w}$ is integrable on $\{|\mathbf{x}| > \delta\}$
iff $w > \Upsilon = \upsilon_1^{-1} + \upsilon_2^{-1}$. -/
theorem integrableOn_anisoRadial_rpow_compl_iff {v₁ v₂ delta w : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hdelta : 0 < delta) (hw : 0 < w) :
    IntegrableOn (fun x : ℝ × ℝ ↦ (anisoRadial v₁ v₂ x) ^ (-w)) {x | delta < l1Norm2 x} volume ↔
      anisoOrder v₁ v₂ < w := by
  rw [integrableOn_quadrantSymmetric_iff (fun _ ↦ by simp [anisoRadial_def])
    (fun _ ↦ by simp [anisoRadial_def]) (fun _ ↦ by simp [l1Norm2_def])
    (fun _ ↦ by simp [l1Norm2_def])]
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := exists_anisoBox_sandwich hv₁ hv₂ hdelta
  have hsub1 : {x : ℝ × ℝ | delta < l1Norm2 x} ∩ posOpenQuad ⊆
      posOpenQuad \ anisoBox v₁ v₂ ((2 : ℝ) ^ k₁) := fun x ⟨hx, hq⟩ ↦
    ⟨hq, fun hbox ↦ lt_asymm (hk₁ hbox).1 (show delta < l1Norm2 x from hx)⟩
  have hsub2 : posOpenQuad \ anisoBox v₁ v₂ ((2 : ℝ) ^ k₂) ⊆
      {x : ℝ × ℝ | delta < l1Norm2 x} ∩ posOpenQuad := fun x ⟨hq, hx⟩ ↦
    ⟨show delta < l1Norm2 x by by_contra hle; exact hx (hk₂ ⟨not_lt.mp hle, hq⟩), hq⟩
  constructor
  · intro hS; have hcomp := hS.mono_set hsub2
    rw [compl_anisoBox_eq_iUnion_dyadicShell hv₁ hv₂ k₂,
      integrableOn_iUnion_dyadicShell_iff hv₁ hv₂ hw k₂ (Or.inl rfl)] at hcomp
    norm_num at hcomp; linarith
  · intro hlt; refine IntegrableOn.mono_set ?_ hsub1
    rw [compl_anisoBox_eq_iUnion_dyadicShell hv₁ hv₂ k₁,
      integrableOn_iUnion_dyadicShell_iff hv₁ hv₂ hw k₁ (Or.inl rfl)]
    norm_num; linarith

/-! ### Key Kernel Integrability Bounds for Theorems 1–3 -/

private lemma integrableOn_neg_even {f : ℝ → ℝ} (hf : ∀ u : ℝ, f (-u) = f u) {s : Set ℝ}
    (hs : IntegrableOn f s volume) : IntegrableOn f (Neg.neg ⁻¹' s) volume := by
  have hpre := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding).mpr hs
  change IntegrableOn (f ∘ Neg.neg) (Neg.neg ⁻¹' s) volume at hpre
  rwa [show f ∘ Neg.neg = f from funext hf] at hpre

/-- Integrability of $(1 + u_1^2)^{-1}(1 + u_2^2)^{-1} \rho(\mathbf{u})^{-1}$ on
$\mathbb{R}^2$ when $\Upsilon > 1$ (Theorem 1). -/
theorem integrable_anisoRadial_inv_mul_sinc_bound {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hup : 1 < anisoOrder v₁ v₂) :
    Integrable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) volume := by
  let g : ℝ × ℝ → ℝ := fun u ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹
  have hg_meas : AEStronglyMeasurable g volume :=
    (((measurable_const.add (measurable_fst.pow_const 2)).inv.mul
      (measurable_const.add (measurable_snd.pow_const 2)).inv).mul
      (by simpa only [Real.rpow_neg_one] using
        measurable_anisoRadial_rpow v₁ v₂ (-1))).aestronglyMeasurable
  let B : Set (ℝ × ℝ) := {u : ℝ × ℝ | l1Norm2 u < 1}
  have hB : IntegrableOn g B volume := by
    have hrho : IntegrableOn (fun u : ℝ × ℝ ↦ (anisoRadial v₁ v₂ u)⁻¹) B volume := by
      simpa only [Real.rpow_neg_one] using
        (integrableOn_anisoRadial_rpow_nhds_iff hv₁ hv₂ zero_lt_one zero_lt_one).mpr hup
    refine hrho.mono' hg_meas.restrict (ae_of_all _ fun u ↦ ?_)
    have h3 : 0 ≤ (anisoRadial v₁ v₂ u)⁻¹ := inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u)
    rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg u.1]))
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg u.2])) (by positivity) zero_le_one)
      h3).trans_eq (by ring)
  have hBc : IntegrableOn g Bᶜ volume := by
    have hprod : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹) volume := by
      rw [Measure.volume_eq_prod]
      exact integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
    let c : ℝ := min ((1 / 2 : ℝ) ^ v₁) ((1 / 2 : ℝ) ^ v₂)
    have hB_meas : MeasurableSet B := (isOpen_lt (by
      rw [show l1Norm2 = fun u : ℝ × ℝ ↦ |u.1| + |u.2| from funext l1Norm2_def]
      exact (continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
      continuous_const).measurableSet
    refine (hprod.integrableOn.const_mul c⁻¹).mono' hg_meas.restrict ?_
    filter_upwards [ae_restrict_mem hB_meas.compl] with u hu
    have hge1 : 1 ≤ |u.1| + |u.2| := by
      simpa only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, l1Norm2_def] using hu
    have hc_le : c ≤ anisoRadial v₁ v₂ u := by
      rw [anisoRadial_def]; by_cases h1 : 1 / 2 ≤ |u.1|
      · exact (min_le_left _ _).trans ((Real.rpow_le_rpow (by norm_num) h1 hv₁.le).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)))
      · exact (min_le_right _ _).trans ((Real.rpow_le_rpow (by norm_num)
          (by linarith : 1 / 2 ≤ |u.2|) hv₂.le).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)))
    have h3 : 0 ≤ (anisoRadial v₁ v₂ u)⁻¹ := inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u)
    rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hc_le)
      (by positivity)).trans_eq (by ring)
  rw [← integrableOn_univ, ← Set.union_compl_self B]; exact hB.union hBc

/-- Integrability of $|u|^p (1 + u^2)^{-1}$ on $\mathbb{R}$ for $-1 < p < 1$. -/
theorem integrable_rpow_mul_one_add_sq_inv {p : ℝ} (hp1 : -1 < p) (hp2 : p < 1) :
    Integrable (fun u : ℝ ↦ |u| ^ p * (1 + u ^ 2)⁻¹) volume := by
  have hIoi : IntegrableOn (fun u : ℝ ↦ |u| ^ p * (1 + u ^ 2)⁻¹) (Set.Ioi 0) volume :=
    (Real.integrableOn_rpow_div_one_add_sq_Ioi (α := p + 1) (by linarith) (by linarith)).congr_fun
      (fun u (hu : 0 < u) ↦ by dsimp only; rw [add_sub_cancel_right, abs_of_pos hu, div_eq_mul_inv])
      measurableSet_Ioi
  have hIio : IntegrableOn (fun u : ℝ ↦ |u| ^ p * (1 + u ^ 2)⁻¹) (Set.Iio 0) volume := by
    rw [show (Set.Iio (0 : ℝ)) = Neg.neg ⁻¹' Set.Ioi 0 from by ext u; simp]
    exact integrableOn_neg_even (fun u ↦ by simp [abs_neg]) hIoi
  rw [← integrableOn_univ]; refine (hIio.union hIoi).congr_set_ae ?_
  filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ u : ℝ ∂volume, u ≠ 0)] with u hu
  exact ⟨fun _ ↦ lt_or_gt_of_ne hu, fun _ ↦ Set.mem_univ u⟩

/-- Integrability of $(1 + u_1^2)^{-1}(1 + u_2^2)^{-1} \rho(\mathbf{u})$ on $\mathbb{R}^2$
for $0 < \upsilon_1, \upsilon_2 < 1$ (Theorem 2 Part I). -/
theorem integrable_anisoRadial_mul_sinc_bound {v₁ v₂ : ℝ}
    (hv₁₀ : 0 < v₁) (hv₁₁ : v₁ < 1) (hv₂₀ : 0 < v₂) (hv₂₁ : v₂ < 1) :
    Integrable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * anisoRadial v₁ v₂ u) volume := by
  have hi1 := integrable_rpow_mul_one_add_sq_inv (lt_trans (by norm_num) hv₁₀) hv₁₁
  have hi2 := integrable_rpow_mul_one_add_sq_inv (lt_trans (by norm_num) hv₂₀) hv₂₁
  rw [Measure.volume_eq_prod]
  refine ((hi1.mul_prod integrable_inv_one_add_sq).add
    (integrable_inv_one_add_sq.mul_prod hi2)).congr (ae_of_all _ fun u ↦ ?_)
  simp only [Pi.add_apply, anisoRadial_def]; ring

/-- Integrability of $(1 + |\log |u||)(1 + u^2)^{-1}$ on $\mathbb{R}$ (Theorem 2 Part II). -/
theorem integrable_one_add_abs_log_mul_one_add_sq_inv :
    Integrable (fun u : ℝ ↦ (1 + |Real.log (|u|)|) * (1 + u ^ 2)⁻¹) volume := by
  let M : ℝ → ℝ := fun u ↦ (1 + u ^ 2)⁻¹ + 2 * (|u| ^ (-(1 / 2 : ℝ)) * (1 + u ^ 2)⁻¹) +
    2 * (|u| ^ (1 / 2 : ℝ) * (1 + u ^ 2)⁻¹)
  have hM : Integrable M volume := (integrable_inv_one_add_sq.add
    ((integrable_rpow_mul_one_add_sq_inv (by norm_num) (by norm_num)).const_mul 2)).add
    ((integrable_rpow_mul_one_add_sq_inv (by norm_num) (by norm_num)).const_mul 2)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (1 + |Real.log (|u|)|) * (1 + u ^ 2)⁻¹)
      volume := ((measurable_const.add (continuous_abs.measurable.comp
    (Real.measurable_log.comp continuous_abs.measurable))).mul
    (measurable_const.add (measurable_id.pow_const 2)).inv).aestronglyMeasurable
  refine hM.mono' hmeas ?_
  filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ u : ℝ ∂volume, u ≠ 0)] with u hu
  have ht : 0 < |u| := abs_pos.mpr hu
  have hlp := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (1 / 2 : ℝ))
  have hln := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-(1 / 2 : ℝ)))
  rw [Real.log_rpow ht] at hlp hln
  rw [Real.norm_of_nonneg (by positivity)]
  have habs_log : |Real.log (|u|)| ≤ 2 * |u| ^ (-(1 / 2 : ℝ)) + 2 * |u| ^ (1 / 2 : ℝ) :=
    abs_le.mpr
      ⟨by linarith [Real.rpow_nonneg ht.le (1 / 2 : ℝ)],
        by linarith [Real.rpow_nonneg ht.le (-(1 / 2 : ℝ))]⟩
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl habs_log)
    (by positivity : 0 ≤ (1 + u ^ 2)⁻¹)).trans_eq (by dsimp [M]; ring)

/-- Integrability of the $\mu$-weighted anisotropic slice kernel
$(1 / (|u|^{\upsilon_1} + 1)^{1/\upsilon_2})^\mu / (|u|^{\upsilon_1} + 1)$ on $\mathbb{R}$
when $\upsilon_1 + \mu \upsilon_1 / \upsilon_2 > 1$ (Theorem 3). -/
theorem integrable_inv_anisoRadial_slice_mu {v₁ v₂ mu : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hmu₀ : 0 < mu) (_ : mu < 1)
    (hcond : 1 < v₁ + mu * v₁ / v₂) :
    Integrable (fun u : ℝ ↦ (1 / (|u| ^ v₁ + 1) ^ (1 / v₂)) ^ mu / (|u| ^ v₁ + 1)) volume := by
  let g : ℝ → ℝ := fun u ↦ (1 / (|u| ^ v₁ + 1) ^ (1 / v₂)) ^ mu / (|u| ^ v₁ + 1)
  have hbase_pos : ∀ u : ℝ, 0 < |u| ^ v₁ + 1 := fun u ↦ by positivity
  have hpow1 : Continuous (fun u : ℝ ↦ |u| ^ v₁ + 1) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hv₁.le).add continuous_const
  have hcont : Continuous g :=
    ((continuous_const.div (hpow1.rpow_const fun u ↦ Or.inl (hbase_pos u).ne')
      fun u ↦ (Real.rpow_pos_of_pos (hbase_pos u) _).ne').rpow_const
      fun u ↦ Or.inl (div_pos zero_lt_one (Real.rpow_pos_of_pos (hbase_pos u) _)).ne').div
      hpow1 fun u ↦ (hbase_pos u).ne'
  have hIcc : IntegrableOn g (Set.Icc (-1) 1) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hIoi : IntegrableOn g (Set.Ioi 1) volume := by
    have hint := integrableOn_Ioi_rpow_of_lt (a := -(v₁ + mu * v₁ / v₂)) (by linarith) zero_lt_one
    refine hint.mono' hcont.measurable.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hpow_le : u ^ v₁ ≤ |u| ^ v₁ + 1 := by rw [abs_of_pos (zero_lt_one.trans hu)]; linarith
    rw [Real.norm_of_nonneg (by dsimp [g]; positivity),
      show g u = (|u| ^ v₁ + 1) ^ (-(1 + mu / v₂)) from by
        dsimp [g]; have ha := hbase_pos u
        rw [one_div, ← Real.rpow_neg ha.le, ← Real.rpow_mul ha.le, div_eq_mul_inv,
          ← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; ring]
    exact (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith) v₁) hpow_le
      (by linarith [div_pos hmu₀ hv₂])).trans_eq
      (by rw [← Real.rpow_mul (by linarith)]; congr 1; ring)
  have hIio : IntegrableOn g (Set.Iio (-1)) volume := by
    rw [show (Set.Iio (-1 : ℝ)) = Neg.neg ⁻¹' Set.Ioi 1 from by ext u; simp]
    exact integrableOn_neg_even (fun u ↦ by simp [g, abs_neg]) hIoi
  have huniv : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : x < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 1
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_le.mp h2)
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hIcc).union hIoi

end Papers.arxiv_2301_02015
