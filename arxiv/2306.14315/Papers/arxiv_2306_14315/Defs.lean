module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Yu. Glazyrina, Yu. S. Goryacheva, Sz.
   Gy. Révész, "The growth order of the optimal constants in Tur\'{a}n-Er\H{o}d type
   inequalities in $L^q(K,\mu)$", arXiv:2306.14315, https://arxiv.org/abs/2306.14315. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Plank.TarskiBang
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Polynomial

/-!
# Norms, Geometric Parameters, and Affine Invariance for Turán–Erőd Inequalities

Core definitions and basic invariance properties for the Turán–Erőd inverse Markov constant
$M_{n,q}(K, \mu)$ on compact subsets $K \subset \mathbb{C}$ with finite Borel measures $\mu$,
following Glazyrina, Goryacheva, and Révész (`arXiv:2306.14315`).

## Main declarations

- **Polynomial $L^q$/$L^\infty$ norms**: `lqNorm`, `linfNorm`, `lpNorm`, `linfNorm_eq_sSup_support`,
  `linfNorm_le_of_forall`, `le_linfNorm_of_mem_support`, `integrableOn_norm_rpow_of_isCompact`,
  `lqNorm_mono_set`, `linfNorm_mono_set`, `lpNorm_mono_set`, `lqNorm_C_mul`, `linfNorm_C_mul`,
  `lpNorm_C_mul`, `tendsto_lqNorm_linfNorm`, `linfNorm_derivative_div_le_of_tendsto_lq`,
  `turanErodConst_le_of_tendsto_lq`.
- **Polynomial class and Turán–Erőd constant**: `polyZerosIn`, `turanErodConst`,
  `turanErodConst_nonneg`, `turanErodConst_le_of_mem`,
  `turanErodConst_eq_zero_of_measure_zero`, `turanErodConst_zero`.
- **Diameter, width, slice, and Theorem 1 parameters**: `diam`, `exists_dist_eq_diam`,
  `dirWidth`, `width`, `width_nonneg`, `width_le_dirWidth`, `width_le_diam`,
  `width_eq_minimalWidth`, `kSlice`, `kSlice_neg_one_one`, `kSlice_eq_exp_arg`,
  `theorem1Threshold`, `theorem1Const`, `tendsto_theorem1Const`.
- **Affine invariance**: `affineMap`, `affineInv`, `diam_image_affineMap`, `width_image_affineMap`,
  `image_affineMap_kSlice`, `polyZerosIn_comp_affineInv`, `polyZerosIn_comp_affineMap`,
  `lpNorm_comp_affineInv`, `lpNorm_derivative_comp_affineInv`, `turanErodConst_affineMap`,
  `exists_affineMap_normalize`.

## Source correspondence

Source paper: `arXiv:2306.14315`, `main.tex`:
- Lines 140–154: `lqNorm`, `linfNorm`, `lpNorm`, `tendsto_lqNorm_linfNorm`.
- Lines 155–162 (`\label{mainconst}`): `diam`, `dirWidth`, `width`, `polyZerosIn`, `turanErodConst`.
- Lines 257–280 (`\label{Kdelta}`, `\label{theorem1}`): `kSlice`, `theorem1Threshold`,
  `theorem1Const`.
- Lines 316–350 (`\label{Kdeltanorm}`): `affineMap`, `affineInv`, `diam_image_affineMap`,
  `width_image_affineMap`, `image_affineMap_kSlice`, `polyZerosIn_comp_affineInv`,
  `lpNorm_comp_affineInv`, `lpNorm_derivative_comp_affineInv`, `turanErodConst_affineMap`,
  `exists_affineMap_normalize`, `kSlice_neg_one_one`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Polynomial Topology

namespace Papers.arxiv_2306_14315

private lemma tendsto_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun q : ℝ ↦ c ^ (1 / q)) Filter.atTop (𝓝 1) := by
  have hrpow : Filter.Tendsto (fun t : ℝ ↦ c ^ t) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (ContinuousAt.rpow (x := (0 : ℝ)) continuousAt_const continuousAt_id
      (Or.inl hc.ne')).tendsto
  exact hrpow.comp (tendsto_const_nhds.div_atTop tendsto_id)

private lemma csInf_mul_sub_image {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddBelow S)
    {a : ℝ} (ha : 0 < a) (c : ℝ) : sInf ((fun t : ℝ ↦ a * t - c) '' S) = a * sInf S - c := by
  have hbdd' : BddBelow ((fun u : ℝ ↦ a * u - c) '' S) := ⟨a * sInf S - c, fun _ ⟨u, hu, hu_eq⟩ ↦
    hu_eq ▸ sub_le_sub_right (mul_le_mul_of_nonneg_left (csInf_le hbdd hu) ha.le) c⟩
  refine le_antisymm ?_ (le_csInf (hS.image _) fun _ ⟨t, ht, ht_eq⟩ ↦
    ht_eq ▸ sub_le_sub_right (mul_le_mul_of_nonneg_left (csInf_le hbdd ht) ha.le) c)
  rw [le_sub_iff_add_le, ← inv_mul_le_iff₀ ha]; refine le_csInf hS fun t ht ↦ ?_
  rw [inv_mul_le_iff₀ ha, ← le_sub_iff_add_le]; exact csInf_le hbdd' ⟨t, ht, rfl⟩

private lemma csInf_mul_image {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddBelow S)
    {a : ℝ} (ha : 0 < a) : sInf ((fun x : ℝ ↦ a * x) '' S) = a * sInf S := by
  simpa [sub_zero] using csInf_mul_sub_image hS hbdd ha 0

private lemma csSup_mul_sub_image {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddAbove S)
    {a : ℝ} (ha : 0 < a) (c : ℝ) : sSup ((fun t : ℝ ↦ a * t - c) '' S) = a * sSup S - c := by
  have hbdd' : BddAbove ((fun u : ℝ ↦ a * u - c) '' S) := ⟨a * sSup S - c, fun _ ⟨u, hu, hu_eq⟩ ↦
    hu_eq ▸ sub_le_sub_right (mul_le_mul_of_nonneg_left (le_csSup hbdd hu) ha.le) c⟩
  refine le_antisymm (csSup_le (hS.image _) fun _ ⟨t, ht, ht_eq⟩ ↦
    ht_eq ▸ sub_le_sub_right (mul_le_mul_of_nonneg_left (le_csSup hbdd ht) ha.le) c) ?_
  rw [sub_le_iff_le_add, ← le_inv_mul_iff₀ ha]; refine csSup_le hS fun t ht ↦ ?_
  rw [le_inv_mul_iff₀ ha, ← sub_le_iff_le_add]; exact le_csSup hbdd' ⟨t, ht, rfl⟩

/-! ### 1. Polynomial $L^q$ and $L^\infty$ norms on $(K, \mu)$ -/

/-- The polynomial $L^q(K, \mu)$ norm $\|p\|_q = \left(\int_K |p(z)|^q\,d\mu(z)\right)^{1/q}$
for finite real parameter $q \in \mathbb{R}$. -/
noncomputable def lqNorm (K : Set ℂ) (μ : Measure ℂ) (q : ℝ) (p : ℂ[X]) : ℝ :=
  (∫ z in K, ‖p.eval z‖ ^ q ∂μ) ^ (1 / q)

/-- Definitional unfolding of `lqNorm`. -/
theorem lqNorm_def (K : Set ℂ) (μ : Measure ℂ) (q : ℝ) (p : ℂ[X]) :
    lqNorm K μ q p = (∫ z in K, ‖p.eval z‖ ^ q ∂μ) ^ (1 / q) := by rfl

/-- The polynomial $L^\infty(K, \mu)$ norm $\sup_{z \in \mathrm{supp}(\mu|_K)} |p(z)|$. -/
noncomputable def linfNorm (K : Set ℂ) (μ : Measure ℂ) (p : ℂ[X]) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' (μ.restrict K).support)

/-- Definitional unfolding of `linfNorm`. -/
theorem linfNorm_def (K : Set ℂ) (μ : Measure ℂ) (p : ℂ[X]) :
    linfNorm K μ p = sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' (μ.restrict K).support) := by rfl

/-- Unified $L^q(K, \mu)$ norm for extended nonnegative exponent $q \in [0, \infty]$. -/
noncomputable def lpNorm (K : Set ℂ) (μ : Measure ℂ) (q : ℝ≥0∞) (p : ℂ[X]) : ℝ :=
  if q = ⊤ then linfNorm K μ p else lqNorm K μ q.toReal p

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def (K : Set ℂ) (μ : Measure ℂ) (q : ℝ≥0∞) (p : ℂ[X]) :
    lpNorm K μ q p = if q = ⊤ then linfNorm K μ p else lqNorm K μ q.toReal p := by rfl

@[simp] theorem lpNorm_top (K : Set ℂ) (μ : Measure ℂ) (p : ℂ[X]) :
    lpNorm K μ ⊤ p = linfNorm K μ p := by simp [lpNorm_def]

@[simp] theorem lpNorm_ofReal (K : Set ℂ) (μ : Measure ℂ) {q : ℝ} (hq : 0 ≤ q) (p : ℂ[X]) :
    lpNorm K μ (ENNReal.ofReal q) p = lqNorm K μ q p := by
  simp [lpNorm_def, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq]

/-- Evaluation of `lpNorm` when `q ≠ ⊤`. -/
theorem lpNorm_eq_lqNorm (K : Set ℂ) (μ : Measure ℂ) {q : ℝ≥0∞} (hq : q ≠ ⊤) (p : ℂ[X]) :
    lpNorm K μ q p = lqNorm K μ q.toReal p := by simp [lpNorm_def, hq]

@[simp] theorem linfNorm_zero (K : Set ℂ) (μ : Measure ℂ) : linfNorm K μ 0 = 0 := by
  rw [linfNorm_def]; rcases (μ.restrict K).support.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  · have himg : (fun z : ℂ ↦ ‖(0 : ℂ[X]).eval z‖) '' (μ.restrict K).support = {(0 : ℝ)} := by
      ext y; simp only [Polynomial.eval_zero, norm_zero, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨z, hz, hy.symm⟩⟩
    rw [himg, csSup_singleton]

@[simp] theorem lqNorm_zero (K : Set ℂ) (μ : Measure ℂ) {q : ℝ} (hq : q ≠ 0) :
    lqNorm K μ q 0 = 0 := by
  rw [lqNorm_def]; simp [Real.zero_rpow hq, Real.zero_rpow (inv_ne_zero hq)]

@[simp] theorem lpNorm_zero (K : Set ℂ) (μ : Measure ℂ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    lpNorm K μ q 0 = 0 := by
  by_cases htop : q = ⊤
  · subst htop; simp
  · rw [lpNorm_eq_lqNorm _ _ htop, lqNorm_zero _ _ (ENNReal.toReal_ne_zero.mpr ⟨hq, htop⟩)]

/-- Nonnegativity of `lqNorm`. -/
theorem lqNorm_nonneg (K : Set ℂ) (μ : Measure ℂ) (q : ℝ) (p : ℂ[X]) : 0 ≤ lqNorm K μ q p :=
  Real.rpow_nonneg
    (MeasureTheory.integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg (p.eval z)) q) _

/-- Nonnegativity of `linfNorm`. -/
theorem linfNorm_nonneg (K : Set ℂ) (μ : Measure ℂ) (p : ℂ[X]) : 0 ≤ linfNorm K μ p :=
  Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

/-- Nonnegativity of `lpNorm`. -/
theorem lpNorm_nonneg (K : Set ℂ) (μ : Measure ℂ) (q : ℝ≥0∞) (p : ℂ[X]) : 0 ≤ lpNorm K μ q p := by
  rw [lpNorm_def]; split_ifs; exacts [linfNorm_nonneg K μ p, lqNorm_nonneg K μ q.toReal p]

/-- If `μ Kᶜ = 0`, then `linfNorm K μ p` equals the supremum of `‖p.eval z‖` over `μ.support`. -/
theorem linfNorm_eq_sSup_support {K : Set ℂ} {μ : Measure ℂ} (hμ : μ Kᶜ = 0) (p : ℂ[X]) :
    linfNorm K μ p = sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' μ.support) := by
  rw [linfNorm_def, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμ)]

/-- Upper bound for `linfNorm` from a uniform pointwise bound on `K`. -/
theorem linfNorm_le_of_forall {K : Set ℂ} {μ : Measure ℂ} {p : ℂ[X]} {C : ℝ}
    (hC : 0 ≤ C) (hp : ∀ z ∈ K, ‖p.eval z‖ ≤ C) : linfNorm K μ p ≤ C :=
  Real.sSup_le (fun _ ⟨_, hz, h⟩ ↦ h ▸ (isClosed_le p.continuous.norm
    continuous_const).closure_subset_iff.mpr hp (Measure.support_restrict_subset hz).1) hC

/-- Upper bound for `linfNorm` from a pointwise bound on `(μ.restrict K).support`. -/
theorem linfNorm_le_of_forall_support {K : Set ℂ} {μ : Measure ℂ} {p : ℂ[X]} {C : ℝ}
    (hC : 0 ≤ C) (hp : ∀ z ∈ (μ.restrict K).support, ‖p.eval z‖ ≤ C) :
    linfNorm K μ p ≤ C :=
  Real.sSup_le (fun _ ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ hp z hz) hC

private lemma bddAbove_image_norm_eval_support {K : Set ℂ} (hK : Bornology.IsBounded K)
    (μ : Measure ℂ) (p : ℂ[X]) :
    BddAbove ((fun z : ℂ ↦ ‖p.eval z‖) '' (μ.restrict K).support) := by
  obtain ⟨M, hM⟩ := (hK.isCompact_closure.image p.continuous.norm).bddAbove
  exact ⟨M, fun _ ⟨z, hz, hz_eq⟩ ↦
    hz_eq ▸ hM (mem_image_of_mem _ (Measure.support_restrict_subset hz).1)⟩

/-- Lower bound for `linfNorm` at any point of `(μ.restrict K).support`. -/
theorem le_linfNorm_of_mem_support {K : Set ℂ} (hK : Bornology.IsBounded K) {μ : Measure ℂ}
    {p : ℂ[X]} {z : ℂ} (hz : z ∈ (μ.restrict K).support) : ‖p.eval z‖ ≤ linfNorm K μ p :=
  le_csSup (bddAbove_image_norm_eval_support hK μ p) ⟨z, hz, rfl⟩

/-- On a compact set `K` with `μ K ≠ ⊤`, `z ↦ ‖p.eval z‖ ^ q` is integrable on `K` for
every `q ≥ 0`. -/
theorem integrableOn_norm_rpow_of_isCompact {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ : μ K ≠ ⊤) {q : ℝ} (hq : 0 ≤ q) (p : ℂ[X]) :
    IntegrableOn (fun z : ℂ ↦ ‖p.eval z‖ ^ q) K μ := by
  have hcont : Continuous fun z : ℂ ↦ ‖p.eval z‖ ^ q :=
    p.continuous.norm.rpow_const fun _ ↦ Or.inr hq
  have hfin : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμ.lt_top⟩
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp
  · obtain ⟨M, hM⟩ := (hK.image hcont).bddAbove
    refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]; exact hM (mem_image_of_mem _ hz)

/-- Set monotonicity of `lqNorm` for `q > 0` under integrability on the larger set. -/
theorem lqNorm_mono_set {K₁ K₂ : Set ℂ} (hsub : K₁ ⊆ K₂) (μ : Measure ℂ) {q : ℝ}
    (hq : 0 < q) {p : ℂ[X]} (hint : IntegrableOn (fun z : ℂ ↦ ‖p.eval z‖ ^ q) K₂ μ) :
    lqNorm K₁ μ q p ≤ lqNorm K₂ μ q p :=
  Real.rpow_le_rpow
    (MeasureTheory.integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg (p.eval z)) q)
    (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
      hsub.eventuallySubset) (one_div_nonneg.mpr hq.le)

/-- Set monotonicity of `linfNorm` on bounded sets. -/
theorem linfNorm_mono_set {K₁ K₂ : Set ℂ} (hsub : K₁ ⊆ K₂) (hK₂ : Bornology.IsBounded K₂)
    (μ : Measure ℂ) (p : ℂ[X]) : linfNorm K₁ μ p ≤ linfNorm K₂ μ p := by
  rw [linfNorm_def, linfNorm_def]; rcases (μ.restrict K₁).support.eq_empty_or_nonempty with h | h
  · simp [h, Real.sSup_nonneg]
  · exact csSup_le_csSup (bddAbove_image_norm_eval_support hK₂ μ p) (h.image _)
      (image_mono (Measure.support_mono (Measure.restrict_mono hsub le_rfl)))

/-- Set monotonicity of `lpNorm` on compact sets of finite measure for `q ≠ 0`. -/
theorem lpNorm_mono_set {K₁ K₂ : Set ℂ} (hsub : K₁ ⊆ K₂) (hK₂ : IsCompact K₂)
    {μ : Measure ℂ} (hμ : μ K₂ ≠ ⊤) {q : ℝ≥0∞} (hq : q ≠ 0) (p : ℂ[X]) :
    lpNorm K₁ μ q p ≤ lpNorm K₂ μ q p := by
  by_cases htop : q = ⊤
  · subst htop; exact linfNorm_mono_set hsub hK₂.isBounded μ p
  · have hq_pos := ENNReal.toReal_pos hq htop
    rw [lpNorm_eq_lqNorm _ _ htop, lpNorm_eq_lqNorm _ _ htop]
    exact lqNorm_mono_set hsub μ hq_pos (integrableOn_norm_rpow_of_isCompact hK₂ hμ hq_pos.le p)

/-- Positive homogeneity of `lqNorm` under scalar polynomial multiplication for `q ≠ 0`. -/
theorem lqNorm_C_mul (K : Set ℂ) (μ : Measure ℂ) {q : ℝ} (hq : q ≠ 0) (c : ℂ) (p : ℂ[X]) :
    lqNorm K μ q (Polynomial.C c * p) = ‖c‖ * lqNorm K μ q p := by
  rw [lqNorm_def, lqNorm_def, show (fun z : ℂ ↦ ‖(Polynomial.C c * p).eval z‖ ^ q) =
      fun z : ℂ ↦ ‖c‖ ^ q * ‖p.eval z‖ ^ q from funext fun z ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul,
          Real.mul_rpow (norm_nonneg c) (norm_nonneg (p.eval z))],
    integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) q)
      (MeasureTheory.integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg (p.eval z)) q)]
  congr 1; rcases eq_or_ne c 0 with rfl | hc
  · simp [Real.zero_rpow hq, Real.zero_rpow (inv_ne_zero hq)]
  · rw [← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hq, Real.rpow_one]

/-- Positive homogeneity of `linfNorm` under scalar polynomial multiplication. -/
theorem linfNorm_C_mul (K : Set ℂ) (μ : Measure ℂ) (c : ℂ) (p : ℂ[X]) :
    linfNorm K μ (Polynomial.C c * p) = ‖c‖ * linfNorm K μ p := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [linfNorm_def, linfNorm_def, show (fun z : ℂ ↦ ‖(Polynomial.C c * p).eval z‖) =
        fun z : ℂ ↦ ‖c‖ * ‖p.eval z‖ from funext fun z ↦ by simp]
    rcases (μ.restrict K).support.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    · by_cases hbdd : BddAbove ((fun z : ℂ ↦ ‖p.eval z‖) '' (μ.restrict K).support)
      · rw [← Set.image_image (fun x ↦ ‖c‖ * x) (fun z : ℂ ↦ ‖p.eval z‖)]
        simpa [sub_zero] using csSup_mul_sub_image (hS.image _) hbdd hc_pos 0
      · have hnotbdd :
            ¬ BddAbove ((fun z : ℂ ↦ ‖c‖ * ‖p.eval z‖) '' (μ.restrict K).support) := by
          rintro ⟨M, hM⟩; apply hbdd; refine ⟨‖c‖⁻¹ * M, fun _ ⟨z, hz, hz_eq⟩ ↦ ?_⟩
          rw [← hz_eq]; dsimp only; rw [← inv_mul_cancel_left₀ hc_pos.ne' ‖p.eval z‖]
          exact mul_le_mul_of_nonneg_left (hM ⟨z, hz, rfl⟩) (inv_nonneg.mpr hc_pos.le)
        rw [Real.sSup_of_not_bddAbove hnotbdd, Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- Positive homogeneity of `lpNorm` under scalar polynomial multiplication for `q ≠ 0`. -/
theorem lpNorm_C_mul (K : Set ℂ) (μ : Measure ℂ) {q : ℝ≥0∞} (hq : q ≠ 0) (c : ℂ) (p : ℂ[X]) :
    lpNorm K μ q (Polynomial.C c * p) = ‖c‖ * lpNorm K μ q p := by
  by_cases htop : q = ⊤
  · subst htop; simpa using linfNorm_C_mul K μ c p
  · rw [lpNorm_eq_lqNorm _ _ htop, lpNorm_eq_lqNorm _ _ htop]
    exact lqNorm_C_mul K μ (ENNReal.toReal_ne_zero.mpr ⟨hq, htop⟩) c p

/-- For a compact set `K` and finite measure `μ` on `K` with `0 < μ K`, the $L^q(K, \mu)$ norm
of any polynomial converges to its $L^\infty(K, \mu)$ norm as `q → ∞`. -/
theorem tendsto_lqNorm_linfNorm {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ0 : 0 < μ K) (hμtop : μ K ≠ ⊤) (p : ℂ[X]) :
    Filter.Tendsto (fun q : ℝ ↦ lqNorm K μ q p) Filter.atTop (𝓝 (linfNorm K μ p)) := by
  let ν : Measure ℂ := μ.restrict K
  have hν_univ : ν Set.univ = μ K := by rw [Measure.restrict_apply_univ]
  have hfin : IsFiniteMeasure ν := ⟨hν_univ ▸ hμtop.lt_top⟩
  have hν_ne : ν ≠ 0 := fun h0 ↦ by
    rw [h0, FunLike.coe_zero, Pi.zero_apply] at hν_univ; exact hμ0.ne' hν_univ.symm
  have hS_ne : ν.support.Nonempty := Measure.nonempty_support hν_ne
  have himg_cpt : IsCompact ((fun z : ℂ ↦ ‖p.eval z‖) '' ν.support) :=
    (hK.of_isClosed_subset Measure.isClosed_support
      (Measure.support_restrict_subset.trans (inter_subset_left.trans
        hK.isClosed.closure_eq.subset))).image p.continuous.norm
  obtain ⟨w₀, ⟨z₀, hz₀, hz₀_eq⟩, hw₀_max⟩ :=
    himg_cpt.exists_isMaxOn (hS_ne.image _) continuousOn_id
  set M : ℝ := linfNorm K μ p
  have hM_eq : w₀ = M := le_antisymm (le_csSup himg_cpt.bddAbove ⟨z₀, hz₀, hz₀_eq⟩)
    (csSup_le (hS_ne.image _) fun _ hy ↦ hw₀_max hy)
  have hle_M : ∀ z ∈ ν.support, ‖p.eval z‖ ≤ M := fun z hz ↦ hM_eq ▸ hw₀_max (mem_image_of_mem _ hz)
  rcases (linfNorm_nonneg K μ p).eq_or_lt with hM0 | hM_pos
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩)
    have hq_pos : 0 < q := by linarith
    have hae : ∀ᵐ z ∂ν, ‖p.eval z‖ ^ q = 0 := by
      filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz
      rw [le_antisymm ((hle_M z hz).trans hM0.symm.le) (norm_nonneg _), Real.zero_rpow hq_pos.ne']
    dsimp only; symm
    rw [lqNorm_def, show ∫ z in K, ‖p.eval z‖ ^ q ∂μ = ∫ z, ‖p.eval z‖ ^ q ∂ν from rfl,
      integral_eq_zero_of_ae hae, Real.zero_rpow (one_div_ne_zero hq_pos.ne'), hM0]
  · have hμK_pos : 0 < μ.real K := ENNReal.toReal_pos hμ0.ne' hμtop
    have hint : ∀ {q : ℝ}, 0 < q → Integrable (fun z : ℂ ↦ ‖p.eval z‖ ^ q) ν := fun {q} hq ↦ by
      refine Integrable.of_bound
        (p.continuous.norm.rpow_const fun _ ↦ Or.inr hq.le).aestronglyMeasurable (M ^ q) ?_
      filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hle_M z hz) hq.le
    have hle_upper : ∀ᶠ q : ℝ in Filter.atTop, lqNorm K μ q p ≤ M * (μ.real K) ^ (1 / q) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩
      have hq_pos : 0 < q := by linarith
      have hmono : ∫ z, ‖p.eval z‖ ^ q ∂ν ≤ M ^ q * μ.real K :=
        (integral_mono_ae (hint hq_pos) (integrable_const _) (by
          filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz
          exact Real.rpow_le_rpow (norm_nonneg _) (hle_M z hz) hq_pos.le)).trans_eq (by
          rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def, hν_univ]; rfl)
      rw [lqNorm_def]
      calc (∫ z in K, ‖p.eval z‖ ^ q ∂μ) ^ (1 / q) ≤ (M ^ q * μ.real K) ^ (1 / q) :=
            Real.rpow_le_rpow (MeasureTheory.integral_nonneg fun z ↦
              Real.rpow_nonneg (norm_nonneg _) q) hmono (one_div_nonneg.mpr hq_pos.le)
        _ = M * (μ.real K) ^ (1 / q) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le q) hμK_pos.le,
              ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨Q₁, hQ₁⟩ := Metric.tendsto_atTop.mp
      (by simpa using tendsto_const_nhds.mul (tendsto_rpow_one_div hμK_pos) :
        Filter.Tendsto (fun q : ℝ ↦ M * (μ.real K) ^ (1 / q)) Filter.atTop (𝓝 M)) ε hε
    obtain ⟨Q₂, hQ₂⟩ := Filter.eventually_atTop.mp hle_upper
    set a : ℝ := max (M / 2) (M - ε / 2)
    have ha_pos : 0 < a := lt_max_of_lt_left (half_pos hM_pos)
    let U : Set ℂ := {z : ℂ | a < ‖p.eval z‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const p.continuous.norm
    have hνU_pos : 0 < ν U := (Measure.mem_support_iff_forall z₀).mp hz₀ U (hU_open.mem_nhds (by
      have ha_lt : a < M := max_lt (half_lt_self hM_pos) (sub_lt_self M (half_pos hε))
      simpa [U, hz₀_eq, hM_eq] using ha_lt))
    have hc_pos : 0 < ν.real U := ENNReal.toReal_pos hνU_pos.ne' (measure_lt_top ν U).ne
    obtain ⟨Q₃, hQ₃⟩ := Metric.tendsto_atTop.mp
      (by simpa using tendsto_const_nhds.mul (tendsto_rpow_one_div hc_pos) :
        Filter.Tendsto (fun q : ℝ ↦ a * (ν.real U) ^ (1 / q)) Filter.atTop (𝓝 a))
      (a - (M - ε)) (sub_pos.mpr (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
    refine ⟨max 1 (max Q₁ (max Q₂ Q₃)), fun q hq ↦ ?_⟩
    have hq_pos : 0 < q := by linarith [le_max_left 1 (max Q₁ (max Q₂ Q₃))]
    have h1 := hQ₂ q (by grind)
    have h2 := Real.dist_eq _ _ ▸ hQ₁ q (by grind)
    have h3 := Real.dist_eq _ _ ▸ hQ₃ q (by grind)
    rw [abs_lt] at h2 h3
    have hint_q := hint hq_pos
    have hset_le : ν.real U * a ^ q ≤ ∫ z, ‖p.eval z‖ ^ q ∂ν :=
      ((by rw [setIntegral_const, smul_eq_mul] : ν.real U * a ^ q = ∫ _ in U, a ^ q ∂ν).trans_le
        (setIntegral_mono_on (integrableOn_const (measure_lt_top ν U).ne) hint_q.integrableOn
          hU_open.measurableSet fun _ hz ↦ Real.rpow_le_rpow ha_pos.le (le_of_lt hz) hq_pos.le)
        ).trans (setIntegral_le_integral hint_q
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q))
    have hac_le : a * (ν.real U) ^ (1 / q) ≤ lqNorm K μ q p := by
      rw [lqNorm_def, show a * (ν.real U) ^ (1 / q) = (ν.real U * a ^ q) ^ (1 / q) by
        rw [mul_comm (ν.real U) (a ^ q), Real.mul_rpow (Real.rpow_nonneg ha_pos.le q) hc_pos.le,
          ← Real.rpow_mul ha_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]]
      exact Real.rpow_le_rpow (mul_nonneg hc_pos.le (Real.rpow_nonneg ha_pos.le q)) hset_le
        (one_div_nonneg.mpr hq_pos.le)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Passing a derivative-to-polynomial $L^q$ ratio upper bound to the $L^\infty$ limit as
`q → ∞`. -/
theorem linfNorm_derivative_div_le_of_tendsto_lq {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ0 : 0 < μ K) (hμtop : μ K ≠ ⊤) {p : ℂ[X]} (hp_ne : linfNorm K μ p ≠ 0)
    {B : ℝ → ℝ} {B₀ : ℝ}
    (hB_ev : ∀ᶠ q : ℝ in Filter.atTop, lqNorm K μ q p.derivative / lqNorm K μ q p ≤ B q)
    (hB : Filter.Tendsto B Filter.atTop (𝓝 B₀)) :
    linfNorm K μ p.derivative / linfNorm K μ p ≤ B₀ :=
  le_of_tendsto_of_tendsto ((tendsto_lqNorm_linfNorm hK hμ0 hμtop p.derivative).div
    (tendsto_lqNorm_linfNorm hK hμ0 hμtop p) hp_ne) hB hB_ev

/-! ### 2. Polynomial class and Turán–Erőd constant -/

/-- The class $\mathcal{P}_n(K)$ of nonzero complex polynomials of degree exactly $n$ all of
whose roots lie in $K$. -/
def polyZerosIn (n : ℕ) (K : Set ℂ) : Set ℂ[X] :=
  {p : ℂ[X] | p ≠ 0 ∧ p.natDegree = n ∧ ∀ z ∈ p.rootSet ℂ, z ∈ K}

/-- Definitional unfolding of `polyZerosIn`. -/
theorem polyZerosIn_def (n : ℕ) (K : Set ℂ) :
    polyZerosIn n K = {p : ℂ[X] | p ≠ 0 ∧ p.natDegree = n ∧ ∀ z ∈ p.rootSet ℂ, z ∈ K} := by rfl

@[simp, grind =] theorem mem_polyZerosIn {n : ℕ} {K : Set ℂ} {p : ℂ[X]} :
    p ∈ polyZerosIn n K ↔ p ≠ 0 ∧ p.natDegree = n ∧ ∀ z ∈ p.rootSet ℂ, z ∈ K := Iff.rfl

/-- Evaluation-based membership characterization for `polyZerosIn`. -/
theorem mem_polyZerosIn_iff_eval {n : ℕ} {K : Set ℂ} {p : ℂ[X]} :
    p ∈ polyZerosIn n K ↔ p ≠ 0 ∧ p.natDegree = n ∧ ∀ z : ℂ, p.eval z = 0 → z ∈ K := by
  rw [mem_polyZerosIn]; refine and_congr_right fun hp ↦ and_congr_right fun _ ↦
    ⟨fun h z hz ↦ h z ((Polynomial.mem_rootSet_of_ne hp).mpr (by simpa [Polynomial.aeval_def])),
      fun h z hz ↦ h z (by simpa [Polynomial.aeval_def] using
        (Polynomial.mem_rootSet_of_ne hp).mp hz)⟩

/-- The Turán–Erőd inverse Markov constant
$M_{n,q}(K, \mu) = \inf \{\|p'\|_q / \|p\|_q : p \in \mathcal{P}_n(K), \|p\|_q \neq 0\}$. -/
noncomputable def turanErodConst (n : ℕ) (q : ℝ≥0∞) (K : Set ℂ) (μ : Measure ℂ) : ℝ :=
  sInf ((fun p : ℂ[X] ↦ lpNorm K μ q p.derivative / lpNorm K μ q p) ''
    {p ∈ polyZerosIn n K | lpNorm K μ q p ≠ 0})

/-- Definitional unfolding of `turanErodConst`. -/
theorem turanErodConst_def (n : ℕ) (q : ℝ≥0∞) (K : Set ℂ) (μ : Measure ℂ) :
    turanErodConst n q K μ = sInf ((fun p : ℂ[X] ↦ lpNorm K μ q p.derivative / lpNorm K μ q p) ''
      {p ∈ polyZerosIn n K | lpNorm K μ q p ≠ 0}) := by rfl

/-- Nonnegativity of the Turán–Erőd constant `turanErodConst`. -/
theorem turanErodConst_nonneg (n : ℕ) (q : ℝ≥0∞) (K : Set ℂ) (μ : Measure ℂ) :
    0 ≤ turanErodConst n q K μ :=
  Real.sInf_nonneg fun _ ⟨_, _, hp⟩ ↦ hp ▸ div_nonneg (lpNorm_nonneg ..) (lpNorm_nonneg ..)

private lemma bddBelow_turanErodConst (n : ℕ) (q : ℝ≥0∞) (K : Set ℂ) (μ : Measure ℂ) :
    BddBelow ((fun p : ℂ[X] ↦ lpNorm K μ q p.derivative / lpNorm K μ q p) ''
      {p ∈ polyZerosIn n K | lpNorm K μ q p ≠ 0}) :=
  ⟨0, fun _ ⟨_, _, hp⟩ ↦ hp ▸ div_nonneg (lpNorm_nonneg ..) (lpNorm_nonneg ..)⟩

/-- Upper bound for `turanErodConst` from any witness polynomial `p ∈ polyZerosIn n K` with
nonzero norm. -/
theorem turanErodConst_le_of_mem {n : ℕ} {q : ℝ≥0∞} {K : Set ℂ} {μ : Measure ℂ} {p : ℂ[X]}
    (hp : p ∈ polyZerosIn n K) (hp_ne : lpNorm K μ q p ≠ 0) {B : ℝ}
    (hB : lpNorm K μ q p.derivative / lpNorm K μ q p ≤ B) : turanErodConst n q K μ ≤ B :=
  le_trans (csInf_le (bddBelow_turanErodConst n q K μ) ⟨p, ⟨hp, hp_ne⟩, rfl⟩) hB

/-- Passing an upper bound on `lqNorm` ratios as `q → ∞` to `turanErodConst n ⊤ K μ`. -/
theorem turanErodConst_le_of_tendsto_lq {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ0 : 0 < μ K) (hμtop : μ K ≠ ⊤) {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ polyZerosIn n K) (hp_ne : linfNorm K μ p ≠ 0)
    {B : ℝ → ℝ} {B₀ : ℝ}
    (hB_ev : ∀ᶠ q : ℝ in Filter.atTop, lqNorm K μ q p.derivative / lqNorm K μ q p ≤ B q)
    (hB : Filter.Tendsto B Filter.atTop (𝓝 B₀)) : turanErodConst n ⊤ K μ ≤ B₀ :=
  turanErodConst_le_of_mem hp (by simpa using hp_ne)
    (linfNorm_derivative_div_le_of_tendsto_lq hK hμ0 hμtop hp_ne hB_ev hB)

/-- If `μ K = 0` and `q ≠ 0`, then `turanErodConst n q K μ = 0`. -/
theorem turanErodConst_eq_zero_of_measure_zero (n : ℕ) {q : ℝ≥0∞} (hq : q ≠ 0)
    {K : Set ℂ} {μ : Measure ℂ} (hμ : μ K = 0) : turanErodConst n q K μ = 0 := by
  have hν0 : μ.restrict K = 0 := by
    rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ, hμ]
  have hnorm0 : ∀ p : ℂ[X], lpNorm K μ q p = 0 := fun p ↦ by
    by_cases htop : q = ⊤
    · subst htop; simp [lpNorm_top, linfNorm_def, hν0]
    · rw [lpNorm_eq_lqNorm _ _ htop, lqNorm_def]
      exact show (∫ z, ‖p.eval z‖ ^ q.toReal ∂(μ.restrict K)) ^ (1 / q.toReal) = 0 from by
        rw [hν0, integral_zero_measure,
          Real.zero_rpow (one_div_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hq, htop⟩))]
  have hempty : {p ∈ polyZerosIn n K | lpNorm K μ q p ≠ 0} = ∅ := by ext p; simp [hnorm0 p]
  rw [turanErodConst_def, hempty, image_empty, Real.sInf_empty]

/-- For degree `n = 0` and `q ≠ 0`, `turanErodConst 0 q K μ = 0`. -/
theorem turanErodConst_zero {q : ℝ≥0∞} (hq : q ≠ 0) (K : Set ℂ) (μ : Measure ℂ) :
    turanErodConst 0 q K μ = 0 := by
  rw [turanErodConst_def]
  rcases ({p ∈ polyZerosIn 0 K | lpNorm K μ q p ≠ 0}).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · rw [h, image_empty, Real.sInf_empty]
  · have hdeg0 : ∀ p ∈ polyZerosIn 0 K, lpNorm K μ q p.derivative / lpNorm K μ q p = 0 := by
      intro p hp; obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hp.2.1
      rw [← hc, Polynomial.derivative_C, lpNorm_zero _ _ hq, zero_div]
    have himg : (fun p : ℂ[X] ↦ lpNorm K μ q p.derivative / lpNorm K μ q p) ''
        {p ∈ polyZerosIn 0 K | lpNorm K μ q p ≠ 0} = {(0 : ℝ)} := by
      ext y; simp only [mem_image, mem_sep_iff, mem_singleton_iff]
      exact ⟨fun ⟨p, hp, hy⟩ ↦ hy ▸ hdeg0 p hp.1, fun hy ↦ ⟨p₀, hp₀, hy ▸ hdeg0 p₀ hp₀.1⟩⟩
    rw [himg, csInf_singleton]

/-! ### 3. Diameter, width, slice, and Theorem 1 constants -/

/-- The metric diameter $d(K)$ of a subset $K \subset \mathbb{C}$. -/
noncomputable def diam (K : Set ℂ) : ℝ := Metric.diam K

/-- Definitional unfolding of `diam`. -/
theorem diam_def (K : Set ℂ) : diam K = Metric.diam K := by rfl

/-- Nonnegativity of `diam`. -/
theorem diam_nonneg (K : Set ℂ) : 0 ≤ diam K := Metric.diam_nonneg

/-- Any nonempty compact set $K \subset \mathbb{C}$ attains its diameter at a pair of points
$A, B \in K$. -/
theorem exists_dist_eq_diam {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ A ∈ K, ∃ B ∈ K, dist A B = diam K := by
  obtain ⟨⟨A, B⟩, ⟨hA, hB⟩, hmax⟩ :=
    (hK.prod hK).exists_isMaxOn (hne.prod hne) continuous_dist.continuousOn
  exact ⟨A, hA, B, hB, le_antisymm (Metric.dist_le_diam_of_mem hK.isBounded hA hB)
    (Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ hmax (mk_mem_prod hx hy))⟩

/-- The directional width of $K \subset \mathbb{C}$ at angle $\gamma \in \mathbb{R}$,
$\sup_{z \in K} \mathrm{Re}(z e^{i\gamma}) - \inf_{z \in K} \mathrm{Re}(z e^{i\gamma})$. -/
noncomputable def dirWidth (K : Set ℂ) (γ : ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * γ)).re) '' K) -
    sInf ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * γ)).re) '' K)

/-- Definitional unfolding of `dirWidth`. -/
theorem dirWidth_def (K : Set ℂ) (γ : ℝ) :
    dirWidth K γ = sSup ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * γ)).re) '' K) -
      sInf ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * γ)).re) '' K) := by rfl

private lemma dirWidth_bounds {K : Set ℂ} (hK : Bornology.IsBounded K) (γ : ℝ) :
    BddAbove ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * γ)).re) '' K) ∧
      BddBelow ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * γ)).re) '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  have hle : ∀ z ∈ K, |(z * Complex.exp (Complex.I * γ)).re| ≤ R := fun z hz ↦
    (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR z hz
  exact ⟨⟨R, fun _ ⟨z, hz, h⟩ ↦ h ▸ (le_abs_self _).trans (hle z hz)⟩,
    ⟨-R, fun _ ⟨z, hz, h⟩ ↦ h ▸ neg_le_of_abs_le (hle z hz)⟩⟩

/-- Nonnegativity of `dirWidth` for bounded sets. -/
theorem dirWidth_nonneg {K : Set ℂ} (hK : Bornology.IsBounded K) (γ : ℝ) : 0 ≤ dirWidth K γ := by
  rw [dirWidth_def]; rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  · obtain ⟨hbddA, hbddB⟩ := dirWidth_bounds hK γ
    linarith [csInf_le hbddB ⟨z₀, hz₀, rfl⟩, le_csSup hbddA ⟨z₀, hz₀, rfl⟩]

private lemma exists_mem_Icc_dirWidth_eq (K : Set ℂ) (γ : ℝ) :
    ∃ γ₀ ∈ Set.Icc (-Real.pi) Real.pi, dirWidth K γ₀ = dirWidth K γ := by
  let w : ℂ := Complex.exp (Complex.I * γ)
  refine ⟨w.arg, ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩, ?_⟩
  have hw : ‖w‖ = 1 := by simp [w, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hexp : Complex.exp (Complex.I * w.arg) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
  simp only [dirWidth_def, hexp, w]

/-- The minimal width $w(K) = \inf_{\gamma \in [-\pi, \pi]} \mathrm{dirWidth}(K, \gamma)$
of $K \subset \mathbb{C}$. -/
noncomputable def width (K : Set ℂ) : ℝ := sInf (dirWidth K '' Set.Icc (-Real.pi) Real.pi)

/-- Definitional unfolding of `width`. -/
theorem width_def (K : Set ℂ) : width K = sInf (dirWidth K '' Set.Icc (-Real.pi) Real.pi) := by rfl

/-- Nonnegativity of `width` for bounded sets. -/
theorem width_nonneg {K : Set ℂ} (hK : Bornology.IsBounded K) : 0 ≤ width K :=
  Real.sInf_nonneg fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ dirWidth_nonneg hK γ

/-- For any bounded set `K` and any angle `γ : ℝ`, `width K ≤ dirWidth K γ`. -/
theorem width_le_dirWidth {K : Set ℂ} (hK : Bornology.IsBounded K) (γ : ℝ) :
    width K ≤ dirWidth K γ := by
  obtain ⟨γ₀, hγ₀, hdir⟩ := exists_mem_Icc_dirWidth_eq K γ
  rw [width_def, ← hdir]
  exact csInf_le ⟨0, fun _ ⟨α, _, hα⟩ ↦ hα ▸ dirWidth_nonneg hK α⟩ ⟨γ₀, hγ₀, rfl⟩

/-- For any bounded set `K`, the width is bounded above by the diameter: `width K ≤ diam K`. -/
theorem width_le_diam {K : Set ℂ} (hK : Bornology.IsBounded K) : width K ≤ diam K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · rw [diam_def, Metric.diam_empty]; exact (width_le_dirWidth hK 0).trans (by simp [dirWidth_def])
  · refine (width_le_dirWidth hK (0 : ℝ)).trans ?_; rw [dirWidth_def]
    have himg_ne : ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * (0 : ℝ))).re) '' K).Nonempty :=
      ⟨_, z₀, hz₀, rfl⟩
    have hle : ∀ z₂ ∈ K, sSup ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * (0 : ℝ))).re) '' K) -
        diam K ≤ (z₂ * Complex.exp (Complex.I * (0 : ℝ))).re := fun z₂ hz₂ ↦ by
      have hsup : sSup ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * (0 : ℝ))).re) '' K) ≤
          diam K + (z₂ * Complex.exp (Complex.I * (0 : ℝ))).re :=
        csSup_le himg_ne fun _ ⟨z₁, hz₁, hz₁_eq⟩ ↦ by
          rw [← hz₁_eq]
          have hdiff : (z₁ * Complex.exp (Complex.I * (0 : ℝ))).re -
              (z₂ * Complex.exp (Complex.I * (0 : ℝ))).re ≤ diam K := by
            rw [← Complex.sub_re, ← sub_mul]
            calc ((z₁ - z₂) * Complex.exp (Complex.I * (0 : ℝ))).re
                ≤ ‖(z₁ - z₂) * Complex.exp (Complex.I * (0 : ℝ))‖ := Complex.re_le_norm _
              _ = dist z₁ z₂ := by simp [dist_eq_norm]
              _ ≤ diam K := Metric.dist_le_diam_of_mem hK hz₁ hz₂
          linarith
      linarith
    linarith [le_csInf himg_ne (fun _ ⟨z₂, hz₂, h⟩ ↦ by rw [← h]; exact hle z₂ hz₂)]

/-- For a convex body `C : ConvexBody ℂ`, `width (C : Set ℂ)` coincides with the convex-body
minimal width `C.minimalWidth`. -/
theorem width_eq_minimalWidth (C : ConvexBody ℂ) : width (C : Set ℂ) = C.minimalWidth := by
  rw [width_def, C.minimalWidth_eq_sInf_innerSupportFun]; congr 1; ext y
  have hdir_eq : ∀ (u : ℂ) (γ : ℝ), star u = Complex.exp (Complex.I * γ) →
      C.innerSupportFun u + C.innerSupportFun (-u) = dirWidth (C : Set ℂ) γ := by
    intro u γ hu
    have hinner : ∀ x : ℂ, inner ℝ x u = (x * Complex.exp (Complex.I * γ)).re := fun x ↦ by
      rw [real_inner_comm, Complex.inner]; change (x * star u).re = _; rw [hu]
    rw [C.innerSupportFun_def, C.innerSupportFun_def, dirWidth_def]
    simp only [inner_neg_right, hinner]
    have himg_neg : (fun x : ℂ ↦ -(x * Complex.exp (Complex.I * γ)).re) '' (C : Set ℂ) =
        -((fun x : ℂ ↦ (x * Complex.exp (Complex.I * γ)).re) '' (C : Set ℂ)) := by
      ext r; simp only [mem_image, Set.mem_neg]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩
    rw [himg_neg, Real.sSup_neg, sub_eq_add_neg]
  constructor
  · rintro ⟨γ, _, rfl⟩
    refine ⟨star (Complex.exp (Complex.I * γ)), ?_, hdir_eq _ γ (star_star _)⟩
    rw [mem_sphere_zero_iff_norm, norm_star, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  · rintro ⟨u, hu, rfl⟩
    have hu_norm : ‖star u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu
    have hexp : star u = Complex.exp (Complex.I * (star u).arg) := by
      have h := Complex.norm_mul_exp_arg_mul_I (star u)
      rw [hu_norm, Complex.ofReal_one, one_mul, mul_comm] at h; exact h.symm
    exact ⟨(star u).arg, ⟨(Complex.neg_pi_lt_arg (star u)).le, Complex.arg_le_pi (star u)⟩,
      (hdir_eq u _ hexp).symm⟩

/-- The central $\delta$-slice $K_\delta$ relative to points $A, B \in \mathbb{C}$, consisting of
$z \in K$ whose projection onto the direction $B - A$ lies within distance $\delta |B - A| / 2$
of the midpoint $(A + B) / 2$. -/
def kSlice (K : Set ℂ) (A B : ℂ) (δ : ℝ) : Set ℂ :=
  {z ∈ K | ((z - (A + B) / 2) * (star (B - A) / ‖B - A‖)).re ∈
    Set.Icc (-δ * dist A B / 2) (δ * dist A B / 2)}

/-- Definitional unfolding of `kSlice`. -/
theorem kSlice_def (K : Set ℂ) (A B : ℂ) (δ : ℝ) :
    kSlice K A B δ = {z ∈ K | ((z - (A + B) / 2) * (star (B - A) / ‖B - A‖)).re ∈
      Set.Icc (-δ * dist A B / 2) (δ * dist A B / 2)} := by rfl

@[simp, grind =] theorem mem_kSlice {K : Set ℂ} {A B : ℂ} {δ : ℝ} {z : ℂ} :
    z ∈ kSlice K A B δ ↔ z ∈ K ∧
      ((z - (A + B) / 2) * (star (B - A) / ‖B - A‖)).re ∈
        Set.Icc (-δ * dist A B / 2) (δ * dist A B / 2) := Iff.rfl

/-- The slice `kSlice K A B δ` is a subset of `K`. -/
theorem kSlice_subset (K : Set ℂ) (A B : ℂ) (δ : ℝ) : kSlice K A B δ ⊆ K := fun _ hz ↦ hz.1

/-- When `A = -1` and `B = 1`, `kSlice K (-1) 1 δ` simplifies to the vertical strip
`{z ∈ K | z.re ∈ Set.Icc (-δ) δ}`. -/
theorem kSlice_neg_one_one (K : Set ℂ) (δ : ℝ) :
    kSlice K (-1) 1 δ = {z ∈ K | z.re ∈ Set.Icc (-δ) δ} := by
  have hd : dist (-1 : ℂ) 1 = 2 := by
    rw [dist_eq_norm, show (-1 : ℂ) - 1 = (-2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]
  have hdir : star ((1 : ℂ) - (-1)) / ‖(1 : ℂ) - (-1)‖ = 1 := by
    rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; simp
  ext z; simp only [mem_kSlice, hd, show ((-1 : ℂ) + 1) / 2 = 0 by ring, sub_zero, hdir,
    mul_one, Set.mem_Icc, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hz, h1, h2⟩ ↦ ⟨hz, by linarith, by linarith⟩,
    fun ⟨hz, h1, h2⟩ ↦ ⟨hz, by linarith, by linarith⟩⟩

/-- When `B ≠ A`, the rotated projection factor in `kSlice` equals `exp (-I * (B - A).arg)`. -/
theorem kSlice_eq_exp_arg (K : Set ℂ) {A B : ℂ} (hAB : B ≠ A) (δ : ℝ) :
    kSlice K A B δ = {z ∈ K |
      ((z - (A + B) / 2) * Complex.exp (-Complex.I * (B - A).arg)).re ∈
        Set.Icc (-δ * dist A B / 2) (δ * dist A B / 2)} := by
  have hnorm_ne : (‖B - A‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB))
  have hexp : star (B - A) / ‖B - A‖ = Complex.exp (-Complex.I * (B - A).arg) := by
    have hdiv : (B - A) / ‖B - A‖ = Complex.exp ((B - A).arg * Complex.I) := by
      rw [div_eq_iff hnorm_ne, mul_comm, Complex.norm_mul_exp_arg_mul_I]
    calc star (B - A) / (‖B - A‖ : ℂ)
        = (starRingEnd ℂ) ((B - A) / ‖B - A‖) := by
          rw [map_div₀, Complex.conj_ofReal]; rfl
      _ = Complex.exp ((starRingEnd ℂ) ((B - A).arg * Complex.I)) := by
          rw [hdiv, ← Complex.exp_conj]
      _ = Complex.exp (-Complex.I * (B - A).arg) := by simp [mul_comm]
  ext z; simp only [mem_kSlice, hexp, Set.mem_ofPred_eq]

/-- The degree lower-bound threshold $2(1 + 1/q) \frac{d^2}{w^2} \ln \frac{d}{w}$ in
the main estimate (with $1/\infty = 0$). -/
noncomputable def theorem1Threshold (q : ℝ≥0∞) (d w : ℝ) : ℝ :=
  2 * (1 + q⁻¹.toReal) * (d ^ 2 / w ^ 2) * Real.log (d / w)

/-- Definitional unfolding of `theorem1Threshold`. -/
theorem theorem1Threshold_def (q : ℝ≥0∞) (d w : ℝ) :
    theorem1Threshold q d w = 2 * (1 + q⁻¹.toReal) * (d ^ 2 / w ^ 2) * Real.log (d / w) := by rfl

@[simp] theorem theorem1Threshold_top (d w : ℝ) :
    theorem1Threshold ⊤ d w = 2 * (d ^ 2 / w ^ 2) * Real.log (d / w) := by
  simp [theorem1Threshold_def]

@[simp] theorem theorem1Threshold_ofReal {q : ℝ} (hq : 0 < q) (d w : ℝ) :
    theorem1Threshold (ENNReal.ofReal q) d w =
      2 * (1 + 1 / q) * (d ^ 2 / w ^ 2) * Real.log (d / w) := by
  rw [theorem1Threshold_def, ← ENNReal.ofReal_inv_of_pos hq,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hq.le), one_div]

/-- The constant factor $C_q(\delta, \theta) = \frac{121}{1 - \delta}(1 + 2/\theta)^{1/q}$
in the main estimate (with $1/\infty = 0$). -/
noncomputable def theorem1Const (q : ℝ≥0∞) (δ θ : ℝ) : ℝ :=
  (121 / (1 - δ)) * (1 + 2 / θ) ^ q⁻¹.toReal

/-- Definitional unfolding of `theorem1Const`. -/
theorem theorem1Const_def (q : ℝ≥0∞) (δ θ : ℝ) :
    theorem1Const q δ θ = (121 / (1 - δ)) * (1 + 2 / θ) ^ q⁻¹.toReal := by rfl

@[simp] theorem theorem1Const_top (δ θ : ℝ) :
    theorem1Const ⊤ δ θ = 121 / (1 - δ) := by simp [theorem1Const_def]

@[simp] theorem theorem1Const_ofReal {q : ℝ} (hq : 0 < q) (δ θ : ℝ) :
    theorem1Const (ENNReal.ofReal q) δ θ = (121 / (1 - δ)) * (1 + 2 / θ) ^ (1 / q) := by
  rw [theorem1Const_def, ← ENNReal.ofReal_inv_of_pos hq,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hq.le), one_div]

/-- As `q → ∞`, `theorem1Const (ENNReal.ofReal q) δ θ` converges to `theorem1Const ⊤ δ θ`. -/
theorem tendsto_theorem1Const (δ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (fun q : ℝ ↦ theorem1Const (ENNReal.ofReal q) δ θ)
      Filter.atTop (𝓝 (theorem1Const ⊤ δ θ)) := by
  have hlim : Filter.Tendsto (fun q : ℝ ↦ (121 / (1 - δ)) * (1 + 2 / θ) ^ (1 / q))
      Filter.atTop (𝓝 (theorem1Const ⊤ δ θ)) := by
    simpa [theorem1Const_top] using tendsto_const_nhds.mul (tendsto_rpow_one_div (by positivity))
  exact hlim.congr'
    ((Filter.eventually_gt_atTop 0).mono fun _ hq ↦ (theorem1Const_ofReal hq δ θ).symm)

/-! ### 4. Affine invariance -/

/-- The complex affine map $\phi(z) = \kappa (z - z_0)$. -/
def affineMap (κ z₀ : ℂ) : ℂ → ℂ := fun z ↦ κ * (z - z₀)

/-- Definitional unfolding of `affineMap`. -/
theorem affineMap_def (κ z₀ : ℂ) : affineMap κ z₀ = fun z ↦ κ * (z - z₀) := by rfl

@[simp] theorem affineMap_apply (κ z₀ z : ℂ) : affineMap κ z₀ z = κ * (z - z₀) := by rfl

/-- The inverse complex affine map $\psi(t) = t / \kappa + z_0$. -/
noncomputable def affineInv (κ z₀ : ℂ) : ℂ → ℂ := fun t ↦ t / κ + z₀

/-- Definitional unfolding of `affineInv`. -/
theorem affineInv_def (κ z₀ : ℂ) : affineInv κ z₀ = fun t ↦ t / κ + z₀ := by rfl

@[simp] theorem affineInv_apply (κ z₀ t : ℂ) : affineInv κ z₀ t = t / κ + z₀ := by rfl

theorem affineMap_affineInv {κ : ℂ} (hκ : κ ≠ 0) (z₀ t : ℂ) :
    affineMap κ z₀ (affineInv κ z₀ t) = t := by
  simp only [affineMap_apply, affineInv_apply, add_sub_cancel_right]; exact mul_div_cancel₀ t hκ

theorem affineInv_affineMap {κ : ℂ} (hκ : κ ≠ 0) (z₀ z : ℂ) :
    affineInv κ z₀ (affineMap κ z₀ z) = z := by
  simp only [affineMap_apply, affineInv_apply]; rw [mul_div_cancel_left₀ _ hκ, sub_add_cancel]

/-- Injectivity of `affineMap κ z₀` for `κ ≠ 0`. -/
theorem affineMap_injective {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) :
    Function.Injective (affineMap κ z₀) := fun _ _ h ↦ by
  have h' := congrArg (affineInv κ z₀) h; rwa [affineInv_affineMap hκ, affineInv_affineMap hκ] at h'

/-- Surjectivity of `affineMap κ z₀` for `κ ≠ 0`. -/
theorem affineMap_surjective {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) :
    Function.Surjective (affineMap κ z₀) := fun t ↦ ⟨affineInv κ z₀ t, affineMap_affineInv hκ z₀ t⟩

private noncomputable def affineHomeomorph {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) : ℂ ≃ₜ ℂ :=
  ⟨⟨affineMap κ z₀, affineInv κ z₀, affineInv_affineMap hκ z₀, affineMap_affineInv hκ z₀⟩,
    continuous_const.mul (continuous_id.sub continuous_const),
    (continuous_id.div_const κ).add continuous_const⟩

private lemma affineInvPoly_comp {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) :
    (Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀).comp
      (Polynomial.C κ * (Polynomial.X - Polynomial.C z₀)) = Polynomial.X := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hκ, map_one, one_mul]; ring

private lemma affineMapPoly_comp {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) :
    (Polynomial.C κ * (Polynomial.X - Polynomial.C z₀)).comp
      (Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀) = Polynomial.X := by
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
    add_sub_cancel_right, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hκ, map_one, one_mul]

/-- Scaling of metric diameter under `affineMap κ z₀` for `κ ≠ 0`. -/
theorem diam_image_affineMap {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) (K : Set ℂ) :
    diam (affineMap κ z₀ '' K) = ‖κ‖ * diam K := by
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hdist : ∀ z₁ z₂ : ℂ, dist (affineMap κ z₀ z₁) (affineMap κ z₀ z₂) = ‖κ‖ * dist z₁ z₂ :=
    fun z₁ z₂ ↦ by rw [dist_eq_norm, dist_eq_norm, affineMap_apply, affineMap_apply,
      show κ * (z₁ - z₀) - κ * (z₂ - z₀) = κ * (z₁ - z₂) by ring, norm_mul]
  by_cases hbdd : Bornology.IsBounded K
  · have hmem : ∀ w₁ ∈ affineMap κ z₀ '' K, ∀ w₂ ∈ affineMap κ z₀ '' K,
        dist w₁ w₂ ≤ ‖κ‖ * diam K := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; rw [hdist]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbdd ha hb) hκ_pos.le
    have hbdd' := Metric.isBounded_iff.mpr ⟨‖κ‖ * diam K, hmem⟩
    refine le_antisymm
      (Metric.diam_le_of_forall_dist_le (mul_nonneg hκ_pos.le (diam_nonneg K)) hmem) ?_
    rw [← le_inv_mul_iff₀ hκ_pos]
    refine Metric.diam_le_of_forall_dist_le
      (mul_nonneg (inv_nonneg.mpr hκ_pos.le) (diam_nonneg _)) fun a ha b hb ↦ ?_
    rw [le_inv_mul_iff₀ hκ_pos, ← hdist]
    exact Metric.dist_le_diam_of_mem hbdd' ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  · have hunbdd' : ¬ Bornology.IsBounded (affineMap κ z₀ '' K) := fun hbdd' ↦ hbdd <| by
      obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd'
      refine Metric.isBounded_iff.mpr ⟨‖κ‖⁻¹ * C, fun a ha b hb ↦ ?_⟩
      rw [le_inv_mul_iff₀ hκ_pos, ← hdist]; exact hC (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    rw [diam_def, diam_def, Metric.diam_eq_zero_of_unbounded hunbdd',
      Metric.diam_eq_zero_of_unbounded hbdd, mul_zero]

/-- Scaling of minimal width under `affineMap κ z₀` on bounded sets for `κ ≠ 0`. -/
theorem width_image_affineMap {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) {K : Set ℂ}
    (hK : Bornology.IsBounded K) : width (affineMap κ z₀ '' K) = ‖κ‖ * width K := by
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hdir : ∀ γ : ℝ, dirWidth (affineMap κ z₀ '' K) γ = ‖κ‖ * dirWidth K (γ + κ.arg) := by
    intro γ; let γ' : ℝ := γ + κ.arg; let c : ℝ := ‖κ‖ * (z₀ * Complex.exp (Complex.I * γ')).re
    have hre : ∀ z : ℂ, (affineMap κ z₀ z * Complex.exp (Complex.I * γ)).re =
        ‖κ‖ * (z * Complex.exp (Complex.I * γ')).re - c := fun z ↦ by
      have hpolar : κ * Complex.exp (Complex.I * γ) = ‖κ‖ * Complex.exp (Complex.I * γ') := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I κ]
        rw [mul_assoc, ← Complex.exp_add]; congr 2; simp only [γ', Complex.ofReal_add]; ring
      have hmul : affineMap κ z₀ z * Complex.exp (Complex.I * γ) =
          (‖κ‖ : ℂ) * ((z - z₀) * Complex.exp (Complex.I * γ')) := by
        rw [affineMap_apply]; linear_combination (z - z₀) * hpolar
      rw [hmul, Complex.re_ofReal_mul, sub_mul, Complex.sub_re]; ring
    rcases K.eq_empty_or_nonempty with rfl | ⟨z₁, hz₁⟩
    · simp [dirWidth_def]
    · obtain ⟨hbddA, hbddB⟩ := dirWidth_bounds hK γ'
      let S : Set ℝ := (fun z : ℂ ↦ (z * Complex.exp (Complex.I * γ')).re) '' K
      have hS_ne : S.Nonempty := ⟨_, z₁, hz₁, rfl⟩
      have hS'_eq : (fun w : ℂ ↦ (w * Complex.exp (Complex.I * γ)).re) '' (affineMap κ z₀ '' K) =
          (fun t : ℝ ↦ ‖κ‖ * t - c) '' S := by
        ext y; simp only [S, mem_image]
        exact ⟨fun ⟨_, ⟨z, hz, h⟩, hy⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, hy ▸ h ▸ (hre z).symm⟩,
          fun ⟨_, ⟨z, hz, h⟩, hy⟩ ↦ ⟨affineMap κ z₀ z, ⟨z, hz, rfl⟩, hy ▸ h ▸ hre z⟩⟩
      rw [dirWidth_def, dirWidth_def, hS'_eq,
        csSup_mul_sub_image hS_ne hbddA hκ_pos c, csInf_mul_sub_image hS_ne hbddB hκ_pos c]; ring
  have hrange_eq : ∀ L : Set ℂ, dirWidth L '' Set.Icc (-Real.pi) Real.pi = Set.range (dirWidth L) :=
    fun L ↦ Subset.antisymm (image_subset_range _ _) fun y ⟨γ, hγ⟩ ↦
      let ⟨γ₀, hγ₀, hdir₀⟩ := exists_mem_Icc_dirWidth_eq L γ; ⟨γ₀, hγ₀, hdir₀.trans hγ⟩
  have himg_eq : dirWidth (affineMap κ z₀ '' K) '' Set.Icc (-Real.pi) Real.pi =
      (fun x : ℝ ↦ ‖κ‖ * x) '' (dirWidth K '' Set.Icc (-Real.pi) Real.pi) := by
    rw [hrange_eq, hrange_eq]; ext y; simp only [mem_range, mem_image]
    exact ⟨fun ⟨γ, hy⟩ ↦ ⟨_, ⟨γ + κ.arg, rfl⟩, hy ▸ (hdir γ).symm⟩,
      fun ⟨_, ⟨γ, hγ⟩, hy⟩ ↦ ⟨γ - κ.arg, by rw [hdir, sub_add_cancel, hγ, hy]⟩⟩
  have hne_set : (dirWidth K '' Set.Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨dirWidth K 0, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩
  have hbdd_set : BddBelow (dirWidth K '' Set.Icc (-Real.pi) Real.pi) :=
    ⟨0, fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ dirWidth_nonneg hK γ⟩
  rw [width_def, width_def, himg_eq]; exact csInf_mul_image hne_set hbdd_set hκ_pos

/-- Affine invariance of the slice `kSlice`: for `κ ≠ 0`, `affineMap κ z₀` maps
`kSlice K A B δ` onto `kSlice (affineMap κ z₀ '' K) (affineMap κ z₀ A) (affineMap κ z₀ B) δ`. -/
theorem image_affineMap_kSlice {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) (K : Set ℂ) (A B : ℂ) (δ : ℝ) :
    affineMap κ z₀ '' kSlice K A B δ =
      kSlice (affineMap κ z₀ '' K) (affineMap κ z₀ A) (affineMap κ z₀ B) δ := by
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hnorm_ne : (‖κ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
  have hre : ∀ z : ℂ, ((affineMap κ z₀ z - (affineMap κ z₀ A + affineMap κ z₀ B) / 2) *
        (star (affineMap κ z₀ B - affineMap κ z₀ A) /
          ‖affineMap κ z₀ B - affineMap κ z₀ A‖)).re =
      ‖κ‖ * ((z - (A + B) / 2) * (star (B - A) / ‖B - A‖)).re := fun z ↦ by
    have hprod : κ * star κ = ((‖κ‖ : ℂ) ^ 2) := by
      change κ * (starRingEnd ℂ) κ = _; rw [Complex.mul_conj', sq]
    simp only [affineMap_apply, show κ * (z - z₀) - (κ * (A - z₀) + κ * (B - z₀)) / 2 =
        κ * (z - (A + B) / 2) by ring,
      show κ * (B - z₀) - κ * (A - z₀) = κ * (B - A) by ring, norm_mul, star_mul',
      Complex.ofReal_mul]
    rw [show (κ * (z - (A + B) / 2)) * ((star κ * star (B - A)) / ((‖κ‖ : ℂ) * (‖B - A‖ : ℂ))) =
        ((κ * star κ) / (‖κ‖ : ℂ)) * ((z - (A + B) / 2) * (star (B - A) / (‖B - A‖ : ℂ))) by ring,
      hprod, sq, mul_div_cancel_right₀ _ hnorm_ne, Complex.re_ofReal_mul]
  have hdist : dist (affineMap κ z₀ A) (affineMap κ z₀ B) = ‖κ‖ * dist A B := by
    rw [dist_eq_norm, dist_eq_norm, affineMap_apply, affineMap_apply,
      show κ * (A - z₀) - κ * (B - z₀) = κ * (A - B) by ring, norm_mul]
  ext w; simp only [mem_image, mem_kSlice, Set.mem_Icc]; constructor
  · rintro ⟨z, ⟨hz, hlo, hhi⟩, rfl⟩; refine ⟨⟨z, hz, rfl⟩, ?_, ?_⟩ <;> rw [hre, hdist]
    · nlinarith [hκ_pos, hlo]
    · nlinarith [hκ_pos, hhi]
  · rintro ⟨⟨z, hz, rfl⟩, hlo, hhi⟩; rw [hre, hdist] at hlo hhi
    exact ⟨z, ⟨hz, by nlinarith, by nlinarith⟩, rfl⟩

/-- Affine pull-back preserves the root-location class `polyZerosIn`: for `κ ≠ 0`,
`p.comp (C κ⁻¹ * X + C z₀) ∈ polyZerosIn n (affineMap κ z₀ '' K) ↔ p ∈ polyZerosIn n K`. -/
theorem polyZerosIn_comp_affineInv {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) (n : ℕ) (K : Set ℂ)
    (p : ℂ[X]) :
    p.comp (Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀) ∈
        polyZerosIn n (affineMap κ z₀ '' K) ↔ p ∈ polyZerosIn n K := by
  let ψ : ℂ[X] := Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀
  have hψ_deg : ψ.natDegree = 1 := by
    rw [show ψ = Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀ from rfl,
      Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (inv_ne_zero hκ)]
  have hne_iff : p.comp ψ ≠ 0 ↔ p ≠ 0 :=
    ⟨fun h hp ↦ h (by rw [hp, Polynomial.zero_comp]), fun h hp ↦ h <| by
      rw [← Polynomial.comp_X (p := p), ← affineInvPoly_comp hκ z₀, ← Polynomial.comp_assoc, hp,
        Polynomial.zero_comp]⟩
  have heval_ψ : ∀ t : ℂ, (p.comp ψ).eval t = p.eval (affineInv κ z₀ t) := fun t ↦ by
    rw [Polynomial.eval_comp]; simp only [ψ, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, affineInv_apply]; ring_nf
  rw [mem_polyZerosIn_iff_eval, mem_polyZerosIn_iff_eval, hne_iff,
    Polynomial.natDegree_comp, hψ_deg, mul_one]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨z', hz'K, hz'eq⟩ := h (affineMap κ z₀ z) (by rw [heval_ψ, affineInv_affineMap hκ, hz])
    exact (affineMap_injective hκ z₀ hz'eq.symm) ▸ hz'K
  · rw [heval_ψ] at ht; exact ⟨affineInv κ z₀ t, h _ ht, affineMap_affineInv hκ z₀ t⟩

/-- Dual form of `polyZerosIn_comp_affineInv`: for `κ ≠ 0`,
`q.comp (C κ * (X - C z₀)) ∈ polyZerosIn n K ↔ q ∈ polyZerosIn n (affineMap κ z₀ '' K)`. -/
theorem polyZerosIn_comp_affineMap {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) (n : ℕ) (K : Set ℂ)
    (q : ℂ[X]) :
    q.comp (Polynomial.C κ * (Polynomial.X - Polynomial.C z₀)) ∈ polyZerosIn n K ↔
      q ∈ polyZerosIn n (affineMap κ z₀ '' K) := by
  have hcomp : (q.comp (Polynomial.C κ * (Polynomial.X - Polynomial.C z₀))).comp
      (Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀) = q := by
    rw [Polynomial.comp_assoc, affineMapPoly_comp hκ z₀, Polynomial.comp_X]
  rw [← polyZerosIn_comp_affineInv hκ z₀ n K, hcomp]

private lemma support_map_homeomorph {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) (μ : Measure X) : (μ.map e).support = e '' μ.support := by
  ext y; rw [Measure.support_eq_forall_isOpen, mem_image]; constructor
  · intro hy; refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Measure.support_eq_forall_isOpen]; intro V hyV hV
    have hU_open : IsOpen (e.symm ⁻¹' V) := hV.preimage e.continuous_invFun
    have hpreV : e ⁻¹' (e.symm ⁻¹' V) = V := by ext x; simp only [mem_preimage, e.symm_apply_apply]
    have hpos := hy (e.symm ⁻¹' V) (by simpa using hyV) hU_open
    rwa [Measure.map_apply e.continuous.measurable hU_open.measurableSet, hpreV] at hpos
  · rintro ⟨x, hx, rfl⟩ U hxU hU
    rw [Measure.support_eq_forall_isOpen] at hx
    rw [Measure.map_apply e.continuous.measurable hU.measurableSet]
    exact hx (e ⁻¹' U) hxU (hU.preimage e.continuous)

/-- Affine invariance of `lpNorm` under pushforward of `μ` by `affineMap κ z₀` for `κ ≠ 0`. -/
theorem lpNorm_comp_affineInv {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) (K : Set ℂ) (μ : Measure ℂ)
    (q : ℝ≥0∞) (p : ℂ[X]) :
    lpNorm (affineMap κ z₀ '' K) (μ.map (affineMap κ z₀)) q
        (p.comp (Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀)) =
      lpNorm K μ q p := by
  let e : ℂ ≃ₜ ℂ := affineHomeomorph hκ z₀
  have he_coe : (e : ℂ → ℂ) = affineMap κ z₀ := rfl
  have heval_e : ∀ z : ℂ,
      (p.comp (Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀)).eval (e z) = p.eval z :=
    fun z ↦ by
      rw [Polynomial.eval_comp]; simp only [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, he_coe, affineMap_apply]
      rw [mul_comm κ⁻¹, mul_assoc κ (z - z₀), mul_comm (z - z₀) κ⁻¹, ← mul_assoc κ κ⁻¹,
        mul_inv_cancel₀ hκ, one_mul, sub_add_cancel]
  have hpre : (e : ℂ → ℂ) ⁻¹' (e '' K) = K := e.injective.preimage_image K
  by_cases htop : q = ⊤
  · subst htop; rw [lpNorm_top, lpNorm_top, linfNorm_def, linfNorm_def]
    have hres : (μ.map (e : ℂ → ℂ)).restrict (e '' K) = (μ.restrict K).map (e : ℂ → ℂ) := by
      rw [e.measurableEmbedding.restrict_map, hpre]
    rw [← he_coe, hres, support_map_homeomorph e (μ.restrict K)]
    congr 1; ext r; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, hz_eq⟩, hr⟩ ↦ ⟨z, hz, by rw [← hr, ← hz_eq, heval_e]⟩,
      fun ⟨z, hz, hr⟩ ↦ ⟨e z, ⟨z, hz, rfl⟩, by rw [heval_e, hr]⟩⟩
  · rw [lpNorm_eq_lqNorm _ _ htop, lpNorm_eq_lqNorm _ _ htop, lqNorm_def, lqNorm_def,
      ← he_coe, e.measurableEmbedding.setIntegral_map, hpre]
    simp only [heval_e]

/-- Derivative scaling of `lpNorm` under affine pullback for `κ ≠ 0` and `q ≠ 0`. -/
theorem lpNorm_derivative_comp_affineInv {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) (K : Set ℂ)
    (μ : Measure ℂ) {q : ℝ≥0∞} (hq : q ≠ 0) (p : ℂ[X]) :
    lpNorm (affineMap κ z₀ '' K) (μ.map (affineMap κ z₀)) q
        (p.comp (Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀)).derivative =
      ‖κ‖⁻¹ * lpNorm K μ q p.derivative := by
  let ψ : ℂ[X] := Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀
  have hderiv : (p.comp ψ).derivative = Polynomial.C κ⁻¹ * p.derivative.comp ψ := by
    rw [Polynomial.derivative_comp]
    simp only [ψ, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_mul, add_zero, one_mul, mul_comm]
  rw [hderiv, lpNorm_C_mul _ _ hq, norm_inv, lpNorm_comp_affineInv hκ]

/-- Affine invariance of the Turán–Erőd constant: for `κ ≠ 0` and `q ≠ 0`,
`turanErodConst n q K μ` equals `‖κ‖` times the constant on `(affineMap κ z₀ '' K, μ.map _)`. -/
theorem turanErodConst_affineMap {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) (n : ℕ) {q : ℝ≥0∞}
    (hq : q ≠ 0) (K : Set ℂ) (μ : Measure ℂ) :
    turanErodConst n q K μ =
      ‖κ‖ * turanErodConst n q (affineMap κ z₀ '' K) (μ.map (affineMap κ z₀)) := by
  let ψ : ℂ[X] := Polynomial.C κ⁻¹ * Polynomial.X + Polynomial.C z₀
  let φ : ℂ[X] := Polynomial.C κ * (Polynomial.X - Polynomial.C z₀)
  let S : Set ℝ := (fun p : ℂ[X] ↦ lpNorm K μ q p.derivative / lpNorm K μ q p) ''
    {p ∈ polyZerosIn n K | lpNorm K μ q p ≠ 0}
  have hS'_eq : (fun p' : ℂ[X] ↦ lpNorm (affineMap κ z₀ '' K) (μ.map (affineMap κ z₀)) q
        p'.derivative / lpNorm (affineMap κ z₀ '' K) (μ.map (affineMap κ z₀)) q p') ''
      {p' ∈ polyZerosIn n (affineMap κ z₀ '' K) |
        lpNorm (affineMap κ z₀ '' K) (μ.map (affineMap κ z₀)) q p' ≠ 0} =
      (fun x : ℝ ↦ ‖κ‖⁻¹ * x) '' S := by
    ext y; simp only [S, mem_image, mem_sep_iff]; constructor
    · rintro ⟨p', ⟨hp'mem, hp'ne⟩, rfl⟩
      have hcomp : (p'.comp φ).comp ψ = p' := by
        rw [Polynomial.comp_assoc, affineMapPoly_comp hκ z₀, Polynomial.comp_X]
      have hnorm : lpNorm K μ q (p'.comp φ) =
          lpNorm (affineMap κ z₀ '' K) (μ.map (affineMap κ z₀)) q p' := by
        rw [← lpNorm_comp_affineInv hκ z₀ K μ q (p'.comp φ), hcomp]
      have hderiv := lpNorm_derivative_comp_affineInv hκ z₀ K μ hq (p'.comp φ)
      rw [hcomp] at hderiv
      exact ⟨_, ⟨p'.comp φ, ⟨(polyZerosIn_comp_affineMap hκ z₀ n K p').mpr hp'mem,
        hnorm ▸ hp'ne⟩, rfl⟩, by rw [hderiv, hnorm, mul_div_assoc]⟩
    · rintro ⟨_, ⟨p, ⟨hpmem, hpne⟩, rfl⟩, rfl⟩
      have hnorm := lpNorm_comp_affineInv hκ z₀ K μ q p
      refine ⟨p.comp ψ, ⟨(polyZerosIn_comp_affineInv hκ z₀ n K p).mpr hpmem, hnorm ▸ hpne⟩, ?_⟩
      rw [lpNorm_derivative_comp_affineInv hκ _ _ _ hq, hnorm, mul_div_assoc]
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  rw [turanErodConst_def, turanErodConst_def]; change sInf S = ‖κ‖ * sInf _; rw [hS'_eq]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · simp [hS_empty]
  · rw [csInf_mul_image hS_ne (bddBelow_turanErodConst n q K μ) (inv_pos.mpr hκ_pos),
      ← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul]

/-- Given distinct points `A, B ∈ K`, the affine map with `z₀ = (A + B) / 2` and
`κ = 2 / (B - A)` satisfies `κ ≠ 0`, `‖κ‖ = 2 / dist A B`, maps `A` to `-1` and `B` to `1`,
and puts both `-1` and `1` in `affineMap κ z₀ '' K`. -/
theorem exists_affineMap_normalize {K : Set ℂ} {A B : ℂ}
    (hA : A ∈ K) (hB : B ∈ K) (hAB : A ≠ B) :
    ∃ κ z₀ : ℂ, κ ≠ 0 ∧ ‖κ‖ = 2 / dist A B ∧
      affineMap κ z₀ A = -1 ∧ affineMap κ z₀ B = 1 ∧
      (-1 : ℂ) ∈ affineMap κ z₀ '' K ∧ (1 : ℂ) ∈ affineMap κ z₀ '' K := by
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have h1 : affineMap (2 / (B - A)) ((A + B) / 2) A = -1 := by
    simp only [affineMap_apply]; field_simp; ring
  have h2 : affineMap (2 / (B - A)) ((A + B) / 2) B = 1 := by
    simp only [affineMap_apply]; field_simp; ring
  exact ⟨2 / (B - A), (A + B) / 2, div_ne_zero two_ne_zero hBA,
    by rw [norm_div, Complex.norm_ofNat, dist_comm, dist_eq_norm],
    h1, h2, ⟨A, hA, h1⟩, ⟨B, hB, h2⟩⟩

end Papers.arxiv_2306_14315
