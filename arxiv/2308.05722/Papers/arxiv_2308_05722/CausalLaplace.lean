module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Arithmetic progressions and
   holomorphic phase retrieval", arXiv:2308.05722 (v2), https://arxiv.org/abs/2308.05722 (DOI:
   https://doi.org/10.1112/blms.13134). Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import Mathlib.Analysis.Convolution

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Causal $L^1(\mathbb{R}_+)$ Laplace Transforms and Uniqueness Sets

Formalizes the causal $L^1(\mathbb{R}_+)$ space, one-sided Laplace transform on
$\overline{\mathbb{H}}$ and $\mathbb{H}$, causal Laplace convolution identity, Laplace uniqueness
sets, positive dilation invariance, Lerch's theorem on $\{a n + b \mid n \in \mathbb{N}\}$,
and classical uniqueness on $(0, \infty)$ for Section 3 (`\label{sec:proof_consequences}`) of
Lukas Liehr, *Arithmetic progressions and holomorphic phase retrieval*
(`main.tex`).

## Main declarations

- `Papers.arxiv_2308_05722.L1Pos`, `Papers.arxiv_2308_05722.toL1Pos`,
  `instNontrivialL1Pos`, `not_mem_l1Pos_exp_neg_abs`,
  `Papers.arxiv_2308_05722.isClosed_l1Pos`
- `Papers.arxiv_2308_05722.integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane`,
  `Papers.arxiv_2308_05722.norm_oneSidedLaplace_le_integral_norm`,
  `Papers.arxiv_2308_05722.continuousOn_oneSidedLaplace_closedRightHalfPlane`,
  `Papers.arxiv_2308_05722.hasDerivAt_oneSidedLaplace`,
  `Papers.arxiv_2308_05722.differentiableOn_oneSidedLaplace_openRightHalfPlane`,
  `Papers.arxiv_2308_05722.isBoundedHolomorphicOn_oneSidedLaplace_openRightHalfPlane`,
  `Papers.arxiv_2308_05722.oneSidedLaplace_posConvolution`,
  `Papers.arxiv_2308_05722.norm_oneSidedLaplace_sq_eq_oneSidedLaplace_posConvolution`
- `Papers.arxiv_2308_05722.IsLaplaceUniquenessSet`,
  `Papers.arxiv_2308_05722.isLaplaceUniquenessSet_iff_L1Pos`,
  `Papers.arxiv_2308_05722.IsLaplaceUniquenessSet.image_mul_pos`,
  `Papers.arxiv_2308_05722.IsLaplaceUniquenessSet.smul_pos`,
  `Papers.arxiv_2308_05722.isLaplaceUniquenessSet_nat_mul_add`,
  `Papers.arxiv_2308_05722.isLaplaceUniquenessSet_Ioi_zero`,
  `Papers.arxiv_2308_05722.isLaplaceUniquenessSet_Ici_zero`
- Helper lemmas for `PaleyWiener.oneSidedLaplace`: `oneSidedLaplace_eq_integral_Ici`,
  `oneSidedLaplace_neg`

## Source correspondence

- `main.tex` (`\label{sec:proof_consequences}`, lines 400--412):
  causal $L^1(\mathbb{R}_+)$ Laplace transform properties, convolution theorem, uniqueness sets,
  classical Laplace uniqueness, and Lerch's theorem.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05722

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Pointwise

/-! ### Causal $L^1(\mathbb{R}_+)$ Space and One-Sided Laplace Transform -/

section CausalL1AndLaplace

/-- The closed linear subspace $L^1(\mathbb{R}_+) \subseteq L^1(\mathbb{R})$ of integrable
functions vanishing a.e. on $(-\infty, 0)$. -/
def L1Pos : Submodule ℂ (Lp ℂ 1 (volume : Measure ℝ)) where
  carrier := {f : Lp ℂ 1 volume | ∀ᵐ t : ℝ, t < 0 → f t = 0}
  zero_mem' := (Lp.coeFn_zero ℂ 1 (volume : Measure ℝ)).mono fun _ ht _ ↦ ht
  add_mem' {f g} hf hg := by
    have hf' : ∀ᵐ t : ℝ, t < 0 → f t = 0 := hf; have hg' : ∀ᵐ t : ℝ, t < 0 → g t = 0 := hg
    filter_upwards [Lp.coeFn_add f g, hf', hg'] with t hadd hf0 hg0 ht
    rw [hadd, Pi.add_apply, hf0 ht, hg0 ht, add_zero]
  smul_mem' c {f} hf := by
    have hf' : ∀ᵐ t : ℝ, t < 0 → f t = 0 := hf
    filter_upwards [Lp.coeFn_smul c f, hf'] with t hsmul hf0 ht
    rw [hsmul, Pi.smul_apply, hf0 ht, smul_zero]

/-- Definitional characterization of `L1Pos`. -/
lemma l1Pos_def : (L1Pos : Set (Lp ℂ 1 (volume : Measure ℝ))) =
    {f : Lp ℂ 1 volume | ∀ᵐ t : ℝ, t < 0 → f t = 0} := rfl

/-- Membership characterization for `L1Pos`. -/
@[simp, grind =]
lemma mem_l1Pos_iff {f : Lp ℂ 1 (volume : Measure ℝ)} :
    f ∈ L1Pos ↔ ∀ᵐ t : ℝ, t < 0 → f t = 0 := Iff.rfl

/-- Every element of `L1Pos` restricts to an integrable function on $(0, \infty)$. -/
lemma integrableOn_Ioi_of_mem_l1Pos {f : Lp ℂ 1 (volume : Measure ℝ)} :
    IntegrableOn (f : ℝ → ℂ) (Ioi (0 : ℝ)) volume := (L1.integrable_coeFn f).integrableOn

/-- An element `f ∈ L1Pos` equals zero iff it vanishes a.e. on $(0, \infty)$. -/
lemma eq_zero_iff_ae_eq_zero_Ioi_of_mem_l1Pos {f : Lp ℂ 1 (volume : Measure ℝ)}
    (hf : f ∈ L1Pos) : f = 0 ↔ (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  refine ⟨fun h ↦ by subst h; exact (Lp.coeFn_zero ℂ 1 volume).restrict, fun hIoi ↦ Lp.ext ?_⟩
  let g : ℝ → ℂ := (f : ℝ → ℂ)
  have hIio : g =ᵐ[volume.restrict (Iio (0 : ℝ))] 0 :=
    (ae_restrict_iff' measurableSet_Iio).mpr <| (mem_l1Pos_iff.mp hf).mono fun _ ht hlt ↦ ht hlt
  have hIci : g =ᵐ[volume.restrict (Ici (0 : ℝ))] 0 := by
    rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hzero : g =ᵐ[volume] 0 := by
    rw [EventuallyEq, ae_iff, ← Measure.restrict_add_restrict_compl (μ := volume) measurableSet_Iio,
      add_apply, show (Iio (0 : ℝ))ᶜ = Ici (0 : ℝ) by ext t; simp,
      ae_iff.mp hIio, ae_iff.mp hIci, add_zero]
  exact hzero.trans (Lp.coeFn_zero ℂ 1 volume).symm

/-- Embeds any `f` integrable on $(0, \infty)$ into `L1Pos` by zero extension. -/
def toL1Pos {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) : L1Pos :=
  ⟨((integrable_indicator_iff measurableSet_Ioi).mpr hf).toL1 ((Ioi (0 : ℝ)).indicator f), by
    rw [mem_l1Pos_iff]
    filter_upwards [((integrable_indicator_iff measurableSet_Ioi).mpr hf).coeFn_toL1]
      with t ht hneg
    rw [ht, indicator_of_notMem (notMem_Ioi.mpr hneg.le)]⟩

/-- Explicit formula for the underlying `Lp` element of `toL1Pos hf`. -/
lemma toL1Pos_def {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    (toL1Pos hf : Lp ℂ 1 (volume : Measure ℝ)) =
      ((integrable_indicator_iff measurableSet_Ioi).mpr hf).toL1
        ((Ioi (0 : ℝ)).indicator f) := rfl

/-- Almost-everywhere agreement on $(0, \infty)$ between `(toL1Pos hf : ℝ → ℂ)` and `f`. -/
lemma toL1Pos_ae_eq_Ioi {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    ((toL1Pos hf : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
  filter_upwards [((integrable_indicator_iff measurableSet_Ioi).mpr hf).coeFn_toL1.restrict
    (s := Ioi (0 : ℝ)), ae_restrict_mem measurableSet_Ioi] with t ht hmem
  rw [toL1Pos_def, ht, indicator_of_mem hmem]

/-- `L1Pos` is a nontrivial vector space (witness: $e^{-t} \mathbf{1}_{(0, \infty)}(t)$). -/
instance instNontrivialL1Pos : Nontrivial L1Pos := by
  let e : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have he_int : IntegrableOn e (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_Ioi 0).ofReal.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
  refine ⟨⟨toL1Pos he_int, 0, fun hzero ↦ ?_⟩⟩
  have hae := (eq_zero_iff_ae_eq_zero_Ioi_of_mem_l1Pos (toL1Pos he_int).2).mp
    (congrArg Subtype.val hzero)
  have he_z : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 0 :=
    integral_eq_zero_of_ae (((toL1Pos_ae_eq_Ioi he_int).symm.trans hae).mono fun _ ht ↦ by
      simpa only [e, Pi.zero_apply, Complex.ofReal_re, Complex.zero_re]
        using congrArg Complex.re ht)
  linarith [integral_exp_neg_Ioi_zero]

/-- Negative witness for `L1Pos`: $t \mapsto e^{-|t|}$ in $L^1(\mathbb{R})$ does not lie in
`L1Pos`. -/
theorem not_mem_l1Pos_exp_neg_abs : ∃ f : Lp ℂ 1 (volume : Measure ℝ), f ∉ L1Pos := by
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-|t|) : ℂ)
  have hg_int : Integrable g (volume : Measure ℝ) := by
    have hreal : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) (volume : Measure ℝ) := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      exact ⟨(integrableOn_exp_Iic 0).congr_fun (fun t ht ↦ by
        rw [abs_of_nonpos (mem_Iic.mp ht), neg_neg]) measurableSet_Iic,
        (integrableOn_exp_neg_Ioi 0).congr_fun (fun t ht ↦ by
          rw [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi⟩
    exact hreal.ofReal
  refine ⟨hg_int.toL1 g, fun hmem ↦ ?_⟩
  have hae : ∀ᵐ t ∂volume.restrict (Iio (0 : ℝ)), g t = 0 :=
    (ae_restrict_iff' measurableSet_Iio).mpr (by
      filter_upwards [hg_int.coeFn_toL1, mem_l1Pos_iff.mp hmem] with t hcoe ht hneg
      exact hcoe ▸ ht hneg)
  have hne : NeZero (volume.restrict (Iio (0 : ℝ))) :=
    ⟨by rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Iio]; simp⟩
  obtain ⟨t, ht⟩ := hae.exists
  exact (Real.exp_pos _).ne'
    (by simpa only [g, Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re ht)

/-- `L1Pos` is closed in `Lp ℂ 1 volume`. -/
lemma isClosed_l1Pos : IsClosed (L1Pos : Set (Lp ℂ 1 (volume : Measure ℝ))) := by
  let S : Lp ℂ 1 (volume : Measure ℝ) → ℝ := fun f ↦ ∫ t in Iio (0 : ℝ), ‖(f : ℝ → ℂ) t‖
  have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun f ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {g} hg ↦ by
      rw [dist_eq_norm, Real.norm_eq_abs]
      have hf_int := (L1.integrable_coeFn f).norm.integrableOn (s := Iio (0 : ℝ))
      have hg_int := (L1.integrable_coeFn g).norm.integrableOn (s := Iio (0 : ℝ))
      have hdiff_le : |S g - S f| ≤
          ∫ t in Iio (0 : ℝ), ‖((g - f : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) t‖ :=
        calc |S g - S f| = |∫ t in Iio (0 : ℝ), (‖(g : ℝ → ℂ) t‖ - ‖(f : ℝ → ℂ) t‖)| := by
              rw [← integral_sub hg_int hf_int]
          _ ≤ ∫ t in Iio (0 : ℝ), |‖(g : ℝ → ℂ) t‖ - ‖(f : ℝ → ℂ) t‖| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ t in Iio (0 : ℝ), ‖((g - f : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) t‖ := by
              refine integral_mono_ae ((hg_int.sub hf_int).abs)
                ((L1.integrable_coeFn (g - f)).norm.integrableOn) ?_
              filter_upwards [(Lp.coeFn_sub g f).restrict] with t ht
              rw [ht, Pi.sub_apply]; exact abs_norm_sub_norm_le _ _
      have hIio_le :
          ∫ t in Iio (0 : ℝ), ‖((g - f : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ≤ ‖g - f‖ := by
        rw [L1.norm_eq_integral_norm (g - f)]
        exact setIntegral_le_integral (L1.integrable_coeFn (g - f)).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
      exact (hdiff_le.trans hIio_le).trans_lt (by simpa [dist_eq_norm] using hg)⟩
  have heq : (L1Pos : Set (Lp ℂ 1 (volume : Measure ℝ))) = S ⁻¹' {0} := by
    ext f; rw [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, mem_l1Pos_iff]
    have hnn : 0 ≤ᵐ[volume.restrict (Iio (0 : ℝ))] fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖ :=
      Eventually.of_forall fun _ ↦ norm_nonneg _
    have hint := (L1.integrable_coeFn f).norm.integrableOn (s := Iio (0 : ℝ))
    rw [show S f = ∫ t in Iio (0 : ℝ), ‖(f : ℝ → ℂ) t‖ from rfl,
      integral_eq_zero_iff_of_nonneg_ae hnn hint, EventuallyEq, ae_restrict_iff' measurableSet_Iio]
    exact ⟨fun h ↦ h.mono fun _ ht hlt ↦ norm_eq_zero.mpr (ht hlt),
      fun h ↦ h.mono fun _ ht hlt ↦ norm_eq_zero.mp (ht hlt)⟩
  rw [heq]; exact isClosed_singleton.preimage hS_cont

private lemma norm_exp_neg_mul_ofReal_le_one {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane)
    {t : ℝ} (ht : 0 ≤ t) : ‖Complex.exp (-s * (t : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hs_re : 0 ≤ s.re := Complex.mem_closedRightHalfPlane_iff.mp hs
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]; nlinarith

/-- For `f` integrable on $(0, \infty)$ and $s \in \overline{\mathbb{H}}$, $t \mapsto e^{-s t} f(t)$
is integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi (0 : ℝ)) volume := by
  refine hf.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_exp_neg_mul_ofReal_le_one hs (mem_Ioi.mp ht).le)
    (norm_nonneg (f t))).trans_eq (one_mul _)

/-- Pointwise a.e. equality on $(0, \infty)$ preserves `PaleyWiener.oneSidedLaplace`. -/
lemma oneSidedLaplace_congr_ae_Ioi {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) (s : ℂ) :
    PaleyWiener.oneSidedLaplace f s = PaleyWiener.oneSidedLaplace g s := by
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
  exact integral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])

/-- `PaleyWiener.oneSidedLaplace` agrees with the set integral over $[0, \infty)$. -/
lemma oneSidedLaplace_eq_integral_Ici (f : ℝ → ℂ) (s : ℂ) :
    PaleyWiener.oneSidedLaplace f s = ∫ t in Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t := by
  rw [PaleyWiener.oneSidedLaplace_def, integral_Ici_eq_integral_Ioi]

/-- Additivity of `PaleyWiener.oneSidedLaplace` on `Complex.closedRightHalfPlane`. -/
lemma oneSidedLaplace_add_of_integrableOn {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) (hg : IntegrableOn g (Ioi (0 : ℝ)) volume)
    {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane) :
    PaleyWiener.oneSidedLaplace (f + g) s =
      PaleyWiener.oneSidedLaplace f s + PaleyWiener.oneSidedLaplace g s := by
  simp only [PaleyWiener.oneSidedLaplace_def, Pi.add_apply, mul_add]
  exact integral_add (integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane hf hs)
    (integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane hg hs)

/-- Negation of `PaleyWiener.oneSidedLaplace`. -/
lemma oneSidedLaplace_neg (f : ℝ → ℂ) (s : ℂ) :
    PaleyWiener.oneSidedLaplace (-f) s = -PaleyWiener.oneSidedLaplace f s := by
  simp only [PaleyWiener.oneSidedLaplace_def, Pi.neg_apply, mul_neg, integral_neg]

/-- Subtractivity of `PaleyWiener.oneSidedLaplace` on `Complex.closedRightHalfPlane`. -/
lemma oneSidedLaplace_sub_of_integrableOn {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) (hg : IntegrableOn g (Ioi (0 : ℝ)) volume)
    {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane) :
    PaleyWiener.oneSidedLaplace (f - g) s =
      PaleyWiener.oneSidedLaplace f s - PaleyWiener.oneSidedLaplace g s := by
  simp only [PaleyWiener.oneSidedLaplace_def, Pi.sub_apply, mul_sub]
  exact integral_sub (integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane hf hs)
    (integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane hg hs)

/-- Uniform $L^1$ bound $|\mathcal{L}f(s)| \le \|f\|_{L^1(\mathbb{R}_+)}$ on
$\overline{\mathbb{H}}$. -/
theorem norm_oneSidedLaplace_le_integral_norm {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) :
    ‖PaleyWiener.oneSidedLaplace f s‖ ≤ ∫ t in Ioi (0 : ℝ), ‖f t‖ := by
  rw [PaleyWiener.oneSidedLaplace_def]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane hf hs).norm hf.norm ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_exp_neg_mul_ofReal_le_one hs (mem_Ioi.mp ht).le)
    (norm_nonneg (f t))).trans_eq (one_mul _)

/-- Continuity of the one-sided Laplace transform on $\overline{\mathbb{H}}$ for
$f \in L^1(\mathbb{R}_+)$. -/
theorem continuousOn_oneSidedLaplace_closedRightHalfPlane {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    ContinuousOn (PaleyWiener.oneSidedLaplace f) Complex.closedRightHalfPlane := by
  rw [show PaleyWiener.oneSidedLaplace f =
      fun s : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t from
    funext (PaleyWiener.oneSidedLaplace_def f)]
  refine continuousOn_of_dominated
    (F := fun (s : ℂ) (t : ℝ) ↦ Complex.exp (-s * (t : ℂ)) * f t) (bound := fun t ↦ ‖f t‖)
    (fun _ _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    (fun s hs ↦ ?_) hf.norm
    (Eventually.of_forall fun t ↦
      (by fun_prop : Continuous fun s : ℂ ↦ Complex.exp (-s * (t : ℂ)) * f t).continuousOn)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_exp_neg_mul_ofReal_le_one hs (mem_Ioi.mp ht).le)
    (norm_nonneg (f t))).trans_eq (one_mul _)

/-- Complex derivative of `PaleyWiener.oneSidedLaplace f` on $\mathbb{H}$ for
$f \in L^1(\mathbb{R}_+)$. -/
theorem hasDerivAt_oneSidedLaplace {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume)
    {s₀ : ℂ} (hs₀ : s₀ ∈ Complex.openRightHalfPlane) :
    HasDerivAt (PaleyWiener.oneSidedLaplace f)
      (∫ t in Ioi (0 : ℝ), -(t : ℂ) * Complex.exp (-s₀ * (t : ℂ)) * f t) s₀ := by
  rw [show PaleyWiener.oneSidedLaplace f =
      fun s : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * f t from
    funext (PaleyWiener.oneSidedLaplace_def f)]
  set c : ℝ := s₀.re / 2
  have hc_pos : 0 < c := half_pos (Complex.mem_openRightHalfPlane_iff.mp hs₀)
  let F : ℂ → ℝ → ℂ := fun s t ↦ Complex.exp (-s * (t : ℂ)) * f t
  let F' : ℂ → ℝ → ℂ := fun s t ↦ -(t : ℂ) * Complex.exp (-s * (t : ℂ)) * f t
  have hball_re : ∀ s ∈ ball s₀ c, c ≤ s.re := fun s hs ↦ by
    have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa using Complex.abs_re_le_norm (s - s₀)
    have h1 := (abs_le.mp (hre.trans (mem_ball_iff_norm.mp hs).le)).1; dsimp [c] at *; linarith
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ s ∈ ball s₀ c, ‖F' s t‖ ≤ c⁻¹ * ‖f t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hexp : t * Real.exp (-s.re * t) ≤ c⁻¹ := by
      have h1 : t * Real.exp (-s.re * t) ≤ t * Real.exp (-(c * t)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hball_re s hs])) ht_pos.le
      have h2 : (t * Real.exp (-(c * t))) * c ≤ 1 := by
        rw [mul_comm _ c, ← mul_assoc, Real.exp_neg]
        exact (mul_inv_le_iff₀ (Real.exp_pos (c * t))).mpr
          (by simpa using (by linarith [Real.add_one_le_exp (c * t)] : c * t ≤ Real.exp (c * t)))
      exact h1.trans (((le_inv_mul_iff₀' hc_pos).mpr h2).trans_eq (mul_one _))
    calc ‖F' s t‖ = (t * Real.exp (-s.re * t)) * ‖f t‖ := by
          simp [F', Complex.norm_exp, abs_of_pos ht_pos]
      _ ≤ c⁻¹ * ‖f t‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ s ∈ ball s₀ c, HasDerivAt (F · t) (F' s t) s :=
    Eventually.of_forall fun t s _ ↦
      (((hasDerivAt_id' s).neg.mul_const (t : ℂ)).cexp.mul_const (f t)).congr_deriv (by
        dsimp only [F']; simp only [Pi.neg_apply, neg_mul, mul_neg]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (ball_mem_nhds s₀ hc_pos)
    (Eventually.of_forall fun _ ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    (integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane hf
      (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs₀))
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    hbound (hf.norm.const_mul c⁻¹) hdiff).2

/-- Holomorphy of `PaleyWiener.oneSidedLaplace f` on `Complex.openRightHalfPlane`. -/
theorem differentiableOn_oneSidedLaplace_openRightHalfPlane {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    DifferentiableOn ℂ (PaleyWiener.oneSidedLaplace f) Complex.openRightHalfPlane :=
  fun _ hs ↦ (hasDerivAt_oneSidedLaplace hf hs).differentiableAt.differentiableWithinAt

/-- Every $f \in L^1(\mathbb{R}_+)$ has bounded holomorphic Laplace transform on $\mathbb{H}$. -/
theorem isBoundedHolomorphicOn_oneSidedLaplace_openRightHalfPlane {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    Complex.IsBoundedHolomorphicOn Complex.openRightHalfPlane (PaleyWiener.oneSidedLaplace f) :=
  ⟨differentiableOn_oneSidedLaplace_openRightHalfPlane hf,
    ∫ t in Ioi (0 : ℝ), ‖f t‖, integral_nonneg (fun _ ↦ norm_nonneg _),
    fun _ hs ↦ norm_oneSidedLaplace_le_integral_norm hf
      (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs)⟩

/-- Pointwise evaluation of `posConvolution f h (ContinuousLinearMap.mul ℝ ℂ)` for `0 < x`. -/
@[simp]
lemma posConvolution_mul_apply_of_pos (f h : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    posConvolution f h (ContinuousLinearMap.mul ℝ ℂ) volume x =
      ∫ y in (0 : ℝ)..x, f y * h (x - y) := by simp [posConvolution, hx]

/-- Vanishing of `posConvolution f h (ContinuousLinearMap.mul ℝ ℂ)` for `x ≤ 0`. -/
@[simp]
lemma posConvolution_mul_apply_of_nonpos (f h : ℝ → ℂ) {x : ℝ} (hx : x ≤ 0) :
    posConvolution f h (ContinuousLinearMap.mul ℝ ℂ) volume x = 0 := by simp [posConvolution, hx]

/-- Causal convolution of two functions integrable on $(0, \infty)$ is integrable on
$\mathbb{R}$. -/
theorem integrable_posConvolution_mul {f h : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) (hh : IntegrableOn h (Ioi (0 : ℝ)) volume) :
    Integrable (posConvolution f h (ContinuousLinearMap.mul ℝ ℂ)) volume :=
  integrable_posConvolution hf hh (ContinuousLinearMap.mul ℝ ℂ)

/-- **Causal Laplace Convolution Theorem**: for $f, h \in L^1(\mathbb{R}_+)$ and every
$s \in \overline{\mathbb{H}}$,
$\mathcal{L}(f * h)(s) = \mathcal{L}f(s) \, \mathcal{L}h(s)$. -/
theorem oneSidedLaplace_posConvolution {f h : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) (hh : IntegrableOn h (Ioi (0 : ℝ)) volume)
    {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane) :
    PaleyWiener.oneSidedLaplace (posConvolution f h (ContinuousLinearMap.mul ℝ ℂ)) s =
      PaleyWiener.oneSidedLaplace f s * PaleyWiener.oneSidedLaplace h s := by
  let fₛ : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * f t
  let hₛ : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * h t
  have hconv := integral_posConvolution
    (integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane hf hs)
    (integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane hh hs) (ContinuousLinearMap.mul ℝ ℂ)
  change ∫ x in Ioi (0 : ℝ), ∫ y in (0 : ℝ)..x, fₛ y * hₛ (x - y) =
      PaleyWiener.oneSidedLaplace f s * PaleyWiener.oneSidedLaplace h s at hconv
  rw [← hconv, PaleyWiener.oneSidedLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [posConvolution_mul_apply_of_pos f h (mem_Ioi.mp hx), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hexp : Complex.exp (-s * (x : ℂ)) =
      Complex.exp (-s * (y : ℂ)) * Complex.exp (-s * ((x - y : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  dsimp only [fₛ, hₛ]; rw [hexp]; ring

/-- Modulus-squared Laplace convolution identity on $\mathbb{R}_+$:
$|\mathcal{L}f(u)|^2 = \mathcal{L}(f * \overline{f})(u)$ for $u \ge 0$. -/
theorem norm_oneSidedLaplace_sq_eq_oneSidedLaplace_posConvolution {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) {u : ℝ} (hu : 0 ≤ u) :
    ((‖PaleyWiener.oneSidedLaplace f (u : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      PaleyWiener.oneSidedLaplace
        (posConvolution f (fun t ↦ star (f t)) (ContinuousLinearMap.mul ℝ ℂ)) (u : ℂ) := by
  have hstar_int : IntegrableOn (fun t ↦ star (f t)) (Ioi (0 : ℝ)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  rw [oneSidedLaplace_posConvolution hf hstar_int
      (by simpa [Complex.mem_closedRightHalfPlane_iff] using hu),
    PaleyWiener.oneSidedLaplace_star_eq_schwarzReflect, PaleyWiener.schwarzReflect_apply,
    Complex.star_def, Complex.conj_ofReal, Complex.mul_conj']; norm_cast

end CausalL1AndLaplace

/-! ### Laplace Uniqueness Sets, Classical Uniqueness, and Lerch's Theorem -/

section LaplaceUniquenessSets

/-- A subset $U \subseteq [0, \infty)$ is a *uniqueness set for the Laplace transform* if every
$f \in L^1(\mathbb{R}_+)$ whose Laplace transform vanishes on $U$ vanishes a.e. on $(0, \infty)$. -/
def IsLaplaceUniquenessSet (U : Set ℝ) : Prop :=
  U ⊆ Ici (0 : ℝ) ∧ ∀ f : ℝ → ℂ, IntegrableOn f (Ioi (0 : ℝ)) volume →
    (∀ u ∈ U, PaleyWiener.oneSidedLaplace f (u : ℂ) = 0) →
    f =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0

/-- Definitional unfolding of `IsLaplaceUniquenessSet`. -/
lemma isLaplaceUniquenessSet_def (U : Set ℝ) :
    IsLaplaceUniquenessSet U = (U ⊆ Ici (0 : ℝ) ∧ ∀ f : ℝ → ℂ,
      IntegrableOn f (Ioi (0 : ℝ)) volume →
      (∀ u ∈ U, PaleyWiener.oneSidedLaplace f (u : ℂ) = 0) →
      f =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) := rfl

/-- Characterization of `IsLaplaceUniquenessSet`. -/
@[simp, grind =]
lemma isLaplaceUniquenessSet_iff {U : Set ℝ} :
    IsLaplaceUniquenessSet U ↔ U ⊆ Ici (0 : ℝ) ∧ ∀ f : ℝ → ℂ,
      IntegrableOn f (Ioi (0 : ℝ)) volume →
      (∀ u ∈ U, PaleyWiener.oneSidedLaplace f (u : ℂ) = 0) →
      f =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := Iff.rfl

/-- Characterization of `IsLaplaceUniquenessSet` using `Ici 0`. -/
lemma isLaplaceUniquenessSet_iff_Ici {U : Set ℝ} :
    IsLaplaceUniquenessSet U ↔ U ⊆ Ici (0 : ℝ) ∧ ∀ f : ℝ → ℂ,
      IntegrableOn f (Ici (0 : ℝ)) volume →
      (∀ u ∈ U, PaleyWiener.oneSidedLaplace f (u : ℂ) = 0) →
      f =ᵐ[volume.restrict (Ici (0 : ℝ))] 0 := by
  simp only [isLaplaceUniquenessSet_iff, IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici]

/-- Characterization of `IsLaplaceUniquenessSet` on the causal subspace `L1Pos`. -/
theorem isLaplaceUniquenessSet_iff_L1Pos {U : Set ℝ} :
    IsLaplaceUniquenessSet U ↔ U ⊆ Ici (0 : ℝ) ∧ ∀ f : L1Pos,
      (∀ u ∈ U, PaleyWiener.oneSidedLaplace (f : ℝ → ℂ) (u : ℂ) = 0) → f = 0 := by
  constructor
  · rintro ⟨hsub, huniq⟩
    exact ⟨hsub, fun f hf0 ↦ Subtype.ext ((eq_zero_iff_ae_eq_zero_Ioi_of_mem_l1Pos f.2).mpr
      (huniq (f : ℝ → ℂ) integrableOn_Ioi_of_mem_l1Pos hf0))⟩
  · rintro ⟨hsub, huniq⟩
    refine ⟨hsub, fun f hf hf0 ↦ ?_⟩
    have hL1 : toL1Pos hf = 0 := huniq (toL1Pos hf) fun u hu ↦ by
      rw [oneSidedLaplace_congr_ae_Ioi (toL1Pos_ae_eq_Ioi hf)]; exact hf0 u hu
    exact (toL1Pos_ae_eq_Ioi hf).symm.trans
      ((eq_zero_iff_ae_eq_zero_Ioi_of_mem_l1Pos (toL1Pos hf).2).mp (congrArg Subtype.val hL1))

/-- If $U$ is a Laplace uniqueness set and $\mathcal{L}f|_U = \mathcal{L}g|_U$, then $f = g$
a.e. on $(0, \infty)$. -/
theorem IsLaplaceUniquenessSet.eq_ae_Ioi_of_eqOn {U : Set ℝ} (hU : IsLaplaceUniquenessSet U)
    {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume)
    (hg : IntegrableOn g (Ioi (0 : ℝ)) volume)
    (heq : ∀ u ∈ U, PaleyWiener.oneSidedLaplace f (u : ℂ) =
      PaleyWiener.oneSidedLaplace g (u : ℂ)) :
    f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
  have hzero : f - g =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    hU.2 (f - g) (hf.sub hg) fun u hu ↦ by
      rw [oneSidedLaplace_sub_of_integrableOn hf hg
        (by simpa [Complex.mem_closedRightHalfPlane_iff] using hU.1 hu), heq u hu, sub_self]
  exact hzero.mono fun _ ht ↦ sub_eq_zero.mp ht

/-- If $U$ is a Laplace uniqueness set and $\mathcal{L}f|_U = \mathcal{L}g|_U$, then
$\mathcal{L}f = \mathcal{L}g$ on $\overline{\mathbb{H}}$. -/
theorem IsLaplaceUniquenessSet.eqOn_closedRightHalfPlane_of_eqOn {U : Set ℝ}
    (hU : IsLaplaceUniquenessSet U) {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume)
    (hg : IntegrableOn g (Ioi (0 : ℝ)) volume)
    (heq : ∀ u ∈ U, PaleyWiener.oneSidedLaplace f (u : ℂ) =
      PaleyWiener.oneSidedLaplace g (u : ℂ)) :
    EqOn (PaleyWiener.oneSidedLaplace f) (PaleyWiener.oneSidedLaplace g)
      Complex.closedRightHalfPlane := fun s _ ↦
  oneSidedLaplace_congr_ae_Ioi (hU.eq_ae_Ioi_of_eqOn hf hg heq) s

/-- Monotonicity of Laplace uniqueness sets under inclusion inside $[0, \infty)$. -/
lemma IsLaplaceUniquenessSet.mono {U V : Set ℝ} (hUV : U ⊆ V) (hV : V ⊆ Ici (0 : ℝ))
    (hU : IsLaplaceUniquenessSet U) : IsLaplaceUniquenessSet V :=
  ⟨hV, fun f hf hf0 ↦ hU.2 f hf fun u hu ↦ hf0 u (hUV hu)⟩

/-- Positive dilation invariance of Laplace uniqueness sets (`(fun u ↦ c * u) '' U`). -/
theorem IsLaplaceUniquenessSet.image_mul_pos {U : Set ℝ} (hU : IsLaplaceUniquenessSet U)
    {c : ℝ} (hc : 0 < c) : IsLaplaceUniquenessSet ((fun u ↦ c * u) '' U) := by
  refine ⟨by rintro _ ⟨u, hu, rfl⟩; exact mul_nonneg hc.le (hU.1 hu), fun f hf hf0 ↦ ?_⟩
  let g : ℝ → ℂ := fun t ↦ f (c⁻¹ * t)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_comp_mul_left_iff f (0 : ℝ) (inv_pos.mpr hc)).mpr
      (by simpa [mul_zero] using hf)
  have hg_ae : g =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    refine hU.2 g hg_int fun u hu ↦ ?_
    have hscaled := hf0 (c * u) ⟨u, hu, rfl⟩
    have hchange : PaleyWiener.oneSidedLaplace f ((c * u : ℝ) : ℂ) =
        (c : ℂ)⁻¹ * PaleyWiener.oneSidedLaplace g (u : ℂ) := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
      have hcomp := integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ Complex.exp (-(u : ℂ) * (t : ℂ)) * g t) (0 : ℝ) hc
      rw [mul_zero, Complex.real_smul, Complex.ofReal_inv] at hcomp; rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [g]; rw [inv_mul_cancel_left₀ hc.ne']; congr 2; push_cast; ring
    rw [hchange, mul_eq_zero,
      or_iff_right (inv_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'))] at hscaled; exact hscaled
  have hae := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc.ne').ae
    ((ae_restrict_iff' measurableSet_Ioi).mp hg_ae)
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with t ht ht0
  have ht' := ht (mul_pos hc (mem_Ioi.mp ht0))
  dsimp only [g, smul_eq_mul, Pi.zero_apply] at ht' ⊢
  rwa [inv_mul_cancel_left₀ hc.ne'] at ht'

/-- Positive dilation invariance of Laplace uniqueness sets (`c • U`). -/
theorem IsLaplaceUniquenessSet.smul_pos {U : Set ℝ} (hU : IsLaplaceUniquenessSet U)
    {c : ℝ} (hc : 0 < c) : IsLaplaceUniquenessSet (c • U) := by
  rw [show c • U = (fun u ↦ c * u) '' U by ext x; simp [Set.mem_smul_set]]
  exact hU.image_mul_pos hc

private lemma integral_exp_neg_mul_primitive_Ioi {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi (0 : ℝ)) volume) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), s * Real.exp (-(s * t)) * (∫ y in (0 : ℝ)..t, g y) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * g y := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then s * Real.exp (-(s * p.1)) * g p.2 else 0
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ s * Real.exp (-(s * p.1))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable.comp_snd).indicator
        (isOpen_lt continuous_snd continuous_fst).measurableSet).congr
      (.of_forall fun p ↦ by simp [K, indicator_apply])
  have hind_y : ∀ t : ℝ, (fun y : ℝ ↦ K (t, y)) =
      (Iio t).indicator (fun y ↦ s * Real.exp (-(s * t)) * g y) := fun t ↦ by
    ext y; simp [K, indicator_apply]
  have hint_y : ∀ t : ℝ, Integrable (fun y : ℝ ↦ K (t, y)) μ := fun t ↦ by
    rw [hind_y t, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio]
    exact (hg.mono_set inter_subset_right).const_mul (s * Real.exp (-(s * t)))
  have hK_int : Integrable K (μ.prod μ) := by
    refine (integrable_prod_iff hK_meas).mpr ⟨Eventually.of_forall hint_y, ?_⟩
    have hbound : Integrable (fun t : ℝ ↦ (∫ y in Ioi (0 : ℝ), |g y|) * (s * Real.exp (-(s * t))))
        μ := ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).const_mul
        (s * ∫ y in Ioi (0 : ℝ), |g y|)).congr
      (Eventually.of_forall fun t ↦ by simp only [neg_mul]; ring)
    refine hbound.mono' hK_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hle : ∫ y, ‖K (t, y)‖ ∂μ ≤ ∫ y in Ioi (0 : ℝ), (s * Real.exp (-(s * t))) * |g y| := by
      refine integral_mono_ae (hint_y t).norm (hg.norm.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      dsimp only [K]; split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (Real.exp_pos _)]
      · simp only [norm_zero]; positivity
    exact hle.trans_eq (by rw [integral_const_mul, mul_comm])
  have hlhs : ∫ t, (∫ y, K (t, y) ∂μ) ∂μ =
      ∫ t in Ioi (0 : ℝ), s * Real.exp (-(s * t)) * (∫ y in (0 : ℝ)..t, g y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hind_y t, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio t ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) t by ext y; simp [and_comm],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mem_Ioi.mp ht).le,
      intervalIntegral.integral_const_mul]
  have hrhs : ∫ y, (∫ t, K (t, y) ∂μ) ∂μ = ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * g y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hind_t : (fun t : ℝ ↦ K (t, y)) =
        (Ioi y).indicator (fun t ↦ s * Real.exp (-(s * t)) * g y) := by
      ext t; simp [K, indicator_apply]
    rw [hind_t, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (mem_Ioi.mp hy).le), integral_mul_const, integral_const_mul]
    have hexp := integral_exp_mul_Ioi (neg_neg_of_pos hs) y
    simp only [neg_mul] at hexp ⊢; rw [hexp]; have hs_ne : s ≠ 0 := hs.ne'; field_simp [hs_ne]
  rw [← hlhs, ← hrhs]; exact integral_integral_swap hK_int

private lemma ae_eq_zero_Ioi_of_real_laplace_nat_mul_add {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi (0 : ℝ)) volume) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg0 : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-((a * n + b) * t)) * g t = 0) :
    g =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  let G : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, g y
  let g' : ℝ → ℝ := (Ioi (0 : ℝ)).indicator g
  have hg'_int : Integrable g' volume := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hG_eq : ∀ t : ℝ, 0 ≤ t → G t = ∫ y in (0 : ℝ)..t, g' y := fun t ht ↦ by
    dsimp only [G]; rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
      simp [g', indicator_of_mem (mem_Ioi.mpr hy.1)]
  have hG_cont : ContinuousOn G (Ici (0 : ℝ)) :=
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hg'_int.intervalIntegrable)
      0).continuousOn.congr fun t ht ↦ hG_eq t (mem_Ici.mp ht)
  let M : ℝ := ∫ y in Ioi (0 : ℝ), |g y|
  have hG_bdd : ∀ t : ℝ, 0 ≤ t → |G t| ≤ M := fun t ht ↦ by
    dsimp only [G, M]; rw [intervalIntegral.integral_of_le ht]
    exact abs_integral_le_integral_abs.trans (setIntegral_mono_set hg.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ hy ↦ hy.1))
  have hG_lap : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-((a * n + b) * t)) * G t = 0 := fun n ↦ by
    let s : ℝ := a * n + b; have hs : 0 < s := by positivity
    have hprim := integral_exp_neg_mul_primitive_Ioi hg hs
    rw [show ∫ t in Ioi (0 : ℝ), s * Real.exp (-(s * t)) * G t =
      s * ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * G t from by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      show ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * g y = 0 from hg0 n] at hprim
    exact (mul_eq_zero.mp hprim).resolve_left hs.ne'
  let H : ℝ → ℝ := fun u ↦ G (u / a)
  have hH_cont : ContinuousOn H (Ioi (0 : ℝ)) :=
    hG_cont.comp (continuous_id.div_const a).continuousOn
      (fun u hu ↦ mem_Ici.mpr (div_nonneg (mem_Ioi.mp hu).le ha.le))
  have hH_int : IntegrableOn (fun u ↦ Real.exp (-((b / a) * u)) * H u) (Ioi (0 : ℝ)) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (div_pos hb ha)) 0).const_mul M).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hH_cont.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M, neg_mul]
    exact mul_le_mul_of_nonneg_left (hG_bdd (u / a) (div_nonneg (mem_Ioi.mp hu).le ha.le))
      (Real.exp_pos _).le
  have hH_lap : ∀ n : ℕ, ∫ u in Ioi (0 : ℝ), Real.exp (-((b / a + n) * u)) * H u = 0 := fun n ↦ by
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-((b / a + n) * u)) * H u) (0 : ℝ) ha
    rw [mul_zero, smul_eq_mul] at hcomp
    have hleft : ∫ t in Ioi (0 : ℝ), Real.exp (-((b / a + n) * (a * t))) * H (a * t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-((a * n + b) * t)) * G t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp only [H, show (b / a + n) * (a * t) = (a * n + b) * t by field_simp [ha.ne']; ring,
          mul_div_cancel_left₀ t ha.ne']
    rw [hleft, hG_lap n] at hcomp
    exact (mul_eq_zero.mp hcomp.symm).resolve_left (inv_ne_zero ha.ne')
  have hG_zero : ∀ t ∈ Ioi (0 : ℝ), G t = 0 := fun t ht ↦ by
    simpa [H, mul_div_cancel_left₀ t ha.ne'] using
      eq_zero_of_laplace_eq_zero_of_continuousOn_nat hH_cont hH_int hH_lap (a * t) (mul_pos ha ht)
  filter_upwards [ae_restrict_of_ae (_root_.LocallyIntegrable.ae_hasDerivAt_integral
    hg'_int.locallyIntegrable), ae_restrict_mem measurableSet_Ioi] with t ht ht0
  have hev : (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, g' y) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (mem_Ioi.mp ht0)] with x hx
    rw [← hG_eq x (le_of_lt hx)]; exact hG_zero x hx
  have hg'0 : g' t = 0 := (ht 0).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  simpa [g', indicator_of_mem ht0] using hg'0

/-- **Lerch's Uniqueness Theorem**: for $a > 0$ and $b \ge 0$, $\{a n + b \mid n \in \mathbb{N}\}$
is a Laplace uniqueness set. -/
theorem isLaplaceUniquenessSet_nat_mul_add {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IsLaplaceUniquenessSet (Set.range fun n : ℕ ↦ a * (n : ℝ) + b) := by
  refine ⟨by rintro _ ⟨n, rfl⟩; exact mem_Ici.mpr (by positivity), fun f hf hf0 ↦ ?_⟩
  let b₀ : ℝ := if b = 0 then a else b
  have hb₀ : 0 < b₀ := by
    dsimp only [b₀]; split_ifs with h; exacts [ha, lt_of_le_of_ne hb (Ne.symm h)]
  have hmem : ∀ n : ℕ, a * (n : ℝ) + b₀ ∈ Set.range fun k : ℕ ↦ a * (k : ℝ) + b := fun n ↦ by
    dsimp only [b₀]; split_ifs; exacts [⟨n + 1, by push_cast; linarith⟩, ⟨n, rfl⟩]
  have hlap_cast : ∀ n : ℕ,
      (PaleyWiener.oneSidedLaplace f ((a * (n : ℝ) + b₀ : ℝ) : ℂ)).re =
        ∫ t in Ioi (0 : ℝ), Real.exp (-((a * (n : ℝ) + b₀) * t)) * RCLike.re (f t) ∧
      (PaleyWiener.oneSidedLaplace f ((a * (n : ℝ) + b₀ : ℝ) : ℂ)).im =
        ∫ t in Ioi (0 : ℝ), Real.exp (-((a * (n : ℝ) + b₀) * t)) * RCLike.im (f t) := fun n ↦ by
    have hs : ((a * (n : ℝ) + b₀ : ℝ) : ℂ) ∈ Complex.closedRightHalfPlane := by
      simpa [Complex.mem_closedRightHalfPlane_iff] using (by positivity : (0 : ℝ) ≤ a * n + b₀)
    have hi := integrableOn_exp_neg_mul_Ioi_of_mem_closedRightHalfPlane hf hs
    rw [PaleyWiener.oneSidedLaplace_def, ← RCLike.re_eq_complex_re, ← integral_re hi,
      ← RCLike.im_eq_complex_im, ← integral_im hi]
    constructor <;> refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    · have hc : (-((a * (n : ℝ) + b₀ : ℝ) : ℂ) * (t : ℂ)) =
          ((-((a * (n : ℝ) + b₀) * t) : ℝ) : ℂ) := by push_cast; ring
      rw [RCLike.re_eq_complex_re, hc, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
    · have hc : (-((a * (n : ℝ) + b₀ : ℝ) : ℂ) * (t : ℂ)) =
          ((-((a * (n : ℝ) + b₀) * t) : ℝ) : ℂ) := by push_cast; ring
      rw [RCLike.im_eq_complex_im, hc, ← Complex.ofReal_exp, Complex.im_ofReal_mul]
  have hre := ae_eq_zero_Ioi_of_real_laplace_nat_mul_add hf.re ha hb₀ fun n ↦ by
    rw [← (hlap_cast n).1, hf0 _ (hmem n), Complex.zero_re]
  have him := ae_eq_zero_Ioi_of_real_laplace_nat_mul_add hf.im ha hb₀ fun n ↦ by
    rw [← (hlap_cast n).2, hf0 _ (hmem n), Complex.zero_im]
  filter_upwards [hre, him] with t hrt hit; exact Complex.ext hrt hit

/-- **Classical Uniqueness Theorem for the Laplace Transform**: $(0, \infty)$ is a Laplace
uniqueness set. -/
theorem isLaplaceUniquenessSet_Ioi_zero : IsLaplaceUniquenessSet (Ioi (0 : ℝ)) :=
  (isLaplaceUniquenessSet_nat_mul_add one_pos zero_le_one).mono
    (by rintro _ ⟨n, rfl⟩; exact mem_Ioi.mpr (by positivity)) Ioi_subset_Ici_self

/-- $[0, \infty)$ is a Laplace uniqueness set. -/
theorem isLaplaceUniquenessSet_Ici_zero : IsLaplaceUniquenessSet (Ici (0 : ℝ)) :=
  isLaplaceUniquenessSet_Ioi_zero.mono Ioi_subset_Ici_self Subset.rfl

/-- Negative witness for `IsLaplaceUniquenessSet`: the empty set is not a Laplace uniqueness
set. -/
theorem not_isLaplaceUniquenessSet_empty : ¬ IsLaplaceUniquenessSet (∅ : Set ℝ) := by
  intro h; let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_Ioi 0).ofReal.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
  have h0 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 0 :=
    integral_eq_zero_of_ae ((h.2 f hf_int (fun _ hx ↦ False.elim hx)).mono fun _ ht ↦ by
      simpa only [f, Pi.zero_apply, Complex.ofReal_re, Complex.zero_re]
        using congrArg Complex.re ht)
  linarith [integral_exp_neg_Ioi_zero]

/-- Negative witness for `IsLaplaceUniquenessSet`: $\{-1\}$ is not a Laplace uniqueness set. -/
theorem not_isLaplaceUniquenessSet_singleton_neg_one : ¬ IsLaplaceUniquenessSet {(-1 : ℝ)} :=
  fun h ↦ by have hmem : (-1 : ℝ) ∈ Ici (0 : ℝ) := h.1 rfl; norm_num at hmem

end LaplaceUniquenessSets

end Papers.arxiv_2308_05722
