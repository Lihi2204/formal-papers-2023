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

public import Papers.arxiv_2308_05722.GaborBargmann
public import Papers.arxiv_2308_05722.LaplaceBlaschke

/-!
# Gabor Phase Retrieval in $L^2(\mathbb{R}_+)$ and $\mathcal{H}^2(\mathbb{R})$ (`arxiv-2308.05722`)

Formalizes the causal Gabor--Laplace correspondence, Laplace uniqueness reduction, Erratum 3
counterexample and sharp repairs, perturbed-lattice Gabor uniqueness, and Hardy-space
$\mathcal{H}^2(\mathbb{R})$ transfer from Section 1.3 (`thm:main_laplace`, `cor:perturb`) and
Section 3 (`lma:GBLrelation`, `thm:general_laplace`, Hardy-space transfer) of Lukas Liehr,
*Arithmetic progressions and holomorphic phase retrieval*
(`main.tex`):

1. **Causal $L^2(\mathbb{R}_+)$, Laplace reduction, and Erratum 3**: closed subspace `L2Pos`,
   compact-interval subspaces `L2Icc c` with strict inclusions
   $L^2[0, c] \subsetneq L^2(\mathbb{R}_+) \subsetneq L^2(\mathbb{R})$ ($c > 0$), causal
   factorization of `gaborTransform` via `PaleyWiener.oneSidedLaplace`, general Laplace uniqueness
   reduction, repeated-sequence counterexample ($u_j = 1$), repaired Blaschke-divergent and
   bounded-away-from-zero forms, unrestricted set and injective-sequence repairs via
   accumulation-point dichotomy at `0`, and perturbed-lattice uniqueness in $L^2(\mathbb{R}_+)$
   with Euclidean uniform discreteness.
2. **Hardy space $\mathcal{H}^2(\mathbb{R})$ transfer**: closed subspace `L2HardyPos` as the
   Fourier image of `L2Pos`, symplectic phase-retrieval transfer, general Laplace transfer, and
   perturbed-lattice uniqueness in $\mathcal{H}^2(\mathbb{R})$.

## Main declarations

- Causal $L^2(\mathbb{R}_+)$, Laplace Reduction & Repairs (`Papers.arxiv_2308_05722`): `L2Pos`,
  `l2Pos_def`, `mem_l2Pos_iff`, `isClosed_l2Pos`, `toL2Pos`, `toL2Pos_def`, `toL2Pos_ae_eq_Ioi`,
  `instNontrivialL2Pos`, `not_mem_l2Pos_liehrGaussianLp`, `L2Icc`, `l2Icc_def`, `mem_l2Icc_iff`,
  `l2Icc_le_l2Pos`, `nontrivial_l2Icc`, `not_mem_l2Icc_liehrGaussianLp`, `l2Icc_ssubset_l2Pos`,
  `l2Pos_ssubset_univ`, `causalGaborIntegrand`, `causalGaborIntegrand_def`,
  `causalGaborIntegrand_apply`, `integrable_causalGaborIntegrand`,
  `gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace`,
  `gaborTransform_neg_freq_eq_bargmann_and_laplace`,
  `isGaborPhaseRetrievalSet_l2Pos_of_isLaplaceUniquenessSet`,
  `exists_counterexample_gabor_laplace_repeated`,
  `isGaborPhaseRetrievalSet_l2Pos_of_not_summable_div_one_add_sq`,
  `isGaborPhaseRetrievalSet_l2Pos_of_not_summable_inv_of_le`,
  `isGaborPhaseRetrievalSet_l2Pos_of_not_summable_inv_on_set`,
  `isGaborPhaseRetrievalSet_l2Pos_of_injOn_not_summable_inv`,
  `isGaborPhaseRetrievalSet_l2Pos_perturbed`, `isUniformlyDiscrete_int_prod_perturbed`,
  `isUniformlyDiscrete_euclideanFin2_int_prod_perturbed`.
- Hardy Space $\mathcal{H}^2(\mathbb{R})$ (`Papers.arxiv_2308_05722`): `L2HardyPos`,
  `l2HardyPos_def`, `mem_l2HardyPos_iff`, `fourierTransform_mem_l2HardyPos_iff`,
  `isClosed_l2HardyPos`, `instNontrivialL2HardyPos`, `not_mem_l2HardyPos_liehrGaussianLp`,
  `isGaborPhaseRetrievalSet_l2HardyPos_sympSwap_iff`,
  `isGaborPhaseRetrievalSet_l2HardyPos_of_isLaplaceUniquenessSet`,
  `isGaborPhaseRetrievalSet_l2HardyPos_perturbed`.

## Source correspondence

From `main.tex`:
- Section 1.3 (`main.tex:146-148`): `L2Pos`, `L2Icc`, `l2Icc_ssubset_l2Pos`, `l2Pos_ssubset_univ`.
- Theorem `\ref{thm:main_laplace}` (`main.tex:150-156`, proof `main.tex:488`):
  `exists_counterexample_gabor_laplace_repeated`,
  `isGaborPhaseRetrievalSet_l2Pos_of_not_summable_div_one_add_sq`,
  `isGaborPhaseRetrievalSet_l2Pos_of_not_summable_inv_of_le`,
  `isGaborPhaseRetrievalSet_l2Pos_of_not_summable_inv_on_set`,
  `isGaborPhaseRetrievalSet_l2Pos_of_injOn_not_summable_inv`.
- Corollary `\ref{cor:perturb}` (`main.tex:160-162`): `isGaborPhaseRetrievalSet_l2Pos_perturbed`,
  `isUniformlyDiscrete_int_prod_perturbed`,
  `isUniformlyDiscrete_euclideanFin2_int_prod_perturbed`.
- Hardy space remark (`main.tex:166`): `L2HardyPos`,
  `isGaborPhaseRetrievalSet_l2HardyPos_sympSwap_iff`,
  `isGaborPhaseRetrievalSet_l2HardyPos_of_isLaplaceUniquenessSet`,
  `isGaborPhaseRetrievalSet_l2HardyPos_perturbed`.
- Lemma `\ref{lma:GBLrelation}` causal Laplace identity (`main.tex:445-450`):
  `gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace`,
  `gaborTransform_neg_freq_eq_bargmann_and_laplace`.
- Theorem `\ref{thm:general_laplace}` (`main.tex:461-463`, proof `main.tex:464-486`):
  `isGaborPhaseRetrievalSet_l2Pos_of_isLaplaceUniquenessSet`.

## Formalization Notes

- **Note 3 (`thm:main_laplace`, `main.tex:150-156`)**: The source theorem inherits the
  non-injectivity flaw of `cor:laplace_polya` (`u_j = 1` gives `U = {1}` with `∑ 1/u_j = ∞`,
  refuted by `exists_counterexample_gabor_laplace_repeated` for every `Λ`). Once `u` is
  injective on nonzero terms (or `U` is treated as a set), `thm:main_laplace` holds both via
  Laplace uniqueness (`isGaborPhaseRetrievalSet_l2Pos_of_not_summable_div_one_add_sq` and
  `isGaborPhaseRetrievalSet_l2Pos_of_not_summable_inv_of_le`) and unconditionally via the
  accumulation-point dichotomy at `0` (`isGaborPhaseRetrievalSet_l2Pos_of_not_summable_inv_on_set`
  and `isGaborPhaseRetrievalSet_l2Pos_of_injOn_not_summable_inv`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05722

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate FourierTransform InnerProductSpace Pointwise

/-! ### 1. Causal Subspace $L^2(\mathbb{R}_+)$, Laplace Reduction, and Perturbed Lattices -/

section CausalL2AndLaplace

/-- The closed linear subspace $L^2(\mathbb{R}_+) \subseteq L^2(\mathbb{R})$ of square-integrable
functions vanishing almost everywhere on $(-\infty, 0)$. -/
def L2Pos : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {f : Lp ℂ 2 volume | ∀ᵐ t : ℝ, t < 0 → f t = 0}
  zero_mem' := (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).mono fun _ ht _ ↦ ht
  add_mem' {f g} hf hg := by
    have hf' : ∀ᵐ t : ℝ, t < 0 → f t = 0 := hf
    have hg' : ∀ᵐ t : ℝ, t < 0 → g t = 0 := hg
    filter_upwards [Lp.coeFn_add f g, hf', hg'] with t hadd hf0 hg0 ht
    rw [hadd, Pi.add_apply, hf0 ht, hg0 ht, add_zero]
  smul_mem' c {f} hf := by
    have hf' : ∀ᵐ t : ℝ, t < 0 → f t = 0 := hf
    filter_upwards [Lp.coeFn_smul c f, hf'] with t hsmul hf0 ht
    rw [hsmul, Pi.smul_apply, hf0 ht, smul_zero]

/-- Definitional equation for `L2Pos`. -/
lemma l2Pos_def :
    (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      {f : Lp ℂ 2 volume | ∀ᵐ t : ℝ, t < 0 → f t = 0} := rfl

/-- Membership characterization for `L2Pos`. -/
@[simp, grind =]
lemma mem_l2Pos_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ L2Pos ↔ ∀ᵐ t : ℝ, t < 0 → f t = 0 := Iff.rfl

private def negHalfIndicatorLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  ((Lp.memLp f).indicator measurableSet_Iio.nullMeasurableSet).toLp
    ((Iio (0 : ℝ)).indicator (f : ℝ → ℂ))

private lemma coeFn_negHalfIndicatorLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(negHalfIndicatorLp f) : ℝ → ℂ) =ᵐ[volume] (Iio (0 : ℝ)).indicator (f : ℝ → ℂ) :=
  ((Lp.memLp f).indicator measurableSet_Iio.nullMeasurableSet).coeFn_toLp

/-- `L2Pos` is closed in `Lp ℂ 2 volume`. -/
theorem isClosed_l2Pos : IsClosed (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  let P : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    LinearMap.mkContinuous
      { toFun := negHalfIndicatorLp
        map_add' := fun f g ↦ Lp.ext (by
          filter_upwards [coeFn_negHalfIndicatorLp (f + g),
            Lp.coeFn_add (negHalfIndicatorLp f) (negHalfIndicatorLp g),
            coeFn_negHalfIndicatorLp f, coeFn_negHalfIndicatorLp g,
            Lp.coeFn_add f g] with t h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]
          by_cases ht : t ∈ Iio (0 : ℝ)
          · simp only [indicator_of_mem ht, h5, Pi.add_apply]
          · simp only [indicator_of_notMem ht, add_zero])
        map_smul' := fun c f ↦ Lp.ext (by
          filter_upwards [coeFn_negHalfIndicatorLp (c • f),
            Lp.coeFn_smul c (negHalfIndicatorLp f), coeFn_negHalfIndicatorLp f,
            Lp.coeFn_smul c f] with t h1 h2 h3 h4
          dsimp only [RingHom.id_apply]
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
          by_cases ht : t ∈ Iio (0 : ℝ)
          · simp only [indicator_of_mem ht, h4, Pi.smul_apply, smul_eq_mul]
          · simp only [indicator_of_notMem ht, mul_zero]) }
      1 fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_negHalfIndicatorLp f)]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
          (eLpNorm_mono ((Lp.aestronglyMeasurable f).indicator measurableSet_Iio)
            fun _ ↦ norm_indicator_le_norm_self _ _)
  have heq : (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ))) = P ⁻¹' {0} := by
    ext f; rw [mem_preimage, mem_singleton_iff, SetLike.mem_coe, mem_l2Pos_iff, Lp.ext_iff]
    constructor
    · intro hf
      filter_upwards [coeFn_negHalfIndicatorLp f,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hf] with t h1 h2 ht
      dsimp only [P, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h1, h2, Pi.zero_apply]
      by_cases hmem : t ∈ Iio (0 : ℝ)
      · rw [indicator_of_mem hmem]; exact ht (mem_Iio.mp hmem)
      · rw [indicator_of_notMem hmem]
    · intro h0
      filter_upwards [coeFn_negHalfIndicatorLp f,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), h0] with t h1 h2 h3 hneg
      dsimp only [P, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at h3
      rw [h1, h2, Pi.zero_apply, indicator_of_mem (mem_Iio.mpr hneg)] at h3; exact h3
  rw [heq]; exact isClosed_singleton.preimage P.continuous

/-- Embeds any `f` in `L²((0, ∞))` into `L2Pos` by zero extension. -/
def toL2Pos {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) : L2Pos :=
  ⟨((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hf).toLp
      ((Ioi (0 : ℝ)).indicator f), by
    rw [mem_l2Pos_iff]
    filter_upwards [((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
      hf).coeFn_toLp] with t ht hneg
    rw [ht, indicator_of_notMem (notMem_Ioi.mpr hneg.le)]⟩

/-- Explicit formula for the underlying `Lp` element of `toL2Pos hf`. -/
lemma toL2Pos_def {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (toL2Pos hf : Lp ℂ 2 (volume : Measure ℝ)) =
      ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hf).toLp
        ((Ioi (0 : ℝ)).indicator f) := rfl

/-- Almost-everywhere agreement on `(0, ∞)` between `(toL2Pos hf : ℝ → ℂ)` and `f`. -/
lemma toL2Pos_ae_eq_Ioi {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ((toL2Pos hf : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
  filter_upwards [((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
    hf).coeFn_toLp.restrict (s := Ioi (0 : ℝ)), ae_restrict_mem measurableSet_Ioi] with t ht hmem
  rw [toL2Pos_def, ht, indicator_of_mem hmem]

private lemma memLp_indicator_Icc_of_bound {a b : ℝ} {ψ : ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Icc a b)))
    {M : ℝ} (hψ_bd : ∀ t ∈ Icc a b, ‖ψ t‖ ≤ M) :
    MemLp ((Icc a b).indicator ψ) 2 (volume : Measure ℝ) := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  exact MemLp.of_bound hψ_meas M
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hψ_bd t ht)

private lemma ae_memLp_indicator_Icc_ne_zero {a b : ℝ} (hab : a < b) {ψ : ℝ → ℂ}
    (hψ_mem : MemLp ((Icc a b).indicator ψ) 2 (volume : Measure ℝ))
    (hψ_ne : ∀ t ∈ Ioo a b, ψ t ≠ 0) :
    hψ_mem.toLp ((Icc a b).indicator ψ) ≠ 0 := by
  intro h0
  have hcoe : (⇑(hψ_mem.toLp ((Icc a b).indicator ψ)) : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [h0]; exact Lp.coeFn_zero ℂ 2 volume
  have hae : ∀ᵐ t ∂volume.restrict (Ioo a b), False := by
    filter_upwards [(hψ_mem.coeFn_toLp.symm.trans hcoe).restrict (s := Ioo a b),
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [indicator_of_mem (Ioo_subset_Icc_self hmem)] at ht; exact hψ_ne t hmem ht
  have hne : NeZero (volume.restrict (Ioo a b)) :=
    ⟨by rw [ne_eq, Measure.restrict_eq_zero]
        exact (isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith, by linarith⟩).ne'⟩
  exact hae.exists.choose_spec

/-- `L2Pos` is nontrivial (witness: $\mathbf{1}_{[0, 1]}$). -/
instance instNontrivialL2Pos : Nontrivial L2Pos := by
  have hmem : MemLp ((Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) :=
    memLp_indicator_Icc_of_bound aestronglyMeasurable_const (M := 1) fun _ _ ↦ by simp
  refine ⟨⟨⟨hmem.toLp _, ?_⟩, 0, fun hzero ↦ ?_⟩⟩
  · rw [mem_l2Pos_iff]
    filter_upwards [hmem.coeFn_toLp] with t ht hneg
    rw [ht, indicator_of_notMem (fun hm : t ∈ Icc (0 : ℝ) 1 ↦ not_le.mpr hneg hm.1)]
  · exact ae_memLp_indicator_Icc_ne_zero zero_lt_one hmem (fun _ _ ↦ one_ne_zero)
      (congrArg Subtype.val hzero)

/-- Negative witness for `L2Pos`: `liehrGaussianLp ∉ L2Pos`. -/
theorem not_mem_l2Pos_liehrGaussianLp : liehrGaussianLp ∉ L2Pos := by
  intro hmem
  have hae : ∀ᵐ t ∂volume.restrict (Iio (0 : ℝ)), liehrGaussian t = 0 :=
    (ae_restrict_iff' measurableSet_Iio).mpr (by
      filter_upwards [coeFn_liehrGaussianLp, mem_l2Pos_iff.mp hmem] with t hcoe ht hneg
      exact hcoe ▸ ht hneg)
  have hne : NeZero (volume.restrict (Iio (0 : ℝ))) :=
    ⟨by rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Iio]; simp⟩
  obtain ⟨t, ht⟩ := hae.exists; exact liehrGaussian_ne_zero t ht

/-- Compact-interval subspace $L^2[0, c] \subseteq L^2(\mathbb{R})$ of square-integrable
functions vanishing almost everywhere outside $[0, c]$. -/
def L2Icc (c : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {f : Lp ℂ 2 volume | ∀ᵐ t : ℝ, t ∉ Icc 0 c → f t = 0}
  zero_mem' := (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).mono fun _ ht _ ↦ ht
  add_mem' {f g} hf hg := by
    have hf' : ∀ᵐ t : ℝ, t ∉ Icc 0 c → f t = 0 := hf
    have hg' : ∀ᵐ t : ℝ, t ∉ Icc 0 c → g t = 0 := hg
    filter_upwards [Lp.coeFn_add f g, hf', hg'] with t hadd hf0 hg0 ht
    rw [hadd, Pi.add_apply, hf0 ht, hg0 ht, add_zero]
  smul_mem' a {f} hf := by
    have hf' : ∀ᵐ t : ℝ, t ∉ Icc 0 c → f t = 0 := hf
    filter_upwards [Lp.coeFn_smul a f, hf'] with t hsmul hf0 ht
    rw [hsmul, Pi.smul_apply, hf0 ht, smul_zero]

/-- Definitional equation for `L2Icc`. -/
lemma l2Icc_def (c : ℝ) :
    (L2Icc c : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      {f : Lp ℂ 2 volume | ∀ᵐ t : ℝ, t ∉ Icc 0 c → f t = 0} := rfl

/-- Membership characterization for `L2Icc`. -/
@[simp, grind =]
lemma mem_l2Icc_iff {c : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ L2Icc c ↔ ∀ᵐ t : ℝ, t ∉ Icc 0 c → f t = 0 := Iff.rfl

/-- Every `L2Icc c` is contained in `L2Pos`. -/
lemma l2Icc_le_l2Pos (c : ℝ) : L2Icc c ≤ L2Pos := by
  intro f hf; rw [mem_l2Pos_iff]
  filter_upwards [mem_l2Icc_iff.mp hf] with t ht hneg; exact ht fun hm ↦ not_le.mpr hneg hm.1

/-- `L2Icc c` is nontrivial for every `c > 0` (witness: $\mathbf{1}_{[0, c]}$). -/
theorem nontrivial_l2Icc {c : ℝ} (hc : 0 < c) : Nontrivial (L2Icc c) := by
  have hmem : MemLp ((Icc (0 : ℝ) c).indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) :=
    memLp_indicator_Icc_of_bound aestronglyMeasurable_const (M := 1) fun _ _ ↦ by simp
  refine ⟨⟨⟨hmem.toLp _, ?_⟩, 0, fun hzero ↦ ?_⟩⟩
  · rw [mem_l2Icc_iff]
    filter_upwards [hmem.coeFn_toLp] with t ht hnot
    rw [ht, indicator_of_notMem hnot]
  · exact ae_memLp_indicator_Icc_ne_zero hc hmem (fun _ _ ↦ one_ne_zero)
      (congrArg Subtype.val hzero)

/-- Negative witness for `L2Icc`: `liehrGaussianLp ∉ L2Icc c` for every `c : ℝ`. -/
theorem not_mem_l2Icc_liehrGaussianLp (c : ℝ) : liehrGaussianLp ∉ L2Icc c :=
  fun hmem ↦ not_mem_l2Pos_liehrGaussianLp (l2Icc_le_l2Pos c hmem)

/-- Strict inclusion $L^2[0, c] \subsetneq L^2(\mathbb{R}_+)$ for every $c > 0$. -/
theorem l2Icc_ssubset_l2Pos {c : ℝ} (hc : 0 < c) :
    (L2Icc c : Set (Lp ℂ 2 (volume : Measure ℝ))) ⊂
      (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  refine ⟨l2Icc_le_l2Pos c, fun hsub ↦ ?_⟩
  have hmem : MemLp ((Icc c (c + 1)).indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) :=
    memLp_indicator_Icc_of_bound aestronglyMeasurable_const (M := 1) fun _ _ ↦ by simp
  let f : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp ((Icc c (c + 1)).indicator (fun _ ↦ (1 : ℂ)))
  have hf_pos : f ∈ L2Pos := by
    rw [mem_l2Pos_iff]
    filter_upwards [hmem.coeFn_toLp] with t ht hneg
    rw [ht, indicator_of_notMem (fun hm : t ∈ Icc c (c + 1) ↦ by linarith [hm.1])]
  have hf_icc_ae :
      ∀ᵐ t ∂volume.restrict (Ioo c (c + 1)), t ∉ Icc 0 c → (f : ℝ → ℂ) t = 0 :=
    ae_restrict_of_ae (mem_l2Icc_iff.mp (hsub hf_pos))
  have hae : ∀ᵐ t ∂volume.restrict (Ioo c (c + 1)), (1 : ℂ) = 0 := by
    filter_upwards [hf_icc_ae, hmem.coeFn_toLp.restrict (s := Ioo c (c + 1)),
      ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 hmem_oo
    have h0 := ht1 (fun hm : t ∈ Icc (0 : ℝ) c ↦ not_lt.mpr hm.2 hmem_oo.1)
    change (f : ℝ → ℂ) t = _ at ht2
    rwa [ht2, indicator_of_mem (Ioo_subset_Icc_self hmem_oo)] at h0
  have hne : NeZero (volume.restrict (Ioo c (c + 1))) :=
    ⟨by rw [ne_eq, Measure.restrict_eq_zero]
        exact (isOpen_Ioo.measure_pos volume ⟨c + 1 / 2, by linarith, by linarith⟩).ne'⟩
  exact one_ne_zero hae.exists.choose_spec

/-- Strict inclusion $L^2(\mathbb{R}_+) \subsetneq L^2(\mathbb{R})$. -/
theorem l2Pos_ssubset_univ :
    (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ))) ⊂
      (Set.univ : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  ⟨subset_univ _, fun hsub ↦ not_mem_l2Pos_liehrGaussianLp (hsub trivial)⟩

/-- Causal Laplace integrand $t \mapsto f(t) \varphi(t) e^{-2\pi i \omega t}$ associated with
$f \in L^2(\mathbb{R})$ and $\omega \in \mathbb{R}$. -/
def causalGaborIntegrand (f : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) (t : ℝ) : ℂ :=
  (f : ℝ → ℂ) t * liehrGaussian t * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))

/-- Definitional equation for `causalGaborIntegrand`. -/
lemma causalGaborIntegrand_def (f : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) :
    causalGaborIntegrand f ω = fun t : ℝ ↦
      (f : ℝ → ℂ) t * liehrGaussian t *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := rfl

/-- Pointwise evaluation formula for `causalGaborIntegrand`. -/
@[simp, grind =]
lemma causalGaborIntegrand_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (ω t : ℝ) :
    causalGaborIntegrand f ω t =
      (f : ℝ → ℂ) t * liehrGaussian t *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := rfl

/-- `causalGaborIntegrand f ω` is integrable on `ℝ` for every `f ∈ L²(ℝ, ℂ)` and `ω : ℝ`. -/
theorem integrable_causalGaborIntegrand (f : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) :
    Integrable (causalGaborIntegrand f ω) (volume : Measure ℝ) := by
  have hprod : Integrable (fun t : ℝ ↦ (f : ℝ → ℂ) t * liehrGaussian t) (volume : Measure ℝ) :=
    (Lp.memLp f).integrable_mul memLp_two_liehrGaussian
  refine hprod.norm.mono'
    (hprod.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (.of_forall fun t ↦ ?_)
  rw [causalGaborIntegrand_apply, norm_mul,
    show -2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ) =
      ((-(2 * Real.pi * ω * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- `causalGaborIntegrand f ω` is integrable on `(0, ∞)`. -/
lemma integrableOn_Ioi_causalGaborIntegrand (f : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) :
    IntegrableOn (causalGaborIntegrand f ω) (Ioi (0 : ℝ)) volume :=
  (integrable_causalGaborIntegrand f ω).integrableOn

/-- Gabor--Laplace relation for causal functions $f \in L^2(\mathbb{R}_+)$ and $(x, \omega) \in
\mathbb{R}^2$:
$\mathcal{G}f(x, \omega) = \varphi(x) \mathcal{L}(f \varphi e^{-2\pi i \omega \cdot})(-2\pi x)$. -/
theorem gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ L2Pos) (x ω : ℝ) :
    gaborTransform f x ω =
      liehrGaussian x *
        PaleyWiener.oneSidedLaplace (causalGaborIntegrand f ω) (-2 * Real.pi * (x : ℂ)) := by
  rw [gaborTransform_eq_integral, PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hae_ind : (fun t : ℝ ↦ (f : ℝ → ℂ) t * liehrGaussian (t - x) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ))) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (f : ℝ → ℂ) t * liehrGaussian (t - x) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ))) := by
    filter_upwards [mem_l2Pos_iff.mp hf, hne0] with t ht ht0
    by_cases hmem : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hmem]
    · rw [mem_Ioi, not_lt] at hmem
      rw [indicator_of_notMem (notMem_Ioi.mpr hmem), ht (lt_of_le_of_ne hmem ht0), zero_mul,
        zero_mul]
  rw [integral_congr_ae hae_ind, integral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [causalGaborIntegrand_apply, liehrGaussian_apply, liehrGaussian_apply, liehrGaussian_apply]
  have hexp1 : Complex.exp (-((Real.pi * (t - x) ^ 2 : ℝ) : ℂ)) =
      Complex.exp (-((Real.pi * x ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-((Real.pi * t ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-(-2 * (Real.pi : ℂ) * (x : ℂ)) * (t : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by congr 1; ring
  rw [hexp1, hexp2]; ring

/-- Combined Bargmann--Gabor--Laplace relation at $z = x + i\omega$ for $f \in L^2(\mathbb{R}_+)$.
-/
theorem gaborTransform_neg_freq_eq_bargmann_and_laplace
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ L2Pos) (z : ℂ) :
    gaborTransform f z.re (-z.im) =
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) * (bargmannTransform f : ℂ → ℂ) z ∧
      gaborTransform f z.re (-z.im) =
        liehrGaussian z.re *
          PaleyWiener.oneSidedLaplace (causalGaborIntegrand f (-z.im))
            (-2 * Real.pi * (z.re : ℂ)) :=
  ⟨gaborTransform_eq_exp_mul_bargmannTransform f z,
    gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace hf z.re (-z.im)⟩

/-- **General Laplace criterion for Gabor phase retrieval in $L^2(\mathbb{R}_+)$**: if
$U \subseteq [0, \infty)$ is a uniqueness set for the Laplace transform and
$\Lambda \subseteq \mathbb{R}$ is not contained in an arithmetic progression, then
$(-U) \times \Lambda$ is a Gabor phase retrieval uniqueness set in $L^2(\mathbb{R}_+)$. -/
theorem isGaborPhaseRetrievalSet_l2Pos_of_isLaplaceUniquenessSet {U Λ : Set ℝ}
    (hU : IsLaplaceUniquenessSet U) (hΛ : ¬ IsInArithProg Λ) :
    IsGaborPhaseRetrievalSet (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ))) ((-U) ×ˢ Λ) := by
  rw [isGaborPhaseRetrievalSet_iff]; intro f hf h hh hnorm
  have hhalf : ∀ p ∈ Iic (0 : ℝ) ×ˢ Λ,
      ‖gaborTransform f p.1 p.2‖ = ‖gaborTransform h p.1 p.2‖ := by
    rintro ⟨x, ω⟩ ⟨hx, hω⟩
    let F : ℝ → ℂ := causalGaborIntegrand f ω
    let H : ℝ → ℂ := causalGaborIntegrand h ω
    have hF_int : IntegrableOn F (Ioi (0 : ℝ)) volume := integrableOn_Ioi_causalGaborIntegrand f ω
    have hH_int : IntegrableOn H (Ioi (0 : ℝ)) volume := integrableOn_Ioi_causalGaborIntegrand h ω
    let CF : ℝ → ℂ := posConvolution F (fun t ↦ star (F t)) (ContinuousLinearMap.mul ℝ ℂ)
    let CH : ℝ → ℂ := posConvolution H (fun t ↦ star (H t)) (ContinuousLinearMap.mul ℝ ℂ)
    have hCF_int : IntegrableOn CF (Ioi (0 : ℝ)) volume :=
      (integrable_posConvolution_mul hF_int
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hF_int)).integrableOn
    have hCH_int : IntegrableOn CH (Ioi (0 : ℝ)) volume :=
      (integrable_posConvolution_mul hH_int
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hH_int)).integrableOn
    have hconv_eq : ∀ v ∈ (2 * Real.pi) • U,
        PaleyWiener.oneSidedLaplace CF (v : ℂ) = PaleyWiener.oneSidedLaplace CH (v : ℂ) := by
      rintro v ⟨u, hu, rfl⟩
      have hv_nn : 0 ≤ (2 * Real.pi) • u := mul_nonneg Real.two_pi_pos.le (mem_Ici.mp (hU.1 hu))
      have hgn := hnorm (-u, ω) ⟨Set.mem_neg.mpr (by simpa using hu), hω⟩
      dsimp only at hgn
      rw [gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace hf (-u) ω,
        gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace hh (-u) ω,
        norm_mul, norm_mul,
        mul_right_inj' (norm_ne_zero_iff.mpr (liehrGaussian_ne_zero (-u)))] at hgn
      have harg : -2 * Real.pi * ((-u : ℝ) : ℂ) = (((2 * Real.pi) • u : ℝ) : ℂ) := by
        simp only [smul_eq_mul]; push_cast; ring
      rw [harg] at hgn
      rw [← norm_oneSidedLaplace_sq_eq_oneSidedLaplace_posConvolution hF_int hv_nn,
        ← norm_oneSidedLaplace_sq_eq_oneSidedLaplace_posConvolution hH_int hv_nn, hgn]
    have hx_nonneg : 0 ≤ 2 * Real.pi * (-x) :=
      mul_nonneg Real.two_pi_pos.le (neg_nonneg.mpr (mem_Iic.mp hx))
    have hrhp : ((2 * Real.pi * (-x) : ℝ) : ℂ) ∈ Complex.closedRightHalfPlane := by
      rw [Complex.mem_closedRightHalfPlane_iff, Complex.ofReal_re]
      exact hx_nonneg
    have hEq_rhp := (hU.smul_pos Real.two_pi_pos).eqOn_closedRightHalfPlane_of_eqOn
      hCF_int hCH_int hconv_eq hrhp
    rw [← norm_oneSidedLaplace_sq_eq_oneSidedLaplace_posConvolution hF_int hx_nonneg,
      ← norm_oneSidedLaplace_sq_eq_oneSidedLaplace_posConvolution hH_int hx_nonneg] at hEq_rhp
    have hlap : ‖PaleyWiener.oneSidedLaplace F ((2 * Real.pi * (-x) : ℝ) : ℂ)‖ =
        ‖PaleyWiener.oneSidedLaplace H ((2 * Real.pi * (-x) : ℝ) : ℂ)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast hEq_rhp)
    rw [show ((2 * Real.pi * (-x) : ℝ) : ℂ) = -2 * Real.pi * (x : ℂ) by push_cast; ring] at hlap
    rw [gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace hf x ω,
      gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace hh x ω, norm_mul, norm_mul, hlap]
  have hacc : AccPt (0 : ℝ) (𝓟 (Iic (0 : ℝ))) := by
    rw [accPt_iff_nhds]; intro V hV; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨-(r / 2), ⟨hball ?_, by change -(r / 2) ≤ 0; linarith⟩, by linarith⟩
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (half_pos hr).le]; linarith
  exact (isGaborPhaseRetrievalSet_iff.mp
    (isGaborPhaseRetrievalSet_univ_prod_of_accPt ⟨0, hacc⟩ hΛ)) f trivial h trivial hhalf

private lemma oneSidedLaplace_causalExp_Icc {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (ω : ℝ)
    (hmem : MemLp ((Icc a b).indicator (fun t : ℝ ↦
      Complex.exp ((Real.pi : ℂ) * (t : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (t : ℂ)))) 2
      (volume : Measure ℝ)) :
    PaleyWiener.oneSidedLaplace
      (causalGaborIntegrand (hmem.toLp _) ω) (-2 * Real.pi * ((-1 : ℝ) : ℂ)) =
      ∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by
  let ψ : ℝ → ℂ := fun t ↦
    Complex.exp ((Real.pi : ℂ) * (t : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (t : ℂ))
  have hcancel : ∀ t : ℝ,
      Complex.exp (-(-2 * Real.pi * ((-1 : ℝ) : ℂ)) * (t : ℂ)) *
        (ψ t * liehrGaussian t * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := fun t ↦ by
    have hmul : Complex.exp (-(-2 * Real.pi * ((-1 : ℝ) : ℂ)) * (t : ℂ)) *
          (ψ t * liehrGaussian t * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) =
        (Complex.exp (-(-2 * Real.pi * ((-1 : ℝ) : ℂ)) * (t : ℂ)) *
          (Complex.exp ((Real.pi : ℂ) * (t : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (t : ℂ)) *
            Complex.exp (-((Real.pi * t ^ 2 : ℝ) : ℂ)))) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by
      dsimp only [ψ]; rw [liehrGaussian_apply]; ring
    rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : -(-2 * (Real.pi : ℂ) * ((-1 : ℝ) : ℂ)) * (t : ℂ) +
        (((Real.pi : ℂ) * (t : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (t : ℂ)) +
          -((Real.pi * t ^ 2 : ℝ) : ℂ)) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [PaleyWiener.oneSidedLaplace_def]
  have hcongr : (fun t : ℝ ↦ Complex.exp (-(-2 * Real.pi * ((-1 : ℝ) : ℂ)) * (t : ℂ)) *
        causalGaborIntegrand (hmem.toLp _) ω t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Icc a b).indicator
        (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) := by
    filter_upwards [hmem.coeFn_toLp.restrict (s := Ioi (0 : ℝ))] with t ht
    change (hmem.toLp ((Icc a b).indicator ψ) : ℝ → ℂ) t = _ at ht
    rw [causalGaborIntegrand_apply, ht]
    by_cases hm : t ∈ Icc a b
    · rw [indicator_of_mem hm, indicator_of_mem hm, hcancel t]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul, zero_mul, mul_zero]
  have hset : (Ioi (0 : ℝ) ∩ Icc a b : Set ℝ) =ᵐ[volume] Ioc a b := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton a),
      measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
    · rw [mem_singleton_iff]
      exact le_antisymm (not_lt.mp fun hlt ↦ hx.2 ⟨hlt, hx.1.2.2⟩) hx.1.2.1
    · exact hx.2 ⟨lt_of_le_of_lt ha0 hx.1.1, hx.1.1.le, hx.1.2⟩
  rw [integral_congr_ae hcongr, setIntegral_indicator measurableSet_Icc,
    setIntegral_congr_set hset, ← intervalIntegral.integral_of_le hab]

/-- **Counterexample for repeated positive sequences in $L^2(\mathbb{R}_+)$**:
the constant sequence $u_j = 1$ satisfies $0 < u_j$ and $\sum_{j=0}^\infty 1/u_j = \infty$, yet
$-\mathrm{range}(u) \times \Lambda = \{-1\} \times \Lambda$ fails to be a Gabor uniqueness set in
$L^2(\mathbb{R}_+)$ for *every* $\Lambda \subseteq \mathbb{R}$ (witnessed by
$f = \mathbf{1}_{[1,2]} e^{\pi t^2 + 2\pi t}$ and $h = \mathbf{1}_{[2,3]} e^{\pi t^2 + 2\pi t}$).
-/
theorem exists_counterexample_gabor_laplace_repeated (Λ : Set ℝ) :
    ∃ (u : ℕ → ℝ) (f h : L2Pos),
      (∀ j : ℕ, 0 < u j) ∧ ¬ Summable (fun j : ℕ ↦ 1 / u j) ∧
      ¬ Gabor.LpPhaseEquiv (f : Lp ℂ 2 (volume : Measure ℝ)) (h : Lp ℂ 2 (volume : Measure ℝ)) ∧
      (∀ p ∈ (-(Set.range u)) ×ˢ Λ,
        ‖gaborTransform (f : Lp ℂ 2 (volume : Measure ℝ)) p.1 p.2‖ =
          ‖gaborTransform (h : Lp ℂ 2 (volume : Measure ℝ)) p.1 p.2‖) ∧
      ¬ IsGaborPhaseRetrievalSet (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ)))
        ((-(Set.range u)) ×ˢ Λ) := by
  let u : ℕ → ℝ := fun _ ↦ 1
  let ψ : ℝ → ℂ := fun t ↦
    Complex.exp ((Real.pi : ℂ) * (t : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (t : ℂ))
  let M : ℝ := Real.exp (Real.pi * 3 ^ 2 + 2 * Real.pi * 3)
  have hψ_bd : ∀ a b : ℝ, 0 ≤ a → b ≤ 3 → ∀ t ∈ Icc a b, ‖ψ t‖ ≤ M := fun a b ha hb t ht ↦ by
    have ht0 : 0 ≤ t := ha.trans ht.1
    have ht3 : t ≤ 3 := ht.2.trans hb
    dsimp only [ψ, M]; rw [Complex.norm_exp, Real.exp_le_exp]
    rw [show (Real.pi : ℂ) * (t : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (t : ℂ) =
        ((Real.pi * t ^ 2 + 2 * Real.pi * t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    have hsq : t ^ 2 ≤ 3 ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  have hψ_cont : Continuous ψ := by fun_prop
  have hf_mem := memLp_indicator_Icc_of_bound hψ_cont.aestronglyMeasurable
    (hψ_bd 1 2 zero_le_one (by norm_num))
  have hh_mem := memLp_indicator_Icc_of_bound hψ_cont.aestronglyMeasurable
    (hψ_bd 2 3 (by norm_num) le_rfl)
  let f : L2Pos := ⟨hf_mem.toLp ((Icc (1 : ℝ) 2).indicator ψ), by
    rw [mem_l2Pos_iff]; filter_upwards [hf_mem.coeFn_toLp] with t ht hneg
    rw [ht, indicator_of_notMem (fun hm : t ∈ Icc (1 : ℝ) 2 ↦ by linarith [hm.1])]⟩
  let h : L2Pos := ⟨hh_mem.toLp ((Icc (2 : ℝ) 3).indicator ψ), by
    rw [mem_l2Pos_iff]; filter_upwards [hh_mem.coeFn_toLp] with t ht hneg
    rw [ht, indicator_of_notMem (fun hm : t ∈ Icc (2 : ℝ) 3 ↦ by linarith [hm.1])]⟩
  have hu_nsum : ¬ Summable (fun j : ℕ ↦ 1 / u j) := fun hsum ↦ by
    have hlim := hsum.tendsto_atTop_zero; simp only [u, div_one, tendsto_const_nhds_iff] at hlim
    exact one_ne_zero hlim
  have hnot_pe : ¬ Gabor.LpPhaseEquiv (f : Lp ℂ 2 (volume : Measure ℝ))
      (h : Lp ℂ 2 (volume : Measure ℝ)) := by
    rw [Gabor.lpPhaseEquiv_iff_ae_phaseEquiv]; rintro ⟨θ, hθ⟩
    have hae : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) 2), ψ t = 0 := by
      filter_upwards [hf_mem.coeFn_toLp.restrict (s := Ioo (1 : ℝ) 2),
        hh_mem.coeFn_toLp.restrict (s := Ioo (1 : ℝ) 2),
        hθ.restrict (s := Ioo (1 : ℝ) 2), ae_restrict_mem measurableSet_Ioo]
        with t hft hht hpe hmem
      change (f : ℝ → ℂ) t = _ at hft; change (h : ℝ → ℂ) t = _ at hht
      rw [hft, indicator_of_mem (Ioo_subset_Icc_self hmem)] at hpe
      rw [hht, indicator_of_notMem (fun hm : t ∈ Icc (2 : ℝ) 3 ↦ not_lt.mpr hm.1 hmem.2),
        mul_zero] at hpe
      exact hpe
    have hne : NeZero (volume.restrict (Ioo (1 : ℝ) 2)) :=
      ⟨by rw [ne_eq, Measure.restrict_eq_zero]
          exact (isOpen_Ioo.measure_pos volume ⟨3 / 2, by norm_num, by norm_num⟩).ne'⟩
    exact Complex.exp_ne_zero _ hae.exists.choose_spec
  have hnorm_eq : ∀ p ∈ (-(Set.range u)) ×ˢ Λ,
      ‖gaborTransform (f : Lp ℂ 2 (volume : Measure ℝ)) p.1 p.2‖ =
        ‖gaborTransform (h : Lp ℂ 2 (volume : Measure ℝ)) p.1 p.2‖ := by
    rintro ⟨x, ω⟩ ⟨hx, _⟩; rw [Set.mem_neg] at hx; obtain ⟨j, hj⟩ := hx
    have hx_eq : x = -1 := by have h1 : (1 : ℝ) = -x := hj; linarith
    rw [hx_eq, gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace f.2 (-1) ω,
      gaborTransform_eq_liehrGaussian_mul_oneSidedLaplace h.2 (-1) ω, norm_mul, norm_mul]
    congr 1
    have hLf := oneSidedLaplace_causalExp_Icc zero_le_one (by norm_num) ω hf_mem
    have hshift : ∫ t in (1 : ℝ)..2,
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((t : ℂ) + 1)) =
        ∫ t in (2 : ℝ)..3, Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by
      have hs := intervalIntegral.integral_comp_add_right
        (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) (1 : ℝ)
        (a := (1 : ℝ)) (b := (2 : ℝ))
      rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num] at hs
      refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hs
      congr 1; push_cast; ring
    have hLh : PaleyWiener.oneSidedLaplace (causalGaborIntegrand (h : Lp ℂ 2 volume) ω)
          (-2 * Real.pi * ((-1 : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ)) *
          ∫ t in (1 : ℝ)..2, Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by
      rw [oneSidedLaplace_causalExp_Icc zero_le_two (by norm_num) ω hh_mem, ← hshift,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [← Complex.exp_add]; congr 1; ring
    change ‖PaleyWiener.oneSidedLaplace (causalGaborIntegrand (f : Lp ℂ 2 volume) ω) _‖ =
      ‖PaleyWiener.oneSidedLaplace (causalGaborIntegrand (h : Lp ℂ 2 volume) ω) _‖
    rw [hLf, hLh, norm_mul,
      show -2 * Real.pi * Complex.I * (ω : ℂ) =
        ((-(2 * Real.pi * ω) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ⟨u, f, h, fun _ ↦ zero_lt_one, hu_nsum, hnot_pe, hnorm_eq, fun hPR ↦
    hnot_pe ((isGaborPhaseRetrievalSet_iff.mp hPR) f f.2 h h.2 hnorm_eq)⟩

/-- **Blaschke-divergent Gabor phase retrieval criterion in $L^2(\mathbb{R}_+)$**:
if `u : ι → [0, ∞)` is injective on `{j | u j ≠ 0}`,
$\sum_{j \in \iota} \frac{u_j}{1 + u_j^2} = \infty$, and $\Lambda \subseteq \mathbb{R}$ is not
contained in an arithmetic progression, then $(-\mathrm{range}(u)) \times \Lambda$ is a Gabor
uniqueness set in $L^2(\mathbb{R}_+)$. -/
theorem isGaborPhaseRetrievalSet_l2Pos_of_not_summable_div_one_add_sq {ι : Type*} {u : ι → ℝ}
    (hu_nn : ∀ j : ι, 0 ≤ u j) (hu_inj : Set.InjOn u {j : ι | u j ≠ 0})
    (hdiv : ¬ Summable (fun j : ι ↦ u j / (1 + u j ^ 2)))
    {Λ : Set ℝ} (hΛ : ¬ IsInArithProg Λ) :
    IsGaborPhaseRetrievalSet (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ)))
      ((-(Set.range u)) ×ˢ Λ) :=
  isGaborPhaseRetrievalSet_l2Pos_of_isLaplaceUniquenessSet
    (isLaplaceUniquenessSet_of_not_summable_div_one_add_sq hu_nn hu_inj hdiv) hΛ

/-- **Bounded-away-from-zero Gabor phase retrieval criterion in $L^2(\mathbb{R}_+)$**:
if `u : ι → [0, ∞)` is injective on `{j | u j ≠ 0}`, stays bounded away from `0` on nonzero
values (`∃ r₀ > 0, ∀ j, u j = 0 ∨ r₀ ≤ u j`), $\sum_{u_j \ne 0} 1/u_j = \infty$, and
$\Lambda \subseteq \mathbb{R}$ is not contained in an arithmetic progression, then
$(-\mathrm{range}(u)) \times \Lambda$ is a Gabor uniqueness set in $L^2(\mathbb{R}_+)$. -/
theorem isGaborPhaseRetrievalSet_l2Pos_of_not_summable_inv_of_le {ι : Type*} {u : ι → ℝ}
    (hu_nn : ∀ j : ι, 0 ≤ u j) (hu_inj : Set.InjOn u {j : ι | u j ≠ 0})
    {r₀ : ℝ} (hr₀ : 0 < r₀) (haway : ∀ j : ι, u j = 0 ∨ r₀ ≤ u j)
    (hdiv : ¬ Summable (fun j : ι ↦ if u j = 0 then 0 else 1 / u j))
    {Λ : Set ℝ} (hΛ : ¬ IsInArithProg Λ) :
    IsGaborPhaseRetrievalSet (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ)))
      ((-(Set.range u)) ×ˢ Λ) :=
  isGaborPhaseRetrievalSet_l2Pos_of_isLaplaceUniquenessSet
    (isLaplaceUniquenessSet_of_not_summable_inv_of_le hu_nn hu_inj hr₀ haway hdiv) hΛ

/-- **Reciprocal-divergence Gabor phase retrieval criterion on sets in $L^2(\mathbb{R}_+)$**:
for any subset $U \subseteq [0, \infty)$ with $\sum_{u \in U \setminus \{0\}} 1/u = \infty$ and
any $\Lambda \subseteq \mathbb{R}$ not contained in an arithmetic progression, $(-U) \times \Lambda$
is a Gabor uniqueness set in $L^2(\mathbb{R}_+)$ (either via Laplace uniqueness when $U \setminus
\{0\}$ is bounded away from $0$, or via accumulation at $0$ otherwise). -/
theorem isGaborPhaseRetrievalSet_l2Pos_of_not_summable_inv_on_set {U Λ : Set ℝ}
    (hU : U ⊆ Ici (0 : ℝ)) (hdiv : ¬ Summable (fun u : ↑(U \ {0}) ↦ 1 / (u : ℝ)))
    (hΛ : ¬ IsInArithProg Λ) :
    IsGaborPhaseRetrievalSet (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ))) ((-U) ×ˢ Λ) := by
  by_cases haway : ∃ r₀ > 0, ∀ u ∈ U, u = 0 ∨ r₀ ≤ u
  · obtain ⟨r₀, hr₀, hle⟩ := haway
    have hdiv' : ¬ Summable (fun u : U ↦ if (u : ℝ) = 0 then 0 else 1 / (u : ℝ)) := by
      intro hsum; apply hdiv
      let e : ↑(U \ {0}) ≃ {u : U // (u : ℝ) ≠ 0} :=
        { toFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, u.2.2⟩
          invFun := fun u ↦ ⟨u.1.1, u.1.2, u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have heq : (fun u : ↑(U \ {0}) ↦ 1 / (u : ℝ)) =
          (fun u : {u : U // (u : ℝ) ≠ 0} ↦
            if ((u.1 : U) : ℝ) = 0 then 0 else 1 / ((u.1 : U) : ℝ)) ∘ e := by
        ext u; simp [e]
      rw [heq]; exact e.summable_iff.mpr (hsum.subtype _)
    have hlap : IsLaplaceUniquenessSet U := by
      simpa [Subtype.range_coe] using isLaplaceUniquenessSet_of_not_summable_inv_of_le
        (u := (Subtype.val : U → ℝ)) (fun u ↦ mem_Ici.mp (hU u.2))
        Subtype.val_injective.injOn hr₀ (fun u ↦ hle u.1 u.2) hdiv'
    exact isGaborPhaseRetrievalSet_l2Pos_of_isLaplaceUniquenessSet hlap hΛ
  · push Not at haway
    have hacc : AccPt (0 : ℝ) (𝓟 (-U)) := by
      rw [accPt_iff_nhds]; intro V hV; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨u, hu, hu0, hur⟩ := haway r hr
      have hu_pos : 0 < u := lt_of_le_of_ne (mem_Ici.mp (hU hu)) (Ne.symm hu0)
      refine ⟨-u, ⟨hball ?_, Set.mem_neg.mpr (by simpa using hu)⟩, neg_ne_zero.mpr hu0⟩
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg hu_pos.le]; exact hur
    exact (isGaborPhaseRetrievalSet_univ_prod_of_accPt ⟨0, hacc⟩ hΛ).anti (subset_univ _)

/-- **Reciprocal-divergence Gabor phase retrieval criterion on injective sequences in
$L^2(\mathbb{R}_+)$**: if `u : ι → [0, ∞)` is injective on `{j | u j ≠ 0}`,
$\sum_{u_j \ne 0} 1/u_j = \infty$, and $\Lambda \subseteq \mathbb{R}$ is not contained in an
arithmetic progression, then $(-\mathrm{range}(u)) \times \Lambda$ is a Gabor uniqueness set in
$L^2(\mathbb{R}_+)$. -/
theorem isGaborPhaseRetrievalSet_l2Pos_of_injOn_not_summable_inv {ι : Type*} {u : ι → ℝ}
    (hu_nn : ∀ j : ι, 0 ≤ u j) (hu_inj : Set.InjOn u {j : ι | u j ≠ 0})
    (hdiv : ¬ Summable (fun j : ι ↦ if u j = 0 then 0 else 1 / u j))
    {Λ : Set ℝ} (hΛ : ¬ IsInArithProg Λ) :
    IsGaborPhaseRetrievalSet (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ)))
      ((-(Set.range u)) ×ˢ Λ) := by
  refine isGaborPhaseRetrievalSet_l2Pos_of_not_summable_inv_on_set
    (by rintro _ ⟨j, rfl⟩; exact mem_Ici.mpr (hu_nn j)) (fun hsum ↦ hdiv ?_) hΛ
  let f : {j : ι // u j ≠ 0} → ↑(Set.range u \ {0}) := fun j ↦ ⟨u j.1, ⟨j.1, rfl⟩, j.2⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun j₁ j₂ h ↦ Subtype.ext (hu_inj j₁.2 j₂.2 (congrArg Subtype.val h)),
      fun ⟨_, ⟨j, rfl⟩, hx⟩ ↦ ⟨⟨j, hx⟩, rfl⟩⟩
  let e : {j : ι // u j ≠ 0} ≃ ↑(Set.range u \ {0}) := Equiv.ofBijective f hf_bij
  have hsub : Summable (fun j : {j : ι // u j ≠ 0} ↦ if u j.1 = 0 then 0 else 1 / u j.1) := by
    have hcomp : (fun j : {j : ι // u j ≠ 0} ↦ if u j.1 = 0 then 0 else 1 / u j.1) =
        (fun x : ↑(Set.range u \ {0}) ↦ 1 / (x : ℝ)) ∘ e := by ext j; simp [e, f, j.2]
    rw [hcomp]; exact e.summable_iff.mpr hsum
  have hind : (fun j : ι ↦ if u j = 0 then 0 else 1 / u j) =
      {j : ι | u j ≠ 0}.indicator (fun j : ι ↦ if u j = 0 then 0 else 1 / u j) := by
    ext j; by_cases hj : u j = 0 <;> simp [hj]
  rw [hind]; exact (summable_subtype_iff_indicator (s := {j : ι | u j ≠ 0})).mp hsub

/-- **Perturbed-lattice Gabor phase retrieval in $L^2(\mathbb{R}_+)$**: for any $\alpha, \beta > 0$
and any nonvanishing zero-tending perturbation $p : \mathbb{Z} \to \mathbb{R}$ ($p_n \ne 0$,
$\lim_{|n|\to\infty} p_n = 0$), $\alpha\mathbb{Z} \times \beta\tilde{\mathbb{Z}}$ (with
$\tilde{\mathbb{Z}} = \{n + p_n : n \in \mathbb{Z}\}$) is a Gabor phase retrieval uniqueness set in
$L^2(\mathbb{R}_+)$. -/
theorem isGaborPhaseRetrievalSet_l2Pos_perturbed {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p : ℤ → ℝ} (hp_ne : ∀ n : ℤ, p n ≠ 0) (hp_tend : Tendsto p cofinite (𝓝 0)) :
    IsGaborPhaseRetrievalSet (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ)))
      ((α • Set.range (Int.cast : ℤ → ℝ)) ×ˢ (β • perturbedArithProg 1 0 p)) := by
  let U : Set ℝ := Set.range fun n : ℕ ↦ α * (n : ℝ) + α
  have hU : IsLaplaceUniquenessSet U := isLaplaceUniquenessSet_nat_mul_add hα hα.le
  have hΛ : ¬ IsInArithProg (β • perturbedArithProg 1 0 p) := by
    rw [isInArithProg_smul_iff hβ.ne']
    exact not_isInArithProg_perturbedArithProg one_ne_zero hp_ne hp_tend
  have hsub : (-U) ×ˢ (β • perturbedArithProg 1 0 p) ⊆
      (α • Set.range (Int.cast : ℤ → ℝ)) ×ˢ (β • perturbedArithProg 1 0 p) := by
    refine prod_mono (fun x hx ↦ ?_) Subset.rfl
    obtain ⟨n, hn⟩ := Set.mem_neg.mp hx
    dsimp only at hn
    have hx_eq : x = -(α * (n : ℝ) + α) := by linarith
    refine ⟨((-((n : ℤ) + 1) : ℤ) : ℝ), ⟨-((n : ℤ) + 1), rfl⟩, ?_⟩
    dsimp only [smul_eq_mul]; rw [hx_eq]; push_cast; ring
  exact (isGaborPhaseRetrievalSet_l2Pos_of_isLaplaceUniquenessSet hU hΛ).mono hsub

/-- Uniform discreteness in `ℝ × ℝ` of the perturbed lattice
`(α • ℤ) ×ˢ (β • {n + p n | n : ℤ})` when `α ≠ 0`, `β ≠ 0`, and `p → 0` along `cofinite`. -/
theorem isUniformlyDiscrete_int_prod_perturbed {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {p : ℤ → ℝ} (hp_tend : Tendsto p cofinite (𝓝 0)) :
    Metric.IsUniformlyDiscrete
      ((α • Set.range (Int.cast : ℤ → ℝ)) ×ˢ (β • perturbedArithProg 1 0 p)) := by
  have hZ : Metric.IsUniformlyDiscrete (α • Set.range (Int.cast : ℤ → ℝ)) := by
    rw [Metric.isUniformlyDiscrete_iff]; refine ⟨|α|, abs_pos.mpr hα, ?_⟩
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩ _ ⟨_, ⟨n, rfl⟩, rfl⟩ hne
    dsimp only [smul_eq_mul] at hne ⊢
    have hmn : m ≠ n := fun h ↦ hne (by subst h; rfl)
    have h1 : (1 : ℝ) ≤ |(m - n : ℤ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg α) (by simpa using h1)
  have hZtilde_eq : β • perturbedArithProg 1 0 p = perturbedArithProg β 0 (fun n ↦ β * p n) := by
    ext x; simp only [mem_smul_set, smul_eq_mul, mem_perturbedArithProg_iff, one_mul, add_zero]
    exact ⟨fun ⟨_, ⟨n, hn⟩, hx⟩ ↦ ⟨n, by rw [← hx, hn]; ring⟩,
      fun ⟨n, hn⟩ ↦ ⟨(n : ℝ) + p n, ⟨n, rfl⟩, by rw [hn]; ring⟩⟩
  have hZtilde : Metric.IsUniformlyDiscrete (β • perturbedArithProg 1 0 p) := by
    rw [hZtilde_eq]
    exact isUniformlyDiscrete_perturbedArithProg hβ
      (by simpa only [mul_zero] using hp_tend.const_mul β)
  exact isUniformlyDiscrete_prod hZ hZtilde

/-- Uniform discreteness in `EuclideanSpace ℝ (Fin 2)` of the perturbed lattice
`{v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ α • ℤ ∧ v 1 ∈ β • {n + p n | n : ℤ}}` when `α ≠ 0`,
`β ≠ 0`, and `p → 0` along `cofinite`. -/
theorem isUniformlyDiscrete_euclideanFin2_int_prod_perturbed {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {p : ℤ → ℝ} (hp_tend : Tendsto p cofinite (𝓝 0)) :
    Metric.IsUniformlyDiscrete {v : EuclideanSpace ℝ (Fin 2) |
      v 0 ∈ α • Set.range (Int.cast : ℤ → ℝ) ∧ v 1 ∈ β • perturbedArithProg 1 0 p} := by
  obtain ⟨δ, hδ, hsep⟩ := Metric.isUniformlyDiscrete_iff.mp
    (isUniformlyDiscrete_int_prod_perturbed hα hβ hp_tend)
  refine Metric.isUniformlyDiscrete_iff.mpr ⟨δ, hδ, fun u hu v hv huv ↦ ?_⟩
  have hne : (u 0, u 1) ≠ (v 0, v 1) := fun heq ↦ huv (by
    ext i; fin_cases i <;> [exact congrArg Prod.fst heq; exact congrArg Prod.snd heq])
  have hprod := hsep (u 0, u 1) hu (v 0, v 1) hv hne
  rw [Prod.dist_eq, le_max_iff] at hprod
  rw [dist_eq_norm]
  rcases hprod with h0 | h1
  · exact h0.trans (by rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (u - v) 0)
  · exact h1.trans (by rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (u - v) 1)

end CausalL2AndLaplace

/-! ### 2. Hardy Space $\mathcal{H}^2(\mathbb{R})$ and Symplectic Transfer -/

section HardySpaceTransfer

/-- The Hardy space $\mathcal{H}^2(\mathbb{R}) = \mathfrak{F}(L^2(\mathbb{R}_+))$ as a closed
subspace of $L^2(\mathbb{R}, \mathbb{C})$. -/
def L2HardyPos : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  L2Pos.map (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).toLinearMap

/-- Definitional equation for `L2HardyPos`. -/
lemma l2HardyPos_def :
    L2HardyPos = L2Pos.map (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).toLinearMap := rfl

/-- Membership characterization for `L2HardyPos`. -/
@[simp, grind =]
lemma mem_l2HardyPos_iff {g : Lp ℂ 2 (volume : Measure ℝ)} :
    g ∈ L2HardyPos ↔ ∃ f ∈ L2Pos, MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ f = g := Iff.rfl

/-- `MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ f ∈ L2HardyPos ↔ f ∈ L2Pos`. -/
lemma fourierTransform_mem_l2HardyPos_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ f ∈ L2HardyPos ↔ f ∈ L2Pos := by
  rw [mem_l2HardyPos_iff]
  exact ⟨fun ⟨_, hf', heq⟩ ↦ (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).injective heq ▸ hf',
    fun hf ↦ ⟨f, hf, rfl⟩⟩

/-- `L2HardyPos` is closed in `Lp ℂ 2 volume`. -/
theorem isClosed_l2HardyPos : IsClosed (L2HardyPos : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  have heq : (L2HardyPos : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm ⁻¹'
        (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
    ext g; simp only [SetLike.mem_coe, mem_preimage, mem_l2HardyPos_iff]
    exact ⟨fun ⟨f, hf, hfg⟩ ↦ by simpa [← hfg] using hf,
      fun hg ↦ ⟨(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm g, hg,
        (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply g⟩⟩
  rw [heq]
  exact isClosed_l2Pos.preimage (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous

/-- `L2HardyPos` is nontrivial. -/
instance instNontrivialL2HardyPos : Nontrivial L2HardyPos := by
  obtain ⟨f, g, hne⟩ := (inferInstance : Nontrivial L2Pos).exists_pair_ne
  refine ⟨⟨⟨MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ f.1,
      fourierTransform_mem_l2HardyPos_iff.mpr f.2⟩,
    ⟨MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ g.1,
      fourierTransform_mem_l2HardyPos_iff.mpr g.2⟩, fun h ↦ ?_⟩⟩
  exact hne (Subtype.ext ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).injective
    (congrArg Subtype.val h)))

/-- Negative witness for `L2HardyPos`: `liehrGaussianLp ∉ L2HardyPos`. -/
theorem not_mem_l2HardyPos_liehrGaussianLp : liehrGaussianLp ∉ L2HardyPos := by
  intro hmem; rw [← fourierTransform_liehrGaussianLp, fourierTransform_mem_l2HardyPos_iff] at hmem
  exact not_mem_l2Pos_liehrGaussianLp hmem

/-- Symplectic Fourier transfer of Gabor uniqueness sets between `L2Pos` and `L2HardyPos`. -/
theorem isGaborPhaseRetrievalSet_l2HardyPos_sympSwap_iff (U : Set (ℝ × ℝ)) :
    IsGaborPhaseRetrievalSet (L2HardyPos : Set (Lp ℂ 2 (volume : Measure ℝ)))
        ((fun p : ℝ × ℝ ↦ (p.2, -p.1)) '' U) ↔
      IsGaborPhaseRetrievalSet (L2Pos : Set (Lp ℂ 2 (volume : Measure ℝ))) U := by
  rw [isGaborPhaseRetrievalSet_iff, isGaborPhaseRetrievalSet_iff]
  constructor
  · intro hH f hf h hh hnorm
    refine (Gabor.lpPhaseEquiv_fourierTransform_iff f h).mp ?_
    refine hH (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ f)
      (fourierTransform_mem_l2HardyPos_iff.mpr hf)
      (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ h)
      (fourierTransform_mem_l2HardyPos_iff.mpr hh) ?_
    rintro _ ⟨⟨x, ω⟩, hp, rfl⟩
    rw [norm_gaborTransform_fourierTransform, norm_gaborTransform_fourierTransform]
    exact hnorm (x, ω) hp
  · intro hP g₁ hg₁ g₂ hg₂ hnorm
    obtain ⟨f₁, hf₁, rfl⟩ := mem_l2HardyPos_iff.mp hg₁
    obtain ⟨f₂, hf₂, rfl⟩ := mem_l2HardyPos_iff.mp hg₂
    refine (Gabor.lpPhaseEquiv_fourierTransform_iff f₁ f₂).mpr (hP f₁ hf₁ f₂ hf₂ ?_)
    rintro ⟨x, ω⟩ hp
    have hgn := hnorm (ω, -x) ⟨(x, ω), hp, rfl⟩
    dsimp only at hgn
    rwa [norm_gaborTransform_fourierTransform, norm_gaborTransform_fourierTransform] at hgn

/-- **General Laplace criterion for Gabor phase retrieval in $\mathcal{H}^2(\mathbb{R})$**: if
$U \subseteq [0, \infty)$ is a Laplace uniqueness set and $\Lambda \subseteq \mathbb{R}$ is not
contained in an arithmetic progression, then $\Lambda \times U$ is a Gabor phase retrieval
uniqueness set in $\mathcal{H}^2(\mathbb{R})$. -/
theorem isGaborPhaseRetrievalSet_l2HardyPos_of_isLaplaceUniquenessSet {U Λ : Set ℝ}
    (hU : IsLaplaceUniquenessSet U) (hΛ : ¬ IsInArithProg Λ) :
    IsGaborPhaseRetrievalSet (L2HardyPos : Set (Lp ℂ 2 (volume : Measure ℝ))) (Λ ×ˢ U) := by
  have heq : (fun p : ℝ × ℝ ↦ (p.2, -p.1)) '' ((-U) ×ˢ Λ) = Λ ×ˢ U := by
    ext ⟨ω, u⟩; simp only [mem_image, mem_prod, Set.mem_neg, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, hxy⟩
      have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
      dsimp only at h1 h2; refine ⟨h1 ▸ hy, ?_⟩
      rwa [show -x = u by linarith] at hx
    · rintro ⟨hω, hu⟩; exact ⟨-u, ω, ⟨by simpa using hu, hω⟩, by simp⟩
  rw [← heq, isGaborPhaseRetrievalSet_l2HardyPos_sympSwap_iff]
  exact isGaborPhaseRetrievalSet_l2Pos_of_isLaplaceUniquenessSet hU hΛ

/-- **Perturbed-lattice Gabor phase retrieval in $\mathcal{H}^2(\mathbb{R})$**: for
$\alpha, \beta > 0$ and a nonvanishing zero-tending perturbation $p : \mathbb{Z} \to \mathbb{R}$,
$\beta\tilde{\mathbb{Z}} \times \alpha\mathbb{Z}$ is a Gabor phase retrieval uniqueness set in
$\mathcal{H}^2(\mathbb{R})$. -/
theorem isGaborPhaseRetrievalSet_l2HardyPos_perturbed {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p : ℤ → ℝ} (hp_ne : ∀ n : ℤ, p n ≠ 0) (hp_tend : Tendsto p cofinite (𝓝 0)) :
    IsGaborPhaseRetrievalSet (L2HardyPos : Set (Lp ℂ 2 (volume : Measure ℝ)))
      ((β • perturbedArithProg 1 0 p) ×ˢ (α • Set.range (Int.cast : ℤ → ℝ))) := by
  have heq : (fun q : ℝ × ℝ ↦ (q.2, -q.1)) ''
      ((α • Set.range (Int.cast : ℤ → ℝ)) ×ˢ (β • perturbedArithProg 1 0 p)) =
      (β • perturbedArithProg 1 0 p) ×ˢ (α • Set.range (Int.cast : ℤ → ℝ)) := by
    ext ⟨ω, x⟩
    simp only [mem_image, mem_prod, mem_smul_set, smul_eq_mul, mem_range, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨⟨_, ⟨k, rfl⟩, rfl⟩, hv⟩, huv⟩
      have h1 := congrArg Prod.fst huv; have h2 := congrArg Prod.snd huv
      dsimp only at h1 h2
      refine ⟨h1 ▸ hv, ((-k : ℤ) : ℝ), ⟨-k, rfl⟩, ?_⟩
      rw [← h2]; push_cast; ring
    · rintro ⟨hω, _, ⟨k, rfl⟩, rfl⟩
      refine ⟨α * ((-k : ℤ) : ℝ), ω, ⟨⟨((-k : ℤ) : ℝ), ⟨-k, rfl⟩, rfl⟩, hω⟩, ?_⟩
      exact Prod.ext rfl (by dsimp only; push_cast; ring)
  rw [← heq, isGaborPhaseRetrievalSet_l2HardyPos_sympSwap_iff]
  exact isGaborPhaseRetrievalSet_l2Pos_perturbed hα hβ hp_ne hp_tend

end HardySpaceTransfer

end Papers.arxiv_2308_05722
