module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10083.GeneralRepresentation

import Mathlib.Probability.Kernel.RadonNikodym
import Papers.arxiv_2305_10083.AbsolutelyContinuous
import TauCeti.Probability.DeFinetti
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const

/-!
# Singular / Absolutely-Continuous Regime Separation and Directing Lebesgue Decomposition

This module formalizes the singular / absolutely-continuous regime separation theorem, the
strictly-sub-unit-support remark (Remark 3.15), and the directing-measure Lebesgue decomposition in
Section 3.3 (`Singular case`), together with their proofs in Section 4, of Sariev and Savov
(`arXiv:2305.10083v4`) for exchangeable measure-valued Pólya urn sequences (MVPS) on standard
Borel spaces:

1. **Universal singular / absolutely-continuous regime separation**: for any exchangeable
   $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$, there exists a measurable
   set $S \subseteq \mathbb{X}$ separating $R$ into a purely $\nu$-singular regime on $S$
   ($R_x = R_x^\perp$ and $R_x^\perp(S^{\mathrm{c}}) = 0$ for $\nu$-a.e. $x \in S$) and a purely
   $\nu$-absolutely-continuous regime on $S^{\mathrm{c}}$ ($R_x = R_x^{\mathrm{a}}$ and
   $R_x^{\mathrm{a}}(S) = 0$ for $\nu$-a.e. $x \in S^{\mathrm{c}}$).
2. **Strict sub-unit base measure of replacement supports (Remark 3.15)**: whenever an exchangeable
   MVPS is not i.i.d., for $\nu$-almost every $x \in \mathbb{X}$ there exists a measurable support
   $S_x \in \mathcal{X}$ with $\tilde{R}_x(S_x) = 1$ (and $R_x(S_x^{\mathrm{c}}) = 0$) such that
   $\nu(S_x) < 1$.
3. **Directing random measure Lebesgue decomposition**: for any directing random probability measure
   $\tilde{P}$ of an exchangeable MVPS and any separating set $S$, almost surely
   $\tilde{P}^\perp = \tilde{P}|_S$ and $\tilde{P}^{\mathrm{a}} = \tilde{P}|_{S^{\mathrm{c}}}$, and
   when $R$ is balanced with total mass $m > 0$, $\tilde{P}$ has the split stick-breaking law driven
   by $\mathrm{sethuramanSampleLaw}((\theta / m) \cdot \nu)$.

The hybrid singular / absolutely-continuous example, balance and base diffuseness under
$\nu$-singularity, and the purely atomic singular dichotomy of Section 3.3 are formalized in
`Papers.arxiv_2305_10083.SingularAtoms`.

## Main declarations

- `IsMVPS.exists_measurableSet_singular_absolutelyContinuous_decomposition`,
  `IsMVPS.exists_measurableSet_mutuallySingular_absolutelyContinuous_of_exchangeable`:
  universal measurable separation of the singular and absolutely-continuous replacement regimes.
- `IsMVPS.ae_exists_measurableSet_normalizeKernel_eq_one_and_measure_lt_one_of_not_iIndepFun`:
  strict sub-unit base measure of replacement supports for non-i.i.d. exchangeable MVPSs
  (Remark 3.15).
- `Papers.arxiv_2305_10083.IsMVPS.ae_directing_singularPart_and_rnDeriv_of_decomposition`,
  `IsMVPS.hasLaw_directing_smul_singular_rnDeriv_stickBreaking_of_decomposition`,
  `IsMVPS.hasLaw_directing_singular_rnDeriv_stickBreaking_of_unit_mass`:
  almost-sure Lebesgue decomposition and split stick-breaking law for the directing random measure.

## Source correspondence

- Section 3.3, Theorem 3.14 (lines 364–369) and Remark 3.15
  (lines 371–373) in `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `IsMVPS.exists_measurableSet_singular_absolutelyContinuous_decomposition`,
  `IsMVPS.exists_measurableSet_mutuallySingular_absolutelyContinuous_of_exchangeable`,
  `IsMVPS.ae_exists_measurableSet_normalizeKernel_eq_one_and_measure_lt_one_of_not_iIndepFun`,
  `IsMVPS.ae_directing_singularPart_and_rnDeriv_of_decomposition`,
  `IsMVPS.hasLaw_directing_smul_singular_rnDeriv_stickBreaking_of_decomposition`,
  `IsMVPS.hasLaw_directing_singular_rnDeriv_stickBreaking_of_unit_mass`.

## Formalization Notes

1. **Theorem 3.9 and Section 3.3 split stick-breaking law (`arXiv:2305.10083v4`)**: Carrying the
   normalization $m^{-1}$ (from $R_x(\mathbb{X}) = m > 0$ for $\nu$-a.e. $x$) gives the normalized
   split stick-breaking directing law
   (`IsMVPS.hasLaw_directing_smul_singular_rnDeriv_stickBreaking_of_decomposition`), specializing to
   the unit-mass formula when $m = 1$
   (`IsMVPS.hasLaw_directing_singular_rnDeriv_stickBreaking_of_unit_mass`), while
   `exists_mvps_directing_law_ne_unnormalized_singular_stickBreaking` in
   `Papers.arxiv_2305_10083.SingularAtoms` certifies at $m = 2$ that the $R_{Z_j}(\mathbb{X})$
   normalization is essential when $m \ne 1$.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_10083

/-! ### 1. Universal Singular / Absolutely-Continuous Regime Separation -/

section RegimeSeparation

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

private lemma singularPart_smul_ennreal (μ ν : Measure 𝕏) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ≥0∞} (hc_top : c ≠ ∞) :
    (c • μ).singularPart ν = c • μ.singularPart ν := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by simp [smul_apply, smul_eq_mul, ENNReal.mul_lt_top hc_top.lt_top (measure_lt_top μ _)]⟩
  have hsmul_wd : c • ν.withDensity (μ.rnDeriv ν) = ν.withDensity (fun y ↦ c * μ.rnDeriv ν y) := by
    ext B hB
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hB, withDensity_apply _ hB,
      lintegral_const_mul c (μ.measurable_rnDeriv ν)]
  have hadd : c • μ = c • μ.singularPart ν + ν.withDensity (fun y ↦ c * μ.rnDeriv ν y) := by
    rw [← hsmul_wd, ← smul_add, Measure.singularPart_add_rnDeriv]
  exact (Measure.eq_singularPart (measurable_const.mul (μ.measurable_rnDeriv ν))
    ((μ.mutuallySingular_singularPart ν).smul c) hadd).symm

private lemma withDensity_rnDeriv_smul_ennreal (μ ν : Measure 𝕏) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ≥0∞} (hc_top : c ≠ ∞) :
    ν.withDensity ((c • μ).rnDeriv ν) = c • ν.withDensity (μ.rnDeriv ν) := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by simp [smul_apply, smul_eq_mul, ENNReal.mul_lt_top hc_top.lt_top (measure_lt_top μ _)]⟩
  have hsmul_wd : c • ν.withDensity (μ.rnDeriv ν) = ν.withDensity (fun y ↦ c * μ.rnDeriv ν y) := by
    ext B hB
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hB, withDensity_apply _ hB,
      lintegral_const_mul c (μ.measurable_rnDeriv ν)]
  have hadd : c • μ = c • μ.singularPart ν + ν.withDensity (fun y ↦ c * μ.rnDeriv ν y) := by
    rw [← hsmul_wd, ← smul_add, Measure.singularPart_add_rnDeriv]
  rw [hsmul_wd]
  exact (Measure.eq_withDensity_rnDeriv (measurable_const.mul (μ.measurable_rnDeriv ν))
    ((μ.mutuallySingular_singularPart ν).smul c) hadd).symm

private lemma lintegral_singularPart_slice_rnDeriv_eq_zero [CountablyGenerated 𝕏]
    {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    {K : Kernel 𝕏 𝕏} [IsMarkovKernel K] (hsymm : ν ⊗ₘ K = (ν ⊗ₘ K).map Prod.swap) (x : 𝕏) :
    ∫⁻ y, Kernel.singularPart K (Kernel.const 𝕏 ν) y
        (Kernel.mutuallySingularSetSlice K (Kernel.const 𝕏 ν) x) ∂
      (Kernel.withDensity (Kernel.const 𝕏 ν) (Kernel.rnDeriv K (Kernel.const 𝕏 ν)) x) = 0 := by
  let η : Kernel 𝕏 𝕏 := Kernel.const 𝕏 ν
  let Sx : Set 𝕏 := Kernel.mutuallySingularSetSlice K η x
  have hSx_m : MeasurableSet Sx := Kernel.measurableSet_mutuallySingularSetSlice K η x
  have hνSx : ν Sx = 0 := by
    simpa [η] using Kernel.measure_mutuallySingularSetSlice K η x
  have hK_eq_sing : ∀ y : 𝕏, K y Sx = Kernel.singularPart K η y Sx := fun y ↦ by
    have hadd := congrArg (fun κ : Kernel 𝕏 𝕏 ↦ κ y Sx) (Kernel.rnDeriv_add_singularPart K η)
    simp only [add_apply] at hadd
    have hac0 : Kernel.withDensity η (Kernel.rnDeriv K η) y Sx = 0 := by
      rw [Kernel.withDensity_apply' η (Kernel.measurable_rnDeriv K η) y Sx]
      simp only [η, Kernel.const_apply]
      exact setLIntegral_measure_zero Sx _ hνSx
    rw [hac0, zero_add] at hadd
    exact hadd.symm
  have hr_m : Measurable (Kernel.rnDeriv K η x) := Kernel.measurable_rnDeriv_right K η x
  have hwd_eq : Kernel.withDensity η (Kernel.rnDeriv K η) x =
      ν.withDensity (Kernel.rnDeriv K η x) := by
    rw [Kernel.withDensity_apply η (Kernel.measurable_rnDeriv K η) x, Kernel.const_apply]
  change ∫⁻ y, Kernel.singularPart K η y Sx ∂(Kernel.withDensity η (Kernel.rnDeriv K η) x) = 0
  rw [hwd_eq]
  simp_rw [← hK_eq_sing]
  rw [lintegral_withDensity_eq_lintegral_mul _ hr_m (K.measurable_coe hSx_m)]
  let g : 𝕏 × 𝕏 → ℝ≥0∞ := fun p ↦ Kernel.rnDeriv K η x p.1 * Sx.indicator (fun _ ↦ 1) p.2
  have hg : Measurable g :=
    (hr_m.comp measurable_fst).mul ((measurable_const.indicator hSx_m).comp measurable_snd)
  have hlhs : ∫⁻ p, g p ∂(ν ⊗ₘ K) = ∫⁻ y, Kernel.rnDeriv K η x y * K y Sx ∂ν := by
    rw [Measure.lintegral_compProd hg]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [g]
    rw [lintegral_const_mul _ (measurable_const.indicator hSx_m),
      lintegral_indicator hSx_m, setLIntegral_one]
  have hrhs : ∫⁻ p, g p.swap ∂(ν ⊗ₘ K) = 0 := by
    change ∫⁻ p, (g ∘ Prod.swap) p ∂(ν ⊗ₘ K) = 0
    rw [Measure.lintegral_compProd (hg.comp measurable_swap)]
    have hae0 : ∀ᵐ z ∂ν, ∫⁻ y, (g ∘ Prod.swap) (z, y) ∂(K z) = 0 := by
      filter_upwards [ae_iff.mpr (show ν {z | ¬ z ∉ Sx} = 0 by simpa using hνSx)] with z hz
      simp [Function.comp_apply, g, Prod.swap, hz]
    exact (lintegral_congr_ae hae0).trans lintegral_zero
  dsimp only [Pi.mul_apply]
  rw [← hlhs, hsymm, lintegral_map hg measurable_swap, hrhs]

private lemma exists_measurableSet_markov_singular_ac_decomposition [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {K : Kernel 𝕏 𝕏}
    [IsMarkovKernel K] (h : IsMVPS P X θ ν K) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ S : Set 𝕏, MeasurableSet S ∧
      (∀ᵐ x ∂ν, (x ∈ S → K x = (K x).singularPart ν ∧ (K x).singularPart ν Sᶜ = 0) ∧
        (x ∈ Sᶜ → K x = ν.withDensity ((K x).rnDeriv ν) ∧
          (ν.withDensity ((K x).rnDeriv ν)) S = 0)) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  let η : Kernel 𝕏 𝕏 := Kernel.const 𝕏 ν
  let Ksing : Kernel 𝕏 𝕏 := Kernel.singularPart K η
  let Ka : Kernel 𝕏 𝕏 := Kernel.withDensity η (Kernel.rnDeriv K η)
  have hK_split : ∀ x : 𝕏, Ka x + Ksing x = K x := fun x ↦ by
    simpa using congrArg (fun κ : Kernel 𝕏 𝕏 ↦ κ x) (Kernel.rnDeriv_add_singularPart K η)
  have hKsing_eq : ∀ x : 𝕏, Ksing x = (K x).singularPart ν := fun x ↦ by
    simpa [Ksing, η] using Kernel.singularPart_eq_singularPart_measure (κ := K) (η := η) (a := x)
  have hKa_eq : ∀ x : 𝕏, Ka x = ν.withDensity ((K x).rnDeriv ν) := fun x ↦ by
    have hwd : Ka x = ν.withDensity (Kernel.rnDeriv K η x) := by
      rw [Kernel.withDensity_apply η (Kernel.measurable_rnDeriv K η) x, Kernel.const_apply]
    rw [hwd]
    have hrn := Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := η) (a := x)
    dsimp only [η] at hrn
    rw [Kernel.const_apply] at hrn
    exact withDensity_congr_ae hrn
  have hjoint := h.compProd_symm_of_exchangeable hexch
  have hiter := h.ae_iter_compProd_symm_of_exchangeable hexch
  obtain ⟨C₀, _, hνC₀, hC₀_fib⟩ := h.exists_ae_univ_kernel_eq_on_fiber_of_exchangeable hexch
  have hae_slice_one : ∀ᵐ x ∂ν,
      ∀ᵐ y ∂(Ksing x), Ksing y (Kernel.mutuallySingularSetSlice K η x) = 1 := by
    filter_upwards [hiter] with x hx_iter
    let Sx : Set 𝕏 := Kernel.mutuallySingularSetSlice K η x
    have hSx_m : MeasurableSet Sx := Kernel.measurableSet_mutuallySingularSetSlice K η x
    have hνSx : ν Sx = 0 := by simpa [η] using Kernel.measure_mutuallySingularSetSlice K η x
    have hK_eq_sing : ∀ y : 𝕏, K y Sx = Ksing y Sx := fun y ↦ by
      have hadd := congrArg (· Sx) (hK_split y)
      simp only [add_apply] at hadd
      have hac0 : Ka y Sx = 0 := by
        rw [hKa_eq y]
        exact withDensity_absolutelyContinuous ν _ hνSx
      rw [hac0, zero_add] at hadd
      exact hadd.symm
    have hswap : (K x ⊗ₘ K) (Set.univ ×ˢ Sx) = (K x ⊗ₘ K) (Sx ×ˢ Set.univ) := by
      conv_lhs => rw [hx_iter]
      rw [Measure.map_apply measurable_swap (MeasurableSet.univ.prod hSx_m),
        show Prod.swap ⁻¹' (Set.univ ×ˢ Sx) = Sx ×ˢ Set.univ by ext ⟨u, v⟩; simp]
    rw [Measure.compProd_apply_prod MeasurableSet.univ hSx_m,
      Measure.compProd_apply_prod hSx_m MeasurableSet.univ] at hswap
    simp only [Measure.restrict_univ] at hswap
    have hrhs : ∫⁻ z in Sx, K z Set.univ ∂(K x) = Ksing x Set.univ := by
      have h1 : ∫⁻ z in Sx, K z Set.univ ∂(K x) = K x Sx := by
        simp [measure_univ]
      rw [h1, hK_eq_sing x]
      have hc0 : Ksing x Sxᶜ = 0 := Kernel.singularPart_compl_mutuallySingularSetSlice K η x
      have huniv : Ksing x Set.univ = Ksing x Sx + Ksing x Sxᶜ :=
        (measure_add_measure_compl hSx_m).symm
      rw [huniv, hc0, add_zero]
    have hlhs : ∫⁻ y, K y Sx ∂(K x) = ∫⁻ y, Ksing y Sx ∂(Ksing x) := by
      simp_rw [hK_eq_sing]
      rw [← hK_split x, lintegral_add_measure,
        lintegral_singularPart_slice_rnDeriv_eq_zero hjoint x, zero_add]
    have hint_eq : ∫⁻ y, Ksing y Sx ∂(Ksing x) = Ksing x Set.univ :=
      hlhs.symm.trans (hswap.trans hrhs)
    have hle1 : ∀ y : 𝕏, Ksing y Sx ≤ 1 := fun y ↦
      (hK_eq_sing y ▸ measure_mono (Set.subset_univ Sx)).trans_eq measure_univ
    have hsub0 : ∫⁻ y, (1 - Ksing y Sx) ∂(Ksing x) = 0 := by
      rw [lintegral_sub (Ksing.measurable_coe hSx_m)
        (ne_of_lt (lt_of_le_of_lt (lintegral_mono fun y ↦ hle1 y) (by simp [measure_lt_top])))
        (Eventually.of_forall hle1), lintegral_one, hint_eq, tsub_self]
    have hae_sub : ∀ᵐ y ∂(Ksing x), 1 - Ksing y Sx = 0 :=
      (lintegral_eq_zero_iff (measurable_const.sub (Ksing.measurable_coe hSx_m))).mp hsub0
    filter_upwards [hae_sub] with y hy
    exact le_antisymm (hle1 y) (tsub_eq_zero_iff_le.mp hy)
  let S : Set 𝕏 := {x : 𝕏 | Ksing x Set.univ = 1}
  have hS_m : MeasurableSet S :=
    (Ksing.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  have hae_01 : ∀ᵐ x ∂ν,
      (x ∈ S → K x = Ksing x ∧ Ksing x Sᶜ = 0) ∧ (x ∈ Sᶜ → K x = Ka x) := by
    filter_upwards [mem_ae_iff.mpr hνC₀, hae_slice_one] with x hxC₀ hx_one
    have hfib_sing : ∀ᵐ y ∂(Ksing x), K y = K x :=
      ae_mono (by rw [hKsing_eq x]; exact Measure.singularPart_le (K x) ν) (hC₀_fib x hxC₀).2
    refine ⟨fun hxS ↦ ?_, fun hxSc ↦ ?_⟩
    · have hx1 : Ksing x Set.univ = 1 := hxS
      have hKa0 : Ka x = 0 := by
        have hsum := congrArg (· Set.univ) (hK_split x)
        simp only [add_apply] at hsum
        rw [hx1, @measure_univ 𝕏 _ (K x) inferInstance] at hsum
        have h0 : Ka x Set.univ = 0 :=
          (ENNReal.add_left_inj ENNReal.one_ne_top).mp (hsum.trans (zero_add 1).symm)
        exact Measure.measure_univ_eq_zero.mp h0
      have hK_eq : K x = Ksing x := by rw [← hK_split x, hKa0, zero_add]
      have hae_memS : ∀ᵐ y ∂(Ksing x), y ∈ S := by
        filter_upwards [hfib_sing] with y hy
        change Ksing y Set.univ = 1
        rw [hKsing_eq y, hy, ← hKsing_eq x, hx1]
      exact ⟨hK_eq, ae_iff.mp hae_memS⟩
    · have hne1 : Ksing x Set.univ ≠ 1 := hxSc
      have h0 : Ksing x Set.univ = 0 := by
        by_contra hne0
        have hae_both := hfib_sing.and hx_one
        have hne_set : {y : 𝕏 | K y = K x ∧ Ksing y (Kernel.mutuallySingularSetSlice K η x) = 1
            }.Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hemp
          have hc_univ : {y : 𝕏 | K y = K x ∧
              Ksing y (Kernel.mutuallySingularSetSlice K η x) = 1}ᶜ = Set.univ := by simp [hemp]
          have hnull : Ksing x Set.univ = 0 := hc_univ ▸ ae_iff.mp hae_both
          exact hne0 hnull
        obtain ⟨y, hy_eq, hy_one⟩ := hne_set
        have hle_univ : Ksing x Set.univ ≤ 1 := by
          calc Ksing x Set.univ ≤ K x Set.univ := by
                rw [hKsing_eq x]; exact Measure.singularPart_le (K x) ν Set.univ
            _ = 1 := measure_univ
        have hge_univ : 1 ≤ Ksing x Set.univ := by
          calc (1 : ℝ≥0∞) = Ksing y (Kernel.mutuallySingularSetSlice K η x) := hy_one.symm
            _ ≤ Ksing y Set.univ := measure_mono (Set.subset_univ _)
            _ = Ksing x Set.univ := by rw [hKsing_eq y, hy_eq, ← hKsing_eq x]
        exact hne1 (le_antisymm hle_univ hge_univ)
      have hKsing0 : Ksing x = 0 := Measure.measure_univ_eq_zero.mp h0
      rw [← hK_split x, hKsing0, add_zero]
  have hSc_S_zero : ∀ᵐ x ∂(ν.restrict Sᶜ), K x S = 0 := by
    have hswap : (ν ⊗ₘ K) (Set.univ ×ˢ S) = (ν ⊗ₘ K) (S ×ˢ Set.univ) := by
      conv_lhs => rw [hjoint]
      rw [Measure.map_apply measurable_swap (MeasurableSet.univ.prod hS_m),
        show Prod.swap ⁻¹' (Set.univ ×ˢ S) = S ×ˢ Set.univ by ext ⟨u, v⟩; simp]
    rw [Measure.compProd_apply_prod MeasurableSet.univ hS_m,
      Measure.compProd_apply_prod hS_m MeasurableSet.univ] at hswap
    simp only [Measure.restrict_univ] at hswap
    have hrhs : ∫⁻ z in S, K z Set.univ ∂ν = ν S := by simp [measure_univ]
    have hS_one : ∫⁻ x in S, K x S ∂ν = ν S := by
      have hae_one : ∀ᵐ x ∂(ν.restrict S), K x S = 1 := by
        rw [ae_restrict_iff' hS_m]
        filter_upwards [hae_01] with x hx hxS
        obtain ⟨hK_eq, hSc0⟩ := hx.1 hxS
        have hx1 : Ksing x Set.univ = 1 := hxS
        have huniv : Ksing x Set.univ = Ksing x S + Ksing x Sᶜ :=
          (measure_add_measure_compl hS_m).symm
        rw [hSc0, add_zero] at huniv
        rw [hK_eq, ← huniv, hx1]
      rw [lintegral_congr_ae hae_one, setLIntegral_one]
    have hsplit_int : ∫⁻ x in S, K x S ∂ν + ∫⁻ x in Sᶜ, K x S ∂ν = ∫⁻ x, K x S ∂ν :=
      lintegral_add_compl _ hS_m
    have hsum_eq : ν S + ∫⁻ x in Sᶜ, K x S ∂ν = ν S + 0 :=
      calc ν S + ∫⁻ x in Sᶜ, K x S ∂ν
          = ∫⁻ x in S, K x S ∂ν + ∫⁻ x in Sᶜ, K x S ∂ν := by rw [hS_one]
        _ = ∫⁻ x, K x S ∂ν := hsplit_int
        _ = ν S := hswap.trans hrhs
        _ = ν S + 0 := (add_zero _).symm
    have hint0 : ∫⁻ x in Sᶜ, K x S ∂ν = 0 :=
      (ENNReal.add_right_inj (measure_ne_top ν S)).mp hsum_eq
    exact (lintegral_eq_zero_iff (K.measurable_coe hS_m)).mp hint0
  refine ⟨S, hS_m, ?_⟩
  filter_upwards [hae_01, (ae_restrict_iff' hS_m.compl).mp hSc_S_zero] with x hx hxSc0
  refine ⟨fun hxS ↦ ?_, fun hxSc ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hx.1 hxS
    rw [hKsing_eq x] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := hx.2 hxSc
    have h2 := hxSc0 hxSc
    rw [hKa_eq x] at h1
    rw [h1] at h2
    exact ⟨h1, h2⟩

/-- **Universal singular / absolutely-continuous regime separation**: for any exchangeable
$\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$, there exists a measurable
set $S \subseteq \mathbb{X}$ such that:
- for $\nu$-almost every $x \in S$, $R_x = R_x^\perp$ and $R_x^\perp(S^{\mathrm{c}}) = 0$; and
- for $\nu$-almost every $x \in S^{\mathrm{c}}$, $R_x = R_x^{\mathrm{a}}$ and
  $R_x^{\mathrm{a}}(S) = 0$,
where $R_x^\perp = (R_x).\mathrm{singularPart}\,\nu$ and
$R_x^{\mathrm{a}} = \nu.\mathrm{withDensity}\,((R_x).\mathrm{rnDeriv}\,\nu)$. -/
theorem IsMVPS.exists_measurableSet_singular_absolutelyContinuous_decomposition
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ S : Set 𝕏, MeasurableSet S ∧
      (∀ᵐ x ∂(ν.restrict S),
        R x = (R x).singularPart ν ∧ (R x).singularPart ν Sᶜ = 0) ∧
      (∀ᵐ x ∂(ν.restrict Sᶜ),
        R x = ν.withDensity ((R x).rnDeriv ν) ∧
          (ν.withDensity ((R x).rnDeriv ν)) S = 0) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hR : IsReplacementKernel R := h.isReplacementKernel
  have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
  rcases h.isBalancedKernel_or_iIndepFun_of_exchangeable hexch with hbal | hiid
  · rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm_ae⟩
    have h' : IsMVPS P X (θ / m) ν (normalizeKernel R) :=
      h.normalize_of_exchangeable_of_ae_measureReal_univ_eq hexch hm_pos hm_ae
    obtain ⟨S, hS_m, hS_ae⟩ :=
      exists_measurableSet_markov_singular_ac_decomposition h' hexch
    refine ⟨S, hS_m, (ae_restrict_iff' hS_m).mpr ?_, (ae_restrict_iff' hS_m.compl).mpr ?_⟩
    · filter_upwards [hS_ae] with x hx hxS
      obtain ⟨h1, h2⟩ := hx.1 hxS
      have hfin : IsFiniteMeasure (R x) := hR.isFiniteMeasure x
      have hc_top : R x Set.univ ≠ ∞ := measure_ne_top (R x) Set.univ
      have hsmul := hR.smul_normalizeKernel x
      have hsp : (R x).singularPart ν = (R x Set.univ) • (normalizeKernel R x).singularPart ν := by
        conv_lhs => rw [← hsmul]
        exact singularPart_smul_ennreal (normalizeKernel R x) ν hc_top
      refine ⟨?_, ?_⟩
      · rw [hsp, ← h1, hsmul]
      · rw [hsp, smul_apply, smul_eq_mul, h2, mul_zero]
    · filter_upwards [hS_ae] with x hx hxSc
      obtain ⟨h1, h2⟩ := hx.2 hxSc
      have hfin : IsFiniteMeasure (R x) := hR.isFiniteMeasure x
      have hc_top : R x Set.univ ≠ ∞ := measure_ne_top (R x) Set.univ
      have hsmul := hR.smul_normalizeKernel x
      have hwd : ν.withDensity ((R x).rnDeriv ν) =
          (R x Set.univ) • ν.withDensity ((normalizeKernel R x).rnDeriv ν) := by
        conv_lhs => rw [← hsmul]
        exact withDensity_rnDeriv_smul_ennreal (normalizeKernel R x) ν hc_top
      refine ⟨?_, ?_⟩
      · rw [hwd, ← h1, hsmul]
      · rw [hwd, smul_apply, smul_eq_mul, h2, mul_zero]
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    rw [compl_empty, Measure.restrict_univ]
    filter_upwards [h.iIndepFun_and_identDistrib_iff.mp hiid] with x hx_norm
    have hsmul := hR.smul_normalizeKernel x
    have hac : R x ≪ ν := by
      rw [← hsmul, hx_norm]
      exact Measure.AbsolutelyContinuous.rfl.smul_left (R x Set.univ)
    have hfin : IsFiniteMeasure (R x) := hR.isFiniteMeasure x
    exact ⟨(Measure.withDensity_rnDeriv_eq (R x) ν hac).symm, by simp⟩

/-- Implication and mutual-singularity / absolute-continuity companion to
`IsMVPS.exists_measurableSet_singular_absolutelyContinuous_decomposition`. -/
theorem IsMVPS.exists_measurableSet_mutuallySingular_absolutelyContinuous_of_exchangeable
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ S : Set 𝕏, MeasurableSet S ∧
      ∀ᵐ x ∂ν,
        (x ∈ S → R x = (R x).singularPart ν ∧ R x ⟂ₘ ν ∧ R x Sᶜ = 0) ∧
        (x ∈ Sᶜ → R x = ν.withDensity ((R x).rnDeriv ν) ∧ R x ≪ ν ∧ R x S = 0) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  obtain ⟨S, hS_m, hS_sing, hSc_ac⟩ :=
    h.exists_measurableSet_singular_absolutelyContinuous_decomposition hexch
  refine ⟨S, hS_m, ?_⟩
  filter_upwards [(ae_restrict_iff' hS_m).mp hS_sing, (ae_restrict_iff' hS_m.compl).mp hSc_ac]
    with x hxS hxSc
  have hfin : IsFiniteMeasure (R x) := h.isReplacementKernel.isFiniteMeasure x
  refine ⟨fun hm ↦ ?_, fun hmc ↦ ?_⟩
  · obtain ⟨heq, hc0⟩ := hxS hm
    exact ⟨heq, Measure.singularPart_eq_self.mp heq.symm, (congrArg (· Sᶜ) heq).trans hc0⟩
  · obtain ⟨heq, hs0⟩ := hxSc hmc
    exact ⟨heq, Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq.mpr heq.symm,
      (congrArg (· S) heq).trans hs0⟩

/-- **Strict sub-unit base measure of replacement supports (Remark 3.15)**:
for any exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ that is
not i.i.d., for $\nu$-almost every $x \in \mathbb{X}$ there exists a measurable support set
$S_x \in \mathcal{X}$ with $\tilde{R}_x(S_x) = 1$ (and $R_x(S_x^{\mathrm{c}}) = 0$) such that
$\nu(S_x) < 1$. -/
theorem IsMVPS.ae_exists_measurableSet_normalizeKernel_eq_one_and_measure_lt_one_of_not_iIndepFun
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hnot_iid : ¬ (iIndepFun X P ∧ ∀ m n, IdentDistrib (X m) (X n) P P)) :
    ∀ᵐ x ∂ν, ∃ Sx : Set 𝕏, MeasurableSet Sx ∧
      normalizeKernel R x Sx = 1 ∧ R x Sxᶜ = 0 ∧ ν Sx < 1 := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hnorm_one : ∀ (x : 𝕏) {A : Set 𝕏}, MeasurableSet A → R x Aᶜ = 0 →
      normalizeKernel R x A = 1 := by
    intro x A hA hcompl
    have : IsProbabilityMeasure (normalizeKernel R x) :=
      (h.isReplacementKernel.isMarkovKernel_normalizeKernel).isProbabilityMeasure x
    have hnorm_compl : normalizeKernel R x Aᶜ = 0 := by
      rw [normalizeKernel_apply', hcompl, mul_zero]
    have hadd := measure_add_measure_compl hA (μ := normalizeKernel R x)
    rw [hnorm_compl, add_zero, measure_univ] at hadd
    exact hadd
  obtain ⟨S, hS_m, hS_decomp⟩ :=
    h.exists_measurableSet_mutuallySingular_absolutelyContinuous_of_exchangeable hexch
  by_cases hS0 : ν S = 0
  · have hae_Sc : ∀ᵐ x ∂ν, x ∈ Sᶜ := ae_iff.mpr (by simpa [compl_compl] using hS0)
    have hac : ∀ᵐ x ∂ν, R x ≪ ν := by
      filter_upwards [hS_decomp, hae_Sc] with x hx hxc
      exact (hx.2 hxc).2.1
    obtain ⟨D, hD, hRD, hpos⟩ :=
      h.exists_partition_of_exchangeable_of_ae_absolutelyContinuous hexch hac
    filter_upwards [hRD, hpos] with x hxRD ⟨k, hxk, hνk⟩
    have hνk_lt : ν (D k) < 1 := by
      refine lt_of_le_of_ne (prob_le_one) fun hνk_one ↦ hnot_iid ?_
      have hνkc : ν (D k)ᶜ = 0 := by
        rw [measure_compl (hD.measurableSet k) (measure_ne_top ν _), measure_univ, hνk_one,
          tsub_self]
      have hcond_eq : ProbabilityTheory.cond ν (D k) = ν := by
        ext B _
        rw [ProbabilityTheory.cond_apply (hD.measurableSet k), hνk_one, inv_one, one_mul,
          Set.inter_comm]
        exact measure_inter_conull' (measure_mono_null (fun _ hx ↦ hx.2) hνkc)
      have hae_Dk : ∀ᵐ y ∂ν, y ∈ D k := ae_iff.mpr hνkc
      have hae_nu : ∀ᵐ y ∂ν, normalizeKernel R y = ν := by
        filter_upwards [hRD, hae_Dk] with y hyRD hyDk
        rw [hyRD, partitionCondMeasure_of_mem ν hD hyDk, hcond_eq]
      exact h.iIndepFun_and_identDistrib_iff.mpr hae_nu
    have hR_compl : R x (D k)ᶜ = 0 := by
      have hnorm_dk : normalizeKernel R x (D k) = 1 := by
        rw [hxRD, partitionCondMeasure_of_mem ν hD hxk,
          ProbabilityTheory.cond_apply (hD.measurableSet k), Set.inter_self,
          ENNReal.inv_mul_cancel hνk.ne' (measure_ne_top ν (D k))]
      have : IsProbabilityMeasure (normalizeKernel R x) :=
        (h.isReplacementKernel.isMarkovKernel_normalizeKernel).isProbabilityMeasure x
      have hnc : normalizeKernel R x (D k)ᶜ = 0 := by
        rw [measure_compl (hD.measurableSet k) (measure_ne_top _ _), measure_univ, hnorm_dk,
          tsub_self]
      rw [← h.isReplacementKernel.smul_normalizeKernel x, smul_apply, hnc, smul_zero]
    exact ⟨D k, hD.measurableSet k, hnorm_one x (hD.measurableSet k) hR_compl, hR_compl, hνk_lt⟩
  · by_cases hSc0 : ν Sᶜ = 0
    · have hae_S : ∀ᵐ x ∂ν, x ∈ S := ae_iff.mpr hSc0
      filter_upwards [hS_decomp, hae_S] with x hx hxS
      obtain ⟨T, hT_m, hRT, hνTc⟩ := (hx.1 hxS).2.1
      refine ⟨Tᶜ, hT_m.compl, hnorm_one x hT_m.compl ?_, ?_, ?_⟩
      · simpa [compl_compl] using hRT
      · simpa [compl_compl] using hRT
      · rw [hνTc]; exact zero_lt_one
    · have hS_lt : ν S < 1 := by
        refine lt_of_le_of_ne (prob_le_one) fun h1 ↦ hSc0 ?_
        rw [measure_compl hS_m (measure_ne_top ν _), measure_univ, h1, tsub_self]
      have hSc_lt : ν Sᶜ < 1 := by
        refine lt_of_le_of_ne (prob_le_one) fun h1 ↦ hS0 ?_
        have hcomp := measure_compl hS_m.compl (measure_ne_top ν _)
        rwa [compl_compl, measure_univ, h1, tsub_self] at hcomp
      filter_upwards [hS_decomp] with x hx
      by_cases hxS : x ∈ S
      · have hRc : R x Sᶜ = 0 := (hx.1 hxS).2.2
        exact ⟨S, hS_m, hnorm_one x hS_m hRc, hRc, hS_lt⟩
      · have hRcc : R x Sᶜᶜ = 0 := by simpa [compl_compl] using (hx.2 hxS).2.2
        exact ⟨Sᶜ, hS_m.compl, hnorm_one x hS_m.compl hRcc, hRcc, hSc_lt⟩

end RegimeSeparation

/-! ### 2. Directing Random Measure Lebesgue Decomposition -/

section DirectingDecomposition

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

private lemma mutuallySingular_sum_left {ι : Type*} [Countable ι] {μ : ι → Measure 𝕏}
    {ν : Measure 𝕏} (h : ∀ i, μ i ⟂ₘ ν) :
    Measure.sum μ ⟂ₘ ν := by
  choose A hAm hμA hνAc using h
  refine ⟨⋂ i, A i, MeasurableSet.iInter hAm, ?_, ?_⟩
  · rw [Measure.sum_apply _ (MeasurableSet.iInter hAm)]
    exact tsum_eq_zero_iff.mpr fun i ↦ measure_mono_null (Set.iInter_subset A i) (hμA i)
  · rw [Set.compl_iInter]
    exact measure_iUnion_null_iff.mpr hνAc

private lemma absolutelyContinuous_sum_left {ι : Type*} {μ : ι → Measure 𝕏} {ν : Measure 𝕏}
    (h : ∀ i, μ i ≪ ν) :
    Measure.sum μ ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun B hBm hνB ↦ by
    rw [Measure.sum_apply _ hBm]
    exact tsum_eq_zero_iff.mpr fun i ↦ h i hνB

private lemma singularPart_and_withDensity_rnDeriv_of_restrict {μ ν : Measure 𝕏}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : Set 𝕏} (hS : MeasurableSet S)
    (hsing : μ.restrict S ⟂ₘ ν) (hac : μ.restrict Sᶜ ≪ ν) :
    μ.singularPart ν = μ.restrict S ∧
      (μ.singularPart ν) Sᶜ = 0 ∧
      ν.withDensity (μ.rnDeriv ν) = μ.restrict Sᶜ ∧
      (ν.withDensity (μ.rnDeriv ν)) S = 0 := by
  have hwd_ac : μ.restrict Sᶜ = ν.withDensity ((μ.restrict Sᶜ).rnDeriv ν) :=
    (Measure.withDensity_rnDeriv_eq (μ.restrict Sᶜ) ν hac).symm
  have hadd : μ = μ.restrict S + ν.withDensity ((μ.restrict Sᶜ).rnDeriv ν) := by
    rw [← hwd_ac, Measure.restrict_add_restrict_compl hS]
  have hsp : μ.singularPart ν = μ.restrict S :=
    (Measure.eq_singularPart ((μ.restrict Sᶜ).measurable_rnDeriv ν) hsing hadd).symm
  have hrd : ν.withDensity (μ.rnDeriv ν) = μ.restrict Sᶜ :=
    (Measure.eq_withDensity_rnDeriv ((μ.restrict Sᶜ).measurable_rnDeriv ν) hsing hadd).symm.trans
      hwd_ac.symm
  have h1 : (μ.restrict S) Sᶜ = 0 := by
    rw [Measure.restrict_apply hS.compl, Set.compl_inter_self, measure_empty]
  have h2 : (μ.restrict Sᶜ) S = 0 := by
    rw [Measure.restrict_apply hS, Set.inter_compl_self, measure_empty]
  exact ⟨hsp, hsp ▸ h1, hrd, hrd ▸ h2⟩

private lemma measurableSet_probabilityMeasure_restrict_decomp [CountablyGenerated 𝕏]
    (ν : Measure 𝕏) [IsProbabilityMeasure ν] {S : Set 𝕏} (hS : MeasurableSet S) :
    MeasurableSet {Q : ProbabilityMeasure 𝕏 |
      (Q : Measure 𝕏).restrict S ⟂ₘ ν ∧ (Q : Measure 𝕏).restrict Sᶜ ≪ ν} := by
  let κ_prob : Kernel (ProbabilityMeasure 𝕏) 𝕏 :=
    ⟨fun Q ↦ (Q : Measure 𝕏), measurable_subtype_coe⟩
  have : IsMarkovKernel κ_prob := ⟨fun Q ↦ Q.prop⟩
  let η_prob : Kernel (ProbabilityMeasure 𝕏) 𝕏 := Kernel.const (ProbabilityMeasure 𝕏) ν
  have hm1 := Kernel.measurableSet_mutuallySingular (κ_prob.restrict hS) η_prob
  have hm2 := Kernel.measurableSet_absolutelyContinuous (κ_prob.restrict hS.compl) η_prob
  convert hm1.inter hm2 using 1
  ext Q
  simp [Kernel.restrict_apply, κ_prob, η_prob]
  rfl

/-- **Almost-sure Lebesgue decomposition of the directing random measure**: given any separating
measurable set $S \subseteq \mathbb{X}$ for an exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a
standard Borel space $\mathbb{X}$ and any directing random probability measure $\tilde{P}$, for
$P$-almost every $\omega \in \Omega$,
$(\tilde{P}(\omega))^\perp = \tilde{P}(\omega)|_S$ (with $(\tilde{P}(\omega))^\perp(S^{\mathrm{c}})
= 0$) and $\tilde{P}(\omega)^{\mathrm{a}} = \tilde{P}(\omega)|_{S^{\mathrm{c}}}$ (with
$\tilde{P}(\omega)^{\mathrm{a}}(S) = 0$). -/
theorem IsMVPS.ae_directing_singularPart_and_rnDeriv_of_decomposition [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    {S : Set 𝕏} (hS : MeasurableSet S)
    (hS_sing : ∀ᵐ x ∂(ν.restrict S),
      R x = (R x).singularPart ν ∧ (R x).singularPart ν Sᶜ = 0)
    (hSc_ac : ∀ᵐ x ∂(ν.restrict Sᶜ),
      R x = ν.withDensity ((R x).rnDeriv ν) ∧ (ν.withDensity ((R x).rnDeriv ν)) S = 0)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    ∀ᵐ ω ∂P,
      (P_tilde ω : Measure 𝕏).singularPart ν = (P_tilde ω : Measure 𝕏).restrict S ∧
      ((P_tilde ω : Measure 𝕏).singularPart ν) Sᶜ = 0 ∧
      ν.withDensity ((P_tilde ω : Measure 𝕏).rnDeriv ν) = (P_tilde ω : Measure 𝕏).restrict Sᶜ ∧
      (ν.withDensity ((P_tilde ω : Measure 𝕏).rnDeriv ν)) S = 0 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hR : IsReplacementKernel R := h.isReplacementKernel
  suffices hae_pair : ∀ᵐ ω ∂P,
      (P_tilde ω : Measure 𝕏).restrict S ⟂ₘ ν ∧ (P_tilde ω : Measure 𝕏).restrict Sᶜ ≪ ν by
    filter_upwards [hae_pair] with ω ⟨hsing, hac⟩
    exact singularPart_and_withDensity_rnDeriv_of_restrict hS hsing hac
  rcases h.isBalancedKernel_or_iIndepFun_of_exchangeable hexch with hbal | hiid
  · rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm_ae⟩
    have hlaw := h.hasLaw_directing_normalizeKernel_stickBreaking_of_exchangeable
      hexch hm_pos hm_ae hdir
    obtain ⟨E₀, hE₀_m, hE₀_pre⟩ := MeasurableSpace.measurableSet_comap.mp
      (measurableSet_probabilityMeasure_restrict_decomp ν hS)
    let E₁ : Set (Measure 𝕏) := E₀ ∩ {μ : Measure 𝕏 | μ Set.univ = 1}
    have hE₁_m : MeasurableSet E₁ :=
      hE₀_m.inter ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1))
    let α : ℝ := θ / m
    have hα : 0 < α := div_pos h.theta_pos hm_pos
    let α_meas : Measure 𝕏 := ENNReal.ofReal α • ν
    let π₀ := ProbabilityTheory.sethuramanSampleLaw α_meas
    have _ : IsProbabilityMeasure (betaMeasure 1 α) := isProbabilityMeasureBeta one_pos hα
    have hπ_eq : π₀ = (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 α).prod
        (Measure.infinitePi fun _ : ℕ ↦ ν) := by
      dsimp only [π₀]
      rw [ProbabilityTheory.sethuramanSampleLaw_def,
        show α_meas.real Set.univ = α by
          simp [α_meas, measureReal_def, ENNReal.toReal_ofReal hα.le],
        show (α_meas Set.univ)⁻¹ • α_meas = ν by
          ext; simp [α_meas, smul_apply, smul_eq_mul,
            ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top]]
    have : IsProbabilityMeasure π₀ := by rw [hπ_eq]; infer_instance
    have hsnd : MeasurePreserving Prod.snd π₀ (Measure.infinitePi fun _ : ℕ ↦ ν) :=
      ⟨measurable_snd, by rw [hπ_eq, Measure.map_snd_prod, measure_univ, one_smul]⟩
    have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
    have hα0 : α_meas Set.univ ≠ 0 := by simp [α_meas, hα]
    have hαfin : α_meas Set.univ < ∞ := by simp [α_meas]
    have hDP := ProbabilityTheory.isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
    have hae_prob : ∀ᵐ p ∂π₀,
        IsProbabilityMeasure (kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2) := by
      filter_upwards [hDP.ae_isProbabilityMeasure] with p hp
      refine ⟨?_⟩
      rw [kernelStickBreakingMeasure_apply _ _ _ MeasurableSet.univ]
      have h1 : ∀ j, normalizeKernel R (p.2 j) Set.univ = 1 := fun j ↦ measure_univ
      simp_rw [h1, mul_one]
      have hsum1 : ProbabilityTheory.sethuramanMeasure p.1 p.2 Set.univ = 1 :=
        @measure_univ 𝕏 _ _ hp
      rw [ProbabilityTheory.sethuramanMeasure_apply _ _ MeasurableSet.univ] at hsum1
      simpa using hsum1
    have hae_atom : ∀ᵐ x ∂ν,
        (x ∈ S → normalizeKernel R x ⟂ₘ ν ∧ normalizeKernel R x Sᶜ = 0) ∧
        (x ∈ Sᶜ → normalizeKernel R x ≪ ν ∧ normalizeKernel R x S = 0) := by
      filter_upwards [(ae_restrict_iff' hS).mp hS_sing, (ae_restrict_iff' hS.compl).mp hSc_ac]
        with x hxS hxSc
      have hfin : IsFiniteMeasure (R x) := hR.isFiniteMeasure x
      refine ⟨fun hm ↦ ?_, fun hmc ↦ ?_⟩
      · obtain ⟨heq, hc_null⟩ := hxS hm
        have hms : R x ⟂ₘ ν := Measure.singularPart_eq_self.mp heq.symm
        have hrc : R x Sᶜ = 0 := (congrArg (· Sᶜ) heq).trans hc_null
        rw [normalizeKernel_def]
        exact ⟨hms.smul _, by simp [smul_apply, smul_eq_mul, hrc]⟩
      · obtain ⟨heq, hs_null⟩ := hxSc hmc
        have hac : R x ≪ ν :=
          Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq.mpr heq.symm
        have hrs : R x S = 0 := (congrArg (· S) heq).trans hs_null
        rw [normalizeKernel_def]
        exact ⟨hac.smul_left _, by simp [smul_apply, smul_eq_mul, hrs]⟩
    have hae_Z : ∀ᵐ p ∂π₀, ∀ j : ℕ,
        (p.2 j ∈ S → normalizeKernel R (p.2 j) ⟂ₘ ν ∧ normalizeKernel R (p.2 j) Sᶜ = 0) ∧
        (p.2 j ∈ Sᶜ → normalizeKernel R (p.2 j) ≪ ν ∧ normalizeKernel R (p.2 j) S = 0) := by
      refine ae_all_iff.mpr fun j ↦ ?_
      have hZl : HasLaw (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦ p.2 j) ν π₀ :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j).comp_hasLaw hsnd.hasLaw
      exact ae_of_ae_map hZl.aemeasurable (by rwa [hZl.map_eq])
    have hae_π_E₁ : ∀ᵐ p ∂π₀,
        kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2 ∈ E₁ := by
      filter_upwards [hae_prob, hae_Z] with p hp_prob hpZ
      let M : Measure 𝕏 := kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2
      have hM_S : M.restrict S ⟂ₘ ν := by
        dsimp only [M]
        rw [kernelStickBreakingMeasure_def, Measure.restrict_sum _ hS]
        refine mutuallySingular_sum_left fun j ↦ ?_
        rw [Measure.restrict_smul]
        by_cases hzj : p.2 j ∈ S
        · exact ((hpZ j).1 hzj).1.restrict S |>.smul _
        · have h0 : (normalizeKernel R (p.2 j)).restrict S = 0 :=
            Measure.restrict_eq_zero.mpr ((hpZ j).2 hzj).2
          rw [h0, smul_zero]
          exact Measure.MutuallySingular.zero_left
      have hM_Sc : M.restrict Sᶜ ≪ ν := by
        dsimp only [M]
        rw [kernelStickBreakingMeasure_def, Measure.restrict_sum _ hS.compl]
        refine absolutelyContinuous_sum_left fun j ↦ ?_
        rw [Measure.restrict_smul]
        by_cases hzj : p.2 j ∈ S
        · have h0 : (normalizeKernel R (p.2 j)).restrict Sᶜ = 0 :=
            Measure.restrict_eq_zero.mpr ((hpZ j).1 hzj).2
          rw [h0, smul_zero]
          exact Measure.AbsolutelyContinuous.zero _
        · exact (Measure.restrict_le_self.absolutelyContinuous.trans
            ((hpZ j).2 hzj).1).smul_left _
      let Qp : ProbabilityMeasure 𝕏 := ⟨M, hp_prob⟩
      have hQp_mem : Qp ∈ {Q : ProbabilityMeasure 𝕏 |
          (Q : Measure 𝕏).restrict S ⟂ₘ ν ∧ (Q : Measure 𝕏).restrict Sᶜ ≪ ν} := ⟨hM_S, hM_Sc⟩
      rw [← hE₀_pre] at hQp_mem
      exact ⟨hQp_mem, @measure_univ 𝕏 _ M hp_prob⟩
    have hmap_compl0 : (P.map (fun ω ↦ (P_tilde ω : Measure 𝕏))) E₁ᶜ = 0 := by
      rw [hlaw.map_eq, Measure.map_apply (measurable_kernelStickBreakingMeasure _) hE₁_m.compl]
      exact ae_iff.mp hae_π_E₁
    have hae_P_E₁ : ∀ᵐ ω ∂P, (P_tilde ω : Measure 𝕏) ∈ E₁ := by
      rw [ae_iff]
      have hm_dir : Measurable (fun ω ↦ (P_tilde ω : Measure 𝕏)) :=
        measurable_subtype_coe.comp hdir.measurable_directing
      rw [Measure.map_apply hm_dir hE₁_m.compl] at hmap_compl0
      exact hmap_compl0
    filter_upwards [hae_P_E₁] with ω hω
    have hmem_pre : P_tilde ω ∈ (Subtype.val ⁻¹' E₀ : Set (ProbabilityMeasure 𝕏)) := hω.1
    rw [hE₀_pre] at hmem_pre
    exact hmem_pre
  · have hRν : ∀ᵐ x ∂ν, normalizeKernel R x = ν := h.iIndepFun_and_identDistrib_iff.mp hiid
    have hνS_zero : ν S = 0 := by
      have hae_notS : ∀ᵐ x ∂ν, x ∉ S := by
        filter_upwards [hRν, (ae_restrict_iff' hS).mp hS_sing] with x hx_norm hxS hm
        obtain ⟨heq, _⟩ := hxS hm
        have hms : R x ⟂ₘ ν := Measure.singularPart_eq_self.mp heq.symm
        have hsmul := hR.smul_normalizeKernel x
        rw [hx_norm] at hsmul
        obtain ⟨A, hAm, hRA, hνAc⟩ := hms
        rw [← hsmul, smul_apply, smul_eq_mul, mul_eq_zero] at hRA
        have hνA : ν A = 0 := hRA.resolve_left (hR.measure_univ_ne_zero x)
        have h10 : (1 : ℝ≥0∞) = 0 := by
          calc (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
            _ = ν A + ν Aᶜ := (measure_add_measure_compl hAm).symm
            _ = 0 := by rw [hνA, hνAc, add_zero]
        exact one_ne_zero h10
      simpa [compl_compl] using ae_iff.mp hae_notS
    have hmarg : ∀ i : ℕ, P.map (X i) = ν := h.map_coord_eq_of_exchangeable hexch
    let ν_prob : ProbabilityMeasure 𝕏 := ⟨ν, inferInstance⟩
    have hdir_const : TauCeti.Probability.ConditionallyIIDWith P X (fun _ ↦ ν_prob) :=
      TauCeti.Probability.conditionallyIIDWith_const_iff_iIndepFun_and_map_eq.mpr
        ⟨fun i ↦ (h.measurable_coord i).aemeasurable, hiid.1, hmarg⟩
    filter_upwards [TauCeti.Probability.conditionallyIID_ae_unique hdir hdir_const] with ω hω
    have hP_eq : (P_tilde ω : Measure 𝕏) = ν := congrArg Subtype.val hω
    rw [hP_eq, Measure.restrict_eq_zero.mpr hνS_zero]
    exact ⟨Measure.MutuallySingular.zero_left, Measure.restrict_le_self.absolutelyContinuous⟩

/-- **Split stick-breaking law for the directing random measure of a balanced exchangeable MVPS**:
under the hypotheses of `IsMVPS.hasLaw_directing_smul_stickBreaking_of_exchangeable` and a
separating measurable set $S \subseteq \mathbb{X}$, any directing random probability measure
$\tilde{P}$ has the law of the sum of the $S$-supported singular stick-breaking superposition and
the $S^{\mathrm{c}}$-supported absolutely-continuous stick-breaking superposition driven by
`sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)`. -/
theorem IsMVPS.hasLaw_directing_smul_singular_rnDeriv_stickBreaking_of_decomposition
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {S : Set 𝕏} (hS : MeasurableSet S)
    (hS_sing : ∀ᵐ x ∂(ν.restrict S),
      R x = (R x).singularPart ν ∧ (R x).singularPart ν Sᶜ = 0)
    (hSc_ac : ∀ᵐ x ∂(ν.restrict Sᶜ),
      R x = ν.withDensity ((R x).rnDeriv ν) ∧ (ν.withDensity ((R x).rnDeriv ν)) S = 0)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)).map
        (fun p ↦
          (Measure.sum fun j ↦
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
              ENNReal.ofReal (ProbabilityTheory.sethuramanWeight p.1 j) •
                (ENNReal.ofReal m⁻¹ • (R (p.2 j)).singularPart ν)) +
          (Measure.sum fun j ↦
            Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
              ENNReal.ofReal (ProbabilityTheory.sethuramanWeight p.1 j) •
                (ENNReal.ofReal m⁻¹ • ν.withDensity ((R (p.2 j)).rnDeriv ν))))) P := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hlaw := h.hasLaw_directing_smul_stickBreaking_of_exchangeable hexch hm_pos hm hdir
  let α : ℝ := θ / m
  have hα : 0 < α := div_pos h.theta_pos hm_pos
  let α_meas : Measure 𝕏 := ENNReal.ofReal α • ν
  let π₀ := ProbabilityTheory.sethuramanSampleLaw α_meas
  have _ : IsProbabilityMeasure (betaMeasure 1 α) := isProbabilityMeasureBeta one_pos hα
  have hπ_eq : π₀ = (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 α).prod
      (Measure.infinitePi fun _ : ℕ ↦ ν) := by
    dsimp only [π₀]
    rw [ProbabilityTheory.sethuramanSampleLaw_def,
      show α_meas.real Set.univ = α by
        simp [α_meas, measureReal_def, ENNReal.toReal_ofReal hα.le],
      show (α_meas Set.univ)⁻¹ • α_meas = ν by
        ext; simp [α_meas, smul_apply, smul_eq_mul,
          ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top]]
  have hsnd : MeasurePreserving Prod.snd π₀ (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    ⟨measurable_snd, by rw [hπ_eq, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hae_x : ∀ᵐ x ∂ν,
      (x ∈ S → R x = (R x).singularPart ν) ∧
      (x ∈ Sᶜ → R x = ν.withDensity ((R x).rnDeriv ν)) := by
    filter_upwards [(ae_restrict_iff' hS).mp hS_sing, (ae_restrict_iff' hS.compl).mp hSc_ac]
      with x hxS hxSc
    exact ⟨fun hm ↦ (hxS hm).1, fun hmc ↦ (hxSc hmc).1⟩
  have hae_Z : ∀ᵐ p ∂π₀, ∀ j : ℕ,
      (p.2 j ∈ S → R (p.2 j) = (R (p.2 j)).singularPart ν) ∧
      (p.2 j ∈ Sᶜ → R (p.2 j) = ν.withDensity ((R (p.2 j)).rnDeriv ν)) := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have hZl : HasLaw (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦ p.2 j) ν π₀ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j).comp_hasLaw hsnd.hasLaw
    exact ae_of_ae_map hZl.aemeasurable (by rwa [hZl.map_eq])
  have hae_eq : (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦
      Measure.sum fun j ↦
        ENNReal.ofReal (ProbabilityTheory.sethuramanWeight p.1 j) •
          (ENNReal.ofReal m⁻¹ • R (p.2 j))) =ᵐ[π₀]
      fun p ↦
        (Measure.sum fun j ↦
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
            ENNReal.ofReal (ProbabilityTheory.sethuramanWeight p.1 j) •
              (ENNReal.ofReal m⁻¹ • (R (p.2 j)).singularPart ν)) +
        (Measure.sum fun j ↦
          Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
            ENNReal.ofReal (ProbabilityTheory.sethuramanWeight p.1 j) •
              (ENNReal.ofReal m⁻¹ • ν.withDensity ((R (p.2 j)).rnDeriv ν))) := by
    filter_upwards [hae_Z] with p hp
    ext B hB
    rw [Measure.sum_apply _ hB, add_apply, Measure.sum_apply _ hB,
      Measure.sum_apply _ hB, ← tsum_add]
    refine tsum_congr fun j ↦ ?_
    by_cases hzj : p.2 j ∈ S
    · have hnot : p.2 j ∉ Sᶜ := fun hc ↦ hc hzj
      simp only [Set.indicator_of_mem hzj, Set.indicator_of_notMem hnot, one_smul, zero_smul,
        FunLike.coe_zero, Pi.zero_apply, add_zero]
      rw [← (hp j).1 hzj]
    · have hmemc : p.2 j ∈ Sᶜ := hzj
      simp only [Set.indicator_of_notMem hzj, Set.indicator_of_mem hmemc, one_smul, zero_smul,
        FunLike.coe_zero, Pi.zero_apply, zero_add]
      rw [← (hp j).2 hmemc]
  exact ⟨hlaw.aemeasurable, hlaw.map_eq.trans (Measure.map_congr hae_eq)⟩

/-- **Unit-mass split stick-breaking law for the directing random measure**: specialization of
`IsMVPS.hasLaw_directing_smul_singular_rnDeriv_stickBreaking_of_decomposition` when
$(R_x(\mathbb{X}))_{\mathbb{R}} = 1$ for $\nu$-almost every $x \in \mathbb{X}$. -/
theorem IsMVPS.hasLaw_directing_singular_rnDeriv_stickBreaking_of_unit_mass [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = 1)
    {S : Set 𝕏} (hS : MeasurableSet S)
    (hS_sing : ∀ᵐ x ∂(ν.restrict S),
      R x = (R x).singularPart ν ∧ (R x).singularPart ν Sᶜ = 0)
    (hSc_ac : ∀ᵐ x ∂(ν.restrict Sᶜ),
      R x = ν.withDensity ((R x).rnDeriv ν) ∧ (ν.withDensity ((R x).rnDeriv ν)) S = 0)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal θ • ν)).map
        (fun p ↦
          (Measure.sum fun j ↦
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
              ENNReal.ofReal (ProbabilityTheory.sethuramanWeight p.1 j) •
                (R (p.2 j)).singularPart ν) +
          (Measure.sum fun j ↦
            Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
              ENNReal.ofReal (ProbabilityTheory.sethuramanWeight p.1 j) •
                ν.withDensity ((R (p.2 j)).rnDeriv ν)))) P := by
  have hlaw := h.hasLaw_directing_smul_singular_rnDeriv_stickBreaking_of_decomposition
    hexch one_pos hm hS hS_sing hSc_ac hdir
  simpa only [div_one, inv_one, ENNReal.ofReal_one, one_smul] using hlaw

end DirectingDecomposition

end Papers.arxiv_2305_10083
