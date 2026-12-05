module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.ProductEstimates
public import TauCeti.Analysis.Distribution.WaveFrontSet.Basic
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Localized Fourier Product on `L²_loc` and `H^s_loc`

Formalization of Remark `\ref{rem:FourierProduct}`(b)
(`main.tex`, Section 3, lines 281–282, 293–296) of
Gimperlein–Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772v2`), together with localized Fourier-product transfer lemmas used in
`FourierProductHormander`, using standard Lean axioms:

* `HasLocalFourierProduct`, `HasLocalFourierProduct.unique`, `rem_fourierProduct_b_L2loc`, and
  `rem_fourierProduct_b_sobolev`.
* Localization helpers: `exists_schwartz_japaneseBracket_bound`, `toComplexTF`,
  `fourier_cutoffToTempered_eq_localFourier`, and `smulLeftCLM_hasFourierProduct`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Convolution Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

/-! ### Part 2: Localized Fourier product on `L²_loc(E)` and `H^s_loc(E)` (Remark 3(b)) -/

section LocalFourierProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Localized Fourier product** (`arXiv:2302.13772`, Section 3, lines 281–282): `w` is the local
Fourier product of `u, v ∈ 𝓓'(E)` if around every point `x : E` there is an open neighborhood
`U ∋ x` such that for every open `Ω ∋ x` and cutoff `χ ∈ 𝓓(E, ℝ)` supported in `U` with `χ ≡ 1`
on `Ω`, the Fourier product of `χ u` and `χ v` exists and agrees with `w` on test functions
supported in `Ω`. -/
def HasLocalFourierProduct (u v w : 𝓓'((⊤ : Opens E), ℂ)) : Prop :=
  ∀ x : E, ∃ U : Opens E, x ∈ U ∧
    ∀ (Ω : Opens E) (χ : 𝓓((⊤ : Opens E), ℝ)),
      x ∈ Ω → tsupport (χ : E → ℝ) ⊆ (U : Set E) → (∀ y ∈ (Ω : Set E), χ y = 1) →
      HasFourierProduct (realCutoffTempered χ u) (realCutoffTempered χ v)
        (fourierProduct (realCutoffTempered χ u) (realCutoffTempered χ v)) ∧
      ∀ φ : 𝓓((⊤ : Opens E), ℝ), tsupport (φ : E → ℝ) ⊆ (Ω : Set E) →
        w φ = TemperedDistribution.toDistribution (⊤ : Opens E)
          (fourierProduct (realCutoffTempered χ u) (realCutoffTempered χ v)) φ

/-- Characterization of `HasLocalFourierProduct`. -/
theorem hasLocalFourierProduct_iff {u v w : 𝓓'((⊤ : Opens E), ℂ)} :
    HasLocalFourierProduct u v w ↔
      ∀ x : E, ∃ U : Opens E, x ∈ U ∧
        ∀ (Ω : Opens E) (χ : 𝓓((⊤ : Opens E), ℝ)),
          x ∈ Ω → tsupport (χ : E → ℝ) ⊆ (U : Set E) → (∀ y ∈ (Ω : Set E), χ y = 1) →
          HasFourierProduct (realCutoffTempered χ u) (realCutoffTempered χ v)
            (fourierProduct (realCutoffTempered χ u) (realCutoffTempered χ v)) ∧
          ∀ φ : 𝓓((⊤ : Opens E), ℝ), tsupport (φ : E → ℝ) ⊆ (Ω : Set E) →
            w φ = TemperedDistribution.toDistribution (⊤ : Opens E)
              (fourierProduct (realCutoffTempered χ u) (realCutoffTempered χ v)) φ := by
  unfold HasLocalFourierProduct; rfl

/-- **Uniqueness** of the localized Fourier product. -/
theorem HasLocalFourierProduct.unique {u v w₁ w₂ : 𝓓'((⊤ : Opens E), ℂ)}
    (h₁ : HasLocalFourierProduct u v w₁) (h₂ : HasLocalFourierProduct u v w₂) : w₁ = w₂ := by
  rw [← sub_eq_zero]
  have hzero : (w₁ - w₂).toLinearMap.toAddMonoidHom = 0 := by
    refine AddMonoidHom.eq_zero_of_locally_vanishing _ fun x _ ↦ ?_
    obtain ⟨U₁, hx₁, h₁x⟩ := h₁ x
    obtain ⟨U₂, hx₂, h₂x⟩ := h₂ x
    obtain ⟨χ, -, hχ1, hχW⟩ := TestFunction.exists_cutoff_tsupport_subset (Ω := (⊤ : Opens E))
      (n := ⊤) isCompact_singleton (U₁.isOpen.inter U₂.isOpen)
      (Set.singleton_subset_iff.mpr ⟨hx₁, hx₂⟩) (Set.subset_univ _)
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp (by rwa [nhdsSet_singleton] at hχ1)
    refine ⟨V, hV_open, hxV, fun φ hφ ↦ ?_⟩
    have h1 := (h₁x ⟨V, hV_open⟩ χ hxV (hχW.trans Set.inter_subset_left) hV_sub).2 φ hφ
    have h2 := (h₂x ⟨V, hV_open⟩ χ hxV (hχW.trans Set.inter_subset_right) hV_sub).2 φ hφ
    change w₁ φ - w₂ φ = 0
    rw [h1, h2, sub_self]
  ext φ; exact DFunLike.congr_fun hzero φ

private theorem memLp_cutoff_mul_of_loc {f : E → ℂ}
    (hf : ∀ K : Set E, IsCompact K → MemLp f 2 (volume.restrict K))
    (χ : 𝓓((⊤ : Opens E), ℝ)) :
    MemLp (fun x : E ↦ (χ x : ℂ) * f x) 2 volume := by
  let K : Set E := tsupport (χ : E → ℝ)
  have hK : IsCompact K := χ.hasCompactSupport
  have hind : Set.indicator K (fun x : E ↦ (χ x : ℂ) * f x) = fun x ↦ (χ x : ℂ) * f x := by
    ext x; by_cases hx : x ∈ K
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  rw [← hind, memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn χ.continuous.continuousOn
  refine ((hf K hK).norm.const_mul (max M 0)).mono'
    ((Complex.continuous_ofReal.comp χ.continuous).aestronglyMeasurable.mul
      (hf K hK).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _)

private theorem locallyIntegrableOn_of_locL2 {f : E → ℂ}
    (hf : ∀ K : Set E, IsCompact K → MemLp f 2 (volume.restrict K)) :
    LocallyIntegrableOn f ((⊤ : Opens E) : Set E) volume :=
  locallyIntegrableOn_univ.mpr <| locallyIntegrable_iff.mpr fun K hK ↦ by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    exact (hf K hK).integrable one_le_two

private theorem realCutoffTempered_ofFun_eq {f : E → ℂ}
    (hf : ∀ K : Set E, IsCompact K → MemLp f 2 (volume.restrict K))
    (χ : 𝓓((⊤ : Opens E), ℝ)) :
    realCutoffTempered χ (Distribution.ofFun ⊤ f volume ⊤) =
      temperedOfPolyLocInt (fun x ↦ (χ x : ℂ) * f x)
        (isPolyLocInt_of_memLp one_le_two le_rfl (memLp_cutoff_mul_of_loc hf χ)) := by
  ext ψ
  rw [realCutoffTempered_apply, Distribution.complexPairing_ofFun (locallyIntegrableOn_of_locL2 hf),
    temperedOfPolyLocInt_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smulCutoffTest_apply]
  ring

/-- **Remark `\ref{rem:FourierProduct}`(b), `L²_loc` case** (`arXiv:2302.13772`, Section 3,
lines 293–296): for any locally `L²` functions `u, v : E → ℂ`, the localized Fourier product exists
and agrees with the pointwise product `u * v ∈ L¹_loc(E)`. -/
theorem rem_fourierProduct_b_L2loc {u v : E → ℂ}
    (hu : ∀ K : Set E, IsCompact K → MemLp u 2 (volume.restrict K))
    (hv : ∀ K : Set E, IsCompact K → MemLp v 2 (volume.restrict K)) :
    HasLocalFourierProduct
      (Distribution.ofFun (⊤ : Opens E) u volume ⊤)
      (Distribution.ofFun (⊤ : Opens E) v volume ⊤)
      (Distribution.ofFun (⊤ : Opens E) (fun x ↦ u x * v x) volume ⊤) := by
  have huv_loc : LocallyIntegrableOn (fun x ↦ u x * v x) ((⊤ : Opens E) : Set E) volume :=
    locallyIntegrableOn_univ.mpr <|
      locallyIntegrable_iff.mpr fun K hK ↦ (hu K hK).integrable_mul (hv K hK)
  intro x
  refine ⟨⊤, trivial, fun Ω χ _ _ hχ1 ↦ ?_⟩
  rw [realCutoffTempered_ofFun_eq hu χ, realCutoffTempered_ofFun_eq hv χ]
  have hprod := hasFourierProduct_mul_of_memLp
    (memLp_cutoff_mul_of_loc hu χ) (memLp_cutoff_mul_of_loc hv χ)
  have hfp := fourierProduct_eq_of_hasFourierProduct hprod
  refine ⟨hfp ▸ hprod, fun φ hφ ↦ ?_⟩
  rw [hfp, Distribution.ofFun_apply huv_loc, TemperedDistribution.toDistribution_apply,
    temperedOfPolyLocInt_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ tsupport (φ : E → ℝ)
  · simp [TestFunction.toSchwartzMapCLM_apply, hχ1 y (hφ hy), Complex.real_smul]
  · simp [TestFunction.toSchwartzMapCLM_apply, image_eq_zero_of_notMem_tsupport hy]

private theorem exists_locL2_of_memDistributionSobolevLoc {s : ℝ} (hs : 0 ≤ s)
    {u : 𝓓'((⊤ : Opens E), ℂ)} (hu : MemDistributionSobolevLoc s u) :
    ∃ f : E → ℂ, (∀ K : Set E, IsCompact K → MemLp f 2 (volume.restrict K)) ∧
      u = Distribution.ofFun (⊤ : Opens E) f volume ⊤ := by
  have hχ_ex : ∀ n : ℕ, ∃ χ : 𝓓((⊤ : Opens E), ℝ),
      ∀ᶠ x in 𝓝ˢ (Metric.closedBall (0 : E) (n + 1)), χ x = 1 := fun n ↦ by
    obtain ⟨χ, h1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens E)) (n := ⊤)
      (isCompact_closedBall (0 : E) (n + 1)) (Set.subset_univ _)
    exact ⟨χ, h1⟩
  choose χ hχ using hχ_ex
  choose g hg using fun n : ℕ ↦
    TemperedDistribution.memSobolev_zero_iff.mp ((hu (χ n)).mono hs)
  have heval : ∀ (n : ℕ) (ψD : 𝓓((⊤ : Opens E), ℝ)),
      tsupport (ψD : E → ℝ) ⊆ Metric.closedBall (0 : E) (n + 1) →
      u ψD = ∫ x : E, (ψD x : ℝ) • g n x := fun n ψD hsub ↦ by
    have h1 : TestFunction.smulLeftCLM (χ n).contDiff ψD = ψD := by
      ext y; by_cases hy : y ∈ tsupport (ψD : E → ℝ)
      · simp [TestFunction.smulLeftCLM_apply, (hχ n).self_of_nhdsSet _ (hsub hy)]
      · simp [TestFunction.smulLeftCLM_apply, image_eq_zero_of_notMem_tsupport hy]
    have h2 := congrFun (congrArg DFunLike.coe
      (congrArg (TemperedDistribution.toDistribution (⊤ : Opens E)) (hg n))) ψD
    rw [toDistribution_realCutoffTempered, Distribution.smulLeftCLM_apply, h1,
      TemperedDistribution.toDistribution_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
      at h2
    simpa [TestFunction.toSchwartzMapCLM_apply, TestFunction.postcompCLM_apply,
      Complex.real_smul] using h2
  have hcompat : ∀ n m : ℕ, n ≤ m →
      ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : E) (n + 1 : ℝ) → g n x = g m x := fun n m hnm ↦ by
    have hdiff := (Metric.isOpen_ball (x := (0 : E))
      (ε := (n + 1 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x ↦ g n x - g m x)
      ((((Lp.memLp (g n)).locallyIntegrable one_le_two).locallyIntegrableOn _).sub
        (((Lp.memLp (g m)).locallyIntegrable one_le_two).locallyIntegrableOn _))
      fun ψ hψ hψc hψ_supp ↦ by
        let ψD : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ, hψ, hψc, fun _ _ ↦ trivial⟩
        have hsub_n : tsupport (ψD : E → ℝ) ⊆ Metric.closedBall (0 : E) (n + 1) :=
          hψ_supp.trans Metric.ball_subset_closedBall
        have hsub_m : tsupport (ψD : E → ℝ) ⊆ Metric.closedBall (0 : E) (m + 1) :=
          hsub_n.trans (Metric.closedBall_subset_closedBall
            (by exact_mod_cast Nat.add_le_add_right hnm 1))
        have hint : ∀ k : ℕ, Integrable (fun x : E ↦ ψ x • g k x) volume := fun k ↦
          ((Lp.memLp (g k)).integrable_mul ((toSchwartzComplex ψD).memLp 2 volume)).congr
            (Filter.Eventually.of_forall fun x ↦ by
              dsimp only
              rw [Pi.mul_apply, toSchwartzComplex_apply, Complex.real_smul, mul_comm]; rfl)
        simp_rw [smul_sub]
        rw [integral_sub (hint n) (hint m)]
        change (∫ x : E, (ψD x : ℝ) • g n x) - (∫ x : E, (ψD x : ℝ) • g m x) = 0
        rw [← heval n ψD hsub_n, ← heval m ψD hsub_m, sub_self]
    filter_upwards [hdiff] with x hx hxin; exact sub_eq_zero.mp (hx hxin)
  let f : E → ℂ := fun x ↦ g (Nat.floor ‖x‖) x
  have hae_ball : ∀ N : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : E) (N + 1 : ℝ) → f x = g N x := by
    intro N
    have hall : ∀ᵐ x ∂volume, ∀ k ∈ Finset.range (N + 1),
        x ∈ Metric.ball (0 : E) (k + 1 : ℝ) → g k x = g N x :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
        hcompat k N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    filter_upwards [hall] with x hx hxin
    rw [Metric.mem_ball, dist_zero_right] at hxin
    have hfl : Nat.floor ‖x‖ ≤ N :=
      Nat.lt_succ_iff.mp ((Nat.floor_lt (norm_nonneg x)).mpr (by exact_mod_cast hxin))
    exact hx (Nat.floor ‖x‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hfl))
      (by rw [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖)
  have hcompact_ball : ∀ {K : Set E}, IsCompact K → ∃ N : ℕ, K ⊆ Metric.ball (0 : E) (N + 1 : ℝ) :=
    fun hK ↦ by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
      refine ⟨Nat.ceil (max R 0), fun x hx ↦ ?_⟩
      have hd := hR hx; rw [Metric.mem_closedBall, dist_zero_right] at hd
      rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left R 0, Nat.le_ceil (max R 0)]
  have hf_loc : ∀ K : Set E, IsCompact K → MemLp f 2 (volume.restrict K) := fun K hK ↦ by
    obtain ⟨N, hKsub⟩ := hcompact_ball hK
    refine ((Lp.memLp (g N)).restrict K).ae_eq ?_
    filter_upwards [ae_restrict_of_ae (hae_ball N),
      ae_restrict_mem hK.isClosed.measurableSet] with x hx hxK
    exact (hx (hKsub hxK)).symm
  refine ⟨f, hf_loc, ?_⟩
  ext φ
  rw [Distribution.ofFun_apply (locallyIntegrableOn_of_locL2 hf_loc)]
  obtain ⟨N, hsub⟩ := hcompact_ball φ.hasCompactSupport
  rw [heval N φ (hsub.trans Metric.ball_subset_closedBall)]
  refine integral_congr_ae ?_
  filter_upwards [hae_ball N] with x hx
  by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
  · rw [hx (hsub hxφ)]
  · simp [image_eq_zero_of_notMem_tsupport hxφ]

/-- **Remark `\ref{rem:FourierProduct}`(b), local Sobolev algebra `H^s_loc(E)`**
(`arXiv:2302.13772`, Section 3, lines 293–296): for `s > n / 2` and
`u, v ∈ H^s_loc(E)` (`MemDistributionSobolevLoc s`), `u` and `v` are locally `L²`, there exists a
unique localized Fourier product `w` of `u` and `v`, `w ∈ H^s_loc(E)`, and `w` agrees with the
pointwise `L²_loc` product of their local `L²` representatives. -/
theorem rem_fourierProduct_b_sobolev {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s)
    {u v : 𝓓'((⊤ : Opens E), ℂ)}
    (hu : MemDistributionSobolevLoc s u) (hv : MemDistributionSobolevLoc s v) :
    ∃ (fu fv : E → ℂ),
      (∀ K : Set E, IsCompact K → MemLp fu 2 (volume.restrict K)) ∧
      (∀ K : Set E, IsCompact K → MemLp fv 2 (volume.restrict K)) ∧
      u = Distribution.ofFun (⊤ : Opens E) fu volume ⊤ ∧
      v = Distribution.ofFun (⊤ : Opens E) fv volume ⊤ ∧
      (∃! w : 𝓓'((⊤ : Opens E), ℂ), HasLocalFourierProduct u v w) ∧
      HasLocalFourierProduct u v (Distribution.ofFun (⊤ : Opens E) (fun x ↦ fu x * fv x) volume ⊤) ∧
      MemDistributionSobolevLoc s
        (Distribution.ofFun (⊤ : Opens E) (fun x ↦ fu x * fv x) volume ⊤) := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  obtain ⟨fu, hfu_loc, rfl⟩ := exists_locL2_of_memDistributionSobolevLoc hs0 hu
  obtain ⟨fv, hfv_loc, rfl⟩ := exists_locL2_of_memDistributionSobolevLoc hs0 hv
  let w := Distribution.ofFun (⊤ : Opens E) (fun x ↦ fu x * fv x) volume ⊤
  have hw_prod := rem_fourierProduct_b_L2loc hfu_loc hfv_loc
  refine ⟨fu, fv, hfu_loc, hfv_loc, rfl, rfl,
    ⟨w, hw_prod, fun w' hw' ↦ hw'.unique hw_prod⟩, hw_prod, fun φ ↦ ?_⟩
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens E)) (n := ⊤)
    φ.hasCompactSupport (Set.subset_univ _)
  have hcutoff_toLp : ∀ {f : E → ℂ}
      (hf : ∀ K : Set E, IsCompact K → MemLp f 2 (volume.restrict K)),
      realCutoffTempered χ (Distribution.ofFun (⊤ : Opens E) f volume ⊤) =
        ((memLp_cutoff_mul_of_loc hf χ).toLp _ : 𝓢'(E, ℂ)) := fun hf ↦ by
    rw [realCutoffTempered_ofFun_eq hf χ]
    ext η; rw [temperedOfPolyLocInt_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_cutoff_mul_of_loc hf χ).coeFn_toLp] with x hx; simp [hx]
  have hgu_sob : TemperedDistribution.MemSobolev s 2
      ((memLp_cutoff_mul_of_loc hfu_loc χ).toLp _ : 𝓢'(E, ℂ)) := hcutoff_toLp hfu_loc ▸ hu χ
  have hgv_sob : TemperedDistribution.MemSobolev s 2
      ((memLp_cutoff_mul_of_loc hfv_loc χ).toLp _ : 𝓢'(E, ℂ)) := hcutoff_toLp hfv_loc ▸ hv χ
  have hmul_sob := (hgu_sob.mul (by linarith : (Module.finrank ℝ E : ℝ) < 2 * s)
    hgv_sob).smulLeftCLM (toSchwartzComplex φ)
  have hφw_eq : realCutoffTempered φ w =
      TemperedDistribution.smulLeftCLM ℂ (toSchwartzComplex φ : E → ℂ)
        ((hgu_sob.memLp_mul (by linarith)
          ((memLp_cutoff_mul_of_loc hfv_loc χ).toLp _)).toLp _ : 𝓢'(E, ℂ)) := by
    apply TemperedDistribution.toDistribution_injective
    have huv_loc : LocallyIntegrableOn (fun x ↦ fu x * fv x) ((⊤ : Opens E) : Set E) volume :=
      locallyIntegrableOn_univ.mpr <|
        locallyIntegrable_iff.mpr fun K hK ↦ (hfu_loc K hK).integrable_mul (hfv_loc K hK)
    ext ψ
    rw [toDistribution_realCutoffTempered, Distribution.smulLeftCLM_apply,
      Distribution.ofFun_apply huv_loc, TemperedDistribution.toDistribution_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [(hgu_sob.memLp_mul (by linarith)
        ((memLp_cutoff_mul_of_loc hfv_loc χ).toLp _)).coeFn_toLp,
      (memLp_cutoff_mul_of_loc hfu_loc χ).coeFn_toLp,
      (memLp_cutoff_mul_of_loc hfv_loc χ).coeFn_toLp] with x hmul_x hu_x hv_x
    rw [SchwartzMap.smulLeftCLM_apply_apply (toSchwartzComplex φ).hasTemperateGrowth,
      toSchwartzComplex_apply, TestFunction.toSchwartzMapCLM_apply,
      TestFunction.postcompCLM_apply, TestFunction.smulLeftCLM_apply, hmul_x, hu_x, hv_x]
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · simp [hχ1.self_of_nhdsSet _ hx, Complex.real_smul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  exact hφw_eq ▸ hmul_sob

end LocalFourierProduct

/-! ### Localization and Schwartz-multiplier transfer lemmas -/

section FourierLocalizationHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem japaneseBracket_neg_rpow_sub_le (N : ℕ) (x y : E) :
    japaneseBracket (x - y) ^ (-(N : ℝ)) ≤
      (Real.sqrt 2) ^ N * japaneseBracket x ^ (N : ℝ) * japaneseBracket y ^ (-(N : ℝ)) := by
  have h1 : japaneseBracket y ≤ Real.sqrt 2 * japaneseBracket x * japaneseBracket (x - y) := by
    have hadd := japaneseBracket_add_le_two_mul x (-(x - y))
    have hneg : japaneseBracket (-(x - y)) = japaneseBracket (x - y) := by
      rw [japaneseBracket_def, japaneseBracket_def, norm_neg]
    rwa [show x + -(x - y) = y by abel, hneg] at hadd
  have hpow : japaneseBracket y ^ (N : ℝ) ≤
      (Real.sqrt 2 * japaneseBracket x * japaneseBracket (x - y)) ^ (N : ℝ) :=
    Real.rpow_le_rpow (japaneseBracket_pos y).le h1 (Nat.cast_nonneg N)
  rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) (japaneseBracket_pos _).le)
      (japaneseBracket_pos _).le,
    Real.mul_rpow (Real.sqrt_nonneg _) (japaneseBracket_pos _).le,
    Real.rpow_natCast (Real.sqrt 2)] at hpow
  have hpos1 : 0 < japaneseBracket (x - y) ^ (N : ℝ) :=
    Real.rpow_pos_of_pos (japaneseBracket_pos _) _
  have hpos2 : 0 < japaneseBracket y ^ (N : ℝ) :=
    Real.rpow_pos_of_pos (japaneseBracket_pos _) _
  rw [Real.rpow_neg (japaneseBracket_pos _).le, Real.rpow_neg (japaneseBracket_pos _).le,
    inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hpos1 hpos2]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Rapid Japanese-bracket decay bound for a Schwartz function. -/
theorem exists_schwartz_japaneseBracket_bound (f : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x‖ ≤ C * japaneseBracket x ^ (-(N : ℝ)) := by
  refine ⟨2 ^ N * (SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ N 0 f), by positivity,
    fun x ↦ ?_⟩
  have hpos : 0 < japaneseBracket x ^ (N : ℝ) := Real.rpow_pos_of_pos (japaneseBracket_pos x) _
  rw [Real.rpow_neg (japaneseBracket_pos x).le, le_mul_inv_iff₀ hpos]
  have hbr : japaneseBracket x ≤ 1 + ‖x‖ := by
    rw [japaneseBracket_def]; exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [norm_nonneg x]⟩
  have hpow : japaneseBracket x ^ (N : ℝ) ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
    have h1x : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      linarith [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]
    have hmax_pow : (max 1 ‖x‖) ^ N ≤ 1 + ‖x‖ ^ N := by
      rcases le_total (1 : ℝ) ‖x‖ with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg x) N]
    calc japaneseBracket x ^ (N : ℝ) ≤ (1 + ‖x‖) ^ (N : ℝ) :=
          Real.rpow_le_rpow (japaneseBracket_pos x).le hbr (Nat.cast_nonneg N)
      _ = (1 + ‖x‖) ^ N := Real.rpow_natCast _ _
      _ ≤ (2 * max 1 ‖x‖) ^ N := pow_le_pow_left₀ (by positivity) h1x N
      _ = 2 ^ N * (max 1 ‖x‖) ^ N := mul_pow 2 (max 1 ‖x‖) N
      _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := mul_le_mul_of_nonneg_left hmax_pow (by positivity)
  have h0 : ‖f x‖ ≤ SchwartzMap.seminorm ℂ 0 0 f := by simpa using SchwartzMap.le_seminorm ℂ 0 0 f x
  have hN : ‖x‖ ^ N * ‖f x‖ ≤ SchwartzMap.seminorm ℂ N 0 f := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ N 0 f x
  calc ‖f x‖ * japaneseBracket x ^ (N : ℝ) ≤ ‖f x‖ * (2 ^ N * (1 + ‖x‖ ^ N)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 ^ N * (‖f x‖ + ‖x‖ ^ N * ‖f x‖) := by ring
    _ ≤ _ := by gcongr

private theorem fourier_smulLeftCLM_temperedOfPolyLocInt {f : E → ℂ} (hf : IsPolyLocInt f)
    (ψ : 𝓢(E, ℂ)) :
    ∃ (hF : IsPolyLocInt (fun η : E ↦ ∫ ξ : E, (𝓕 ψ : 𝓢(E, ℂ)) (η - ξ) * f ξ)),
      FourierTransform.fourier (TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ)
        (FourierTransform.fourierInv (temperedOfPolyLocInt f hf))) =
        temperedOfPolyLocInt (fun η : E ↦ ∫ ξ : E, (𝓕 ψ : 𝓢(E, ℂ)) (η - ξ) * f ξ) hF := by
  have hf_meas : AEStronglyMeasurable f volume := hf.1
  obtain ⟨N, hf_int⟩ := hf.2
  obtain ⟨Cψ, hCψ_nn, hCψ⟩ := exists_schwartz_japaneseBracket_bound (𝓕 ψ : 𝓢(E, ℂ)) N
  let F : E → ℂ := fun η ↦ ∫ ξ : E, (𝓕 ψ : 𝓢(E, ℂ)) (η - ξ) * f ξ
  have hF_bound : ∀ η : E, Integrable (fun ξ : E ↦ (𝓕 ψ : 𝓢(E, ℂ)) (η - ξ) * f ξ) volume ∧
      ‖F η‖ ≤ (Cψ * (Real.sqrt 2) ^ N * ∫ ξ : E, ‖f ξ‖ * japaneseBracket ξ ^ (-(N : ℝ))) *
        japaneseBracket η ^ (N : ℝ) := fun η ↦ by
    have hdom : Integrable (fun ξ : E ↦
        (Cψ * (Real.sqrt 2) ^ N * japaneseBracket η ^ (N : ℝ)) *
          (‖f ξ‖ * japaneseBracket ξ ^ (-(N : ℝ)))) volume := hf_int.const_mul _
    have hint : Integrable (fun ξ : E ↦ (𝓕 ψ : 𝓢(E, ℂ)) (η - ξ) * f ξ) volume :=
      hdom.mono' (((𝓕 ψ : 𝓢(E,
        ℂ)).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf_meas) (Filter.Eventually.of_forall fun ξ ↦ by
        rw [norm_mul]
        calc ‖(𝓕 ψ : 𝓢(E, ℂ)) (η - ξ)‖ * ‖f ξ‖
            ≤ (Cψ * japaneseBracket (η - ξ) ^ (-(N : ℝ))) * ‖f ξ‖ :=
              mul_le_mul_of_nonneg_right (hCψ (η - ξ)) (norm_nonneg _)
          _ ≤ (Cψ * ((Real.sqrt 2) ^ N * japaneseBracket η ^ (N : ℝ) *
                japaneseBracket ξ ^ (-(N : ℝ)))) * ‖f ξ‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (japaneseBracket_neg_rpow_sub_le N η ξ) hCψ_nn)
                (norm_nonneg _)
          _ = _ := by ring)
    refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
    calc ∫ ξ : E, ‖(𝓕 ψ : 𝓢(E, ℂ)) (η - ξ) * f ξ‖
        ≤ ∫ ξ : E, (Cψ * (Real.sqrt 2) ^ N * japaneseBracket η ^ (N : ℝ)) *
            (‖f ξ‖ * japaneseBracket ξ ^ (-(N : ℝ))) :=
          integral_mono hint.norm hdom fun ξ ↦ by
            rw [norm_mul]
            calc ‖(𝓕 ψ : 𝓢(E, ℂ)) (η - ξ)‖ * ‖f ξ‖
                ≤ (Cψ * japaneseBracket (η - ξ) ^ (-(N : ℝ))) * ‖f ξ‖ :=
                  mul_le_mul_of_nonneg_right (hCψ (η - ξ)) (norm_nonneg _)
              _ ≤ (Cψ * ((Real.sqrt 2) ^ N * japaneseBracket η ^ (N : ℝ) *
                    japaneseBracket ξ ^ (-(N : ℝ)))) * ‖f ξ‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (japaneseBracket_neg_rpow_sub_le N η ξ) hCψ_nn)
                    (norm_nonneg _)
              _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; ring
  have hF_meas : AEStronglyMeasurable F volume :=
    ((((𝓕 ψ : 𝓢(E, ℂ)).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hf_meas.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).integral_prod_right')
  let d : ℕ := Module.finrank ℝ E
  have hF_poly : IsPolyLocInt F := by
    refine ⟨hF_meas, N + d + 1, ?_⟩
    have hbr_int : Integrable (fun η : E ↦ japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))) volume :=
      integrable_japaneseBracket_rpow (by push_cast; linarith)
    refine (hbr_int.const_mul (Cψ * (Real.sqrt 2) ^ N *
      ∫ ξ : E, ‖f ξ‖ * japaneseBracket ξ ^ (-(N : ℝ)))).mono'
      (hF_meas.norm.mul (continuous_japaneseBracket.rpow_const
        (fun _ ↦ Or.inl (japaneseBracket_pos _).ne')).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos _).le _))]
    calc ‖F η‖ * japaneseBracket η ^ (-((N + d + 1 : ℕ) : ℝ))
        ≤ ((Cψ * (Real.sqrt 2) ^ N * ∫ ξ : E, ‖f ξ‖ * japaneseBracket ξ ^ (-(N : ℝ))) *
            japaneseBracket η ^ (N : ℝ)) * japaneseBracket η ^ (-((N + d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hF_bound η).2 (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      _ = _ := by
          rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos η)]; congr 2; push_cast; ring
  refine ⟨hF_poly, ?_⟩
  ext h
  rw [TemperedDistribution.fourier_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.fourierInv_apply, temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply]
  have hconv_h : ∀ ξ : E,
      (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ) (𝓕 h : 𝓢(E, ℂ))) : 𝓢(E, ℂ)) ξ =
        ∫ η : E, (𝓕 ψ : 𝓢(E, ℂ)) (η - ξ) * h η := fun ξ ↦ by
    rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, SchwartzMap.fourier_smulLeftCLM_apply]
    have heq : (fun t : E ↦ (𝓕 ψ : 𝓢(E, ℂ)) t • (𝓕 (𝓕 h : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) (-ξ - t)) =
        fun t : E ↦ (𝓕 ψ : 𝓢(E, ℂ)) t * h (t + ξ) := funext fun t ↦ by
      have hinv : (𝓕 (𝓕 h : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) (-ξ - t) = h (t + ξ) := by
        rw [show -ξ - t = -(t + ξ) by abel, ← SchwartzMap.fourierInv_apply_eq_fourier_neg,
          FourierPair.fourierInv_fourier_eq]
      rw [smul_eq_mul, hinv]
    rw [heq]
    simpa [sub_add_cancel] using
      (integral_sub_right_eq_self (μ := (volume : Measure E))
        (fun t : E ↦ (𝓕 ψ : 𝓢(E, ℂ)) t * h (t + ξ)) ξ).symm
  simp_rw [hconv_h, ← integral_mul_const]
  obtain ⟨Ch, hCh_nn, hCh⟩ := exists_schwartz_japaneseBracket_bound h (N + d + 1)
  have hswap_int : Integrable (fun p : E × E ↦
      (𝓕 ψ : 𝓢(E, ℂ)) (p.2 - p.1) * h p.2 * f p.1) (volume.prod volume) := by
    have hbr_int : Integrable (fun η : E ↦ japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))) volume :=
      integrable_japaneseBracket_rpow (by push_cast; linarith)
    refine ((hf_int.mul_prod hbr_int).const_mul (Cψ * (Real.sqrt 2) ^ N * Ch)).mono'
      (((((𝓕 ψ : 𝓢(E,
        ℂ)).continuous.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
        (h.continuous.comp continuous_snd).aestronglyMeasurable)).mul
        (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
      (Filter.Eventually.of_forall fun ⟨ξ, η⟩ ↦ ?_)
    rw [norm_mul, norm_mul]
    have h1 := hCψ (η - ξ)
    have h2 := japaneseBracket_neg_rpow_sub_le N η ξ
    have h3 := hCh η
    have h4 : japaneseBracket η ^ (N : ℝ) * japaneseBracket η ^ (-((N + d + 1 : ℕ) : ℝ)) =
        japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add (japaneseBracket_pos η)]; congr 1; push_cast; ring
    have h5 : ‖(𝓕 ψ : 𝓢(E, ℂ)) (η - ξ)‖ * ‖h η‖ ≤
        Cψ * (Real.sqrt 2) ^ N * Ch * japaneseBracket ξ ^ (-(N : ℝ)) *
          japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) := by
      calc ‖(𝓕 ψ : 𝓢(E, ℂ)) (η - ξ)‖ * ‖h η‖
          ≤ (Cψ * ((Real.sqrt 2) ^ N * japaneseBracket η ^ (N : ℝ) *
              japaneseBracket ξ ^ (-(N : ℝ)))) * (Ch * japaneseBracket η ^ (-((N + d +
                1 : ℕ) : ℝ))) :=
            mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 hCψ_nn)) h3 (norm_nonneg _)
              (mul_nonneg hCψ_nn (mul_nonneg (mul_nonneg (by positivity)
                (Real.rpow_nonneg (japaneseBracket_pos _).le _))
                (Real.rpow_nonneg (japaneseBracket_pos _).le _)))
        _ = Cψ * (Real.sqrt 2) ^ N * Ch * japaneseBracket ξ ^ (-(N : ℝ)) *
              (japaneseBracket η ^ (N : ℝ) * japaneseBracket η ^ (-((N + d + 1 : ℕ) : ℝ))) := by
                ring
        _ = _ := by rw [h4]
    calc ‖(𝓕 ψ : 𝓢(E, ℂ)) (η - ξ)‖ * ‖h η‖ * ‖f ξ‖
        ≤ (Cψ * (Real.sqrt 2) ^ N * Ch * japaneseBracket ξ ^ (-(N : ℝ)) *
            japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))) * ‖f ξ‖ :=
          mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
      _ = _ := by ring
  rw [integral_integral_swap hswap_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Embed a real-valued compactly supported test function into complex-valued test functions. -/
def toComplexTF (χ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM χ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem toComplexTF_def (χ : 𝓓((⊤ : Opens E), ℝ)) :
    toComplexTF χ = TestFunction.postcompCLM Complex.ofRealCLM χ := by
  unfold toComplexTF; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem toComplexTF_apply (χ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    (toComplexTF χ : E → ℂ) x = (χ x : ℂ) := by
  rw [toComplexTF_def]
  exact congrFun (TestFunction.postcompCLM_apply Complex.ofRealCLM χ) x

/-- The Fourier transform of a cutoff distribution `χ u` is represented by `u.localFourier`. -/
theorem fourier_cutoffToTempered_eq_localFourier (χ : 𝓓((⊤ : Opens E), ℝ))
    (T : 𝓓'((⊤ : Opens E), ℂ)) :
    ∃ hloc : IsPolyLocInt (T.localFourier (toComplexTF χ)),
      FourierTransform.fourier (realCutoffTempered χ T) =
        temperedOfPolyLocInt (T.localFourier (toComplexTF χ)) hloc := by
  let χC : 𝓓((⊤ : Opens E), ℂ) := toComplexTF χ
  obtain ⟨s, hs⟩ := Distribution.exists_memSobolev_cutoffTempered T χC
  have hG : MemLp (fun η ↦ (1 + ‖η‖ ^ 2) ^ (s / 2) • T.localFourier χC η) 2 volume :=
    Distribution.memSobolev_cutoffTempered_iff.mp hs
  let d : ℕ := Module.finrank ℝ E
  let N : ℕ := Nat.ceil (max (-s) 0) + d + 1
  have hloc : IsPolyLocInt (T.localFourier χC) := by
    refine ⟨(T.continuous_localFourier χC).aestronglyMeasurable, N, ?_⟩
    have hpos1 : ∀ ξ : E, (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := fun _ ↦ by positivity
    have hcont_w : Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ ((-s) / 2)) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦ Or.inl (hpos1 ξ).ne'
    have hcont_wt : Continuous (fun ξ : E ↦
        (1 + ‖ξ‖ ^ 2) ^ ((-s) / 2) * japaneseBracket ξ ^ (-(N : ℝ))) :=
      hcont_w.mul (continuous_japaneseBracket.rpow_const fun ξ ↦ Or.inl (japaneseBracket_pos ξ).ne')
    have hwt : MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ ((-s) / 2) * japaneseBracket ξ ^ (-(N : ℝ)))
        2 volume := by
      have hsq : Integrable (fun ξ : E ↦ japaneseBracket ξ ^ (-((d + 1 : ℕ) : ℝ))) volume :=
        integrable_japaneseBracket_rpow (by push_cast; linarith)
      refine (memLp_two_iff_integrable_sq hcont_wt.aestronglyMeasurable).mpr
        (hsq.mono' (hcont_wt.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← japaneseBracket_rpow_eq ξ (-s),
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (japaneseBracket_pos ξ).le,
        ← Real.rpow_mul (japaneseBracket_pos ξ).le, ← Real.rpow_add (japaneseBracket_pos ξ)]
      refine Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) ?_
      have hle : -s ≤ (Nat.ceil (max (-s) 0) : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      dsimp only [N]; push_cast; linarith
    refine (hwt.integrable_mul hG.norm).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [Pi.mul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hpos1 ξ).le _)]
    rw [mul_assoc, mul_left_comm (japaneseBracket ξ ^ (-(N : ℝ))), ← mul_assoc,
      ← Real.rpow_add (hpos1 ξ), show (-s) / 2 + s / 2 = 0 by ring, Real.rpow_zero, one_mul,
      mul_comm]
  refine ⟨hloc, TemperedDistribution.ext_real fun ψ hψ ↦ ?_⟩
  have hψC : HasCompactSupport (ψ.postcompCLM Complex.ofRealCLM) :=
    hψ.comp_left Complex.ofReal_zero
  change FourierTransform.fourier (T.cutoffTempered χC) (ψ.postcompCLM Complex.ofRealCLM) =
    temperedOfPolyLocInt (T.localFourier χC) hloc (ψ.postcompCLM Complex.ofRealCLM)
  rw [Distribution.fourier_cutoffTempered_apply T χC hψC, temperedOfPolyLocInt_apply]
  simp only [smul_eq_mul]

/-- Multiplying a Fourier product pair by a Schwartz function `ψ` yields a Fourier product
equal to `ψ^2 * w`. -/
theorem smulLeftCLM_hasFourierProduct {u v w : 𝓢'(E, ℂ)} {fu fv fw : E → ℂ}
    (hfu : IsPolyLocInt fu) (hfv : IsPolyLocInt fv) (hfw : IsPolyLocInt fw)
    (h𝓕u : FourierTransform.fourier u = temperedOfPolyLocInt fu hfu)
    (h𝓕v : FourierTransform.fourier v = temperedOfPolyLocInt fv hfv)
    (h𝓕w : FourierTransform.fourier w = temperedOfPolyLocInt fw hfw)
    (hconv : ∀ᵐ ζ ∂volume, Integrable (fun η : E ↦ fu (ζ - η) * fv η) volume ∧
      fw ζ = ∫ η : E, fu (ζ - η) * fv η)
    (habs : ∃ N : ℕ, Integrable (fun ζ : E ↦
      (∫ η : E, ‖fu (ζ - η) * fv η‖) * japaneseBracket ζ ^ (-(N : ℝ))) volume)
    (ψ : 𝓢(E, ℂ)) :
    HasFourierProduct
      (TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ) u)
      (TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ) v)
      (TemperedDistribution.smulLeftCLM ℂ (fun x ↦ ψ x * ψ x) w) := by
  have hu_inv : u = FourierTransform.fourierInv (temperedOfPolyLocInt fu hfu) := by
    rw [← h𝓕u, FourierPair.fourierInv_fourier_eq]
  have hv_inv : v = FourierTransform.fourierInv (temperedOfPolyLocInt fv hfv) := by
    rw [← h𝓕v, FourierPair.fourierInv_fourier_eq]
  have hw_inv : w = FourierTransform.fourierInv (temperedOfPolyLocInt fw hfw) := by
    rw [← h𝓕w, FourierPair.fourierInv_fourier_eq]
  let ψ2 : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (ψ : E → ℂ) ψ
  have hψ2_coe : (ψ2 : E → ℂ) = fun x ↦ ψ x * ψ x := funext fun x ↦
    SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth ψ x
  obtain ⟨hFu, h𝓕uψ⟩ := fourier_smulLeftCLM_temperedOfPolyLocInt hfu ψ
  obtain ⟨hFv, h𝓕vψ⟩ := fourier_smulLeftCLM_temperedOfPolyLocInt hfv ψ
  obtain ⟨hFw, h𝓕wψ⟩ := fourier_smulLeftCLM_temperedOfPolyLocInt hfw ψ2
  rw [← hu_inv] at h𝓕uψ; rw [← hv_inv] at h𝓕vψ; rw [← hw_inv, hψ2_coe] at h𝓕wψ
  refine ⟨_, _, _, hFu, hFv, hFw, h𝓕uψ, h𝓕vψ, ?_, h𝓕wψ⟩
  obtain ⟨N, habs_int⟩ := habs
  let d : ℕ := Module.finrank ℝ E
  let H : E → ℂ := (𝓕 ψ : 𝓢(E, ℂ))
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_schwartz_japaneseBracket_bound (𝓕 ψ : 𝓢(E, ℂ)) N
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_schwartz_japaneseBracket_bound (𝓕 ψ : 𝓢(E, ℂ)) (N + d + 1)
  have hbr_int : Integrable (fun x : E ↦ japaneseBracket x ^ (-((d + 1 : ℕ) : ℝ))) volume :=
    integrable_japaneseBracket_rpow (by push_cast; linarith)
  have hconvH_le : ∀ γ : E,
      (∫⁻ t : E, ‖H (γ - t)‖ₑ * ‖H t‖ₑ) ≤
        ENNReal.ofReal (C₁ * C₂ * (Real.sqrt 2) ^ N *
          (∫ t : E, japaneseBracket t ^ (-((d + 1 : ℕ) : ℝ))) *
          japaneseBracket γ ^ (-(N : ℝ))) := fun γ ↦ by
    have hpt : ∀ t : E, ‖H (γ - t)‖ * ‖H t‖ ≤
        (C₁ * C₂ * (Real.sqrt 2) ^ N * japaneseBracket γ ^ (-(N : ℝ))) *
          japaneseBracket t ^ (-((d + 1 : ℕ) : ℝ)) := fun t ↦ by
      have hpeet : japaneseBracket (γ - t) ^ (-(N : ℝ)) ≤
          (Real.sqrt 2) ^ N * japaneseBracket t ^ (N : ℝ) * japaneseBracket γ ^ (-(N : ℝ)) := by
        have h := japaneseBracket_neg_rpow_sub_le N t γ
        have hneg : japaneseBracket (t - γ) = japaneseBracket (γ - t) := by
          rw [japaneseBracket_def, japaneseBracket_def, norm_sub_rev]
        rwa [hneg] at h
      have h1 : ‖H (γ - t)‖ ≤ C₁ * ((Real.sqrt 2) ^ N * japaneseBracket t ^ (N : ℝ) *
          japaneseBracket γ ^ (-(N : ℝ))) :=
        (hC₁ (γ - t)).trans (mul_le_mul_of_nonneg_left hpeet hC₁_nn)
      have h2 := hC₂ t
      have h3 : japaneseBracket t ^ (N : ℝ) * japaneseBracket t ^ (-((N + d + 1 : ℕ) : ℝ)) =
          japaneseBracket t ^ (-((d + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add (japaneseBracket_pos t)]; congr 1; push_cast; ring
      have h1nn : 0 ≤ C₁ * ((Real.sqrt 2) ^ N * japaneseBracket t ^ (N : ℝ) *
          japaneseBracket γ ^ (-(N : ℝ))) :=
        mul_nonneg hC₁_nn (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (japaneseBracket_pos _).le _))
          (Real.rpow_nonneg (japaneseBracket_pos _).le _))
      calc ‖H (γ - t)‖ * ‖H t‖
          ≤ (C₁ * ((Real.sqrt 2) ^ N * japaneseBracket t ^ (N : ℝ) *
              japaneseBracket γ ^ (-(N : ℝ)))) *
            (C₂ * japaneseBracket t ^ (-((N + d + 1 : ℕ) : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) h1nn
        _ = (C₁ * C₂ * (Real.sqrt 2) ^ N * japaneseBracket γ ^ (-(N : ℝ))) *
              (japaneseBracket t ^ (N : ℝ) * japaneseBracket t ^ (-((N + d + 1 : ℕ) : ℝ))) := by
                ring
        _ = _ := by rw [h3]
    calc ∫⁻ t : E, ‖H (γ - t)‖ₑ * ‖H t‖ₑ
        ≤ ∫⁻ t : E, ENNReal.ofReal ((C₁ * C₂ * (Real.sqrt 2) ^ N *
            japaneseBracket γ ^ (-(N : ℝ))) * japaneseBracket t ^ (-((d + 1 : ℕ) : ℝ))) := by
          refine lintegral_mono fun t ↦ ?_
          rw [← eNorm_mul, ← ofReal_norm, norm_mul]
          exact ENNReal.ofReal_le_ofReal (hpt t)
      _ = ENNReal.ofReal (∫ t : E, (C₁ * C₂ * (Real.sqrt 2) ^ N *
            japaneseBracket γ ^ (-(N : ℝ))) * japaneseBracket t ^ (-((d + 1 : ℕ) : ℝ))) :=
          (ofReal_integral_eq_lintegral_ofReal (hbr_int.const_mul _)
            (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
              (mul_nonneg hC₁_nn hC₂_nn) (by positivity))
              (Real.rpow_nonneg (japaneseBracket_pos _).le _))
              (Real.rpow_nonneg (japaneseBracket_pos _).le _))).symm
      _ = _ := by rw [integral_const_mul]; congr 1; ring
  have hlabs_fin : (∫⁻ ζ : E, (∫⁻ β : E, ‖fu (ζ - β) * fv β‖ₑ) *
      ENNReal.ofReal (japaneseBracket ζ ^ (-(N : ℝ)))) < ⊤ := by
    have hae : (fun ζ : E ↦ (∫⁻ β : E, ‖fu (ζ - β) * fv β‖ₑ) *
          ENNReal.ofReal (japaneseBracket ζ ^ (-(N : ℝ)))) =ᵐ[volume]
        fun ζ : E ↦ ENNReal.ofReal ((∫ β : E, ‖fu (ζ - β) * fv β‖) *
          japaneseBracket ζ ^ (-(N : ℝ))) := by
      filter_upwards [hconv] with ζ hζ
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hζ.1,
        ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal habs_int
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (Real.rpow_nonneg (japaneseBracket_pos _).le _))]
    exact ENNReal.ofReal_lt_top
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  let K : ℝ := C₁ * C₂ * (Real.sqrt 2) ^ N *
    (∫ t : E, japaneseBracket t ^ (-((d + 1 : ℕ) : ℝ))) *
    ((Real.sqrt 2) ^ N * japaneseBracket ξ ^ (N : ℝ))
  have hK_nn : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₁_nn hC₂_nn) (by positivity))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (japaneseBracket_pos _).le _))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (japaneseBracket_pos _).le _))
  have hfu_m := hfu.1
  have hfv_m := hfv.1
  have h3_meas : AEStronglyMeasurable (fun p : E × (E × E) ↦
      H (ξ - p.1 - p.2.1) * fu p.2.1 * (H (p.1 - p.2.2) * fv p.2.2))
      (volume.prod (volume.prod volume)) := by
    have h1 : AEStronglyMeasurable (fun p : E × (E × E) ↦ H (ξ - p.1 - p.2.1))
        (volume.prod (volume.prod volume)) :=
      ((𝓕 ψ : 𝓢(E, ℂ)).continuous.comp
        ((continuous_const.sub continuous_fst).sub
          (continuous_fst.comp continuous_snd))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : E × (E × E) ↦ H (p.1 - p.2.2))
        (volume.prod (volume.prod volume)) :=
      ((𝓕 ψ : 𝓢(E, ℂ)).continuous.comp
        (continuous_fst.sub (continuous_snd.comp continuous_snd))).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : E × (E × E) ↦ fu p.2.1)
        (volume.prod (volume.prod volume)) :=
      hfu_m.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
    have h4 : AEStronglyMeasurable (fun p : E × (E × E) ↦ fv p.2.2)
        (volume.prod (volume.prod volume)) :=
      hfv_m.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
    exact (h1.mul h3).mul (h2.mul h4)
  have h3_int : Integrable (fun p : E × (E × E) ↦
      H (ξ - p.1 - p.2.1) * fu p.2.1 * (H (p.1 - p.2.2) * fv p.2.2))
      (volume.prod (volume.prod volume)) := by
    refine ⟨h3_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ h3_meas.eNorm]
    have hswap1 : (∫⁻ η : E, ∫⁻ q : E × E,
          ‖H (ξ - η - q.1) * fu q.1 * (H (η - q.2) * fv q.2)‖ₑ ∂(volume.prod volume)) =
        ∫⁻ q : E × E, (∫⁻ η : E,
          ‖H (ξ - η - q.1) * fu q.1 * (H (η - q.2) * fv q.2)‖ₑ) ∂(volume.prod volume) :=
      lintegral_lintegral_swap h3_meas.eNorm
    rw [hswap1]
    have hinner : ∀ q : E × E,
        (∫⁻ η : E, ‖H (ξ - η - q.1) * fu q.1 * (H (η - q.2) * fv q.2)‖ₑ) ≤
          ENNReal.ofReal K * (‖fu q.1 * fv q.2‖ₑ *
            ENNReal.ofReal (japaneseBracket (q.1 + q.2) ^ (-(N : ℝ)))) := fun ⟨α, β⟩ ↦ by
      have hfactor : ∀ η : E,
          ‖H (ξ - η - α) * fu α * (H (η - β) * fv β)‖ₑ =
            ‖fu α * fv β‖ₑ * (‖H ((ξ - (α + β)) - (η - β))‖ₑ * ‖H (η - β)‖ₑ) := fun η ↦ by
        rw [show (ξ - (α + β)) - (η - β) = ξ - η - α by abel]
        simp only [eNorm_mul]; ring
      simp_rw [hfactor]
      have hmeas_η : AEMeasurable
          (fun η : E ↦ ‖H ((ξ - (α + β)) - (η - β))‖ₑ * ‖H (η - β)‖ₑ) volume :=
        (((𝓕 ψ : 𝓢(E, ℂ)).continuous.comp
          (continuous_const.sub (continuous_id.sub continuous_const))).eNorm.aemeasurable.mul
        ((𝓕 ψ : 𝓢(E, ℂ)).continuous.comp
          (continuous_id.sub continuous_const)).eNorm.aemeasurable)
      rw [lintegral_const_mul'' _ hmeas_η]
      rw [lintegral_sub_right_eq_self (fun t : E ↦ ‖H ((ξ - (α + β)) - t)‖ₑ * ‖H t‖ₑ) β]
      refine (mul_le_mul_of_nonneg_left (hconvH_le (ξ - (α + β))) zero_le).trans ?_
      have hpeet := japaneseBracket_neg_rpow_sub_le N ξ (α + β)
      have hle_K : C₁ * C₂ * (Real.sqrt 2) ^ N *
          (∫ t : E, japaneseBracket t ^ (-((d + 1 : ℕ) : ℝ))) *
          japaneseBracket (ξ - (α + β)) ^ (-(N : ℝ)) ≤
          K * japaneseBracket (α + β) ^ (-(N : ℝ)) := by
        dsimp [K]
        rw [mul_assoc (C₁ * C₂ * (Real.sqrt 2) ^ N *
          ∫ t : E, japaneseBracket t ^ (-((d + 1 : ℕ) : ℝ)))]
        exact mul_le_mul_of_nonneg_left hpeet (mul_nonneg (mul_nonneg (mul_nonneg hC₁_nn hC₂_nn)
          (by positivity)) (integral_nonneg fun _ ↦ Real.rpow_nonneg (japaneseBracket_pos _).le _))
      calc ‖fu α * fv β‖ₑ * ENNReal.ofReal (C₁ * C₂ * (Real.sqrt 2) ^ N *
              (∫ t : E, japaneseBracket t ^ (-((d + 1 : ℕ) : ℝ))) *
              japaneseBracket (ξ - (α + β)) ^ (-(N : ℝ)))
          ≤ ‖fu α * fv β‖ₑ * ENNReal.ofReal (K * japaneseBracket (α + β) ^ (-(N : ℝ))) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle_K) zero_le
        _ = ENNReal.ofReal K * (‖fu α * fv β‖ₑ *
              ENNReal.ofReal (japaneseBracket (α + β) ^ (-(N : ℝ)))) := by
            rw [ENNReal.ofReal_mul hK_nn]; ring
    have hprod_meas : AEMeasurable (fun q : E × E ↦
        ‖fu q.1 * fv q.2‖ₑ * ENNReal.ofReal (japaneseBracket (q.1 + q.2) ^ (-(N : ℝ))))
        (volume.prod volume) :=
      ((hfu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hfv_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).eNorm.mul
        ((ENNReal.continuous_ofReal.comp (continuous_japaneseBracket.comp
          (continuous_fst.add continuous_snd) |>.rpow_const
          (fun _ ↦ Or.inl (japaneseBracket_pos _).ne'))).aemeasurable)
    calc (∫⁻ q : E × E, (∫⁻ η : E,
            ‖H (ξ - η - q.1) * fu q.1 * (H (η - q.2) * fv q.2)‖ₑ) ∂(volume.prod volume))
        ≤ ∫⁻ q : E × E, ENNReal.ofReal K * (‖fu q.1 * fv q.2‖ₑ *
            ENNReal.ofReal (japaneseBracket (q.1 + q.2) ^ (-(N : ℝ)))) ∂(volume.prod volume) :=
          lintegral_mono hinner
      _ = ENNReal.ofReal K * ∫⁻ q : E × E, ‖fu q.1 * fv q.2‖ₑ *
            ENNReal.ofReal (japaneseBracket (q.1 + q.2) ^ (-(N : ℝ))) ∂(volume.prod volume) :=
          lintegral_const_mul'' _ hprod_meas
      _ = ENNReal.ofReal K * ∫⁻ β : E, ∫⁻ α : E, ‖fu α * fv β‖ₑ *
            ENNReal.ofReal (japaneseBracket (α + β) ^ (-(N : ℝ))) := by
          rw [lintegral_prod _ hprod_meas, lintegral_lintegral_swap hprod_meas]
      _ = ENNReal.ofReal K * ∫⁻ β : E, ∫⁻ ζ : E, ‖fu (ζ - β) * fv β‖ₑ *
            ENNReal.ofReal (japaneseBracket ζ ^ (-(N : ℝ))) := by
          congr 1; refine lintegral_congr fun β ↦ ?_
          simpa [add_sub_cancel_right] using
            lintegral_add_right_eq_self (fun ζ : E ↦ ‖fu (ζ - β) * fv β‖ₑ *
              ENNReal.ofReal (japaneseBracket ζ ^ (-(N : ℝ)))) β
      _ = ENNReal.ofReal K * ∫⁻ ζ : E, (∫⁻ β : E, ‖fu (ζ - β) * fv β‖ₑ) *
            ENNReal.ofReal (japaneseBracket ζ ^ (-(N : ℝ))) := by
          congr 1
          have hm2 : AEMeasurable (fun p : E × E ↦ ‖fu (p.2 - p.1) * fv p.1‖ₑ *
              ENNReal.ofReal (japaneseBracket p.2 ^ (-(N : ℝ)))) (volume.prod volume) := by
            let fsh : E × E → E × E := fun p ↦ (p.2 - p.1, p.1)
            have hfsh_m : Measurable fsh :=
              (measurable_snd.sub measurable_fst).prodMk measurable_fst
            have hmp : MeasurePreserving fsh (volume.prod volume) (volume.prod volume) := by
              refine ⟨hfsh_m, ?_⟩; ext s hs
              rw [Measure.map_apply hfsh_m hs, Measure.prod_apply (hfsh_m hs)]
              have h1 : ∀ y : E, volume (Prod.mk y ⁻¹' (fsh ⁻¹' s)) =
                  volume (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)) := fun y ↦ by
                rw [show Prod.mk y ⁻¹' (fsh ⁻¹' s) =
                  (fun z ↦ z - y) ⁻¹' (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)) by
                    ext z; simp [fsh]]
                exact (measurePreserving_sub_right volume y).measure_preimage
                  ((measurable_swap.comp measurable_prodMk_left) hs).nullMeasurableSet
              simp_rw [h1]
              rw [← Measure.prod_apply (measurable_swap hs), ← Measure.map_apply measurable_swap hs,
                Measure.prod_swap]
            exact (((hfu_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
              (hfv_m.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd)).eNorm.comp_quasiMeasurePreserving
              hmp.quasiMeasurePreserving).mul
              ((ENNReal.continuous_ofReal.comp ((continuous_japaneseBracket.comp
                continuous_snd).rpow_const
                (fun _ ↦ Or.inl (japaneseBracket_pos _).ne'))).aemeasurable)
          rw [lintegral_lintegral_swap hm2]
          refine lintegral_congr fun ζ ↦ lintegral_mul_const'' _ ?_
          have hsub_mp : MeasurePreserving (fun β : E ↦ ζ - β) volume volume := by
            have := (measurePreserving_add_left volume ζ).comp
              (Measure.measurePreserving_neg volume)
            simpa [Function.comp_def, sub_eq_add_neg] using this
          exact ((hfu_m.comp_quasiMeasurePreserving hsub_mp.quasiMeasurePreserving).mul hfv_m).eNorm
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlabs_fin
  have hprod_mul : ∀ η : E,
      (∫ α : E, H (ξ - η - α) * fu α) * (∫ β : E, H (η - β) * fv β) =
        ∫ q : E × E, H (ξ - η - q.1) * fu q.1 * (H (η - q.2) * fv q.2) ∂(volume.prod volume) :=
    fun η ↦ (MeasureTheory.integral_prod_mul (fun α : E ↦ H (ξ - η - α) * fu α)
      (fun β : E ↦ H (η - β) * fv β)).symm
  refine ⟨?_, ?_⟩
  · simpa only [← hprod_mul] using h3_int.integral_prod_left
  · change _ = ∫ η : E, (∫ α : E, H (ξ - η - α) * fu α) * (∫ β : E, H (η - β) * fv β)
    simp_rw [hprod_mul]
    rw [integral_integral_swap h3_int]
    have hη_eval : ∀ q : E × E,
        (∫ η : E, H (ξ - η - q.1) * fu q.1 * (H (η - q.2) * fv q.2)) =
          (𝓕 ψ2 : 𝓢(E, ℂ)) (ξ - (q.1 + q.2)) * (fu q.1 * fv q.2) := fun ⟨α, β⟩ ↦ by
      have h1 : (fun η : E ↦ H (ξ - η - α) * fu α * (H (η - β) * fv β)) =
          fun η : E ↦ (H (η - β) * H ((ξ - (α + β)) - (η - β))) * (fu α * fv β) :=
        funext fun η ↦ by rw [show (ξ - (α + β)) - (η - β) = ξ - η - α by abel]; ring
      rw [h1, integral_mul_const,
        integral_sub_right_eq_self (fun t : E ↦ H t * H ((ξ - (α + β)) - t)) β]
      congr 1
      simpa [ψ2, H, smul_eq_mul] using
        (SchwartzMap.fourier_smulLeftCLM_apply ψ ψ (ξ - (α + β))).symm
    have h2_int : Integrable (fun q : E × E ↦
        (𝓕 ψ2 : 𝓢(E, ℂ)) (ξ - (q.1 + q.2)) * (fu q.1 * fv q.2)) (volume.prod volume) := by
      simpa only [hη_eval] using h3_int.integral_prod_right
    simp_rw [hη_eval]
    rw [MeasureTheory.integral_prod_symm _ h2_int]
    have hshift : (∫ β : E, ∫ α : E, (𝓕 ψ2 : 𝓢(E, ℂ)) (ξ - (α + β)) * (fu α * fv β)) =
        ∫ β : E, ∫ ζ : E, (𝓕 ψ2 : 𝓢(E, ℂ)) (ξ - ζ) * (fu (ζ - β) * fv β) :=
      integral_congr_ae (Filter.Eventually.of_forall fun β ↦ by
        simpa [add_sub_cancel_right] using
          integral_add_right_eq_self (fun ζ : E ↦
            (𝓕 ψ2 : 𝓢(E, ℂ)) (ξ - ζ) * (fu (ζ - β) * fv β)) β)
    rw [hshift]
    have h2_int' : Integrable (fun p : E × E ↦
        (𝓕 ψ2 : 𝓢(E, ℂ)) (ξ - p.2) * (fu (p.2 - p.1) * fv p.1)) (volume.prod volume) := by
      let e : E × E ≃ᵐ E × E :=
        ⟨⟨fun p ↦ (p.2 - p.1, p.1), fun q ↦ (q.2, q.1 + q.2), fun _ ↦ by simp, fun _ ↦ by simp⟩,
          (measurable_snd.sub measurable_fst).prodMk measurable_fst,
          measurable_snd.prodMk (measurable_fst.add measurable_snd)⟩
      have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
        refine ⟨e.measurable, ?_⟩; ext s hs
        rw [Measure.map_apply e.measurable hs, Measure.prod_apply (e.measurable hs)]
        have h1 : ∀ y : E, volume (Prod.mk y ⁻¹' (e ⁻¹' s)) =
            volume (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)) := fun y ↦ by
          rw [show Prod.mk y ⁻¹' (e ⁻¹' s) = (fun z ↦ z - y) ⁻¹' (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s))
            by ext z; simp [e]]
          exact (measurePreserving_sub_right volume y).measure_preimage
            ((measurable_swap.comp measurable_prodMk_left) hs).nullMeasurableSet
        simp_rw [h1]
        rw [← Measure.prod_apply (measurable_swap hs), ← Measure.map_apply measurable_swap hs,
          Measure.prod_swap]
      simpa [e, Function.comp_def, sub_add_cancel] using
        (hmp.integrable_comp_emb e.measurableEmbedding).mpr h2_int
    rw [integral_integral_swap h2_int']
    refine integral_congr_ae ?_
    filter_upwards [hconv] with ζ hζ
    rw [integral_const_mul, ← hζ.2]


end FourierLocalizationHelpers

end Papers.arxiv_2302_13772
