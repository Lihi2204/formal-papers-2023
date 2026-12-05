module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher DuPre, "Yet Another
   Quantitative Harris Theorem", arXiv:2303.04239v1, https://arxiv.org/abs/2303.04239v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04239.SplitConvergence

/-!
# Quantitative Harris Theorem (`Theorem 2.1`, `arXiv:2303.04239`)

Formalization of the main Quantitative Harris Theorem (Section 2 L74–90 and Appendix C L317–320)
of Christopher DuPre, *Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`):

* `isWeightedBounded_of_bounded`, `weightedNorm_le_of_bounded`: every bounded measurable function
  has finite `‖·‖_V`-norm when `V ≥ 1` (Section 2, L75).
* `mainTheorem_unit_norm`, `mainTheorem`: **Theorem 2.1 (`MainTheorem`, L76–90)** proving
  existence of a `κ`-invariant probability measure `π = marginalInvariantMeasure κ hsm` and
  explicitly computable constants `D = harrisConst δ lam b c M_U M_C N₀ ≥ 1` and
  `γ = harrisGamma δ lam b c M_U M_C N₀ ∈ (0, 1)` depending solely on `(δ, lam, b, N₀, c, M_U, M_C)`
  such that `|P^n φ(x) - ∫ φ dπ| ≤ D * V x * ‖φ‖_V * γ ^ n` for all `n : ℕ` (including `n = 0`),
  all `x : S`, and all `V`-weighted bounded measurable `φ : S → ℝ`.
* `mainTheorem_bounded`: uniform-bounded measurable specialization of `Theorem 2.1`.
* `exists_harrisTheorem_witness`: explicit non-degenerate 2-state `Bool` witness with disjoint
  `U ≠ C` and non-constant `V` simultaneously satisfying all hypotheses of `Theorem 2.1`.
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

/-! ### 1. Weighted-Norm Bound for Bounded Observables and Dirac Split Lift -/

section HarrisMain

variable {S : Type*}

/-- Every uniformly bounded function on `S` is `V`-weighted bounded when `1 ≤ V`
(Section 2, L75). -/
theorem isWeightedBounded_of_bounded {V ϕ : S → ℝ} (hV1 : ∀ x, 1 ≤ V x)
    {B : ℝ} (hB : ∀ x, |ϕ x| ≤ B) : IsWeightedBounded V ϕ :=
  (isWeightedBounded_iff_exists fun x ↦ zero_lt_one.trans_le (hV1 x)).mpr
    ⟨max B 0, fun x ↦ (hB x).trans <| (le_max_left B 0).trans <|
      le_mul_of_one_le_right (le_max_right B 0) (hV1 x)⟩

/-- For `1 ≤ V`, any observable satisfying `∀ x, |ϕ x| ≤ B` with `0 ≤ B` satisfies
`weightedNorm V ϕ ≤ B` (Section 2, L75). -/
theorem weightedNorm_le_of_bounded {V ϕ : S → ℝ} (hV1 : ∀ x, 1 ≤ V x)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |ϕ x| ≤ B) :
    weightedNorm V ϕ ≤ B := by
  rw [weightedNorm_def]
  refine Real.sSup_le ?_ hB0
  rintro _ ⟨x, rfl⟩
  exact (div_le_iff₀ (zero_lt_one.trans_le (hV1 x))).mpr
    ((hB x).trans (le_mul_of_one_le_right hB0 (hV1 x)))

private lemma splitMeasure_dirac [MeasurableSpace S] {U : Set S} (hU : MeasurableSet U)
    (δ : ℝ) (x : S) :
    splitMeasure hU δ (Measure.dirac x) = nummelinCoinKernel hU (δ / 2) x := by
  rw [splitMeasure_def, nummelinLiftMeasure_def]
  exact Measure.dirac_bind (nummelinCoinKernel hU (δ / 2)).measurable x

/-! ### 2. Main Quantitative Harris Theorem (`Theorem 2.1`, L76–90) -/

/-- Unit-norm projection step for Theorem 2.1 (`MainTheorem`, Appendix C L317–320): for every
measurable `φ : S → ℝ` satisfying `∀ y, |φ y| ≤ V y`, every `n : ℕ` (including `n = 0`), and every
`x : S`, `φ` is integrable under `(κ ^ n) x` and `π = marginalInvariantMeasure κ hsm`, and
`|kernelPowFun κ n φ x - ∫ y, φ y ∂π| ≤ harrisConst * V x * harrisGamma ^ n`. -/
theorem mainTheorem_unit_norm [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C)
    {φ : S → ℝ} (hφ : Measurable φ) (hφ_le : ∀ y, |φ y| ≤ V y)
    (n : ℕ) (x : S) :
    let π := marginalInvariantMeasure κ hsm
    Integrable φ ((κ ^ n) x) ∧ Integrable φ π ∧
      |kernelPowFun κ n φ x - ∫ y, φ y ∂π| ≤
        harrisConst δ lam b c M_U M_C N₀ * V x * (harrisGamma δ lam b c M_U M_C N₀) ^ n := by
  intro π
  obtain ⟨hIntV_π, hV_π_le⟩ := marginalInvariantMeasure_integrable_V κ hsm hdr hpet hMU hMC
  have hInt_π : Integrable φ π := hIntV_π.mono' hφ.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ_le y)
  have hSα0 := splitAtomReturnStepBound_nonneg (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le
  have hγ_bounds := harrisGamma_bounds (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  have hV0 : 0 ≤ V x := zero_le_one.trans (hdr.one_le x)
  cases n with
  | zero =>
    have hdir : (κ ^ 0) x = Measure.dirac x := by
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    have hInt_0 : Integrable φ ((κ ^ 0) x) := by
      rw [hdir]
      refine ⟨hφ.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_dirac' _ hφ.eNorm]
      exact eNorm_lt_top
    have hκ0 : kernelPowFun κ 0 φ x = φ x := by
      rw [kernelPowFun_def, hdir, integral_dirac' _ x hφ.stronglyMeasurable]
    have hπ_abs : |∫ y, φ y ∂π| ≤ splitAtomReturnStepBound δ lam b c M_U M_C N₀ * max M_U 1 := by
      calc |∫ y, φ y ∂π| ≤ ∫ y, |φ y| ∂π := abs_integral_le_integral_abs
        _ ≤ ∫ y, V y ∂π := integral_mono hInt_π.abs hIntV_π hφ_le
        _ ≤ splitAtomReturnStepBound δ lam b c M_U M_C N₀ * M_U := hV_π_le
        _ ≤ splitAtomReturnStepBound δ lam b c M_U M_C N₀ * max M_U 1 :=
            mul_le_mul_of_nonneg_left (le_max_left M_U 1) hSα0
    have hSM0 : 0 ≤ splitAtomReturnStepBound δ lam b c M_U M_C N₀ * max M_U 1 :=
      mul_nonneg hSα0 (zero_le_one.trans (le_max_right M_U 1))
    have hdiff0 : |kernelPowFun κ 0 φ x - ∫ y, φ y ∂π| ≤
        harrisConst δ lam b c M_U M_C N₀ * V x * (harrisGamma δ lam b c M_U M_C N₀) ^ 0 := by
      rw [hκ0, pow_zero, mul_one]
      calc |φ x - ∫ y, φ y ∂π| ≤ |φ x| + |∫ y, φ y ∂π| := abs_sub _ _
        _ ≤ V x + splitAtomReturnStepBound δ lam b c M_U M_C N₀ * max M_U 1 :=
            add_le_add (hφ_le x) hπ_abs
        _ ≤ V x + splitAtomReturnStepBound δ lam b c M_U M_C N₀ * max M_U 1 * V x :=
            add_le_add le_rfl (le_mul_of_one_le_right hSM0 (hdr.one_le x))
        _ = (1 + splitAtomReturnStepBound δ lam b c M_U M_C N₀ * max M_U 1) * V x := by ring
        _ ≤ harrisConst δ lam b c M_U M_C N₀ * V x := by
            refine mul_le_mul_of_nonneg_right ?_ hV0
            rw [harrisConst_def]
            exact le_max_right _ _
    exact ⟨hInt_0, hInt_π, hdiff0⟩
  | succ m =>
    set K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K := isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
      (by linarith [hsm.delta_le_one])
    let g : S × Bool → ℝ := fun p ↦ φ p.1
    have hg : Measurable g := hφ.comp measurable_fst
    have hg_le : ∀ q : S × Bool, |g q| ≤ splitV V q := fun q ↦ by
      rw [splitV_apply]; exact hφ_le q.1
    have hπ_eq : ∫ y, φ y ∂π = ∫ p, g p ∂splitInvariantMeasure κ hsm := by
      dsimp only [π]
      rw [marginalInvariantMeasure_def,
        integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]
    obtain ⟨hInt_f, _, _, hbound_f⟩ :=
      splitKernel_pow_sub_splitInvariant_tsum_le κ hsm hdr hpet hMU hMC hg hg_le (x, false)
    obtain ⟨hInt_t, _, _, hbound_t⟩ :=
      splitKernel_pow_sub_splitInvariant_tsum_le κ hsm hdr hpet hMU hMC hg hg_le (x, true)
    have hInt_f1 := hInt_f (m + 1) (Nat.succ_pos m)
    have hInt_t1 := hInt_t (m + 1) (Nat.succ_pos m)
    have hbd_f := hbound_f (m + 1) (Nat.succ_pos m)
    have hbd_t := hbound_t (m + 1) (Nat.succ_pos m)
    rw [splitV_apply] at hbd_f hbd_t
    set ξ : Measure (S × Bool) :=
      (K ^ (m + 1) : Kernel (S × Bool) (S × Bool)) ∘ₘ
        splitMeasure hsm.measurableSet δ (Measure.dirac x)
    have hξ_fst : ξ.map Prod.fst = (κ ^ (m + 1)) x := by
      dsimp only [ξ]
      rw [splitKernel_pow_comp_splitMeasure κ hsm (m + 1) x, splitMeasure_def,
        nummelinLiftMeasure_map_fst _ hsm.measurableSet (by linarith [hsm.delta_pos])
          (by linarith [hsm.delta_le_one])]
    have hseries_le_D :
        harrisSplitSeriesBound δ lam b c M_U M_C N₀ * V x *
            (harrisGamma δ lam b c M_U M_C N₀) ^ (m + 1) ≤
          harrisConst δ lam b c M_U M_C N₀ * V x *
            (harrisGamma δ lam b c M_U M_C N₀) ^ (m + 1) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by rw [harrisConst_def]; exact le_max_left _ _) hV0)
        (pow_nonneg hγ_bounds.1.le _)
    have hfrom_g (hInt_ξ : Integrable g ξ)
        (hdiff_g : |∫ p, g p ∂ξ - ∫ p, g p ∂splitInvariantMeasure κ hsm| ≤
          harrisSplitSeriesBound δ lam b c M_U M_C N₀ * V x *
            (harrisGamma δ lam b c M_U M_C N₀) ^ (m + 1)) :
        Integrable φ ((κ ^ (m + 1)) x) ∧ Integrable φ π ∧
          |kernelPowFun κ (m + 1) φ x - ∫ y, φ y ∂π| ≤
            harrisConst δ lam b c M_U M_C N₀ * V x *
              (harrisGamma δ lam b c M_U M_C N₀) ^ (m + 1) := by
      have hInt_κ : Integrable φ ((κ ^ (m + 1)) x) := by
        rw [← hξ_fst]
        exact (integrable_map_measure hφ.aestronglyMeasurable measurable_fst.aemeasurable).mpr
          hInt_ξ
      have hκ_eq : kernelPowFun κ (m + 1) φ x = ∫ p, g p ∂ξ := by
        rw [kernelPowFun_def, ← hξ_fst,
          integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]
      refine ⟨hInt_κ, hInt_π, ?_⟩
      rw [hκ_eq, hπ_eq]
      exact hdiff_g.trans hseries_le_D
    by_cases hxU : x ∈ U
    · have hξ_eq : ξ = ENNReal.ofReal (1 - δ / 2) • ((K ^ (m + 1)) (x, false)) +
          ENNReal.ofReal (δ / 2) • ((K ^ (m + 1)) (x, true)) := by
        dsimp only [ξ]
        rw [splitMeasure_dirac hsm.measurableSet δ x,
          nummelinCoinKernel_apply_of_mem hsm.measurableSet (δ / 2) hxU,
          Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
          Measure.dirac_bind (K ^ (m + 1)).measurable,
          Measure.dirac_bind (K ^ (m + 1)).measurable]
      have hInt_ξ : Integrable g ξ := by
        rw [hξ_eq]
        exact (hInt_f1.smul_measure ENNReal.ofReal_ne_top).add_measure
          (hInt_t1.smul_measure ENNReal.ofReal_ne_top)
      have h1d0 : 0 ≤ 1 - δ / 2 := by linarith [hsm.delta_le_one]
      have hd0 : 0 ≤ δ / 2 := by linarith [hsm.delta_pos]
      have hint_ξ : ∫ p, g p ∂ξ =
          (1 - δ / 2) * ∫ p, g p ∂((K ^ (m + 1)) (x, false)) +
            (δ / 2) * ∫ p, g p ∂((K ^ (m + 1)) (x, true)) := by
        rw [hξ_eq, integral_add_measure (hInt_f1.smul_measure ENNReal.ofReal_ne_top)
            (hInt_t1.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal h1d0,
          ENNReal.toReal_ofReal hd0, smul_eq_mul, smul_eq_mul]
      have hdiff_ξ : |∫ p, g p ∂ξ - ∫ p, g p ∂splitInvariantMeasure κ hsm| ≤
          harrisSplitSeriesBound δ lam b c M_U M_C N₀ * V x *
            (harrisGamma δ lam b c M_U M_C N₀) ^ (m + 1) := by
        rw [hint_ξ, show (1 - δ / 2) * ∫ p, g p ∂((K ^ (m + 1)) (x, false)) +
            (δ / 2) * ∫ p, g p ∂((K ^ (m + 1)) (x, true)) -
            ∫ p, g p ∂splitInvariantMeasure κ hsm =
            (1 - δ / 2) * (∫ p, g p ∂((K ^ (m + 1)) (x, false)) -
              ∫ p, g p ∂splitInvariantMeasure κ hsm) +
            (δ / 2) * (∫ p, g p ∂((K ^ (m + 1)) (x, true)) -
              ∫ p, g p ∂splitInvariantMeasure κ hsm) by ring]
        calc |(1 - δ / 2) * (∫ p, g p ∂((K ^ (m + 1)) (x, false)) -
                ∫ p, g p ∂splitInvariantMeasure κ hsm) +
              (δ / 2) * (∫ p, g p ∂((K ^ (m + 1)) (x, true)) -
                ∫ p, g p ∂splitInvariantMeasure κ hsm)|
            ≤ |(1 - δ / 2) * (∫ p, g p ∂((K ^ (m + 1)) (x, false)) -
                ∫ p, g p ∂splitInvariantMeasure κ hsm)| +
              |(δ / 2) * (∫ p, g p ∂((K ^ (m + 1)) (x, true)) -
                ∫ p, g p ∂splitInvariantMeasure κ hsm)| := abs_add_le _ _
          _ = (1 - δ / 2) * |∫ p, g p ∂((K ^ (m + 1)) (x, false)) -
                ∫ p, g p ∂splitInvariantMeasure κ hsm| +
              (δ / 2) * |∫ p, g p ∂((K ^ (m + 1)) (x, true)) -
                ∫ p, g p ∂splitInvariantMeasure κ hsm| := by
              rw [abs_mul, abs_of_nonneg h1d0, abs_mul, abs_of_nonneg hd0]
          _ ≤ (1 - δ / 2) * (harrisSplitSeriesBound δ lam b c M_U M_C N₀ * V x *
                (harrisGamma δ lam b c M_U M_C N₀) ^ (m + 1)) +
              (δ / 2) * (harrisSplitSeriesBound δ lam b c M_U M_C N₀ * V x *
                (harrisGamma δ lam b c M_U M_C N₀) ^ (m + 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left hbd_f h1d0)
                (mul_le_mul_of_nonneg_left hbd_t hd0)
          _ = harrisSplitSeriesBound δ lam b c M_U M_C N₀ * V x *
                (harrisGamma δ lam b c M_U M_C N₀) ^ (m + 1) := by ring
      exact hfrom_g hInt_ξ hdiff_ξ
    · have hξ_eq : ξ = (K ^ (m + 1)) (x, false) := by
        dsimp only [ξ]
        rw [splitMeasure_dirac hsm.measurableSet δ x,
          nummelinCoinKernel_apply_of_notMem hsm.measurableSet (δ / 2) hxU,
          Measure.dirac_bind (K ^ (m + 1)).measurable]
      exact hfrom_g (hξ_eq ▸ hInt_f1) (hξ_eq ▸ hbd_f)

/-- **Quantitative Harris Theorem (`Theorem 2.1` `MainTheorem`, Section 2 L76–90)**:
under minorized small-set `(U, δ, μ)`, Foster–Lyapunov drift `(V, lam, b, C)`, quantitative
petiteness `(N₀, c)` from `C` to `U`, and upper bounds `M_U`, `M_C` of `V` on `U` and `C`,
there exist a `κ`-invariant probability measure `π = marginalInvariantMeasure κ hsm` and explicit
effective constants `D = harrisConst δ lam b c M_U M_C N₀ ≥ 1` and
`γ = harrisGamma δ lam b c M_U M_C N₀ ∈ (0, 1)` depending solely on `(δ, lam, b, N₀, c, M_U, M_C)`
such that every measurable `φ : S → ℝ` with `IsWeightedBounded V φ` is integrable under `(κ ^ n) x`
and `π`, and satisfies `|P^n φ(x) - ∫ φ dπ| ≤ D * V x * ‖φ‖_V * γ ^ n` for all `n : ℕ` and
`x : S`. -/
theorem mainTheorem [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) :
    let π := marginalInvariantMeasure κ hsm
    let D := harrisConst δ lam b c M_U M_C N₀
    let γ := harrisGamma δ lam b c M_U M_C N₀
    IsProbabilityMeasure π ∧ κ.Invariant π ∧ Integrable V π ∧
      1 ≤ D ∧ 0 < γ ∧ γ < 1 ∧
      ∀ {φ : S → ℝ}, Measurable φ → IsWeightedBounded V φ →
        ∀ (n : ℕ) (x : S),
          Integrable φ ((κ ^ n) x) ∧ Integrable φ π ∧
          |kernelPowFun κ n φ x - ∫ y, φ y ∂π| ≤
            D * V x * weightedNorm V φ * γ ^ n := by
  intro π D γ
  obtain ⟨_, _, _, hprob_π, hinv_π, _, _⟩ :=
    invariant_measures_properties κ hsm hdr hpet hMU hMC
  obtain ⟨hIntV_π, _⟩ := marginalInvariantMeasure_integrable_V κ hsm hdr hpet hMU hMC
  have hD_ge1 := one_le_harrisConst (M_U := M_U) (M_C := M_C) hsm.delta_pos hsm.delta_le_one
    hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le
  obtain ⟨hγ0, hγ1⟩ := harrisGamma_bounds (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  refine ⟨hprob_π, hinv_π, hIntV_π, hD_ge1, hγ0, hγ1, ?_⟩
  intro φ hφ hφ_bdd n x
  have hN0 : 0 ≤ weightedNorm V φ := weightedNorm_nonneg hdr.one_le
  by_cases hNz : weightedNorm V φ = 0
  · have hφ0 : φ = fun _ ↦ 0 := funext fun y ↦ by
      have hle := abs_le_weightedNorm_mul (fun z ↦ zero_lt_one.trans_le (hdr.one_le z)) hφ_bdd y
      rw [hNz, zero_mul] at hle
      exact abs_nonpos_iff.mp hle
    subst hφ0
    refine ⟨integrable_zero _ _ _, integrable_zero _ _ _, ?_⟩
    simp [hNz]
  · have hNpos : 0 < weightedNorm V φ := lt_of_le_of_ne hN0 (Ne.symm hNz)
    let ψ : S → ℝ := fun y ↦ φ y / weightedNorm V φ
    have hψ : Measurable ψ := hφ.div_const (weightedNorm V φ)
    have hψ_le : ∀ y, |ψ y| ≤ V y := fun y ↦ by
      dsimp only [ψ]
      rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
      exact (abs_le_weightedNorm_mul (fun z ↦ zero_lt_one.trans_le (hdr.one_le z))
        hφ_bdd y).trans_eq (mul_comm _ _)
    obtain ⟨hInt_n, hInt_π, hdiff⟩ :=
      mainTheorem_unit_norm κ hsm hdr hpet hMU hMC hψ hψ_le n x
    have hφ_eq : ∀ y, φ y = weightedNorm V φ * ψ y := fun y ↦ by
      dsimp only [ψ]; rw [mul_div_cancel₀ _ hNz]
    have hInt_φ_n : Integrable φ ((κ ^ n) x) := by
      rw [show φ = fun y ↦ weightedNorm V φ * ψ y from funext hφ_eq]
      exact hInt_n.const_mul (weightedNorm V φ)
    have hInt_φ_π : Integrable φ π := by
      rw [show φ = fun y ↦ weightedNorm V φ * ψ y from funext hφ_eq]
      exact hInt_π.const_mul (weightedNorm V φ)
    refine ⟨hInt_φ_n, hInt_φ_π, ?_⟩
    have hκ_scale : kernelPowFun κ n φ x = weightedNorm V φ * kernelPowFun κ n ψ x := by
      calc kernelPowFun κ n φ x = ∫ y, φ y ∂((κ ^ n) x) := kernelPowFun_def _ _ _ _
        _ = ∫ y, weightedNorm V φ * ψ y ∂((κ ^ n) x) :=
            integral_congr_ae (ae_of_all _ hφ_eq)
        _ = weightedNorm V φ * kernelPowFun κ n ψ x := by
            rw [integral_const_mul, kernelPowFun_def]
    have hπ_scale : ∫ y, φ y ∂π = weightedNorm V φ * ∫ y, ψ y ∂π := by
      calc ∫ y, φ y ∂π = ∫ y, weightedNorm V φ * ψ y ∂π :=
            integral_congr_ae (ae_of_all _ hφ_eq)
        _ = weightedNorm V φ * ∫ y, ψ y ∂π := integral_const_mul _ _
    rw [hκ_scale, hπ_scale, ← mul_sub, abs_mul, abs_of_pos hNpos]
    calc weightedNorm V φ * |kernelPowFun κ n ψ x - ∫ y, ψ y ∂π|
        ≤ weightedNorm V φ * (D * V x * γ ^ n) := mul_le_mul_of_nonneg_left hdiff hN0
      _ = D * V x * weightedNorm V φ * γ ^ n := by ring

/-- Uniformly bounded measurable specialization of `mainTheorem` (Section 2, L75 & Theorem 2.1):
if `∀ y, |φ y| ≤ B` then `|P^n φ(x) - ∫ φ dπ| ≤ D * V x * B * γ ^ n`. -/
theorem mainTheorem_bounded [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C)
    {φ : S → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ y, |φ y| ≤ B) (n : ℕ) (x : S) :
    let π := marginalInvariantMeasure κ hsm
    Integrable φ ((κ ^ n) x) ∧ Integrable φ π ∧
      |kernelPowFun κ n φ x - ∫ y, φ y ∂π| ≤
        harrisConst δ lam b c M_U M_C N₀ * V x * B *
          (harrisGamma δ lam b c M_U M_C N₀) ^ n := by
  intro π
  obtain ⟨x₀, _⟩ := hsm.nonempty
  have hB0 : 0 ≤ B := (abs_nonneg (φ x₀)).trans (hB x₀)
  obtain ⟨_, _, _, hD_ge1, hγ0, _, hmain⟩ :=
    mainTheorem κ hsm hdr hpet hMU hMC
  obtain ⟨hInt_n, hInt_π, hdiff⟩ :=
    hmain hφ (isWeightedBounded_of_bounded hdr.one_le hB) n x
  have hV0 : 0 ≤ V x := zero_le_one.trans (hdr.one_le x)
  have hD0 : 0 ≤ harrisConst δ lam b c M_U M_C N₀ := zero_le_one.trans hD_ge1
  have hnorm_le : weightedNorm V φ ≤ B := weightedNorm_le_of_bounded hdr.one_le hB0 hB
  refine ⟨hInt_n, hInt_π, hdiff.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg hD0 hV0)) (pow_nonneg hγ0.le n)

end HarrisMain

/-! ### 3. Non-Degenerate Decoupled `Bool` Witness for Theorem 2.1 -/

section NonVacuityWitness

/-- Explicit non-degenerate witness on `Bool` simultaneously satisfying all hypotheses of
`mainTheorem` with disjoint `U ≠ C` (`U = {false}`, `C = {true}`) and non-constant Lyapunov
function `V false = 4 ≠ 1 = V true`. -/
theorem exists_harrisTheorem_witness :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (U C : Set Bool) (δ : ℝ)
      (μ : Measure Bool) (V : Bool → ℝ) (lam b : ℝ) (N₀ : ℕ) (c M_U M_C : ℝ),
      U ≠ C ∧ Disjoint U C ∧ V false ≠ V true ∧
      ∃ (hsm : IsQuantSmallSet κ U δ μ),
        IsFosterDrift κ V lam b C ∧ IsQuantPetite κ C U N₀ c ∧
        (∀ x ∈ U, V x ≤ M_U) ∧ (∀ x ∈ C, V x ≤ M_C) ∧
        IsProbabilityMeasure (marginalInvariantMeasure κ hsm) ∧
        κ.Invariant (marginalInvariantMeasure κ hsm) ∧
        0 < harrisGamma δ lam b c M_U M_C N₀ ∧
        harrisGamma δ lam b c M_U M_C N₀ < 1 ∧
        ∀ {φ : Bool → ℝ}, Measurable φ → IsWeightedBounded V φ →
          ∀ (n : ℕ) (x : Bool),
            Integrable φ ((κ ^ n) x) ∧
            Integrable φ (marginalInvariantMeasure κ hsm) ∧
            |kernelPowFun κ n φ x - ∫ y, φ y ∂marginalInvariantMeasure κ hsm| ≤
              harrisConst δ lam b c M_U M_C N₀ * V x * weightedNorm V φ *
                (harrisGamma δ lam b c M_U M_C N₀) ^ n := by
  let ν₀ : Measure Bool := ENNReal.ofReal (1 / 2) • Measure.dirac false +
    ENNReal.ofReal (1 / 2) • Measure.dirac true
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    simp only [ν₀, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  let κ : Kernel Bool Bool := Kernel.const Bool ν₀
  have hκ_markov : IsMarkovKernel κ := ⟨fun _ ↦ hν₀_prob⟩
  let U : Set Bool := {false}
  let C : Set Bool := {true}
  let V : Bool → ℝ := fun x ↦ if x then 1 else 4
  have hsm : IsQuantSmallSet κ U (1 / 2) (Measure.dirac false) := by
    refine isQuantSmallSet_iff.mpr
      ⟨measurableSet_singleton false, by norm_num, by simp [U], ?_⟩
    rw [isSmallSetDoeblinMinorized_iff]
    refine ⟨by norm_num, inferInstance, fun x _ A _ ↦ ?_⟩
    change ENNReal.ofReal (1 / 2) * Measure.dirac false A ≤ ν₀ A
    simp only [ν₀, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact le_self_add
  have hdr : IsFosterDrift κ V (7 / 8) 2 C := by
    refine isFosterDrift_iff.mpr ⟨measurable_of_countable V, fun x ↦ by cases x <;> norm_num [V],
      by norm_num, by norm_num, by norm_num, measurableSet_singleton true,
      fun _ ↦ Integrable.of_finite, fun x ↦ ?_⟩
    have : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac false) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac true) := ⟨by simp⟩
    have hint_ν₀ : ∫ y, V y ∂ν₀ = 5 / 2 := by
      dsimp only [ν₀]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure,
        integral_dirac' _ false (measurable_of_countable V).stronglyMeasurable,
        integral_dirac' _ true (measurable_of_countable V).stronglyMeasurable,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      norm_num [V]
    change ∫ y, V y ∂ν₀ ≤ (7 / 8) * V x + C.indicator (fun _ ↦ (2 : ℝ)) x
    rw [hint_ν₀]
    cases x <;> norm_num [V, C]
  have hpet : IsQuantPetite κ C U 1 (1 / 2) := by
    refine isQuantPetite_iff.mpr ⟨le_rfl, by norm_num, fun x _ ↦ ?_⟩
    have hsub : (fun ω : ℕ → Bool ↦ ω 1) ⁻¹' U ⊆
        {ω : ℕ → Bool | firstReturnTime U ω ≤ ((1 : ℕ) : WithTop ℕ)} := fun ω hω ↦
      firstReturnTime_le_iff.mpr ⟨1, ⟨le_rfl, le_rfl⟩, hω⟩
    have h1 : markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → Bool ↦ ω 1) ⁻¹' U) =
        ENNReal.ofReal (1 / 2) := by
      rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton false),
        Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]
      change ν₀ ({false} : Set Bool) = ENNReal.ofReal (1 / 2)
      have hdt : Measure.dirac (true : Bool) ({false} : Set Bool) = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_singleton false)]
        simp
      have hdf : Measure.dirac (false : Bool) ({false} : Set Bool) = 1 :=
        Measure.dirac_apply_of_mem (Set.mem_singleton false)
      simp [ν₀, hdf, hdt]
    exact h1.symm.trans_le (measure_mono hsub)
  have hMU : ∀ x ∈ U, V x ≤ 4 := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; norm_num [V]
  have hMC : ∀ x ∈ C, V x ≤ 1 := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; norm_num [V]
  obtain ⟨hprob, hinv, _, _, hγ0, hγ1, hmain⟩ := mainTheorem κ hsm hdr hpet hMU hMC
  refine ⟨κ, hκ_markov, U, C, 1 / 2, Measure.dirac false, V, 7 / 8, 2, 1, 1 / 2, 4, 1,
    ?_, ?_, ?_, hsm, hdr, hpet, hMU, hMC, hprob, hinv, hγ0, hγ1, hmain⟩
  · intro h
    have hf : (false : Bool) ∈ C := h ▸ rfl
    simp [C] at hf
  · exact Set.disjoint_singleton.mpr (by decide)
  · norm_num [V]

end NonVacuityWitness

end

end Papers.arxiv_2303_04239
