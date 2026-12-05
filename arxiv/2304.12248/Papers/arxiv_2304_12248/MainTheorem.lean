module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, and János Tóth, "MAC, a novel stochastic
optimization method", arXiv:2304.12248 (v1), https://arxiv.org/abs/2304.12248v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_12248/README.md. -/

public import Papers.arxiv_2304_12248.FreshBatch
public import Papers.arxiv_2304_12248.ProbabilisticSetup
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Mean And Covariance (MAC): Almost-Sure Convergence Main Theorem

This module formalizes the main almost-sure global convergence theorem of the Mean And Covariance
(MAC) stochastic optimization algorithm (`arXiv:2304.12248v1`) under standard Lean axioms, covering
both the fresh-batch contraction formulation and the cumulative sample-retaining algorithm, as well
as canonical infinite-product probability space instantiations.

## Main declarations

- `macParamFilter`, `macConstrainedFilter`, `neBot_macParamFilter`, `neBot_macConstrainedFilter`,
  `macConstrainedFilter_le`, `tendsto_seq_of_tendsto_macConstrainedFilter`: asymptotic parameter
  filter encoding `(n, N, g) → +∞` under the exponential-dominance condition
  `N * Real.exp (-g) → 0`, its nontriviality (`Filter.NeBot`), and sequential specialization.
- `nonneg_of_isMACAmbientMeasure`, `pos_of_isMACAmbientMeasure`, `mem_macBall_of_mem_support`,
  `u0_mem_of_image_macBall_subset`, `macRestrictedSet_eq_macBall_of_image_subset`,
  `macGlobalMins_restricted_eq_singleton_of_globalMins`,
  `macGlobalMins_macBall_eq_singleton_of_globalMins`: ambient-support containment and
  local-to-global unique minimizer bridges for positive-definite `U₀`.
- `ae_tendsto_macFresh_of_restricted_unique_min`, `ae_tendsto_macFresh_of_globalMins`,
  `ae_tendsto_macFresh`, `ae_tendsto_macFresh_seq`: almost-sure convergence of the fresh-batch MAC
  empirical mean `macMeanFresh` to `u₀ + U₀ xBar` and covariance square root `macCovSqrtFresh` to
  `0` along both `(atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)` and
  `macConstrainedFilter`.
- `ae_tendsto_mac_cumulative`, `ae_tendsto_mac_cumulative_seq`: almost-sure convergence and
  eventual uniform-in-step domain invariance (`macSamplePoints ... ∈ D` and `macMean ... ∈ D`) of
  the cumulative MAC algorithm.
- `macSampleMeasure`, `macCoord`, `isProbabilityMeasure_macSampleMeasure`, `iIndepFun_macCoord`,
  `hasLaw_macCoord`, `ae_tendsto_mac_cumulative_canonical`, `macFreshSampleMeasure`,
  `macFreshCoord`, `isProbabilityMeasure_macFreshSampleMeasure`, `iIndepFun_macFreshCoord`,
  `hasLaw_macFreshCoord`, `ae_tendsto_macFresh_canonical`: canonical `Measure.infinitePi`
  probability space constructions and self-contained convergence corollaries.

## Source correspondence

- Section 2.2, Theorem `\ref{thm:convbounded}`, bounded-support
  condition Eq. `\ref{eq:finsupprt}`, empirical mean convergence Eq. `\ref{eq:expconv}`, empirical
  covariance convergence Eq. `\ref{eq:varconv}`, restricted-domain optimality equivalence
  (`_main.tex:180–184`), and asymptotic parameter condition `N * exp (-γ) → 0`
  (`_main.tex:191`) of `arXiv:2304.12248v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2304_12248

/-! ### Constrained asymptotic parameter filter and domain-optimality bridges -/

section ConstrainedFilterAndDomainBridges

/-- Asymptotic `(N, g)` parameter filter combining `(N, g) → +∞` with the exponential dominance
condition `(N : ℝ) * Real.exp (-g) → 0`. -/
noncomputable def macParamFilter : Filter (ℕ × ℝ) :=
  ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) ⊓
    Filter.comap (fun q : ℕ × ℝ ↦ (q.1 : ℝ) * Real.exp (-q.2)) (𝓝 0)

/-- Definitional expansion of `macParamFilter`. -/
theorem macParamFilter_def :
    macParamFilter =
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) ⊓
        Filter.comap (fun q : ℕ × ℝ ↦ (q.1 : ℝ) * Real.exp (-q.2)) (𝓝 0) := by
  rfl

/-- Asymptotic `(n, N, g)` filter combining `n → +∞`, `N → +∞`, `g → +∞`, and
`(N : ℝ) * Real.exp (-g) → 0`. -/
noncomputable def macConstrainedFilter : Filter (ℕ × ℕ × ℝ) :=
  (atTop : Filter ℕ) ×ˢ
    (((atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) ⊓
      Filter.comap (fun q : ℕ × ℝ ↦ (q.1 : ℝ) * Real.exp (-q.2)) (𝓝 0))

/-- Definitional expansion of `macConstrainedFilter`. -/
theorem macConstrainedFilter_def :
    macConstrainedFilter =
      (atTop : Filter ℕ) ×ˢ
        (((atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) ⊓
           Filter.comap (fun q : ℕ × ℝ ↦ (q.1 : ℝ) * Real.exp (-q.2)) (𝓝 0)) := by
  rfl

/-- Product factorization of `macConstrainedFilter` via `macParamFilter`. -/
theorem macConstrainedFilter_eq_prod :
    macConstrainedFilter = (atTop : Filter ℕ) ×ˢ macParamFilter := by
  rfl

/-- `macParamFilter` is finer than the unconstrained product filter `atTop ×ˢ atTop`. -/
theorem macParamFilter_le :
    macParamFilter ≤ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ) := by
  rw [macParamFilter_def]
  exact inf_le_left

/-- `macConstrainedFilter` is finer than the unconstrained product filter
`atTop ×ˢ atTop ×ˢ atTop`. -/
theorem macConstrainedFilter_le :
    macConstrainedFilter ≤ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ) := by
  rw [macConstrainedFilter_eq_prod]
  exact Filter.prod_mono le_rfl macParamFilter_le

private lemma tendsto_witness_macParamFilter :
    Tendsto (fun k : ℕ ↦ (k + 1, 2 * ((k : ℝ) + 1))) atTop macParamFilter := by
  have h1 : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hbase : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1)) atTop atTop :=
    hbase.const_mul_atTop zero_lt_two
  have hexp_zero : Tendsto (fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hbase)
  have hdecay : Tendsto
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * Real.exp (-(2 * ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
      (fun k ↦ by positivity) (fun k ↦ ?_)
    set y : ℝ := (k : ℝ) + 1
    have hy_le : ((k + 1 : ℕ) : ℝ) ≤ Real.exp y := by
      have hcast : ((k + 1 : ℕ) : ℝ) = y := by simp [y]
      rw [hcast]
      linarith [Real.add_one_le_exp y]
    calc
      ((k + 1 : ℕ) : ℝ) * Real.exp (-(2 * y))
        ≤ Real.exp y * Real.exp (-(2 * y)) :=
          mul_le_mul_of_nonneg_right hy_le (Real.exp_pos _).le
      _ = Real.exp (-y) := by
          rw [← Real.exp_add]
          congr 1
          ring
  rw [macParamFilter_def, tendsto_inf, tendsto_comap_iff]
  exact ⟨h1.prodMk h2, hdecay⟩

/-- `macParamFilter` is nontrivial (`Filter.NeBot`), witnessed by `k ↦ (k + 1, 2 * (k + 1))`. -/
theorem neBot_macParamFilter : macParamFilter.NeBot :=
  tendsto_witness_macParamFilter.neBot

/-- Typeclass instance witnessing that `macParamFilter` is nontrivial (`Filter.NeBot`). -/
instance instNeBotMacParamFilter : macParamFilter.NeBot :=
  neBot_macParamFilter

/-- `macConstrainedFilter` is nontrivial (`Filter.NeBot`). -/
theorem neBot_macConstrainedFilter : macConstrainedFilter.NeBot := by
  rw [macConstrainedFilter_eq_prod]
  exact Filter.prod_neBot.mpr ⟨atTop_neBot, neBot_macParamFilter⟩

/-- Typeclass instance witnessing that `macConstrainedFilter` is nontrivial (`Filter.NeBot`). -/
instance instNeBotMacConstrainedFilter : macConstrainedFilter.NeBot :=
  neBot_macConstrainedFilter

/-- Any sequence `(nseq k, Nseq k, gseq k)` diverging to `+∞` in each coordinate and satisfying
`(Nseq k : ℝ) * Real.exp (-gseq k) → 0` tends to `macConstrainedFilter`, hence inherits every limit
along `macConstrainedFilter`. -/
theorem tendsto_seq_of_tendsto_macConstrainedFilter {α : Type*} {l : Filter α}
    {F : ℕ × ℕ × ℝ → α} (hF : Tendsto F macConstrainedFilter l)
    {nseq Nseq : ℕ → ℕ} {gseq : ℕ → ℝ}
    (hn : Tendsto nseq atTop atTop) (hN : Tendsto Nseq atTop atTop)
    (hg : Tendsto gseq atTop atTop)
    (hrate : Tendsto (fun k : ℕ ↦ (Nseq k : ℝ) * Real.exp (-gseq k)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ F (nseq k, Nseq k, gseq k)) atTop l := by
  refine hF.comp ?_
  rw [macConstrainedFilter_def]
  refine hn.prodMk ?_
  rw [tendsto_inf, tendsto_comap_iff]
  exact ⟨hN.prodMk hg, hrate⟩

/-- Any measure assigning nonzero mass to `macBall d T` forces `0 ≤ T`. -/
theorem nonneg_of_measure_macBall_ne_zero {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (h : ν (macBall d T) ≠ 0) :
    0 ≤ T := by
  by_contra hlt
  push Not at hlt
  have hempty : macBall d T = ∅ := by
    ext x
    simp only [mem_macBall_iff, Set.mem_empty_iff_false, iff_false, not_le]
    exact hlt.trans_le (sq_nonneg _)
  rw [hempty, measure_empty] at h
  exact h rfl

/-- Every ambient MAC distribution `IsMACAmbientMeasure ν T` satisfies `0 ≤ T`. -/
theorem nonneg_of_isMACAmbientMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hν : IsMACAmbientMeasure ν T) :
    0 ≤ T :=
  nonneg_of_measure_macBall_ne_zero (by rw [hν.measure_macBall]; exact one_ne_zero)

/-- In positive dimension `d ≥ 1`, every ambient MAC distribution `IsMACAmbientMeasure ν T`
satisfies `0 < T`. -/
theorem pos_of_isMACAmbientMeasure {d : ℕ} [NeZero d]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hν : IsMACAmbientMeasure ν T) :
    0 < T := by
  have hT0 : 0 ≤ T := nonneg_of_isMACAmbientMeasure hν
  rcases hT0.eq_or_lt with rfl | hpos
  · exfalso
    let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    have hball0 : macBall d 0 = {0} := by
      ext x
      simp only [mem_macBall_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))),
        fun h ↦ by simp [h]⟩
    have hmeas : MeasurableSet (macBall d 0) := (isCompact_macBall d 0).isClosed.measurableSet
    have hcompl : ν (macBall d 0)ᶜ = 0 := by
      rw [measure_compl hmeas (measure_ne_top ν _), measure_univ, hν.measure_macBall, tsub_self]
    have hae_zero : ∀ᵐ x ∂ν, x = 0 := by
      rw [hball0] at hcompl
      exact ae_iff.mpr hcompl
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    have hcoord_ae : (fun z : EuclideanSpace ℝ (Fin d) ↦ z i₀) =ᵐ[ν] fun _ ↦ (0 : ℝ) :=
      hae_zero.mono fun z hz ↦ by simp [hz]
    have hcov0 : TauCeti.covMatrix ν i₀ i₀ = 0 := by
      rw [TauCeti.covMatrix_apply, TauCeti.covariance_congr_ae hcoord_ae hcoord_ae]
      simp [ProbabilityTheory.covariance]
    obtain ⟨σ, hσ_pos, hcov_eq⟩ := hν.exists_scalar_cov
    rw [hcov_eq] at hcov0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcov0
    exact (pow_pos hσ_pos 2).ne' hcov0
  · exact hpos

/-- Every point in the topological support of a probability measure assigning mass `1` to
`macBall d T` lies in `macBall d T`. -/
theorem mem_macBall_of_mem_support {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] {T : ℝ} (hball : ν (macBall d T) = 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) :
    x ∈ macBall d T := by
  by_contra hx_not
  have hclosed : IsClosed (macBall d T) := (isCompact_macBall d T).isClosed
  have hpos : 0 < ν (macBall d T)ᶜ :=
    (Measure.mem_support_iff_forall x).mp hx (macBall d T)ᶜ (hclosed.isOpen_compl.mem_nhds hx_not)
  have hzero : ν (macBall d T)ᶜ = 0 := by
    rw [measure_compl hclosed.measurableSet (measure_ne_top ν _), measure_univ, hball, tsub_self]
  exact hpos.ne' hzero

/-- If `0 ≤ T` and the affine image `u₀ + U₀ (macBall d T)` lies inside `D`, then `u₀ ∈ D`. -/
theorem u0_mem_of_image_macBall_subset {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D) :
    u₀ ∈ D := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ macBall d T := by
    rw [mem_macBall_iff, norm_zero, zero_pow two_ne_zero]
    exact hT
  simpa only [map_zero, add_zero] using himg ⟨0, h0, rfl⟩

/-- When the affine image `u₀ + U₀ (macBall d T)` is contained in `D`, the restricted preimage set
`macRestrictedSet D u₀ U₀ T` equals `macBall d T`. -/
theorem macRestrictedSet_eq_macBall_of_image_subset {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u₀ : EuclideanSpace ℝ (Fin d)}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D) :
    macRestrictedSet D u₀ U₀ T = macBall d T := by
  ext x
  rw [mem_macRestrictedSet_iff, mem_macBall_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, himg ⟨x, mem_macBall_iff.mpr hx, rfl⟩⟩⟩

private lemma toEuclideanCLM_injective_of_posDef {d : ℕ} {U₀ : Matrix (Fin d) (Fin d) ℝ}
    (hU₀ : U₀.PosDef) :
    Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) U₀) := by
  intro x y hxy
  have hmul : U₀.mulVec x.ofLp = U₀.mulVec y.ofLp := by
    ext k
    have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hxy
    simpa only [Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct] using hk
  exact WithLp.ofLp_injective 2 (hU₀.mulVec_injective hmul)

/-- If `U₀` is positive definite, `xBar ∈ macBall d T`, and `u₀ + U₀ xBar` is the unique global
minimizer of `Q` over `D`, then `xBar` is the unique global minimizer of `x ↦ Q (u₀ + U₀ x)` over
`macRestrictedSet D u₀ U₀ T`. -/
theorem macGlobalMins_restricted_eq_singleton_of_globalMins {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ macBall d T) (hU₀ : U₀.PosDef)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar}) :
    macGlobalMins (macRestrictedSet D u₀ U₀ T)
      (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x
  have hxStar : φ xBar ∈ macGlobalMins D Q := by
    rw [hmin]
    exact Set.mem_singleton _
  rw [mem_macGlobalMins_iff] at hxStar
  have hxBar_res : xBar ∈ macRestrictedSet D u₀ U₀ T :=
    mem_macRestrictedSet_iff.mpr ⟨mem_macBall_iff.mp hxBar, hxStar.1⟩
  ext y
  rw [mem_macGlobalMins_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hy_res, hy_le⟩ ↦ ?_, fun hy_eq ↦ ?_⟩
  · have hyD : φ y ∈ D := (mem_macRestrictedSet_iff.mp hy_res).2
    have hQy_le : Q (φ y) ≤ Q (φ xBar) := hy_le xBar hxBar_res
    have hy_min : φ y ∈ macGlobalMins D Q :=
      mem_macGlobalMins_iff.mpr ⟨hyD, fun z hz ↦ hQy_le.trans (hxStar.2 z hz)⟩
    rw [hmin, Set.mem_singleton_iff] at hy_min
    exact toEuclideanCLM_injective_of_posDef hU₀ (add_left_cancel hy_min)
  · subst hy_eq
    exact ⟨hxBar_res, fun z hz ↦ hxStar.2 (φ z) (mem_macRestrictedSet_iff.mp hz).2⟩

/-- Under `himg : (u₀ + U₀ ·) '' macBall d T ⊆ D`, `U₀.PosDef`, `xBar ∈ macBall d T`, and
`macGlobalMins D Q = {u₀ + U₀ xBar}`, `xBar` is the unique global minimizer of
`x ↦ Q (u₀ + U₀ x)` over `macBall d T`. -/
theorem macGlobalMins_macBall_eq_singleton_of_globalMins {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ macBall d T) (hU₀ : U₀.PosDef)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar}) :
    macGlobalMins (macBall d T)
      (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} := by
  rw [← macRestrictedSet_eq_macBall_of_image_subset himg]
  exact macGlobalMins_restricted_eq_singleton_of_globalMins hxBar hU₀ hmin

end ConstrainedFilterAndDomainBridges

/-! ### Almost-sure convergence of fresh-batch MAC -/

section FreshBatchConvergence

/-- Almost-sure global convergence of the fresh-batch MAC algorithm under the restricted-domain
unique-minimizer condition: for `T < 1 / 4`, an ambient distribution `IsMACAmbientMeasure ν T`
whose initial affine ball `u₀ + U₀ (macBall d T)` lies inside `D`, and a unique restricted
minimizer `xBar ∈ ν.support`, `macMeanFresh` converges almost surely to `u₀ + U₀ xBar` and
`macCovSqrtFresh` converges almost surely to `0` along both `atTop ×ˢ atTop ×ˢ atTop` and
`macConstrainedFilter`. -/
theorem ae_tendsto_macFresh_of_restricted_unique_min {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : ContinuousOn Q D) {u₀ : EuclideanSpace ℝ (Fin d)}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hT14 : T < 1 / 4) (hν : IsMACAmbientMeasure ν T)
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar_supp : xBar ∈ ν.support)
    (hmin : macGlobalMins (macRestrictedSet D u₀ U₀ T)
      (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar})
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hξ0_indep : iIndepFun (ξ 0) P) (hξ_law : ∀ n i, HasLaw (ξ n i) ν P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMeanFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMeanFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        macConstrainedFilter
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        macConstrainedFilter (𝓝 0) := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hT0 : 0 ≤ T := nonneg_of_isMACAmbientMeasure hν
  have hmin_ball : macGlobalMins (macBall d T)
      (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} := by
    rwa [macRestrictedSet_eq_macBall_of_image_subset himg] at hmin
  have hQ_img :
      ContinuousOn Q ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T) :=
    hQ.mono himg
  have hae_ball_prod : ∀ᵐ ω ∂P, ∀ q : ℕ × ℕ, ξ q.1 q.2 ω ∈ macBall d T :=
    ae_forall_mem_macBall_of_hasLaw hν.measure_macBall
      (fun q : ℕ × ℕ ↦ ξ q.1 q.2) (fun q ↦ hξ_law q.1 q.2)
  have hae_hit := ae_forall_pos_exists_lower_density (ξ 0) hξ0_indep (hξ_law 0) hxBar_supp
  filter_upwards [hae_ball_prod, hae_hit] with ω hball_prod hhit
  have hball : ∀ n i : ℕ, ξ n i ω ∈ macBall d T := fun n i ↦ hball_prod (n, i)
  obtain ⟨hu1_cum, hU1_cum⟩ :=
    tendsto_mac_stepOne_of_path hT0 hsched hα1 hγ1 hQ_img hmin_ball (hball 0) hhit
  have hu1_fresh : Tendsto
      (fun p : ℕ × ℝ ↦
        macMeanFresh Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ (fun n i ↦ ξ n i ω) 1)
      (atTop ×ˢ atTop) (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) := by
    refine hu1_cum.congr fun p ↦ ?_
    exact (macMeanFresh_one_eq_macMean_one Q (macAlpha_zero_step hsched p.1)
      (macGamma γ β p.2) u₀ U₀ (fun n i ↦ ξ n i ω)).symm
  have hU1_fresh : Tendsto
      (fun p : ℕ × ℝ ↦
        macCovSqrtFresh Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ (fun n i ↦ ξ n i ω) 1)
      (atTop ×ˢ atTop) (𝓝 0) := by
    refine hU1_cum.congr fun p ↦ ?_
    exact (macCovSqrtFresh_one_eq_macCovSqrt_one Q (macAlpha_zero_step hsched p.1)
      (macGamma γ β p.2) u₀ U₀ (fun n i ↦ ξ n i ω)).symm
  have hmean := tendsto_macMeanFresh_of_stepOne Q hsched hα1 u₀ U₀ (fun n i ↦ ξ n i ω)
    (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar) hT0 hT14 hball hu1_fresh hU1_fresh
  have hcov := tendsto_macCovSqrtFresh_atTop Q α γ β u₀ U₀ (fun n i ↦ ξ n i ω) hT0 hT14 hball
  exact ⟨hmean, hcov, hmean.mono_left macConstrainedFilter_le,
    hcov.mono_left macConstrainedFilter_le⟩

/-- Almost-sure global convergence of the fresh-batch MAC algorithm when `U₀` is positive definite
and `u₀ + U₀ xBar` (`xBar ∈ ν.support`) is the unique global minimizer of `Q` over `D`. -/
theorem ae_tendsto_macFresh_of_globalMins {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : ContinuousOn Q D) {u₀ : EuclideanSpace ℝ (Fin d)}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} (hU₀ : U₀.PosDef)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT14 : T < 1 / 4)
    (hν : IsMACAmbientMeasure ν T)
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar_supp : xBar ∈ ν.support)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar})
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hξ0_indep : iIndepFun (ξ 0) P) (hξ_law : ∀ n i, HasLaw (ξ n i) ν P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMeanFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMeanFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        macConstrainedFilter
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        macConstrainedFilter (𝓝 0) := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hxBar_ball : xBar ∈ macBall d T :=
    mem_macBall_of_mem_support hν.measure_macBall hxBar_supp
  have hmin_res := macGlobalMins_restricted_eq_singleton_of_globalMins hxBar_ball hU₀ hmin
  exact ae_tendsto_macFresh_of_restricted_unique_min hQ hT14 hν himg hxBar_supp hmin_res
    hsched hα1 hγ1 ξ hξ0_indep hξ_law

/-- Jointly independent i.i.d. array specialization of `ae_tendsto_macFresh_of_globalMins`. -/
theorem ae_tendsto_macFresh {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : ContinuousOn Q D) {u₀ : EuclideanSpace ℝ (Fin d)}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} (hU₀ : U₀.PosDef)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT14 : T < 1 / 4)
    (hν : IsMACAmbientMeasure ν T)
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar_supp : xBar ∈ ν.support)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar})
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hξ_indep : iIndepFun (fun q : ℕ × ℕ ↦ ξ q.1 q.2) P)
    (hξ_law : ∀ n i, HasLaw (ξ n i) ν P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMeanFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMeanFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        macConstrainedFilter
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) p.1)
        macConstrainedFilter (𝓝 0) := by
  have hξ0_indep : iIndepFun (ξ 0) P :=
    hξ_indep.precomp (g := fun i : ℕ ↦ ((0 : ℕ), i)) fun _ _ h ↦ (Prod.mk.inj h).2
  exact ae_tendsto_macFresh_of_globalMins hQ hU₀ hT14 hν himg hxBar_supp hmin
    hsched hα1 hγ1 ξ hξ0_indep hξ_law

/-- Sequential specialization of `ae_tendsto_macFresh_of_globalMins` along any diverging parameter
and step sequences `(nseq k, Nseq k, gseq k)`. -/
theorem ae_tendsto_macFresh_seq {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : ContinuousOn Q D) {u₀ : EuclideanSpace ℝ (Fin d)}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} (hU₀ : U₀.PosDef)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT14 : T < 1 / 4)
    (hν : IsMACAmbientMeasure ν T)
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar_supp : xBar ∈ ν.support)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar})
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hξ0_indep : iIndepFun (ξ 0) P) (hξ_law : ∀ n i, HasLaw (ξ n i) ν P)
    {nseq Nseq : ℕ → ℕ} {gseq : ℕ → ℝ}
    (hn : Tendsto nseq atTop atTop) (hN : Tendsto Nseq atTop atTop)
    (hg : Tendsto gseq atTop atTop) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun k : ℕ ↦
          macMeanFresh Q (macAlpha α β (Nseq k)) (macGamma γ β (gseq k)) u₀ U₀
            (fun n i ↦ ξ n i ω) (nseq k))
        atTop (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun k : ℕ ↦
          macCovSqrtFresh Q (macAlpha α β (Nseq k)) (macGamma γ β (gseq k)) u₀ U₀
            (fun n i ↦ ξ n i ω) (nseq k))
        atTop (𝓝 0) := by
  have hprod : Tendsto (fun k : ℕ ↦ (nseq k, Nseq k, gseq k)) atTop
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) :=
    hn.prodMk (hN.prodMk hg)
  filter_upwards [ae_tendsto_macFresh_of_globalMins hQ hU₀ hT14 hν himg hxBar_supp hmin
    hsched hα1 hγ1 ξ hξ0_indep hξ_law] with ω hω
  exact ⟨hω.1.comp hprod, hω.2.1.comp hprod⟩

end FreshBatchConvergence

/-! ### Almost-sure convergence and domain invariance of cumulative MAC -/

section CumulativeMACConvergence

/-- Almost-sure global convergence and eventual uniform-in-step domain invariance of the cumulative
MAC algorithm: when `D` is compact and convex, `Q` is continuous on `D` with unique global
minimizer `u₀ + U₀ xBar ∈ interior D` (`xBar ∈ ν.support`), `u₀ + U₀ (macBall d T) ⊆ D`, and the
base sample schedule `α n (β n)` grows at most exponentially in `γ n (β n)`, `P`-almost surely
`macMean` converges to `u₀ + U₀ xBar` and `macCovSqrt` converges to `0` along both
`atTop ×ˢ atTop ×ˢ atTop` and `macConstrainedFilter`, while eventually in `(N, g)` all sample
points and mean iterates remain inside `D`. -/
theorem ae_tendsto_mac_cumulative {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : ContinuousOn Q D)
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hν : IsMACAmbientMeasure ν T)
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar_supp : xBar ∈ ν.support)
    (hint : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar ∈ interior D)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar})
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    (hsched_rate : ∃ C > 0, ∃ M ≥ 0, ∀ n : ℕ,
      (α n (β n) : ℝ) ≤ C * Real.exp (M * (γ n (β n) : ℝ)))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ i, HasLaw (ξ i) ν P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMean Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ (fun i ↦ ξ i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrt Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ (fun i ↦ ξ i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMean Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ (fun i ↦ ξ i ω) p.1)
        macConstrainedFilter
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrt Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ (fun i ↦ ξ i ω) p.1)
        macConstrainedFilter (𝓝 0) ∧
      ∀ᶠ q : ℕ × ℝ in (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ),
        (∀ k : ℕ, 1 ≤ k → ∀ i : ℕ, i < macAlpha α β q.1 k →
          macSamplePoints Q (macAlpha α β q.1) (macGamma γ β q.2) u₀ U₀
            (fun i ↦ ξ i ω) k i ∈ D) ∧
        (∀ k : ℕ,
          macMean Q (macAlpha α β q.1) (macGamma γ β q.2) u₀ U₀ (fun i ↦ ξ i ω) k ∈ D) := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hT0 : 0 ≤ T := nonneg_of_isMACAmbientMeasure hν
  have hu₀ : u₀ ∈ D := u0_mem_of_image_macBall_subset hT0 himg
  have hae_ball := ae_forall_mem_macBall_of_hasLaw hν.measure_macBall ξ hξ_law
  have hae_hit := ae_forall_pos_exists_lower_density ξ hξ_indep hξ_law hxBar_supp
  filter_upwards [hae_ball, hae_hit] with ω hball hhit
  obtain ⟨hmean, hcov, hev⟩ := tendsto_mac_cumulative_of_path hsched hα1 hγ1 hsched_rate
    hD_comp hD_conv hQ himg hint hmin hball hhit
  refine ⟨hmean, hcov, hmean.mono_left macConstrainedFilter_le,
    hcov.mono_left macConstrainedFilter_le, hev.mono fun q hq ↦ ⟨fun k hk ↦ (hq k hk).1, ?_⟩⟩
  intro k
  rcases k with _ | k
  · rw [macMean_zero]
    exact hu₀
  · exact (hq (k + 1) (Nat.succ_pos k)).2

/-- Sequential specialization of `ae_tendsto_mac_cumulative` along any diverging parameter and step
sequences `(nseq k, Nseq k, gseq k)` (in particular whenever `(Nseq k : ℝ) * Real.exp (-gseq k)`
converges to `0`). -/
theorem ae_tendsto_mac_cumulative_seq {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : ContinuousOn Q D)
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hν : IsMACAmbientMeasure ν T)
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar_supp : xBar ∈ ν.support)
    (hint : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar ∈ interior D)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar})
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    (hsched_rate : ∃ C > 0, ∃ M ≥ 0, ∀ n : ℕ,
      (α n (β n) : ℝ) ≤ C * Real.exp (M * (γ n (β n) : ℝ)))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ i, HasLaw (ξ i) ν P)
    {nseq Nseq : ℕ → ℕ} {gseq : ℕ → ℝ}
    (hn : Tendsto nseq atTop atTop) (hN : Tendsto Nseq atTop atTop)
    (hg : Tendsto gseq atTop atTop) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun k : ℕ ↦
          macMean Q (macAlpha α β (Nseq k)) (macGamma γ β (gseq k)) u₀ U₀
            (fun i ↦ ξ i ω) (nseq k))
        atTop (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun k : ℕ ↦
          macCovSqrt Q (macAlpha α β (Nseq k)) (macGamma γ β (gseq k)) u₀ U₀
            (fun i ↦ ξ i ω) (nseq k))
        atTop (𝓝 0) := by
  have hprod : Tendsto (fun k : ℕ ↦ (nseq k, Nseq k, gseq k)) atTop
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) :=
    hn.prodMk (hN.prodMk hg)
  filter_upwards [ae_tendsto_mac_cumulative hD_comp hD_conv hQ hν himg hxBar_supp hint hmin
    hsched hα1 hγ1 hsched_rate ξ hξ_indep hξ_law] with ω hω
  exact ⟨hω.1.comp hprod, hω.2.1.comp hprod⟩

end CumulativeMACConvergence

/-! ### Canonical infinite-product probability space instantiations -/

section CanonicalProductSpace

/-- Canonical infinite-product probability measure `Measure.infinitePi (fun _ : ℕ ↦ ν)` modeling
an i.i.d. sequence of ambient draws in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def macSampleMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (ℕ → EuclideanSpace ℝ (Fin d)) :=
  Measure.infinitePi (fun _ : ℕ ↦ ν)

/-- Definitional expansion of `macSampleMeasure`. -/
theorem macSampleMeasure_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    macSampleMeasure ν = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
  rfl

/-- Canonical coordinate projection random variables `(i, ω) ↦ ω i` on
`ℕ → EuclideanSpace ℝ (Fin d)`. -/
def macCoord (d : ℕ) (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ω i

/-- Definitional expansion of `macCoord`. -/
theorem macCoord_def (d : ℕ) :
    macCoord d = fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω i := by
  rfl

/-- Coordinate evaluation of `macCoord`. -/
@[simp, grind =]
theorem macCoord_apply (d : ℕ) (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) :
    macCoord d i ω = ω i := by
  rfl

/-- `macSampleMeasure ν` is a probability measure whenever `ν` is a probability measure. -/
theorem isProbabilityMeasure_macSampleMeasure {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (macSampleMeasure ν) := by
  rw [macSampleMeasure_def]
  infer_instance

/-- Typeclass instance witnessing that `macSampleMeasure ν` is a probability measure. -/
instance instIsProbabilityMeasureMacSampleMeasure {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (macSampleMeasure ν) :=
  isProbabilityMeasure_macSampleMeasure ν

/-- The coordinate projections `macCoord d` are mutually independent under `macSampleMeasure ν`. -/
theorem iIndepFun_macCoord {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] :
    iIndepFun (macCoord d) (macSampleMeasure ν) := by
  rw [macSampleMeasure_def, macCoord_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν)
    (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- Each coordinate `macCoord d i` has law `ν` under `macSampleMeasure ν`. -/
theorem hasLaw_macCoord {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] (i : ℕ) :
    HasLaw (macCoord d i) ν (macSampleMeasure ν) := by
  rw [macSampleMeasure_def]
  have heq : macCoord d i = fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω i :=
    funext fun ω ↦ macCoord_apply d i ω
  rw [heq]
  exact ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) i⟩

/-- Self-contained almost-sure global convergence and domain invariance of cumulative MAC on the
canonical infinite-product sample space `(ℕ → EuclideanSpace ℝ (Fin d), macSampleMeasure ν)`. -/
theorem ae_tendsto_mac_cumulative_canonical {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : ContinuousOn Q D)
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hν : IsMACAmbientMeasure ν T)
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar_supp : xBar ∈ ν.support)
    (hint : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar ∈ interior D)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar})
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    (hsched_rate : ∃ C > 0, ∃ M ≥ 0, ∀ n : ℕ,
      (α n (β n) : ℝ) ≤ C * Real.exp (M * (γ n (β n) : ℝ))) :
    ∀ᵐ ω ∂macSampleMeasure ν,
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMean Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ω p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrt Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ω p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMean Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ω p.1)
        macConstrainedFilter
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrt Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ω p.1)
        macConstrainedFilter (𝓝 0) ∧
      ∀ᶠ q : ℕ × ℝ in (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ),
        (∀ k : ℕ, 1 ≤ k → ∀ i : ℕ, i < macAlpha α β q.1 k →
          macSamplePoints Q (macAlpha α β q.1) (macGamma γ β q.2) u₀ U₀ ω k i ∈ D) ∧
        (∀ k : ℕ, macMean Q (macAlpha α β q.1) (macGamma γ β q.2) u₀ U₀ ω k ∈ D) := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  filter_upwards [ae_tendsto_mac_cumulative hD_comp hD_conv hQ hν himg hxBar_supp hint hmin
    hsched hα1 hγ1 hsched_rate (macCoord d) (iIndepFun_macCoord ν) (hasLaw_macCoord ν)] with ω hω
  simpa only [macCoord_apply] using hω

/-- Canonical iterated infinite-product probability measure modeling an i.i.d. fresh-batch sample
array `ℕ → ℕ → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def macFreshSampleMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ ν))

/-- Definitional expansion of `macFreshSampleMeasure`. -/
theorem macFreshSampleMeasure_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    macFreshSampleMeasure ν =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  rfl

/-- Canonical array coordinate projections `(n, i, ω) ↦ ω n i` on
`ℕ → ℕ → EuclideanSpace ℝ (Fin d)`. -/
def macFreshCoord (d : ℕ) (n i : ℕ) (ω : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ω n i

/-- Definitional expansion of `macFreshCoord`. -/
theorem macFreshCoord_def (d : ℕ) :
    macFreshCoord d =
      fun (n i : ℕ) (ω : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω n i := by
  rfl

/-- Coordinate evaluation of `macFreshCoord`. -/
@[simp, grind =]
theorem macFreshCoord_apply (d : ℕ) (n i : ℕ) (ω : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) :
    macFreshCoord d n i ω = ω n i := by
  rfl

/-- `macFreshSampleMeasure ν` is a probability measure whenever `ν` is a probability measure. -/
theorem isProbabilityMeasure_macFreshSampleMeasure {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (macFreshSampleMeasure ν) := by
  rw [macFreshSampleMeasure_def]
  infer_instance

/-- Typeclass instance witnessing that `macFreshSampleMeasure ν` is a probability measure. -/
instance instIsProbabilityMeasureMacFreshSampleMeasure {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (macFreshSampleMeasure ν) :=
  isProbabilityMeasure_macFreshSampleMeasure ν

/-- All array coordinates `q ↦ macFreshCoord d q.1 q.2` are mutually independent under
`macFreshSampleMeasure ν`. -/
theorem iIndepFun_macFreshCoord {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] :
    iIndepFun (fun q : ℕ × ℕ ↦ macFreshCoord d q.1 q.2) (macFreshSampleMeasure ν) := by
  rw [macFreshSampleMeasure_def]
  have heq : (fun q : ℕ × ℕ ↦ macFreshCoord d q.1 q.2) =
      fun (q : ℕ × ℕ) (ω : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω q.1 q.2 :=
    funext fun q ↦ funext fun ω ↦ macFreshCoord_apply d q.1 q.2 ω
  rw [heq]
  exact ProbabilityTheory.iIndepFun_uncurry_infinitePi' (fun _ _ : ℕ ↦ ν)
    (X := fun _ _ x ↦ x) fun _ _ ↦ measurable_id

/-- Each array coordinate `macFreshCoord d n i` has law `ν` under `macFreshSampleMeasure ν`. -/
theorem hasLaw_macFreshCoord {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] (n i : ℕ) :
    HasLaw (macFreshCoord d n i) ν (macFreshSampleMeasure ν) := by
  rw [macFreshSampleMeasure_def]
  have hcomp : macFreshCoord d n i =
      (fun f : ℕ → EuclideanSpace ℝ (Fin d) ↦ f i) ∘
        (fun ω : ℕ → ℕ → EuclideanSpace ℝ (Fin d) ↦ ω n) :=
    funext fun ω ↦ macFreshCoord_apply d n i ω
  rw [hcomp]
  refine ⟨((measurable_pi_apply i).comp (measurable_pi_apply n)).aemeasurable, ?_⟩
  rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply n),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- Self-contained almost-sure global convergence of fresh-batch MAC on the canonical
infinite-product array space `(ℕ → ℕ → EuclideanSpace ℝ (Fin d), macFreshSampleMeasure ν)`. -/
theorem ae_tendsto_macFresh_canonical {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : ContinuousOn Q D) {u₀ : EuclideanSpace ℝ (Fin d)}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} (hU₀ : U₀.PosDef)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT14 : T < 1 / 4)
    (hν : IsMACAmbientMeasure ν T)
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar_supp : xBar ∈ ν.support)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar})
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1)) :
    ∀ᵐ ω ∂macFreshSampleMeasure ν,
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMeanFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ω p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ω p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMeanFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ω p.1)
        macConstrainedFilter
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrtFresh Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ω p.1)
        macConstrainedFilter (𝓝 0) := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  filter_upwards [ae_tendsto_macFresh hQ hU₀ hT14 hν himg hxBar_supp hmin hsched hα1 hγ1
    (macFreshCoord d) (iIndepFun_macFreshCoord ν) (hasLaw_macFreshCoord ν)] with ω hω
  simpa only [macFreshCoord_apply] using hω

end CanonicalProductSpace

end Papers.arxiv_2304_12248
