module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.UniversalApproximationExt
public import Papers.arxiv_2302_00045.L2EvolutionBridge

import Mathlib.Analysis.PSeries

/-!
# Spectral Tail Decay, Orthonormal Galerkin ROMs, and Smooth DNN Tangent Projection (Example 3.1)

Complete formalization of Section 3.3.1 Example 3.1 of `arXiv:2302.00045`:

1. **`L^2(μ)` norm-squared representation of `tangentLoss`**: `tangentLoss_eq_norm_lp_sq`.
2. **Spectral `p`-series tail decay**: `exists_spectral_tail_lt` for `MemSpectralDecayClass`
   (`𝓖^{C, γ}`, `γ > 1`).
3. **Orthonormal Galerkin reduced-order models**: `galerkinROM`, `partialDeriv_galerkinROM`,
   `paramDirectionalDeriv_galerkinROM`, `hasTangentProjectionBound_galerkinROM`, and
   `hasArbitraryTangentProjection_galerkinROM`.
4. **Single-hidden-layer `Real.tanh` neural reduced-order models**: `dnnFeatureVec`,
   `dnnGalerkinROM`, and `exists_dnnGalerkinROM_hasTangentProjectionBound` on a nonempty bounded
   open parameter neighborhood `Θ`.

## Main declarations

- **`L^2(μ)` tangent loss bridge**: `tangentLoss_eq_norm_lp_sq`.
- **Galerkin reduced-order models (Example 3.1, Part 1)**: `exists_spectral_tail_lt`,
  `galerkinROM`, `partialDeriv_galerkinROM`, `paramDirectionalDeriv_galerkinROM`,
  `hasTangentProjectionBound_galerkinROM`, `hasArbitraryTangentProjection_galerkinROM`.
- **Smooth `Real.tanh` DNN reduced-order models (Example 3.1, Part 2)**: `dnnFeatureVec`,
  `dnnGalerkinROM`, `contDiff_dnnFeatureVec`, `exists_dnnGalerkinROM_hasTangentProjectionBound`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Section 3.3.1, Example 3.1 (`\label{ex:galerkin}`, `\eqref{eq:ex-funclass-G}`, lines 726–765):
  `exists_spectral_tail_lt`, `galerkinROM`, `hasTangentProjectionBound_galerkinROM`,
  `hasArbitraryTangentProjection_galerkinROM`, `dnnFeatureVec`, `dnnGalerkinROM`,
  `exists_dnnGalerkinROM_hasTangentProjectionBound`.

## Formalization Notes

See `README.md#formalization-notes`: in Example 3.1 (`main.tex` lines 749–763), the DNN
modification bounds `∑_{j=1}^m |α_j^{f_θ}|` via the spectral decay constant `m √C` rather than
`√(m C_0)` and restricts `‖c‖_2 < r_c = √C_0 / 3` with a matching `L^2` basis tolerance so that
`‖u_θ‖_{L^2(Ω)}^2 ≤ C_0` holds across `closure Θ`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Bornology Filter InnerProductSpace MeasureTheory Metric NeuralNetwork Set TauCeti TauCeti.PDE
  TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix Real RealInnerProductSpace Topology

/-! ### 1. `L^2(μ)` Norm-Squared Representation of `tangentLoss` -/

section TangentLossLp

/-- In `Lp ℝ 2 μ`, `tangentLoss u F μ θ α` equals the squared `L^2(μ)` norm
`‖∑ i, α i • toLp (∂_{θ_i} u_θ) - toLp (F(u_θ))‖ ^ 2`. -/
theorem tangentLoss_eq_norm_lp_sq {m : ℕ} {X : Type*} [MeasurableSpace X]
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
    {θ : EuclideanSpace ℝ (Fin m)}
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) (α : EuclideanSpace ℝ (Fin m)) :
    tangentLoss u F μ θ α =
      ‖(∑ i : Fin m, α i • (hgrad i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ)) -
        hF.toLp (F (u θ))‖ ^ 2 := by
  have hS := toLp_paramDirectionalDeriv_eq_sum hgrad α
  simp only [paramTangentBasisLp_def] at hS
  rw [← hS]
  have hdiff_ae :
      ⇑((memLp_paramDirectionalDeriv hgrad α).toLp (paramDirectionalDeriv u θ α) -
        hF.toLp (F (u θ))) =ᵐ[μ]
      fun x ↦ paramDirectionalDeriv u θ α x - F (u θ) x := by
    filter_upwards [Lp.coeFn_sub
        ((memLp_paramDirectionalDeriv hgrad α).toLp (paramDirectionalDeriv u θ α))
        (hF.toLp (F (u θ))),
      (memLp_paramDirectionalDeriv hgrad α).coeFn_toLp, hF.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  rw [norm_lp_two_sq_eq_integral hdiff_ae, tangentLoss_def]

end TangentLossLp

/-! ### 2. Orthonormal Galerkin Reduced-Order Models (Example 3.1, Part 1) -/

section GalerkinLinear

private lemma summable_spectral_decay {C γ : ℝ} (hγ : 1 < γ) :
    Summable fun j : ℕ ↦ C * ((j : ℝ) + 1) ^ (-γ) := by
  have hbase : Summable fun j : ℕ ↦ (j : ℝ) ^ (-γ) := Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-γ) :=
    (_root_.summable_nat_add_iff 1).mpr hbase
  simpa only [Nat.cast_add, Nat.cast_one] using hshift.mul_left C

/-- For any `C ≥ 0`, `γ > 1`, and `ε_bar > 0`, the `p`-series tail
`∑' j, C * ((j + m : ℝ) + 1) ^ (-γ)` is strictly smaller than `ε_bar ^ 2` for sufficiently large
truncation dimension `m : ℕ`. -/
theorem exists_spectral_tail_lt {C γ ε_bar : ℝ} (hC : 0 ≤ C) (hγ : 1 < γ) (hε : 0 < ε_bar) :
    ∃ m : ℕ, ∑' j : ℕ, C * (((j + m : ℕ) : ℝ) + 1) ^ (-γ) < ε_bar ^ 2 := by
  let a : ℕ → ℝ := fun j ↦ C * ((j : ℝ) + 1) ^ (-γ)
  have ha : Summable a := summable_spectral_decay hγ
  have htend : Tendsto (fun m : ℕ ↦ ∑' j : ℕ, a (j + m)) atTop (𝓝 0) := by
    have hconv : Tendsto (fun m : ℕ ↦ (∑' j : ℕ, a j) - ∑ j ∈ Finset.range m, a j) atTop
        (𝓝 ((∑' j : ℕ, a j) - ∑' j : ℕ, a j)) :=
      tendsto_const_nhds.sub ha.hasSum.tendsto_sum_nat
    rw [sub_self] at hconv
    refine hconv.congr fun m ↦ ?_
    linarith [ha.sum_add_tsum_nat_add m]
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend (ε_bar ^ 2) (sq_pos_of_pos hε)
  have hm0 := hm m le_rfl
  refine ⟨m, ?_⟩
  have hnn : 0 ≤ ∑' j : ℕ, a (j + m) :=
    tsum_nonneg fun j ↦ mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hm0
  simpa only [a] using hm0

/-- Finite-dimensional linear Galerkin reduced-order model
`u_θ(x) = ∑ j : Fin m, θ j * φ_fn j x`. -/
def galerkinROM {X : Type*} (φ_fn : ℕ → X → ℝ) (m : ℕ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : X) : ℝ :=
  ∑ j : Fin m, θ j * φ_fn j x

theorem galerkinROM_def {X : Type*} (φ_fn : ℕ → X → ℝ) (m : ℕ) :
    galerkinROM φ_fn m = fun θ x ↦ ∑ j : Fin m, θ j * φ_fn j x := rfl

@[simp, grind =]
theorem galerkinROM_apply {X : Type*} (φ_fn : ℕ → X → ℝ) (m : ℕ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : X) :
    galerkinROM φ_fn m θ x = ∑ j : Fin m, θ j * φ_fn j x := rfl

/-- Coordinate parameter derivative `∂_{θ_j} (galerkinROM φ_fn m θ x) = φ_fn j x`. -/
theorem partialDeriv_galerkinROM {X : Type*} (φ_fn : ℕ → X → ℝ) (m : ℕ)
    (θ : EuclideanSpace ℝ (Fin m)) (j : Fin m) (x : X) :
    partialDeriv j (fun θ' ↦ galerkinROM φ_fn m θ' x) θ = φ_fn j x := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    ∑ i : Fin m, φ_fn i x • EuclideanSpace.proj (𝕜 := ℝ) i
  have heq : (fun θ' ↦ galerkinROM φ_fn m θ' x) = L := by
    ext θ'; simp [L, galerkinROM_apply, mul_comm]
  rw [heq, partialDeriv_clm]
  simp [L, EuclideanSpace.single]

/-- Parameter directional derivative
`∇_θ (galerkinROM φ_fn m θ)(x) · α = galerkinROM φ_fn m α x`. -/
@[grind =]
theorem paramDirectionalDeriv_galerkinROM {X : Type*} (φ_fn : ℕ → X → ℝ) (m : ℕ)
    (θ α : EuclideanSpace ℝ (Fin m)) (x : X) :
    paramDirectionalDeriv (galerkinROM φ_fn m) θ α x = galerkinROM φ_fn m α x := by
  rw [paramDirectionalDeriv_eq_sum, galerkinROM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_galerkinROM]

private lemma galerkinROM_toLp_eq_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} {φ_fn : ℕ → X → ℝ}
    (hφ_lp : ∀ j : ℕ, MemLp (φ_fn j) 2 μ)
    (hφ_eq : ∀ j : ℕ, (hφ_lp j).toLp (φ_fn j) = φ j)
    (m : ℕ) (θ : EuclideanSpace ℝ (Fin m)) :
    ∃ hu : MemLp (galerkinROM φ_fn m θ) 2 μ,
      hu.toLp (galerkinROM φ_fn m θ) = ∑ j : Fin m, θ j • φ j ∧
      ‖hu.toLp (galerkinROM φ_fn m θ)‖ ^ 2 = ‖θ‖ ^ 2 := by
  have hu : MemLp (galerkinROM φ_fn m θ) 2 μ := by
    rw [funext (galerkinROM_apply φ_fn m θ)]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hφ_lp j).const_mul (θ j)
  have htoLp : hu.toLp (galerkinROM φ_fn m θ) = ∑ j : Fin m, θ j • φ j := by
    rw [Lp.ext_iff]
    have hterm : ∀ᵐ x ∂μ, ∀ j : Fin m, ⇑(θ j • φ j) x = θ j * φ_fn j x := by
      rw [ae_all_iff]; intro j; rw [← hφ_eq j]
      filter_upwards [Lp.coeFn_smul (θ j) ((hφ_lp j).toLp (φ_fn j)), (hφ_lp j).coeFn_toLp]
        with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
    filter_upwards [hu.coeFn_toLp, Lp.coeFn_finsetSum Finset.univ (fun j : Fin m ↦ θ j • φ j),
      hterm] with x hxu hxS hxt
    simp only [hxu, hxS, Finset.sum_apply, hxt, galerkinROM_apply]
  refine ⟨hu, htoLp, ?_⟩
  rw [htoLp, ← real_inner_self_eq_norm_sq, sum_inner]
  have horth : (∑ i : Fin m, ⟪θ i • φ i, ∑ j : Fin m, θ j • φ j⟫_ℝ) =
      ∑ i : Fin m, (θ i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        φ.orthonormal.1 i, one_pow, mul_one, sq]
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right,
        φ.orthonormal.2 (Fin.val_ne_of_ne hji.symm), mul_zero, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [horth, EuclideanSpace.real_norm_sq_eq]

private lemma norm_galerkin_proj_sub_sq_le_tail {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : HilbertBasis ℕ ℝ H) {C γ : ℝ} (hγ : 1 < γ)
    {f : H} (hf : MemSpectralDecayClass φ C γ f) (m : ℕ) :
    ‖(∑ j : Fin m, ⟪f, φ j⟫_ℝ • φ j) - f‖ ^ 2 ≤
      ∑' j : ℕ, C * (((j + m : ℕ) : ℝ) + 1) ^ (-γ) := by
  let g : H := (∑ j : Fin m, ⟪f, φ j⟫_ℝ • φ j) - f
  have hrepr_lt : ∀ k : ℕ, (hk : k < m) → φ.repr g k = 0 := fun k hk ↦ by
    rw [φ.repr_apply_apply, inner_sub_right, inner_sum, Finset.sum_eq_single ⟨k, hk⟩]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, φ.orthonormal.1 k, one_pow, mul_one,
        real_inner_comm (φ k) f, sub_self]
    · intro j _ hjk
      have hne : k ≠ (j : ℕ) := fun hval ↦ hjk (Fin.ext hval.symm)
      rw [real_inner_smul_right, φ.orthonormal.2 hne, mul_zero]
    · intro hk_mem; exact (hk_mem (Finset.mem_univ _)).elim
  have hrepr_ge : ∀ k : ℕ, m ≤ k → φ.repr g k = -⟪f, φ k⟫_ℝ := fun k _ ↦ by
    rw [φ.repr_apply_apply, inner_sub_right, inner_sum]
    have hsum0 : ∑ x : Fin m, ⟪φ k, ⟪f, φ x⟫_ℝ • φ x⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [real_inner_smul_right, φ.orthonormal.2 (by omega), mul_zero]
    rw [hsum0, zero_sub, real_inner_comm (φ k) f]
  have hhs := lp.hasSum_inner (𝕜 := ℝ) (φ.repr g) (φ.repr g)
  rw [real_inner_self_eq_norm_sq, φ.repr.norm_map] at hhs
  have hsum_sq : Summable fun i : ℕ ↦ (φ.repr g i) ^ 2 := by
    simpa only [RCLike.inner_apply, conj_trivial, sq] using hhs.summable
  have htsum_eq : ‖g‖ ^ 2 = ∑' i : ℕ, (φ.repr g i) ^ 2 := by
    simpa only [RCLike.inner_apply, conj_trivial, sq] using hhs.tsum_eq.symm
  rw [htsum_eq, ← hsum_sq.sum_add_tsum_nat_add m]
  have hhead : ∑ i ∈ Finset.range m, (φ.repr g i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hrepr_lt i (Finset.mem_range.mp hi), zero_pow two_ne_zero]
  rw [hhead, zero_add]
  have hdom : Summable fun j : ℕ ↦ C * (((j + m : ℕ) : ℝ) + 1) ^ (-γ) :=
    (_root_.summable_nat_add_iff m).mpr (summable_spectral_decay hγ)
  refine Summable.tsum_le_tsum (fun j ↦ ?_) ((_root_.summable_nat_add_iff m).mpr hsum_sq) hdom
  rw [hrepr_ge (j + m) (Nat.le_add_left m j), neg_sq, ← sq_abs]
  exact hf (j + m)

/-- **Example 3.1, Part 1 (Galerkin orthonormal ROM tangent projection bound)**: if `φ_fn`
represents an orthonormal `HilbertBasis` `φ` of `Lp ℝ 2 μ` and `F(u) ∈ 𝓖^{C, γ}` (`C ≥ 0`,
`γ > 1`) whenever `‖u‖_{L^2(μ)}^2 ≤ C_0` (`C_0 > 0`), then for every `ε_bar > 0` there exists
`m : ℕ` such that `galerkinROM φ_fn m` on `Metric.ball 0 (√C_0)` satisfies
`HasTangentProjectionBound` with tolerance `ε_bar`. -/
theorem hasTangentProjectionBound_galerkinROM {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} {φ_fn : ℕ → X → ℝ}
    (hφ_lp : ∀ j : ℕ, MemLp (φ_fn j) 2 μ)
    (hφ_eq : ∀ j : ℕ, (hφ_lp j).toLp (φ_fn j) = φ j)
    {F : (X → ℝ) → X → ℝ} {C γ C_0 : ℝ} (hC : 0 ≤ C) (hγ : 1 < γ) (hC0 : 0 < C_0)
    (hF_decay : ∀ (m : ℕ) (θ : EuclideanSpace ℝ (Fin m)), ‖θ‖ ^ 2 ≤ C_0 →
      ∃ hF : MemLp (F (galerkinROM φ_fn m θ)) 2 μ,
        MemSpectralDecayClass φ C γ (hF.toLp (F (galerkinROM φ_fn m θ))))
    {ε_bar : ℝ} (hε : 0 < ε_bar) :
    ∃ m : ℕ,
      HasTangentProjectionBound (galerkinROM φ_fn m) F μ
        (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt C_0)) ε_bar := by
  obtain ⟨m, hm⟩ := exists_spectral_tail_lt hC hγ hε
  refine ⟨m, fun θ hθ ↦ ?_⟩
  have hθ_norm : ‖θ‖ ≤ Real.sqrt C_0 := by
    have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt C_0)) ⊆
        Metric.closedBall 0 (Real.sqrt C_0) := closure_ball_subset_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right] using hcl hθ
  have hθ_sq : ‖θ‖ ^ 2 ≤ C_0 := by
    calc ‖θ‖ ^ 2 ≤ (Real.sqrt C_0) ^ 2 := pow_le_pow_left₀ (norm_nonneg θ) hθ_norm 2
      _ = C_0 := Real.sq_sqrt hC0.le
  obtain ⟨hF, hdec⟩ := hF_decay m θ hθ_sq
  have hgrad : ∀ j : Fin m,
      MemLp (fun x ↦ partialDeriv j (fun θ' ↦ galerkinROM φ_fn m θ' x) θ) 2 μ := fun j ↦ by
    simpa only [partialDeriv_galerkinROM] using hφ_lp j
  let f_lp : Lp ℝ 2 μ := hF.toLp (F (galerkinROM φ_fn m θ))
  let α : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ ⟪f_lp, φ j⟫_ℝ
  refine ⟨hgrad, hF, α, ?_⟩
  rw [tangentLoss_eq_norm_lp_sq hgrad hF α]
  have hsum_eq : (∑ j : Fin m,
      α j • (hgrad j).toLp (fun x ↦ partialDeriv j (fun θ' ↦ galerkinROM φ_fn m θ' x) θ)) =
      ∑ j : Fin m, ⟪f_lp, φ j⟫_ℝ • φ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hto : (hgrad j).toLp (fun x ↦ partialDeriv j (fun θ' ↦ galerkinROM φ_fn m θ' x) θ) =
        φ j := by
      rw [← hφ_eq j, MemLp.toLp_eq_toLp_iff]
      exact .of_forall fun x ↦ partialDeriv_galerkinROM φ_fn m θ j x
    rw [hto]; rfl
  rw [hsum_eq, Real.sqrt_sq (norm_nonneg _)]
  have hsq_le := (norm_galerkin_proj_sub_sq_le_tail φ hγ hdec m).trans hm.le
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hε.le))

/-- Family-level `HasArbitraryTangentProjection` consequence for `m ↦ galerkinROM φ_fn m`. -/
theorem hasArbitraryTangentProjection_galerkinROM {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} {φ_fn : ℕ → X → ℝ}
    (hφ_lp : ∀ j : ℕ, MemLp (φ_fn j) 2 μ)
    (hφ_eq : ∀ j : ℕ, (hφ_lp j).toLp (φ_fn j) = φ j)
    {F : (X → ℝ) → X → ℝ} {C γ C_0 : ℝ} (hC : 0 ≤ C) (hγ : 1 < γ) (hC0 : 0 < C_0)
    (hF_decay : ∀ (m : ℕ) (θ : EuclideanSpace ℝ (Fin m)), ‖θ‖ ^ 2 ≤ C_0 →
      ∃ hF : MemLp (F (galerkinROM φ_fn m θ)) 2 μ,
        MemSpectralDecayClass φ C γ (hF.toLp (F (galerkinROM φ_fn m θ)))) :
    HasArbitraryTangentProjection (fun m : ℕ ↦ galerkinROM φ_fn m) F μ := by
  rw [hasArbitraryTangentProjection_iff]
  intro ε_bar hε
  obtain ⟨m, hbound⟩ := hasTangentProjectionBound_galerkinROM hφ_lp hφ_eq hC hγ hC0 hF_decay hε
  exact ⟨m, Metric.ball 0 (Real.sqrt C_0), Metric.isOpen_ball, Metric.isBounded_ball,
    ⟨0, Metric.mem_ball_self (Real.sqrt_pos.mpr hC0)⟩, hbound⟩

end GalerkinLinear

/-! ### 3. Smooth `Real.tanh` DNN Reduced-Order Models (Example 3.1, Part 2) -/

section DNNGalerkin

/-- Parameterized single-hidden-layer `Real.tanh` vector feature map
`φ̂(x; η) ∈ EuclideanSpace ℝ (Fin m)` with flat parameter vector
`η ∈ EuclideanSpace ℝ (Fin (w * d + w + m * w + m))`. -/
def dnnFeatureVec (d m w : ℕ)
    (η : EuclideanSpace ℝ (Fin (w * d + w + m * w + m)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦
    (∑ l : Fin w,
      η ⟨w * d + w + (finProdFinEquiv (j, l)).1,
        by have := (finProdFinEquiv (j, l)).2; omega⟩ *
      Real.tanh ((∑ q : Fin d,
        η ⟨(finProdFinEquiv (l, q)).1,
          by have := (finProdFinEquiv (l, q)).2; omega⟩ * x q) +
        η ⟨w * d + l.1, by omega⟩)) +
    η ⟨w * d + w + m * w + j.1, by omega⟩

theorem dnnFeatureVec_def (d m w : ℕ) :
    dnnFeatureVec d m w = fun η x ↦
      (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦
        (∑ l : Fin w,
          η ⟨w * d + w + (finProdFinEquiv (j, l)).1,
            by have := (finProdFinEquiv (j, l)).2; omega⟩ *
          Real.tanh ((∑ q : Fin d,
            η ⟨(finProdFinEquiv (l, q)).1,
              by have := (finProdFinEquiv (l, q)).2; omega⟩ * x q) +
            η ⟨w * d + l.1, by omega⟩)) +
        η ⟨w * d + w + m * w + j.1, by omega⟩ := rfl

@[simp, grind =]
theorem dnnFeatureVec_apply (d m w : ℕ)
    (η : EuclideanSpace ℝ (Fin (w * d + w + m * w + m)))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    dnnFeatureVec d m w η x j =
      (∑ l : Fin w,
        η ⟨w * d + w + (finProdFinEquiv (j, l)).1,
          by have := (finProdFinEquiv (j, l)).2; omega⟩ *
        Real.tanh ((∑ q : Fin d,
          η ⟨(finProdFinEquiv (l, q)).1,
            by have := (finProdFinEquiv (l, q)).2; omega⟩ * x q) +
          η ⟨w * d + l.1, by omega⟩)) +
      η ⟨w * d + w + m * w + j.1, by omega⟩ := rfl

/-- Single-hidden-layer `Real.tanh` neural reduced-order model
`u_θ(x) = ⟪c, φ̂(x; η)⟫_ℝ + b` from Example 3.1 (`θ = (η, c, b)` via
`splitOutputROM (dnnFeatureVec d m w)`). -/
def dnnGalerkinROM (d m w : ℕ) :
    EuclideanSpace ℝ (Fin ((w * d + w + m * w + m) + m + 1)) →
      EuclideanSpace ℝ (Fin d) → ℝ :=
  splitOutputROM (dnnFeatureVec d m w)

theorem dnnGalerkinROM_def (d m w : ℕ) :
    dnnGalerkinROM d m w = splitOutputROM (dnnFeatureVec d m w) := rfl

private lemma contDiff_dnnFeatureVec_coord (d m w : ℕ) (j : Fin m) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (w * d + w + m * w + m)) ×
      EuclideanSpace ℝ (Fin d) ↦ (dnnFeatureVec d m w z.1 z.2).ofLp j) := by
  have h1 : ∀ idx : Fin (w * d + w + m * w + m),
      ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (w * d + w + m * w + m)) ×
        EuclideanSpace ℝ (Fin d) ↦ z.1.ofLp idx) := fun idx ↦
    (EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff.comp contDiff_fst
  have h2 : ∀ q : Fin d,
      ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (w * d + w + m * w + m)) ×
        EuclideanSpace ℝ (Fin d) ↦ z.2.ofLp q) := fun q ↦
    (EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp contDiff_snd
  simp only [dnnFeatureVec_apply]
  refine (ContDiff.sum (s := (Finset.univ : Finset (Fin w))) fun l _ ↦
    (h1 ⟨w * d + w + (finProdFinEquiv (j, l)).1,
      by have := (finProdFinEquiv (j, l)).2; omega⟩).mul ?_).add
    (h1 ⟨w * d + w + m * w + j.1, by omega⟩)
  exact contDiff_tanh.comp
    ((ContDiff.sum (s := (Finset.univ : Finset (Fin d))) fun q _ ↦
      (h1 ⟨(finProdFinEquiv (l, q)).1,
        by have := (finProdFinEquiv (l, q)).2; omega⟩).mul (h2 q)).add
      (h1 ⟨w * d + l.1, by omega⟩))

/-- Joint `C^∞` smoothness of `(η, x) ↦ dnnFeatureVec d m w η x`. -/
theorem contDiff_dnnFeatureVec (d m w : ℕ) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (w * d + w + m * w + m)) ×
      EuclideanSpace ℝ (Fin d) ↦ dnnFeatureVec d m w z.1 z.2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun j ↦ contDiff_dnnFeatureVec_coord d m w j)

private lemma pack_dnnFeatureVec (d m w : ℕ)
    (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin m) (Fin w) ℝ) (b₂ : Fin m → ℝ) :
    ∃ η₀ : EuclideanSpace ℝ (Fin (w * d + w + m * w + m)),
      ∀ (x : EuclideanSpace ℝ (Fin d)) (j : Fin m),
        dnnFeatureVec d m w η₀ x j =
          (singleHiddenVecANN d m w W₁ b₁ W₂ b₂).realizeEuclid Real.tanh rfl rfl x j := by
  let e1 : Fin w × Fin d ≃ Fin (w * d) := finProdFinEquiv
  let e2 : Fin m × Fin w ≃ Fin (m * w) := finProdFinEquiv
  let raw : Fin (w * d + w + m * w + m) → ℝ := fun idx ↦
    if h1 : idx.1 < w * d then
      W₁ (e1.symm ⟨idx.1, h1⟩).1 (e1.symm ⟨idx.1, h1⟩).2
    else if h2 : idx.1 < w * d + w then
      b₁ ⟨idx.1 - w * d, by omega⟩
    else if h3 : idx.1 < w * d + w + m * w then
      W₂ (e2.symm ⟨idx.1 - (w * d + w), by omega⟩).1
        (e2.symm ⟨idx.1 - (w * d + w), by omega⟩).2
    else b₂ ⟨idx.1 - (w * d + w + m * w), by omega⟩
  let η₀ : EuclideanSpace ℝ (Fin (w * d + w + m * w + m)) := (WithLp.equiv 2 _).symm raw
  refine ⟨η₀, fun x j ↦ ?_⟩
  rw [dnnFeatureVec_apply, singleHiddenVecANN_realizeEuclid_apply_coord]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    · change raw ⟨w * d + w + (e2 (j, l)).1, _⟩ = W₂ j l
      have h1 : ¬ (w * d + w + (e2 (j, l)).1 < w * d) := by omega
      have h2 : ¬ (w * d + w + (e2 (j, l)).1 < w * d + w) := by omega
      have h3 : w * d + w + (e2 (j, l)).1 < w * d + w + m * w := by have := (e2 (j, l)).2; omega
      dsimp only [raw]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
      have hsub : (⟨w * d + w + (e2 (j, l)).1 - (w * d + w), by omega⟩ : Fin (m * w)) =
          e2 (j, l) := by ext; simp
      rw [hsub, e2.symm_apply_apply]
    · congr 1; congr 1
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        congr 1
        change raw ⟨(e1 (l, q)).1, _⟩ = W₁ l q
        have h1 : (e1 (l, q)).1 < w * d := (e1 (l, q)).2
        dsimp only [raw]; rw [dite_eq_left h1]
        have heq : (⟨(e1 (l, q)).1, h1⟩ : Fin (w * d)) = e1 (l, q) := rfl
        rw [heq, e1.symm_apply_apply]
      · change raw ⟨w * d + l.1, _⟩ = b₁ l
        have h1 : ¬ (w * d + l.1 < w * d) := by omega
        have h2 : w * d + l.1 < w * d + w := by omega
        dsimp only [raw]; rw [dite_eq_right h1, dite_eq_left h2]
        congr 1; ext; simp
  · change raw ⟨w * d + w + m * w + j.1, _⟩ = b₂ j
    have h1 : ¬ (w * d + w + m * w + j.1 < w * d) := by omega
    have h2 : ¬ (w * d + w + m * w + j.1 < w * d + w) := by omega
    have h3 : ¬ (w * d + w + m * w + j.1 < w * d + w + m * w) := by omega
    dsimp only [raw]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
    congr 1; ext; simp

private lemma paramDirectionalDeriv_splitOutputROM_mkSplitParam_zero {m_hid d_L : ℕ} {X : Type*}
    {h : EuclideanSpace ℝ (Fin m_hid) → X → EuclideanSpace ℝ (Fin d_L)}
    {θ : EuclideanSpace ℝ (Fin (m_hid + d_L + 1))} {x : X}
    (hh : ContDiff ℝ 1 (fun η ↦ h η x))
    (α_c : EuclideanSpace ℝ (Fin d_L)) :
    paramDirectionalDeriv (splitOutputROM h) θ (mkSplitParam 0 α_c 0) x =
      ⟪α_c, h (splitHiddenParam θ) x⟫_ℝ := by
  let v := mkSplitParam (0 : EuclideanSpace ℝ (Fin m_hid)) α_c 0
  have hdiff_θ : DifferentiableAt ℝ (fun θ' ↦ splitOutputROM h θ' x) θ :=
    (contDiff_splitOutputROM_param hh).differentiable one_ne_zero |>.differentiableAt
  have hline : ∀ t : ℝ, splitOutputROM h (θ + t • v) x =
      splitOutputROM h θ x + t * ⟪α_c, h (splitHiddenParam θ) x⟫_ℝ := fun t ↦ by
    have hhid_t : splitHiddenParam (θ + t • v) = splitHiddenParam θ := by
      ext i
      have hv0 : v (Fin.castAdd (d_L + 1) i) = 0 := by simp [v, mkSplitParam_def, i.2]
      simp [splitHiddenParam_apply, hv0]
    have hw_t : splitOutputWeight (θ + t • v) = splitOutputWeight θ + t • α_c := by
      ext j
      have hvj : v (Fin.castAdd 1 (Fin.natAdd m_hid j)) = α_c j := by simp [v, mkSplitParam_def]
      simp [splitOutputWeight_apply, hvj]
    have hb_t : splitOutputBias (θ + t • v) = splitOutputBias θ := by
      have hvb : v (Fin.last (m_hid + d_L)) = 0 := by simp [v, mkSplitParam_def]
      simp [splitOutputBias_def, hvb]
    rw [splitOutputROM_apply, splitOutputROM_apply, hhid_t, hw_t, hb_t, inner_add_left,
      real_inner_smul_left]; ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ splitOutputROM h (θ + t • v) x)
      ⟪α_c, h (splitHiddenParam θ) x⟫_ℝ 0 := by
    simp_rw [hline]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      ⟪α_c, h (splitHiddenParam θ) x⟫_ℝ).const_add (splitOutputROM h θ x)
  have hd2 : HasDerivAt (fun t : ℝ ↦ splitOutputROM h (θ + t • v) x)
      (paramDirectionalDeriv (splitOutputROM h) θ v x) 0 := by
    rw [paramDirectionalDeriv_eq_fderiv]
    have ht : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have hf0 : HasFDerivAt (fun θ' ↦ splitOutputROM h θ' x)
        (fderiv ℝ (fun θ' ↦ splitOutputROM h θ' x) θ) (θ + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hdiff_θ.hasFDerivAt
    exact hf0.comp_hasDerivAt (0 : ℝ) ht
  exact hd2.unique hd1

private lemma norm_toLp_sub_le_of_pointwise {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    {M : ℝ} (hM : 0 ≤ M)
    (hfg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |f x - g x| ≤ M) :
    ‖hf.toLp f - hg.toLp g‖ ≤
      M * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hsub_ae : ⇑(hf.toLp f - hg.toLp g) =ᵐ[volume.restrict Ω] fun x ↦ f x - g x := by
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
      with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  have hint_le : ∫ x in Ω, (f x - g x) ^ 2 ≤
      (M * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2 := by
    calc ∫ x in Ω, (f x - g x) ^ 2
        ≤ ∫ _x in Ω, M ^ 2 := by
          refine integral_mono_ae (hf.sub hg).integrable_sq (integrable_const (M ^ 2)) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hfg x hx) 2)
      _ = volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * M ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ = (M * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm]
  have hrhs_nn : 0 ≤ M * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    mul_nonneg hM (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), norm_lp_two_sq_eq_integral hsub_ae, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hint_le

private def splitOutputParamSet {m_hid m : ℕ} (η₀ : EuclideanSpace ℝ (Fin m_hid))
    (δ_η r_c δ_b : ℝ) : Set (EuclideanSpace ℝ (Fin (m_hid + m + 1))) :=
  {θ | splitHiddenParam θ ∈ Metric.ball η₀ δ_η ∧
    splitOutputWeight θ ∈ Metric.ball 0 r_c ∧
    splitOutputBias θ ∈ Metric.ball (0 : ℝ) δ_b}

private lemma splitOutputParamSet_props {m_hid m : ℕ} (η₀ : EuclideanSpace ℝ (Fin m_hid))
    {δ_η r_c δ_b : ℝ} (hδη : 0 < δ_η) (hrc : 0 < r_c) (hδb : 0 < δ_b) :
    let Θ := splitOutputParamSet (m := m) η₀ δ_η r_c δ_b
    IsOpen Θ ∧ IsBounded Θ ∧ Θ.Nonempty ∧
      closure Θ ⊆ {θ' | splitHiddenParam θ' ∈ Metric.closedBall η₀ δ_η ∧
        splitOutputWeight θ' ∈ Metric.closedBall 0 r_c ∧
        splitOutputBias θ' ∈ Metric.closedBall (0 : ℝ) δ_b} := by
  intro Θ
  have hhid_cont : Continuous (splitHiddenParam (m_hid := m_hid) (d_L := m)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd (m + 1) i)).continuous)
  have hwt_cont : Continuous (splitOutputWeight (m_hid := m_hid) (d_L := m)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 1 (Fin.natAdd m_hid j))).continuous)
  have hbias_cont : Continuous (splitOutputBias (m_hid := m_hid) (d_L := m)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (m_hid + m))).continuous
  have hopen : IsOpen Θ :=
    (Metric.isOpen_ball.preimage hhid_cont).inter
      ((Metric.isOpen_ball.preimage hwt_cont).inter (Metric.isOpen_ball.preimage hbias_cont))
  have hne : Θ.Nonempty := ⟨mkSplitParam η₀ 0 0, by
    simp [Θ, splitOutputParamSet, Metric.mem_ball, hδη, hrc, hδb]⟩
  have hcl : closure Θ ⊆ {θ' | splitHiddenParam θ' ∈ Metric.closedBall η₀ δ_η ∧
      splitOutputWeight θ' ∈ Metric.closedBall 0 r_c ∧
      splitOutputBias θ' ∈ Metric.closedBall (0 : ℝ) δ_b} := by
    refine closure_minimal (fun θ' hθ' ↦ ⟨Metric.ball_subset_closedBall hθ'.1,
      Metric.ball_subset_closedBall hθ'.2.1, Metric.ball_subset_closedBall hθ'.2.2⟩) ?_
    exact (Metric.isClosed_closedBall.preimage hhid_cont).inter
      ((Metric.isClosed_closedBall.preimage hwt_cont).inter
        (Metric.isClosed_closedBall.preimage hbias_cont))
  have hbdd : IsBounded Θ := by
    let B : ℝ := ‖η₀‖ + δ_η + r_c + δ_b
    have hB_nn : 0 ≤ B := by positivity
    rw [isBounded_iff_forall_norm_le]
    refine ⟨((m_hid + m + 1 : ℕ) : ℝ) * B, fun θ hθ ↦ ?_⟩
    have hη_le : ‖splitHiddenParam θ‖ ≤ ‖η₀‖ + δ_η := by
      have hd : dist (splitHiddenParam θ) η₀ < δ_η := hθ.1
      linarith [norm_sub_norm_le (splitHiddenParam θ) η₀, dist_eq_norm (splitHiddenParam θ) η₀]
    have hc_le : ‖splitOutputWeight θ‖ ≤ r_c := by
      have hc_lt := Metric.mem_ball.mp hθ.2.1
      rw [dist_zero_right] at hc_lt; exact hc_lt.le
    have hb_le : |splitOutputBias θ| ≤ δ_b := by
      have hb_lt := Metric.mem_ball.mp hθ.2.2
      rw [Real.dist_eq, sub_zero] at hb_lt; exact hb_lt.le
    have hcoord : ∀ k : Fin (m_hid + m + 1), |θ k| ≤ B := fun k ↦ by
      by_cases hk : k.1 < m_hid
      · let i : Fin m_hid := ⟨k.1, hk⟩
        have hk_eq : k = Fin.castAdd (m + 1) i := by ext; rfl
        have hval : θ k = splitHiddenParam θ i := congrArg (fun idx ↦ θ idx) hk_eq
        have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (splitHiddenParam θ) i).trans hη_le
        rw [hval]; dsimp only [B]; linarith
      · by_cases hk' : k.1 < m_hid + m
        · let j : Fin m := ⟨k.1 - m_hid, by omega⟩
          have hk_eq : k = Fin.castAdd 1 (Fin.natAdd m_hid j) := by ext; simp [j]; omega
          have hval : θ k = splitOutputWeight θ j := congrArg (fun idx ↦ θ idx) hk_eq
          have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (splitOutputWeight θ) j).trans hc_le
          rw [hval]; dsimp only [B]; linarith [norm_nonneg η₀]
        · have hk_eq : k = Fin.last (m_hid + m) := by ext; simp; omega
          have hval : θ k = splitOutputBias θ := congrArg (fun idx ↦ θ idx) hk_eq
          rw [hval]; dsimp only [B]; linarith [norm_nonneg η₀]
    have hsq_le : ‖θ‖ ^ 2 ≤ (((m_hid + m + 1 : ℕ) : ℝ) * B) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ k : Fin (m_hid + m + 1), (θ k) ^ 2
          ≤ ∑ _k : Fin (m_hid + m + 1), B ^ 2 := Finset.sum_le_sum fun k _ ↦
            (sq_abs (θ k)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2)
        _ = ((m_hid + m + 1 : ℕ) : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (((m_hid + m + 1 : ℕ) : ℝ) * B) ^ 2 := by
            have h1 : (1 : ℝ) ≤ ((m_hid + m + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_pos (m_hid + m)
            nlinarith [sq_nonneg B]
    exact (Real.sqrt_sq (norm_nonneg θ)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hB_nn)))
  exact ⟨hopen, hbdd, hne, hcl⟩

private lemma splitOutputROM_joint_contDiff {d m m_hid : ℕ}
    {h : EuclideanSpace ℝ (Fin m_hid) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hh_smooth : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m_hid) × EuclideanSpace ℝ (Fin d) ↦
      h z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m_hid + m + 1)) × EuclideanSpace ℝ (Fin d) ↦
      splitOutputROM h z.1 z.2) := by
  have hhid_cd : ContDiff ℝ ∞ (splitHiddenParam (m_hid := m_hid) (d_L := m)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m_hid ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd (m + 1) i)).contDiff)
  have hwt_cd : ContDiff ℝ ∞ (splitOutputWeight (m_hid := m_hid) (d_L := m)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 1 (Fin.natAdd m_hid j))).contDiff)
  have hbias_cd : ContDiff ℝ ∞ (splitOutputBias (m_hid := m_hid) (d_L := m)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (m_hid + m))).contDiff
  change ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m_hid + m + 1)) × EuclideanSpace ℝ (Fin d) ↦
    ⟪splitOutputWeight z.1, h (splitHiddenParam z.1) z.2⟫_ℝ + splitOutputBias z.1)
  exact ((hwt_cd.comp contDiff_fst).inner ℝ
    (hh_smooth.comp ((hhid_cd.comp contDiff_fst).prodMk contDiff_snd))).add
      (hbias_cd.comp contDiff_fst)

private lemma splitOutputROM_partialDeriv_memLp {d m m_hid : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {h : EuclideanSpace ℝ (Fin m_hid) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hjoint_cd : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin (m_hid + m + 1)) × EuclideanSpace ℝ (Fin d) ↦
        splitOutputROM h z.1 z.2))
    (θ : EuclideanSpace ℝ (Fin (m_hid + m + 1))) (k : Fin (m_hid + m + 1)) :
    MemLp (fun x ↦ partialDeriv k (fun θ' ↦ splitOutputROM h θ' x) θ) 2 (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let ek := EuclideanSpace.single k (1 : ℝ)
  have hpd_eq : (fun x ↦ partialDeriv k (fun θ' ↦ splitOutputROM h θ' x) θ) =
      fun x ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m_hid + m + 1)) ×
        EuclideanSpace ℝ (Fin d) ↦ splitOutputROM h z.1 z.2) (θ, x) (ek, 0) := by
    ext x
    have hf_at := (hjoint_cd.differentiable (by decide)).differentiableAt (x := (θ, x)).hasFDerivAt
    have hinl : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin (m_hid + m + 1)) ↦ (θ', x))
        (ContinuousLinearMap.inl ℝ _ _) θ :=
      (hasFDerivAt_id θ).prodMk (hasFDerivAt_const x θ)
    have hcomp := hf_at.comp θ hinl
    have hcomp' : HasFDerivAt (fun θ' ↦ splitOutputROM h θ' x) _ θ := hcomp
    rw [partialDeriv_apply, hcomp'.fderiv]; rfl
  have hpd_cont : Continuous (fun x ↦ partialDeriv k (fun θ' ↦ splitOutputROM h θ' x) θ) := by
    rw [hpd_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (ek, (0 : EuclideanSpace ℝ (Fin d)))).continuous.comp
      ((hjoint_cd.continuous_fderiv (by decide)).comp (continuous_const.prodMk continuous_id))
  obtain ⟨M_k, hM_k⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hpd_cont.continuousOn
  refine MemLp.of_bound hpd_cont.aestronglyMeasurable.restrict M_k ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hM_k x (subset_closure hx)

private lemma exists_splitOutputROM_hasTangentProjectionBound {d m m_hid : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))}
    {φ_fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_lp : ∀ j : ℕ, MemLp (φ_fn j) 2 (volume.restrict Ω))
    (hφ_eq : ∀ j : ℕ, (hφ_lp j).toLp (φ_fn j) = φ j)
    {F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C γ C_0 : ℝ} (hC : 0 < C) (hγ : 1 < γ) (hC0 : 0 < C_0)
    (hF_decay : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ u →
      ∀ hu : MemLp u 2 (volume.restrict Ω), ‖hu.toLp u‖ ^ 2 ≤ C_0 →
        ∃ hF : MemLp (F u) 2 (volume.restrict Ω),
          MemSpectralDecayClass φ C γ (hF.toLp (F u)))
    {ε_bar : ℝ} (hε : 0 < ε_bar) (hm_pos : 0 < m)
    (hm_tail : ∑' j : ℕ, C * (((j + m : ℕ) : ℝ) + 1) ^ (-γ) < (ε_bar / 2) ^ 2)
    {h : EuclideanSpace ℝ (Fin m_hid) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hh_smooth : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m_hid) × EuclideanSpace ℝ (Fin d) ↦
      h z.1 z.2))
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ1 : τ ≤ ε_bar / (2 * (m : ℝ) * Real.sqrt C *
      (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) + 1)))
    (hτ2 : τ ≤ 1 / ((m : ℝ) *
      (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) + 1)))
    {η₀ : EuclideanSpace ℝ (Fin m_hid)}
    (hη₀_approx : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ j : Fin m,
      |h η₀ x j - φ_fn j x| < τ / 2) :
    ∃ Θ : Set (EuclideanSpace ℝ (Fin (m_hid + m + 1))),
      IsOpen Θ ∧ IsBounded Θ ∧ Θ.Nonempty ∧
        HasTangentProjectionBound (splitOutputROM h) F (volume.restrict Ω) Θ ε_bar := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let r_c : ℝ := Real.sqrt C_0 / 3
  have hrc_pos : 0 < r_c := by positivity
  let vol_sq : ℝ := Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))
  let vol_factor : ℝ := vol_sq + 1
  have hvf_pos : 0 < vol_factor := by positivity
  have hvol_le : vol_sq ≤ vol_factor := le_add_of_nonneg_right zero_le_one
  let K_prod := Metric.closedBall η₀ 1 ×ˢ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have huc :=
    ((isCompact_closedBall η₀ 1).prod hΩ.isCompact_closure).uniformContinuousOn_of_continuous
      hh_smooth.continuous.continuousOn
  obtain ⟨δ_raw, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (τ / 2) (half_pos hτ_pos)
  let δ_η : ℝ := min (δ_raw / 2) 1
  have hδη_pos : 0 < δ_η := lt_min (half_pos hδ_pos) zero_lt_one
  have hφ_hat_err : ∀ η ∈ Metric.closedBall η₀ δ_η,
      ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ j : Fin m,
        |h η x j - φ_fn j x| ≤ τ := fun η hη x hx j ↦ by
    have hη1 : η ∈ Metric.closedBall η₀ 1 :=
      Metric.closedBall_subset_closedBall (min_le_right _ _) hη
    have hdist_lt : dist (η, x) (η₀, x) < δ_raw := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (Metric.mem_closedBall.mp hη).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hstep1 : ‖h η x - h η₀ x‖ < τ / 2 := by
      simpa only [dist_eq_norm] using hδ_uc (η, x) ⟨hη1, hx⟩ (η₀, x)
        ⟨Metric.mem_closedBall_self zero_le_one, hx⟩ hdist_lt
    have hcoord1 : |h η x j - h η₀ x j| ≤ τ / 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (h η x - h η₀ x) j).trans hstep1.le
    linarith [abs_sub_le (h η x j) (h η₀ x j) (φ_fn j x), hη₀_approx x hx j]
  let δ_b : ℝ := r_c / vol_factor
  have hδb_pos : 0 < δ_b := div_pos hrc_pos hvf_pos
  obtain ⟨hΘ_open, hΘ_bdd, hΘ_ne, hcl_sub⟩ :=
    splitOutputParamSet_props (m := m) η₀ hδη_pos hrc_pos hδb_pos
  have hjoint_cd := splitOutputROM_joint_contDiff hh_smooth
  refine ⟨splitOutputParamSet η₀ δ_η r_c δ_b, hΘ_open, hΘ_bdd, hΘ_ne, fun θ hθ ↦ ?_⟩
  obtain ⟨hη_cl, hc_cl, hb_cl⟩ := hcl_sub hθ
  let η := splitHiddenParam θ; let c := splitOutputWeight θ; let b := splitOutputBias θ
  have hc_norm : ‖c‖ ≤ r_c := by simpa [Metric.mem_closedBall, dist_zero_right] using hc_cl
  have hb_abs : |b| ≤ δ_b := by simpa [Metric.mem_closedBall, Real.dist_eq] using hb_cl
  have hfeat_cont : ∀ j : Fin m, Continuous (fun x ↦ h η x j) := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hh_smooth.continuous).comp
      (continuous_const.prodMk continuous_id)
  have hfeat_lp : ∀ j : Fin m, MemLp (fun x ↦ h η x j) 2 μ := fun j ↦ by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn (hfeat_cont j).continuousOn
    refine MemLp.of_bound ((hfeat_cont j).aestronglyMeasurable.restrict) M ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hM x (subset_closure hx)
  have hfeat_err_lp : ∀ j : Fin m,
      ‖(hfeat_lp j).toLp (fun x ↦ h η x j) - φ j‖ ≤ τ * vol_factor := fun j ↦ by
    rw [← hφ_eq j]
    exact (norm_toLp_sub_le_of_pointwise hΩ (hfeat_lp j) (hφ_lp j) hτ_pos.le
      (fun x hx ↦ hφ_hat_err η hη_cl x (subset_closure hx) j)).trans
      (mul_le_mul_of_nonneg_left hvol_le hτ_pos.le)
  have hu_smooth : ContDiff ℝ ∞ (splitOutputROM h θ) :=
    hjoint_cd.comp (contDiff_const.prodMk contDiff_id)
  have hrom_eq : splitOutputROM h θ = fun x ↦ (∑ j : Fin m, c j * h η x j) + b := by
    ext x; rw [splitOutputROM_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [c, η, b, star_trivial, dotProduct]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hu_lp : MemLp (splitOutputROM h θ) 2 μ := by
    rw [hrom_eq]
    exact (memLp_finsetSum Finset.univ fun j _ ↦ (hfeat_lp j).const_mul (c j)).add (memLp_const b)
  obtain ⟨hgal_lp, hgal_eq, hgal_norm_sq⟩ := galerkinROM_toLp_eq_sum hφ_lp hφ_eq m c
  have hu_norm_le : ‖hu_lp.toLp (splitOutputROM h θ)‖ ≤ Real.sqrt C_0 := by
    let b_lp : Lp ℝ 2 μ := (memLp_const b).toLp (fun _ ↦ b)
    have hdecomp : hu_lp.toLp (splitOutputROM h θ) =
        hgal_lp.toLp (galerkinROM φ_fn m c) +
        (∑ j : Fin m, c j • ((hfeat_lp j).toLp (fun x ↦ h η x j) - φ j)) + b_lp := by
      rw [hgal_eq, Lp.ext_iff]
      have ht1 : ∀ᵐ x ∂μ, ∀ j : Fin m, ⇑(c j • φ j) x = c j * φ_fn j x := by
        rw [ae_all_iff]; intro j; rw [← hφ_eq j]
        filter_upwards [Lp.coeFn_smul (c j) ((hφ_lp j).toLp (φ_fn j)), (hφ_lp j).coeFn_toLp]
          with x hx1 hx2; rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      have ht2 : ∀ᵐ x ∂μ, ∀ j : Fin m,
          ⇑(c j • ((hfeat_lp j).toLp (fun x ↦ h η x j) - φ j)) x =
            c j * (h η x j - φ_fn j x) := by
        rw [ae_all_iff]; intro j; rw [← hφ_eq j]
        filter_upwards [Lp.coeFn_smul (c j) ((hfeat_lp j).toLp _ - (hφ_lp j).toLp _),
          Lp.coeFn_sub ((hfeat_lp j).toLp _) ((hφ_lp j).toLp _),
          (hfeat_lp j).coeFn_toLp, (hφ_lp j).coeFn_toLp] with x hx1 hx2 hx3 hx4
        rw [hx1, Pi.smul_apply, hx2, Pi.sub_apply, hx3, hx4, smul_eq_mul]
      let diff_sum_lp : Lp ℝ 2 μ :=
        ∑ j : Fin m, c j • ((hfeat_lp j).toLp (fun x ↦ h η x j) - φ j)
      filter_upwards [hu_lp.coeFn_toLp,
        Lp.coeFn_add (∑ j : Fin m, c j • φ j + diff_sum_lp) b_lp,
        Lp.coeFn_add (∑ j : Fin m, c j • φ j) diff_sum_lp,
        Lp.coeFn_finsetSum Finset.univ (fun j : Fin m ↦ c j • φ j),
        Lp.coeFn_finsetSum Finset.univ
          (fun j : Fin m ↦ c j • ((hfeat_lp j).toLp (fun x ↦ h η x j) - φ j)),
        ht1, ht2, (memLp_const b).coeFn_toLp] with x hxu hxa1 hxa2 hxs1 hxs2 hxt1 hxt2 hxb
      rw [hxu, congrFun hrom_eq x, hxa1, Pi.add_apply, hxa2, Pi.add_apply, hxs1, hxs2, hxb]
      simp only [Finset.sum_apply, hxt1, hxt2, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hn_gal : ‖hgal_lp.toLp (galerkinROM φ_fn m c)‖ ≤ r_c := by
      have h1 : ‖hgal_lp.toLp (galerkinROM φ_fn m c)‖ = ‖c‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg c), hgal_norm_sq]
      exact h1.trans_le hc_norm
    have hn_diff : ‖∑ j : Fin m,
        c j • ((hfeat_lp j).toLp (fun x ↦ h η x j) - φ j)‖ ≤ r_c := by
      calc ‖∑ j : Fin m, c j • ((hfeat_lp j).toLp _ - φ j)‖
          ≤ ∑ j : Fin m, ‖c j • ((hfeat_lp j).toLp _ - φ j)‖ := norm_sum_le _ _
        _ = ∑ j : Fin m, |c j| * ‖(hfeat_lp j).toLp _ - φ j‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ _j : Fin m, r_c * (τ * vol_factor) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le c j).trans hc_norm)
              (hfeat_err_lp j) (norm_nonneg _) hrc_pos.le
        _ = (m : ℝ) * r_c * (τ * vol_factor) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ r_c := by
            have hpos_mv : 0 < (m : ℝ) * vol_factor := by positivity
            have hprod : τ * ((m : ℝ) * vol_factor) ≤ 1 := (le_div_iff₀ hpos_mv).mp hτ2
            nlinarith
    have hn_b : ‖b_lp‖ ≤ r_c := by
      let z_lp : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) 2 μ := memLp_const 0
      have hb0 : z_lp.toLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 := by
        rw [Lp.ext_iff]; exact z_lp.coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 μ).symm
      have hle := norm_toLp_sub_le_of_pointwise hΩ (memLp_const b) z_lp
        (abs_nonneg b) (fun _ _ ↦ by simp)
      rw [hb0, sub_zero] at hle
      calc ‖b_lp‖ ≤ |b| * vol_sq := hle
        _ ≤ δ_b * vol_factor := mul_le_mul hb_abs hvol_le (by positivity) (by positivity)
        _ = r_c := div_mul_cancel₀ r_c hvf_pos.ne'
    rw [hdecomp]
    calc ‖(hgal_lp.toLp _ + ∑ j : Fin m, c j • _) + b_lp‖
        ≤ ‖hgal_lp.toLp _ + ∑ j : Fin m, c j • _‖ + ‖b_lp‖ := norm_add_le _ _
      _ ≤ (‖hgal_lp.toLp _‖ + ‖∑ j : Fin m, c j • _‖) + ‖b_lp‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ ≤ r_c + r_c + r_c := add_le_add (add_le_add hn_gal hn_diff) hn_b
      _ = Real.sqrt C_0 := by dsimp [r_c]; ring
  have hu_sq_le : ‖hu_lp.toLp (splitOutputROM h θ)‖ ^ 2 ≤ C_0 :=
    (pow_le_pow_left₀ (norm_nonneg _) hu_norm_le 2).trans_eq (Real.sq_sqrt hC0.le)
  obtain ⟨hF, hdec⟩ := hF_decay (splitOutputROM h θ) hu_smooth hu_lp hu_sq_le
  have hgrad := splitOutputROM_partialDeriv_memLp hΩ hjoint_cd θ
  let f_lp : Lp ℝ 2 μ := hF.toLp (F (splitOutputROM h θ))
  let α_c : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ ⟪f_lp, φ j⟫_ℝ
  let α : EuclideanSpace ℝ (Fin (m_hid + m + 1)) := mkSplitParam 0 α_c 0
  refine ⟨hgrad, hF, α, ?_⟩
  rw [tangentLoss_eq_norm_lp_sq hgrad hF α]
  have hS_eq : (∑ k : Fin (m_hid + m + 1),
      α k • (hgrad k).toLp (fun x ↦ partialDeriv k (fun θ' ↦ splitOutputROM h θ' x) θ)) =
      ∑ j : Fin m, α_c j • (hfeat_lp j).toLp (fun x ↦ h η x j) := by
    have hS1 := toLp_paramDirectionalDeriv_eq_sum hgrad α
    simp only [paramTangentBasisLp_def] at hS1
    rw [← hS1, Lp.ext_iff]
    have ht : ∀ᵐ x ∂μ, ∀ j : Fin m,
        ⇑(α_c j • (hfeat_lp j).toLp (fun y ↦ h η y j)) x = α_c j * h η x j := by
      rw [ae_all_iff]; intro j
      filter_upwards [Lp.coeFn_smul (α_c j) ((hfeat_lp j).toLp _), (hfeat_lp j).coeFn_toLp]
        with x hx1 hx2; rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
    filter_upwards [(memLp_paramDirectionalDeriv hgrad α).coeFn_toLp,
      Lp.coeFn_finsetSum Finset.univ (fun j : Fin m ↦ α_c j • (hfeat_lp j).toLp _), ht]
      with x hx1 hx2 hxt
    have hh_x : ContDiff ℝ 1 (fun η' ↦ h η' x) :=
      (hh_smooth.comp (contDiff_id.prodMk contDiff_const)).of_le (by decide)
    rw [hx1, paramDirectionalDeriv_splitOutputROM_mkSplitParam_zero hh_x α_c,
      EuclideanSpace.inner_eq_star_dotProduct, hx2]
    simp only [η, Finset.sum_apply, hxt, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hS_eq, Real.sqrt_sq (norm_nonneg _)]
  have hsplit : (∑ j : Fin m, α_c j • (hfeat_lp j).toLp (fun x ↦ h η x j)) - f_lp =
      (∑ j : Fin m, α_c j • ((hfeat_lp j).toLp (fun x ↦ h η x j) - φ j)) +
        ((∑ j : Fin m, ⟪f_lp, φ j⟫_ℝ • φ j) - f_lp) := by
    have hαc_eq : ∑ j : Fin m, ⟪f_lp, φ j⟫_ℝ • φ j = ∑ j : Fin m, α_c j • φ j := rfl
    rw [hαc_eq]; simp only [smul_sub, Finset.sum_sub_distrib]; abel
  have hα_le : ∀ j : Fin m, |α_c j| ≤ Real.sqrt C := fun j ↦ by
    have hrpow_le : ((j : ℝ) + 1) ^ (-γ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by linarith)
    have hsq : |α_c j| ^ 2 ≤ C := by
      change |⟪f_lp, φ j⟫_ℝ| ^ 2 ≤ C
      calc |⟪f_lp, φ j⟫_ℝ| ^ 2 ≤ C * ((j : ℝ) + 1) ^ (-γ) := hdec j
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hrpow_le hC.le
        _ = C := mul_one C
    exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have herr1 : ‖∑ j : Fin m, α_c j • ((hfeat_lp j).toLp (fun x ↦ h η x j) - φ j)‖ ≤
      ε_bar / 2 := by
    calc ‖∑ j : Fin m, α_c j • ((hfeat_lp j).toLp _ - φ j)‖
        ≤ ∑ j : Fin m, ‖α_c j • ((hfeat_lp j).toLp _ - φ j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, |α_c j| * ‖(hfeat_lp j).toLp _ - φ j‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin m, Real.sqrt C * (τ * vol_factor) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hα_le j) (hfeat_err_lp j) (norm_nonneg _) (Real.sqrt_nonneg C)
      _ = (m : ℝ) * Real.sqrt C * vol_factor * τ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ε_bar / 2 := by
          have hpos_denom : 0 < 2 * (m : ℝ) * Real.sqrt C * vol_factor := by positivity
          have hτ1' : τ * (2 * (m : ℝ) * Real.sqrt C * vol_factor) ≤ ε_bar :=
            (le_div_iff₀ hpos_denom).mp hτ1
          linarith
  have herr2 : ‖(∑ j : Fin m, ⟪f_lp, φ j⟫_ℝ • φ j) - f_lp‖ ≤ ε_bar / 2 := by
    have hsq := (norm_galerkin_proj_sub_sq_le_tail φ hγ hdec m).trans hm_tail.le
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (half_pos hε).le))
  rw [hsplit]
  calc ‖(∑ j : Fin m, α_c j • _) + ((∑ j : Fin m, ⟪f_lp, φ j⟫_ℝ • φ j) - f_lp)‖
      ≤ ‖∑ j : Fin m, α_c j • _‖ + ‖(∑ j : Fin m, ⟪f_lp, φ j⟫_ℝ • φ j) - f_lp‖ :=
        norm_add_le _ _
    _ ≤ ε_bar / 2 + ε_bar / 2 := add_le_add herr1 herr2
    _ = ε_bar := add_halves ε_bar

/-- **Example 3.1, Part 2 (Smooth `Real.tanh` DNN reduced-order model tangent projection bound)**:
on any bounded open domain `Ω ⊆ EuclideanSpace ℝ (Fin d)`, given continuous basis representatives
`φ_fn` on `closure Ω` for a `HilbertBasis` `φ` of `Lp ℝ 2 (volume.restrict Ω)` such that
`F(u) ∈ 𝓖^{C, γ}` (`C > 0`, `γ > 1`) whenever `u` is smooth (`ContDiff ℝ ∞`) and
`‖u‖_{L^2(Ω)}^2 ≤ C_0` (`C_0 > 0`), for every `ε_bar > 0` there exist `m w : ℕ` and a nonempty
bounded open parameter domain `Θ` on which `dnnGalerkinROM d m w` satisfies
`HasTangentProjectionBound` with tolerance `ε_bar`. -/
theorem exists_dnnGalerkinROM_hasTangentProjectionBound {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))}
    {φ_fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : ∀ j : ℕ, ContinuousOn (φ_fn j) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hφ_lp : ∀ j : ℕ, MemLp (φ_fn j) 2 (volume.restrict Ω))
    (hφ_eq : ∀ j : ℕ, (hφ_lp j).toLp (φ_fn j) = φ j)
    {F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C γ C_0 : ℝ} (hC : 0 < C) (hγ : 1 < γ) (hC0 : 0 < C_0)
    (hF_decay : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ u →
      ∀ hu : MemLp u 2 (volume.restrict Ω), ‖hu.toLp u‖ ^ 2 ≤ C_0 →
        ∃ hF : MemLp (F u) 2 (volume.restrict Ω),
          MemSpectralDecayClass φ C γ (hF.toLp (F u)))
    {ε_bar : ℝ} (hε : 0 < ε_bar) :
    ∃ (m w : ℕ) (Θ : Set (EuclideanSpace ℝ (Fin ((w * d + w + m * w + m) + m + 1)))),
      IsOpen Θ ∧ IsBounded Θ ∧ Θ.Nonempty ∧
        HasTangentProjectionBound (dnnGalerkinROM d m w) F (volume.restrict Ω) Θ ε_bar := by
  obtain ⟨m0, hm0⟩ := exists_spectral_tail_lt hC.le hγ (half_pos hε)
  let m : ℕ := max m0 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right m0 1)
  have hm_tail : ∑' j : ℕ, C * (((j + m : ℕ) : ℝ) + 1) ^ (-γ) < (ε_bar / 2) ^ 2 := by
    refine lt_of_le_of_lt ?_ hm0
    have hdom0 : Summable fun j : ℕ ↦ C * (((j + m0 : ℕ) : ℝ) + 1) ^ (-γ) :=
      (_root_.summable_nat_add_iff m0).mpr (summable_spectral_decay hγ)
    have hdom : Summable fun j : ℕ ↦ C * (((j + m : ℕ) : ℝ) + 1) ^ (-γ) :=
      (_root_.summable_nat_add_iff m).mpr (summable_spectral_decay hγ)
    refine Summable.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left ?_ hC.le) hdom hdom0
    have hle : ((j + m0 : ℕ) : ℝ) + 1 ≤ ((j + m : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left (le_max_left m0 1) j) 1
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  let vol_factor : ℝ := Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) + 1
  have hvf_pos : 0 < vol_factor := by positivity
  let τ : ℝ := min (ε_bar / (2 * (m : ℝ) * Real.sqrt C * vol_factor))
    (1 / ((m : ℝ) * vol_factor))
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  have hφ_vec_cont : ContinuousOn
      (fun x ↦ (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ φ_fn j x)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun j ↦ hφ_cont j)
  obtain ⟨w, W₁, b₁, W₂, b₂, happrox⟩ :=
    exists_singleHiddenVecANN_params_tanh_approx_pi d m hΩ.isCompact_closure hφ_vec_cont
      (half_pos hτ_pos)
  obtain ⟨η₀, hη₀_eval⟩ := pack_dnnFeatureVec d m w W₁ b₁ W₂ b₂
  obtain ⟨Θ, hΘ_open, hΘ_bdd, hΘ_ne, hbound⟩ :=
    exists_splitOutputROM_hasTangentProjectionBound hΩ hφ_lp hφ_eq hC hγ hC0 hF_decay hε
      hm_pos hm_tail (contDiff_dnnFeatureVec d m w) hτ_pos (min_le_left _ _) (min_le_right _ _)
      (η₀ := η₀) (fun x hx j ↦ by rw [hη₀_eval x j]; exact happrox x hx j)
  exact ⟨m, w, Θ, hΘ_open, hΘ_bdd, hΘ_ne, hbound⟩

end DNNGalerkin

end Papers.arxiv_2302_00045

end
