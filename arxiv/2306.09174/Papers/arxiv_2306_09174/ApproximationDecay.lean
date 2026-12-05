module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Potts, Pascal Schröter, "ANOVA
   approximation with mixed tensor product basis on scattered points", arXiv:2306.09174,
   https://arxiv.org/abs/2306.09174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09174.AnalyticSensitivityValues
public import Papers.arxiv_2306_09174.IndexSets

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Projection Error Bounds and Asymptotic Decay Rates in Section 5.2

Formalization of the theoretical projection-error and asymptotic decay analysis in Section 5.2
(`\label{sec:5.2}`, lines 989–1000) of Daniel Potts and Pascal Schröter, *ANOVA approximation with
mixed tensor product basis on scattered points* (`NFMT.tex`), built
on `Papers.«arxiv-2306.09174».IndexSets` and `Papers.«arxiv-2306.09174».AnalyticSensitivityValues`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2306.09174»`:

* **Orthogonal projection, best-approximation optimality, and Parseval remainder**:
  * `instHasOrthogonalProjectionModeSpanLp`,
    `partialSumLp_eq_starProjection_modeSpanLp`,
    `norm_sub_partialSumLp_le`,
    `instHasOrthogonalProjectionMapToLpMixedPoly`,
    `partialSumLp_mixed_eq_starProjection_poly`,
    `norm_sq_sub_partialSumLp_eq`.
* **2D interaction space `\mathbf{d}_3 = (\exp, \cos)^\top` and `f_{\{1,3\}}`**:
  * `nfmtSig3`, `nfmtSig3_def`, `mixedIndex3`, `mixedIndex3_def`, `mixedIndex3_zero`,
    `mixedIndex3_one`, `nfmtF2Term13`, `nfmtF2Term13_def`, `nfmtF2Term13_ae_eq`,
    `repr_nfmtF2Term13_of_ne_zero`, `repr_nfmtF2Term13`, `norm_sq_nfmtF2Term13_eq_probVariance`,
    `norm_sq_nfmtF2Term13`, `norm_repr_nfmtF2Term13_le`.
* **Tail bounds, explicit `O(N^{-3})` projection error, and logarithmic oversampling**:
  * `tsum_inv_pow_four_ge_le`,
    `norm_sq_sub_partialSumLp_nfmtF2Term13_eq`,
    `norm_sq_sub_partialSumLp_nfmtF2Term13_le`,
    `norm_sq_sub_partialSumLp_nfmtF2Term13_oversampling_le`.
* **Pure-Fourier `\Omega(|k|^{-1})` / `\Omega(N^{-1})` contrast for `f_{\{3\}}`**:
  * `gExpExp`, `gExpExp_def`, `repr_gExpExp`,
    `nfmtF2Term3Exp`, `nfmtF2Term3Exp_def`, `nfmtF2Term3Exp_ae_eq`,
    `repr_nfmtF2Term3Exp_zero`, `repr_nfmtF2Term3Exp_of_ne_zero`,
    `norm_repr_nfmtF2Term3Exp_ge`, `inv_le_norm_repr_nfmtF2Term3Exp`,
    `fourier_projection_error_nfmtF2Term3Exp_ge_const`,
    `fourier_projection_error_nfmtF2Term3Exp_ge`,
    `norm_sq_nfmtF2Term3Exp`.

## Source correspondence

* `NFMT.tex`, Section `\label{sec:5.2}` (lines 989–1000):
  * Quadratic mixed-coefficient decay `|c_{\mathbf{k}}^{\mathbf{d}_2}(f_{\{1,3\}})| \le C k_1^{-2}
    k_2^{-2}` (line 991): `nfmtSig3`, `nfmtF2Term13`, `repr_nfmtF2Term13`,
    `norm_repr_nfmtF2Term13_le`.
  * Projection error decomposition onto `\mathcal{T}_{\mathcal{I}_{\mathbf{N}}^{\mathbf{d}_3}}
    (\mathcal{B}^{\mathbf{d}_3})`, best-approximation lower bound, and explicit
    `C_1 N^{-3} + C_2 N^{-6} = O(N^{-3})` bound (lines 991–999):
    `partialSumLp_eq_starProjection_modeSpanLp`, `norm_sub_partialSumLp_le`,
    `partialSumLp_mixed_eq_starProjection_poly`, `tsum_inv_pow_four_ge_le`,
    `norm_sq_sub_partialSumLp_nfmtF2Term13_eq`, `norm_sq_sub_partialSumLp_nfmtF2Term13_le`.
  * Logarithmic oversampling rate `O(M^{-3/2} \log(M)^{3/2})` (line 999):
    `norm_sq_sub_partialSumLp_nfmtF2Term13_oversampling_le`.
  * Pure-Fourier lower decay contrast `|c_k^{\exp}(f_{\{3\}})| = \Omega(|k|^{-1})` and
    `\Omega(N^{-1})` Fourier projection error (line 999): `nfmtF2Term3Exp`,
    `repr_nfmtF2Term3Exp_of_ne_zero`, `inv_le_norm_repr_nfmtF2Term3Exp`,
    `fourier_projection_error_nfmtF2Term3Exp_ge`.

## Formalization notes

1. **Sign typo in logarithmic oversampling decay exponent (lines 989 and 1022 vs line 999)**:
   `NFMT.tex` writes `M^{-\frac{3}{2}}\log(m)^{-\frac{3}{2}}` on line 989 (also using
   lowercase `m` for `M`) and `7M^{-\frac{3}{2}}\log(M)^{-\frac{3}{2}}` in the legend of Figure
   `\ref{dg:3}` (line 1022), whereas line 999 (and the actual plot curve `7/x^1.66*ln(x)^1.66` on
   line 1012) has the positive logarithmic exponent `M^{-\frac{3}{2}}\log(M)^{\frac{3}{2}}`
   (`norm_sq_sub_partialSumLp_nfmtF2Term13_oversampling_le`).
2. **Omitted axis-strip, bandwidth indexing, and dropped square in lines 995–996**: `NFMT.tex`
   (line 995) retains only one one-sided axis strip `\sum_{k_1=1}^N \sum_{k_2=N+1}^\infty` (using
   `N` instead of the half-bandwidth `N/2` from `\eqref{eq:1}` and omitting both negative
   exponential frequencies `k_1 < 0` and the symmetric strip `|k_1| \ge N/2, 1 \le k_2 < N/2`),
   and line 996 omits the exponent `2` on `\sum_{k=N+1}^\infty k^{-4}`. Covering all three omitted
   regions for `M = N / 2` yields the same `C_1 N^{-3} + C_2 N^{-6} = O(N^{-3})` rate in
   `norm_sq_sub_partialSumLp_nfmtF2Term13_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_09174

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. Orthogonal Projection and Parseval Remainder for Finite Partial Sums -/

section PartialSumProjection

variable {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
  (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))

/-- Every finite mode span `modeSpanLp b (I : Set κ)` is finite-dimensional, hence complete, and
admits an orthogonal projection in `L²(μ)`. -/
scoped instance instHasOrthogonalProjectionModeSpanLp (I : Finset κ) :
    (modeSpanLp b (I : Set κ)).HasOrthogonalProjection := by
  have hfin : Module.Finite ℂ (modeSpanLp b (I : Set κ)) := by
    rw [modeSpanLp_def]
    exact FiniteDimensional.span_of_finite ℂ (I.finite_toSet.image b)
  have hcomp : CompleteSpace (modeSpanLp b (I : Set κ)) :=
    FiniteDimensional.completeSpace ℂ (modeSpanLp b (I : Set κ))
  exact .ofCompleteSpace _

/-- Finite partial sum `partialSumLp b I f` equals the orthogonal projection of `f` onto the
finite mode span `modeSpanLp b (I : Set κ)`. -/
theorem partialSumLp_eq_starProjection_modeSpanLp (I : Finset κ) (f : Lp ℂ 2 μ) :
    partialSumLp b I f = (modeSpanLp b (I : Set κ)).starProjection f := by
  classical
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · exact (mem_modeSpanLp_finset_iff b I _).mpr ⟨fun k ↦ basisCoeff b f k, partialSumLp_def b I f⟩
  · intro w hw
    rw [modeSpanLp_def] at hw
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
    rintro _ ⟨k, hk, rfl⟩
    rw [inner_eq_zero_symm]
    have hcoeff : inner ℂ (b k) (f - partialSumLp b I f) = 0 := by
      rw [← basisCoeff_eq_inner, basisCoeff_sub, basisCoeff_partialSumLp_of_mem b hk, sub_self]
    exact hcoeff

/-- Best `L²(μ)`-approximation optimality: `partialSumLp b I f` minimizes the distance to `f`
over the finite mode span `modeSpanLp b (I : Set κ)`. -/
theorem norm_sub_partialSumLp_le (I : Finset κ) (f : Lp ℂ 2 μ) {g : Lp ℂ 2 μ}
    (hg : g ∈ modeSpanLp b (I : Set κ)) :
    ‖f - partialSumLp b I f‖ ≤ ‖f - g‖ := by
  let K := modeSpanLp b (I : Set κ)
  let p := partialSumLp b I f
  have hp_proj : p = K.starProjection f := partialSumLp_eq_starProjection_modeSpanLp b I f
  have horth : inner ℂ (f - p) (p - g) = 0 := by
    rw [hp_proj]
    exact Submodule.starProjection_inner_eq_zero f (K.starProjection f - g)
      (K.sub_mem (K.starProjection_apply_mem f) hg)
  have hpyth : ‖f - g‖ ^ 2 = ‖f - p‖ ^ 2 + ‖p - g‖ ^ 2 := by
    rw [show f - g = (f - p) + (p - g) by abel]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsq : ‖f - p‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by linarith [sq_nonneg ‖p - g‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K₁ K₂ : Submodule ℂ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) (f : E) :
    K₁.starProjection f = K₂.starProjection f := by
  subst h
  rfl

/-- Every finite mixed polynomial subspace mapped into `L²(mixedMeasure sig)` admits an orthogonal
projection. -/
scoped instance instHasOrthogonalProjectionMapToLpMixedPoly {ι : Type*} [Fintype ι]
    (sig : ι → BasisKind) (I : Finset (MixedIndex sig)) :
    (Submodule.map (ContinuousMap.toLp 2 (mixedMeasure sig) ℂ).toLinearMap
      (mixedPolySubmodule sig (I : Set (MixedIndex sig)))).HasOrthogonalProjection := by
  rw [map_toLp_mixedPolySubmodule_eq_modeSpanLp]
  infer_instance

/-- On a mixed product space, `partialSumLp (mixedHilbertBasis sig) I f` equals the orthogonal
projection onto the `L²` image of the finite mixed polynomial space
`\mathcal{T}_{\mathcal{I}}(\mathcal{B}^{\mathbf{d}})`. -/
theorem partialSumLp_mixed_eq_starProjection_poly {ι : Type*} [Fintype ι]
    (sig : ι → BasisKind) (I : Finset (MixedIndex sig)) (f : Lp ℂ 2 (mixedMeasure sig)) :
    partialSumLp (mixedHilbertBasis sig) I f =
      (Submodule.map (ContinuousMap.toLp 2 (mixedMeasure sig) ℂ).toLinearMap
        (mixedPolySubmodule sig (I : Set (MixedIndex sig)))).starProjection f := by
  rw [partialSumLp_eq_starProjection_modeSpanLp]
  exact starProjection_congr (map_toLp_mixedPolySubmodule_eq_modeSpanLp sig I).symm f

/-- Exact squared `L²(μ)` approximation error of a finite Hilbert-basis partial sum:
`‖f - partialSumLp b I f‖ ^ 2 = ∑' k : {k : κ // k ∉ I}, ‖b.repr f k.1‖ ^ 2`. -/
theorem norm_sq_sub_partialSumLp_eq (I : Finset κ) (f : Lp ℂ 2 μ) :
    ‖f - partialSumLp b I f‖ ^ 2 = ∑' k : {k : κ // k ∉ I}, ‖b.repr f k.1‖ ^ 2 := by
  classical
  have hparseval :
      HasSum (fun k : κ ↦ ‖b.repr (f - partialSumLp b I f) k‖ ^ 2)
        (‖f - partialSumLp b I f‖ ^ 2) := by
    simpa only [basisCoeff_apply] using hasSum_sq_norm_basisCoeff b (f - partialSumLp b I f)
  have hcoord : ∀ k : κ,
      b.repr (f - partialSumLp b I f) k = if k ∈ I then 0 else b.repr f k := by
    intro k
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    simp_rw [← basisCoeff_apply]
    rw [basisCoeff_partialSumLp b I f k]
    split_ifs <;> simp
  have hsub :
      Function.support (fun k : κ ↦ ‖b.repr (f - partialSumLp b I f) k‖ ^ 2) ⊆
        {k : κ | k ∉ I} := by
    intro k hk
    by_contra hkmem
    have hmem : k ∈ I := not_not.mp hkmem
    apply hk
    dsimp only
    rw [hcoord k, ite_eq_left hmem]
    simp
  have hres := (hasSum_subtype_iff_of_support_subset hsub).mpr hparseval
  refine hres.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
  have hk : k.1 ∉ I := k.2
  dsimp only [Function.comp_apply]
  rw [hcoord k.1, ite_eq_right hk]

end PartialSumProjection

/-! ### 2. 2D Interaction Space `d_3 = (exp, cos)^T` and `f_{1,3}` -/

section Term13

/-- Two-dimensional mixed basis signature `(\exp, \cos)^\top` for the `{0, 2}` interaction
component. -/
@[reducible, expose] def nfmtSig3 : Fin 2 → BasisKind
  | ⟨0, _⟩ => .exp
  | ⟨1, _⟩ => .cos

/-- Defining equation for `nfmtSig3`. -/
theorem nfmtSig3_def : nfmtSig3 = ![BasisKind.exp, BasisKind.cos] := by
  ext i
  fin_cases i <;> rfl

/-- Dependent 2-tuple frequency index in `MixedIndex nfmtSig3`. -/
@[expose] def mixedIndex3 (k0 : ℤ) (k1 : ℕ) : MixedIndex nfmtSig3
  | ⟨0, _⟩ => k0
  | ⟨1, _⟩ => k1

/-- Defining equation for `mixedIndex3`. -/
theorem mixedIndex3_def (k0 : ℤ) (k1 : ℕ) :
    mixedIndex3 k0 k1 = fun j : Fin 2 ↦ match j with | ⟨0, _⟩ => k0 | ⟨1, _⟩ => k1 := by
  unfold mixedIndex3
  rfl

/-- Zeroth coordinate of `mixedIndex3`. -/
@[simp, grind =] theorem mixedIndex3_zero (k0 : ℤ) (k1 : ℕ) : mixedIndex3 k0 k1 0 = k0 := rfl

/-- First coordinate of `mixedIndex3`. -/
@[simp, grind =] theorem mixedIndex3_one (k0 : ℤ) (k1 : ℕ) : mixedIndex3 k0 k1 1 = k1 := rfl

private lemma memLp_liftIco_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp (AddCircle.liftIco (1 : ℝ) 0 f) 2 BasisKind.exp.measure := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hmeas : Measurable (AddCircle.liftIco (1 : ℝ) 0 f) := by
    change Measurable (f ∘ Subtype.val ∘ AddCircle.measurableEquivIco (1 : ℝ) 0)
    exact hf.measurable.comp
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  refine MemLp.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2
  exact hM _ ⟨hx.1, by linarith [hx.2]⟩

private lemma exp_repr_liftIco_eq {f : ℝ → ℂ}
    (hf : MemLp (AddCircle.liftIco (1 : ℝ) 0 f) 2 BasisKind.exp.measure) (k : ℤ) :
    BasisKind.exp.hilbertBasis.repr (hf.toLp (AddCircle.liftIco (1 : ℝ) 0 f)) k =
      _root_.fourierCoeffOn zero_lt_one f k := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rw [BasisKind.hilbertBasis_exp, _root_.fourierBasis_repr,
    _root_.fourierCoeff_congr_ae hf.coeFn_toLp]
  simpa using _root_.fourierCoeff_liftIco_eq (T := (1 : ℝ)) (a := 0) f k

/-- Two-dimensional `{1, 3}` ANOVA interaction component
`f_{\{1,3\}}(x_0, x_1) = ((2x_0 - 1)^2 - 1/3)(x_1 - 1/2)` in `L²(mixedMeasure nfmtSig3)`. -/
def nfmtF2Term13 : Lp ℂ 2 (mixedMeasure nfmtSig3) :=
  TauCeti.L2piMul fun j : Fin 2 ↦ match j with
    | ⟨0, _⟩ => (4 : ℂ) • gExp3 - (4 : ℂ) • gExp2 + (2 / 3 : ℂ) • gExp1
    | ⟨1, _⟩ => gCos2 - (1 / 2 : ℂ) • gCos1

/-- Defining equation for `nfmtF2Term13`. -/
theorem nfmtF2Term13_def :
    nfmtF2Term13 = TauCeti.L2piMul fun j : Fin 2 ↦ match j with
      | ⟨0, _⟩ => (4 : ℂ) • gExp3 - (4 : ℂ) • gExp2 + (2 / 3 : ℂ) • gExp1
      | ⟨1, _⟩ => gCos2 - (1 / 2 : ℂ) • gCos1 := by
  unfold nfmtF2Term13
  rfl

/-- Almost-everywhere representative of `nfmtF2Term13` as
`((2x_0 - 1)^2 - 1/3)(x_1 - 1/2)` on `MixedDomain nfmtSig3`. -/
theorem nfmtF2Term13_ae_eq :
    (nfmtF2Term13 : MixedDomain nfmtSig3 → ℂ) =ᵐ[mixedMeasure nfmtSig3]
      fun x ↦
        AddCircle.liftIco (1 : ℝ) 0
            (fun t : ℝ ↦ (((2 * t - 1 : ℝ) ^ 2 - 1 / 3 : ℝ) : ℂ)) (x 0) *
          (((x 1 : ℝ) - 1 / 2 : ℝ) : ℂ) := by
  have hmem3 := memLp_liftIco_continuous (f := fun t : ℝ ↦ ((t : ℂ) ^ 2)) (by fun_prop)
  have hmem2 := memLp_liftIco_continuous (f := fun t : ℝ ↦ (t : ℂ)) (by fun_prop)
  have hg3 : (gExp3 : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
      AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (t : ℂ) ^ 2) := by
    rw [gExp3_def hmem3]
    exact hmem3.coeFn_toLp
  have hg2 : (gExp2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
      AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (t : ℂ)) := by
    rw [gExp2_def hmem2]
    exact hmem2.coeFn_toLp
  have hg1e : (gExp1 : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure] fun _ ↦ (1 : ℂ) := by
    rw [gExp1_def]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.exp.measure
      (1 : C(BasisKind.exp.Domain, ℂ))] with x hx
    simpa using hx
  have hgC2 : (gCos2 : unitInterval → ℂ) =ᵐ[BasisKind.cos.measure]
      fun y : unitInterval ↦ ((y : ℝ) : ℂ) := by
    rw [gCos2_def]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.cos.measure _
  have hgC1 : (gCos1 : unitInterval → ℂ) =ᵐ[BasisKind.cos.measure] fun _ ↦ (1 : ℂ) := by
    rw [gCos1_def]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.cos.measure
      (1 : C(BasisKind.cos.Domain, ℂ))] with y hy
    simpa using hy
  have hae0 :
      (((4 : ℂ) • gExp3 - (4 : ℂ) • gExp2 + (2 / 3 : ℂ) • gExp1 :
          Lp ℂ 2 BasisKind.exp.measure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
        AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (((2 * t - 1 : ℝ) ^ 2 - 1 / 3 : ℝ) : ℂ)) := by
    filter_upwards [Lp.coeFn_add ((4 : ℂ) • gExp3 - (4 : ℂ) • gExp2) ((2 / 3 : ℂ) • gExp1),
      Lp.coeFn_sub ((4 : ℂ) • gExp3) ((4 : ℂ) • gExp2),
      Lp.coeFn_smul (4 : ℂ) gExp3, Lp.coeFn_smul (4 : ℂ) gExp2,
      Lp.coeFn_smul (2 / 3 : ℂ) gExp1, hg3, hg2, hg1e]
      with x hadd hsub hs3 hs2 hs1 h3 h2 h1
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hs3, hs2, hs1, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, h3, h2, h1]
    simp only [AddCircle.liftIco, Set.domRestrict_apply, Function.comp_apply]
    push_cast
    ring
  have hae1 :
      ((gCos2 - (1 / 2 : ℂ) • gCos1 : Lp ℂ 2 BasisKind.cos.measure) :
          unitInterval → ℂ) =ᵐ[BasisKind.cos.measure]
        fun y : unitInterval ↦ (((y : ℝ) - 1 / 2 : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub gCos2 ((1 / 2 : ℂ) • gCos1),
      Lp.coeFn_smul (1 / 2 : ℂ) gCos1, hgC2, hgC1] with y hsub hs1 h2 h1
    rw [hsub, Pi.sub_apply, hs1, Pi.smul_apply, smul_eq_mul, h2, h1]
    push_cast
    ring
  have q0 := (Measure.quasiMeasurePreserving_eval (fun j ↦ (nfmtSig3 j).measure) 0).tendsto_ae hae0
  have q1 := (Measure.quasiMeasurePreserving_eval (fun j ↦ (nfmtSig3 j).measure) 1).tendsto_ae hae1
  rw [nfmtF2Term13_def]
  filter_upwards [TauCeti.coeFn_L2piMul (𝕜 := ℂ) (fun j : Fin 2 ↦ match j with
      | ⟨0, _⟩ => (4 : ℂ) • gExp3 - (4 : ℂ) • gExp2 + (2 / 3 : ℂ) • gExp1
      | ⟨1, _⟩ => gCos2 - (1 / 2 : ℂ) • gCos1), q0, q1] with x hx hx0 hx1
  rw [hx, Fin.prod_univ_two]
  dsimp only
  rw [hx0, hx1]

private lemma repr_gExpFactor13 (k0 : ℤ) :
    BasisKind.exp.hilbertBasis.repr
        ((4 : ℂ) • gExp3 - (4 : ℂ) • gExp2 + (2 / 3 : ℂ) • gExp1) k0 =
      if k0 = 0 then 0 else 2 / ((Real.pi : ℂ) ^ 2 * (k0 : ℂ) ^ 2) := by
  rw [map_add, map_sub, map_smul, map_smul, map_smul, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul,
    lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, repr_gExp1]
  by_cases hk0 : k0 = 0
  · subst hk0
    rw [repr_gExp3_zero, repr_gExp2_zero]
    simp
    norm_num
  · rw [repr_gExp3_of_ne_zero hk0, repr_gExp2_of_ne_zero hk0]
    simp only [hk0, ↓reduceIte]
    ring

private lemma repr_gCosFactor13 (k1 : ℕ) :
    BasisKind.cos.hilbertBasis.repr (gCos2 - (1 / 2 : ℂ) • gCos1) k1 =
      if k1 = 0 then 0
      else (Real.sqrt 2 : ℂ) * (((-1 : ℂ) ^ k1 - 1) / ((Real.pi : ℂ) ^ 2 * (k1 : ℂ) ^ 2)) := by
  rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    repr_gCos1]
  by_cases hk1 : k1 = 0
  · subst hk1
    rw [repr_gCos2_zero]
    simp
  · rw [repr_gCos2_of_ne_zero hk1]
    simp only [hk1, ↓reduceIte]
    ring

/-- Exact closed-form mixed Hilbert-basis coordinates of `nfmtF2Term13` when both coordinates are
nonzero. -/
theorem repr_nfmtF2Term13_of_ne_zero {k : MixedIndex nfmtSig3} (hk0 : k 0 ≠ 0) (hk1 : k 1 ≠ 0) :
    (mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k =
      2 * Real.sqrt 2 * ((-1 : ℂ) ^ (k 1) - 1) /
        ((Real.pi : ℂ) ^ 4 * (k 0 : ℂ) ^ 2 * (k 1 : ℂ) ^ 2) := by
  rw [nfmtF2Term13_def, mixedHilbertBasis_repr_L2piMul, Fin.prod_univ_two]
  dsimp only
  rw [repr_gExpFactor13 (k 0), repr_gCosFactor13 (k 1)]
  simp only [hk0, hk1, ↓reduceIte]
  ring

/-- Mixed Hilbert-basis coordinates of `nfmtF2Term13` agree with those of `nfmtF2Lp` at
`mixedIndex2 (k 0) 0 (k 1) 0` when `k 0 ≠ 0 ∧ k 1 ≠ 0`, and vanish otherwise. -/
theorem repr_nfmtF2Term13 (k : MixedIndex nfmtSig3) :
    (mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k =
      if k 0 ≠ 0 ∧ k 1 ≠ 0 then
        (mixedHilbertBasis nfmtSig2).repr nfmtF2Lp (mixedIndex2 (k 0) 0 (k 1) 0)
      else 0 := by
  by_cases h : k 0 ≠ 0 ∧ k 1 ≠ 0
  · rw [ite_eq_left h, repr_nfmtF2Term13_of_ne_zero h.1 h.2, repr_nfmtF2Lp]
    have hne : mixedIndex2 (k 0) 0 (k 1) 0 ≠ 0 :=
      fun heq ↦ h.1 (by simpa using congrFun heq 0)
    simp only [hne, ↓reduceIte, mixedIndex2_zero, mixedIndex2_one, mixedIndex2_two,
      mixedIndex2_three, h.1, h.2, ne_eq, not_false_eq_true, and_self, and_false, false_and]
  · rw [ite_eq_right h, nfmtF2Term13_def, mixedHilbertBasis_repr_L2piMul, Fin.prod_univ_two]
    dsimp only
    rw [repr_gExpFactor13 (k 0), repr_gCosFactor13 (k 1)]
    rcases not_and_or.mp h with hk0 | hk1
    · rw [not_not.mp hk0]
      simp
    · rw [not_not.mp hk1]
      simp

/-- Squared `L²` norm of `nfmtF2Term13` equals the variance `1 / 135` of the `{0, 2}` ANOVA term
of `nfmtF2Lp`. -/
theorem norm_sq_nfmtF2Term13_eq_probVariance :
    ‖nfmtF2Term13‖ ^ 2 =
      probVariance (mixedMeasure nfmtSig2)
        (anovaTerm (fun j ↦ (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis)
          {0, 2} nfmtF2Lp) := by
  classical
  have h1 : ‖nfmtF2Term13‖ ^ 2 =
      ∑' k : {k : MixedIndex nfmtSig3 // k 0 ≠ 0 ∧ k 1 ≠ 0},
        ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k.1‖ ^ 2 := by
    have hp : HasSum (fun k : MixedIndex nfmtSig3 ↦
        ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2) (‖nfmtF2Term13‖ ^ 2) := by
      simpa only [basisCoeff_apply] using
        hasSum_sq_norm_basisCoeff (mixedHilbertBasis nfmtSig3) nfmtF2Term13
    have hsub :
        Function.support
            (fun k : MixedIndex nfmtSig3 ↦ ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2) ⊆
          {k : MixedIndex nfmtSig3 | k 0 ≠ 0 ∧ k 1 ≠ 0} := by
      intro k hk
      by_contra hnot
      apply hk
      have hnot' : ¬ (k 0 ≠ 0 ∧ k 1 ≠ 0) := hnot
      dsimp only
      rw [repr_nfmtF2Term13 k, ite_eq_right hnot']
      simp
    exact ((hasSum_subtype_iff_of_support_subset hsub).mpr hp).tsum_eq.symm
  let e : {k : MixedIndex nfmtSig3 // k 0 ≠ 0 ∧ k 1 ≠ 0} ≃
      {k : MixedIndex nfmtSig2 // Function.coeffSupp k = {0, 2}} :=
    { toFun := fun k ↦ ⟨mixedIndex2 (k.1 0) 0 (k.1 1) 0, by
        ext j
        fin_cases j <;> simp [k.2.1, k.2.2]⟩
      invFun := fun k ↦ ⟨mixedIndex3 (k.1 0) (k.1 2),
        ⟨(Function.mem_coeffSupp_iff k.1 0).mp (by rw [k.2]; decide),
         (Function.mem_coeffSupp_iff k.1 2).mp (by rw [k.2]; decide)⟩⟩
      left_inv := fun k ↦ by
        ext j
        fin_cases j <;> simp
      right_inv := fun k ↦ by
        ext j
        fin_cases j
        · simp
        · exact (not_not.mp ((Function.mem_coeffSupp_iff k.1 1).not.mp (by rw [k.2]; decide))).symm
        · simp
        · exact (not_not.mp ((Function.mem_coeffSupp_iff k.1 3).not.mp
            (by rw [k.2]; decide))).symm }
  rw [h1, probVariance_anovaTerm_of_ne_empty _ _ (fun j ↦ (nfmtSig2 j).hilbertBasis_zero_ae_one)
    (by decide), norm_sq_anovaTerm_eq_tsum, ← mixedHilbertBasis_def, ← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp [e]
  rw [repr_nfmtF2Term13 k.1, ite_eq_left k.2]

/-- Exact squared `L²` norm of `nfmtF2Term13`: `‖nfmtF2Term13‖ ^ 2 = 1 / 135`. -/
theorem norm_sq_nfmtF2Term13 : ‖nfmtF2Term13‖ ^ 2 = 1 / 135 := by
  rw [norm_sq_nfmtF2Term13_eq_probVariance, probVariance_anovaTerm_nfmtF2_02]

/-- Quadratic coefficient decay bound for `nfmtF2Term13`:
`‖c_{\mathbf{k}}(f_{\{1,3\}})‖ \le (4\sqrt{2} / \pi^4) |k_0|^{-2} k_1^{-2}` for `k_0 \ne 0` and
`k_1 \ne 0`. -/
theorem norm_repr_nfmtF2Term13_le {k : MixedIndex nfmtSig3} (hk0 : k 0 ≠ 0) (hk1 : k 1 ≠ 0) :
    ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ≤
      (4 * Real.sqrt 2 / Real.pi ^ 4) *
        ((Int.natAbs (k 0) : ℝ)⁻¹ ^ 2 * (k 1 : ℝ)⁻¹ ^ 2) := by
  rw [repr_nfmtF2Term13_of_ne_zero hk0 hk1,
    show (2 : ℂ) * (Real.sqrt 2 : ℂ) * ((-1 : ℂ) ^ (k 1) - 1) =
      (((2 * Real.sqrt 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ (k 1) - 1)) by push_cast; ring,
    norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg 2))]
  have hnum : ‖((-1 : ℂ) ^ (k 1) - 1)‖ ≤ 2 := by
    calc ‖((-1 : ℂ) ^ (k 1) - 1)‖
        ≤ ‖(-1 : ℂ) ^ (k 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp; norm_num
  have hden :
      ‖((Real.pi : ℂ) ^ 4 * (k 0 : ℂ) ^ 2 * (k 1 : ℂ) ^ 2)‖ =
        Real.pi ^ 4 * (Int.natAbs (k 0) : ℝ) ^ 2 * (k 1 : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, Complex.norm_natCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hden]
  have hk0_pos : (0 : ℝ) < (Int.natAbs (k 0) : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk0)
  have hk1_pos : (0 : ℝ) < (k 1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk1)
  have hden_pos : 0 < Real.pi ^ 4 * (Int.natAbs (k 0) : ℝ) ^ 2 * (k 1 : ℝ) ^ 2 := by positivity
  calc
    2 * Real.sqrt 2 * ‖((-1 : ℂ) ^ (k 1) - 1)‖ /
        (Real.pi ^ 4 * (Int.natAbs (k 0) : ℝ) ^ 2 * (k 1 : ℝ) ^ 2)
        ≤ 2 * Real.sqrt 2 * 2 /
          (Real.pi ^ 4 * (Int.natAbs (k 0) : ℝ) ^ 2 * (k 1 : ℝ) ^ 2) := by
        gcongr
    _ = (4 * Real.sqrt 2 / Real.pi ^ 4) *
          ((Int.natAbs (k 0) : ℝ)⁻¹ ^ 2 * (k 1 : ℝ)⁻¹ ^ 2) := by
        have hpi : Real.pi ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_ne_zero
        field_simp [hpi, hk0_pos.ne', hk1_pos.ne']
        norm_num

end Term13

/-! ### 3. Tail Bounds, Explicit `O(N^{-3})` Projection Error, and Logarithmic Oversampling -/

section ProjectionDecay

private lemma inv_pow_four_le_telescoping {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (n : ℝ) ^ 4 ≤ 1 / ((n : ℝ) - 1) ^ 3 - 1 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_sub_div _ _ (pow_ne_zero 3 hnm1_pos.ne') (pow_ne_zero 3 hn_pos.ne'),
    one_mul, mul_one,
    div_le_div_iff₀ (pow_pos hn_pos 4) (mul_pos (pow_pos hnm1_pos 3) (pow_pos hn_pos 3))]
  have hdiff :
      ((n : ℝ) ^ 3 - ((n : ℝ) - 1) ^ 3) * (n : ℝ) ^ 4 -
        1 * (((n : ℝ) - 1) ^ 3 * (n : ℝ) ^ 3) =
      (n : ℝ) ^ 3 * (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) + 1) := by
    ring
  have h2n : 0 ≤ (n : ℝ) ^ 3 * (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) + 1) := by
    have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hsub : 0 ≤ (n : ℝ) ^ 2 - 1 := sub_nonneg.mpr hnsq
    positivity
  linarith

private lemma one_div_sub_one_cube_le {M : ℕ} (hM : 2 ≤ M) :
    1 / ((M - 1 : ℝ) ^ 3) ≤ 8 / (M : ℝ) ^ 3 := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM1_pos : (0 : ℝ) < (M - 1 : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  rw [div_le_div_iff₀ (pow_pos hM1_pos 3) (pow_pos hM_pos 3)]
  have hle : (M : ℝ) ≤ 2 * (M - 1 : ℝ) := by linarith
  calc
    1 * (M : ℝ) ^ 3 = (M : ℝ) ^ 3 := one_mul _
    _ ≤ (2 * (M - 1 : ℝ)) ^ 3 := by gcongr
    _ = 8 * (M - 1 : ℝ) ^ 3 := by ring

private lemma sum_Ico_inv_pow_four_le {M U : ℕ} (hM : 2 ≤ M) :
    ∑ n ∈ Finset.Ico M U, (1 : ℝ) / (n : ℝ) ^ 4 ≤ 1 / ((M - 1 : ℝ) ^ 3) := by
  by_cases hMU : M ≤ U
  · have hstep :
        ∑ n ∈ Finset.Ico M U, (1 : ℝ) / (n : ℝ) ^ 4 ≤
          ∑ n ∈ Finset.Ico M U, (1 / ((n : ℝ) - 1) ^ 3 - 1 / (n : ℝ) ^ 3) :=
      Finset.sum_le_sum fun n hn ↦
        inv_pow_four_le_telescoping (hM.trans (Finset.mem_Ico.mp hn).1)
    have htele : ∀ k : ℕ,
        ∑ n ∈ Finset.Ico M (M + k), (1 / ((n : ℝ) - 1) ^ 3 - 1 / (n : ℝ) ^ 3) =
          1 / ((M - 1 : ℝ) ^ 3) - 1 / ((M + k - 1 : ℝ) ^ 3) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [show M + (k + 1) = M + k + 1 by omega,
            Finset.sum_Ico_succ_top (by omega : M ≤ M + k), ih]
          push_cast
          ring
    have hUeq : M + (U - M) = U := Nat.add_sub_cancel' hMU
    have hval := htele (U - M)
    rw [hUeq] at hval
    have htail : 0 ≤ 1 / (((M : ℝ) + ((U - M : ℕ) : ℝ) - 1) ^ 3) := by
      have hM1 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hge0 : (0 : ℝ) ≤ ((U - M : ℕ) : ℝ) := Nat.cast_nonneg _
      have hpos : (0 : ℝ) < (M : ℝ) + ((U - M : ℕ) : ℝ) - 1 := by linarith
      positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega : ¬ M < U), Finset.sum_empty]
    have hM1 : (0 : ℝ) < (M - 1 : ℝ) := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    positivity

private lemma sum_Ico_inv_pow_four_le_eight {M U : ℕ} (hM : 2 ≤ M) :
    ∑ n ∈ Finset.Ico M U, (1 : ℝ) / (n : ℝ) ^ 4 ≤ 8 / (M : ℝ) ^ 3 :=
  (sum_Ico_inv_pow_four_le hM).trans (one_div_sub_one_cube_le hM)

/-- Elementary tail bound for the inverse fourth-power series: for `2 ≤ M`,
`∑' n ≥ M, n^{-4} ≤ (M - 1)^{-3} ≤ 8 M^{-3}`. -/
theorem tsum_inv_pow_four_ge_le {M : ℕ} (hM : 2 ≤ M) :
    ∑' n : {n : ℕ // M ≤ n}, (1 : ℝ) / (n : ℝ) ^ 4 ≤ 1 / ((M - 1 : ℝ) ^ 3) ∧
      ∑' n : {n : ℕ // M ≤ n}, (1 : ℝ) / (n : ℝ) ^ 4 ≤ 8 / (M : ℝ) ^ 3 := by
  have hsum : ∀ s : Finset {n : ℕ // M ≤ n},
      ∑ n ∈ s, (1 : ℝ) / (n.1 : ℝ) ^ 4 ≤ 1 / ((M - 1 : ℝ) ^ 3) := by
    intro s
    let U : ℕ := s.sup Subtype.val + 1
    have hs_sub : s.image Subtype.val ⊆ Finset.Ico M U := by
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨x, hx, rfl⟩ := hn
      rw [Finset.mem_Ico]
      exact ⟨x.2, Nat.lt_succ_of_le (Finset.le_sup (f := Subtype.val) hx)⟩
    have himg :
        ∑ n ∈ s, (1 : ℝ) / (n.1 : ℝ) ^ 4 =
          ∑ n ∈ s.image Subtype.val, (1 : ℝ) / (n : ℝ) ^ 4 :=
      (Finset.sum_image (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4)
        fun _ _ _ _ h ↦ Subtype.ext h).symm
    calc
      ∑ n ∈ s, (1 : ℝ) / (n.1 : ℝ) ^ 4
          = ∑ n ∈ s.image Subtype.val, (1 : ℝ) / (n : ℝ) ^ 4 := himg
      _ ≤ ∑ n ∈ Finset.Ico M U, (1 : ℝ) / (n : ℝ) ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
      _ ≤ 1 / ((M - 1 : ℝ) ^ 3) := sum_Ico_inv_pow_four_le hM
  have h1 : ∑' n : {n : ℕ // M ≤ n}, (1 : ℝ) / (n : ℝ) ^ 4 ≤ 1 / ((M - 1 : ℝ) ^ 3) :=
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hsum
  exact ⟨h1, h1.trans (one_div_sub_one_cube_le hM)⟩

/-- Exact Parseval representation of the squared `L²` projection error of `nfmtF2Term13` onto
`\mathcal{T}_{\mathcal{I}_{(N,N)}^{\mathbf{d}_3}}(\mathcal{B}^{\mathbf{d}_3})`. -/
theorem norm_sq_sub_partialSumLp_nfmtF2Term13_eq (N : ℕ) :
    ‖nfmtF2Term13 - partialSumLp (mixedHilbertBasis nfmtSig3)
        (hypercubeFreqSet nfmtSig3 (fun _ ↦ N)) nfmtF2Term13‖ ^ 2 =
      ∑' k : {k : MixedIndex nfmtSig3 // k ∉ hypercubeFreqSet nfmtSig3 (fun _ ↦ N)},
        ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k.1‖ ^ 2 :=
  norm_sq_sub_partialSumLp_eq (mixedHilbertBasis nfmtSig3)
    (hypercubeFreqSet nfmtSig3 (fun _ ↦ N)) nfmtF2Term13

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ) (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have hinter := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg hf
  linarith

private lemma sum_pos_neg_image_inv_pow_four_le (S : Finset ℕ) (I : Finset ℤ)
    (hcov : I ⊆ S.image (fun m : ℕ ↦ (m : ℤ)) ∪ S.image (fun m : ℕ ↦ -(m : ℤ))) :
    ∑ z ∈ I, (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 ≤ 2 * ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 4 := by
  classical
  have hsub :
      ∑ z ∈ I, (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 ≤
        ∑ z ∈ S.image (fun m : ℕ ↦ (m : ℤ)) ∪ S.image (fun m : ℕ ↦ -(m : ℤ)),
          (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
  have hunion :
      ∑ z ∈ S.image (fun m : ℕ ↦ (m : ℤ)) ∪ S.image (fun m : ℕ ↦ -(m : ℤ)),
          (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 ≤
        ∑ z ∈ S.image (fun m : ℕ ↦ (m : ℤ)), (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 +
          ∑ z ∈ S.image (fun m : ℕ ↦ -(m : ℤ)), (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 :=
    sum_union_le_of_nonneg _ _ _ fun _ _ ↦ by positivity
  have hinj1 : Function.Injective (fun m : ℕ ↦ (m : ℤ)) := fun _ _ h ↦ Int.ofNat.inj h
  have hinj2 : Function.Injective (fun m : ℕ ↦ -(m : ℤ)) :=
    fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)
  have he1 :
      ∑ z ∈ S.image (fun m : ℕ ↦ (m : ℤ)), (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 =
        ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 4 := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj1 h]
    exact Finset.sum_congr rfl fun m _ ↦ by simp
  have he2 :
      ∑ z ∈ S.image (fun m : ℕ ↦ -(m : ℤ)), (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 =
        ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 4 := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj2 h]
    exact Finset.sum_congr rfl fun m _ ↦ by simp
  linarith

private lemma sum_filter_int_inv_pow_four_le (U : ℕ) :
    ∑ z ∈ (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun z ↦ z ≠ 0),
        (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 ≤
      Real.pi ^ 4 / 45 := by
  let S : Finset ℕ := Finset.Ico 1 (U + 1)
  have hcov :
      (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun z ↦ z ≠ 0) ⊆
        S.image (fun m : ℕ ↦ (m : ℤ)) ∪ S.image (fun m : ℕ ↦ -(m : ℤ)) := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_Icc] at hz
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases lt_or_gt_of_ne hz.2 with hneg | hpos
    · right
      refine ⟨Int.natAbs z, Finset.mem_Ico.mpr ⟨Int.natAbs_pos.mpr hz.2, ?_⟩, ?_⟩ <;> omega
    · left
      refine ⟨Int.natAbs z, Finset.mem_Ico.mpr ⟨Int.natAbs_pos.mpr hz.2, ?_⟩, ?_⟩ <;> omega
  have hle1 := sum_pos_neg_image_inv_pow_four_le S _ hcov
  have hzeta : ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 4 ≤ Real.pi ^ 4 / 90 :=
    (hasSum_zeta_four.summable.sum_le_tsum S fun _ _ ↦ by positivity).trans_eq
      hasSum_zeta_four.tsum_eq
  linarith

private lemma sum_filter_int_ge_inv_pow_four_le {M U : ℕ} (hM : 2 ≤ M) :
    ∑ z ∈ (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun z ↦ M ≤ Int.natAbs z),
        (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4 ≤
      16 / (M : ℝ) ^ 3 := by
  let S : Finset ℕ := Finset.Ico M (U + 1)
  have hcov :
      (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun z ↦ M ≤ Int.natAbs z) ⊆
        S.image (fun m : ℕ ↦ (m : ℤ)) ∪ S.image (fun m : ℕ ↦ -(m : ℤ)) := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_Icc] at hz
    have hzne : z ≠ 0 := by omega
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases lt_or_gt_of_ne hzne with hneg | hpos
    · right
      refine ⟨Int.natAbs z, Finset.mem_Ico.mpr ⟨hz.2, by omega⟩, by omega⟩
    · left
      refine ⟨Int.natAbs z, Finset.mem_Ico.mpr ⟨hz.2, by omega⟩, by omega⟩
  have hle1 := sum_pos_neg_image_inv_pow_four_le S _ hcov
  have htail := sum_Ico_inv_pow_four_le_eight (M := M) (U := U + 1) hM
  have heq : (16 / (M : ℝ) ^ 3 : ℝ) = 2 * (8 / (M : ℝ) ^ 3) := by ring
  linarith

private lemma prod_box_bound_nfmtF2Term13 {I : Finset ℤ} {J : Finset ℕ}
    {s : Finset (MixedIndex nfmtSig3)}
    (hs : ∀ k ∈ s, k 0 ∈ I ∧ k 1 ∈ J ∧ k 0 ≠ 0 ∧ k 1 ≠ 0) :
    ∑ k ∈ s, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 ≤
      (32 / Real.pi ^ 8) *
        ((∑ z ∈ I, (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4) *
          (∑ j ∈ J, (1 : ℝ) / (j : ℝ) ^ 4)) := by
  let φ : MixedIndex nfmtSig3 → ℤ × ℕ := fun k ↦ (k 0, k 1)
  have hinj : Function.Injective φ := by
    intro a b hab
    ext j
    fin_cases j
    · exact congrArg Prod.fst hab
    · exact congrArg Prod.snd hab
  let g : ℤ × ℕ → ℝ := fun p ↦ (1 : ℝ) / (Int.natAbs p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4)
  have hterm : ∀ k ∈ s,
      ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 ≤
        (32 / Real.pi ^ 8) * g (φ k) := by
    intro k hk
    obtain ⟨_, _, hk0, hk1⟩ := hs k hk
    have hbd := norm_repr_nfmtF2Term13_le hk0 hk1
    have hsq :
        ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 ≤
          ((4 * Real.sqrt 2 / Real.pi ^ 4) *
            ((Int.natAbs (k 0) : ℝ)⁻¹ ^ 2 * (k 1 : ℝ)⁻¹ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    refine hsq.trans_eq ?_
    dsimp [g, φ]
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, inv_pow, inv_pow]
    ring
  have hcov : s.image φ ⊆ I ×ˢ J := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨(hs k hk).1, (hs k hk).2.1⟩
  calc
    ∑ k ∈ s, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2
        ≤ ∑ k ∈ s, (32 / Real.pi ^ 8) * g (φ k) := Finset.sum_le_sum hterm
    _ = (32 / Real.pi ^ 8) * ∑ k ∈ s, g (φ k) := (Finset.mul_sum s _ _).symm
    _ = (32 / Real.pi ^ 8) * ∑ p ∈ s.image φ, g p := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    _ ≤ (32 / Real.pi ^ 8) * ∑ p ∈ I ×ˢ J, g p := by gcongr
    _ = (32 / Real.pi ^ 8) *
          ((∑ z ∈ I, (1 : ℝ) / (Int.natAbs z : ℝ) ^ 4) *
            (∑ j ∈ J, (1 : ℝ) / (j : ℝ) ^ 4)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]

private lemma ge_half_of_not_mem_hypercube_nfmtSig3 {N : ℕ} {k : MixedIndex nfmtSig3}
    (hk : k ∉ hypercubeFreqSet nfmtSig3 (fun _ ↦ N)) :
    N / 2 ≤ Int.natAbs (k 0) ∨ N / 2 ≤ k 1 := by
  by_cases h0 : N / 2 ≤ Int.natAbs (k 0)
  · exact Or.inl h0
  · right
    by_contra h1
    apply hk
    rw [mem_hypercubeFreqSet_iff]
    intro j
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [mem_coordHypercube_exp_iff]
      omega
    · rw [mem_coordHypercube_cos_iff]
      omega

private lemma finset_sum_sq_norm_repr_nfmtF2Term13_le {N : ℕ} (hN4 : 4 ≤ N) (hNeven : Even N)
    (s : Finset {k : MixedIndex nfmtSig3 // k ∉ hypercubeFreqSet nfmtSig3 (fun _ ↦ N)}) :
    ∑ k ∈ s, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k.1‖ ^ 2 ≤
      (4096 / (45 * Real.pi ^ 4)) * (N : ℝ)⁻¹ ^ 3 +
        (262144 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 6 := by
  classical
  let M : ℕ := N / 2
  have hN2M : N = 2 * M := by
    obtain ⟨m, rfl⟩ := hNeven
    dsimp [M]
    omega
  have hM2 : 2 ≤ M := by
    dsimp [M]
    omega
  have hM_inv3 : (M : ℝ)⁻¹ ^ 3 = 8 * (N : ℝ)⁻¹ ^ 3 := by
    rw [hN2M]
    push_cast
    ring
  let s' : Finset (MixedIndex nfmtSig3) :=
    (s.image Subtype.val).filter fun k ↦ k 0 ≠ 0 ∧ k 1 ≠ 0
  have hs_eq :
      ∑ k ∈ s, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k.1‖ ^ 2 =
        ∑ k ∈ s', ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 := by
    have himg :
        ∑ k ∈ s, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k.1‖ ^ 2 =
          ∑ k ∈ s.image Subtype.val, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 :=
      (Finset.sum_image (f := fun k : MixedIndex nfmtSig3 ↦
          ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2)
        fun _ _ _ _ h ↦ Subtype.ext h).symm
    rw [himg, ← Finset.sum_filter_add_sum_filter_not (s.image Subtype.val)
      fun k ↦ k 0 ≠ 0 ∧ k 1 ≠ 0]
    have hzero :
        ∑ k ∈ (s.image Subtype.val).filter (fun k ↦ ¬ (k 0 ≠ 0 ∧ k 1 ≠ 0)),
          ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hnot := (Finset.mem_filter.mp hk).2
        rw [repr_nfmtF2Term13 k, ite_eq_right hnot]
        simp
    rw [hzero, add_zero]
  let U : ℕ :=
    (s'.image fun k ↦ Int.natAbs (k 0)).sup id + (s'.image fun k ↦ k 1).sup id + M + 1
  let s1 : Finset (MixedIndex nfmtSig3) :=
    s'.filter fun k ↦ M ≤ Int.natAbs (k 0) ∧ k 1 < M
  let s2 : Finset (MixedIndex nfmtSig3) :=
    s'.filter fun k ↦ Int.natAbs (k 0) < M ∧ M ≤ k 1
  let s3 : Finset (MixedIndex nfmtSig3) :=
    s'.filter fun k ↦ M ≤ Int.natAbs (k 0) ∧ M ≤ k 1
  have hcov : s' ⊆ s1 ∪ s2 ∪ s3 := by
    intro k hk
    have hmem_s : k ∈ s.image Subtype.val := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_image] at hmem_s
    obtain ⟨ksub, _, rfl⟩ := hmem_s
    have hgeM : M ≤ Int.natAbs (ksub.1 0) ∨ M ≤ ksub.1 1 :=
      ge_half_of_not_mem_hypercube_nfmtSig3 ksub.2
    rw [Finset.mem_union, Finset.mem_union]
    rcases lt_or_ge (Int.natAbs (ksub.1 0)) M with h0 | h0 <;>
      rcases lt_or_ge (ksub.1 1) M with h1 | h1
    · exfalso
      rcases hgeM with hge0 | hge1
      · exact absurd h0 (not_lt.mpr hge0)
      · exact absurd h1 (not_lt.mpr hge1)
    · left; right; exact Finset.mem_filter.mpr ⟨hk, h0, h1⟩
    · left; left; exact Finset.mem_filter.mpr ⟨hk, h0, h1⟩
    · right; exact Finset.mem_filter.mpr ⟨hk, h0, h1⟩
  have hs'_le :
      ∑ k ∈ s', ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 ≤
        ∑ k ∈ s1, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 +
          ∑ k ∈ s2, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 +
          ∑ k ∈ s3, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 := by
    let g : MixedIndex nfmtSig3 → ℝ :=
      fun k ↦ ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2
    have h1 : ∑ k ∈ s', g k ≤ ∑ k ∈ s1 ∪ s2 ∪ s3, g k :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
    have h2 := sum_union_le_of_nonneg (s1 ∪ s2) s3 g fun _ _ ↦ by positivity
    have h3 := sum_union_le_of_nonneg s1 s2 g fun _ _ ↦ by positivity
    linarith
  have hU0 : ∀ k ∈ s', k 0 ∈ Finset.Icc (-(U : ℤ)) (U : ℤ) := by
    intro k hk
    have hle : Int.natAbs (k 0) ≤ (s'.image fun m ↦ Int.natAbs (m 0)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hk)
    have hleU : Int.natAbs (k 0) ≤ U :=
      hle.trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    have habs : |k 0| ≤ (U : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr hleU
    rw [Finset.mem_Icc]
    exact abs_le.mp habs
  have hU1 : ∀ k ∈ s', k 1 < U := by
    intro k hk
    have hle : k 1 ≤ (s'.image fun m ↦ m 1).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hk)
    exact Nat.lt_succ_of_le (hle.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  have hs1_bd :
      ∑ k ∈ s1, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 ≤
        (32 / Real.pi ^ 8) * ((16 / (M : ℝ) ^ 3) * (Real.pi ^ 4 / 90)) := by
    have hbox := prod_box_bound_nfmtF2Term13
      (I := (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun z ↦ M ≤ Int.natAbs z))
      (J := Finset.Ico 1 M) (s := s1) fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).1
        have hk01 := (Finset.mem_filter.mp hk').2
        have hcond := (Finset.mem_filter.mp hk).2
        exact ⟨Finset.mem_filter.mpr ⟨hU0 k hk', hcond.1⟩,
          Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hk01.2, hcond.2⟩, hk01.1, hk01.2⟩
    have hI := sum_filter_int_ge_inv_pow_four_le (U := U) hM2
    have hJ : ∑ j ∈ Finset.Ico 1 M, (1 : ℝ) / (j : ℝ) ^ 4 ≤ Real.pi ^ 4 / 90 :=
      (hasSum_zeta_four.summable.sum_le_tsum (Finset.Ico 1 M)
        fun _ _ ↦ by positivity).trans_eq hasSum_zeta_four.tsum_eq
    refine hbox.trans ?_
    gcongr
  have hs2_bd :
      ∑ k ∈ s2, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 ≤
        (32 / Real.pi ^ 8) * ((Real.pi ^ 4 / 45) * (8 / (M : ℝ) ^ 3)) := by
    have hbox := prod_box_bound_nfmtF2Term13
      (I := (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun z ↦ z ≠ 0))
      (J := Finset.Ico M U) (s := s2) fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).1
        have hk01 := (Finset.mem_filter.mp hk').2
        have hcond := (Finset.mem_filter.mp hk).2
        exact ⟨Finset.mem_filter.mpr ⟨hU0 k hk', hk01.1⟩,
          Finset.mem_Ico.mpr ⟨hcond.2, hU1 k hk'⟩, hk01.1, hk01.2⟩
    have hI := sum_filter_int_inv_pow_four_le U
    have hJ := sum_Ico_inv_pow_four_le_eight (M := M) (U := U) hM2
    refine hbox.trans ?_
    gcongr
  have hs3_bd :
      ∑ k ∈ s3, ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k‖ ^ 2 ≤
        (32 / Real.pi ^ 8) * ((16 / (M : ℝ) ^ 3) * (8 / (M : ℝ) ^ 3)) := by
    have hbox := prod_box_bound_nfmtF2Term13
      (I := (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun z ↦ M ≤ Int.natAbs z))
      (J := Finset.Ico M U) (s := s3) fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).1
        have hk01 := (Finset.mem_filter.mp hk').2
        have hcond := (Finset.mem_filter.mp hk).2
        exact ⟨Finset.mem_filter.mpr ⟨hU0 k hk', hcond.1⟩,
          Finset.mem_Ico.mpr ⟨hcond.2, hU1 k hk'⟩, hk01.1, hk01.2⟩
    have hI := sum_filter_int_ge_inv_pow_four_le (U := U) hM2
    have hJ := sum_Ico_inv_pow_four_le_eight (M := M) (U := U) hM2
    refine hbox.trans ?_
    gcongr
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have htot :
      (32 / Real.pi ^ 8) * ((16 / (M : ℝ) ^ 3) * (Real.pi ^ 4 / 90)) +
          (32 / Real.pi ^ 8) * ((Real.pi ^ 4 / 45) * (8 / (M : ℝ) ^ 3)) +
          (32 / Real.pi ^ 8) * ((16 / (M : ℝ) ^ 3) * (8 / (M : ℝ) ^ 3)) =
        (4096 / (45 * Real.pi ^ 4)) * (N : ℝ)⁻¹ ^ 3 +
          (262144 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 6 := by
    have hM_inv3' : (1 : ℝ) / (M : ℝ) ^ 3 = 8 * (N : ℝ)⁻¹ ^ 3 := by
      simpa [one_div, inv_pow] using hM_inv3
    rw [show (16 / (M : ℝ) ^ 3 : ℝ) = 16 * (1 / (M : ℝ) ^ 3) by ring,
      show (8 / (M : ℝ) ^ 3 : ℝ) = 8 * (1 / (M : ℝ) ^ 3) by ring, hM_inv3']
    field_simp [hpi]
    ring
  linarith [hs_eq, hs'_le, hs1_bd, hs2_bd, hs3_bd, htot]

/-- Explicit `O(N^{-3})` projection error bound for `nfmtF2Term13` onto
`\mathcal{T}_{\mathcal{I}_{(N,N)}^{\mathbf{d}_3}}(\mathcal{B}^{\mathbf{d}_3})`:
gives explicit constants `C_1 = 4096 / (45 \pi^4) > 0`, `C_2 = 262144 / \pi^8 > 0`, and
`C = 4096 / (45 \pi^4) + 4096 / \pi^8 > 0` for all even `N ≥ 4`. -/
theorem norm_sq_sub_partialSumLp_nfmtF2Term13_le {N : ℕ} (hN4 : 4 ≤ N) (hNeven : Even N) :
    ‖nfmtF2Term13 - partialSumLp (mixedHilbertBasis nfmtSig3)
        (hypercubeFreqSet nfmtSig3 (fun _ ↦ N)) nfmtF2Term13‖ ^ 2 ≤
      (4096 / (45 * Real.pi ^ 4)) * (N : ℝ)⁻¹ ^ 3 +
        (262144 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 6 ∧
      ‖nfmtF2Term13 - partialSumLp (mixedHilbertBasis nfmtSig3)
          (hypercubeFreqSet nfmtSig3 (fun _ ↦ N)) nfmtF2Term13‖ ^ 2 ≤
        (4096 / (45 * Real.pi ^ 4) + 4096 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 3 := by
  rw [norm_sq_sub_partialSumLp_nfmtF2Term13_eq]
  have hmain :
      ∑' k : {k : MixedIndex nfmtSig3 // k ∉ hypercubeFreqSet nfmtSig3 (fun _ ↦ N)},
          ‖(mixedHilbertBasis nfmtSig3).repr nfmtF2Term13 k.1‖ ^ 2 ≤
        (4096 / (45 * Real.pi ^ 4)) * (N : ℝ)⁻¹ ^ 3 +
          (262144 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 6 :=
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity)
      (finset_sum_sq_norm_repr_nfmtF2Term13_le hN4 hNeven)
  refine ⟨hmain, hmain.trans ?_⟩
  have hN_inv : (N : ℝ)⁻¹ ≤ 1 / 4 := by
    have hN4r : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    rw [inv_eq_one_div, one_div_le_one_div (by linarith) (by norm_num)]
    exact hN4r
  have hpow6 : (N : ℝ)⁻¹ ^ 6 ≤ (1 / 64 : ℝ) * (N : ℝ)⁻¹ ^ 3 := by
    have hpow3 : (N : ℝ)⁻¹ ^ 3 ≤ 1 / 64 := by
      calc (N : ℝ)⁻¹ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by gcongr
        _ = 1 / 64 := by norm_num
    calc (N : ℝ)⁻¹ ^ 6 = (N : ℝ)⁻¹ ^ 3 * (N : ℝ)⁻¹ ^ 3 := by ring
      _ ≤ (1 / 64 : ℝ) * (N : ℝ)⁻¹ ^ 3 := by gcongr
  have hC2 : (262144 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 6 ≤
      (4096 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 3 := by
    calc (262144 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 6
        ≤ (262144 / Real.pi ^ 8) * ((1 / 64 : ℝ) * (N : ℝ)⁻¹ ^ 3) := by gcongr
      _ = (4096 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 3 := by ring
  linarith

/-- Logarithmic oversampling projection error rate: when `(M : ℝ) / Real.log M ≤ K * (N : ℝ) ^ 2`
for `2 ≤ M`, even `4 ≤ N`, and `0 < K`, the squared `L²` projection error of `nfmtF2Term13` is
bounded by `C' * (M : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log M) ^ (3 / 2 : ℝ)` with explicit constant
`C' = (4096 / (45 * Real.pi ^ 4) + 4096 / Real.pi ^ 8) * K ^ (3 / 2 : ℝ) > 0`. -/
theorem norm_sq_sub_partialSumLp_nfmtF2Term13_oversampling_le {M N : ℕ} (hM : 2 ≤ M)
    (hN4 : 4 ≤ N) (hNeven : Even N) {K : ℝ} (hK : 0 < K)
    (hOver : (M : ℝ) / Real.log M ≤ K * (N : ℝ) ^ 2) :
    ‖nfmtF2Term13 - partialSumLp (mixedHilbertBasis nfmtSig3)
        (hypercubeFreqSet nfmtSig3 (fun _ ↦ N)) nfmtF2Term13‖ ^ 2 ≤
      ((4096 / (45 * Real.pi ^ 4) + 4096 / Real.pi ^ 8) * K ^ (3 / 2 : ℝ)) *
        (M : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log M) ^ (3 / 2 : ℝ) := by
  have hbd := (norm_sq_sub_partialSumLp_nfmtF2Term13_le hN4 hNeven).2
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_gt1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hlog_pos : 0 < Real.log M := Real.log_pos hM_gt1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinv_sq : (N : ℝ)⁻¹ ^ 2 ≤ K * ((M : ℝ)⁻¹ * Real.log M) := by
    have hmul : (M : ℝ) ≤ K * (N : ℝ) ^ 2 * Real.log M :=
      (div_le_iff₀ hlog_pos).mp hOver
    have hden : 0 < K * (N : ℝ) ^ 2 * (M : ℝ) := by positivity
    rw [inv_pow]
    calc
      ((N : ℝ) ^ 2)⁻¹ = 1 / (N : ℝ) ^ 2 := inv_eq_one_div _
      _ = (K * (M : ℝ)) / (K * (N : ℝ) ^ 2 * (M : ℝ)) := by
          field_simp [hK.ne', hM_pos.ne', hN_pos.ne']
      _ ≤ (K * (K * (N : ℝ) ^ 2 * Real.log M)) / (K * (N : ℝ) ^ 2 * (M : ℝ)) := by
          gcongr
      _ = K * ((M : ℝ)⁻¹ * Real.log M) := by
          field_simp [hK.ne', hM_pos.ne', hN_pos.ne']
  have hrpow :
      ((N : ℝ)⁻¹ ^ 2) ^ (3 / 2 : ℝ) ≤ (K * ((M : ℝ)⁻¹ * Real.log M)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hinv_sq (by norm_num)
  have hlhs : ((N : ℝ)⁻¹ ^ 2) ^ (3 / 2 : ℝ) = (N : ℝ)⁻¹ ^ 3 := by
    rw [← Real.rpow_natCast ((N : ℝ)⁻¹) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hrhs :
      (K * ((M : ℝ)⁻¹ * Real.log M)) ^ (3 / 2 : ℝ) =
        K ^ (3 / 2 : ℝ) * (M : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log M) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow hK.le (by positivity), Real.mul_rpow (by positivity) hlog_pos.le,
      Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
    ring
  rw [hlhs, hrhs] at hrpow
  have hC : 0 ≤ (4096 / (45 * Real.pi ^ 4) + 4096 / Real.pi ^ 8 : ℝ) := by positivity
  calc
    ‖nfmtF2Term13 - partialSumLp (mixedHilbertBasis nfmtSig3)
        (hypercubeFreqSet nfmtSig3 (fun _ ↦ N)) nfmtF2Term13‖ ^ 2
        ≤ (4096 / (45 * Real.pi ^ 4) + 4096 / Real.pi ^ 8) * (N : ℝ)⁻¹ ^ 3 := hbd
    _ ≤ (4096 / (45 * Real.pi ^ 4) + 4096 / Real.pi ^ 8) *
          (K ^ (3 / 2 : ℝ) * (M : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log M) ^ (3 / 2 : ℝ)) := by
        gcongr
    _ = ((4096 / (45 * Real.pi ^ 4) + 4096 / Real.pi ^ 8) * K ^ (3 / 2 : ℝ)) *
          (M : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log M) ^ (3 / 2 : ℝ) := by
        ring

end ProjectionDecay

/-! ### 4. Pure-Fourier Lower Decay Contrast for `f_{3}` -/

section PureFourierContrast

/-- Exponential 1D function `g^{\exp}_{\exp}(x) = \exp(x)` lifted from `[0, 1)` to `AddCircle 1`
in `L²(BasisKind.exp.measure)`. -/
def gExpExp : Lp ℂ 2 BasisKind.exp.measure :=
  (memLp_liftIco_continuous (f := fun t : ℝ ↦ (Real.exp t : ℂ)) (by fun_prop)).toLp _

/-- Defining equation for `gExpExp`. -/
theorem gExpExp_def
    (h : MemLp (AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (Real.exp t : ℂ))) 2
      BasisKind.exp.measure) :
    gExpExp = h.toLp _ := by
  unfold gExpExp
  rfl

/-- Exact Fourier coefficients of `gExpExp` for all `k : ℤ`. -/
theorem repr_gExpExp (k : ℤ) :
    BasisKind.exp.hilbertBasis.repr gExpExp k =
      ((Real.exp 1 - 1 : ℝ) : ℂ) / (1 - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) := by
  rw [gExpExp_def (memLp_liftIco_continuous (by fun_prop)), exp_repr_liftIco_eq,
    _root_.fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul]
  let a : ℂ := 1 - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
  have ha_ne : a ≠ 0 := by
    intro ha
    have hre : a.re = 0 := congrArg Complex.re ha
    have h1 : a.re = 1 := by
      dsimp [a]
      simp
    linarith
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (a * (s : ℂ)) / a) (Complex.exp (a * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ a * (s : ℂ)) a t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a).congr_deriv (by simp)
    refine ((hlin.cexp).div_const a).congr_deriv ?_
    field_simp [ha_ne]
  have hint_eq :
      (∫ x in (0 : ℝ)..1,
          _root_.fourier (T := (1 - 0 : ℝ)) (-k) (x : AddCircle (1 - 0 : ℝ)) *
            (Real.exp x : ℂ)) =
        ∫ t in (0 : ℝ)..1, Complex.exp (a * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [_root_.fourier_coe_apply, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero,
      sub_zero, div_one, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [a]
    push_cast
    ring
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hexp1 : Complex.exp (a * (1 : ℂ)) = (Real.exp 1 : ℂ) := by
    dsimp [a]
    rw [mul_one, sub_eq_add_neg, Complex.exp_add,
      show Complex.exp 1 = (Real.exp 1 : ℂ) by rw [← Complex.ofReal_one, Complex.ofReal_exp],
      show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [Complex.ofReal_one, hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← sub_div]
  push_cast
  rfl

/-- Pure-Fourier embedding of the `{3}` ANOVA term of `f_2`,
`f_{\{3\}}(x) = \frac{1}{3}(x - \frac{1}{2}) + (e^x - e + 1)`, on `AddCircle 1` in
`L²(BasisKind.exp.measure)`. -/
def nfmtF2Term3Exp : Lp ℂ 2 BasisKind.exp.measure :=
  (1 / 3 : ℂ) • (gExp2 - (1 / 2 : ℂ) • gExp1) +
    (gExpExp - ((Real.exp 1 - 1 : ℝ) : ℂ) • gExp1)

/-- Defining equation for `nfmtF2Term3Exp`. -/
theorem nfmtF2Term3Exp_def :
    nfmtF2Term3Exp =
      (1 / 3 : ℂ) • (gExp2 - (1 / 2 : ℂ) • gExp1) +
        (gExpExp - ((Real.exp 1 - 1 : ℝ) : ℂ) • gExp1) := by
  unfold nfmtF2Term3Exp
  rfl

/-- Almost-everywhere representative of `nfmtF2Term3Exp` on `AddCircle 1` matching
`\frac{1}{3}(t - \frac{1}{2}) + (\exp(t) - e + 1)` on `[0, 1)`. -/
theorem nfmtF2Term3Exp_ae_eq :
    (nfmtF2Term3Exp : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
      AddCircle.liftIco (1 : ℝ) 0
        (fun t : ℝ ↦ (((1 / 3 : ℝ) * (t - 1 / 2) + (Real.exp t - Real.exp 1 + 1) : ℝ) : ℂ)) := by
  have hmem2 := memLp_liftIco_continuous (f := fun t : ℝ ↦ (t : ℂ)) (by fun_prop)
  have hmemE := memLp_liftIco_continuous (f := fun t : ℝ ↦ (Real.exp t : ℂ)) (by fun_prop)
  have hg2 : (gExp2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
      AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (t : ℂ)) := by
    rw [gExp2_def hmem2]
    exact hmem2.coeFn_toLp
  have hgE : (gExpExp : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
      AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (Real.exp t : ℂ)) := by
    rw [gExpExp_def hmemE]
    exact hmemE.coeFn_toLp
  have hg1 : (gExp1 : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure] fun _ ↦ (1 : ℂ) := by
    rw [gExp1_def]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.exp.measure
      (1 : C(BasisKind.exp.Domain, ℂ))] with x hx
    simpa using hx
  rw [nfmtF2Term3Exp_def]
  filter_upwards [Lp.coeFn_add ((1 / 3 : ℂ) • (gExp2 - (1 / 2 : ℂ) • gExp1))
      (gExpExp - ((Real.exp 1 - 1 : ℝ) : ℂ) • gExp1),
    Lp.coeFn_smul (1 / 3 : ℂ) (gExp2 - (1 / 2 : ℂ) • gExp1),
    Lp.coeFn_sub gExp2 ((1 / 2 : ℂ) • gExp1),
    Lp.coeFn_smul (1 / 2 : ℂ) gExp1,
    Lp.coeFn_sub gExpExp (((Real.exp 1 - 1 : ℝ) : ℂ) • gExp1),
    Lp.coeFn_smul ((Real.exp 1 - 1 : ℝ) : ℂ) gExp1,
    hg2, hgE, hg1] with x hadd hsm1 hsub1 hsm2 hsub2 hsm3 h2 he h1
  rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hsub1, Pi.sub_apply, hsm2,
    Pi.smul_apply, smul_eq_mul, hsub2, Pi.sub_apply, hsm3, Pi.smul_apply, smul_eq_mul, h2, he, h1]
  simp only [AddCircle.liftIco, Set.domRestrict_apply, Function.comp_apply]
  push_cast
  ring

/-- The zeroth Fourier coefficient of `nfmtF2Term3Exp` vanishes (mean-zero ANOVA term). -/
theorem repr_nfmtF2Term3Exp_zero :
    BasisKind.exp.hilbertBasis.repr nfmtF2Term3Exp 0 = 0 := by
  rw [nfmtF2Term3Exp_def, map_add, map_smul, map_sub, map_smul, map_sub, map_smul,
    lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sub, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, repr_gExp2_zero, repr_gExp1, repr_gExpExp]
  simp

/-- Exact nonzero Fourier coefficients of `nfmtF2Term3Exp`:
`(1/3) * (i / (2\pi k)) + (e - 1) / (1 - 2\pi i k)`. -/
theorem repr_nfmtF2Term3Exp_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    BasisKind.exp.hilbertBasis.repr nfmtF2Term3Exp k =
      (1 / 3 : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (k : ℂ))) +
        ((Real.exp 1 - 1 : ℝ) : ℂ) / (1 - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) := by
  rw [nfmtF2Term3Exp_def, map_add, map_smul, map_sub, map_smul, map_sub, map_smul,
    lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sub, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, repr_gExp2_of_ne_zero hk, repr_gExp1, repr_gExpExp,
    ite_eq_right hk]
  ring

/-- Explicit `(6\pi)^{-1} |k|^{-1}` lower bound on the Fourier coefficients of `nfmtF2Term3Exp`
for all `k ≠ 0`. -/
theorem norm_repr_nfmtF2Term3Exp_ge {k : ℤ} (hk : k ≠ 0) :
    (1 / (6 * Real.pi)) * (Int.natAbs k : ℝ)⁻¹ ≤
      ‖BasisKind.exp.hilbertBasis.repr nfmtF2Term3Exp k‖ := by
  rw [repr_nfmtF2Term3Exp_of_ne_zero hk]
  let e1 : ℝ := Real.exp 1 - 1
  let d : ℝ := 2 * Real.pi * (k : ℝ)
  let z : ℂ :=
    (1 / 3 : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (k : ℂ))) +
      (e1 : ℂ) / (1 - (d : ℂ) * Complex.I)
  have hden_ne : (1 - (d : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre : (1 - (d : ℂ) * Complex.I).re = 0 := congrArg Complex.re h
    simp at hre
  have hterm1 :
      ((1 / 3 : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (k : ℂ)))).im =
        1 / (6 * Real.pi * (k : ℝ)) := by
    have hid : (1 / 3 : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (k : ℂ))) =
        ((1 / (6 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hid]
    simp
  have hterm2 : ((e1 : ℂ) / (1 - (d : ℂ) * Complex.I)).im = (e1 * d) / (1 + d ^ 2) := by
    have hr_ne : (1 + d ^ 2 : ℝ) ≠ 0 := by positivity
    have hid :
        (e1 : ℂ) / (1 - (d : ℂ) * Complex.I) =
          ((e1 / (1 + d ^ 2) : ℝ) : ℂ) + ((e1 * d / (1 + d ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [div_eq_iff hden_ne]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        field_simp [hr_ne]
        ring
      · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        field_simp [hr_ne]
        ring
    rw [hid, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : z.im = 1 / (6 * Real.pi * (k : ℝ)) + (e1 * d) / (1 + d ^ 2) := by
    dsimp [z]
    rw [hterm1, hterm2]
  have he1 : 0 < e1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hden2 : 0 < 1 + d ^ 2 := by positivity
  have habs_im : (1 / (6 * Real.pi)) * (Int.natAbs k : ℝ)⁻¹ ≤ |z.im| := by
    have hkr : (|(k : ℝ)| : ℝ) = (Int.natAbs k : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rcases lt_or_gt_of_ne hk with hkneg | hkpos
    · have hk_lt : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hkneg
      have hd_neg : d < 0 := by
        dsimp [d]
        exact mul_neg_of_pos_of_neg (by positivity) hk_lt
      have hterm2_le : (e1 * d) / (1 + d ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he1.le hd_neg.le) hden2.le
      have h1_neg : 1 / (6 * Real.pi * (k : ℝ)) < 0 :=
        div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg (by positivity) hk_lt)
      have hneg_im : z.im < 0 := by linarith [him]
      rw [abs_of_neg hneg_im]
      have heq : (1 / (6 * Real.pi)) * (Int.natAbs k : ℝ)⁻¹ = -(1 / (6 * Real.pi * (k : ℝ))) := by
        rw [← hkr, abs_of_neg hk_lt]
        field_simp [Real.pi_ne_zero, hk_lt.ne]
      linarith [him]
    · have hk_gt : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hkpos
      have hd_pos : 0 < d := by
        dsimp [d]
        positivity
      have hterm2_ge : 0 ≤ (e1 * d) / (1 + d ^ 2) :=
        div_nonneg (mul_nonneg he1.le hd_pos.le) hden2.le
      have h1_pos : 0 < 1 / (6 * Real.pi * (k : ℝ)) := by positivity
      have hpos_im : 0 < z.im := by linarith [him]
      rw [abs_of_pos hpos_im]
      have heq : (1 / (6 * Real.pi)) * (Int.natAbs k : ℝ)⁻¹ = 1 / (6 * Real.pi * (k : ℝ)) := by
        rw [← hkr, abs_of_pos hk_gt]
        field_simp [Real.pi_ne_zero, hk_gt.ne']
      linarith [him]
  have hz_eq :
      (1 / 3 : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (k : ℂ))) +
          ((Real.exp 1 - 1 : ℝ) : ℂ) / (1 - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = z := by
    dsimp [z, e1, d]
    push_cast
    ring_nf
  rw [hz_eq]
  exact habs_im.trans (Complex.abs_im_le_norm z)

/-- The Fourier coefficients of `nfmtF2Term3Exp` decay no faster than `\Omega(|k|^{-1})`. -/
theorem inv_le_norm_repr_nfmtF2Term3Exp :
    ∃ c > 0, ∀ k : ℤ, k ≠ 0 →
      c * (Int.natAbs k : ℝ)⁻¹ ≤ ‖BasisKind.exp.hilbertBasis.repr nfmtF2Term3Exp k‖ :=
  ⟨1 / (6 * Real.pi), by positivity, fun _ hk ↦ norm_repr_nfmtF2Term3Exp_ge hk⟩

/-- Explicit `\Omega(N^{-1})` lower bound on the Fourier projection error of `nfmtF2Term3Exp`
for all even `N ≥ 2`, with constant `(72 \pi^2)^{-1} > 0`. -/
theorem fourier_projection_error_nfmtF2Term3Exp_ge_const {N : ℕ} (hN2 : 2 ≤ N) (hNeven : Even N) :
    (1 / (72 * Real.pi ^ 2)) * (N : ℝ)⁻¹ ≤
      ‖nfmtF2Term3Exp - partialSumLp BasisKind.exp.hilbertBasis
        (coordHypercube .exp N) nfmtF2Term3Exp‖ ^ 2 := by
  rw [norm_sq_sub_partialSumLp_eq]
  let M : ℕ := N / 2
  have hN2M : N = 2 * M := by
    obtain ⟨m, rfl⟩ := hNeven
    dsimp [M]
    omega
  let f : ℕ → {k : ℤ // k ∉ coordHypercube .exp N} := fun n ↦
    if h : M ≤ n then ⟨(n : ℤ), by
      rw [mem_coordHypercube_exp_iff]
      dsimp [M] at h
      omega⟩
    else ⟨((M : ℕ) : ℤ), by
      rw [mem_coordHypercube_exp_iff]
      dsimp [M]
      omega⟩
  let S : Finset {k : ℤ // k ∉ coordHypercube .exp N} := (Finset.Ico M N).image f
  have hinj : ∀ a ∈ Finset.Ico M N, ∀ b ∈ Finset.Ico M N, f a = f b → a = b := by
    intro a ha b hb hab
    have haM : M ≤ a := (Finset.mem_Ico.mp ha).1
    have hbM : M ≤ b := (Finset.mem_Ico.mp hb).1
    have hval := congrArg Subtype.val hab
    simp only [f, haM, hbM, ↓reduceDIte] at hval
    exact Int.ofNat.inj hval
  have hcard : S.card = M := by
    rw [Finset.card_image_of_injOn fun a ha b hb h ↦ hinj a ha b hb h, Nat.card_Ico]
    omega
  have hsumm :
      Summable (fun k : {k : ℤ // k ∉ coordHypercube .exp N} ↦
        ‖BasisKind.exp.hilbertBasis.repr nfmtF2Term3Exp k.1‖ ^ 2) := by
    simpa only [Function.comp_def, basisCoeff_apply] using
      (summable_sq_norm_basisCoeff BasisKind.exp.hilbertBasis nfmtF2Term3Exp).subtype _
  have hsum_le := hsumm.sum_le_tsum S fun _ _ ↦ sq_nonneg _
  have hS_lb :
      (1 / (72 * Real.pi ^ 2)) * (N : ℝ)⁻¹ ≤
        ∑ k ∈ S, ‖BasisKind.exp.hilbertBasis.repr nfmtF2Term3Exp k.1‖ ^ 2 := by
    have hterm_lb :
        ∀ k ∈ S, (1 / (36 * Real.pi ^ 2)) * (N : ℝ)⁻¹ ^ 2 ≤
          ‖BasisKind.exp.hilbertBasis.repr nfmtF2Term3Exp k.1‖ ^ 2 := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨n, hn, rfl⟩ := hk
      have hnM : M ≤ n := (Finset.mem_Ico.mp hn).1
      have hnN : n < N := (Finset.mem_Ico.mp hn).2
      have hn_pos : 0 < n := by
        dsimp [M] at hnM
        omega
      have hne : ((f n).1 : ℤ) ≠ 0 := by
        simp only [f, hnM, ↓reduceDIte]
        omega
      have hbd := norm_repr_nfmtF2Term3Exp_ge hne
      have habs : (Int.natAbs (f n).1 : ℝ) = n := by
        simp only [f, hnM, ↓reduceDIte, Int.natAbs_natCast]
      have hinv : (N : ℝ)⁻¹ ≤ (Int.natAbs (f n).1 : ℝ)⁻¹ := by
        rw [habs]
        have hn_posr : (0 : ℝ) < n := by exact_mod_cast hn_pos
        have hn_ler : (n : ℝ) ≤ N := by exact_mod_cast hnN.le
        exact (inv_le_inv₀ (by positivity) hn_posr).mpr hn_ler
      have hbd' : (1 / (6 * Real.pi)) * (N : ℝ)⁻¹ ≤
          ‖BasisKind.exp.hilbertBasis.repr nfmtF2Term3Exp (f n).1‖ :=
        (mul_le_mul_of_nonneg_left hinv (by positivity)).trans hbd
      have hsq :
          ((1 / (6 * Real.pi)) * (N : ℝ)⁻¹) ^ 2 ≤
            ‖BasisKind.exp.hilbertBasis.repr nfmtF2Term3Exp (f n).1‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbd' 2
      refine hsq.trans_eq' ?_
      ring
    have hconst := Finset.sum_le_sum hterm_lb
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hconst
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hMr : (M : ℝ) = (N : ℝ) / 2 := by
      rw [hN2M]
      push_cast
      ring
    have heq : (M : ℝ) * ((1 / (36 * Real.pi ^ 2)) * (N : ℝ)⁻¹ ^ 2) =
        (1 / (72 * Real.pi ^ 2)) * (N : ℝ)⁻¹ := by
      rw [hMr]
      field_simp [hN_pos.ne', Real.pi_ne_zero]
      ring
    linarith
  exact hS_lb.trans hsum_le

/-- Pure-Fourier projection error of `nfmtF2Term3Exp` decays no faster than `\Omega(N^{-1})`. -/
theorem fourier_projection_error_nfmtF2Term3Exp_ge :
    ∃ c₀ > 0, ∀ {N : ℕ}, 2 ≤ N → Even N →
      c₀ * (N : ℝ)⁻¹ ≤
        ‖nfmtF2Term3Exp - partialSumLp BasisKind.exp.hilbertBasis
          (coordHypercube .exp N) nfmtF2Term3Exp‖ ^ 2 :=
  ⟨1 / (72 * Real.pi ^ 2), by positivity, fun hN2 hNeven ↦
    fourier_projection_error_nfmtF2Term3Exp_ge_const hN2 hNeven⟩

/-- Exact `L²` norm squared of `nfmtF2Term3Exp`, confirming equality with the `{2}` ANOVA
variance `\sigma^2(f_{\{3\}})` of `nfmtF2Lp`. -/
theorem norm_sq_nfmtF2Term3Exp :
    ‖nfmtF2Term3Exp‖ ^ 2 = -53 / 108 + (5 / 3) * Real.exp 1 - (Real.exp 1) ^ 2 / 2 := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let φ : ℝ → ℝ := fun t ↦ (1 / 3 : ℝ) * (t - 1 / 2) + (Real.exp t - Real.exp 1 + 1)
  have hinner :
      inner ℂ nfmtF2Term3Exp nfmtF2Term3Exp = ((∫ t in (0 : ℝ)..1, φ t ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have heq :
        ∫ x, inner ℂ (nfmtF2Term3Exp x) (nfmtF2Term3Exp x) ∂BasisKind.exp.measure =
          ∫ x : AddCircle (1 : ℝ),
            ((AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ φ t ^ 2) x : ℝ) : ℂ)
              ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [nfmtF2Term3Exp_ae_eq] with x hx
      rw [hx, RCLike.inner_apply, starRingEnd_apply]
      dsimp only [AddCircle.liftIco, Set.domRestrict_apply, Function.comp_apply, φ]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
    rw [heq, AddCircle.integral_haarAddCircle_one_eq_intervalIntegral]
    have hint :
        ∫ t in (0 : ℝ)..1,
            ((AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ φ t ^ 2)
              (t : AddCircle (1 : ℝ)) : ℝ) : ℂ) =
          ∫ t in (0 : ℝ)..1, ((φ t ^ 2 : ℝ) : ℂ) :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ by
        rw [AddCircle.liftIco_zero_coe_apply (Set.Ioo_subset_Ico_self ht)]
    rw [hint, intervalIntegral.integral_ofReal]
  let e : ℝ := Real.exp 1
  let F : ℝ → ℝ := fun t ↦
    (1 / 27 : ℝ) * (t - 1 / 2) ^ 3 + Real.exp (2 * t) / 2 + 2 * (1 - e) * Real.exp t +
      (1 - e) ^ 2 * t + (2 / 3 : ℝ) * ((t - 3 / 2) * Real.exp t) +
      (1 / 3 : ℝ) * (1 - e) * (t - 1 / 2) ^ 2
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (φ t ^ 2) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 27 : ℝ) * (s - 1 / 2) ^ 3)
        ((1 / 9 : ℝ) * (t - 1 / 2) ^ 2) t := by
      refine ((((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 3).const_mul (1 / 27 : ℝ)).congr_deriv
        ?_
      simp
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s) / 2) (Real.exp t ^ 2) t := by
      refine (((Real.hasDerivAt_exp (2 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul 2)).div_const 2).congr_deriv ?_
      rw [two_mul, Real.exp_add, ← sq]
      ring
    have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - e) * Real.exp s)
        (2 * (1 - e) * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul _
    have hd4 : HasDerivAt (fun s : ℝ ↦ (1 - e) ^ 2 * s) ((1 - e) ^ 2) t :=
      ((hasDerivAt_id t).const_mul ((1 - e) ^ 2)).congr_deriv (by simp)
    have hd5 : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * ((s - 3 / 2) * Real.exp s))
        ((2 / 3 : ℝ) * (t - 1 / 2) * Real.exp t) t := by
      have hprod := ((hasDerivAt_id t).sub_const (3 / 2 : ℝ)).mul (Real.hasDerivAt_exp t)
      refine (hprod.const_mul (2 / 3 : ℝ)).congr_deriv ?_
      simp
      ring
    have hd6 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * (1 - e) * (s - 1 / 2) ^ 2)
        ((2 / 3 : ℝ) * (1 - e) * (t - 1 / 2)) t := by
      refine ((((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 2).const_mul
        ((1 / 3 : ℝ) * (1 - e))).congr_deriv ?_
      simp
      ring
    refine (((((hd1.add hd2).add hd3).add hd4).add hd5).add hd6).congr_deriv ?_
    dsimp [φ, e]
    ring
  have hint_val :
      ∫ t in (0 : ℝ)..1, φ t ^ 2 = -53 / 108 + (5 / 3) * Real.exp 1 - (Real.exp 1) ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    dsimp only [F]
    rw [mul_one, mul_zero, Real.exp_zero, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    dsimp only [e]
    ring
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) nfmtF2Term3Exp, hinner, RCLike.re_to_complex,
    Complex.ofReal_re, hint_val]

end PureFourierContrast

end Papers.arxiv_2306_09174

end
