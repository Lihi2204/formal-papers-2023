/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08114.Defs
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Wave Phase Space `H¹(ℝ) × L²(ℝ)`, Test Pairs, and Reference Klein–Gordon Generator

Defines the Hilbert phase space `WavePhase = H¹(ℝ) × L²(ℝ)`, smooth test-pair embeddings and
density, the classical generator domain `waveGeneratorDomain = H²(ℝ) × H¹(ℝ)`, and the skew-adjoint
`m`-dissipative reference generator `waveRefGenerator (u, v) = (v, u'' - u)`.

## Main declarations

* `WavePhase`, `wavePos`, `waveVel`, `wavePair`, `wavePhase_ext`, `inner_h1_eq`.
* `ofTestFunctionH1`, `testPairToWavePhase`, `denseRange_ofTestFunctionH1`,
  `denseRange_h2ToH1L`, `denseRange_h1ValueL`, `denseRange_testPairToWavePhase`.
* `waveGeneratorDomain`, `dense_waveGeneratorDomain`, `domainPosH2`, `domainVelH1`,
  `domainPosH2_congr`, `domainVelH1_congr`, `domainPosH2_add`, `domainPosH2_smul`.
* `waveRefGenerator`, `real_inner_waveRefGenerator_self`, `isDissipative_waveRefGenerator`,
  `isMDissipative_waveRefGenerator`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 86–89, 113,
236):

* Section 1 & Section 2: energy space `H¹(ℝ) × L²(ℝ)` (`WavePhase`), classical domain
  `H²(ℝ) × H¹(ℝ)` (`waveGeneratorDomain`), and dense test pairs (`denseRange_testPairToWavePhase`).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace NNReal
open scoped Topology

namespace Papers.arxiv_2302_08114

/-! ### 1. Phase Space `WavePhase` and Hilbert-Space Identities -/

/-- Energy phase space `H¹(ℝ) × L²(ℝ)` equipped with the `L²`-product Hilbert norm
`‖(u, v)‖² = ‖u‖_{H¹}² + ‖v‖_{L²}²`. -/
abbrev WavePhase : Type :=
  WithLp 2 (TauCeti.W1p (volume : Measure ℝ) ⊤ 2 × Lp ℝ 2 (volume : Measure ℝ))

/-- Continuous linear projection onto the displacement component `u ∈ H¹(ℝ)` of `WavePhase`. -/
def wavePos : WavePhase →L[ℝ] TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  (ContinuousLinearMap.fst ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (Lp ℝ 2 (volume : Measure ℝ))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (Lp ℝ 2 (volume : Measure ℝ))).toContinuousLinearMap

theorem wavePos_def :
    wavePos = (ContinuousLinearMap.fst ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (Lp ℝ 2 (volume : Measure ℝ))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
        (Lp ℝ 2 (volume : Measure ℝ))).toContinuousLinearMap := (rfl)

/-- Continuous linear projection onto the velocity component `v ∈ L²(ℝ)` of `WavePhase`. -/
def waveVel : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.snd ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (Lp ℝ 2 (volume : Measure ℝ))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (Lp ℝ 2 (volume : Measure ℝ))).toContinuousLinearMap

theorem waveVel_def :
    waveVel = (ContinuousLinearMap.snd ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (Lp ℝ 2 (volume : Measure ℝ))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
        (Lp ℝ 2 (volume : Measure ℝ))).toContinuousLinearMap := (rfl)

/-- Construct a `WavePhase` state from `(u, v) ∈ H¹(ℝ) × L²(ℝ)`. -/
def wavePair (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    WavePhase :=
  WithLp.toLp 2 (u, v)

theorem wavePair_def (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    wavePair u v = WithLp.toLp 2 (u, v) := (rfl)

@[grind =]
theorem wavePos_wavePair (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) : wavePos (wavePair u v) = u := by
  rw [wavePos_def, wavePair_def]; rfl

@[simp, grind =]
theorem waveVel_wavePair (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) : waveVel (wavePair u v) = v := by
  rw [waveVel_def, wavePair_def]; rfl

/-- Reconstruct a `WavePhase` state from its `wavePos` and `waveVel` projections. -/
@[grind =]
theorem wavePair_wavePos_waveVel (U : WavePhase) : wavePair (wavePos U) (waveVel U) = U :=
  WithLp.ofLp_injective 2 (Prod.ext rfl rfl)

/-- Extensionality for `WavePhase` in terms of `wavePos` and `waveVel`. -/
theorem wavePhase_ext {U₁ U₂ : WavePhase} (h₁ : wavePos U₁ = wavePos U₂)
    (h₂ : waveVel U₁ = waveVel U₂) : U₁ = U₂ := by
  rw [← wavePair_wavePos_waveVel U₁, ← wavePair_wavePos_waveVel U₂, h₁, h₂]

/-- Addition law for `wavePair`. -/
@[simp, grind =]
theorem wavePair_add (u₁ u₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    wavePair u₁ v₁ + wavePair u₂ v₂ = wavePair (u₁ + u₂) (v₁ + v₂) := by
  apply wavePhase_ext <;> simp only [map_add, wavePos_wavePair, waveVel_wavePair]

/-- Subtraction law for `wavePair`. -/
@[simp, grind =]
theorem wavePair_sub (u₁ u₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    wavePair u₁ v₁ - wavePair u₂ v₂ = wavePair (u₁ - u₂) (v₁ - v₂) := by
  apply wavePhase_ext <;> simp only [map_sub, wavePos_wavePair, waveVel_wavePair]

/-- Scalar multiplication law for `wavePair`. -/
@[simp, grind =]
theorem wavePair_smul (c : ℝ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    c • wavePair u v = wavePair (c • u) (c • v) := by
  apply wavePhase_ext <;> simp only [map_smul, wavePos_wavePair, waveVel_wavePair]

/-- Zero law for `wavePair`. -/
@[simp, grind =]
theorem wavePair_zero : wavePair 0 0 = 0 := by
  apply wavePhase_ext <;> simp only [map_zero, wavePos_wavePair, waveVel_wavePair]

/-- Squared norm on `WavePhase`: `‖(u, v)‖² = ‖u‖_{H¹}² + ‖v‖_{L²}²`. -/
theorem norm_sq_wavePair (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖wavePair u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [wavePair_def, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Inner product on `WavePhase`: `⟪(u₁, v₁), (u₂, v₂)⟫ = ⟪u₁, u₂⟫_{H¹} + ⟪v₁, v₂⟫_{L²}`. -/
theorem inner_wavePair (u₁ u₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (wavePair u₁ v₁) (wavePair u₂ v₂) = inner ℝ u₁ u₂ + inner ℝ v₁ v₂ := by
  rw [wavePair_def, wavePair_def, WithLp.prod_inner_apply]

private lemma real_inner_polar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : inner ℝ x y = 2⁻¹ * (‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  rw [norm_add_sq_real]; ring

/-- Inner product on `H¹(ℝ)`: `⟪u₁, u₂⟫_{H¹} = ⟪u₁, u₂⟫_{L²} + ⟪u₁', u₂'⟫_{L²}`. -/
theorem inner_h1_eq (u₁ u₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ u₁ u₂ =
      inner ℝ (TauCeti.h1ValueL u₁) (TauCeti.h1ValueL u₂) +
        inner ℝ (TauCeti.h1DerivL u₁) (TauCeti.h1DerivL u₂) := by
  rw [real_inner_polar u₁ u₂, real_inner_polar (TauCeti.h1ValueL u₁) (TauCeti.h1ValueL u₂),
    real_inner_polar (TauCeti.h1DerivL u₁) (TauCeti.h1DerivL u₂), ← map_add, ← map_add,
    TauCeti.norm_sq_h1_eq (u₁ + u₂), TauCeti.norm_sq_h1_eq u₁, TauCeti.norm_sq_h1_eq u₂]
  ring

/-! ### 2. Smooth Compactly Supported Test Pairs and Density in `WavePhase` -/

/-- Canonical embedding of a test function `φ ∈ C_c^∞(ℝ)` into `H¹(ℝ)`. -/
def ofTestFunctionH1 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ

theorem ofTestFunctionH1_def (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ofTestFunctionH1 φ = TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ := (rfl)

/-- Almost-everywhere value representative of `ofTestFunctionH1 φ`. -/
theorem h1ValueL_ofTestFunctionH1_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (TauCeti.h1ValueL (ofTestFunctionH1 φ) : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) := by
  rw [ofTestFunctionH1_def]
  exact (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ))
    (p := 2) φ).mono fun x hx ↦ by rw [TauCeti.coeFn_h1ValueL, hx]

/-- Almost-everywhere first derivative representative of `ofTestFunctionH1 φ`. -/
theorem h1DerivL_ofTestFunctionH1_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (TauCeti.h1DerivL (ofTestFunctionH1 φ) : ℝ → ℝ) =ᵐ[volume] deriv (φ : ℝ → ℝ) := by
  rw [ofTestFunctionH1_def]
  exact (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ))
    (p := 2) φ).mono fun x hx ↦ by rw [TauCeti.coeFn_h1DerivL, hx, gradient_eq_deriv']

/-- Every smooth compactly supported test function belongs to `H²(ℝ)`
(`LinearMap.range h2ToH1L`). -/
theorem mem_range_h2ToH1L_ofTestFunctionH1 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ofTestFunctionH1 φ ∈ LinearMap.range TauCeti.h2ToH1L.toLinearMap := by
  have h2 : ContDiff ℝ 2 (φ : ℝ → ℝ) := φ.contDiff.of_le (by norm_num)
  have h1d : ContDiff ℝ 1 (deriv (φ : ℝ → ℝ)) := (contDiff_succ_iff_deriv.mp h2).2.2
  have hf0 : MemLp (φ : ℝ → ℝ) 2 (volume : Measure ℝ) :=
    h2.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hf1 : MemLp (deriv (φ : ℝ → ℝ)) 2 (volume : Measure ℝ) :=
    h1d.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport.deriv
  have hf2 : MemLp (deriv (deriv (φ : ℝ → ℝ))) 2 (volume : Measure ℝ) :=
    (h1d.continuous_deriv (by simp)).memLp_of_hasCompactSupport φ.hasCompactSupport.deriv.deriv
  refine ⟨TauCeti.h2OfContDiff h2 hf0 hf1 hf2, ?_⟩
  apply TauCeti.h1ValueL_injective
  apply Lp.ext
  have hval := TauCeti.h2ValueL_h2OfContDiff_ae h2 hf0 hf1 hf2
  rw [TauCeti.h2ValueL_apply] at hval
  exact hval.trans (h1ValueL_ofTestFunctionH1_ae φ).symm

/-- Embed a pair of smooth compactly supported test functions `(φ, ψ)` into `WavePhase`. -/
def testPairToWavePhase (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) : WavePhase :=
  wavePair (ofTestFunctionH1 φ) (TauCeti.h1ValueL (ofTestFunctionH1 ψ))

theorem testPairToWavePhase_def (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    testPairToWavePhase φ ψ =
      wavePair (ofTestFunctionH1 φ) (TauCeti.h1ValueL (ofTestFunctionH1 ψ)) := (rfl)

/-- Test functions are dense in `H¹(ℝ)`. -/
theorem denseRange_ofTestFunctionH1 : DenseRange ofTestFunctionH1 := by
  change DenseRange (fun φ ↦ TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  exact TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ))
    (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top

/-- `H²(ℝ)` embeds densely into `H¹(ℝ)` via `TauCeti.h2ToH1L`. -/
theorem denseRange_h2ToH1L : DenseRange TauCeti.h2ToH1L := by
  intro u
  refine closure_mono ?_ (denseRange_ofTestFunctionH1 u)
  rintro _ ⟨φ, rfl⟩
  exact mem_range_h2ToH1L_ofTestFunctionH1 φ

/-- `H¹(ℝ)` embeds densely into `L²(ℝ)` via `TauCeti.h1ValueL`. -/
theorem denseRange_h1ValueL : DenseRange TauCeti.h1ValueL := by
  let e := (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (by rw [Opens.coe_top, Measure.restrict_univ] :
      (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) =
        (volume : Measure ℝ))).toHomeomorph
  have hd : Dense (Set.range (TauCeti.W1p0.valueL (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2))) :=
    TauCeti.W1p0.denseRange_valueL_two (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ))
  intro y
  have hy := hd (e.symm y)
  have him : y ∈ closure (e '' Set.range (TauCeti.W1p0.valueL (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2))) :=
    image_closure_subset_closure_image e.continuous ⟨e.symm y, hy, e.apply_symm_apply y⟩
  refine closure_mono ?_ him
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  refine ⟨u.1, ?_⟩
  rw [TauCeti.h1ValueL_def, comp_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p0.valueL_apply]
  rfl

/-- Pairs of smooth compactly supported test functions are dense in `WavePhase`. -/
theorem denseRange_testPairToWavePhase :
    DenseRange (Function.uncurry testPairToWavePhase) := by
  rw [Metric.denseRange_iff]
  intro U ε hε
  obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp denseRange_ofTestFunctionH1 (wavePos U) (ε / 2)
    (by positivity)
  have hd2 : DenseRange (fun ψ : 𝓓((⊤ : Opens ℝ), ℝ) ↦
      TauCeti.h1ValueL (ofTestFunctionH1 ψ)) := by
    intro v
    refine closure_minimal (fun _ hw ↦ ?_) isClosed_closure (denseRange_h1ValueL v)
    obtain ⟨w, rfl⟩ := hw
    have him : TauCeti.h1ValueL w ∈
        closure (TauCeti.h1ValueL '' Set.range ofTestFunctionH1) :=
      image_closure_subset_closure_image TauCeti.h1ValueL.continuous
        ⟨w, denseRange_ofTestFunctionH1 w, rfl⟩
    refine closure_mono ?_ him
    rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
    exact ⟨ψ, rfl⟩
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp hd2 (waveVel U) (ε / 2) (by positivity)
  refine ⟨(φ, ψ), ?_⟩
  rw [Function.uncurry_apply_pair, testPairToWavePhase_def, dist_eq_norm,
    ← wavePair_wavePos_waveVel U, wavePair_sub, ← Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_lt' hε, norm_sq_wavePair]
  rw [dist_comm, dist_eq_norm] at hφ hψ
  have h1 : ‖ofTestFunctionH1 φ - wavePos U‖ ^ 2 < (ε / 2) ^ 2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ hφ (norm_nonneg _) two_ne_zero
  have h2 : ‖TauCeti.h1ValueL (ofTestFunctionH1 ψ) - waveVel U‖ ^ 2 < (ε / 2) ^ 2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ hψ (norm_nonneg _) two_ne_zero
  rw [norm_sub_rev (wavePos U) _, norm_sub_rev (waveVel U) _]
  nlinarith [sq_nonneg ε]

/-! ### 3. Wave Generators, Lumer–Phillips Generation, and Bounded Perturbations -/

/-- Domain `D(A) = H²(ℝ) × H¹(ℝ)` of the first-order wave generators inside `WavePhase`. -/
@[expose] def waveGeneratorDomain : Submodule ℝ WavePhase where
  carrier :=
    {U : WavePhase |
      wavePos U ∈ LinearMap.range TauCeti.h2ToH1L.toLinearMap ∧
      waveVel U ∈ LinearMap.range TauCeti.h1ValueL.toLinearMap}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {U₁ U₂} h₁ h₂ :=
    ⟨by rw [map_add]; exact Submodule.add_mem _ h₁.1 h₂.1,
     by rw [map_add]; exact Submodule.add_mem _ h₁.2 h₂.2⟩
  smul_mem' c {U} h :=
    ⟨by rw [map_smul]; exact Submodule.smul_mem _ c h.1,
     by rw [map_smul]; exact Submodule.smul_mem _ c h.2⟩

theorem waveGeneratorDomain_def :
    waveGeneratorDomain =
      { carrier :=
          {U : WavePhase |
            wavePos U ∈ LinearMap.range TauCeti.h2ToH1L.toLinearMap ∧
            waveVel U ∈ LinearMap.range TauCeti.h1ValueL.toLinearMap}
        zero_mem' := ⟨by simp, by simp⟩
        add_mem' := fun {U₁ U₂} h₁ h₂ ↦
          ⟨by rw [map_add]; exact Submodule.add_mem _ h₁.1 h₂.1,
           by rw [map_add]; exact Submodule.add_mem _ h₁.2 h₂.2⟩
        smul_mem' := fun c {U} h ↦
          ⟨by rw [map_smul]; exact Submodule.smul_mem _ c h.1,
           by rw [map_smul]; exact Submodule.smul_mem _ c h.2⟩ } := (rfl)

/-- Membership criterion for `waveGeneratorDomain`. -/
@[simp, grind =]
theorem mem_waveGeneratorDomain_iff (U : WavePhase) :
    U ∈ waveGeneratorDomain ↔
      wavePos U ∈ LinearMap.range TauCeti.h2ToH1L.toLinearMap ∧
        waveVel U ∈ LinearMap.range TauCeti.h1ValueL.toLinearMap := Iff.rfl

/-- Any pair `(h2ToH1L u₂, h1ValueL v₁)` with `u₂ ∈ H²(ℝ)` and `v₁ ∈ H¹(ℝ)` lies in
`waveGeneratorDomain`. -/
theorem pair_mem_waveGeneratorDomain (u₂ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v₁ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁) ∈ waveGeneratorDomain :=
  ⟨⟨u₂, rfl⟩, ⟨v₁, rfl⟩⟩

/-- Any pair of smooth compactly supported test functions lies in `waveGeneratorDomain`. -/
theorem testPairToWavePhase_mem_waveGeneratorDomain (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    testPairToWavePhase φ ψ ∈ waveGeneratorDomain :=
  ⟨mem_range_h2ToH1L_ofTestFunctionH1 φ, ⟨ofTestFunctionH1 ψ, rfl⟩⟩

/-- `waveGeneratorDomain` is dense in `WavePhase`. -/
theorem dense_waveGeneratorDomain : Dense (waveGeneratorDomain : Set WavePhase) := by
  intro U
  refine closure_mono ?_ (denseRange_testPairToWavePhase U)
  rintro _ ⟨⟨φ, ψ⟩, rfl⟩
  exact testPairToWavePhase_mem_waveGeneratorDomain φ ψ

/-- Canonical `H²(ℝ)` lift of the displacement component of a domain vector. -/
def domainPosH2 (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  (LinearEquiv.ofInjective TauCeti.h2ToH1L.toLinearMap TauCeti.h2ToH1L_injective).symm
    ⟨wavePos U, ((mem_waveGeneratorDomain_iff U).mp hU).1⟩

theorem domainPosH2_def (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    domainPosH2 U hU =
      (LinearEquiv.ofInjective TauCeti.h2ToH1L.toLinearMap TauCeti.h2ToH1L_injective).symm
        ⟨wavePos U, ((mem_waveGeneratorDomain_iff U).mp hU).1⟩ := by rfl

/-- Canonical `H¹(ℝ)` lift of the velocity component of a domain vector. -/
def domainVelH1 (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  (LinearEquiv.ofInjective TauCeti.h1ValueL.toLinearMap TauCeti.h1ValueL_injective).symm
    ⟨waveVel U, ((mem_waveGeneratorDomain_iff U).mp hU).2⟩

theorem domainVelH1_def (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    domainVelH1 U hU =
      (LinearEquiv.ofInjective TauCeti.h1ValueL.toLinearMap TauCeti.h1ValueL_injective).symm
        ⟨waveVel U, ((mem_waveGeneratorDomain_iff U).mp hU).2⟩ := by rfl

@[grind =]
theorem h2ToH1L_domainPosH2 (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    TauCeti.h2ToH1L (domainPosH2 U hU) = wavePos U := by
  rw [domainPosH2_def]
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective TauCeti.h2ToH1L.toLinearMap
      TauCeti.h2ToH1L_injective).apply_symm_apply
        ⟨wavePos U, ((mem_waveGeneratorDomain_iff U).mp hU).1⟩)

@[grind =]
theorem h2ValueL_domainPosH2 (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    TauCeti.h2ValueL (domainPosH2 U hU) = TauCeti.h1ValueL (wavePos U) := by
  rw [TauCeti.h2ValueL_apply, h2ToH1L_domainPosH2]

@[grind =]
theorem h2DerivL_domainPosH2 (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    TauCeti.h2DerivL (domainPosH2 U hU) = TauCeti.h1DerivL (wavePos U) := by
  rw [TauCeti.h2DerivL_apply, h2ToH1L_domainPosH2]

@[grind =]
theorem h1ValueL_domainVelH1 (U : WavePhase) (hU : U ∈ waveGeneratorDomain) :
    TauCeti.h1ValueL (domainVelH1 U hU) = waveVel U := by
  rw [domainVelH1_def]
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective TauCeti.h1ValueL.toLinearMap
      TauCeti.h1ValueL_injective).apply_symm_apply
        ⟨waveVel U, ((mem_waveGeneratorDomain_iff U).mp hU).2⟩)

@[grind =]
theorem domainPosH2_pair (u₂ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v₁ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    domainPosH2 (wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁))
      (pair_mem_waveGeneratorDomain u₂ v₁) = u₂ := by
  apply TauCeti.h2ToH1L_injective
  rw [h2ToH1L_domainPosH2, wavePos_wavePair]

@[grind =]
theorem domainVelH1_pair (u₂ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v₁ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    domainVelH1 (wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁))
      (pair_mem_waveGeneratorDomain u₂ v₁) = v₁ := by
  apply TauCeti.h1ValueL_injective
  rw [h1ValueL_domainVelH1, waveVel_wavePair]

/-- Proof irrelevance of the domain witness in `domainPosH2`. -/
theorem domainPosH2_congr {U : WavePhase} (h₁ h₂ : U ∈ waveGeneratorDomain) :
    domainPosH2 U h₁ = domainPosH2 U h₂ :=
  TauCeti.h2ToH1L_injective ((h2ToH1L_domainPosH2 U h₁).trans (h2ToH1L_domainPosH2 U h₂).symm)

/-- Proof irrelevance of the domain witness in `domainVelH1`. -/
theorem domainVelH1_congr {U : WavePhase} (h₁ h₂ : U ∈ waveGeneratorDomain) :
    domainVelH1 U h₁ = domainVelH1 U h₂ :=
  TauCeti.h1ValueL_injective ((h1ValueL_domainVelH1 U h₁).trans (h1ValueL_domainVelH1 U h₂).symm)

/-- `domainPosH2` is additive on `waveGeneratorDomain`. -/
theorem domainPosH2_add (U₁ U₂ : waveGeneratorDomain) :
    domainPosH2 (U₁ + U₂).1 (U₁ + U₂).2 = domainPosH2 U₁.1 U₁.2 + domainPosH2 U₂.1 U₂.2 := by
  apply TauCeti.h2ToH1L_injective
  have hw := wavePos.map_add U₁.1 U₂.1
  have ht := TauCeti.h2ToH1L.map_add (domainPosH2 U₁.1 U₁.2) (domainPosH2 U₂.1 U₂.2)
  rw [h2ToH1L_domainPosH2, ht, h2ToH1L_domainPosH2, h2ToH1L_domainPosH2]
  exact hw

/-- `domainPosH2` commutes with scalar multiplication on `waveGeneratorDomain`. -/
theorem domainPosH2_smul (c : ℝ) (U : waveGeneratorDomain) :
    domainPosH2 (c • U).1 (c • U).2 = c • domainPosH2 U.1 U.2 := by
  apply TauCeti.h2ToH1L_injective
  have hw := wavePos.map_smul c U.1
  have ht := TauCeti.h2ToH1L.map_smul c (domainPosH2 U.1 U.2)
  rw [h2ToH1L_domainPosH2, ht, h2ToH1L_domainPosH2]
  exact hw

/-- Additivity of the `waveRefGenerator` formula on `waveGeneratorDomain`. -/
theorem waveRefGenerator_map_add (U₁ U₂ : waveGeneratorDomain) :
    wavePair (domainVelH1 (U₁ + U₂).1 (U₁ + U₂).2)
        (TauCeti.h2SecondDerivL (domainPosH2 (U₁ + U₂).1 (U₁ + U₂).2) -
          TauCeti.h2ValueL (domainPosH2 (U₁ + U₂).1 (U₁ + U₂).2)) =
      wavePair (domainVelH1 U₁.1 U₁.2)
          (TauCeti.h2SecondDerivL (domainPosH2 U₁.1 U₁.2) -
            TauCeti.h2ValueL (domainPosH2 U₁.1 U₁.2)) +
        wavePair (domainVelH1 U₂.1 U₂.2)
          (TauCeti.h2SecondDerivL (domainPosH2 U₂.1 U₂.2) -
            TauCeti.h2ValueL (domainPosH2 U₂.1 U₂.2)) := by
  have hwa := wavePair_add (domainVelH1 U₁.1 U₁.2) (domainVelH1 U₂.1 U₂.2)
    (TauCeti.h2SecondDerivL (domainPosH2 U₁.1 U₁.2) - TauCeti.h2ValueL (domainPosH2 U₁.1 U₁.2))
    (TauCeti.h2SecondDerivL (domainPosH2 U₂.1 U₂.2) - TauCeti.h2ValueL (domainPosH2 U₂.1 U₂.2))
  have h1 : domainVelH1 (U₁ + U₂).1 (U₁ + U₂).2 =
      domainVelH1 U₁.1 U₁.2 + domainVelH1 U₂.1 U₂.2 := by
    apply TauCeti.h1ValueL_injective
    have hv := waveVel.map_add U₁.1 U₂.1
    have ht := TauCeti.h1ValueL.map_add (domainVelH1 U₁.1 U₁.2) (domainVelH1 U₂.1 U₂.2)
    have hL : TauCeti.h1ValueL (domainVelH1 (U₁ + U₂).1 (U₁ + U₂).2) =
        waveVel U₁.1 + waveVel U₂.1 :=
      (h1ValueL_domainVelH1 (U₁ + U₂).1 (U₁ + U₂).2).trans hv
    have hR : TauCeti.h1ValueL (domainVelH1 U₁.1 U₁.2 + domainVelH1 U₂.1 U₂.2) =
        waveVel U₁.1 + waveVel U₂.1 := by
      rw [ht, h1ValueL_domainVelH1, h1ValueL_domainVelH1]
    exact hL.trans hR.symm
  have h2d : TauCeti.h2SecondDerivL (domainPosH2 (U₁ + U₂).1 (U₁ + U₂).2) =
      TauCeti.h2SecondDerivL (domainPosH2 U₁.1 U₁.2) +
        TauCeti.h2SecondDerivL (domainPosH2 U₂.1 U₂.2) :=
    (congrArg TauCeti.h2SecondDerivL (domainPosH2_add U₁ U₂)).trans
      (TauCeti.h2SecondDerivL.map_add _ _)
  have h2v : TauCeti.h2ValueL (domainPosH2 (U₁ + U₂).1 (U₁ + U₂).2) =
      TauCeti.h2ValueL (domainPosH2 U₁.1 U₁.2) +
        TauCeti.h2ValueL (domainPosH2 U₂.1 U₂.2) :=
    (congrArg TauCeti.h2ValueL (domainPosH2_add U₁ U₂)).trans
      (TauCeti.h2ValueL.map_add _ _)
  have h2 : TauCeti.h2SecondDerivL (domainPosH2 (U₁ + U₂).1 (U₁ + U₂).2) -
        TauCeti.h2ValueL (domainPosH2 (U₁ + U₂).1 (U₁ + U₂).2) =
      (TauCeti.h2SecondDerivL (domainPosH2 U₁.1 U₁.2) -
        TauCeti.h2ValueL (domainPosH2 U₁.1 U₁.2)) +
      (TauCeti.h2SecondDerivL (domainPosH2 U₂.1 U₂.2) -
        TauCeti.h2ValueL (domainPosH2 U₂.1 U₂.2)) :=
    (congrArg₂ (· - ·) h2d h2v).trans (by abel)
  exact (congrArg₂ wavePair h1 h2).trans hwa.symm

/-- Scalar homogeneity of the `waveRefGenerator` formula on `waveGeneratorDomain`. -/
theorem waveRefGenerator_map_smul (c : ℝ) (U : waveGeneratorDomain) :
    wavePair (domainVelH1 (c • U).1 (c • U).2)
        (TauCeti.h2SecondDerivL (domainPosH2 (c • U).1 (c • U).2) -
          TauCeti.h2ValueL (domainPosH2 (c • U).1 (c • U).2)) =
      (RingHom.id ℝ c) • wavePair (domainVelH1 U.1 U.2)
        (TauCeti.h2SecondDerivL (domainPosH2 U.1 U.2) -
          TauCeti.h2ValueL (domainPosH2 U.1 U.2)) := by
  have hws := wavePair_smul c (domainVelH1 U.1 U.2)
    (TauCeti.h2SecondDerivL (domainPosH2 U.1 U.2) - TauCeti.h2ValueL (domainPosH2 U.1 U.2))
  have h1 : domainVelH1 (c • U).1 (c • U).2 = c • domainVelH1 U.1 U.2 := by
    apply TauCeti.h1ValueL_injective
    have hv := waveVel.map_smul c U.1
    have ht := TauCeti.h1ValueL.map_smul c (domainVelH1 U.1 U.2)
    have hL : TauCeti.h1ValueL (domainVelH1 (c • U).1 (c • U).2) = c • waveVel U.1 :=
      (h1ValueL_domainVelH1 (c • U).1 (c • U).2).trans hv
    have hR : TauCeti.h1ValueL (c • domainVelH1 U.1 U.2) = c • waveVel U.1 := by
      rw [ht, h1ValueL_domainVelH1]
    exact hL.trans hR.symm
  have h2d : TauCeti.h2SecondDerivL (domainPosH2 (c • U).1 (c • U).2) =
      c • TauCeti.h2SecondDerivL (domainPosH2 U.1 U.2) :=
    (congrArg TauCeti.h2SecondDerivL (domainPosH2_smul c U)).trans
      (TauCeti.h2SecondDerivL.map_smul _ _)
  have h2v : TauCeti.h2ValueL (domainPosH2 (c • U).1 (c • U).2) =
      c • TauCeti.h2ValueL (domainPosH2 U.1 U.2) :=
    (congrArg TauCeti.h2ValueL (domainPosH2_smul c U)).trans
      (TauCeti.h2ValueL.map_smul _ _)
  have h2 : TauCeti.h2SecondDerivL (domainPosH2 (c • U).1 (c • U).2) -
        TauCeti.h2ValueL (domainPosH2 (c • U).1 (c • U).2) =
      c • (TauCeti.h2SecondDerivL (domainPosH2 U.1 U.2) -
        TauCeti.h2ValueL (domainPosH2 U.1 U.2)) :=
    (congrArg₂ (· - ·) h2d h2v).trans (smul_sub _ _ _).symm
  exact (congrArg₂ wavePair h1 h2).trans hws.symm

/-- Reference skew-adjoint Klein–Gordon generator `(u, v) ↦ (v, u'' - u)` on `waveGeneratorDomain`.
It satisfies `⟪A₀ U, U⟫ = 0` on `WavePhase`, making it `m`-dissipative for the standard
`H¹(ℝ) × L²(ℝ)` Hilbert norm. -/
def waveRefGenerator : WavePhase →ₗ.[ℝ] WavePhase where
  domain := waveGeneratorDomain
  toFun :=
    { toFun := fun U ↦
        wavePair (domainVelH1 U.1 U.2)
          (TauCeti.h2SecondDerivL (domainPosH2 U.1 U.2) - TauCeti.h2ValueL (domainPosH2 U.1 U.2))
      map_add' := waveRefGenerator_map_add
      map_smul' := waveRefGenerator_map_smul }

@[simp, grind =]
theorem waveRefGenerator_domain : waveRefGenerator.domain = waveGeneratorDomain := by rfl

theorem waveRefGenerator_def (U : waveRefGenerator.domain) :
    waveRefGenerator U =
      wavePair (domainVelH1 U.1 (waveRefGenerator_domain ▸ U.2))
        (TauCeti.h2SecondDerivL (domainPosH2 U.1 (waveRefGenerator_domain ▸ U.2)) -
          TauCeti.h2ValueL (domainPosH2 U.1 (waveRefGenerator_domain ▸ U.2))) := by rfl

/-- Action of `waveRefGenerator` on a pair `(h2ToH1L u₂, h1ValueL v₁)`. -/
theorem waveRefGenerator_apply_pair (u₂ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v₁ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    waveRefGenerator
        ⟨wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁),
          waveRefGenerator_domain.symm ▸ pair_mem_waveGeneratorDomain u₂ v₁⟩ =
      wavePair v₁ (TauCeti.h2SecondDerivL u₂ - TauCeti.h2ValueL u₂) := by
  rw [waveRefGenerator_def, domainVelH1_congr _ (pair_mem_waveGeneratorDomain u₂ v₁),
    domainPosH2_congr _ (pair_mem_waveGeneratorDomain u₂ v₁), domainVelH1_pair, domainPosH2_pair]

/-- Energy conservation inner-product identity `⟪A₀ U, U⟫ = 0` for `waveRefGenerator`. -/
theorem real_inner_waveRefGenerator_self (U : waveRefGenerator.domain) :
    inner ℝ (waveRefGenerator U) (U : WavePhase) = 0 := by
  have hmem : U.1 ∈ waveGeneratorDomain := waveRefGenerator_domain ▸ U.2
  have h1 := domainVelH1_congr (waveRefGenerator_domain ▸ U.2) hmem
  have h2 := domainPosH2_congr (waveRefGenerator_domain ▸ U.2) hmem
  have heq : waveRefGenerator U =
      wavePair (domainVelH1 U.1 hmem)
        (TauCeti.h2SecondDerivL (domainPosH2 U.1 hmem) -
          TauCeti.h2ValueL (domainPosH2 U.1 hmem)) :=
    (waveRefGenerator_def U).trans
      (congrArg₂ wavePair h1
        (congrArg₂ (· - ·) (congrArg TauCeti.h2SecondDerivL h2)
          (congrArg TauCeti.h2ValueL h2)))
  have hpair : inner ℝ (waveRefGenerator U) (U : WavePhase) =
      inner ℝ (domainVelH1 U.1 hmem) (wavePos U.1) +
        inner ℝ (TauCeti.h2SecondDerivL (domainPosH2 U.1 hmem) -
          TauCeti.h2ValueL (domainPosH2 U.1 hmem)) (waveVel U.1) :=
    (congrArg₂ (inner ℝ) heq (wavePair_wavePos_waveVel U.1).symm).trans
      (inner_wavePair _ _ _ _)
  have hv := h1ValueL_domainVelH1 U.1 hmem
  have hterm1 : inner ℝ (domainVelH1 U.1 hmem) (wavePos U.1) =
      inner ℝ (waveVel U.1) (TauCeti.h1ValueL (wavePos U.1)) +
        inner ℝ (TauCeti.h1DerivL (domainVelH1 U.1 hmem)) (TauCeti.h1DerivL (wavePos U.1)) :=
    (inner_h1_eq _ _).trans (congrArg (· + _) (congrArg (inner ℝ · _) hv))
  have hsec := TauCeti.inner_h2SecondDerivL_eq_neg_inner
    (domainPosH2 U.1 hmem) (domainVelH1 U.1 hmem)
  have hsec' : inner ℝ (TauCeti.h2SecondDerivL (domainPosH2 U.1 hmem)) (waveVel U.1) =
      -inner ℝ (TauCeti.h1DerivL (wavePos U.1)) (TauCeti.h1DerivL (domainVelH1 U.1 hmem)) :=
    (congrArg (inner ℝ _) hv.symm).trans
      (hsec.trans (congrArg (-inner ℝ · _) (h2DerivL_domainPosH2 U.1 hmem)))
  have hval' : inner ℝ (TauCeti.h2ValueL (domainPosH2 U.1 hmem)) (waveVel U.1) =
      inner ℝ (TauCeti.h1ValueL (wavePos U.1)) (waveVel U.1) :=
    congrArg (inner ℝ · (waveVel U.1)) (h2ValueL_domainPosH2 U.1 hmem)
  have hterm2 : inner ℝ (TauCeti.h2SecondDerivL (domainPosH2 U.1 hmem) -
        TauCeti.h2ValueL (domainPosH2 U.1 hmem)) (waveVel U.1) =
      -inner ℝ (TauCeti.h1DerivL (wavePos U.1)) (TauCeti.h1DerivL (domainVelH1 U.1 hmem)) -
        inner ℝ (TauCeti.h1ValueL (wavePos U.1)) (waveVel U.1) :=
    (inner_sub_left _ _ _).trans (congrArg₂ (· - ·) hsec' hval')
  have h1c := hterm1.trans (congrArg₂ (· + ·) (real_inner_comm _ _) (real_inner_comm _ _))
  have hfull := hpair.trans (congrArg₂ (· + ·) h1c hterm2)
  have hcancel : ∀ x y : ℝ, (x + y) + (-y - x) = 0 := fun x y ↦ by ring
  exact hfull.trans (hcancel _ _)

/-- `waveRefGenerator` is dissipative on `WavePhase`. -/
theorem isDissipative_waveRefGenerator :
    TauCeti.Semigroups.IsDissipative waveRefGenerator :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos waveRefGenerator).mpr fun U ↦
    (real_inner_waveRefGenerator_self U).le

/-- `waveRefGenerator` is `m`-dissipative on `WavePhase`. -/
theorem isMDissipative_waveRefGenerator :
    TauCeti.Semigroups.IsMDissipative waveRefGenerator := by
  refine isDissipative_waveRefGenerator.isMDissipative one_pos fun F ↦ ?_
  set f := wavePos F
  set g := waveVel F
  obtain ⟨u₂, hu₂⟩ := (TauCeti.bijective_realLineNegLaplacian_add_smul (c := 2) (by norm_num)).2
    (g + TauCeti.h1ValueL f)
  set v₁ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 := TauCeti.h2ToH1L u₂ - f
  refine ⟨⟨wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁),
    pair_mem_waveGeneratorDomain u₂ v₁⟩, ?_⟩
  change (1 : ℝ) • wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁) -
      waveRefGenerator ⟨wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁),
        pair_mem_waveGeneratorDomain u₂ v₁⟩ = F
  rw [waveRefGenerator_apply_pair, one_smul, wavePair_sub]
  apply wavePhase_ext
  · simp only [wavePos_wavePair, v₁]; abel
  · simp only [waveVel_wavePair]
    change TauCeti.h1ValueL (TauCeti.h2ToH1L u₂ - f) -
        (TauCeti.h2SecondDerivL u₂ - TauCeti.h2ValueL u₂) = g
    rw [map_sub, ← TauCeti.h2ValueL_apply]
    have hEq : -TauCeti.h2SecondDerivL u₂ + (2 : ℝ) • TauCeti.h2ValueL u₂ =
        g + TauCeti.h1ValueL f := hu₂
    rw [two_smul] at hEq
    calc TauCeti.h2ValueL u₂ - TauCeti.h1ValueL f -
          (TauCeti.h2SecondDerivL u₂ - TauCeti.h2ValueL u₂)
        = (-TauCeti.h2SecondDerivL u₂ + (TauCeti.h2ValueL u₂ + TauCeti.h2ValueL u₂)) -
            TauCeti.h1ValueL f := by abel
      _ = (g + TauCeti.h1ValueL f) - TauCeti.h1ValueL f := by rw [hEq]
      _ = g := add_sub_cancel_right g _


end Papers.arxiv_2302_08114
