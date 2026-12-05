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

public import Papers.arxiv_2302_08114.Density
public import Papers.arxiv_2302_08114.EnergyIdentities
public import Papers.arxiv_2302_08114.Examples
public import Papers.arxiv_2302_08114.WeightedIdentities

/-!
# Linear Energy Decay, Local Energy Decay, and Theorem 1.1

Establishes the time-weighted total energy inequality on classical orbits, Propositions 2.1 and
2.2 for smooth compactly supported initial data, the density extension to weak solutions in
`(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)` yielding Theorem 1.1 (`μ = 1, 2`) and Remark 2.1, the Duhamel
forcing decay bridge for impulse states `(0, f)`, and concrete instantiations for Examples 1 and 2.

## Main declarations

* Time-weighted classical energy bound & Proposition 2.1:
  `one_add_mul_totalEnergy_le_init_add_integral_classical`, `proposition2_1`.
* Smooth local energy decay (Proposition 2.2): `proposition2_2`.
* Weak-solution decay, Theorem 1.1, and Remark 2.1: `h1ValueL_waveSemigroup_norm_le`,
  `one_add_mul_totalEnergy_waveSemigroup_le`, `theorem1_1`, `theorem1_1_of_mu`,
  `remark2_1_local_energy_decay`.
* Duhamel forcing decay bridge: `waveSemigroup_wavePair_zero_decay`.
* Examples 1 & 2 instantiations: `theorem1_1_exampleOnePotential`,
  `theorem1_1_exampleTwoPotential`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 166–201,
456–499, 587–589, 655–656):

* Section 1 (`\label{th1}`, Examples 1–2): `theorem1_1`, `theorem1_1_of_mu`,
  `theorem1_1_exampleOnePotential`, `theorem1_1_exampleTwoPotential`.
* Section 2 (`\label{pro2.1}`, Proof of Theorem 1.1, Remark 2.1):
  `one_add_mul_totalEnergy_le_init_add_integral_classical`, `proposition2_1`, `proposition2_2`,
  `h1ValueL_waveSemigroup_norm_le`, `one_add_mul_totalEnergy_waveSemigroup_le`,
  `remark2_1_local_energy_decay`.
* Section 3 (`\eqref{27}`, `\eqref{30}`, impulse decay): `waveSemigroup_wavePair_zero_decay`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal NNReal Topology

namespace Papers.arxiv_2302_08114

/-! ### 1. Time-Weighted Energy Inequality and Proposition 2.1 -/

/-- Time-weighted energy inequality `(1 + t) E(t) ≤ E(0) + ∫₀ᵗ E(s) ds` along classical orbits
starting in `waveGeneratorDomain`. -/
theorem one_add_mul_totalEnergy_le_init_add_integral_classical (a V : ℝ → ℝ) (ha : IsDampingA1 a)
    (hV1 : IsPotentialV1 V) (U₀ : waveGeneratorDomain) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * totalEnergy V hV1.isBC
        (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t U₀)) ≤
      totalEnergy V hV1.isBC (wavePos U₀.1) (waveVel U₀.1) +
        ∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
          (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator s U₀))
          (waveVel ((waveSemigroup a V ha.isBC hV1.isBC).realOperator s U₀)) := by
  set S := waveSemigroup a V ha.isBC hV1.isBC
  let E : ℝ → ℝ := fun s ↦
    totalEnergy V hV1.isBC (wavePos (S.realOperator s U₀)) (waveVel (S.realOperator s U₀))
  let D : ℝ → ℝ := fun s ↦ ∫ x : ℝ, a x * (waveVel (S.realOperator s U₀) x) ^ 2
  have hU_cont : ContinuousOn (fun s ↦ S.realOperator s U₀) (Set.Icc 0 t) :=
    (S.realOperator_continuousOn_Ici U₀.1).mono Icc_subset_Ici_self
  have hE_cont : ContinuousOn E (Set.Icc 0 t) :=
    (continuous_totalEnergy V hV1.isBC).comp_continuousOn hU_cont
  have hf_cont : ContinuousOn (fun s ↦ (1 + s) * E s) (Set.Icc 0 t) :=
    (continuousOn_const.add continuousOn_id).mul hE_cont
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivWithinAt (fun r ↦ (1 + r) * E r) (1 * E s + (1 + s) * (-D s)) (Set.Ioi s) s := by
    rintro s ⟨hs0, _⟩
    have h1 : HasDerivWithinAt (fun r : ℝ ↦ 1 + r) 1 (Set.Ici 0) s :=
      (hasDerivWithinAt_id s (Set.Ici 0)).const_add 1
    have h2 : HasDerivWithinAt E (-D s) (Set.Ici 0) s :=
      hasDerivWithinAt_totalEnergy_classical a V ha.isBC hV1 U₀ hs0.le
    exact (h1.mul h2).mono (Ioi_subset_Ici hs0.le)
  have hle : ∀ s ∈ Set.Ioo (0 : ℝ) t, 1 * E s + (1 + s) * (-D s) ≤ E s := by
    rintro s ⟨hs0, _⟩
    have hs1 : 0 ≤ 1 + s := by linarith
    have hD_nn : 0 ≤ D s := integral_nonneg fun x ↦ mul_nonneg (ha.nonneg x) (sq_nonneg _)
    nlinarith
  have hsub := sub_le_integral_of_hasDeriv_right_of_le
    (g' := fun s ↦ 1 * E s + (1 + s) * (-D s))
    ht hf_cont hderiv hE_cont.integrableOn_Icc hle
  have h0 : (1 + (0 : ℝ)) * E 0 = totalEnergy V hV1.isBC (wavePos U₀.1) (waveVel U₀.1) := by
    dsimp only [E]
    rw [S.realOperator_zero_apply U₀.1]
    ring
  change (1 + t) * E t ≤ totalEnergy V hV1.isBC (wavePos U₀.1) (waveVel U₀.1) +
    ∫ s in (0 : ℝ)..t, E s
  rw [← h0]
  linarith only [hsub]

private lemma proposition2_1_pointwise {a V : ℝ → ℝ} (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V)
    {η₀ C₁ k : ℝ} (hη₀ : 0 < η₀) (hC₁ : 0 < C₁)
    (hG_nn : ∀ (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)),
      0 ≤ lyapunovG a V ha1.isBC hV1.isBC L ε₁ ha2.L_pos k u v)
    (hG_int : ∀ (U₀ : waveGeneratorDomain) {t : ℝ}, 0 ≤ t →
      lyapunovG a V ha1.isBC hV1.isBC L ε₁ ha2.L_pos k
          (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
          (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) +
        η₀ * (∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
          (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀))
          (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀))) ≤
        C₁ * (‖wavePos U₀.1‖ ^ 2 + ‖waveVel U₀.1‖ ^ 2 +
          ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
            (TauCeti.h1ValueL
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀)) x) ^ 2))
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    let C := max (3 * C₁ / η₀) ((1 + hV1.isBC.linftyNorm) / 2 + 3 * C₁ / η₀)
    (∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
      (wavePos
        ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s (testPairToWavePhase φ ψ)))
      (waveVel
        ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s (testPairToWavePhase φ ψ)))) ≤
      C * (‖ofTestFunctionH1 φ‖ ^ 2 + ‖TauCeti.h1ValueL (ofTestFunctionH1 ψ)‖ ^ 2 +
        invSqrtPotNormSq a V (ofTestFunctionH1 φ) (TauCeti.h1ValueL (ofTestFunctionH1 ψ))) ∧
    (1 + t) * totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ)))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ))) ≤
      C * (‖ofTestFunctionH1 φ‖ ^ 2 + ‖TauCeti.h1ValueL (ofTestFunctionH1 ψ)‖ ^ 2 +
        invSqrtPotNormSq a V (ofTestFunctionH1 φ) (TauCeti.h1ValueL (ofTestFunctionH1 ψ))) := by
  dsimp only
  let C_int : ℝ := 3 * C₁ / η₀
  let C_tot : ℝ := (1 + hV1.isBC.linftyNorm) / 2 + C_int
  let N₀ : ℝ := ‖ofTestFunctionH1 φ‖ ^ 2 + ‖TauCeti.h1ValueL (ofTestFunctionH1 ψ)‖ ^ 2 +
    invSqrtPotNormSq a V (ofTestFunctionH1 φ) (TauCeti.h1ValueL (ofTestFunctionH1 ψ))
  have hP_nn : 0 ≤ invSqrtPotNormSq a V (ofTestFunctionH1 φ)
      (TauCeti.h1ValueL (ofTestFunctionH1 ψ)) :=
    invSqrtPotNormSq_nonneg (a := a) hV1.nonneg _ _
  have hN₀_nn : 0 ≤ N₀ := by
    dsimp only [N₀]
    linarith only [sq_nonneg ‖ofTestFunctionH1 φ‖,
      sq_nonneg ‖TauCeti.h1ValueL (ofTestFunctionH1 ψ)‖, hP_nn]
  have hpos0 : wavePos (testPairToWavePhase φ ψ) = ofTestFunctionH1 φ := by
    rw [testPairToWavePhase_def, wavePos_wavePair]
  have hvel0 : waveVel (testPairToWavePhase φ ψ) = TauCeti.h1ValueL (ofTestFunctionH1 ψ) := by
    rw [testPairToWavePhase_def, waveVel_wavePair]
  have hdamp := l2_norm_sq_add_damping_integral_le_testPair ha1 hV1 φ ψ ht
  have hdamp_le : ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
      (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s
        (testPairToWavePhase φ ψ))) x) ^ 2 ≤
      2 * (‖TauCeti.h1ValueL (ofTestFunctionH1 φ)‖ ^ 2 +
        invSqrtPotNormSq a V (ofTestFunctionH1 φ) (TauCeti.h1ValueL (ofTestFunctionH1 ψ))) := by
    linarith only [hdamp,
      sq_nonneg ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
        (testPairToWavePhase φ ψ)))‖]
  have hφ_val : ‖TauCeti.h1ValueL (ofTestFunctionH1 φ)‖ ^ 2 ≤ ‖ofTestFunctionH1 φ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (TauCeti.norm_h1ValueL_le _) 2
  have hG_t := hG_nn
    (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ)))
    (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ)))
  have hlyap := hG_int
    ⟨testPairToWavePhase φ ψ, testPairToWavePhase_mem_waveGeneratorDomain φ ψ⟩ ht
  change lyapunovG a V ha1.isBC hV1.isBC L ε₁ ha2.L_pos k
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ)))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ))) +
    η₀ * (∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s (testPairToWavePhase φ ψ)))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s
        (testPairToWavePhase φ ψ)))) ≤
    C₁ * (‖wavePos (testPairToWavePhase φ ψ)‖ ^ 2 + ‖waveVel (testPairToWavePhase φ ψ)‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
        (TauCeti.h1ValueL
          (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s
            (testPairToWavePhase φ ψ))) x) ^ 2) at hlyap
  rw [hpos0, hvel0] at hlyap
  have heta_int : η₀ * (∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s (testPairToWavePhase φ ψ)))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s
        (testPairToWavePhase φ ψ)))) ≤ (3 * C₁) * N₀ := by
    have hsum : ‖ofTestFunctionH1 φ‖ ^ 2 + ‖TauCeti.h1ValueL (ofTestFunctionH1 ψ)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
          (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s
            (testPairToWavePhase φ ψ))) x) ^ 2 ≤
        3 * N₀ := by
      have hψ_nn : 0 ≤ ‖TauCeti.h1ValueL (ofTestFunctionH1 ψ)‖ ^ 2 := sq_nonneg _
      dsimp only [N₀]
      linarith only [hdamp_le, hφ_val, hψ_nn, hP_nn]
    have hmul := mul_le_mul_of_nonneg_left hsum hC₁.le
    linarith only [hG_t, hlyap, hmul]
  have hint_bound : ∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s (testPairToWavePhase φ ψ)))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s (testPairToWavePhase φ ψ))) ≤
      C_int * N₀ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hη₀]
    linarith only [heta_int]
  have hE0 : totalEnergy V hV1.isBC (wavePos (testPairToWavePhase φ ψ))
      (waveVel (testPairToWavePhase φ ψ)) ≤ ((1 + hV1.isBC.linftyNorm) / 2) * N₀ := by
    rw [hpos0, hvel0]
    refine (totalEnergy_le_norm_sq hV1.isBC _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hV1.isBC.linftyNorm_nonneg])
    dsimp only [N₀]
    linarith only [hP_nn]
  have hweighted := one_add_mul_totalEnergy_le_init_add_integral_classical a V ha1 hV1
    ⟨testPairToWavePhase φ ψ, testPairToWavePhase_mem_waveGeneratorDomain φ ψ⟩ ht
  change (1 + t) * totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ)))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
        (testPairToWavePhase φ ψ))) ≤
    totalEnergy V hV1.isBC (wavePos (testPairToWavePhase φ ψ))
        (waveVel (testPairToWavePhase φ ψ)) +
      ∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
        (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s (testPairToWavePhase φ ψ)))
        (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s
          (testPairToWavePhase φ ψ))) at hweighted
  have htot_bound : (1 + t) * totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ)))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ))) ≤
      C_tot * N₀ := by
    calc
      (1 + t) * totalEnergy V hV1.isBC
          (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
            (testPairToWavePhase φ ψ)))
          (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
            (testPairToWavePhase φ ψ)))
          ≤ totalEnergy V hV1.isBC (wavePos (testPairToWavePhase φ ψ))
              (waveVel (testPairToWavePhase φ ψ)) +
            ∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s
                (testPairToWavePhase φ ψ)))
              (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s
                (testPairToWavePhase φ ψ))) := hweighted
      _ ≤ ((1 + hV1.isBC.linftyNorm) / 2) * N₀ + C_int * N₀ := add_le_add hE0 hint_bound
      _ = C_tot * N₀ := by dsimp only [C_tot]; ring
  exact ⟨hint_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN₀_nn),
    htot_bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN₀_nn)⟩

/-- **Proposition 2.1**: Integrated energy bound and `(1 + t)` total-energy decay estimate for
smooth compactly supported initial data `[φ, ψ] ∈ C_c^∞(ℝ) × C_c^∞(ℝ)`. -/
theorem proposition2_1 (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {t : ℝ}, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, totalEnergy V hV1.isBC
        (wavePos
          ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s (testPairToWavePhase φ ψ)))
        (waveVel
          ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s (testPairToWavePhase φ ψ)))) ≤
        C * (‖ofTestFunctionH1 φ‖ ^ 2 + ‖TauCeti.h1ValueL (ofTestFunctionH1 ψ)‖ ^ 2 +
          invSqrtPotNormSq a V (ofTestFunctionH1 φ) (TauCeti.h1ValueL (ofTestFunctionH1 ψ))) ∧
      (1 + t) * totalEnergy V hV1.isBC
        (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ)))
        (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t (testPairToWavePhase φ ψ))) ≤
        C * (‖ofTestFunctionH1 φ‖ ^ 2 + ‖TauCeti.h1ValueL (ofTestFunctionH1 ψ)‖ ^ 2 +
          invSqrtPotNormSq a V (ofTestFunctionH1 φ) (TauCeti.h1ValueL (ofTestFunctionH1 ψ))) := by
  obtain ⟨k, _, η₀, hη₀, C₁, hC₁, hG_nn, hG_int⟩ :=
    exists_lyapunovG_nonneg_and_integral_energy_le_classical a V ha1 ha2 hV1 hV2 hV0
  have hC_int_pos : 0 < 3 * C₁ / η₀ := div_pos (mul_pos (by norm_num) hC₁) hη₀
  exact ⟨max (3 * C₁ / η₀) ((1 + hV1.isBC.linftyNorm) / 2 + 3 * C₁ / η₀),
    lt_of_lt_of_le hC_int_pos (le_max_left _ _),
    fun φ ψ t ht ↦ proposition2_1_pointwise ha1 ha2 hV1 hη₀ hC₁ hG_nn hG_int φ ψ ht⟩

/-! ### 2. Proposition 2.2: Smooth Local Energy Decay -/

/-- **Proposition 2.2**: Local `L²({|x| ≤ L})` decay `(1 + t) ∫_{|x| ≤ L} u(t, x)² dx ≤ C I₀²`
for smooth compactly supported initial data `[φ, ψ] ∈ C_c^∞(ℝ) × C_c^∞(ℝ)`, stated for both
`μ = 2` and `μ = 1`. -/
theorem proposition2_2 (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {t : ℝ}, 0 ≤ t →
      (1 + t) * ∫ x in {x : ℝ | |x| ≤ L},
          (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
            (testPairToWavePhase φ ψ))) x) ^ 2 ≤
        C * initialDataNorm 2 a V (ofTestFunctionH1 φ)
          (TauCeti.h1ValueL (ofTestFunctionH1 ψ)) ^ 2 ∧
      (1 + t) * ∫ x in {x : ℝ | |x| ≤ L},
          (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
            (testPairToWavePhase φ ψ))) x) ^ 2 ≤
        C * initialDataNorm 1 a V (ofTestFunctionH1 φ)
          (TauCeti.h1ValueL (ofTestFunctionH1 ψ)) ^ 2 := by
  obtain ⟨C₁, hC₁, hpro21⟩ := proposition2_1 a V ha1 ha2 hV1 hV2 hV0
  set V_L : ℝ := min (V L) (V (-L))
  have hVL : 0 < V_L := lt_min (hV1.pos L) (hV1.pos (-L))
  refine ⟨(2 / V_L) * C₁, by positivity, fun φ ψ t ht ↦ ?_⟩
  let u₀ := ofTestFunctionH1 φ
  let u₁ := TauCeti.h1ValueL (ofTestFunctionH1 ψ)
  have hloc := setIntegral_abs_le_waveSemigroup_le_totalEnergy a V ha1.isBC hV1 hV2
    ha2.L_pos.le (testPairToWavePhase φ ψ) t
  have hE := (hpro21 φ ψ ht).2
  have hI2 : ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + invSqrtPotNormSq a V u₀ u₁ = initialDataNorm 2 a V u₀ u₁ ^ 2 :=
    (initialDataNorm_two_sq (invSqrtPotNormSq_nonneg hV1.nonneg u₀ u₁)).symm
  have hb2 : (1 + t) * ∫ x in {x : ℝ | |x| ≤ L},
      (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
        (testPairToWavePhase φ ψ))) x) ^ 2 ≤
      ((2 / V_L) * C₁) * initialDataNorm 2 a V u₀ u₁ ^ 2 := by
    have ht1 : 0 ≤ 1 + t := by linarith
    calc
      (1 + t) * ∫ x in {x : ℝ | |x| ≤ L},
          (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
            (testPairToWavePhase φ ψ))) x) ^ 2
          ≤ (1 + t) * ((2 / V_L) * totalEnergy V hV1.isBC
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
                (testPairToWavePhase φ ψ)))
              (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
                (testPairToWavePhase φ ψ)))) :=
            mul_le_mul_of_nonneg_left hloc ht1
      _ = (2 / V_L) * ((1 + t) * totalEnergy V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
              (testPairToWavePhase φ ψ)))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t
              (testPairToWavePhase φ ψ)))) := by ring
      _ ≤ (2 / V_L) * (C₁ * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + invSqrtPotNormSq a V u₀ u₁)) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
      _ = ((2 / V_L) * C₁) * initialDataNorm 2 a V u₀ u₁ ^ 2 := by rw [hI2]; ring
  have hI2_le_I1 : initialDataNorm 2 a V u₀ u₁ ^ 2 ≤ initialDataNorm 1 a V u₀ u₁ ^ 2 :=
    pow_le_pow_left₀ (initialDataNorm_nonneg 2 a V u₀ u₁) (initialDataNorm_two_le_one a V u₀ u₁) 2
  exact ⟨hb2, hb2.trans (mul_le_mul_of_nonneg_left hI2_le_I1 (by positivity))⟩

/-! ### 3. Density Extension, Theorem 1.1, and Remark 2.1 -/

/-- Uniform-in-time `L²(ℝ)` bound `‖u(t, ·)‖ ≤ √2 I₀^{(2)}` for every mild orbit starting in
`(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)`. -/
theorem h1ValueL_waveSemigroup_norm_le {a V : ℝ → ℝ} (ha1 : IsDampingA1 a)
    (hV1 : IsPotentialV1 V) {U₀ : WavePhase}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)))
    (hu₁ : MemWeightedL2 V (waveVel U₀)) {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ≤
      Real.sqrt 2 * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) := by
  have hle := l2_norm_sq_add_damping_integral_le ha1 hV1 hu₀ hu₁ ht
  have hd_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
      (TauCeti.h1ValueL
        (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator s U₀)) x) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ ↦
      integral_nonneg fun x ↦ mul_nonneg (ha1.nonneg x) (sq_nonneg _)
  have hval : ‖TauCeti.h1ValueL (wavePos U₀)‖ ^ 2 ≤ ‖wavePos U₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (TauCeti.norm_h1ValueL_le _) 2
  have hsq : ‖TauCeti.h1ValueL
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ^ 2 ≤
      2 * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 := by
    rw [initialDataNorm_two_sq (invSqrtPotNormSq_nonneg hV1.nonneg _ _)]
    linarith [sq_nonneg ‖waveVel U₀‖]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (initialDataNorm_nonneg 2 a V _ _)] at hsqrt

/-- Weak-solution time-weighted energy estimate `(1 + t) E(t) ≤ C I₀^{(2) 2}` obtained from
Proposition 2.1 by `C_c^∞` density in `(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)`. -/
theorem one_add_mul_totalEnergy_waveSemigroup_le (a V : ℝ → ℝ) (ha1 : IsDampingA1 a)
    {L ε₁ : ℝ} (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U₀ : WavePhase},
      MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)) → MemWeightedL2 V (waveVel U₀) →
      ∀ {t : ℝ}, 0 ≤ t →
        (1 + t) * totalEnergy V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
          C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 := by
  obtain ⟨C, hC, hpro21⟩ := proposition2_1 a V ha1 ha2 hV1 hV2 hV0
  refine ⟨C, hC, fun {U₀} hu₀ hu₁ {t} ht ↦ ?_⟩
  let S := waveSemigroup a V ha1.isBC hV1.isBC
  obtain ⟨φ, ψ, ht_h1, ht_l2, _, _, _, _, _, ht_i2⟩ :=
    exists_testFunction_approx_initialData ha1 hV1 (wavePos U₀) (waveVel U₀) hu₀ hu₁
  have ht_pos : Tendsto (fun n : ℕ ↦ ofTestFunctionH1 (φ n)) atTop (𝓝 (wavePos U₀)) := by
    simpa only [ofTestFunctionH1_def] using ht_h1
  have ht_vel : Tendsto (fun n : ℕ ↦ TauCeti.h1ValueL (ofTestFunctionH1 (ψ n))) atTop
      (𝓝 (waveVel U₀)) := by
    refine ht_l2.congr fun n ↦ ?_
    rw [ofTestFunctionH1_def, ambientToLp_testFunction_eq_h1ValueL]
  have ht_pair : Tendsto (fun n : ℕ ↦ testPairToWavePhase (φ n) (ψ n)) atTop (𝓝 U₀) := by
    have hp := (WithLp.prodContinuousLinearEquiv 2 ℝ
      (TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.tendsto
      (wavePos U₀, waveVel U₀)
    have hcomp := hp.comp (ht_pos.prodMk_nhds ht_vel)
    simpa only [Function.comp_def, WithLp.prodContinuousLinearEquiv_symm_apply, ← wavePair_def,
      ← testPairToWavePhase_def, wavePair_wavePos_waveVel] using hcomp
  have ht_lhs : Tendsto (fun n : ℕ ↦ (1 + t) * totalEnergy V hV1.isBC
      (wavePos (S.realOperator t (testPairToWavePhase (φ n) (ψ n))))
      (waveVel (S.realOperator t (testPairToWavePhase (φ n) (ψ n))))) atTop
      (𝓝 ((1 + t) * totalEnergy V hV1.isBC
        (wavePos (S.realOperator t U₀)) (waveVel (S.realOperator t U₀)))) := by
    have hcont : Continuous (fun U : WavePhase ↦
        (1 + t) * totalEnergy V hV1.isBC
          (wavePos (S.realOperator t U)) (waveVel (S.realOperator t U))) :=
      continuous_const.mul
        ((continuous_totalEnergy V hV1.isBC).comp (S.realOperator t).continuous)
    exact (hcont.tendsto U₀).comp ht_pair
  have ht_i2' : Tendsto (fun n : ℕ ↦ initialDataNorm 2 a V
      (ofTestFunctionH1 (φ n)) (TauCeti.h1ValueL (ofTestFunctionH1 (ψ n)))) atTop
      (𝓝 (initialDataNorm 2 a V (wavePos U₀) (waveVel U₀))) := by
    refine ht_i2.congr fun n ↦ ?_
    rw [ofTestFunctionH1_def, ofTestFunctionH1_def, ambientToLp_testFunction_eq_h1ValueL]
  have ht_rhs : Tendsto (fun n : ℕ ↦ C * initialDataNorm 2 a V
      (ofTestFunctionH1 (φ n)) (TauCeti.h1ValueL (ofTestFunctionH1 (ψ n))) ^ 2) atTop
      (𝓝 (C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2)) :=
    tendsto_const_nhds.mul (ht_i2'.pow 2)
  refine le_of_tendsto_of_tendsto' ht_lhs ht_rhs fun n ↦ ?_
  have hn := (hpro21 (φ n) (ψ n) ht).2
  have hI2 : ‖ofTestFunctionH1 (φ n)‖ ^ 2 + ‖TauCeti.h1ValueL (ofTestFunctionH1 (ψ n))‖ ^ 2 +
      invSqrtPotNormSq a V (ofTestFunctionH1 (φ n)) (TauCeti.h1ValueL (ofTestFunctionH1 (ψ n))) =
      initialDataNorm 2 a V (ofTestFunctionH1 (φ n))
        (TauCeti.h1ValueL (ofTestFunctionH1 (ψ n))) ^ 2 :=
    (initialDataNorm_two_sq (invSqrtPotNormSq_nonneg hV1.nonneg _ _)).symm
  rwa [hI2] at hn

private lemma theorem1_1_pointwise {a V : ℝ → ℝ} (ha1 : IsDampingA1 a) (hV1 : IsPotentialV1 V)
    {C₁ C : ℝ} (hC₁ : 0 < C₁) (hC : 0 < C) (hC_sq2 : Real.sqrt 2 ≤ C) (hC_C1 : C₁ ≤ C)
    (hC_6C1 : Real.sqrt (6 * C₁) ≤ C) {U₀ : WavePhase}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)))
    (hu₁ : MemWeightedL2 V (waveVel U₀)) {t : ℝ} (ht : 0 ≤ t)
    (hEw : (1 + t) * totalEnergy V hV1.isBC
        (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C₁ * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2) :
    ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ∧
    ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ≤
      C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ∧
    totalEnergy V hV1.isBC
        (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ ∧
    totalEnergy V hV1.isBC
        (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ ∧
    energyNorm V hV1.isBC
        (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) ∧
    energyNorm V hV1.isBC
        (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
  have ht1_pos : 0 < 1 + t := by linarith
  have hI2_nn : 0 ≤ initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) :=
    initialDataNorm_nonneg 2 a V (wavePos U₀) (waveVel U₀)
  have hI2_le_I1 : initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ≤
      initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) :=
    initialDataNorm_two_le_one a V (wavePos U₀) (waveVel U₀)
  have hI2_sq_le_I1_sq : initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 ≤
      initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ^ 2 :=
    pow_le_pow_left₀ hI2_nn hI2_le_I1 2
  have hL2_2 : ‖TauCeti.h1ValueL
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ≤
      C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) :=
    (h1ValueL_waveSemigroup_norm_le ha1 hV1 hu₀ hu₁ ht).trans
      (mul_le_mul_of_nonneg_right hC_sq2 hI2_nn)
  have hL2_1 : ‖TauCeti.h1ValueL
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) :=
    hL2_2.trans (mul_le_mul_of_nonneg_left hI2_le_I1 hC.le)
  have hEt_C1 : totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C₁ * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ := by
    have hEw' := hEw
    rw [mul_comm (1 + t) _] at hEw'
    exact (le_mul_inv_iff₀ ht1_pos).mpr hEw'
  have hEt_2 : totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ :=
    hEt_C1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_C1 (sq_nonneg _)) (inv_nonneg.mpr ht1_pos.le))
  have hEt_1 : totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ :=
    hEt_2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI2_sq_le_I1_sq hC.le) (inv_nonneg.mpr ht1_pos.le))
  have hEn_sq : energyNorm V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ^ 2 ≤
      (6 * C₁) * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ := by
    refine (energyNorm_sq_le_six_mul_totalEnergy V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))).trans ?_
    calc
      6 * totalEnergy V hV1.isBC
          (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
          (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
          ≤ 6 * (C₁ * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹) :=
            mul_le_mul_of_nonneg_left hEt_C1 (by norm_num)
      _ = (6 * C₁) * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ := by ring
  have hEn_sqrt := Real.sqrt_le_sqrt hEn_sq
  rw [Real.sqrt_sq (energyNorm_nonneg V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))),
    Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) hC₁.le) (sq_nonneg _)),
    Real.sqrt_mul (mul_nonneg (by norm_num) hC₁.le),
    Real.sqrt_sq hI2_nn, Real.sqrt_eq_rpow ((1 + t)⁻¹),
    Real.inv_rpow ht1_pos.le, ← Real.rpow_neg ht1_pos.le, one_div] at hEn_sqrt
  have hEn_2 : energyNorm V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) :=
    hEn_sqrt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_6C1 hI2_nn) (Real.rpow_nonneg ht1_pos.le _))
  have hEn_1 : energyNorm V hV1.isBC
      (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) :=
    hEn_2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI2_le_I1 hC.le) (Real.rpow_nonneg ht1_pos.le _))
  exact ⟨hL2_1, hL2_2, hEt_2, hEt_1, hEn_1, hEn_2⟩

/-- **Theorem 1.1**: Under `(A.1)`, `(A.2)`, `(V.1)`, `(V.2)`, and `V(0) < (4 max {4, 12 L²})⁻¹`,
every weak solution `U(t) = S(t) U₀` with `[u₀, u₁] ∈ (H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)` satisfies
`‖u(t, ·)‖ ≤ C I₀`, `E(t) ≤ C I₀² (1 + t)⁻¹`, and `‖U(t)‖_E ≤ C I₀ (1 + t)^{-1/2}` for both
`μ = 1` and `μ = 2`. -/
theorem theorem1_1 (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U₀ : WavePhase},
      MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)) → MemWeightedL2 V (waveVel U₀) →
      ∀ {t : ℝ}, 0 ≤ t →
        ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ≤
          C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ∧
        ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ≤
          C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ∧
        totalEnergy V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
          C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ ∧
        totalEnergy V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
          C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ ∧
        energyNorm V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
          C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) ∧
        energyNorm V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
          C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
  obtain ⟨C₁, hC₁, hE_weak⟩ := one_add_mul_totalEnergy_waveSemigroup_le a V ha1 ha2 hV1 hV2 hV0
  exact ⟨max (Real.sqrt 2) (max C₁ (Real.sqrt (6 * C₁))),
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (le_max_left _ _),
    fun {U₀} hu₀ hu₁ {t} ht ↦
      theorem1_1_pointwise ha1 hV1 hC₁
        (lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (le_max_left _ _))
        (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
        hu₀ hu₁ ht (hE_weak hu₀ hu₁ ht)⟩

/-- Unified `μ ∈ {1, 2}` formulation of Theorem 1.1. -/
theorem theorem1_1_of_mu (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℕ}, μ = 1 ∨ μ = 2 → ∀ {U₀ : WavePhase},
      MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)) → MemWeightedL2 V (waveVel U₀) →
      ∀ {t : ℝ}, 0 ≤ t →
        ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ≤
          C * initialDataNorm μ a V (wavePos U₀) (waveVel U₀) ∧
        totalEnergy V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
          C * initialDataNorm μ a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ ∧
        energyNorm V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
          C * initialDataNorm μ a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
  obtain ⟨C, hC, hth1⟩ := theorem1_1 a V ha1 ha2 hV1 hV2 hV0
  refine ⟨C, hC, fun {μ} hμ {U₀} hu₀ hu₁ {t} ht ↦ ?_⟩
  obtain ⟨hL2_1, hL2_2, hEt_2, hEt_1, hEn_1, hEn_2⟩ := hth1 hu₀ hu₁ ht
  rcases hμ with rfl | rfl
  · exact ⟨hL2_1, hEt_1, hEn_1⟩
  · exact ⟨hL2_2, hEt_2, hEn_2⟩

/-- **Remark 2.1**: Local `L²({|x| ≤ L})` energy decay `(1 + t) ∫_{|x| ≤ L} u(t, x)² dx ≤ C I₀²`
for weak solutions `U(t) = S(t) U₀` with `[u₀, u₁] ∈ (H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)`. -/
theorem remark2_1_local_energy_decay (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U₀ : WavePhase},
      MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)) → MemWeightedL2 V (waveVel U₀) →
      ∀ {t : ℝ}, 0 ≤ t →
        (1 + t) * ∫ x in {x : ℝ | |x| ≤ L},
            (TauCeti.h1ValueL
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) x) ^ 2 ≤
          C * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 ∧
        (1 + t) * ∫ x in {x : ℝ | |x| ≤ L},
            (TauCeti.h1ValueL
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) x) ^ 2 ≤
          C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ^ 2 := by
  obtain ⟨C₁, hC₁, hE_weak⟩ := one_add_mul_totalEnergy_waveSemigroup_le a V ha1 ha2 hV1 hV2 hV0
  set V_L : ℝ := min (V L) (V (-L))
  have hVL : 0 < V_L := lt_min (hV1.pos L) (hV1.pos (-L))
  refine ⟨(2 / V_L) * C₁, by positivity, fun {U₀} hu₀ hu₁ {t} ht ↦ ?_⟩
  have hloc := setIntegral_abs_le_waveSemigroup_le_totalEnergy a V ha1.isBC hV1 hV2
    ha2.L_pos.le U₀ t
  have hE := hE_weak hu₀ hu₁ ht
  have ht1 : 0 ≤ 1 + t := by linarith
  have hb2 : (1 + t) * ∫ x in {x : ℝ | |x| ≤ L},
      (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) x) ^ 2 ≤
      ((2 / V_L) * C₁) * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 := by
    calc
      (1 + t) * ∫ x in {x : ℝ | |x| ≤ L},
          (TauCeti.h1ValueL
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) x) ^ 2
          ≤ (1 + t) * ((2 / V_L) * totalEnergy V hV1.isBC
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
              (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))) :=
            mul_le_mul_of_nonneg_left hloc ht1
      _ = (2 / V_L) * ((1 + t) * totalEnergy V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))) := by ring
      _ ≤ (2 / V_L) * (C₁ * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
      _ = ((2 / V_L) * C₁) * initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 := by ring
  have hI2_le_I1 : initialDataNorm 2 a V (wavePos U₀) (waveVel U₀) ^ 2 ≤
      initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ^ 2 :=
    pow_le_pow_left₀ (initialDataNorm_nonneg 2 a V _ _) (initialDataNorm_two_le_one a V _ _) 2
  exact ⟨hb2, hb2.trans (mul_le_mul_of_nonneg_left hI2_le_I1 (by positivity))⟩

/-! ### 4. Duhamel Forcing Decay Bridge -/

/-- Decay estimates for the wave semigroup applied to forcing impulses `(0, f)` with
`f ∈ L²(ℝ, w)`, used inside the Duhamel integral in Section 3. -/
theorem waveSemigroup_wavePair_zero_decay (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Lp ℝ 2 (volume : Measure ℝ)}, MemWeightedL2 V f →
      ∀ {τ : ℝ}, 0 ≤ τ →
        ‖TauCeti.h1ValueL
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator τ (wavePair 0 f)))‖ ≤
          C * (‖f‖ + invSqrtPotNorm a V 0 f) ∧
        energyNorm V hV1.isBC
            (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator τ (wavePair 0 f)))
            (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator τ (wavePair 0 f))) ≤
          C * (1 + τ) ^ (-(2⁻¹ : ℝ)) * (‖f‖ + invSqrtPotNorm a V 0 f) := by
  obtain ⟨C, hC, hth1⟩ := theorem1_1 a V ha1 ha2 hV1 hV2 hV0
  refine ⟨C, hC, fun {f} hf {τ} hτ ↦ ?_⟩
  have hpos0 : wavePos (wavePair 0 f) = 0 := wavePos_wavePair 0 f
  have hvel0 : waveVel (wavePair 0 f) = f := waveVel_wavePair 0 f
  have hmem0 : MemWeightedL2 V (TauCeti.h1ValueL (wavePos (wavePair 0 f))) := by
    rw [hpos0, map_zero]
    exact memWeightedL2_zero V
  have hmem1 : MemWeightedL2 V (waveVel (wavePair 0 f)) := by rwa [hvel0]
  have hI1 : initialDataNorm 1 a V (wavePos (wavePair 0 f)) (waveVel (wavePair 0 f)) =
      ‖f‖ + invSqrtPotNorm a V 0 f := by
    rw [hpos0, hvel0, initialDataNorm_one, norm_zero, zero_add]
  obtain ⟨hL2, _, _, _, hEn, _⟩ := hth1 hmem0 hmem1 hτ
  rw [hI1] at hL2 hEn
  refine ⟨hL2, ?_⟩
  rwa [mul_right_comm]

/-! ### 5. Instantiations for Examples 1 and 2 -/

/-- **Theorem 1.1 for Example 1**: decay estimates for the algebraic short-range potential
`V(x) = exampleOnePotential L β V₀` when `0 < L`, `1 < β`, `0 < V₀`, and
`2 V₀ / L^β < (4 max {4, 12 L²})⁻¹`. -/
theorem theorem1_1_exampleOnePotential (a : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ β V₀ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hβ : 1 < β) (hV₀ : 0 < V₀)
    (hsmall : 2 * V₀ / L ^ β < (4 * max 4 (12 * L ^ 2))⁻¹) :
    let hV1 := isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀
    ∃ C : ℝ, 0 < C ∧ ∀ {U₀ : WavePhase},
      MemWeightedL2 (exampleOnePotential L β V₀) (TauCeti.h1ValueL (wavePos U₀)) →
      MemWeightedL2 (exampleOnePotential L β V₀) (waveVel U₀) →
      ∀ {t : ℝ}, 0 ≤ t →
        ‖TauCeti.h1ValueL (wavePos
            ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))‖ ≤
          C * initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) ∧
        ‖TauCeti.h1ValueL (wavePos
            ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))‖ ≤
          C * initialDataNorm 2 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) ∧
        totalEnergy (exampleOnePotential L β V₀) hV1.isBC
            (wavePos ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))
            (waveVel ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀)) ≤
          C * initialDataNorm 2 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) ^ 2 *
            (1 + t)⁻¹ ∧
        totalEnergy (exampleOnePotential L β V₀) hV1.isBC
            (wavePos ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))
            (waveVel ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀)) ≤
          C * initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) ^ 2 *
            (1 + t)⁻¹ ∧
        energyNorm (exampleOnePotential L β V₀) hV1.isBC
            (wavePos ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))
            (waveVel ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀)) ≤
          C * initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) *
            (1 + t) ^ (-(2⁻¹ : ℝ)) ∧
        energyNorm (exampleOnePotential L β V₀) hV1.isBC
            (wavePos ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))
            (waveVel ((waveSemigroup a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC).realOperator
              t U₀)) ≤
          C * initialDataNorm 2 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) *
            (1 + t) ^ (-(2⁻¹ : ℝ)) := by
  dsimp only
  have hV1 := isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀
  have hV2 := isPotentialV2_exampleOnePotential ha2.L_pos hβ hV₀
  have hV0 : exampleOnePotential L β V₀ 0 < (4 * max 4 (12 * L ^ 2))⁻¹ := by
    rwa [exampleOnePotential_zero ha2.L_pos (zero_lt_one.trans hβ)]
  exact theorem1_1 a (exampleOnePotential L β V₀) ha1 ha2 hV1 hV2 hV0

/-- **Theorem 1.1 for Example 2**: decay estimates for the Gaussian potential
`V(x) = exampleTwoPotential ν V₀` when `0 < ν`, `0 < V₀`, and
`V₀ < (4 max {4, 12 L²})⁻¹`. -/
theorem theorem1_1_exampleTwoPotential (a : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ ν V₀ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hν : 0 < ν) (hV₀ : 0 < V₀)
    (hsmall : V₀ < (4 * max 4 (12 * L ^ 2))⁻¹) :
    let hV1 := isPotentialV1_exampleTwoPotential hν hV₀
    ∃ C : ℝ, 0 < C ∧ ∀ {U₀ : WavePhase},
      MemWeightedL2 (exampleTwoPotential ν V₀) (TauCeti.h1ValueL (wavePos U₀)) →
      MemWeightedL2 (exampleTwoPotential ν V₀) (waveVel U₀) →
      ∀ {t : ℝ}, 0 ≤ t →
        ‖TauCeti.h1ValueL (wavePos
            ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))‖ ≤
          C * initialDataNorm 1 a (exampleTwoPotential ν V₀) (wavePos U₀) (waveVel U₀) ∧
        ‖TauCeti.h1ValueL (wavePos
            ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))‖ ≤
          C * initialDataNorm 2 a (exampleTwoPotential ν V₀) (wavePos U₀) (waveVel U₀) ∧
        totalEnergy (exampleTwoPotential ν V₀) hV1.isBC
            (wavePos ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))
            (waveVel ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀)) ≤
          C * initialDataNorm 2 a (exampleTwoPotential ν V₀) (wavePos U₀) (waveVel U₀) ^ 2 *
            (1 + t)⁻¹ ∧
        totalEnergy (exampleTwoPotential ν V₀) hV1.isBC
            (wavePos ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))
            (waveVel ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀)) ≤
          C * initialDataNorm 1 a (exampleTwoPotential ν V₀) (wavePos U₀) (waveVel U₀) ^ 2 *
            (1 + t)⁻¹ ∧
        energyNorm (exampleTwoPotential ν V₀) hV1.isBC
            (wavePos ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))
            (waveVel ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀)) ≤
          C * initialDataNorm 1 a (exampleTwoPotential ν V₀) (wavePos U₀) (waveVel U₀) *
            (1 + t) ^ (-(2⁻¹ : ℝ)) ∧
        energyNorm (exampleTwoPotential ν V₀) hV1.isBC
            (wavePos ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀))
            (waveVel ((waveSemigroup a (exampleTwoPotential ν V₀) ha1.isBC hV1.isBC).realOperator
              t U₀)) ≤
          C * initialDataNorm 2 a (exampleTwoPotential ν V₀) (wavePos U₀) (waveVel U₀) *
            (1 + t) ^ (-(2⁻¹ : ℝ)) := by
  dsimp only
  have hV1 := isPotentialV1_exampleTwoPotential hν hV₀
  have hV2 := isPotentialV2_exampleTwoPotential hν.le hV₀.le
  have hV0 : exampleTwoPotential ν V₀ 0 < (4 * max 4 (12 * L ^ 2))⁻¹ := by
    rwa [exampleTwoPotential_zero ν V₀]
  exact theorem1_1 a (exampleTwoPotential ν V₀) ha1 ha2 hV1 hV2 hV0

end Papers.arxiv_2302_08114
