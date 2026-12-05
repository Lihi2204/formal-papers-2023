module
/- Source paper attribution (adapted work):
   Adapted from Xiaoyan Li, Ryo Ikehata (https://arxiv.org/abs/2305.12666); copyright (c) 2023
   the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2305_12666/README.md. -/
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li and Ryo Ikehata,
"Fast energy decay for wave equation with a monotone potential and an effective damping",
arXiv:2305.12666 (v1), https://arxiv.org/abs/2305.12666.
Original paper copyright (c) 2023 Xiaoyan Li and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2305_12666.Propagation
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
/-!
# Energy Monotonicity, Compactly Supported Approximation, and Finite Speed of Propagation

Energy dissipation `E(t) ≤ E(0)` for all weak solutions of `(1.1)`, approximation of compactly
supported initial data `(1.2)` by compactly supported smooth classical `H²(ℝ) × H¹(ℝ)` orbits, and
finite speed of propagation `u(t, x) = 0` for `|x| > R + t` (`t ≥ 0`).

## Main declarations

* `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.dampedWaveEnergy_le_zero`: global energy
  monotonicity `E(t) ≤ E(0)` for all `t ≥ 0`.
* `Papers.arxiv_2305_12666.exists_classicalOrbit_approx_of_hasInitialSupportInBall`: approximation
  of weak solutions with initial support in `[-R, R]` by classical orbits with initial test data
  supported in `[-(R + ε), R + ε]`.
* `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.eq_zero_of_lt_abs`,
  `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.ae_h1ValueL_eq_zero_of_lt_abs`,
  `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.ae_h1DerivL_eq_zero_of_lt_abs`,
  `Papers.arxiv_2305_12666.IsWeakDampedWaveSol.ae_waveTimeDeriv_eq_zero_of_lt_abs`: finite speed
  of propagation `u(t, x) = 0` for `|x| > R + t`.

## Source correspondence

* `main.tex` (`arXiv:2305.12666v1`, Sections 1–2):
  - Energy dissipation `E(t) ≤ E(0)` used in `(2.14)`.
  - Finite speed of propagation `u(t, x) = 0` for `|x| > R + t` in Theorem 1.1,
    Theorem 1.2, and Section 2 (line 240).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Convolution Distributions ENNReal InnerProductSpace
  NNReal Topology

namespace Papers.arxiv_2305_12666

open TauCeti

local instance instFactOneLeTwoFS : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_fs :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### Energy monotonicity `E(t) ≤ E(0)` -/

private def phaseEnergy (V : ℝ → ℝ) (hV : IsMonotonePotential V) (z : WavePhaseSpace) : ℝ :=
  (1 / 2 : ℝ) * (‖z.snd‖ ^ 2 + ‖h1DerivL z.fst‖ ^ 2 +
    ‖lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL z.fst)‖ ^ 2)

private lemma phaseEnergy_eq_inner (V : ℝ → ℝ) (hV : IsMonotonePotential V) (z : WavePhaseSpace) :
    phaseEnergy V hV z =
      (1 / 2 : ℝ) * (⟪z.snd, z.snd⟫_ℝ + ⟪h1DerivL z.fst, h1DerivL z.fst⟫_ℝ +
        ⟪lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL z.fst),
          lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL z.fst)⟫_ℝ) := by
  simp only [phaseEnergy, real_inner_self_eq_norm_sq]

private lemma phaseEnergy_phase_eq_dampedWaveEnergy {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) :
    phaseEnergy V hV (WithLp.toLp 2 (u t, waveTimeDeriv u t)) = dampedWaveEnergy V u t := by
  rw [dampedWaveEnergy_eq_norm_sqrt_sq hV u t]; rfl

private lemma continuous_phaseEnergy (V : ℝ → ℝ) (hV : IsMonotonePotential V) :
    Continuous (phaseEnergy V hV) := by
  have hfst : Continuous (fun z : WavePhaseSpace ↦ z.fst) :=
    (WithLp.fstL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2) (Lp ℝ 2 (volume : Measure ℝ))).continuous
  have hsnd : Continuous (fun z : WavePhaseSpace ↦ z.snd) :=
    (WithLp.sndL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2) (Lp ℝ 2 (volume : Measure ℝ))).continuous
  have h1 : Continuous (fun z : WavePhaseSpace ↦ ⟪z.snd, z.snd⟫_ℝ) :=
    Continuous.inner (𝕜 := ℝ) hsnd hsnd
  have h2 : Continuous (fun z : WavePhaseSpace ↦ ⟪h1DerivL z.fst, h1DerivL z.fst⟫_ℝ) :=
    Continuous.inner (𝕜 := ℝ) (h1DerivL.continuous.comp hfst) (h1DerivL.continuous.comp hfst)
  have hsqL : Continuous (fun z : WavePhaseSpace ↦
      lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL z.fst)) :=
    (lpInftyMulL2 (sqrtPotentialLpTop V hV)).continuous.comp (h1ValueL.continuous.comp hfst)
  have h3 : Continuous (fun z : WavePhaseSpace ↦
      ⟪lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL z.fst),
        lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL z.fst)⟫_ℝ) :=
    Continuous.inner (𝕜 := ℝ) hsqL hsqL
  exact (continuous_const.mul ((h1.add h2).add h3)).congr fun z ↦ (phaseEnergy_eq_inner V hV z).symm

private lemma inner_sqrtPotential_self {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (w y : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪lpInftyMulL2 (sqrtPotentialLpTop V hV) w, lpInftyMulL2 (sqrtPotentialLpTop V hV) y⟫_ℝ =
      ⟪lpInftyMulL2 (potentialLpTop V hV) y, w⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpInftyMulL2_ae (sqrtPotentialLpTop V hV) w,
    lpInftyMulL2_ae (sqrtPotentialLpTop V hV) y,
    lpInftyMulL2_ae (potentialLpTop V hV) y,
    sqrtPotentialLpTop_ae V hV, potentialLpTop_ae V hV] with x hw hy hVy hsqV hVx
  simp only [RCLike.inner_apply, conj_trivial, hw, hy, hVy, hsqV, hVx]
  have hsq : Real.sqrt (V x) * Real.sqrt (V x) = V x := Real.mul_self_sqrt (hV.nonneg x)
  calc Real.sqrt (V x) * y x * (Real.sqrt (V x) * w x)
      = (Real.sqrt (V x) * Real.sqrt (V x)) * y x * w x := by ring
    _ = V x * y x * w x := by rw [hsq]
    _ = w x * (V x * y x) := by ring

private lemma inner_damping_self_nonneg {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    0 ≤ ⟪lpInftyMulL2 (dampingLpTop a ha) w, w⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [lpInftyMulL2_ae (dampingLpTop a ha) w, dampingLpTop_ae a ha] with x hw hax
  simp only [RCLike.inner_apply, conj_trivial, Pi.zero_apply, hw, hax]
  have h1 := ha.nonneg x
  have h2 := sq_nonneg (w x)
  have h3 : w x * (a x * w x) = a x * (w x) ^ 2 := by ring
  nlinarith

private lemma inner_self_hasDerivWithinAt {s : ℝ}
    {w : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {w' : Lp ℝ 2 (volume : Measure ℝ)}
    (hdw : HasDerivWithinAt w w' (Set.Ici 0) s) :
    HasDerivWithinAt (fun r : ℝ ↦ ⟪w r, w r⟫_ℝ) (2 * ⟪w', w s⟫_ℝ) (Set.Ici 0) s :=
  (hdw.inner ℝ hdw).congr_deriv (by rw [real_inner_comm (w s) w']; ring)

private lemma classicalOrbit_energy_hasDerivWithinAt {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁) (t : ℝ≥0) :
    HasDerivWithinAt
      (fun s : ℝ ↦ phaseEnergy V hV
        (WithLp.toLp 2 (h2ToH1L (u₂ s.toNNReal), h1ValueL (v₁ s.toNNReal))))
      (-⟪lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t)), h1ValueL (v₁ t)⟫_ℝ)
      (Set.Ici 0) (t : ℝ) := by
  rw [isClassicalDampedWaveOrbit_iff] at hcl
  have hu_deriv : HasDerivWithinAt (fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal)) (v₁ t)
      (Set.Ici 0) (t : ℝ) := hcl.2.2.2.1 t
  have hux_deriv : HasDerivWithinAt (fun s : ℝ ↦ h1DerivL (h2ToH1L (u₂ s.toNNReal)))
      (h1DerivL (v₁ t)) (Set.Ici 0) (t : ℝ) := by
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using
      h1DerivL.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hu_deriv
  have hsq_deriv : HasDerivWithinAt
      (fun s : ℝ ↦ lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (h2ToH1L (u₂ s.toNNReal))))
      (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (v₁ t))) (Set.Ici 0) (t : ℝ) := by
    let L := (lpInftyMulL2 (sqrtPotentialLpTop V hV)).comp h1ValueL
    change HasDerivWithinAt (L ∘ fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal)) (L (v₁ t))
      (Set.Ici 0) (t : ℝ)
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using
      L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hu_deriv
  have hv_deriv : HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (v₁ s.toNNReal))
      (h2SecondDerivL (u₂ t) - lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)) -
        lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t))) (Set.Ici 0) (t : ℝ) := hcl.2.2.2.2 t
  have hsum := (((inner_self_hasDerivWithinAt hv_deriv).add
    (inner_self_hasDerivWithinAt hux_deriv)).add
    (inner_self_hasDerivWithinAt hsq_deriv)).const_mul (1 / 2 : ℝ)
  have hsum' : HasDerivWithinAt
      (fun s : ℝ ↦ phaseEnergy V hV
        (WithLp.toLp 2 (h2ToH1L (u₂ s.toNNReal), h1ValueL (v₁ s.toNNReal))))
      _ (Set.Ici 0) (t : ℝ) :=
    hsum.congr
      (fun s _ ↦ by rw [phaseEnergy_eq_inner V hV]; rfl)
      (by rw [phaseEnergy_eq_inner V hV]; rfl)
  refine hsum'.congr_deriv ?_
  simp only [Real.toNNReal_coe]
  have hibp : ⟪h1DerivL (v₁ t), h1DerivL (h2ToH1L (u₂ t))⟫_ℝ =
      -⟪h2SecondDerivL (u₂ t), h1ValueL (v₁ t)⟫_ℝ := by
    rw [← h2DerivL_apply, real_inner_comm (h2DerivL (u₂ t)) (h1DerivL (v₁ t)),
      inner_h2SecondDerivL_eq_neg_inner, neg_neg]
  have hpot : ⟪lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (v₁ t)),
      lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (h2ToH1L (u₂ t)))⟫_ℝ =
      ⟪lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)), h1ValueL (v₁ t)⟫_ℝ := by
    rw [← h2ValueL_apply]
    exact inner_sqrtPotential_self hV (h1ValueL (v₁ t)) (h2ValueL (u₂ t))
  rw [hibp, hpot, inner_sub_left, inner_sub_left]
  ring

private lemma phaseEnergy_semigroup_le_of_mem_domain {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {z : WavePhaseSpace} (hz : z ∈ waveBaseGenerator.domain) (t : ℝ≥0) :
    phaseEnergy V hV (dampedWaveSemigroup V a hV ha t z) ≤ phaseEnergy V hV z := by
  obtain ⟨u₂, v₁, hcl, horb⟩ := exists_classicalOrbit_of_mem_domain V a hV ha z hz
  have hcl' := isClassicalDampedWaveOrbit_iff.mp hcl
  let f : ℝ → ℝ := fun s ↦
    phaseEnergy V hV (WithLp.toLp 2 (h2ToH1L (u₂ s.toNNReal), h1ValueL (v₁ s.toNNReal)))
  have hcont : ContinuousOn f (Set.Ici 0) := by
    have hcont_u : Continuous (fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal)) :=
      hcl'.1.comp continuous_real_toNNReal
    have hcont_v : Continuous (fun s : ℝ ↦ h1ValueL (v₁ s.toNNReal)) :=
      h1ValueL.continuous.comp (hcl'.2.1.comp continuous_real_toNNReal)
    exact ((continuous_phaseEnergy V hV).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (W1p (volume : Measure ℝ) ⊤ 2) (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.comp
        (hcont_u.prodMk hcont_v))).continuousOn
  have hant : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ fun s hs ↦ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have hd := (classicalOrbit_energy_hasDerivWithinAt hV ha hcl s.toNNReal).mono
        Ioi_subset_Ici_self
      rw [Real.coe_toNNReal s hs.le] at hd
      exact (hd.hasDerivAt (Ioi_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      have hd := (classicalOrbit_energy_hasDerivWithinAt hV ha hcl s.toNNReal).mono
        Ioi_subset_Ici_self
      rw [Real.coe_toNNReal s hs.le] at hd
      rw [(hd.hasDerivAt (Ioi_mem_nhds hs)).deriv]
      exact neg_nonpos.mpr (inner_damping_self_nonneg ha _)
  have hle := hant (le_refl (0 : ℝ)) t.2 t.2
  have heq0 : (0 : ℝ).toNNReal = 0 := Real.toNNReal_zero
  have heqt : Real.toNNReal (t : ℝ) = t := by ext; exact Real.coe_toNNReal (t : ℝ) t.2
  change phaseEnergy V hV
      (WithLp.toLp 2 (h2ToH1L (u₂ (Real.toNNReal (t : ℝ))),
        h1ValueL (v₁ (Real.toNNReal (t : ℝ))))) ≤
    phaseEnergy V hV
      (WithLp.toLp 2 (h2ToH1L (u₂ (Real.toNNReal (0 : ℝ))),
        h1ValueL (v₁ (Real.toNNReal (0 : ℝ)))))
    at hle
  rw [heq0, heqt, ← horb 0, ← horb t, (dampedWaveSemigroup V a hV ha).map_zero_apply] at hle
  exact hle

private lemma phaseEnergy_semigroup_le {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (z : WavePhaseSpace) (t : ℝ≥0) :
    phaseEnergy V hV (dampedWaveSemigroup V a hV ha t z) ≤ phaseEnergy V hV z := by
  have hclosed : IsClosed {w : WavePhaseSpace |
      phaseEnergy V hV (dampedWaveSemigroup V a hV ha t w) ≤ phaseEnergy V hV w} :=
    isClosed_le ((continuous_phaseEnergy V hV).comp (dampedWaveSemigroup V a hV ha t).continuous)
      (continuous_phaseEnergy V hV)
  have hsub : (waveBaseGenerator.domain : Set WavePhaseSpace) ⊆
      {w : WavePhaseSpace |
        phaseEnergy V hV (dampedWaveSemigroup V a hV ha t w) ≤ phaseEnergy V hV w} :=
    fun w hw ↦ phaseEnergy_semigroup_le_of_mem_domain hV ha hw t
  have hcl := closure_minimal hsub hclosed
  rw [dense_domain_waveBaseGenerator.closure_eq] at hcl
  exact hcl (mem_univ z)

/-- Energy dissipation `E(t) ≤ E(0)` for all weak solutions of `(1.1)` under `(A.1)` and `(A.2)`. -/
theorem IsWeakDampedWaveSol.dampedWaveEnergy_le_zero {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (t : ℝ≥0) :
    dampedWaveEnergy V u t ≤ dampedWaveEnergy V u 0 := by
  have hu_eq : u = dampedWaveSol V a hV ha u₀ u₁ := hu.eq_dampedWaveSol hV ha
  have h1 : u t = (dampedWaveSemigroup V a hV ha t (WithLp.toLp 2 (u₀, u₁))).fst := by
    rw [hu_eq, dampedWaveSol_def]
  have h2 : waveTimeDeriv u t =
      (dampedWaveSemigroup V a hV ha t (WithLp.toLp 2 (u₀, u₁))).snd := by
    rw [hu_eq, waveTimeDeriv_dampedWaveSol]
  have hle := phaseEnergy_semigroup_le hV ha (WithLp.toLp 2 (u₀, u₁)) t
  rw [← phaseEnergy_phase_eq_dampedWaveEnergy hV u t,
    ← phaseEnergy_phase_eq_dampedWaveEnergy hV u 0, hu.apply_zero, hu.waveTimeDeriv_zero]
  have hp : WithLp.toLp 2
      ((dampedWaveSemigroup V a hV ha t (WithLp.toLp 2 (u₀, u₁))).fst,
        (dampedWaveSemigroup V a hV ha t (WithLp.toLp 2 (u₀, u₁))).snd) =
      dampedWaveSemigroup V a hV ha t (WithLp.toLp 2 (u₀, u₁)) :=
    (WithLp.ext_iff 2).mpr (Prod.ext rfl rfl)
  rw [h1, h2, hp]
  exact hle

/-! ### Compactly supported smooth classical approximation -/

private def approxBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact div_lt_div_of_pos_left one_pos hn (by linarith)

private lemma tendsto_approxBump_rOut :
    Tendsto (fun n : ℕ ↦ (approxBump n).rOut) atTop (𝓝 0) := by
  simpa only [approxBump] using tendsto_one_div_add_atTop_nhds_zero_nat

/-- Sequence of mollified `H¹(ℝ)` initial displacements approximating `u₀`. -/
def approxInitH1 (u₀ : W1p (volume : Measure ℝ) ⊤ 2) (n : ℕ) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  W1p.normedBumpL ENNReal.ofNat_ne_top (approxBump n) u₀

/-- Sequence of mollified `L²(ℝ)` initial velocities approximating `u₁`. -/
def approxInitL2 (u₁ : Lp ℝ 2 (volume : Measure ℝ)) (n : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  normedBumpLp ENNReal.ofNat_ne_top (approxBump n) (volume : Measure ℝ) u₁

/-- Convergence of the mollified initial states `(approxInitH1 u₀ n, approxInitL2 u₁ n)` to
`(u₀, u₁)` in `WavePhaseSpace = H¹(ℝ) × L²(ℝ)`. -/
theorem tendsto_approxInit (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun n : ℕ ↦ (WithLp.toLp 2 (approxInitH1 u₀ n, approxInitL2 u₁ n) : WavePhaseSpace))
      atTop (𝓝 (WithLp.toLp 2 (u₀, u₁))) := by
  have h0 : Tendsto (approxInitH1 u₀) atTop (𝓝 u₀) :=
    W1p.tendsto_normedBumpL ENNReal.ofNat_ne_top tendsto_approxBump_rOut u₀
  have h1 : Tendsto (approxInitL2 u₁) atTop (𝓝 u₁) :=
    tendsto_normedBumpLp ENNReal.ofNat_ne_top tendsto_approxBump_rOut u₁
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ
    (W1p (volume : Measure ℝ) ⊤ 2) (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.tendsto
    (u₀, u₁)).comp (h0.prodMk_nhds h1)

private lemma h2ToH1L_ofTestFunction (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    h2ToH1L (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ))
      (p := 2) 2 ψ) =
      W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 ψ := by
  refine h1ValueL_injective (Lp.ext (Eventually.of_forall fun x ↦ ?_))
  rw [← h2ValueL_apply, coeFn_h2ValueL, coeFn_h1ValueL,
    Wkp.value_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ]

private lemma convolution_normedBump_eq_zero_of_lt_abs {R₀ : ℝ}
    (φ : ContDiffBump (0 : ℝ)) {f : ℝ → ℝ} (hf : ∀ y : ℝ, R₀ < |y| → f y = 0)
    {x : ℝ} (hx : R₀ + φ.rOut < |x|) :
    (φ.normed (volume : Measure ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = 0 := by
  rw [convolution_eq_swap]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rcases lt_or_ge R₀ |y| with hy | hy
  · simp [hf y hy]
  · have hdist : φ.rOut ≤ dist (x - y) 0 := by
      rw [dist_zero_right, Real.norm_eq_abs]
      have htri := abs_sub_abs_le_abs_sub x y
      linarith
    have hφ0 : φ (x - y) = 0 := φ.zero_of_le_dist hdist
    simp [ContDiffBump.normed_def, hφ0]

private lemma approxInitH1_mem_range_ofTestFunction {R : ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : HasInitialSupportInBall R u₀ u₁) (n : ℕ) :
    approxInitH1 u₀ n ∈
      LinearMap.range (W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2) := by
  set R₀ : ℝ := max R 0
  set K : Set ℝ := Metric.closedBall 0 R₀
  have hK : IsCompact K := ProperSpace.isCompact_closedBall 0 R₀
  refine W1p.normedBumpL_mem_range_of_ae_eq_zero ENNReal.ofNat_ne_top (approxBump n) hK ?_
  filter_upwards [(hsupp.ae_h1ValueL_eq_zero.and hsupp.ae_h1DerivL_eq_zero).filter_mono
      (ae_mono restrict_top_volume_fs.le),
    W1p.value_apply_ae u₀, W1p.gradient_apply_ae u₀] with x ⟨hv, hg⟩ hval hgrad hxK
  have hgt : R < |x| := by
    have h1 : R₀ < dist x 0 := by simpa only [K, Metric.mem_closedBall, not_le] using hxK
    rw [dist_zero_right, Real.norm_eq_abs] at h1
    exact lt_of_le_of_lt (le_max_left R 0) h1
  have hv0 : ((u₀ : Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).ofLp.1 = 0 :=
    hval.symm.trans ((coeFn_h1ValueL u₀ x).symm.trans (hv hgt))
  have hg0 : ((u₀ : Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).ofLp.2 = 0 :=
    hgrad.symm.trans ((coeFn_h1DerivL u₀ x).symm.trans (hg hgt))
  exact (WithLp.ext_iff 2).mpr (Prod.ext hv0 hg0)

private lemma approxInitL2_mem_range_ofTestFunction {R : ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : HasInitialSupportInBall R u₀ u₁) (n : ℕ) :
    ∃ ψ₁ : 𝓓((⊤ : Opens ℝ), ℝ),
      h1ValueL (W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 ψ₁) = approxInitL2 u₁ n := by
  rcases hasInitialSupportInBall_iff.mp hsupp with ⟨_, hsupp2⟩
  set R₀ : ℝ := max R 0
  set K : Set ℝ := Metric.closedBall 0 R₀
  have hK : IsCompact K := ProperSpace.isCompact_closedBall 0 R₀
  let u₁_ind : ℝ → ℝ := K.indicator u₁
  have h_mem : MemLp u₁_ind 2 (volume : Measure ℝ) :=
    (Lp.memLp u₁).indicator hK.measurableSet.nullMeasurableSet
  have h_cpt : HasCompactSupport u₁_ind :=
    HasCompactSupport.intro hK fun x hx ↦ indicator_of_notMem hx _
  have h_toLp : h_mem.toLp u₁_ind = u₁ := by
    apply Lp.ext
    filter_upwards [h_mem.coeFn_toLp, hsupp2] with x hx1 hx2
    rw [hx1]
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · have hgt : R < |x| := by
        have h1 : R₀ < dist x 0 := by simpa only [K, Metric.mem_closedBall, not_le] using hxK
        rw [dist_zero_right, Real.norm_eq_abs] at h1
        exact lt_of_le_of_lt (le_max_left R 0) h1
      simp only [u₁_ind, indicator_of_notMem hxK, hx2 hgt]
  let conv₁ : ℝ → ℝ :=
    (approxBump n).normed (volume : Measure ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₁_ind
  have hconv_smooth : ContDiff ℝ (⊤ : ℕ∞) conv₁ :=
    (approxBump n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (approxBump n).contDiff_normed
      (h_mem.locallyIntegrable Fact.out)
  have hconv_cpt : HasCompactSupport conv₁ :=
    (approxBump n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) h_cpt
  let ψ₁ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨conv₁, hconv_smooth, hconv_cpt, subset_univ _⟩
  refine ⟨ψ₁, Lp.ext ?_⟩
  filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) ψ₁,
    normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (approxBump n) h_mem] with x hx1 hx2
  rw [coeFn_h1ValueL, hx1, approxInitL2, ← h_toLp, hx2]; rfl

/-- Approximation of any weak solution with initial support in `[-R, R]` `(1.2)` by classical
`H²(ℝ) × H¹(ℝ)` orbits `(u₂, v₁)` whose initial data vanish almost everywhere outside
`[-(max R 0 + 1 / (n + 1)), max R 0 + 1 / (n + 1)]`. -/
theorem exists_classicalOrbit_approx_of_hasInitialSupportInBall {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ R : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : HasInitialSupportInBall R u₀ u₁) (n : ℕ) :
    ∃ (u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2)
      (v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2),
      IsClassicalDampedWaveOrbit V a hV ha u₂ v₁ ∧
      (∀ t : ℝ≥0,
        dampedWaveSemigroup V a hV ha t
            (WithLp.toLp 2 (approxInitH1 u₀ n, approxInitL2 u₁ n)) =
          WithLp.toLp 2 (h2ToH1L (u₂ t), h1ValueL (v₁ t))) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), max R 0 + 1 / ((n : ℝ) + 1) < |x| →
        h2ValueL (u₂ 0) x = 0 ∧ h2DerivL (u₂ 0) x = 0 ∧ h1ValueL (v₁ 0) x = 0) := by
  rcases hasInitialSupportInBall_iff.mp hsupp with ⟨_, hsupp2⟩
  obtain ⟨ψ₀, hψ₀⟩ := approxInitH1_mem_range_ofTestFunction hsupp n
  obtain ⟨ψ₁, hψ₁⟩ := approxInitL2_mem_range_ofTestFunction hsupp n
  let zₙ : WavePhaseSpace := WithLp.toLp 2 (approxInitH1 u₀ n, approxInitL2 u₁ n)
  have hzₙ : zₙ ∈ waveBaseGenerator.domain := by
    rw [mem_domain_waveBaseGenerator_iff]
    refine ⟨⟨Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ))
        (p := 2) 2 ψ₀, ?_⟩,
      ⟨W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 ψ₁, hψ₁⟩⟩
    rw [h2ToH1L_ofTestFunction, hψ₀]; rfl
  obtain ⟨u₂, v₁, hcl, horb⟩ := exists_classicalOrbit_of_mem_domain V a hV ha zₙ hzₙ
  have hu₂0 : h2ToH1L (u₂ 0) = approxInitH1 u₀ n := by
    have h0 := horb 0
    rw [(dampedWaveSemigroup V a hV ha).map_zero_apply] at h0
    exact (congrArg WithLp.fst h0).symm
  have hv₁0 : h1ValueL (v₁ 0) = approxInitL2 u₁ n := by
    have h0 := horb 0
    rw [(dampedWaveSemigroup V a hV ha).map_zero_apply] at h0
    exact (congrArg WithLp.snd h0).symm
  set R₀ : ℝ := max R 0
  set K : Set ℝ := Metric.closedBall 0 R₀
  have hK : IsCompact K := ProperSpace.isCompact_closedBall 0 R₀
  set nu : Measure ℝ := (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)
  have hnu : nu = (volume : Measure ℝ) := restrict_top_volume_fs
  let f₀ : ℝ → ℝ := K.indicator (W1p.value u₀)
  have hf₀ : MemLp f₀ 2 nu :=
    (Lp.memLp (W1p.value u₀)).indicator hK.measurableSet.nullMeasurableSet
  have hf₀_toLp : hf₀.toLp f₀ = W1p.value u₀ := by
    apply Lp.ext
    filter_upwards [hf₀.coeFn_toLp,
      hsupp.ae_h1ValueL_eq_zero.filter_mono (ae_mono hnu.le)] with x hx1 hx2
    rw [hx1]
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · have hgt : R < |x| := by
        have h1 : R₀ < dist x 0 := by simpa only [K, Metric.mem_closedBall, not_le] using hxK
        rw [dist_zero_right, Real.norm_eq_abs] at h1
        exact lt_of_le_of_lt (le_max_left R 0) h1
      simp only [f₀, indicator_of_notMem hxK, (coeFn_h1ValueL u₀ x).symm.trans (hx2 hgt)]
  let g₀ : ℝ → ℝ := K.indicator (W1p.gradient u₀)
  have hg₀ : MemLp g₀ 2 nu :=
    (Lp.memLp (W1p.gradient u₀)).indicator hK.measurableSet.nullMeasurableSet
  have hg₀_toLp : hg₀.toLp g₀ = W1p.gradient u₀ := by
    apply Lp.ext
    filter_upwards [hg₀.coeFn_toLp,
      hsupp.ae_h1DerivL_eq_zero.filter_mono (ae_mono hnu.le)] with x hx1 hx2
    rw [hx1]
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · have hgt : R < |x| := by
        have h1 : R₀ < dist x 0 := by simpa only [K, Metric.mem_closedBall, not_le] using hxK
        rw [dist_zero_right, Real.norm_eq_abs] at h1
        exact lt_of_le_of_lt (le_max_left R 0) h1
      simp only [g₀, indicator_of_notMem hxK, (coeFn_h1DerivL u₀ x).symm.trans (hx2 hgt)]
  let h₁ : ℝ → ℝ := K.indicator u₁
  have hh₁ : MemLp h₁ 2 (volume : Measure ℝ) :=
    (Lp.memLp u₁).indicator hK.measurableSet.nullMeasurableSet
  have hh₁_toLp : hh₁.toLp h₁ = u₁ := by
    apply Lp.ext
    filter_upwards [hh₁.coeFn_toLp, hsupp2] with x hx1 hx2
    rw [hx1]
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · have hgt : R < |x| := by
        have h1 : R₀ < dist x 0 := by simpa only [K, Metric.mem_closedBall, not_le] using hxK
        rw [dist_zero_right, Real.norm_eq_abs] at h1
        exact lt_of_le_of_lt (le_max_left R 0) h1
      simp only [h₁, indicator_of_notMem hxK, hx2 hgt]
  have hae_val : (h2ValueL (u₂ 0) : ℝ → ℝ) =ᵐ[volume]
      (approxBump n).normed (volume : Measure ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀ := by
    have hconv :=
      (normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (approxBump n) hf₀).filter_mono
        (ae_mono hnu.ge)
    rw [hf₀_toLp] at hconv
    simp only [hnu] at hconv
    filter_upwards [hconv] with x hx
    rw [h2ValueL_apply, hu₂0, approxInitH1, coeFn_h1ValueL, W1p.value_normedBumpL]
    exact hx
  have hae_der : (h2DerivL (u₂ 0) : ℝ → ℝ) =ᵐ[volume]
      (approxBump n).normed (volume : Measure ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₀ := by
    have hconv :=
      (normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (approxBump n) hg₀).filter_mono
        (ae_mono hnu.ge)
    rw [hg₀_toLp] at hconv
    simp only [hnu] at hconv
    filter_upwards [hconv] with x hx
    rw [h2DerivL_apply, hu₂0, approxInitH1, coeFn_h1DerivL, W1p.gradient_normedBumpL]
    exact hx
  have hae_vel : (h1ValueL (v₁ 0) : ℝ → ℝ) =ᵐ[volume]
      (approxBump n).normed (volume : Measure ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h₁ := by
    rw [hv₁0, approxInitL2]
    simpa only [hh₁_toLp] using
      normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (approxBump n) hh₁
  refine ⟨u₂, v₁, hcl, horb, ?_⟩
  filter_upwards [hae_val, hae_der, hae_vel] with x hxv hxd hxw hxlt
  have hxlt' : R₀ + (approxBump n).rOut < |x| := hxlt
  have hnotK : ∀ y : ℝ, R₀ < |y| → y ∉ K := fun y hy ↦ by
    simpa only [K, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] using hy
  refine ⟨?_, ?_, ?_⟩
  · rw [hxv]
    exact convolution_normedBump_eq_zero_of_lt_abs (approxBump n)
      (fun y hy ↦ indicator_of_notMem (hnotK y hy) _) hxlt'
  · rw [hxd]
    exact convolution_normedBump_eq_zero_of_lt_abs (approxBump n)
      (fun y hy ↦ indicator_of_notMem (hnotK y hy) _) hxlt'
  · rw [hxw]
    exact convolution_normedBump_eq_zero_of_lt_abs (approxBump n)
      (fun y hy ↦ indicator_of_notMem (hnotK y hy) _) hxlt'

/-! ### Finite speed of propagation `u(t, x) = 0` for `|x| > R + t` -/

private def coneCutVal (sgn x₀ T δ s x : ℝ) : ℝ :=
  Real.smoothTransition ((sgn * (x - x₀) + T - s) / δ)

private def coneCutSpaceDeriv (sgn x₀ T δ s x : ℝ) : ℝ :=
  (sgn / δ) * deriv Real.smoothTransition ((sgn * (x - x₀) + T - s) / δ)

private def coneCutTimeDeriv (sgn x₀ T δ s x : ℝ) : ℝ :=
  -(1 / δ) * deriv Real.smoothTransition ((sgn * (x - x₀) + T - s) / δ)

private lemma contDiff_coneCutVal (sgn x₀ T δ s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (coneCutVal sgn x₀ T δ s) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma contDiff_coneCutSpaceDeriv (sgn x₀ T δ s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (coneCutSpaceDeriv sgn x₀ T δ s) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.iterate_deriv 1).comp (by fun_prop))

private lemma hasDerivAt_coneCutVal_space (sgn x₀ T δ s x : ℝ) :
    HasDerivAt (coneCutVal sgn x₀ T δ s) (coneCutSpaceDeriv sgn x₀ T δ s x) x := by
  have hd_lin : HasDerivAt (fun y : ℝ ↦ (sgn * (y - x₀) + T - s) / δ) (sgn / δ) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ sgn * (y - x₀) + T - s) sgn x := by
      simpa using (((hasDerivAt_id' x).sub_const x₀).const_mul sgn).add_const (T - s)
    simpa [div_eq_mul_inv] using h1.div_const δ
  have hd := (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable
    one_ne_zero _).hasDerivAt).comp x hd_lin
  exact hd.congr_deriv (by dsimp [coneCutSpaceDeriv]; ring)

private lemma hasDerivAt_coneCutVal_time (sgn x₀ T δ s x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ coneCutVal sgn x₀ T δ r x) (coneCutTimeDeriv sgn x₀ T δ s x) s := by
  have hd_lin : HasDerivAt (fun r : ℝ ↦ (sgn * (x - x₀) + T - r) / δ) (-(1 / δ)) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ sgn * (x - x₀) + T - r) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (sgn * (x - x₀) + T)
    simpa [neg_div] using h1.div_const δ
  have hd := (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable
    one_ne_zero _).hasDerivAt).comp s hd_lin
  exact hd.congr_deriv (by dsimp [coneCutTimeDeriv]; ring)

private lemma abs_coneCutVal_le_one (sgn x₀ T δ s x : ℝ) : |coneCutVal sgn x₀ T δ s x| ≤ 1 :=
  Real.smoothTransition.abs_le_one _

private lemma coneCutVal_nonneg (sgn x₀ T δ s x : ℝ) : 0 ≤ coneCutVal sgn x₀ T δ s x :=
  Real.smoothTransition.nonneg _

private lemma abs_coneCutSpaceDeriv_le {sgn x₀ T δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s x : ℝ, |coneCutSpaceDeriv sgn x₀ T δ s x| ≤ M := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨(|sgn| / δ) * L, by positivity, fun s x ↦ ?_⟩
  rw [coneCutSpaceDeriv, abs_mul, abs_div, abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hL _) (by positivity)

private lemma abs_coneCutTimeDeriv_le {sgn x₀ T δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s x : ℝ, |coneCutTimeDeriv sgn x₀ T δ s x| ≤ M := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨(1 / δ) * L, by positivity, fun s x ↦ ?_⟩
  rw [coneCutTimeDeriv, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hL _) (by positivity)

private def coneCutBCF (sgn x₀ T δ s : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (coneCutVal sgn x₀ T δ s)
    (contDiff_coneCutVal sgn x₀ T δ s).continuous 1 fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_coneCutVal_le_one sgn x₀ T δ s x

private def coneCutTimeDerivBCF (sgn x₀ T δ : ℝ) (hδ : 0 < δ) (s : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (coneCutTimeDeriv sgn x₀ T δ s)
    (contDiff_const.mul ((Real.smoothTransition.contDiff.iterate_deriv 1).comp
      (by fun_prop))).continuous
    (abs_coneCutTimeDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_coneCutTimeDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose_spec.2 s x

private def coneCutSpaceDerivBCF (sgn x₀ T δ : ℝ) (hδ : 0 < δ) (s : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (coneCutSpaceDeriv sgn x₀ T δ s)
    (contDiff_coneCutSpaceDeriv sgn x₀ T δ s).continuous
    (abs_coneCutSpaceDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_coneCutSpaceDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose_spec.2 s x

private def coneCutLpTop (sgn x₀ T δ s : ℝ) : Lp ℝ ⊤ (volume : Measure ℝ) :=
  BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (coneCutBCF sgn x₀ T δ s)

private def coneCutTimeDerivLpTop (sgn x₀ T δ : ℝ) (hδ : 0 < δ) (s : ℝ) :
    Lp ℝ ⊤ (volume : Measure ℝ) :=
  BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (coneCutTimeDerivBCF sgn x₀ T δ hδ s)

private def coneCutSpaceDerivLpTop (sgn x₀ T δ : ℝ) (hδ : 0 < δ) (s : ℝ) :
    Lp ℝ ⊤ (volume : Measure ℝ) :=
  BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (coneCutSpaceDerivBCF sgn x₀ T δ hδ s)

private lemma hasDerivAt_coneCutLpTop (sgn x₀ T δ : ℝ) (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (coneCutLpTop sgn x₀ T δ) (coneCutTimeDerivLpTop sgn x₀ T δ hδ s) s := by
  obtain ⟨L₂, hL₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  have hL₂0 : 0 ≤ L₂ := (norm_nonneg _).trans (hL₂ 0)
  let C : ℝ := L₂ / δ ^ 2
  have hC : 0 ≤ C := by positivity
  have hdiff_deriv : Differentiable ℝ (deriv Real.smoothTransition) :=
    (contDiff_succ_iff_deriv.mp (Real.smoothTransition.contDiff (n := (2 : ℕ∞)))).2.2.differentiable
      one_ne_zero
  have hlip_deriv : LipschitzWith (Real.toNNReal L₂) (deriv Real.smoothTransition) :=
    lipschitzWith_of_nnNorm_deriv_le hdiff_deriv fun τ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL₂0]; exact hL₂ τ
  have hbcf : HasDerivAt (coneCutBCF sgn x₀ T δ) (coneCutTimeDerivBCF sgn x₀ T δ hδ s) s := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO
      (g := fun h : ℝ ↦ C * ‖h‖ ^ 2) ?_ ?_
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1, Eventually.of_forall fun h ↦ ?_⟩
      rw [one_mul, Real.norm_of_nonneg (by positivity),
        BoundedContinuousFunction.norm_le (by positivity)]
      intro x
      simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      let g : ℝ → ℝ := fun r ↦ coneCutVal sgn x₀ T δ r x - r * coneCutTimeDeriv sgn x₀ T δ s x
      have hg_deriv : ∀ r : ℝ,
          HasDerivAt g (coneCutTimeDeriv sgn x₀ T δ r x - coneCutTimeDeriv sgn x₀ T δ s x) r :=
        fun r ↦ (hasDerivAt_coneCutVal_time sgn x₀ T δ r x).sub
          (((hasDerivAt_id' r).mul_const (coneCutTimeDeriv sgn x₀ T δ s x)).congr_deriv
            (one_mul _))
      have hg_bd : ∀ r ∈ segment ℝ s (s + h),
          ‖coneCutTimeDeriv sgn x₀ T δ r x - coneCutTimeDeriv sgn x₀ T δ s x‖ ≤ C * |h| := by
        intro r hr
        rw [segment_eq_image] at hr
        obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hr
        rw [Real.norm_eq_abs, coneCutTimeDeriv, coneCutTimeDeriv, ← mul_sub, abs_mul, abs_neg,
          abs_div, abs_one, abs_of_pos hδ]
        have hstep := Real.dist_eq _ _ ▸ hlip_deriv.dist_le_mul
          ((sgn * (x - x₀) + T - ((1 - θ) * s + θ * (s + h))) / δ)
          ((sgn * (x - x₀) + T - s) / δ)
        rw [Real.coe_toNNReal _ hL₂0] at hstep
        have harg : |((sgn * (x - x₀) + T - ((1 - θ) * s + θ * (s + h))) / δ) -
            ((sgn * (x - x₀) + T - s) / δ)| ≤ |h| / δ := by
          rw [← sub_div, abs_div, abs_of_pos hδ]
          refine div_le_div_of_nonneg_right ?_ hδ.le
          have heq : (sgn * (x - x₀) + T - ((1 - θ) * s + θ * (s + h))) -
              (sgn * (x - x₀) + T - s) = -(θ * h) := by ring
          rw [heq, abs_neg, abs_mul, abs_of_nonneg hθ0]
          exact mul_le_of_le_one_left (abs_nonneg h) hθ1
        calc (1 / δ) * |deriv Real.smoothTransition _ - deriv Real.smoothTransition _|
            ≤ (1 / δ) * (L₂ * (|h| / δ)) :=
              mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left harg hL₂0))
                (by positivity)
          _ = C * |h| := by dsimp [C]; ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hg_deriv r).hasDerivWithinAt) hg_bd (convex_segment s (s + h))
        (left_mem_segment ℝ s (s + h)) (right_mem_segment ℝ s (s + h))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
      have hdiff_eq : coneCutBCF sgn x₀ T δ (s + h) x - coneCutBCF sgn x₀ T δ s x -
          h * coneCutTimeDerivBCF sgn x₀ T δ hδ s x = g (s + h) - g s := by
        change coneCutVal sgn x₀ T δ (s + h) x - coneCutVal sgn x₀ T δ s x -
          h * coneCutTimeDeriv sgn x₀ T δ s x = g (s + h) - g s
        dsimp only [g]; ring
      rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hmvt.trans_eq (by ring)
    · refine (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).mul_isLittleO
        Asymptotics.isLittleO_id_one).const_mul_left C).congr'
        (Eventually.of_forall fun h ↦ by simp [sq])
        (Eventually.of_forall fun h ↦ by simp)
  exact (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ :
      (ℝ →ᵇ ℝ) →L[ℝ] Lp ℝ ⊤ (volume : Measure ℝ)).hasFDerivAt.comp_hasDerivAt s hbcf

private def coneEnergy (V : ℝ → ℝ) (hV : IsMonotonePotential V)
    (u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2)
    (sgn x₀ T δ s : ℝ) : ℝ :=
  let χ := coneCutLpTop sgn x₀ T δ s
  (1 / 2 : ℝ) *
    (⟪lpInftyMulL2 χ (h1ValueL (v₁ s.toNNReal)), h1ValueL (v₁ s.toNNReal)⟫_ℝ +
     ⟪lpInftyMulL2 χ (h2DerivL (u₂ s.toNNReal)), h2DerivL (u₂ s.toNNReal)⟫_ℝ +
     ⟪lpInftyMulL2 χ (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal))),
       lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal))⟫_ℝ)

private lemma coneCut_ibp_h2 (sgn x₀ T δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s) (h2SecondDerivL u), h1ValueL v⟫_ℝ +
      ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s) (h1DerivL v), h2DerivL u⟫_ℝ =
    -⟪lpInftyMulL2 (coneCutSpaceDerivLpTop sgn x₀ T δ hδ s) (h2DerivL u), h1ValueL v⟫_ℝ := by
  obtain ⟨M₀, hM₀, hbd₀⟩ := abs_coneCutSpaceDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ
  set M : ℝ := max 1 M₀
  have hM : 0 ≤ M := by positivity
  have hpsiM : ∀ x ∈ (⊤ : Opens ℝ), |coneCutVal sgn x₀ T δ s x| ≤ M := fun x _ ↦
    (abs_coneCutVal_le_one sgn x₀ T δ s x).trans (le_max_left 1 M₀)
  have hgradM : ∀ x ∈ (⊤ : Opens ℝ), ‖_root_.gradient (coneCutVal sgn x₀ T δ s) x‖ ≤ M :=
    fun x _ ↦ by
      rw [gradient_eq_deriv', Real.norm_eq_abs, (hasDerivAt_coneCutVal_space sgn x₀ T δ s x).deriv]
      exact (hbd₀ s x).trans (le_max_right 1 M₀)
  let w : W1p (volume : Measure ℝ) ⊤ 2 :=
    W1p.contDiffSMul (coneCutVal sgn x₀ T δ s) (contDiff_coneCutVal sgn x₀ T δ s)
      hM hpsiM hgradM (h2DerivToH1L u)
  have hw_val : h1ValueL w = lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s) (h2DerivL u) := by
    apply Lp.ext
    have hae := (W1p.value_contDiffSMul_ae
      (psi := coneCutVal sgn x₀ T δ s) (contDiff_coneCutVal sgn x₀ T δ s) hM hpsiM hgradM
      (h2DerivToH1L u)).filter_mono (ae_mono restrict_top_volume_fs.ge)
    filter_upwards [hae, lpInftyMulL2_ae (coneCutLpTop sgn x₀ T δ s) (h2DerivL u),
      BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
        (coneCutBCF sgn x₀ T δ s)] with x hx1 hx2 hx3
    rw [coeFn_h1ValueL, hx1, smul_eq_mul, hx2, ← coeFn_h1ValueL]
    dsimp [coneCutLpTop]
    rw [hx3, coneCutBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      h1ValueL_h2DerivToH1L]
  have hw_der : h1DerivL w =
      lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s) (h2SecondDerivL u) +
        lpInftyMulL2 (coneCutSpaceDerivLpTop sgn x₀ T δ hδ s) (h2DerivL u) := by
    apply Lp.ext
    have hae := (W1p.gradient_contDiffSMul_ae
      (psi := coneCutVal sgn x₀ T δ s) (contDiff_coneCutVal sgn x₀ T δ s) hM hpsiM hgradM
      (h2DerivToH1L u)).filter_mono (ae_mono restrict_top_volume_fs.ge)
    filter_upwards [hae, Lp.coeFn_add
        (lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s) (h2SecondDerivL u))
        (lpInftyMulL2 (coneCutSpaceDerivLpTop sgn x₀ T δ hδ s) (h2DerivL u)),
      lpInftyMulL2_ae (coneCutLpTop sgn x₀ T δ s) (h2SecondDerivL u),
      lpInftyMulL2_ae (coneCutSpaceDerivLpTop sgn x₀ T δ hδ s) (h2DerivL u),
      BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
        (coneCutBCF sgn x₀ T δ s),
      BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
        (coneCutSpaceDerivBCF sgn x₀ T δ hδ s)] with x hx1 hadd hx2 hx3 hx4 hx5
    rw [coeFn_h1DerivL, hx1, hadd, Pi.add_apply, hx2, hx3, ← coeFn_h1DerivL, ← coeFn_h1ValueL]
    dsimp [coneCutLpTop, coneCutSpaceDerivLpTop]
    rw [hx4, hx5, coneCutBCF, coneCutSpaceDerivBCF,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      h1DerivL_h2DerivToH1L, h1ValueL_h2DerivToH1L, gradient_eq_deriv',
      (hasDerivAt_coneCutVal_space sgn x₀ T δ s x).deriv]
    ring
  have hibp := inner_h1DerivL_eq_neg_inner w v
  rw [hw_der, hw_val, inner_add_left] at hibp
  have hsym : ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s) (h2DerivL u), h1DerivL v⟫_ℝ =
      ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s) (h1DerivL v), h2DerivL u⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutLpTop sgn x₀ T δ s) (h2DerivL u),
      lpInftyMulL2_ae (coneCutLpTop sgn x₀ T δ s) (h1DerivL v)] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  linarith

private lemma coneCutLpTop_ae (sgn x₀ T δ s : ℝ) :
    (coneCutLpTop sgn x₀ T δ s : ℝ → ℝ) =ᵐ[volume] coneCutVal sgn x₀ T δ s :=
  (BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
    (coneCutBCF sgn x₀ T δ s)).mono fun x hx ↦
      hx.trans (congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _) x)

private lemma coneCutTimeDerivLpTop_ae (sgn x₀ T δ : ℝ) (hδ : 0 < δ) (s : ℝ) :
    (coneCutTimeDerivLpTop sgn x₀ T δ hδ s : ℝ → ℝ) =ᵐ[volume] coneCutTimeDeriv sgn x₀ T δ s :=
  (BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
    (coneCutTimeDerivBCF sgn x₀ T δ hδ s)).mono fun x hx ↦
      hx.trans (congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _) x)

private lemma coneCutSpaceDerivLpTop_ae (sgn x₀ T δ : ℝ) (hδ : 0 < δ) (s : ℝ) :
    (coneCutSpaceDerivLpTop sgn x₀ T δ hδ s : ℝ → ℝ) =ᵐ[volume]
      coneCutSpaceDeriv sgn x₀ T δ s :=
  (BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
    (coneCutSpaceDerivBCF sgn x₀ T δ hδ s)).mono fun x hx ↦
      hx.trans (congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _) x)

private lemma coneEnergy_deriv_inner_eq {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (sgn x₀ T δ : ℝ) (hδ : 0 < δ) (t : ℝ≥0)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    -(1 / 2 : ℝ) *
      (⟪lpInftyMulL2 (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h1ValueL v),
          h1ValueL v⟫_ℝ +
       ⟪lpInftyMulL2 (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h2DerivL u),
          h2DerivL u⟫_ℝ +
       ⟪lpInftyMulL2 (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ))
          (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL u)),
         lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL u)⟫_ℝ) +
      ⟪lpInftyMulL2 (coneCutSpaceDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h2DerivL u),
        h1ValueL v⟫_ℝ +
      ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ (t : ℝ))
          (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL v)),
        h1ValueL v⟫_ℝ =
    -(1 / 2 : ℝ) *
      ((∫ x : ℝ, coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h1ValueL v x) ^ 2) +
       (∫ x : ℝ, coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h2DerivL u x) ^ 2) +
       (∫ x : ℝ, coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * V x * (h2ValueL u x) ^ 2)) +
      (∫ x : ℝ, coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x * h2DerivL u x * h1ValueL v x) +
      (∫ x : ℝ, coneCutVal sgn x₀ T δ (t : ℝ) x * a x * (h1ValueL v x) ^ 2) := by
  have hi1 : ⟪lpInftyMulL2 (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h1ValueL v),
      h1ValueL v⟫_ℝ =
      ∫ x : ℝ, coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h1ValueL v x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h1ValueL v),
      coneCutTimeDerivLpTop_ae sgn x₀ T δ hδ (t : ℝ)] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hi2 : ⟪lpInftyMulL2 (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h2DerivL u),
      h2DerivL u⟫_ℝ =
      ∫ x : ℝ, coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h2DerivL u x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h2DerivL u),
      coneCutTimeDerivLpTop_ae sgn x₀ T δ hδ (t : ℝ)] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hi3 : ⟪lpInftyMulL2 (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ))
        (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL u)),
      lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL u)⟫_ℝ =
      ∫ x : ℝ, coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * V x * (h2ValueL u x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ))
        (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL u)),
      lpInftyMulL2_ae (sqrtPotentialLpTop V hV) (h2ValueL u),
      sqrtPotentialLpTop_ae V hV,
      coneCutTimeDerivLpTop_ae sgn x₀ T δ hδ (t : ℝ)] with x h1 h2 hsqV h3
    simp only [RCLike.inner_apply, conj_trivial, h1, h2, hsqV, h3]
    have hsq : Real.sqrt (V x) * Real.sqrt (V x) = V x := Real.mul_self_sqrt (hV.nonneg x)
    calc (Real.sqrt (V x) * h2ValueL u x) *
          (coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (Real.sqrt (V x) * h2ValueL u x))
        = coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x *
            (Real.sqrt (V x) * Real.sqrt (V x)) * (h2ValueL u x) ^ 2 := by ring
      _ = coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * V x * (h2ValueL u x) ^ 2 := by rw [hsq]
  have hi4 : ⟪lpInftyMulL2 (coneCutSpaceDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h2DerivL u),
      h1ValueL v⟫_ℝ =
      ∫ x : ℝ, coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x * h2DerivL u x * h1ValueL v x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutSpaceDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h2DerivL u),
      coneCutSpaceDerivLpTop_ae sgn x₀ T δ hδ (t : ℝ)] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hi5 : ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ (t : ℝ))
        (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL v)),
      h1ValueL v⟫_ℝ =
      ∫ x : ℝ, coneCutVal sgn x₀ T δ (t : ℝ) x * a x * (h1ValueL v x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutLpTop sgn x₀ T δ (t : ℝ))
        (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL v)),
      lpInftyMulL2_ae (dampingLpTop a ha) (h1ValueL v),
      dampingLpTop_ae a ha,
      coneCutLpTop_ae sgn x₀ T δ (t : ℝ)] with x h1 h2 hax h3
    simp only [RCLike.inner_apply, conj_trivial, h1, h2, hax, h3]; ring
  rw [hi1, hi2, hi3, hi4, hi5]

private lemma coneEnergy_deriv_eq_integral {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {sgn x₀ T δ : ℝ} (hsgn : sgn * sgn = 1) (hδ : 0 < δ) (t : ℝ≥0)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    -(1 / 2 : ℝ) *
      (⟪lpInftyMulL2 (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h1ValueL v),
          h1ValueL v⟫_ℝ +
       ⟪lpInftyMulL2 (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h2DerivL u),
          h2DerivL u⟫_ℝ +
       ⟪lpInftyMulL2 (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ))
          (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL u)),
         lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL u)⟫_ℝ) +
      ⟪lpInftyMulL2 (coneCutSpaceDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (h2DerivL u),
        h1ValueL v⟫_ℝ +
      ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ (t : ℝ))
          (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL v)),
        h1ValueL v⟫_ℝ =
      -(∫ x : ℝ, (-(1 / 2 : ℝ) * (sgn * coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x) *
          ((h1ValueL v x + sgn * h2DerivL u x) ^ 2 + V x * (h2ValueL u x) ^ 2) -
        coneCutVal sgn x₀ T δ (t : ℝ) x * a x * (h1ValueL v x) ^ 2)) := by
  rw [coneEnergy_deriv_inner_eq hV ha sgn x₀ T δ hδ t u v]
  have hint1 : Integrable (fun x : ℝ ↦
      coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h1ValueL v x) ^ 2) volume := by
    refine ((Lp.memLp (h1ValueL v)).integrable_sq.const_mul
      ((abs_coneCutTimeDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose)).mono'
      (((contDiff_const.mul ((Real.smoothTransition.contDiff.iterate_deriv 1).comp
        (by fun_prop))).continuous.aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable _).pow 2)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_right
      ((abs_coneCutTimeDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose_spec.2 (t : ℝ) x)
      (sq_nonneg _)
  have hint2 : Integrable (fun x : ℝ ↦
      coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h2DerivL u x) ^ 2) volume := by
    refine ((Lp.memLp (h2DerivL u)).integrable_sq.const_mul
      ((abs_coneCutTimeDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose)).mono'
      (((contDiff_const.mul ((Real.smoothTransition.contDiff.iterate_deriv 1).comp
        (by fun_prop))).continuous.aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable _).pow 2)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_right
      ((abs_coneCutTimeDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose_spec.2 (t : ℝ) x)
      (sq_nonneg _)
  have hint3 : Integrable (fun x : ℝ ↦
      coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * V x * (h2ValueL u x) ^ 2) volume := by
    refine ((Lp.memLp (h2ValueL u)).integrable_sq.const_mul
      ((abs_coneCutTimeDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose *
        ‖potentialBCF V hV‖)).mono'
      ((((contDiff_const.mul ((Real.smoothTransition.contDiff.iterate_deriv 1).comp
        (by fun_prop))).continuous.aestronglyMeasurable).mul
        hV.contDiff.continuous.aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable _).pow 2)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sq]
    have hV_bd : |V x| ≤ ‖potentialBCF V hV‖ := by
      simpa [Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm (potentialBCF V hV) x
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      ((abs_coneCutTimeDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose_spec.2 (t : ℝ) x)
      hV_bd (abs_nonneg _)
      (abs_coneCutTimeDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose_spec.1)
      (sq_nonneg _)
  have hint4 : Integrable (fun x : ℝ ↦
      coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x * h2DerivL u x * h1ValueL v x) volume := by
    refine (((Lp.memLp (h2DerivL u)).integrable_mul (Lp.memLp (h1ValueL v))).norm.const_mul
      ((abs_coneCutSpaceDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose)).mono'
      (((contDiff_coneCutSpaceDeriv sgn x₀ T δ (t : ℝ)).continuous.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_coneCutSpaceDeriv_le (sgn := sgn) (x₀ := x₀) (T := T) hδ).choose_spec.2 (t : ℝ) x)
      (abs_nonneg _)
  have hint5 : Integrable (fun x : ℝ ↦
      coneCutVal sgn x₀ T δ (t : ℝ) x * a x * (h1ValueL v x) ^ 2) volume := by
    obtain ⟨a₂, ha₂_pos, ha_bd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
    refine ((Lp.memLp (h1ValueL v)).integrable_sq.const_mul a₂).mono'
      ((((contDiff_coneCutVal sgn x₀ T δ (t : ℝ)).continuous.aestronglyMeasurable).mul
        ha.continuous.aestronglyMeasurable).mul ((Lp.aestronglyMeasurable _).pow 2))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sq, abs_of_nonneg (ha.nonneg x)]
    have ha_le : a x ≤ a₂ := (ha_bd x).2.trans (div_le_self ha₂_pos.le
      (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))
    have hprod_le : |coneCutVal sgn x₀ T δ (t : ℝ) x| * a x ≤ 1 * a₂ :=
      mul_le_mul (abs_coneCutVal_le_one sgn x₀ T δ (t : ℝ) x) ha_le (ha.nonneg x) zero_le_one
    rw [one_mul] at hprod_le
    exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
  have h12 : Integrable (fun x : ℝ ↦ coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h1ValueL v x) ^ 2 +
      coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h2DerivL u x) ^ 2) volume := hint1.add hint2
  have h123 : Integrable (fun x : ℝ ↦ coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h1ValueL v x) ^ 2 +
      coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h2DerivL u x) ^ 2 +
      coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * V x * (h2ValueL u x) ^ 2) volume := h12.add hint3
  have h123m : Integrable (fun x : ℝ ↦ -(1 / 2 : ℝ) *
      (coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h1ValueL v x) ^ 2 +
       coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h2DerivL u x) ^ 2 +
       coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * V x * (h2ValueL u x) ^ 2)) volume :=
    h123.const_mul _
  have h1234 : Integrable (fun x : ℝ ↦ -(1 / 2 : ℝ) *
      (coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h1ValueL v x) ^ 2 +
       coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * (h2DerivL u x) ^ 2 +
       coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x * V x * (h2ValueL u x) ^ 2) +
      coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x * h2DerivL u x * h1ValueL v x) volume :=
    h123m.add hint4
  rw [← integral_add hint1 hint2, ← integral_add h12 hint3,
    ← integral_const_mul (μ := (volume : Measure ℝ)) (-(1 / 2 : ℝ)),
    ← integral_add h123m hint4, ← integral_add h1234 hint5, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have htd : coneCutTimeDeriv sgn x₀ T δ (t : ℝ) x =
      -(sgn * coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x) := by
    dsimp [coneCutTimeDeriv, coneCutSpaceDeriv]
    rw [← mul_assoc, show sgn * (sgn / δ) = (sgn * sgn) / δ by ring, hsgn]; ring
  have hsd : coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x =
      sgn * (sgn * coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x) := by
    rw [← mul_assoc, hsgn, one_mul]
  rw [htd]; nth_rw 4 [hsd]
  set p : ℝ := sgn * coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x
  have hsq1 : (1 - sgn * sgn) * (h2DerivL u x) ^ 2 = 0 := by rw [hsgn]; ring
  calc -(1 / 2) * (-p * (h1ValueL v x) ^ 2 + -p * (h2DerivL u x) ^ 2 +
        -p * V x * (h2ValueL u x) ^ 2) + sgn * p * h2DerivL u x * h1ValueL v x +
        coneCutVal sgn x₀ T δ (t : ℝ) x * a x * (h1ValueL v x) ^ 2
      = -(-(1 / 2) * p * ((h1ValueL v x + sgn * h2DerivL u x) ^ 2 + V x * (h2ValueL u x) ^ 2) -
          coneCutVal sgn x₀ T δ (t : ℝ) x * a x * (h1ValueL v x) ^ 2) +
          (1 / 2) * p * ((1 - sgn * sgn) * (h2DerivL u x) ^ 2) := by ring
    _ = -(-(1 / 2) * p * ((h1ValueL v x + sgn * h2DerivL u x) ^ 2 + V x * (h2ValueL u x) ^ 2) -
          coneCutVal sgn x₀ T δ (t : ℝ) x * a x * (h1ValueL v x) ^ 2) := by rw [hsq1]; ring

private lemma inner_lpInftyMulL2_hasDerivWithinAt {s : ℝ}
    {χ : ℝ → Lp ℝ ⊤ (volume : Measure ℝ)} {χ' : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hχ : HasDerivWithinAt χ χ' (Set.Ici 0) s)
    {w : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {w' : Lp ℝ 2 (volume : Measure ℝ)}
    (hdw : HasDerivWithinAt w w' (Set.Ici 0) s) :
    HasDerivWithinAt (fun r : ℝ ↦ ⟪lpInftyMulL2 (χ r) (w r), w r⟫_ℝ)
      (⟪lpInftyMulL2 χ' (w s), w s⟫_ℝ + 2 * ⟪lpInftyMulL2 (χ s) w', w s⟫_ℝ) (Set.Ici 0) s := by
  have hd1 : HasDerivWithinAt (fun r : ℝ ↦ lpInftyMulL2 (χ r))
      (lpInftyMulL2 χ') (Set.Ici 0) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using
      lpInftyMulL2.hasFDerivAt.comp_hasDerivWithinAt s hχ
  refine ((hd1.clm_apply hdw).inner ℝ hdw).congr_deriv ?_
  have hsym : ⟪lpInftyMulL2 (χ s) (w s), w'⟫_ℝ = ⟪lpInftyMulL2 (χ s) w', w s⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (χ s) (w s), lpInftyMulL2_ae (χ s) w'] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  rw [inner_add_left, hsym]; ring

private lemma coneEnergy_hasDerivWithinAt {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁)
    {sgn x₀ T δ : ℝ} (hsgn : sgn * sgn = 1) (hδ : 0 < δ) (t : ℝ≥0) :
    HasDerivWithinAt (coneEnergy V hV u₂ v₁ sgn x₀ T δ)
      (∫ x : ℝ, (-(1 / 2 : ℝ) * (sgn * coneCutSpaceDeriv sgn x₀ T δ (t : ℝ) x) *
          ((h1ValueL (v₁ t) x + sgn * h2DerivL (u₂ t) x) ^ 2 + V x * (h2ValueL (u₂ t) x) ^ 2) -
        coneCutVal sgn x₀ T δ (t : ℝ) x * a x * (h1ValueL (v₁ t) x) ^ 2))
      (Set.Ici 0) (t : ℝ) := by
  rw [isClassicalDampedWaveOrbit_iff] at hcl
  have hχ : HasDerivWithinAt (coneCutLpTop sgn x₀ T δ)
      (coneCutTimeDerivLpTop sgn x₀ T δ hδ (t : ℝ)) (Set.Ici 0) (t : ℝ) :=
    (hasDerivAt_coneCutLpTop sgn x₀ T δ hδ (t : ℝ)).hasDerivWithinAt
  have hu_deriv : HasDerivWithinAt (fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal)) (v₁ t)
      (Set.Ici 0) (t : ℝ) := hcl.2.2.2.1 t
  have hux_deriv : HasDerivWithinAt (fun s : ℝ ↦ h2DerivL (u₂ s.toNNReal)) (h1DerivL (v₁ t))
      (Set.Ici 0) (t : ℝ) := by
    have hd : HasDerivWithinAt (h1DerivL ∘ fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal))
        (h1DerivL (v₁ t)) (Set.Ici 0) (t : ℝ) := by
      simpa only [ContinuousLinearMap.fderiv] using
        h1DerivL.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hu_deriv
    exact hd.congr (fun s _ ↦ h2DerivL_apply (u₂ s.toNNReal))
      (h2DerivL_apply (u₂ (t : ℝ).toNNReal))
  have hsq_deriv : HasDerivWithinAt
      (fun s : ℝ ↦ lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal)))
      (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (v₁ t))) (Set.Ici 0) (t : ℝ) := by
    let L := (lpInftyMulL2 (sqrtPotentialLpTop V hV)).comp h1ValueL
    have hd : HasDerivWithinAt (L ∘ fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal)) (L (v₁ t))
        (Set.Ici 0) (t : ℝ) := by
      simpa only [ContinuousLinearMap.fderiv] using
        L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hu_deriv
    exact hd.congr
      (fun s _ ↦ congrArg (lpInftyMulL2 (sqrtPotentialLpTop V hV)) (h2ValueL_apply (u₂ s.toNNReal)))
      (congrArg (lpInftyMulL2 (sqrtPotentialLpTop V hV)) (h2ValueL_apply (u₂ (t : ℝ).toNNReal)))
  have hv_deriv : HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (v₁ s.toNNReal))
      (h2SecondDerivL (u₂ t) - lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)) -
        lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t))) (Set.Ici 0) (t : ℝ) := hcl.2.2.2.2 t
  have hsum := (((inner_lpInftyMulL2_hasDerivWithinAt hχ hv_deriv).add
    (inner_lpInftyMulL2_hasDerivWithinAt hχ hux_deriv)).add
    (inner_lpInftyMulL2_hasDerivWithinAt hχ hsq_deriv)).const_mul (1 / 2 : ℝ)
  have hpot : ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ (t : ℝ))
      (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (v₁ t))),
      lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ t))⟫_ℝ =
      ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ (t : ℝ))
        (lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t))), h1ValueL (v₁ t)⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutLpTop sgn x₀ T δ (t : ℝ))
        (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (v₁ t))),
      lpInftyMulL2_ae (sqrtPotentialLpTop V hV) (h1ValueL (v₁ t)),
      lpInftyMulL2_ae (sqrtPotentialLpTop V hV) (h2ValueL (u₂ t)),
      lpInftyMulL2_ae (coneCutLpTop sgn x₀ T δ (t : ℝ))
        (lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t))),
      lpInftyMulL2_ae (potentialLpTop V hV) (h2ValueL (u₂ t)),
      sqrtPotentialLpTop_ae V hV, potentialLpTop_ae V hV] with x h1 h2 h3 h4 h5 hsqV hVx
    simp only [RCLike.inner_apply, conj_trivial, h1, h2, h3, h4, h5, hsqV, hVx]
    have hsq : Real.sqrt (V x) * Real.sqrt (V x) = V x := Real.mul_self_sqrt (hV.nonneg x)
    calc (Real.sqrt (V x) * h2ValueL (u₂ t) x) *
          (coneCutLpTop sgn x₀ T δ (t : ℝ) x * (Real.sqrt (V x) * h1ValueL (v₁ t) x))
        = (Real.sqrt (V x) * Real.sqrt (V x)) * h2ValueL (u₂ t) x *
            (coneCutLpTop sgn x₀ T δ (t : ℝ) x * h1ValueL (v₁ t) x) := by ring
      _ = h1ValueL (v₁ t) x * (coneCutLpTop sgn x₀ T δ (t : ℝ) x *
            (V x * h2ValueL (u₂ t) x)) := by rw [hsq]; ring
  have hibp := coneCut_ibp_h2 sgn x₀ T δ hδ (t : ℝ) (u₂ t) (v₁ t)
  refine hsum.congr_deriv ?_
  simp only [Real.toNNReal_coe]
  rw [hpot, map_sub, map_sub, inner_sub_left, inner_sub_left]
  linarith [hibp, coneEnergy_deriv_eq_integral (x₀ := x₀) (T := T) hV ha hsgn hδ t (u₂ t) (v₁ t)]

private lemma coneEnergy_antitoneOn {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁)
    {sgn x₀ T δ : ℝ} (hsgn : sgn * sgn = 1) (hδ : 0 < δ) :
    AntitoneOn (coneEnergy V hV u₂ v₁ sgn x₀ T δ) (Set.Ici 0) := by
  have hcl' := isClassicalDampedWaveOrbit_iff.mp hcl
  have hcont : ContinuousOn (coneEnergy V hV u₂ v₁ sgn x₀ T δ) (Set.Ici 0) := by
    have hχ' : Continuous (coneCutLpTop sgn x₀ T δ) :=
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_coneCutLpTop sgn x₀ T δ hδ s).continuousAt
    have hv : Continuous (fun s : ℝ ↦ h1ValueL (v₁ s.toNNReal)) :=
      h1ValueL.continuous.comp (hcl'.2.1.comp continuous_real_toNNReal)
    have hux : Continuous (fun s : ℝ ↦ h2DerivL (u₂ s.toNNReal)) :=
      (h1DerivL.continuous.comp (hcl'.1.comp continuous_real_toNNReal)).congr fun s ↦
        (h2DerivL_apply (u₂ s.toNNReal)).symm
    have hsq : Continuous (fun s : ℝ ↦
        lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal))) :=
      ((lpInftyMulL2 (sqrtPotentialLpTop V hV)).continuous.comp
        (h1ValueL.continuous.comp (hcl'.1.comp continuous_real_toNNReal))).congr fun s ↦
          congrArg (lpInftyMulL2 (sqrtPotentialLpTop V hV))
            (h2ValueL_apply (u₂ s.toNNReal)).symm
    have hm1 : Continuous (fun s : ℝ ↦
        ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s) (h1ValueL (v₁ s.toNNReal)),
          h1ValueL (v₁ s.toNNReal)⟫_ℝ) :=
      Continuous.inner (𝕜 := ℝ)
        (lpInftyMulL2.isBoundedBilinearMap.continuous.comp (hχ'.prodMk hv)) hv
    have hm2 : Continuous (fun s : ℝ ↦
        ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s) (h2DerivL (u₂ s.toNNReal)),
          h2DerivL (u₂ s.toNNReal)⟫_ℝ) :=
      Continuous.inner (𝕜 := ℝ)
        (lpInftyMulL2.isBoundedBilinearMap.continuous.comp (hχ'.prodMk hux)) hux
    have hm3 : Continuous (fun s : ℝ ↦
        ⟪lpInftyMulL2 (coneCutLpTop sgn x₀ T δ s)
            (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal))),
          lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal))⟫_ℝ) :=
      Continuous.inner (𝕜 := ℝ)
        (lpInftyMulL2.isBoundedBilinearMap.continuous.comp (hχ'.prodMk hsq)) hsq
    exact (continuous_const.mul ((hm1.add hm2).add hm3)).continuousOn
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ fun s hs ↦ ?_
  · intro s hs
    rw [interior_Ici] at hs
    have hd := (coneEnergy_hasDerivWithinAt (x₀ := x₀) (T := T) hV ha hcl hsgn hδ s.toNNReal).mono
      Ioi_subset_Ici_self
    rw [Real.coe_toNNReal s hs.le] at hd
    exact (hd.hasDerivAt (Ioi_mem_nhds hs)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hs
    have hd := (coneEnergy_hasDerivWithinAt (x₀ := x₀) (T := T) hV ha hcl hsgn hδ s.toNNReal).mono
      Ioi_subset_Ici_self
    rw [Real.coe_toNNReal s hs.le] at hd
    rw [(hd.hasDerivAt (Ioi_mem_nhds hs)).deriv]
    refine integral_nonpos fun x ↦ ?_
    change _ ≤ (0 : ℝ)
    have hp : 0 ≤ sgn * coneCutSpaceDeriv sgn x₀ T δ s x := by
      dsimp [coneCutSpaceDeriv]
      have h1 : sgn * (sgn / δ * deriv Real.smoothTransition ((sgn * (x - x₀) + T - s) / δ)) =
          (sgn * sgn / δ) * deriv Real.smoothTransition ((sgn * (x - x₀) + T - s) / δ) := by ring
      rw [h1, hsgn]
      exact mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
    have hV_nn := hV.nonneg x
    have ha_nn := ha.nonneg x
    have hχ_nn := coneCutVal_nonneg sgn x₀ T δ s x
    have hsq1 := sq_nonneg (h1ValueL (v₁ s.toNNReal) x + sgn * h2DerivL (u₂ s.toNNReal) x)
    have hsq2 := sq_nonneg (h2ValueL (u₂ s.toNNReal) x)
    have hsq3 := sq_nonneg (h1ValueL (v₁ s.toNNReal) x)
    nlinarith [mul_nonneg hp (add_nonneg hsq1 (mul_nonneg hV_nn hsq2)),
      mul_nonneg (mul_nonneg hχ_nn ha_nn) hsq3]

private lemma classicalOrbit_cone_ae_eq_zero {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁)
    {R₀ : ℝ} (_hR₀ : 0 ≤ R₀)
    (hinit : ∀ᵐ x ∂(volume : Measure ℝ), R₀ < |x| →
      h2ValueL (u₂ 0) x = 0 ∧ h2DerivL (u₂ 0) x = 0 ∧ h1ValueL (v₁ 0) x = 0)
    (T : ℝ≥0) {sgn x₀ : ℝ} (hsgn : sgn * sgn = 1) (hx₀ : R₀ + (T : ℝ) < sgn * x₀) :
    ∀ᵐ x ∂(volume : Measure ℝ), sgn * (x - x₀) ≥ (sgn * x₀ - R₀ - (T : ℝ)) / 2 →
      h2ValueL (u₂ T) x = 0 := by
  set δ : ℝ := (sgn * x₀ - R₀ - (T : ℝ)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h0 : coneEnergy V hV u₂ v₁ sgn x₀ (T : ℝ) δ 0 = 0 := by
    dsimp [coneEnergy]
    rw [Real.toNNReal_zero, L2.inner_def, L2.inner_def, L2.inner_def]
    have hi1 : (∫ x : ℝ, inner ℝ (lpInftyMulL2 (coneCutLpTop sgn x₀ (T : ℝ) δ 0)
        (h1ValueL (v₁ 0)) x) (h1ValueL (v₁ 0) x)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hinit, lpInftyMulL2_ae (coneCutLpTop sgn x₀ (T : ℝ) δ 0) (h1ValueL (v₁ 0)),
        BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
          (coneCutBCF sgn x₀ (T : ℝ) δ 0)] with x hix h1 h2
      rw [RCLike.inner_apply, conj_trivial, Pi.zero_apply, h1]
      change h1ValueL (v₁ 0) x * ((BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ
        (coneCutBCF sgn x₀ (T : ℝ) δ 0)) x * h1ValueL (v₁ 0) x) = 0
      rw [h2]
      dsimp [coneCutBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rcases lt_or_ge R₀ |x| with hx | hx
      · rw [(hix hx).2.2]; ring
      · have hle0 : (sgn * (x - x₀) + (T : ℝ) - 0) / δ ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg ?_ hδ.le
          have habs := abs_le.mp hx
          have hsgn_le : sgn * x ≤ |x| := by
            rcases mul_self_eq_one_iff.mp hsgn with rfl | rfl
            · simpa using le_abs_self x
            · simpa using neg_le_abs x
          dsimp [δ] at hδ; linarith
        have hval0 : coneCutVal sgn x₀ (T : ℝ) δ 0 x = 0 :=
          Real.smoothTransition.zero_of_nonpos hle0
        rw [hval0]; ring
    have hi2 : (∫ x : ℝ, inner ℝ (lpInftyMulL2 (coneCutLpTop sgn x₀ (T : ℝ) δ 0)
        (h2DerivL (u₂ 0)) x) (h2DerivL (u₂ 0) x)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hinit, lpInftyMulL2_ae (coneCutLpTop sgn x₀ (T : ℝ) δ 0) (h2DerivL (u₂ 0)),
        BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
          (coneCutBCF sgn x₀ (T : ℝ) δ 0)] with x hix h1 h2
      rw [RCLike.inner_apply, conj_trivial, Pi.zero_apply, h1]
      change h2DerivL (u₂ 0) x * ((BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ
        (coneCutBCF sgn x₀ (T : ℝ) δ 0)) x * h2DerivL (u₂ 0) x) = 0
      rw [h2]
      dsimp [coneCutBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rcases lt_or_ge R₀ |x| with hx | hx
      · rw [(hix hx).2.1]; ring
      · have hle0 : (sgn * (x - x₀) + (T : ℝ) - 0) / δ ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg ?_ hδ.le
          have hsgn_le : sgn * x ≤ |x| := by
            rcases mul_self_eq_one_iff.mp hsgn with rfl | rfl
            · simpa using le_abs_self x
            · simpa using neg_le_abs x
          dsimp [δ] at hδ; linarith
        have hval0 : coneCutVal sgn x₀ (T : ℝ) δ 0 x = 0 :=
          Real.smoothTransition.zero_of_nonpos hle0
        rw [hval0]; ring
    have hi3 : (∫ x : ℝ, inner ℝ (lpInftyMulL2 (coneCutLpTop sgn x₀ (T : ℝ) δ 0)
        (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ 0))) x)
        (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ 0)) x)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hinit,
        lpInftyMulL2_ae (coneCutLpTop sgn x₀ (T : ℝ) δ 0)
          (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ 0))),
        lpInftyMulL2_ae (sqrtPotentialLpTop V hV) (h2ValueL (u₂ 0)),
        BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
          (coneCutBCF sgn x₀ (T : ℝ) δ 0)] with x hix h1 h2 h3
      rw [RCLike.inner_apply, conj_trivial, Pi.zero_apply, h1, h2]
      change (sqrtPotentialLpTop V hV x * h2ValueL (u₂ 0) x) *
        ((BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ
          (coneCutBCF sgn x₀ (T : ℝ) δ 0)) x *
          (sqrtPotentialLpTop V hV x * h2ValueL (u₂ 0) x)) = 0
      rw [h3]
      dsimp [coneCutBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rcases lt_or_ge R₀ |x| with hx | hx
      · rw [(hix hx).1]; ring
      · have hle0 : (sgn * (x - x₀) + (T : ℝ) - 0) / δ ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg ?_ hδ.le
          have hsgn_le : sgn * x ≤ |x| := by
            rcases mul_self_eq_one_iff.mp hsgn with rfl | rfl
            · simpa using le_abs_self x
            · simpa using neg_le_abs x
          dsimp [δ] at hδ; linarith
        have hval0 : coneCutVal sgn x₀ (T : ℝ) δ 0 x = 0 :=
          Real.smoothTransition.zero_of_nonpos hle0
        rw [hval0]; ring
    rw [hi1, hi2, hi3]; ring
  have hle := coneEnergy_antitoneOn (x₀ := x₀) (T := (T : ℝ)) hV ha hcl hsgn hδ
    (le_refl (0 : ℝ)) T.2 T.2
  rw [h0] at hle
  have heqt : Real.toNNReal (T : ℝ) = T := by ext; exact Real.coe_toNNReal (T : ℝ) T.2
  dsimp [coneEnergy] at hle
  rw [heqt, L2.inner_def, L2.inner_def, L2.inner_def] at hle
  have hnn1 : 0 ≤ ∫ x : ℝ, inner ℝ (lpInftyMulL2 (coneCutLpTop sgn x₀ (T : ℝ) δ (T : ℝ))
      (h1ValueL (v₁ T)) x) (h1ValueL (v₁ T) x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutLpTop sgn x₀ (T : ℝ) δ (T : ℝ)) (h1ValueL (v₁ T)),
      coneCutLpTop_ae sgn x₀ (T : ℝ) δ (T : ℝ)] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, Pi.zero_apply, h1, h2]
    exact (mul_nonneg (sq_nonneg (h1ValueL (v₁ T) x))
      (coneCutVal_nonneg sgn x₀ (T : ℝ) δ (T : ℝ) x)).trans_eq (by ring)
  have hnn2 : 0 ≤ ∫ x : ℝ, inner ℝ (lpInftyMulL2 (coneCutLpTop sgn x₀ (T : ℝ) δ (T : ℝ))
      (h2DerivL (u₂ T)) x) (h2DerivL (u₂ T) x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutLpTop sgn x₀ (T : ℝ) δ (T : ℝ)) (h2DerivL (u₂ T)),
      coneCutLpTop_ae sgn x₀ (T : ℝ) δ (T : ℝ)] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, Pi.zero_apply, h1, h2]
    exact (mul_nonneg (sq_nonneg (h2DerivL (u₂ T) x))
      (coneCutVal_nonneg sgn x₀ (T : ℝ) δ (T : ℝ) x)).trans_eq (by ring)
  have hint3_eq : (∫ x : ℝ, inner ℝ (lpInftyMulL2 (coneCutLpTop sgn x₀ (T : ℝ) δ (T : ℝ))
      (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ T))) x)
      (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ T)) x)) =
      ∫ x : ℝ, coneCutVal sgn x₀ (T : ℝ) δ (T : ℝ) x * V x * (h2ValueL (u₂ T) x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (coneCutLpTop sgn x₀ (T : ℝ) δ (T : ℝ))
        (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ T))),
      lpInftyMulL2_ae (sqrtPotentialLpTop V hV) (h2ValueL (u₂ T)),
      coneCutLpTop_ae sgn x₀ (T : ℝ) δ (T : ℝ),
      sqrtPotentialLpTop_ae V hV] with x h1 h2 h3 hsqV
    rw [RCLike.inner_apply, conj_trivial, h1, h2, h3, hsqV]
    have hsq : Real.sqrt (V x) * Real.sqrt (V x) = V x := Real.mul_self_sqrt (hV.nonneg x)
    calc (Real.sqrt (V x) * h2ValueL (u₂ T) x) *
          (coneCutVal sgn x₀ (T : ℝ) δ (T : ℝ) x * (Real.sqrt (V x) * h2ValueL (u₂ T) x))
        = coneCutVal sgn x₀ (T : ℝ) δ (T : ℝ) x * (Real.sqrt (V x) * Real.sqrt (V x)) *
            (h2ValueL (u₂ T) x) ^ 2 := by ring
      _ = coneCutVal sgn x₀ (T : ℝ) δ (T : ℝ) x * V x * (h2ValueL (u₂ T) x) ^ 2 := by rw [hsq]
  have hint3_int : Integrable
      (fun x : ℝ ↦ coneCutVal sgn x₀ (T : ℝ) δ (T : ℝ) x * V x * (h2ValueL (u₂ T) x) ^ 2)
      (volume : Measure ℝ) := by
    refine (integrable_potential_mul_sq hV (h2ValueL (u₂ T))).mono'
      (((contDiff_coneCutVal sgn x₀ (T : ℝ) δ (T : ℝ)).continuous.mul
        hV.continuous).aestronglyMeasurable.mul
        ((Lp.memLp (h2ValueL (u₂ T))).integrable_sq.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (coneCutVal_nonneg _ _ _ _ _ x), abs_of_nonneg (hV.nonneg x),
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (hV.nonneg x)
        ((le_abs_self _).trans (abs_coneCutVal_le_one _ _ _ _ _ x))) (sq_nonneg _)
  have hint3_zero :
      (∫ x : ℝ, coneCutVal sgn x₀ (T : ℝ) δ (T : ℝ) x * V x * (h2ValueL (u₂ T) x) ^ 2) = 0 := by
    have hnn3 : 0 ≤ ∫ x : ℝ,
        coneCutVal sgn x₀ (T : ℝ) δ (T : ℝ) x * V x * (h2ValueL (u₂ T) x) ^ 2 :=
      integral_nonneg fun x ↦
        mul_nonneg (mul_nonneg (coneCutVal_nonneg _ _ _ _ _ x) (hV.nonneg x)) (sq_nonneg _)
    linarith
  have hae_zero := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ mul_nonneg (mul_nonneg (coneCutVal_nonneg _ _ _ _ _ x) (hV.nonneg x)) (sq_nonneg _))
    hint3_int).mp hint3_zero
  filter_upwards [hae_zero] with x hx hge
  have hge1 : 1 ≤ (sgn * (x - x₀) + (T : ℝ) - (T : ℝ)) / δ := by
    rw [add_sub_cancel_right, one_le_div hδ]
    have hxcomm : x₀ * sgn = sgn * x₀ := mul_comm _ _
    dsimp [δ] at hge ⊢; linarith
  have hχ1 : coneCutVal sgn x₀ (T : ℝ) δ (T : ℝ) x = 1 :=
    Real.smoothTransition.one_of_one_le hge1
  rw [Pi.zero_apply, hχ1, one_mul, mul_eq_zero, sq_eq_zero_iff] at hx
  exact hx.resolve_left (hV.pos x).ne'

/-- Finite speed of propagation for weak solutions `(1.1)` with initial support in `[-R, R]`
`(1.2)`: the continuous displacement representative `h1ToBCFL (u t)` vanishes identically outside
`[-(R + t), R + t]` for all `t ≥ 0`. -/
theorem IsWeakDampedWaveSol.eq_zero_of_lt_abs {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ R : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (hsupp : HasInitialSupportInBall R u₀ u₁)
    (t : ℝ≥0) {x : ℝ} (hx : R + (t : ℝ) < |x|) :
    h1ToBCFL (u t) x = 0 := by
  have hu_eq : u = dampedWaveSol V a hV ha u₀ u₁ := hu.eq_dampedWaveSol hV ha
  rcases lt_or_ge R 0 with hRneg | hRnn
  · rcases hasInitialSupportInBall_iff.mp hsupp with ⟨hsupp1, hsupp2⟩
    have hu₀0 : u₀ = 0 := h1ToBCFL_injective <| by
      ext y; rw [map_zero]; exact hsupp1 y (lt_of_lt_of_le hRneg (abs_nonneg y))
    have hu₁0 : u₁ = 0 := Lp.ext <| by
      filter_upwards [hsupp2, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y hy hz
      rw [hz]; exact hy (lt_of_lt_of_le hRneg (abs_nonneg y))
    have hut0 : u t = 0 := by
      rw [hu_eq, dampedWaveSol_def, hu₀0, hu₁0]
      have hz0 : (WithLp.toLp 2 ((0 : W1p (volume : Measure ℝ) ⊤ 2),
          (0 : Lp ℝ 2 (volume : Measure ℝ))) : WavePhaseSpace) = 0 := rfl
      rw [hz0, map_zero]; rfl
    rw [hut0, map_zero]; rfl
  · have hR₀ : max R 0 = R := max_eq_left hRnn
    have hae_n : ∀ n : ℕ, ∀ᵐ y ∂(volume : Measure ℝ),
        R + 1 / ((n : ℝ) + 1) + (t : ℝ) < |y| →
        h1ValueL ((dampedWaveSemigroup V a hV ha t
          (WithLp.toLp 2 (approxInitH1 u₀ n, approxInitL2 u₁ n))).fst) y = 0 := by
      intro n
      obtain ⟨u₂, v₁, hcl, horb, hinit⟩ :=
        exists_classicalOrbit_approx_of_hasInitialSupportInBall hV ha hsupp n
      rw [hR₀] at hinit
      rw [horb t, WithLp.toLp_fst, ← h2ValueL_apply]
      set Rₙ : ℝ := R + 1 / ((n : ℝ) + 1)
      have hRₙ : 0 ≤ Rₙ := by positivity
      have hright : ∀ m : ℕ, ∀ᵐ y ∂(volume : Measure ℝ),
          Rₙ + (t : ℝ) + 1 / ((m : ℝ) + 1) < y → h2ValueL (u₂ t) y = 0 := by
        intro m
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        let x₀ : ℝ := Rₙ + (t : ℝ) + 1 / (2 * ((m : ℝ) + 1))
        have hx₀ : Rₙ + (t : ℝ) < 1 * x₀ := by
          dsimp [x₀]; linarith [show 0 < 1 / (2 * ((m : ℝ) + 1)) by positivity]
        filter_upwards [classicalOrbit_cone_ae_eq_zero hV ha hcl hRₙ hinit t
          (sgn := 1) (x₀ := x₀) (mul_one 1) hx₀] with y hy hgt
        refine hy ?_
        dsimp [x₀] at hgt ⊢
        have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
          field_simp [hm_pos.ne']; ring
        linarith
      have hleft : ∀ m : ℕ, ∀ᵐ y ∂(volume : Measure ℝ),
          y < -(Rₙ + (t : ℝ) + 1 / ((m : ℝ) + 1)) → h2ValueL (u₂ t) y = 0 := by
        intro m
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        let x₀ : ℝ := -(Rₙ + (t : ℝ) + 1 / (2 * ((m : ℝ) + 1)))
        have hx₀ : Rₙ + (t : ℝ) < (-1) * x₀ := by
          dsimp [x₀]; linarith [show 0 < 1 / (2 * ((m : ℝ) + 1)) by positivity]
        filter_upwards [classicalOrbit_cone_ae_eq_zero hV ha hcl hRₙ hinit t
          (sgn := -1) (x₀ := x₀) (by norm_num) hx₀] with y hy hlt
        refine hy ?_
        dsimp [x₀] at hlt ⊢
        have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
          field_simp [hm_pos.ne']; ring
        linarith
      filter_upwards [ae_all_iff.mpr hright, ae_all_iff.mpr hleft] with y hyr hyl hyabs
      rcases lt_abs.mp hyabs with hgt | hlt
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt); exact hyr m (by linarith)
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : 0 < -(Rₙ + (t : ℝ)) - y)
        exact hyl m (by linarith)
    have hae_lim : ∀ᵐ y ∂(volume : Measure ℝ), R + (t : ℝ) < |y| → h1ValueL (u t) y = 0 := by
      let F : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n ↦
        h1ValueL ((dampedWaveSemigroup V a hV ha t
          (WithLp.toLp 2 (approxInitH1 u₀ n, approxInitL2 u₁ n))).fst)
      have hF_tendsto : Tendsto F atTop (𝓝 (h1ValueL (u t))) := by
        have hcont : Continuous (fun z : WavePhaseSpace ↦
            h1ValueL ((dampedWaveSemigroup V a hV ha t z).fst)) :=
          h1ValueL.continuous.comp ((WithLp.fstL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2)
            (Lp ℝ 2 (volume : Measure ℝ))).continuous.comp
            (dampedWaveSemigroup V a hV ha t).continuous)
        have hlim := (hcont.tendsto (WithLp.toLp 2 (u₀, u₁))).comp (tendsto_approxInit u₀ u₁)
        simpa only [Function.comp_def, hu_eq, dampedWaveSol_def] using hlim
      have heLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F (h1ValueL (u t))).mp hF_tendsto
      have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) heLp
      obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas.exists_seq_tendsto_ae
      filter_upwards [ae_all_iff.mpr hae_n, hφ_ae] with y hyn hyφ hyabs
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hyabs)
      have hzero_k : ∀ k ≥ N, F (φ k) y = 0 := fun k hk ↦ by
        refine hyn (φ k) ?_
        have hle1 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
          exact Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
        linarith
      have hlim0 : Tendsto (fun k : ℕ ↦ F (φ k) y) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ (hzero_k k hk).symm⟩)
      exact tendsto_nhds_unique hyφ hlim0
    have hopen : IsOpen {y : ℝ | R + (t : ℝ) < |y|} := isOpen_lt continuous_const continuous_abs
    exact (ae_h1ValueL_eq_zero_on_open_iff hopen (u t)).mp hae_lim x hx

/-- Almost-everywhere vanishing of `h1ValueL (u t)` outside `[-(R + t), R + t]`. -/
theorem IsWeakDampedWaveSol.ae_h1ValueL_eq_zero_of_lt_abs {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ R : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (hsupp : HasInitialSupportInBall R u₀ u₁)
    (t : ℝ≥0) :
    ∀ᵐ x ∂(volume : Measure ℝ), R + (t : ℝ) < |x| → h1ValueL (u t) x = 0 := by
  filter_upwards [h1ToBCFL_ae_eq (u t)] with x hx hgt
  rw [← hx]
  exact hu.eq_zero_of_lt_abs hV ha hsupp t hgt

/-- Almost-everywhere vanishing of the spatial weak derivative `h1DerivL (u t)` outside
`[-(R + t), R + t]`. -/
theorem IsWeakDampedWaveSol.ae_h1DerivL_eq_zero_of_lt_abs {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ R : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (hsupp : HasInitialSupportInBall R u₀ u₁)
    (t : ℝ≥0) :
    ∀ᵐ x ∂(volume : Measure ℝ), R + (t : ℝ) < |x| → h1DerivL (u t) x = 0 :=
  ae_h1DerivL_eq_zero_of_forall_h1ToBCFL_eq_zero fun _ hx ↦ hu.eq_zero_of_lt_abs hV ha hsupp t hx

/-- Almost-everywhere vanishing of the time derivative `waveTimeDeriv u t` outside
`[-(R + t), R + t]`. -/
theorem IsWeakDampedWaveSol.ae_waveTimeDeriv_eq_zero_of_lt_abs {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ R : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (hsupp : HasInitialSupportInBall R u₀ u₁)
    (t : ℝ≥0) :
    ∀ᵐ x ∂(volume : Measure ℝ), R + (t : ℝ) < |x| → waveTimeDeriv u t x = 0 := by
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hu.hasDerivWithinAt_waveTimeDeriv t)
  let G : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun k ↦
    ((1 : ℝ) / ((k : ℝ) + 1))⁻¹ •
      (h1ValueL (u ((t : ℝ) + (1 : ℝ) / ((k : ℝ) + 1)).toNNReal) - h1ValueL (u t))
  have hslope : Tendsto G atTop (𝓝 (waveTimeDeriv u t)) := by
    have hlim_t : Tendsto (fun k : ℕ ↦ (t : ℝ) + (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp := hd.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun k : ℕ ↦ (t : ℝ) + (1 : ℝ) / ((k : ℝ) + 1)) hlim_t
      (Eventually.of_forall fun k ↦ ⟨by
        rw [Set.mem_Ici]; positivity, by
        rw [Set.mem_singleton_iff]; intro heq
        have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
        linarith⟩))
    simpa only [G, Function.comp_def, slope_def_module, Real.toNNReal_coe,
      add_sub_cancel_left] using hcomp
  have heLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' G (waveTimeDeriv u t)).mp hslope
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) heLp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hae_step : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure ℝ),
      R + (t : ℝ) + (1 : ℝ) / ((φ k : ℝ) + 1) < |x| →
      (((1 : ℝ) / ((φ k : ℝ) + 1))⁻¹ •
        (h1ValueL (u ((t : ℝ) + (1 : ℝ) / ((φ k : ℝ) + 1)).toNNReal) - h1ValueL (u t))) x = 0 := by
    intro k
    set tk : ℝ≥0 := ((t : ℝ) + (1 : ℝ) / ((φ k : ℝ) + 1)).toNNReal
    have htk : (tk : ℝ) = (t : ℝ) + (1 : ℝ) / ((φ k : ℝ) + 1) :=
      Real.coe_toNNReal _ (by positivity)
    filter_upwards [Lp.coeFn_smul (((1 : ℝ) / ((φ k : ℝ) + 1))⁻¹)
        (h1ValueL (u tk) - h1ValueL (u t)),
      Lp.coeFn_sub (h1ValueL (u tk)) (h1ValueL (u t)),
      hu.ae_h1ValueL_eq_zero_of_lt_abs hV ha hsupp tk,
      hu.ae_h1ValueL_eq_zero_of_lt_abs hV ha hsupp t] with x hsmul hsub h1 h2 hx
    rw [htk] at h1
    rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, h1 (by linarith),
      h2 (by linarith [show 0 < (1 : ℝ) / ((φ k : ℝ) + 1) by positivity]), sub_self, smul_zero]
  filter_upwards [ae_all_iff.mpr hae_step, hφ_ae] with x hxk hxφ hxgt
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hxgt)
  have hzero_k : ∀ k ≥ N,
      (((1 : ℝ) / ((φ k : ℝ) + 1))⁻¹ •
        (h1ValueL (u ((t : ℝ) + (1 : ℝ) / ((φ k : ℝ) + 1)).toNNReal) - h1ValueL (u t))) x = 0 :=
    fun k hk ↦ hxk k (by
      have hle1 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr; exact Nat.cast_le.mpr (hk.trans (hφ_mono.id_le k))
      linarith)
  have hlim0 : Tendsto (fun k : ℕ ↦
      (((1 : ℝ) / ((φ k : ℝ) + 1))⁻¹ •
        (h1ValueL (u ((t : ℝ) + (1 : ℝ) / ((φ k : ℝ) + 1)).toNNReal) - h1ValueL (u t))) x)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ (hzero_k k hk).symm⟩)
  exact tendsto_nhds_unique hxφ hlim0

end Papers.arxiv_2305_12666

end
