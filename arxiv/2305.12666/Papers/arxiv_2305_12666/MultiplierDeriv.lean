module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li, Ryo Ikehata, "Fast energy decay
   for wave equation with a monotone potential and an effective damping", arXiv:2305.12666,
   https://arxiv.org/abs/2305.12666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li and Ryo Ikehata,
"Fast energy decay for wave equation with a monotone potential and an effective damping",
arXiv:2305.12666 (v1), https://arxiv.org/abs/2305.12666.
Original paper copyright (c) 2023 Xiaoyan Li and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2305_12666/README.md.
-/

public import Papers.arxiv_2305_12666.MultiplierIdentity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated Multiplier Identity `(2.1)` Along Classical Orbits

The integrated multiplier identity `(2.1)` along compactly supported classical
`H²(ℝ) × H¹(ℝ)` orbits, together with `L²(ℝ)` bilinear weighted-integral continuity estimates.

## Main declarations

* `Papers.arxiv_2305_12666.classicalOrbit_multiplierG_hasDerivWithinAt`: exact integrated
  multiplier identity `(2.1)` for compactly supported classical orbits.
* `Papers.arxiv_2305_12666.tendsto_integral_weight_mul_L2`: continuity of bounded measurable
  bilinear pairings on `L²(ℝ)`.

## Source correspondence

* `main.tex` (`arXiv:2305.12666v1`, Section 2):
  - Integrated multiplier identity `(2.1)`:
    `classicalOrbit_multiplierG_hasDerivWithinAt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_12666

open TauCeti

/-! ### 1. Classical orbit time derivative and inner-product integral helpers -/

/-- Time derivative of `t ↦ h2ToH1L (u₂ t)` along a classical orbit equals `h1ValueL (v₁ t)`. -/
theorem waveTimeDeriv_h2ToH1L_of_classical {V a : ℝ → ℝ}
    {hV : IsMonotonePotential V} {α a₁ : ℝ} {ha : IsEffectiveDamping a α a₁}
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁) (t : ℝ≥0) :
    waveTimeDeriv (fun τ ↦ h2ToH1L (u₂ τ)) t = h1ValueL (v₁ t) := by
  have hu := (isClassicalDampedWaveOrbit_iff.mp hcl).2.2.2.1 t
  have hd : HasDerivWithinAt (h1ValueL ∘ fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal))
      (h1ValueL (v₁ t)) (Set.Ici 0) (t : ℝ) := by
    simpa only [ContinuousLinearMap.fderiv] using
      h1ValueL.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hu
  rw [waveTimeDeriv_def]
  exact hd.derivWithin (uniqueDiffOn_Ici 0 (t : ℝ) t.2)

private lemma inner_L2_eq_integral (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, g⟫_ℝ = ∫ x : ℝ, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_L2_self_eq_integral (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, f⟫_ℝ = ∫ x : ℝ, (f x) ^ 2 := by
  rw [inner_L2_eq_integral]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private lemma inner_lpInftyMulL2_damping_eq {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪lpInftyMulL2 (dampingLpTop a ha) f, g⟫_ℝ = ∫ x : ℝ, a x * f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpInftyMulL2_ae (dampingLpTop a ha) f, dampingLpTop_ae a ha] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring

private lemma inner_lpInftyMulL2_potential_eq {V : ℝ → ℝ}
    (hV : IsMonotonePotential V) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪lpInftyMulL2 (potentialLpTop V hV) f, g⟫_ℝ = ∫ x : ℝ, V x * f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpInftyMulL2_ae (potentialLpTop V hV) f, potentialLpTop_ae V hV] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring

private lemma inner_lpInftyMulL2_sqrtPotential_self_eq {V : ℝ → ℝ}
    (hV : IsMonotonePotential V) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪lpInftyMulL2 (sqrtPotentialLpTop V hV) f, lpInftyMulL2 (sqrtPotentialLpTop V hV) f⟫_ℝ =
      ∫ x : ℝ, V x * (f x) ^ 2 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpInftyMulL2_ae (sqrtPotentialLpTop V hV) f,
    sqrtPotentialLpTop_ae V hV] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, h1, h2]
  have hsq : Real.sqrt (V x) * Real.sqrt (V x) = V x := Real.mul_self_sqrt (hV.nonneg x)
  calc (Real.sqrt (V x) * f x) * (Real.sqrt (V x) * f x)
      = (Real.sqrt (V x) * Real.sqrt (V x)) * (f x) ^ 2 := by ring
    _ = V x * (f x) ^ 2 := by rw [hsq]

private lemma inner_lpInftyMulL2_cutoffXPhi_eq (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪lpInftyMulL2 cutoffXPhiLpTop f, g⟫_ℝ = ∫ x : ℝ, cutoffXPhi x * f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpInftyMulL2_ae cutoffXPhiLpTop f, cutoffXPhiLpTop_ae] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring

private lemma inner_pair_hasDerivWithinAt {s : ℝ}
    {w₁ w₂ : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {w₁' w₂' : Lp ℝ 2 (volume : Measure ℝ)}
    (hd₁ : HasDerivWithinAt w₁ w₁' (Set.Ici 0) s)
    (hd₂ : HasDerivWithinAt w₂ w₂' (Set.Ici 0) s) :
    HasDerivWithinAt (fun r : ℝ ↦ ⟪w₁ r, w₂ r⟫_ℝ)
      (⟪w₁', w₂ s⟫_ℝ + ⟪w₁ s, w₂'⟫_ℝ) (Set.Ici 0) s :=
  (hd₁.inner ℝ hd₂).congr_deriv (add_comm _ _)

private lemma inner_self_pair_hasDerivWithinAt {s : ℝ}
    {w : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {w' : Lp ℝ 2 (volume : Measure ℝ)}
    (hd : HasDerivWithinAt w w' (Set.Ici 0) s) :
    HasDerivWithinAt (fun r : ℝ ↦ ⟪w r, w r⟫_ℝ) (2 * ⟪w', w s⟫_ℝ) (Set.Ici 0) s :=
  (hd.inner ℝ hd).congr_deriv (by rw [real_inner_comm (w s) w']; ring)

private lemma inner_lpInfty_const_self_hasDerivWithinAt {s : ℝ}
    (m : Lp ℝ ⊤ (volume : Measure ℝ))
    {w : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {w' : Lp ℝ 2 (volume : Measure ℝ)}
    (hd : HasDerivWithinAt w w' (Set.Ici 0) s) :
    HasDerivWithinAt (fun r : ℝ ↦ ⟪lpInftyMulL2 m (w r), w r⟫_ℝ)
      (2 * ⟪lpInftyMulL2 m w', w s⟫_ℝ) (Set.Ici 0) s := by
  have hd1 : HasDerivWithinAt (fun r : ℝ ↦ lpInftyMulL2 m (w r)) (lpInftyMulL2 m w')
      (Set.Ici 0) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using
      (lpInftyMulL2 m).hasFDerivAt.comp_hasDerivWithinAt s hd
  refine (hd1.inner ℝ hd).congr_deriv ?_
  have hsym : ⟪lpInftyMulL2 m (w s), w'⟫_ℝ = ⟪lpInftyMulL2 m w', w s⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae m (w s), lpInftyMulL2_ae m w'] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial, h1, h2]; ring
  rw [hsym]; ring

private lemma inner_lpInfty_const_pair_hasDerivWithinAt {s : ℝ}
    (m : Lp ℝ ⊤ (volume : Measure ℝ))
    {w₁ w₂ : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {w₁' w₂' : Lp ℝ 2 (volume : Measure ℝ)}
    (hd₁ : HasDerivWithinAt w₁ w₁' (Set.Ici 0) s)
    (hd₂ : HasDerivWithinAt w₂ w₂' (Set.Ici 0) s) :
    HasDerivWithinAt (fun r : ℝ ↦ ⟪lpInftyMulL2 m (w₁ r), w₂ r⟫_ℝ)
      (⟪lpInftyMulL2 m w₁', w₂ s⟫_ℝ + ⟪lpInftyMulL2 m (w₁ s), w₂'⟫_ℝ) (Set.Ici 0) s := by
  have hd1 : HasDerivWithinAt (fun r : ℝ ↦ lpInftyMulL2 m (w₁ r)) (lpInftyMulL2 m w₁')
      (Set.Ici 0) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using
      (lpInftyMulL2 m).hasFDerivAt.comp_hasDerivWithinAt s hd₁
  exact (hd1.inner ℝ hd₂).congr_deriv (add_comm _ _)

/-! ### 2. Integrated multiplier identity `(2.1)` for classical orbits -/

private lemma gTerm1_deriv_alg (f0 df i1 i2 i3 i_u2v i_puv i_dvv rE rD : ℝ)
    (hsum : i1 + i2 + i3 = rE) (hdamp : i_dvv = rD) :
    df * (i1 + i2 + i3) +
      f0 * (2 * (i_u2v - i_puv - i_dvv) + 2 * -i_u2v + 2 * i_puv) =
    df * rE - 2 * f0 * rD := by
  rw [hsum, hdamp]
  ring

private lemma gTerm1_hasDerivWithinAt {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁) (ε₁ θ : ℝ) (t : ℝ≥0) :
    HasDerivWithinAt
      (fun s : ℝ ↦ thetaF ε₁ θ s *
        (⟪h1ValueL (v₁ s.toNNReal), h1ValueL (v₁ s.toNNReal)⟫_ℝ +
         ⟪h2DerivL (u₂ s.toNNReal), h2DerivL (u₂ s.toNNReal)⟫_ℝ +
         ⟪lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal)),
           lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal))⟫_ℝ))
      (deriv (thetaF ε₁ θ) (t : ℝ) *
          (∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 +
            V x * (h2ValueL (u₂ t) x) ^ 2) -
        2 * thetaF ε₁ θ (t : ℝ) * (∫ x : ℝ, a x * (h1ValueL (v₁ t) x) ^ 2))
      (Set.Ici 0) (t : ℝ) := by
  rw [isClassicalDampedWaveOrbit_iff] at hcl
  have hu_deriv : HasDerivWithinAt (fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal)) (v₁ t)
      (Set.Ici 0) (t : ℝ) := hcl.2.2.2.1 t
  have hux_deriv : HasDerivWithinAt (fun s : ℝ ↦ h2DerivL (u₂ s.toNNReal)) (h1DerivL (v₁ t))
      (Set.Ici 0) (t : ℝ) := by
    have hd : HasDerivWithinAt (h1DerivL ∘ fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal))
        (h1DerivL (v₁ t)) (Set.Ici 0) (t : ℝ) := by
      simpa only [ContinuousLinearMap.fderiv] using
        h1DerivL.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hu_deriv
    exact hd.congr (fun s _ ↦ h2DerivL_apply _) (h2DerivL_apply _)
  have hsq_deriv : HasDerivWithinAt
      (fun s : ℝ ↦ lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal)))
      (lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (v₁ t))) (Set.Ici 0) (t : ℝ) := by
    let L := (lpInftyMulL2 (sqrtPotentialLpTop V hV)).comp h1ValueL
    have hd : HasDerivWithinAt (L ∘ fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal)) (L (v₁ t))
        (Set.Ici 0) (t : ℝ) := by
      simpa only [ContinuousLinearMap.fderiv] using
        L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hu_deriv
    exact hd.congr (fun s _ ↦ congrArg _ (h2ValueL_apply _)) (congrArg _ (h2ValueL_apply _))
  have hv_deriv : HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (v₁ s.toNNReal))
      (h2SecondDerivL (u₂ t) - lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)) -
        lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t))) (Set.Ici 0) (t : ℝ) := hcl.2.2.2.2 t
  have hf := (hasDerivAt_thetaF ε₁ θ t.coe_nonneg).hasDerivWithinAt (s := Set.Ici 0)
  have htot := hf.mul (((inner_self_pair_hasDerivWithinAt hv_deriv).add
    (inner_self_pair_hasDerivWithinAt hux_deriv)).add
    (inner_self_pair_hasDerivWithinAt hsq_deriv))
  refine htot.congr_deriv ?_
  dsimp only [Pi.add_apply]
  rw [Real.toNNReal_coe, ← deriv_thetaF ε₁ θ t.coe_nonneg]
  have hibp : ⟪h1DerivL (v₁ t), h2DerivL (u₂ t)⟫_ℝ =
      -⟪h2SecondDerivL (u₂ t), h1ValueL (v₁ t)⟫_ℝ := by
    rw [real_inner_comm (h2DerivL (u₂ t)) (h1DerivL (v₁ t)),
      inner_h2SecondDerivL_eq_neg_inner, neg_neg]
  have hpot : ⟪lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (v₁ t)),
      lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ t))⟫_ℝ =
      ⟪lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)), h1ValueL (v₁ t)⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (sqrtPotentialLpTop V hV) (h1ValueL (v₁ t)),
      lpInftyMulL2_ae (sqrtPotentialLpTop V hV) (h2ValueL (u₂ t)),
      lpInftyMulL2_ae (potentialLpTop V hV) (h2ValueL (u₂ t)),
      sqrtPotentialLpTop_ae V hV, potentialLpTop_ae V hV] with x h1 h2 h3 hsqV hVx
    rw [RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial, h1, h2, h3, hsqV, hVx]
    have hsq : Real.sqrt (V x) * Real.sqrt (V x) = V x := Real.mul_self_sqrt (hV.nonneg x)
    calc (Real.sqrt (V x) * h2ValueL (u₂ t) x) * (Real.sqrt (V x) * h1ValueL (v₁ t) x)
        = (Real.sqrt (V x) * Real.sqrt (V x)) * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x := by ring
      _ = h1ValueL (v₁ t) x * (V x * h2ValueL (u₂ t) x) := by rw [hsq]; ring
  have hi1 : ⟪h1ValueL (v₁ t), h1ValueL (v₁ t)⟫_ℝ = ∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2 := by
    rw [inner_L2_eq_integral]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hi2 : ⟪h2DerivL (u₂ t), h2DerivL (u₂ t)⟫_ℝ = ∫ x : ℝ, (h2DerivL (u₂ t) x) ^ 2 := by
    rw [inner_L2_eq_integral]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hi3 := inner_lpInftyMulL2_sqrtPotential_self_eq hV (h2ValueL (u₂ t))
  have hidamp : ⟪lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t)), h1ValueL (v₁ t)⟫_ℝ =
      ∫ x : ℝ, a x * (h1ValueL (v₁ t) x) ^ 2 := by
    rw [inner_lpInftyMulL2_damping_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hsum_int : ⟪h1ValueL (v₁ t), h1ValueL (v₁ t)⟫_ℝ + ⟪h2DerivL (u₂ t), h2DerivL (u₂ t)⟫_ℝ +
      ⟪lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ t)),
        lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ t))⟫_ℝ =
      ∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 +
        V x * (h2ValueL (u₂ t) x) ^ 2 := by
    rw [hi1, hi2, hi3]
    have h1 := (Lp.memLp (h1ValueL (v₁ t))).integrable_sq
    have h2 := (Lp.memLp (h2DerivL (u₂ t))).integrable_sq
    have h3 := integrable_potential_mul_sq hV (h2ValueL (u₂ t))
    have h12 : (∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2) + (∫ x : ℝ, (h2DerivL (u₂ t) x) ^ 2) =
        ∫ x : ℝ, ((h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2) := (integral_add h1 h2).symm
    exact (congrArg (· + ∫ x : ℝ, V x * (h2ValueL (u₂ t) x) ^ 2) h12).trans
      (integral_add (h1.add h2) h3).symm
  rw [hibp, hpot, inner_sub_left, inner_sub_left]
  exact gTerm1_deriv_alg (thetaF ε₁ θ (t : ℝ)) (deriv (thetaF ε₁ θ) (t : ℝ)) _ _ _ _ _ _ _ _
    hsum_int hidamp

private lemma gTerm2_hasDerivWithinAt {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁) (ε₂ θ : ℝ) (t : ℝ≥0) :
    HasDerivWithinAt
      (fun s : ℝ ↦ 2 * thetaG ε₂ θ s * ⟪h2ValueL (u₂ s.toNNReal), h1ValueL (v₁ s.toNNReal)⟫_ℝ)
      (2 * deriv (thetaG ε₂ θ) (t : ℝ) * (∫ x : ℝ, h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) +
        2 * thetaG ε₂ θ (t : ℝ) *
          (∫ x : ℝ, ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
            V x * (h2ValueL (u₂ t) x) ^ 2 - a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)))
      (Set.Ici 0) (t : ℝ) := by
  rw [isClassicalDampedWaveOrbit_iff] at hcl
  have hu_deriv : HasDerivWithinAt (fun s : ℝ ↦ h2ValueL (u₂ s.toNNReal)) (h1ValueL (v₁ t))
      (Set.Ici 0) (t : ℝ) := by
    have hd : HasDerivWithinAt (h1ValueL ∘ fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal))
        (h1ValueL (v₁ t)) (Set.Ici 0) (t : ℝ) := by
      simpa only [ContinuousLinearMap.fderiv] using
        h1ValueL.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (hcl.2.2.2.1 t)
    exact hd.congr (fun s _ ↦ h2ValueL_apply _) (h2ValueL_apply _)
  have hv_deriv : HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (v₁ s.toNNReal))
      (h2SecondDerivL (u₂ t) - lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)) -
        lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t))) (Set.Ici 0) (t : ℝ) := hcl.2.2.2.2 t
  have hg := ((hasDerivAt_thetaG ε₂ θ t.coe_nonneg).hasDerivWithinAt (s := Set.Ici 0)).const_mul 2
  have htot := hg.mul (inner_pair_hasDerivWithinAt hu_deriv hv_deriv)
  refine htot.congr_deriv ?_
  rw [Real.toNNReal_coe, ← deriv_thetaG ε₂ θ t.coe_nonneg,
    real_inner_comm
      (h2SecondDerivL (u₂ t) - lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)) -
        lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t)))
      (h2ValueL (u₂ t)),
    inner_sub_left, inner_sub_left, inner_h2SecondDerivL_self]
  have h1 : ⟪h2ValueL (u₂ t), h1ValueL (v₁ t)⟫_ℝ =
      ∫ x : ℝ, h2ValueL (u₂ t) x * h1ValueL (v₁ t) x := inner_L2_eq_integral _ _
  have h2 : ⟪h1ValueL (v₁ t), h1ValueL (v₁ t)⟫_ℝ = ∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2 := by
    rw [inner_L2_eq_integral]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h3 : ‖h2DerivL (u₂ t)‖ ^ 2 = ∫ x : ℝ, (h2DerivL (u₂ t) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_L2_eq_integral]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h4 : ⟪lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)), h2ValueL (u₂ t)⟫_ℝ =
      ∫ x : ℝ, V x * (h2ValueL (u₂ t) x) ^ 2 := by
    rw [inner_lpInftyMulL2_potential_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h5 : ⟪lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t)), h2ValueL (u₂ t)⟫_ℝ =
      ∫ x : ℝ, a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x := by
    rw [inner_lpInftyMulL2_damping_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hint1 := (Lp.memLp (h1ValueL (v₁ t))).integrable_sq
  have hint2 := (Lp.memLp (h2DerivL (u₂ t))).integrable_sq
  have hint3 := integrable_potential_mul_sq hV (h2ValueL (u₂ t))
  have hint4 : Integrable (fun x : ℝ ↦ a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) volume := by
    obtain ⟨a₂, ha₂, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
    refine (((Lp.memLp (h2ValueL (u₂ t))).integrable_mul
      (Lp.memLp (h1ValueL (v₁ t)))).norm.const_mul a₂).mono'
      (((ha.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
        (Lp.aestronglyMeasurable _))) (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.mul_apply]
    rw [mul_assoc, abs_mul, abs_of_nonneg (ha.nonneg x)]
    have ha_le : a x ≤ a₂ := (hbd x).2.trans (div_le_self ha₂.le
      (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))
    exact mul_le_mul_of_nonneg_right ha_le (abs_nonneg _)
  have h12 : Integrable (fun x : ℝ ↦ (h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2) volume :=
    hint1.sub hint2
  have h123 : Integrable (fun x : ℝ ↦ (h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
      V x * (h2ValueL (u₂ t) x) ^ 2) volume :=
    h12.sub hint3
  have hcomb : (∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2) - (∫ x : ℝ, (h2DerivL (u₂ t) x) ^ 2) -
      (∫ x : ℝ, V x * (h2ValueL (u₂ t) x) ^ 2) -
      (∫ x : ℝ, a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) =
      ∫ x : ℝ, ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
        V x * (h2ValueL (u₂ t) x) ^ 2 - a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) := by
    rw [← integral_sub hint1 hint2, ← integral_sub h12 hint3, ← integral_sub h123 hint4]
  rw [h1, h2, h3, h4, h5, ← hcomb]
  ring

private lemma gTerm3_hasDerivWithinAt {V a : ℝ → ℝ}
    {hV : IsMonotonePotential V} {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁) (ε₂ θ : ℝ) (t : ℝ≥0) :
    HasDerivWithinAt
      (fun s : ℝ ↦
        thetaG ε₂ θ s *
            ⟪lpInftyMulL2 (dampingLpTop a ha) (h2ValueL (u₂ s.toNNReal)),
              h2ValueL (u₂ s.toNNReal)⟫_ℝ -
          deriv (thetaG ε₂ θ) s * ⟪h2ValueL (u₂ s.toNNReal), h2ValueL (u₂ s.toNNReal)⟫_ℝ)
      (deriv (thetaG ε₂ θ) (t : ℝ) * (∫ x : ℝ, a x * (h2ValueL (u₂ t) x) ^ 2) -
        deriv (deriv (thetaG ε₂ θ)) (t : ℝ) * (∫ x : ℝ, (h2ValueL (u₂ t) x) ^ 2) +
        2 * thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ, a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) -
        2 * deriv (thetaG ε₂ θ) (t : ℝ) * (∫ x : ℝ, h2ValueL (u₂ t) x * h1ValueL (v₁ t) x))
      (Set.Ici 0) (t : ℝ) := by
  rw [isClassicalDampedWaveOrbit_iff] at hcl
  have hu_deriv : HasDerivWithinAt (fun s : ℝ ↦ h2ValueL (u₂ s.toNNReal)) (h1ValueL (v₁ t))
      (Set.Ici 0) (t : ℝ) := by
    have hd : HasDerivWithinAt (h1ValueL ∘ fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal))
        (h1ValueL (v₁ t)) (Set.Ici 0) (t : ℝ) := by
      simpa only [ContinuousLinearMap.fderiv] using
        h1ValueL.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (hcl.2.2.2.1 t)
    exact hd.congr (fun s _ ↦ h2ValueL_apply _) (h2ValueL_apply _)
  have hg := (hasDerivAt_thetaG ε₂ θ t.coe_nonneg).hasDerivWithinAt (s := Set.Ici 0)
  have hdg := (hasDerivAt_deriv_thetaG ε₂ θ t.coe_nonneg).hasDerivWithinAt (s := Set.Ici 0)
  have ht1 := hg.mul (inner_lpInfty_const_self_hasDerivWithinAt (dampingLpTop a ha) hu_deriv)
  have ht2 := hdg.mul (inner_self_pair_hasDerivWithinAt hu_deriv)
  refine (ht1.sub ht2).congr_deriv ?_
  rw [Real.toNNReal_coe, ← deriv_thetaG ε₂ θ t.coe_nonneg, ← deriv_deriv_thetaG ε₂ θ t.coe_nonneg]
  have h1 : ⟪lpInftyMulL2 (dampingLpTop a ha) (h2ValueL (u₂ t)), h2ValueL (u₂ t)⟫_ℝ =
      ∫ x : ℝ, a x * (h2ValueL (u₂ t) x) ^ 2 := by
    rw [inner_lpInftyMulL2_damping_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h2 : ⟪lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t)), h2ValueL (u₂ t)⟫_ℝ =
      ∫ x : ℝ, a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x := by
    rw [inner_lpInftyMulL2_damping_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h3 : ⟪h2ValueL (u₂ t), h2ValueL (u₂ t)⟫_ℝ = ∫ x : ℝ, (h2ValueL (u₂ t) x) ^ 2 := by
    rw [inner_L2_eq_integral]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h4 : ⟪h1ValueL (v₁ t), h2ValueL (u₂ t)⟫_ℝ =
      ∫ x : ℝ, h2ValueL (u₂ t) x * h1ValueL (v₁ t) x := by
    rw [inner_L2_eq_integral]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [h1, h2, h3, h4]
  ring

private lemma gTerm4_hasDerivWithinAt {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁)
    {L : ℝ} (hL : 0 ≤ L) (t : ℝ≥0)
    (hsupp : ∀ᵐ x ∂(volume : Measure ℝ), L < |x| → h2ValueL (u₂ t) x = 0)
    (ε₃ θ : ℝ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ 2 * thetaG ε₃ θ s *
        ⟪lpInftyMulL2 cutoffXPhiLpTop (h1ValueL (v₁ s.toNNReal)), h2DerivL (u₂ s.toNNReal)⟫_ℝ)
      (2 * deriv (thetaG ε₃ θ) (t : ℝ) *
          (∫ x : ℝ, cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) -
        thetaG ε₃ θ (t : ℝ) * (∫ x : ℝ, deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2) -
        thetaG ε₃ θ (t : ℝ) * (∫ x : ℝ, deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2) +
        thetaG ε₃ θ (t : ℝ) *
          (∫ x : ℝ, (deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
            (h2ValueL (u₂ t) x) ^ 2) -
        2 * thetaG ε₃ θ (t : ℝ) *
          (∫ x : ℝ, cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x))
      (Set.Ici 0) (t : ℝ) := by
  rw [isClassicalDampedWaveOrbit_iff] at hcl
  have hu_deriv : HasDerivWithinAt (fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal)) (v₁ t)
      (Set.Ici 0) (t : ℝ) := hcl.2.2.2.1 t
  have hux_deriv : HasDerivWithinAt (fun s : ℝ ↦ h2DerivL (u₂ s.toNNReal)) (h1DerivL (v₁ t))
      (Set.Ici 0) (t : ℝ) := by
    have hd : HasDerivWithinAt (h1DerivL ∘ fun s : ℝ ↦ h2ToH1L (u₂ s.toNNReal))
        (h1DerivL (v₁ t)) (Set.Ici 0) (t : ℝ) := by
      simpa only [ContinuousLinearMap.fderiv] using
        h1DerivL.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hu_deriv
    exact hd.congr (fun s _ ↦ h2DerivL_apply _) (h2DerivL_apply _)
  have hv_deriv : HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (v₁ s.toNNReal))
      (h2SecondDerivL (u₂ t) - lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)) -
        lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t))) (Set.Ici 0) (t : ℝ) := hcl.2.2.2.2 t
  have hg := ((hasDerivAt_thetaG ε₃ θ t.coe_nonneg).hasDerivWithinAt (s := Set.Ici 0)).const_mul 2
  have htot := hg.mul (inner_lpInfty_const_pair_hasDerivWithinAt cutoffXPhiLpTop hv_deriv hux_deriv)
  refine htot.congr_deriv ?_
  rw [Real.toNNReal_coe, ← deriv_thetaG ε₃ θ t.coe_nonneg,
    map_sub, map_sub, inner_sub_left, inner_sub_left]
  have h1 := inner_lpInftyMulL2_cutoffXPhi_eq (h1ValueL (v₁ t)) (h2DerivL (u₂ t))
  have h2 : ⟪lpInftyMulL2 cutoffXPhiLpTop (h2SecondDerivL (u₂ t)), h2DerivL (u₂ t)⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ, deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2 := by
    rw [inner_lpInftyMulL2_cutoffXPhi_eq]
    exact integral_cutoffXPhi_mul_h2DerivL_mul_h2SecondDerivL (u₂ t)
  have h3 : ⟪lpInftyMulL2 cutoffXPhiLpTop (lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t))),
      h2DerivL (u₂ t)⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ, (deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
        (h2ValueL (u₂ t) x) ^ 2 := by
    rw [inner_lpInftyMulL2_cutoffXPhi_eq]
    have heq : (∫ x : ℝ, cutoffXPhi x *
        lpInftyMulL2 (potentialLpTop V hV) (h2ValueL (u₂ t)) x * h2DerivL (u₂ t) x) =
        ∫ x : ℝ, cutoffXPhi x * V x * h2ValueL (u₂ t) x * h2DerivL (u₂ t) x := by
      refine integral_congr_ae ?_
      filter_upwards [lpInftyMulL2_ae (potentialLpTop V hV) (h2ValueL (u₂ t)),
        potentialLpTop_ae V hV] with x ha1 ha2
      rw [ha1, ha2]; ring
    rw [heq]
    exact integral_cutoffXPhi_mul_potential_mul_h2ValueL_mul_h2DerivL hV hL hsupp
  have h4 : ⟪lpInftyMulL2 cutoffXPhiLpTop (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (v₁ t))),
      h2DerivL (u₂ t)⟫_ℝ =
      ∫ x : ℝ, cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x := by
    rw [inner_lpInftyMulL2_cutoffXPhi_eq]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (dampingLpTop a ha) (h1ValueL (v₁ t)),
      dampingLpTop_ae a ha] with x ha1 ha2
    rw [ha1, ha2]; ring
  have h5 : ⟪lpInftyMulL2 cutoffXPhiLpTop (h1ValueL (v₁ t)), h1DerivL (v₁ t)⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ, deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2 := by
    rw [inner_lpInftyMulL2_cutoffXPhi_eq]
    have heq : (∫ x : ℝ, cutoffXPhi x * h1ValueL (v₁ t) x * h1DerivL (v₁ t) x) =
        ∫ x : ℝ, cutoffXPhi x * h1DerivL (v₁ t) x * h1ValueL (v₁ t) x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [heq]
    exact integral_cutoffXPhi_mul_h1ValueL_mul_h1DerivL_self (v₁ t)
  rw [h1, h2, h3, h4, h5]
  ring

private lemma integral_four_multiplier_terms (cF cG cdG cH : ℝ) (V a f0 f1 f2 : ℝ → ℝ)
    (hm0 : MemLp f0 2 volume) (hm1 : MemLp f1 2 volume) (hm2 : MemLp f2 2 volume)
    (hintV : Integrable (fun x : ℝ ↦ V x * (f0 x) ^ 2) volume)
    (hinta : Integrable (fun x : ℝ ↦ a x * (f0 x) ^ 2) volume) :
    (∫ x : ℝ, (cF * ((f1 x) ^ 2 + (f2 x) ^ 2 + V x * (f0 x) ^ 2) +
      2 * cG * f0 x * f1 x +
      (cG * a x - cdG) * (f0 x) ^ 2 +
      2 * (cH * cutoffXPhi x) * f1 x * f2 x)) =
    cF * ((∫ x : ℝ, (f1 x) ^ 2) + (∫ x : ℝ, (f2 x) ^ 2) + (∫ x : ℝ, V x * (f0 x) ^ 2)) +
    2 * cG * (∫ x : ℝ, f0 x * f1 x) +
    (cG * (∫ x : ℝ, a x * (f0 x) ^ 2) - cdG * (∫ x : ℝ, (f0 x) ^ 2)) +
    2 * cH * (∫ x : ℝ, cutoffXPhi x * f1 x * f2 x) := by
  have hint_a : Integrable (fun x : ℝ ↦ cF * ((f1 x) ^ 2 + (f2 x) ^ 2 + V x * (f0 x) ^ 2)) volume :=
    ((hm1.integrable_sq.add hm2.integrable_sq).add hintV).const_mul cF
  have hint_b : Integrable (fun x : ℝ ↦ 2 * cG * f0 x * f1 x) volume :=
    ((hm0.integrable_mul hm1).const_mul (2 * cG)).congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
  have hint_c : Integrable (fun x : ℝ ↦ (cG * a x - cdG) * (f0 x) ^ 2) volume := by
    refine ((hinta.const_mul cG).sub (hm0.integrable_sq.const_mul cdG)).congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hint_d : Integrable (fun x : ℝ ↦ 2 * (cH * cutoffXPhi x) * f1 x * f2 x) volume := by
    have hsub : (fun x : ℝ ↦ 2 * (cH * cutoffXPhi x) * f1 x * f2 x) =
        fun x ↦ (2 * cH) * (cutoffXPhi x * f1 x * f2 x) := by ext x; ring
    rw [hsub]
    refine ((hm1.integrable_mul hm2).norm.const_mul |2 * cH|).mono'
      (continuous_const.aestronglyMeasurable.mul
        ((continuous_cutoffXPhi.aestronglyMeasurable.mul hm1.aestronglyMeasurable).mul
          hm2.aestronglyMeasurable)) (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.mul_apply]
    rw [abs_mul (2 * cH), mul_assoc (cutoffXPhi x), abs_mul (cutoffXPhi x)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffXPhi_le_one x)) (abs_nonneg _)
  have hi_a1 : (∫ x : ℝ, cF * ((f1 x) ^ 2 + (f2 x) ^ 2 + V x * (f0 x) ^ 2)) =
      cF * ((∫ x : ℝ, (f1 x) ^ 2) + (∫ x : ℝ, (f2 x) ^ 2) + (∫ x : ℝ, V x * (f0 x) ^ 2)) :=
    (integral_const_mul (μ := volume) cF _).trans (congrArg (cF * ·)
      ((integral_add (hm1.integrable_sq.add hm2.integrable_sq) hintV).trans
        (congrArg₂ (· + ·) (integral_add hm1.integrable_sq hm2.integrable_sq) rfl)))
  have hi_b1 : (∫ x : ℝ, 2 * cG * f0 x * f1 x) = 2 * cG * (∫ x : ℝ, f0 x * f1 x) := by
    have heq : (fun x : ℝ ↦ 2 * cG * f0 x * f1 x) = fun x ↦ (2 * cG) * (f0 x * f1 x) := by
      ext x; ring
    rw [heq, integral_const_mul (μ := volume)]
  have hi_c1 : (∫ x : ℝ, (cG * a x - cdG) * (f0 x) ^ 2) =
      cG * (∫ x : ℝ, a x * (f0 x) ^ 2) - cdG * (∫ x : ℝ, (f0 x) ^ 2) := by
    have heq : (fun x : ℝ ↦ (cG * a x - cdG) * (f0 x) ^ 2) =
        fun x ↦ cG * (a x * (f0 x) ^ 2) - cdG * (f0 x) ^ 2 := by ext x; ring
    rw [heq, integral_sub (hinta.const_mul cG) (hm0.integrable_sq.const_mul cdG),
      integral_const_mul (μ := volume), integral_const_mul (μ := volume)]
  have hi_d1 : (∫ x : ℝ, 2 * (cH * cutoffXPhi x) * f1 x * f2 x) =
      2 * cH * (∫ x : ℝ, cutoffXPhi x * f1 x * f2 x) := by
    have heq : (fun x : ℝ ↦ 2 * (cH * cutoffXPhi x) * f1 x * f2 x) =
        fun x ↦ (2 * cH) * (cutoffXPhi x * f1 x * f2 x) := by ext x; ring
    rw [heq, integral_const_mul (μ := volume)]
  exact ((integral_add ((hint_a.add hint_b).add hint_c) hint_d).trans
    (congrArg₂ (· + ·) ((integral_add (hint_a.add hint_b) hint_c).trans
      (congrArg₂ (· + ·) (integral_add hint_a hint_b) rfl)) rfl)).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hi_a1 hi_b1) hi_c1) hi_d1)

private lemma multiplierG_classicalOrbit_eq_terms {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁) (ε₁ ε₂ ε₃ θ s : ℝ) (hs : 0 ≤ s) :
    multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ)
      (fun τ ↦ h2ToH1L (u₂ τ)) s.toNNReal =
    thetaF ε₁ θ s *
      (⟪h1ValueL (v₁ s.toNNReal), h1ValueL (v₁ s.toNNReal)⟫_ℝ +
       ⟪h2DerivL (u₂ s.toNNReal), h2DerivL (u₂ s.toNNReal)⟫_ℝ +
       ⟪lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal)),
         lpInftyMulL2 (sqrtPotentialLpTop V hV) (h2ValueL (u₂ s.toNNReal))⟫_ℝ) +
    2 * thetaG ε₂ θ s * ⟪h2ValueL (u₂ s.toNNReal), h1ValueL (v₁ s.toNNReal)⟫_ℝ +
    (thetaG ε₂ θ s *
        ⟪lpInftyMulL2 (dampingLpTop a ha) (h2ValueL (u₂ s.toNNReal)),
          h2ValueL (u₂ s.toNNReal)⟫_ℝ -
      deriv (thetaG ε₂ θ) s * ⟪h2ValueL (u₂ s.toNNReal), h2ValueL (u₂ s.toNNReal)⟫_ℝ) +
    2 * thetaG ε₃ θ s *
      ⟪lpInftyMulL2 cutoffXPhiLpTop (h1ValueL (v₁ s.toNNReal)), h2DerivL (u₂ s.toNNReal)⟫_ℝ := by
  generalize hτ : s.toNNReal = τ
  have hτ_coe : (τ : ℝ) = s := hτ ▸ Real.coe_toNNReal s hs
  rw [multiplierG_apply, waveTimeDeriv_h2ToH1L_of_classical hcl τ, hτ_coe]
  have h5 : ⟪lpInftyMulL2 (dampingLpTop a ha) (h2ValueL (u₂ τ)), h2ValueL (u₂ τ)⟫_ℝ =
      ∫ x : ℝ, a x * (h2ValueL (u₂ τ) x) ^ 2 := by
    rw [inner_lpInftyMulL2_damping_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have ht1 := congrArg (thetaF ε₁ θ s * ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (inner_L2_self_eq_integral (h1ValueL (v₁ τ)))
        (inner_L2_self_eq_integral (h2DerivL (u₂ τ))))
      (inner_lpInftyMulL2_sqrtPotential_self_eq hV (h2ValueL (u₂ τ))))
  have ht2 := congrArg (2 * thetaG ε₂ θ s * ·)
    (inner_L2_eq_integral (h2ValueL (u₂ τ)) (h1ValueL (v₁ τ)))
  have ht3 := congrArg₂ (· - ·)
    (congrArg (thetaG ε₂ θ s * ·) h5)
    (congrArg (deriv (thetaG ε₂ θ) s * ·) (inner_L2_self_eq_integral (h2ValueL (u₂ τ))))
  have ht4 := congrArg (2 * thetaG ε₃ θ s * ·)
    (inner_lpInftyMulL2_cutoffXPhi_eq (h1ValueL (v₁ τ)) (h2DerivL (u₂ τ)))
  have hrhs := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ht1 ht2) ht3) ht4
  have hpoint : (∫ x : ℝ, (thetaF ε₁ θ s * ((h1ValueL (v₁ τ) x) ^ 2 +
        (h1DerivL (h2ToH1L (u₂ τ)) x) ^ 2 + V x * (h1ValueL (h2ToH1L (u₂ τ)) x) ^ 2) +
      2 * thetaG ε₂ θ s * h1ValueL (h2ToH1L (u₂ τ)) x * h1ValueL (v₁ τ) x +
      (thetaG ε₂ θ s * a x - deriv (thetaG ε₂ θ) s) * (h1ValueL (h2ToH1L (u₂ τ)) x) ^ 2 +
      2 * thetaH ε₃ θ s x * h1ValueL (v₁ τ) x * h1DerivL (h2ToH1L (u₂ τ)) x)) =
      ∫ x : ℝ, (thetaF ε₁ θ s * ((h1ValueL (v₁ τ) x) ^ 2 +
        (h2DerivL (u₂ τ) x) ^ 2 + V x * (h2ValueL (u₂ τ) x) ^ 2) +
      2 * thetaG ε₂ θ s * h2ValueL (u₂ τ) x * h1ValueL (v₁ τ) x +
      (thetaG ε₂ θ s * a x - deriv (thetaG ε₂ θ) s) * (h2ValueL (u₂ τ) x) ^ 2 +
      2 * (thetaG ε₃ θ s * cutoffXPhi x) * h1ValueL (v₁ τ) x * h2DerivL (u₂ τ) x) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [h2ValueL_apply, h2DerivL_apply, thetaH_apply, ← thetaG_apply]
  exact hpoint.trans ((integral_four_multiplier_terms (thetaF ε₁ θ s) (thetaG ε₂ θ s)
    (deriv (thetaG ε₂ θ) s) (thetaG ε₃ θ s) V a (h2ValueL (u₂ τ)) (h1ValueL (v₁ τ))
    (h2DerivL (u₂ τ)) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    (integrable_potential_mul_sq hV (h2ValueL (u₂ τ)))
    (integrable_damping_mul_sq ha (h2ValueL (u₂ τ)))).trans hrhs.symm)

private lemma pointwise_deriv_multiplier_eq
    (f0 df g0 dg ddg g3 dg3 vx dvx ax cx dcx u ux v : ℝ) :
    df * (v ^ 2 + ux ^ 2 + vx * u ^ 2) +
      -2 * f0 * ax * v ^ 2 +
      2 * dg * (u * v) +
      2 * g0 * (v ^ 2 - ux ^ 2 - vx * u ^ 2 - ax * u * v) +
      (dg * (ax * u ^ 2) - ddg * u ^ 2 + 2 * g0 * (ax * u * v) - 2 * dg * (u * v)) +
      (2 * dg3 * (cx * v * ux) - g3 * (dcx * v ^ 2) - g3 * (dcx * ux ^ 2) +
        g3 * ((dcx * vx + cx * dvx) * u ^ 2) - 2 * g3 * (cx * ax * v * ux)) =
    -((2 * f0 * ax - df - 2 * g0 + g3 * dcx) * v ^ 2 +
      (2 * g0 - df + g3 * dcx) * ux ^ 2 +
      (2 * g0 * vx - df * vx - dg * ax + ddg - g3 * dcx * vx - (g3 * cx) * dvx) * u ^ 2 +
      2 * ((g3 * cx) * ax - dg3 * cx) * ux * v) := by
  ring

private lemma classicalOrbit_integrand_pointwise_eq
    (V a : ℝ → ℝ) (ε₁ ε₂ ε₃ θ t : ℝ) (ht0 : 0 ≤ t) (u0 ux v : ℝ → ℝ) :
    (∫ x : ℝ, (deriv (thetaF ε₁ θ) t * ((v x) ^ 2 + (ux x) ^ 2 + V x * (u0 x) ^ 2) +
      -2 * thetaF ε₁ θ t * a x * (v x) ^ 2 +
      2 * deriv (thetaG ε₂ θ) t * (u0 x * v x) +
      2 * thetaG ε₂ θ t * ((v x) ^ 2 - (ux x) ^ 2 - V x * (u0 x) ^ 2 - a x * u0 x * v x) +
      (deriv (thetaG ε₂ θ) t * (a x * (u0 x) ^ 2) -
        deriv (deriv (thetaG ε₂ θ)) t * (u0 x) ^ 2 +
        2 * thetaG ε₂ θ t * (a x * u0 x * v x) -
        2 * deriv (thetaG ε₂ θ) t * (u0 x * v x)) +
      (2 * deriv (thetaG ε₃ θ) t * (cutoffXPhi x * v x * ux x) -
        thetaG ε₃ θ t * (deriv cutoffXPhi x * (v x) ^ 2) -
        thetaG ε₃ θ t * (deriv cutoffXPhi x * (ux x) ^ 2) +
        thetaG ε₃ θ t * ((deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) * (u0 x) ^ 2) -
        2 * thetaG ε₃ θ t * (cutoffXPhi x * a x * v x * ux x)))) =
    ∫ x : ℝ, -(multiplierF1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) t x * (v x) ^ 2 +
      multiplierF2 (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) t x * (ux x) ^ 2 +
      multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) t x * (u0 x) ^ 2 +
      2 * multiplierF4 a (thetaH ε₃ θ) t x * ux x * v x) := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [multiplierF1_apply, multiplierF2_apply, multiplierF3_apply, multiplierF4_apply,
    deriv_thetaH_time ε₃ θ x ht0, deriv_thetaH_space ε₃ θ t x, thetaH_apply]
  have h1 := pointwise_deriv_multiplier_eq
    (thetaF ε₁ θ t) (deriv (thetaF ε₁ θ) t)
    (thetaG ε₂ θ t) (deriv (thetaG ε₂ θ) t) (deriv (deriv (thetaG ε₂ θ)) t)
    (thetaG ε₃ θ t) (deriv (thetaG ε₃ θ) t)
    (V x) (deriv V x) (a x) (cutoffXPhi x) (deriv cutoffXPhi x)
    (u0 x) (ux x) (v x)
  exact h1.trans (by rw [thetaG_apply ε₃ θ t, deriv_thetaG ε₃ θ ht0]; ring)

/-- Integrated multiplier identity `(2.1)` along any compactly supported classical
`H²(ℝ) × H¹(ℝ)` orbit `(u₂, v₁)` for the polynomial `θ`-multipliers `(thetaF, thetaG, thetaH)`. -/
theorem classicalOrbit_multiplierG_hasDerivWithinAt
    {V a : ℝ → ℝ} (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₂ : ℝ≥0 → Wkp (volume : Measure ℝ) ⊤ 2 2} {v₁ : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hcl : IsClassicalDampedWaveOrbit V a hV ha u₂ v₁)
    {L : ℝ} (hL : 0 ≤ L) (t : ℝ≥0)
    (hsupp : ∀ᵐ x ∂(volume : Measure ℝ), L < |x| → h2ValueL (u₂ t) x = 0)
    (ε₁ ε₂ ε₃ θ : ℝ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ)
        (fun τ ↦ h2ToH1L (u₂ τ)) s.toNNReal)
      (-(∫ x : ℝ,
          (multiplierF1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h1ValueL (v₁ t) x) ^ 2 +
            multiplierF2 (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h2DerivL (u₂ t) x) ^ 2 +
            multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x *
              (h2ValueL (u₂ t) x) ^ 2 +
            2 * multiplierF4 a (thetaH ε₃ θ) (t : ℝ) x *
              h2DerivL (u₂ t) x * h1ValueL (v₁ t) x)))
      (Set.Ici 0) (t : ℝ) := by
  have hsum := (((gTerm1_hasDerivWithinAt hV ha hcl ε₁ θ t).add
    (gTerm2_hasDerivWithinAt hV ha hcl ε₂ θ t)).add
    (gTerm3_hasDerivWithinAt ha hcl ε₂ θ t)).add
    (gTerm4_hasDerivWithinAt hV ha hcl hL t hsupp ε₃ θ)
  have hsum' : HasDerivWithinAt
      (fun s : ℝ ↦ multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ)
        (fun τ ↦ h2ToH1L (u₂ τ)) s.toNNReal)
      _ (Set.Ici 0) (t : ℝ) :=
    hsum.congr
      (fun s hs ↦ multiplierG_classicalOrbit_eq_terms hV ha hcl ε₁ ε₂ ε₃ θ s hs)
      (multiplierG_classicalOrbit_eq_terms hV ha hcl ε₁ ε₂ ε₃ θ (t : ℝ) t.coe_nonneg)
  refine hsum'.congr_deriv ?_
  have ht0 := t.coe_nonneg
  have hI1 : Integrable (fun x : ℝ ↦
      deriv (thetaF ε₁ θ) (t : ℝ) * ((h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 +
        V x * (h2ValueL (u₂ t) x) ^ 2)) volume :=
    (((Lp.memLp (h1ValueL (v₁ t))).integrable_sq.add
      (Lp.memLp (h2DerivL (u₂ t))).integrable_sq).add
      (integrable_potential_mul_sq hV (h2ValueL (u₂ t)))).const_mul _
  have hI2 : Integrable (fun x : ℝ ↦ -2 * thetaF ε₁ θ (t : ℝ) * a x * (h1ValueL (v₁ t) x) ^ 2)
      volume := by
    simpa only [mul_assoc] using
      (integrable_damping_mul_sq ha (h1ValueL (v₁ t))).const_mul (-2 * thetaF ε₁ θ (t : ℝ))
  have hI3 : Integrable (fun x : ℝ ↦ 2 * deriv (thetaG ε₂ θ) (t : ℝ) *
      (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) volume :=
    ((Lp.memLp (h2ValueL (u₂ t))).integrable_mul (Lp.memLp (h1ValueL (v₁ t)))).const_mul _
  have hI4 : Integrable (fun x : ℝ ↦ 2 * thetaG ε₂ θ (t : ℝ) *
      ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 - V x * (h2ValueL (u₂ t) x) ^ 2 -
        a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) volume := by
    have hdamp_prod : Integrable (fun x : ℝ ↦ a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)
        volume := by
      obtain ⟨a₂, ha₂, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
      refine (((Lp.memLp (h2ValueL (u₂ t))).integrable_mul
        (Lp.memLp (h1ValueL (v₁ t)))).norm.const_mul a₂).mono'
        ((ha.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
          (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (ha.nonneg x)]
      exact mul_le_mul_of_nonneg_right ((hbd x).2.trans (div_le_self ha₂.le
        (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))) (abs_nonneg _)
    exact ((((Lp.memLp (h1ValueL (v₁ t))).integrable_sq.sub
      (Lp.memLp (h2DerivL (u₂ t))).integrable_sq).sub
      (integrable_potential_mul_sq hV (h2ValueL (u₂ t)))).sub hdamp_prod).const_mul _
  have hI5 : Integrable (fun x : ℝ ↦
      deriv (thetaG ε₂ θ) (t : ℝ) * (a x * (h2ValueL (u₂ t) x) ^ 2) -
      deriv (deriv (thetaG ε₂ θ)) (t : ℝ) * (h2ValueL (u₂ t) x) ^ 2 +
      2 * thetaG ε₂ θ (t : ℝ) * (a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) -
      2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) volume := by
    have hdamp_prod : Integrable (fun x : ℝ ↦ a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)
        volume := by
      obtain ⟨a₂, ha₂, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
      refine (((Lp.memLp (h2ValueL (u₂ t))).integrable_mul
        (Lp.memLp (h1ValueL (v₁ t)))).norm.const_mul a₂).mono'
        ((ha.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
          (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (ha.nonneg x)]
      exact mul_le_mul_of_nonneg_right ((hbd x).2.trans (div_le_self ha₂.le
        (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))) (abs_nonneg _)
    exact ((((integrable_damping_mul_sq ha (h2ValueL (u₂ t))).const_mul _).sub
      ((Lp.memLp (h2ValueL (u₂ t))).integrable_sq.const_mul _)).add
      (hdamp_prod.const_mul _)).sub
      (((Lp.memLp (h2ValueL (u₂ t))).integrable_mul (Lp.memLp (h1ValueL (v₁ t)))).const_mul _)
  have hI6 : Integrable (fun x : ℝ ↦
      2 * deriv (thetaG ε₃ θ) (t : ℝ) * (cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) -
      thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2) -
      thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2) +
      thetaG ε₃ θ (t : ℝ) * ((deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
        (h2ValueL (u₂ t) x) ^ 2) -
      2 * thetaG ε₃ θ (t : ℝ) * (cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x))
      volume := by
    have h1 : Integrable (fun x : ℝ ↦ cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x)
        volume := by
      refine (((Lp.memLp (h1ValueL (v₁ t))).integrable_mul
        (Lp.memLp (h2DerivL (u₂ t)))).norm).mono'
        ((continuous_cutoffXPhi.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
          (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffXPhi_le_one x)
    have h2 : Integrable (fun x : ℝ ↦ deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2) volume := by
      refine ((Lp.memLp (h1ValueL (v₁ t))).integrable_sq).mono'
        (((Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ (deriv_cutoffXPhi_eq x).symm)).mul
          ((Lp.aestronglyMeasurable _).pow 2)) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (deriv_cutoffXPhi_nonneg x)]
      exact mul_le_of_le_one_left (sq_nonneg _) (deriv_cutoffXPhi_le_one x)
    have h3 : Integrable (fun x : ℝ ↦ deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2) volume := by
      refine ((Lp.memLp (h2DerivL (u₂ t))).integrable_sq).mono'
        (((Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ (deriv_cutoffXPhi_eq x).symm)).mul
          ((Lp.aestronglyMeasurable _).pow 2)) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (deriv_cutoffXPhi_nonneg x)]
      exact mul_le_of_le_one_left (sq_nonneg _) (deriv_cutoffXPhi_le_one x)
    have h4 : Integrable (fun x : ℝ ↦
        (deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
          (h2ValueL (u₂ t) x) ^ 2) volume := by
      obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn
        (hV.contDiff.continuous_deriv le_rfl).continuousOn
      refine ((integrable_potential_mul_sq hV (h2ValueL (u₂ t))).add
        ((Lp.memLp (h2ValueL (u₂ t))).integrable_sq.const_mul C₂)).mono'
        ((((Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ (deriv_cutoffXPhi_eq x).symm) |>.mul
          hV.continuous.aestronglyMeasurable).add
          (continuous_cutoffXPhi.aestronglyMeasurable.mul
            (hV.contDiff.continuous_deriv le_rfl).aestronglyMeasurable)).mul
          ((Lp.aestronglyMeasurable _).pow 2)) ?_
      filter_upwards [hsupp] with x hux
      simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_sq]
      rcases le_or_gt |x| L with hle | hgt
      · obtain ⟨hl, hu⟩ := abs_le.mp hle
        have hd_bd : |deriv V x| ≤ C₂ :=
          Real.norm_eq_abs (deriv V x) ▸ hC₂ x ⟨hl, hu⟩
        have htri : |deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x| ≤ V x + C₂ :=
          (abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul, abs_of_nonneg (deriv_cutoffXPhi_nonneg x), abs_of_nonneg (hV.nonneg x)]
                exact mul_le_of_le_one_left (hV.nonneg x) (deriv_cutoffXPhi_le_one x))
            (by rw [abs_mul]
                exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffXPhi_le_one x)).trans hd_bd))
        dsimp only [Pi.add_apply]
        exact (mul_le_mul_of_nonneg_right htri (sq_nonneg (h2ValueL (u₂ t) x))).trans_eq (by ring)
      · dsimp only [Pi.add_apply]
        rw [hux hgt, sq, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
    have h5 : Integrable (fun x : ℝ ↦ cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x)
        volume := by
      obtain ⟨a₂, ha₂, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
      refine (((Lp.memLp (h1ValueL (v₁ t))).integrable_mul
        (Lp.memLp (h2DerivL (u₂ t)))).norm.const_mul a₂).mono'
        (((continuous_cutoffXPhi.aestronglyMeasurable.mul ha.continuous.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Real.norm_eq_abs, Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (ha.nonneg x),
        mul_assoc (|cutoffXPhi x| * a x), abs_mul (h1ValueL (v₁ t) x)]
      have ha_le : a x ≤ a₂ := (hbd x).2.trans (div_le_self ha₂.le
        (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (ha.nonneg x) (abs_cutoffXPhi_le_one x)).trans ha_le)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact ((((h1.const_mul _).sub (h2.const_mul _)).sub (h3.const_mul _)).add
      (h4.const_mul _)).sub (h5.const_mul _)
  have h1s : deriv (thetaF ε₁ θ) (t : ℝ) *
      (∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 +
        V x * (h2ValueL (u₂ t) x) ^ 2) =
      ∫ x : ℝ, deriv (thetaF ε₁ θ) (t : ℝ) * ((h1ValueL (v₁ t) x) ^ 2 +
        (h2DerivL (u₂ t) x) ^ 2 + V x * (h2ValueL (u₂ t) x) ^ 2) :=
    (integral_const_mul _ _).symm
  have h2s : -(2 * thetaF ε₁ θ (t : ℝ) * (∫ x : ℝ, a x * (h1ValueL (v₁ t) x) ^ 2)) =
      ∫ x : ℝ, -2 * thetaF ε₁ θ (t : ℝ) * a x * (h1ValueL (v₁ t) x) ^ 2 := by
    rw [← neg_mul, ← neg_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have h3s : 2 * deriv (thetaG ε₂ θ) (t : ℝ) * (∫ x : ℝ, h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) =
      ∫ x : ℝ, 2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) :=
    (integral_const_mul _ _).symm
  have h4s : 2 * thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2 -
        (h2DerivL (u₂ t) x) ^ 2 - V x * (h2ValueL (u₂ t) x) ^ 2 -
        a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) =
      ∫ x : ℝ, 2 * thetaG ε₂ θ (t : ℝ) * ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
        V x * (h2ValueL (u₂ t) x) ^ 2 - a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) :=
    (integral_const_mul _ _).symm
  have h5s : deriv (thetaG ε₂ θ) (t : ℝ) * (∫ x : ℝ, a x * (h2ValueL (u₂ t) x) ^ 2) -
      deriv (deriv (thetaG ε₂ θ)) (t : ℝ) * (∫ x : ℝ, (h2ValueL (u₂ t) x) ^ 2) +
      2 * thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ, a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) -
      2 * deriv (thetaG ε₂ θ) (t : ℝ) * (∫ x : ℝ, h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) =
      ∫ x : ℝ, (deriv (thetaG ε₂ θ) (t : ℝ) * (a x * (h2ValueL (u₂ t) x) ^ 2) -
        deriv (deriv (thetaG ε₂ θ)) (t : ℝ) * (h2ValueL (u₂ t) x) ^ 2 +
        2 * thetaG ε₂ θ (t : ℝ) * (a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) -
        2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) := by
    have ha1 := (integrable_damping_mul_sq ha (h2ValueL (u₂ t))).const_mul
      (deriv (thetaG ε₂ θ) (t : ℝ))
    have ha2 := (Lp.memLp (h2ValueL (u₂ t))).integrable_sq.const_mul
      (deriv (deriv (thetaG ε₂ θ)) (t : ℝ))
    have ha3 : Integrable (fun x : ℝ ↦ 2 * thetaG ε₂ θ (t : ℝ) *
        (a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) volume := by
      obtain ⟨a₂, ha₂, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
      refine ((((Lp.memLp (h2ValueL (u₂ t))).integrable_mul
        (Lp.memLp (h1ValueL (v₁ t)))).norm.const_mul a₂).mono'
        ((ha.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
          (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)).const_mul _
      simp only [Real.norm_eq_abs, Pi.mul_apply]
      rw [mul_assoc, abs_mul, abs_of_nonneg (ha.nonneg x)]
      exact mul_le_mul_of_nonneg_right ((hbd x).2.trans (div_le_self ha₂.le
        (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))) (abs_nonneg _)
    have ha4 := ((Lp.memLp (h2ValueL (u₂ t))).integrable_mul
      (Lp.memLp (h1ValueL (v₁ t)))).const_mul (2 * deriv (thetaG ε₂ θ) (t : ℝ))
    have c1 := (integral_const_mul (μ := volume) (deriv (thetaG ε₂ θ) (t : ℝ))
      (fun x : ℝ ↦ a x * (h2ValueL (u₂ t) x) ^ 2)).symm
    have c2 := (integral_const_mul (μ := volume) (deriv (deriv (thetaG ε₂ θ)) (t : ℝ))
      (fun x : ℝ ↦ (h2ValueL (u₂ t) x) ^ 2)).symm
    have c3 := (integral_const_mul (μ := volume) (2 * thetaG ε₂ θ (t : ℝ))
      (fun x : ℝ ↦ a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)).symm
    have c4 := (integral_const_mul (μ := volume) (2 * deriv (thetaG ε₂ θ) (t : ℝ))
      (fun x : ℝ ↦ h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)).symm
    have s1 := integral_sub ha1 ha2
    have s2 := integral_add (ha1.sub ha2) ha3
    have s3 := integral_sub ((ha1.sub ha2).add ha3) ha4
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at s1 s2 s3
    linarith
  have h6s : 2 * deriv (thetaG ε₃ θ) (t : ℝ) *
        (∫ x : ℝ, cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) -
      thetaG ε₃ θ (t : ℝ) * (∫ x : ℝ, deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2) -
      thetaG ε₃ θ (t : ℝ) * (∫ x : ℝ, deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2) +
      thetaG ε₃ θ (t : ℝ) * (∫ x : ℝ, (deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
        (h2ValueL (u₂ t) x) ^ 2) -
      2 * thetaG ε₃ θ (t : ℝ) *
        (∫ x : ℝ, cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) =
      ∫ x : ℝ, (2 * deriv (thetaG ε₃ θ) (t : ℝ) *
          (cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) -
        thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2) -
        thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2) +
        thetaG ε₃ θ (t : ℝ) * ((deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
          (h2ValueL (u₂ t) x) ^ 2) -
        2 * thetaG ε₃ θ (t : ℝ) *
          (cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x)) := by
    have hb1 : Integrable (fun x : ℝ ↦ 2 * deriv (thetaG ε₃ θ) (t : ℝ) *
        (cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x)) volume := by
      refine ((((Lp.memLp (h1ValueL (v₁ t))).integrable_mul
        (Lp.memLp (h2DerivL (u₂ t)))).norm).mono'
        ((continuous_cutoffXPhi.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
          (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)).const_mul _
      simp only [Real.norm_eq_abs, Pi.mul_apply]
      rw [mul_assoc, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffXPhi_le_one x)
    have hb2 : Integrable (fun x : ℝ ↦ thetaG ε₃ θ (t : ℝ) *
        (deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2)) volume := by
      refine (((Lp.memLp (h1ValueL (v₁ t))).integrable_sq).mono'
        (((Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ (deriv_cutoffXPhi_eq x).symm)).mul
          ((Lp.aestronglyMeasurable _).pow 2)) (Eventually.of_forall fun x ↦ ?_)).const_mul _
      simp only [Real.norm_eq_abs, Pi.mul_apply, Pi.pow_apply]
      rw [abs_mul, abs_sq, abs_of_nonneg (deriv_cutoffXPhi_nonneg x)]
      exact mul_le_of_le_one_left (sq_nonneg _) (deriv_cutoffXPhi_le_one x)
    have hb3 : Integrable (fun x : ℝ ↦ thetaG ε₃ θ (t : ℝ) *
        (deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2)) volume := by
      refine (((Lp.memLp (h2DerivL (u₂ t))).integrable_sq).mono'
        (((Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ (deriv_cutoffXPhi_eq x).symm)).mul
          ((Lp.aestronglyMeasurable _).pow 2)) (Eventually.of_forall fun x ↦ ?_)).const_mul _
      simp only [Real.norm_eq_abs, Pi.mul_apply, Pi.pow_apply]
      rw [abs_mul, abs_sq, abs_of_nonneg (deriv_cutoffXPhi_nonneg x)]
      exact mul_le_of_le_one_left (sq_nonneg _) (deriv_cutoffXPhi_le_one x)
    have hb4 : Integrable (fun x : ℝ ↦ thetaG ε₃ θ (t : ℝ) *
        ((deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
          (h2ValueL (u₂ t) x) ^ 2)) volume := by
      obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn
        (hV.contDiff.continuous_deriv le_rfl).continuousOn
      refine (((integrable_potential_mul_sq hV (h2ValueL (u₂ t))).add
        ((Lp.memLp (h2ValueL (u₂ t))).integrable_sq.const_mul C₂)).mono'
        ((((Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ (deriv_cutoffXPhi_eq x).symm) |>.mul
          hV.continuous.aestronglyMeasurable).add
          (continuous_cutoffXPhi.aestronglyMeasurable.mul
            (hV.contDiff.continuous_deriv le_rfl).aestronglyMeasurable)).mul
          ((Lp.aestronglyMeasurable _).pow 2)) ?_).const_mul _
      filter_upwards [hsupp] with x hux
      dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_sq]
      rcases le_or_gt |x| L with hle | hgt
      · obtain ⟨hl, hu⟩ := abs_le.mp hle
        have hd_bd : |deriv V x| ≤ C₂ :=
          Real.norm_eq_abs (deriv V x) ▸ hC₂ x ⟨hl, hu⟩
        have htri : |deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x| ≤ V x + C₂ :=
          (abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul, abs_of_nonneg (deriv_cutoffXPhi_nonneg x), abs_of_nonneg (hV.nonneg x)]
                exact mul_le_of_le_one_left (hV.nonneg x) (deriv_cutoffXPhi_le_one x))
            (by rw [abs_mul]
                exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffXPhi_le_one x)).trans hd_bd))
        exact (mul_le_mul_of_nonneg_right htri (sq_nonneg (h2ValueL (u₂ t) x))).trans_eq (by ring)
      · rw [hux hgt, sq, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
    have hb5 : Integrable (fun x : ℝ ↦ 2 * thetaG ε₃ θ (t : ℝ) *
        (cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x)) volume := by
      obtain ⟨a₂, ha₂, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
      refine ((((Lp.memLp (h1ValueL (v₁ t))).integrable_mul
        (Lp.memLp (h2DerivL (u₂ t)))).norm.const_mul a₂).mono'
        (((continuous_cutoffXPhi.aestronglyMeasurable.mul ha.continuous.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun x ↦ ?_)).const_mul _
      simp only [Real.norm_eq_abs, Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (ha.nonneg x),
        mul_assoc (|cutoffXPhi x| * a x), abs_mul (h1ValueL (v₁ t) x)]
      have ha_le : a x ≤ a₂ := (hbd x).2.trans (div_le_self ha₂.le
        (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (ha.nonneg x) (abs_cutoffXPhi_le_one x)).trans ha_le)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have c1 := (integral_const_mul (μ := volume) (2 * deriv (thetaG ε₃ θ) (t : ℝ))
      (fun x : ℝ ↦ cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x)).symm
    have c2 := (integral_const_mul (μ := volume) (thetaG ε₃ θ (t : ℝ))
      (fun x : ℝ ↦ deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2)).symm
    have c3 := (integral_const_mul (μ := volume) (thetaG ε₃ θ (t : ℝ))
      (fun x : ℝ ↦ deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2)).symm
    have c4 := (integral_const_mul (μ := volume) (thetaG ε₃ θ (t : ℝ))
      (fun x : ℝ ↦ (deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
        (h2ValueL (u₂ t) x) ^ 2)).symm
    have c5 := (integral_const_mul (μ := volume) (2 * thetaG ε₃ θ (t : ℝ))
      (fun x : ℝ ↦ cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x)).symm
    have s1 := integral_sub hb1 hb2
    have s2 := integral_sub (hb1.sub hb2) hb3
    have s3 := integral_add ((hb1.sub hb2).sub hb3) hb4
    have s4 := integral_sub (((hb1.sub hb2).sub hb3).add hb4) hb5
    dsimp only [Pi.sub_apply, Pi.add_apply] at s1 s2 s3 s4
    linarith
  have hsum_all : (∫ x : ℝ, (deriv (thetaF ε₁ θ) (t : ℝ) *
        ((h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 + V x * (h2ValueL (u₂ t) x) ^ 2) +
      -2 * thetaF ε₁ θ (t : ℝ) * a x * (h1ValueL (v₁ t) x) ^ 2 +
      2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) +
      2 * thetaG ε₂ θ (t : ℝ) * ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
        V x * (h2ValueL (u₂ t) x) ^ 2 - a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) +
      (deriv (thetaG ε₂ θ) (t : ℝ) * (a x * (h2ValueL (u₂ t) x) ^ 2) -
        deriv (deriv (thetaG ε₂ θ)) (t : ℝ) * (h2ValueL (u₂ t) x) ^ 2 +
        2 * thetaG ε₂ θ (t : ℝ) * (a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) -
        2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) +
      (2 * deriv (thetaG ε₃ θ) (t : ℝ) * (cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) -
        thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2) -
        thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2) +
        thetaG ε₃ θ (t : ℝ) * ((deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
          (h2ValueL (u₂ t) x) ^ 2) -
        2 * thetaG ε₃ θ (t : ℝ) *
          (cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x)))) =
      (∫ x : ℝ, deriv (thetaF ε₁ θ) (t : ℝ) *
        ((h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 + V x * (h2ValueL (u₂ t) x) ^ 2)) +
      (∫ x : ℝ, -2 * thetaF ε₁ θ (t : ℝ) * a x * (h1ValueL (v₁ t) x) ^ 2) +
      (∫ x : ℝ, 2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) +
      (∫ x : ℝ, 2 * thetaG ε₂ θ (t : ℝ) * ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
        V x * (h2ValueL (u₂ t) x) ^ 2 - a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) +
      (∫ x : ℝ, (deriv (thetaG ε₂ θ) (t : ℝ) * (a x * (h2ValueL (u₂ t) x) ^ 2) -
        deriv (deriv (thetaG ε₂ θ)) (t : ℝ) * (h2ValueL (u₂ t) x) ^ 2 +
        2 * thetaG ε₂ θ (t : ℝ) * (a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) -
        2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x))) +
      (∫ x : ℝ, (2 * deriv (thetaG ε₃ θ) (t : ℝ) *
          (cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) -
        thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2) -
        thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2) +
        thetaG ε₃ θ (t : ℝ) * ((deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
          (h2ValueL (u₂ t) x) ^ 2) -
        2 * thetaG ε₃ θ (t : ℝ) *
          (cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x))) := by
    exact (integral_add ((((hI1.add hI2).add hI3).add hI4).add hI5) hI6).trans
      (congrArg₂ (· + ·)
        ((integral_add (((hI1.add hI2).add hI3).add hI4) hI5).trans
          (congrArg₂ (· + ·)
            ((integral_add ((hI1.add hI2).add hI3) hI4).trans
              (congrArg₂ (· + ·)
                ((integral_add (hI1.add hI2) hI3).trans
                  (congrArg₂ (· + ·) (integral_add hI1 hI2) rfl))
                rfl))
            rfl))
        rfl)
  have ineg := integral_neg (μ := volume) (f := fun x : ℝ ↦
    multiplierF1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x * (h1ValueL (v₁ t) x) ^ 2 +
    multiplierF2 (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x * (h2DerivL (u₂ t) x) ^ 2 +
    multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x * (h2ValueL (u₂ t) x) ^ 2 +
    2 * multiplierF4 a (thetaH ε₃ θ) (t : ℝ) x * h2DerivL (u₂ t) x * h1ValueL (v₁ t) x)
  have hpoint := classicalOrbit_integrand_pointwise_eq V a ε₁ ε₂ ε₃ θ (t : ℝ) ht0
    (h2ValueL (u₂ t)) (h2DerivL (u₂ t)) (h1ValueL (v₁ t))
  have h12 : (deriv (thetaF ε₁ θ) (t : ℝ) *
        (∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 +
          V x * (h2ValueL (u₂ t) x) ^ 2)) -
      2 * thetaF ε₁ θ (t : ℝ) * (∫ x : ℝ, a x * (h1ValueL (v₁ t) x) ^ 2) =
      (∫ x : ℝ, deriv (thetaF ε₁ θ) (t : ℝ) *
        ((h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 + V x * (h2ValueL (u₂ t) x) ^ 2)) +
      (∫ x : ℝ, -2 * thetaF ε₁ θ (t : ℝ) * a x * (h1ValueL (v₁ t) x) ^ 2) := by
    rw [sub_eq_add_neg, ← h1s, ← h2s]
  have h34 : (2 * deriv (thetaG ε₂ θ) (t : ℝ) *
        (∫ x : ℝ, h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) +
      2 * thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ,
        (h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 - V x * (h2ValueL (u₂ t) x) ^ 2 -
          a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) =
      (∫ x : ℝ, 2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) +
      (∫ x : ℝ, 2 * thetaG ε₂ θ (t : ℝ) * ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
        V x * (h2ValueL (u₂ t) x) ^ 2 - a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) := by
    rw [← h3s, ← h4s]
  have h1234 : ((∫ x : ℝ, deriv (thetaF ε₁ θ) (t : ℝ) *
        ((h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 + V x * (h2ValueL (u₂ t) x) ^ 2)) +
      (∫ x : ℝ, -2 * thetaF ε₁ θ (t : ℝ) * a x * (h1ValueL (v₁ t) x) ^ 2)) +
      ((∫ x : ℝ, 2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) +
      (∫ x : ℝ, 2 * thetaG ε₂ θ (t : ℝ) * ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
        V x * (h2ValueL (u₂ t) x) ^ 2 - a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x))) =
      (((∫ x : ℝ, deriv (thetaF ε₁ θ) (t : ℝ) *
        ((h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 + V x * (h2ValueL (u₂ t) x) ^ 2)) +
      (∫ x : ℝ, -2 * thetaF ε₁ θ (t : ℝ) * a x * (h1ValueL (v₁ t) x) ^ 2)) +
      (∫ x : ℝ, 2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x))) +
      (∫ x : ℝ, 2 * thetaG ε₂ θ (t : ℝ) * ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
        V x * (h2ValueL (u₂ t) x) ^ 2 - a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) :=
    (add_assoc _ _ _).symm
  have hlhs : ((deriv (thetaF ε₁ θ) (t : ℝ) *
        (∫ x : ℝ, (h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 +
          V x * (h2ValueL (u₂ t) x) ^ 2)) -
      2 * thetaF ε₁ θ (t : ℝ) * (∫ x : ℝ, a x * (h1ValueL (v₁ t) x) ^ 2)) +
      ((2 * deriv (thetaG ε₂ θ) (t : ℝ) *
        (∫ x : ℝ, h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) +
      2 * thetaG ε₂ θ (t : ℝ) * (∫ x : ℝ,
        (h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 - V x * (h2ValueL (u₂ t) x) ^ 2 -
          a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)) +
      ((((deriv (thetaG ε₂ θ) (t : ℝ) * ∫ x : ℝ, a x * (h2ValueL (u₂ t) x) ^ 2) -
        deriv (deriv (thetaG ε₂ θ)) (t : ℝ) * ∫ x : ℝ, (h2ValueL (u₂ t) x) ^ 2) +
        2 * thetaG ε₂ θ (t : ℝ) * ∫ x : ℝ, a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) -
        2 * deriv (thetaG ε₂ θ) (t : ℝ) * ∫ x : ℝ, h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) +
      (((((2 * deriv (thetaG ε₃ θ) (t : ℝ) *
          ∫ x : ℝ, cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) -
        thetaG ε₃ θ (t : ℝ) * ∫ x : ℝ, deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2) -
        thetaG ε₃ θ (t : ℝ) * ∫ x : ℝ, deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2) +
        thetaG ε₃ θ (t : ℝ) * ∫ x : ℝ, (deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
          (h2ValueL (u₂ t) x) ^ 2) -
        2 * thetaG ε₃ θ (t : ℝ) *
          ∫ x : ℝ, cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) =
      (((((∫ x : ℝ, deriv (thetaF ε₁ θ) (t : ℝ) *
          ((h1ValueL (v₁ t) x) ^ 2 + (h2DerivL (u₂ t) x) ^ 2 + V x * (h2ValueL (u₂ t) x) ^ 2)) +
        (∫ x : ℝ, -2 * thetaF ε₁ θ (t : ℝ) * a x * (h1ValueL (v₁ t) x) ^ 2)) +
        (∫ x : ℝ, 2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x))) +
        (∫ x : ℝ, 2 * thetaG ε₂ θ (t : ℝ) * ((h1ValueL (v₁ t) x) ^ 2 - (h2DerivL (u₂ t) x) ^ 2 -
          V x * (h2ValueL (u₂ t) x) ^ 2 - a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x))) +
        (∫ x : ℝ, (deriv (thetaG ε₂ θ) (t : ℝ) * (a x * (h2ValueL (u₂ t) x) ^ 2) -
          deriv (deriv (thetaG ε₂ θ)) (t : ℝ) * (h2ValueL (u₂ t) x) ^ 2 +
          2 * thetaG ε₂ θ (t : ℝ) * (a x * h2ValueL (u₂ t) x * h1ValueL (v₁ t) x) -
          2 * deriv (thetaG ε₂ θ) (t : ℝ) * (h2ValueL (u₂ t) x * h1ValueL (v₁ t) x)))) +
        (∫ x : ℝ, (2 * deriv (thetaG ε₃ θ) (t : ℝ) *
            (cutoffXPhi x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x) -
          thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h1ValueL (v₁ t) x) ^ 2) -
          thetaG ε₃ θ (t : ℝ) * (deriv cutoffXPhi x * (h2DerivL (u₂ t) x) ^ 2) +
          thetaG ε₃ θ (t : ℝ) * ((deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
            (h2ValueL (u₂ t) x) ^ 2) -
          2 * thetaG ε₃ θ (t : ℝ) *
            (cutoffXPhi x * a x * h1ValueL (v₁ t) x * h2DerivL (u₂ t) x))) :=
    congrArg₂ (· + ·) (congrArg₂ (· + ·) ((congrArg₂ (· + ·) h12 h34).trans h1234) h5s) h6s
  exact hlhs.trans (hsum_all.symm.trans (hpoint.trans ineg))

/-- Cauchy–Schwarz bound for a bounded measurable weight paired with two `L²(ℝ)` functions. -/
theorem abs_integral_weight_mul_le {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψ_bd : ∀ x : ℝ, |ψ x| ≤ M)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    |∫ x : ℝ, ψ x * f x * g x| ≤ M * (‖f‖ * ‖g‖) := by
  have hint : Integrable (fun x : ℝ ↦ ψ x * f x * g x) volume := by
    refine (((Lp.memLp f).integrable_mul (Lp.memLp g)).norm.const_mul M).mono'
      ((hψ_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).mul
        (Lp.aestronglyMeasurable g)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hψ_bd x) (abs_nonneg _)
  have habs_int : |∫ x : ℝ, ψ x * f x * g x| ≤ ∫ x : ℝ, M * (|f x| * |g x|) := by
    refine (abs_integral_le_integral_abs).trans
      ((integral_mono hint.abs
        (((Lp.memLp f).integrable_mul (Lp.memLp g)).norm.const_mul M) fun x ↦ ?_).trans_eq ?_)
    · dsimp only
      rw [Real.norm_eq_abs, Pi.mul_apply, mul_assoc, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hψ_bd x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  have hcs : ∫ x : ℝ, |f x| * |g x| ≤ ‖f‖ * ‖g‖ := by
    let fn : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
    let gn : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
    have hfn_norm : ‖fn‖ = ‖f‖ :=
      calc ‖fn‖ = (eLpNorm (fun x ↦ ‖f x‖) 2 volume).toReal := Lp.norm_toLp _ _
        _ = (eLpNorm f 2 volume).toReal :=
            congrArg ENNReal.toReal (eLpNorm_norm (f : ℝ → ℝ) (Lp.aestronglyMeasurable f))
        _ = ‖f‖ := (Lp.norm_def f).symm
    have hgn_norm : ‖gn‖ = ‖g‖ :=
      calc ‖gn‖ = (eLpNorm (fun x ↦ ‖g x‖) 2 volume).toReal := Lp.norm_toLp _ _
        _ = (eLpNorm g 2 volume).toReal :=
            congrArg ENNReal.toReal (eLpNorm_norm (g : ℝ → ℝ) (Lp.aestronglyMeasurable g))
        _ = ‖g‖ := (Lp.norm_def g).symm
    have h1 : ⟪fn, gn⟫_ℝ = ∫ x : ℝ, |f x| * |g x| := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hfx hgx
      rw [RCLike.inner_apply, conj_trivial, hfx, hgx, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    have h2 := abs_real_inner_le_norm fn gn
    rw [h1, hfn_norm, hgn_norm] at h2
    exact (le_abs_self _).trans h2
  rw [integral_const_mul] at habs_int
  exact habs_int.trans (mul_le_mul_of_nonneg_left hcs hM)

/-- Sequential continuity of bounded measurable weighted `L²(ℝ)` pairings. -/
theorem tendsto_integral_weight_mul_L2 {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψ_bd : ∀ x : ℝ, |ψ x| ≤ M)
    {fₙ : ℕ → Lp ℝ 2 (volume : Measure ℝ)} {f : Lp ℝ 2 (volume : Measure ℝ)}
    {gₙ : ℕ → Lp ℝ 2 (volume : Measure ℝ)} {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : Tendsto fₙ atTop (𝓝 f)) (hg : Tendsto gₙ atTop (𝓝 g)) :
    Tendsto (fun n ↦ ∫ x : ℝ, ψ x * fₙ n x * gₙ n x) atTop
      (𝓝 (∫ x : ℝ, ψ x * f x * g x)) := by
  have hint_fn : ∀ u v : Lp ℝ 2 (volume : Measure ℝ),
      Integrable (fun x : ℝ ↦ ψ x * u x * v x) volume := fun u v ↦ by
    refine (((Lp.memLp u).integrable_mul (Lp.memLp v)).norm.const_mul M).mono'
      ((hψ_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)).mul
        (Lp.aestronglyMeasurable v)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hψ_bd x) (abs_nonneg _)
  have hdiff_le : ∀ n : ℕ,
      dist (∫ x : ℝ, ψ x * fₙ n x * gₙ n x) (∫ x : ℝ, ψ x * f x * g x) ≤
        M * (‖fₙ n - f‖ * ‖gₙ n‖ + ‖f‖ * ‖gₙ n - g‖) := fun n ↦ by
    rw [Real.dist_eq, ← integral_sub (hint_fn (fₙ n) (gₙ n)) (hint_fn f g)]
    have heq : (∫ x : ℝ, (ψ x * fₙ n x * gₙ n x - ψ x * f x * g x)) =
        (∫ x : ℝ, ψ x * (fₙ n - f) x * gₙ n x) +
          (∫ x : ℝ, ψ x * f x * (gₙ n - g) x) := by
      rw [← integral_add (hint_fn (fₙ n - f) (gₙ n)) (hint_fn f (gₙ n - g))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (fₙ n) f, Lp.coeFn_sub (gₙ n) g] with x hfx hgx
      rw [hfx, hgx, Pi.sub_apply, Pi.sub_apply]; ring
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add
      (abs_integral_weight_mul_le hψ_meas hM hψ_bd (fₙ n - f) (gₙ n))
      (abs_integral_weight_mul_le hψ_meas hM hψ_bd f (gₙ n - g))).trans_eq (by ring))
  have hlim0 : Tendsto (fun n : ℕ ↦ M * (‖fₙ n - f‖ * ‖gₙ n‖ + ‖f‖ * ‖gₙ n - g‖))
      atTop (𝓝 0) := by
    have hf0 : Tendsto (fun n : ℕ ↦ ‖fₙ n - f‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (sub_self f ▸ hf.sub tendsto_const_nhds)
    have hg0 : Tendsto (fun n : ℕ ↦ ‖gₙ n - g‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (sub_self g ▸ hg.sub tendsto_const_nhds)
    have hgn : Tendsto (fun n : ℕ ↦ ‖gₙ n‖) atTop (𝓝 ‖g‖) := hg.norm
    simpa using tendsto_const_nhds.mul ((hf0.mul hgn).add (tendsto_const_nhds.mul hg0))
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hdiff_le hlim0)

/-- Continuity of bounded measurable weighted `L²(ℝ)` pairings along continuous paths. -/
theorem continuous_integral_weight_mul_L2 {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψ_bd : ∀ x : ℝ, |ψ x| ≤ M)
    {f g : ℝ → Lp ℝ 2 (volume : Measure ℝ)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s : ℝ ↦ ∫ x : ℝ, ψ x * f s x * g s x) :=
  continuous_iff_seqContinuous.mpr fun _ _ hx ↦
    tendsto_integral_weight_mul_L2 hψ_meas hM hψ_bd (hf.tendsto _ |>.comp hx)
      (hg.tendsto _ |>.comp hx)


end Papers.arxiv_2305_12666

end
