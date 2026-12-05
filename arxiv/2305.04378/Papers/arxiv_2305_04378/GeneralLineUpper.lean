module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_04378.GeneralLineUpperCore
public import Papers.arxiv_2305_04378.PrelimBounds

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.GeneralLineUpperProb
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Asymmetric Line Growth: Upper Bound (`sec-line-asym-upper`)

This module formalizes Section 7.1 for asymmetric line growth
$\mathcal{Z} = [0, r - 1] \times [0, s - 1]$ (`lineGrowthZeroSet r s`) with $2 \le s < r \le \rho$
under standard Lean axioms:

1. **Sprinkled multi-layer induction**: product-space conditioning across $2\hat\ell + 1$
   independent sprinkled layers establishing lower power bounds on $V^{(\ell)}_{r-2}$,
   $V^{(\ell)}_{r-1}$, and $H^{(\ell)}$ for $1 \le \ell \le \hat\ell$ together with
   high-probability full vertical strip completion at half-step $2\hat\ell + 1$.
2. **Main theorems**:
   - `\label{lemma-asym-upper-ind}` (`lemma_asym_upper_ind`): lower power bounds for
     $V^{(\ell)}_{r-2}$, $V^{(\ell)}_{r-1}$, and $H^{(\ell)}$ on `setBer(Set.univ, p)`.
   - `\label{lemma-line-asym-upper}` (`lemma_line_asym_upper`): high-probability spanning of
     $B_{n(p)}$ by time $C \, n(p)$ whenever $p^{-(\gamma + \varepsilon)} = o(n(p))$.
   - Upper critical power $\gamma = (r - 1) s / r$ (`isUpperPower_lineGrowthZeroSet_asym`).

## Main declarations

- `Papers.arxiv_2305_04378.lemma_asym_upper_ind`,
- `Papers.arxiv_2305_04378.lemma_line_asym_upper`,
- `Papers.arxiv_2305_04378.isUpperPower_lineGrowthZeroSet_asym`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- Section 7.1: `\label{lemma-asym-upper-ind}` and
  `\label{lemma-line-asym-upper}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics BigOperators ENNReal Finset unitInterval

/-! ### 1. Multi-layer sprinkled induction on `Measure.pi` -/

section SprinkledInduction

/-- Horizontal half-step transfer on `Measure.pi`: from `V_{r-1}` at `2 * ℓ - 1` to `H` at
`2 * ℓ`. -/
private lemma pi_horiz_step_tendsto_zero {r s K ℓ : ℕ} (hs : 2 ≤ s) (hsr : s < r)
    {ε c : ℝ} (hε : 0 < ε) (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ)) (hc : 0 < c)
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ asymUpperEllHat r s ε) (hK : 2 * ℓ - 1 < K + 1)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ)))
    (hV1 : ∀ M > 0, Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ - 1)).vert i).card :
              ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε))})
      smallProbFilter (nhds 0))
    (M : ℝ) (hM : 0 < M) :
    let αH : ℝ := (ℓ : ℝ) * (r : ℝ) * ε + ε + (s : ℝ) - (s : ℝ) / (r : ℝ) - 1
    Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((∑ j ∈ Finset.range (n p / s),
            (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).horiz j : ℕ) : ℝ) ≤
            M * (p : ℝ) ^ (-αH)})
      smallProbFilter (nhds 0) := by
  intro αH
  have hs1 : 1 ≤ s := by omega
  have hr1 : 1 ≤ r := by omega
  have hγ_pos : 0 < asymLineGamma r s + ε := add_pos (asymLineGamma_pos hs hsr) hε
  have hαH_pos : 0 < αH := asymUpper_alphaH_pos hs hsr hε hℓ1
  have hαH_lt : αH < asymLineGamma r s + ε :=
    asymUpper_alphaH_lt_gamma_add hs hsr hε hε_small hℓ1 hℓ
  have hn_top := tendsto_nat_atTop_of_isLittleO_rpow hγ_pos hn
  let B : ℝ := max (16 * (s : ℝ) * M / c) (16 * (s : ℝ) * M)
  have hB : ∀ᶠ p : unitInterval in smallProbFilter,
      B ≤ (n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε) :=
    eventually_mul_rpow_ge_of_isLittleO hn B
  have hsum_zero : Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ - 1)).vert i).card :
              ℕ) : ℝ) ≤ 1 * (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε))} +
      Real.exp (-(M / 4 * (p : ℝ) ^ (-αH)))) smallProbFilter (nhds 0) := by
    simpa using (hV1 1 zero_lt_one).add
      (tendsto_exp_neg_rpow_zero hαH_pos (c₀ := M / 4) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, eventually_coe_scaleUnit_eq hc,
    hn_top.eventually_ge_atTop (2 * s), hB] with p hp hsc hnge hBp
  let p' := scaleUnit c p
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  let idx : Fin (K + 1) := ⟨2 * ℓ - 1, hK⟩
  let Bad : Set (Fin (K + 1) → Set (ℤ × ℤ)) :=
    {S | ((∑ j ∈ Finset.range (n p / s),
      (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).horiz j : ℕ) : ℝ) ≤
      M * (p : ℝ) ^ (-αH)}
  let Good : Set (Fin (K + 1) → Set (ℤ × ℤ)) :=
    {S | 1 * (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε)) <
      ((((Finset.range (n p / r)).filter fun i ↦
        r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ - 1)).vert i).card :
          ℕ) : ℝ)}
  have hmBad : MeasurableSet Bad := by
    refine measurableSet_pi_of_dependsOn_finset (K + 1) (latticeBox2D (n p)) fun S ↦ ?_
    simp only [← asymUpperHalfState_extendLayers_congr_box S (2 * ℓ)]
  have hmGood : MeasurableSet Good := by
    refine measurableSet_pi_of_dependsOn_finset (K + 1) (latticeBox2D (n p)) fun S ↦ ?_
    simp only [← asymUpperHalfState_extendLayers_congr_box S (2 * ℓ - 1)]
  have hGood_indep : ∀ S X, S ∈ Good ↔ Function.update S idx X ∈ Good := fun S X ↦ by
    simp only [Good, Set.mem_ofPred_eq,
      asymUpperHalfState_extendLayers_update_of_le S idx X (le_refl (2 * ℓ - 1))]
  have hGood_compl : Goodᶜ = {S | ((((Finset.range (n p / r)).filter fun i ↦
      r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ - 1)).vert i).card :
        ℕ) : ℝ) ≤ 1 * (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε))} := by
    ext S; simp [Good]
  have hns : (n p : ℝ) / (2 * (s : ℝ)) ≤ ((n p / s : ℕ) : ℝ) := nat_div_ge_half_of_le hs1 hnge
  have hpi := pi_measureReal_bad_le_compl_good_add μ idx hmBad hmGood hGood_indep
    (δ := Real.exp (-(M / 4 * (p : ℝ) ^ (-αH)))) (Real.exp_pos _).le (fun S hS ↦ ?_)
  · rwa [hGood_compl] at hpi
  · let st := asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ - 1)
    let I1 := (Finset.range (n p / r)).filter fun i ↦ r - 1 ≤ st.vert i
    let q : ℝ := min ((#I1 : ℝ) * (p' : ℝ)) 1 / 2
    let mean : ℝ := ((n p / s : ℕ) : ℝ) / 2 * q
    have hI_ge : (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε)) ≤ (#I1 : ℝ) := by
      have hS' : 1 * (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε)) < (#I1 : ℝ) := hS
      linarith
    have hmean_ge : 2 * M * (p : ℝ) ^ (-αH) ≤ mean := by
      have hmean_lower : (n p : ℝ) / (8 * (s : ℝ)) * min ((#I1 : ℝ) * (p' : ℝ)) 1 ≤ mean := by
        dsimp only [mean, q]
        have hmin_nn : 0 ≤ min ((#I1 : ℝ) * (p' : ℝ)) 1 :=
          le_min (mul_nonneg (Nat.cast_nonneg _) p'.2.1) zero_le_one
        have h1 : (n p : ℝ) / (8 * (s : ℝ)) ≤ ((n p / s : ℕ) : ℝ) / 4 := by
          have : (n p : ℝ) / (8 * (s : ℝ)) = (n p : ℝ) / (2 * (s : ℝ)) / 4 := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hmin_nn
        linarith
      refine le_trans ?_ hmean_lower
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min ?_ ?_
      · have hB1 : 16 * (s : ℝ) * M / c ≤ (n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε) :=
          (le_max_left _ _).trans hBp
        have hexp : (asymLineGamma r s + ε) + (-αH) =
            -((ℓ : ℝ) * (r : ℝ) * ε) + 1 := by
          dsimp only [αH]
          rw [asymLineGamma_eq_sub (by omega : r ≠ 0) s]
          ring
        have hrpow_eq : (p : ℝ) ^ (asymLineGamma r s + ε) * (p : ℝ) ^ (-αH) =
            (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε)) * (p : ℝ) := by
          rw [← Real.rpow_add hp, hexp, Real.rpow_add hp, Real.rpow_one]
        have hI_p : (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε)) * (c * (p : ℝ)) ≤
            (#I1 : ℝ) * (p' : ℝ) := by
          rw [hsc]
          exact mul_le_mul_of_nonneg_right hI_ge (mul_nonneg hc.le hp.le)
        have hstep : 2 * M * (p : ℝ) ^ (-αH) ≤
            (n p : ℝ) / (8 * (s : ℝ)) *
              ((p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε)) * (c * (p : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_right hB1 (Real.rpow_pos_of_pos hp (-αH)).le
          have h2 : 2 * M ≤ (16 * (s : ℝ) * M / c) * (c / (8 * (s : ℝ))) := by
            have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
            have hc0 : c ≠ 0 := hc.ne'
            have heq : (16 * (s : ℝ) * M / c) * (c / (8 * (s : ℝ))) = 2 * M := by
              field_simp; ring
            linarith
          have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ c / (8 * (s : ℝ)))
          have h4 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hp (-αH)).le
          calc
            2 * M * (p : ℝ) ^ (-αH)
              ≤ (16 * (s : ℝ) * M / c) * (c / (8 * (s : ℝ))) * (p : ℝ) ^ (-αH) := h4
            _ = (16 * (s : ℝ) * M / c) * (p : ℝ) ^ (-αH) * (c / (8 * (s : ℝ))) := by ring
            _ ≤ ((n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε)) * (p : ℝ) ^ (-αH) *
                  (c / (8 * (s : ℝ))) := h3
            _ = (n p : ℝ) * ((p : ℝ) ^ (asymLineGamma r s + ε) * (p : ℝ) ^ (-αH)) *
                  (c / (8 * (s : ℝ))) := by ring
            _ = (n p : ℝ) * ((p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε)) * (p : ℝ)) *
                  (c / (8 * (s : ℝ))) := by rw [hrpow_eq]
            _ = (n p : ℝ) / (8 * (s : ℝ)) *
                  ((p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε)) * (c * (p : ℝ))) := by ring
        exact hstep.trans (mul_le_mul_of_nonneg_left hI_p (by positivity))
      · have hB2 : 16 * (s : ℝ) * M ≤ (n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε) :=
          (le_max_right _ _).trans hBp
        have hrpow_le : (p : ℝ) ^ (-αH) ≤ (p : ℝ) ^ (-(asymLineGamma r s + ε)) :=
          Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (neg_le_neg hαH_lt.le)
        have hcancel : (p : ℝ) ^ (asymLineGamma r s + ε) *
            (p : ℝ) ^ (-(asymLineGamma r s + ε)) = 1 := by
          rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
        have h1 := mul_le_mul_of_nonneg_right hB2
          (Real.rpow_pos_of_pos hp (-(asymLineGamma r s + ε))).le
        rw [mul_assoc (n p : ℝ), hcancel, mul_one] at h1
        have h2 : 2 * M * (p : ℝ) ^ (-(asymLineGamma r s + ε)) ≤
            (n p : ℝ) / (8 * (s : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        calc
          2 * M * (p : ℝ) ^ (-αH) ≤ 2 * M * (p : ℝ) ^ (-(asymLineGamma r s + ε)) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          _ ≤ (n p : ℝ) / (8 * (s : ℝ)) := h2
          _ = (n p : ℝ) / (8 * (s : ℝ)) * 1 := (mul_one _).symm
    have hslice_sub : {X : Set (ℤ × ℤ) | Function.update S idx X ∈ Bad} ⊆
        {X : Set (ℤ × ℤ) | ((∑ j ∈ Finset.range (n p / s),
          (asymUpperHorizHalfStep r s (n p) X st).horiz j : ℕ) : ℝ) ≤ mean / 2} := by
      intro X hX
      have hst_eq : asymUpperHalfState r s (n p) (extendLayers (Function.update S idx X)) (2 * ℓ) =
          asymUpperHorizHalfStep r s (n p) X st := by
        rw [asymUpperHalfState_two_mul_of_pos r s (n p) _ hℓ1,
          asymUpperHalfState_extendLayers_update_of_le S idx X (le_refl (2 * ℓ - 1))]
        have hlayer : extendLayers (Function.update S idx X) (2 * ℓ - 1) = X := by
          rw [extendLayers_of_lt _ hK]
          exact Function.update_self idx X S
        rw [hlayer]
      change ((∑ j ∈ Finset.range (n p / s),
        (asymUpperHalfState r s (n p) (extendLayers (Function.update S idx X)) (2 * ℓ)).horiz j :
          ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-αH) at hX
      rw [Set.mem_ofPred_eq]
      rw [hst_eq] at hX
      exact hX.trans (by linarith)
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hslice_sub)).trans ?_
    refine (prob_horizHalfStep_le_exp hr1 hs1 p'
      (asymUpperHalfState_horiz_le r s (n p) _ _)).trans (Real.exp_le_exp.mpr ?_)
    change -mean / 8 ≤ _
    linarith

/-- Inductive vertical half-step transfer on `Measure.pi`: from `V_{r-2}` and `H` at `2 * ℓ` to
`V_{r-1}` at `2 * ℓ + 1` for `1 ≤ ℓ < ℓ̂`. -/
private lemma pi_vert_step_tendsto_zero {r s K ℓ : ℕ} (hs : 2 ≤ s) (hsr : s < r)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hℓ1 : 1 ≤ ℓ) (hℓ_lt : ℓ < asymUpperEllHat r s ε) (hK : 2 * ℓ < K + 1)
    {n : unitInterval → ℕ}
    (hV2 : ∀ M > 0, Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 2 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).vert i).card :
              ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-((s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε))})
      smallProbFilter (nhds 0))
    (hH : ∀ M > 0, Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((∑ j ∈ Finset.range (n p / s),
            (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).horiz j : ℕ) : ℝ) ≤
            M * (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε + ε + (s : ℝ) - (s : ℝ) / (r : ℝ) - 1))})
      smallProbFilter (nhds 0))
    (M : ℝ) (hM : 0 < M) :
    Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ + 1)).vert i).card :
              ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-(((ℓ + 1 : ℕ) : ℝ) * (r : ℝ) * ε))})
      smallProbFilter (nhds 0) := by
  let αV2 : ℝ := (s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε
  let αH : ℝ := (ℓ : ℝ) * (r : ℝ) * ε + ε + (s : ℝ) - (s : ℝ) / (r : ℝ) - 1
  let αV1 : ℝ := ((ℓ + 1 : ℕ) : ℝ) * (r : ℝ) * ε
  have hαV1_pos : 0 < αV1 := by
    dsimp only [αV1]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    positivity
  have hαV1_lt : αV1 < αV2 := asymUpper_alphaV1_lt_alphaV2 hsr hε hℓ_lt
  let M2 : ℝ := 8 * M
  let MH : ℝ := (s : ℝ) / c ^ (s - 1)
  have hM2_pos : 0 < M2 := by positivity
  have hMH_pos : 0 < MH := by
    dsimp only [MH]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    positivity
  have hsum_zero : Tendsto (fun p : unitInterval ↦
      ((Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 2 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).vert i).card :
              ℕ) : ℝ) ≤ M2 * (p : ℝ) ^ (-αV2)} +
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((∑ j ∈ Finset.range (n p / s),
            (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).horiz j : ℕ) : ℝ) ≤
            MH * (p : ℝ) ^ (-αH)}) +
      Real.exp (-(M / 4 * (p : ℝ) ^ (-αV1)))) smallProbFilter (nhds 0) := by
    simpa only [add_zero] using ((hV2 M2 hM2_pos).add (hH MH hMH_pos)).add
      (tendsto_exp_neg_rpow_zero hαV1_pos (c₀ := M / 4) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, eventually_coe_scaleUnit_eq hc] with p hp hsc
  let p' := scaleUnit c p
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  let P := Measure.pi (fun _ : Fin (K + 1) ↦ μ)
  let idx : Fin (K + 1) := ⟨2 * ℓ, hK⟩
  let Bad : Set (Fin (K + 1) → Set (ℤ × ℤ)) :=
    {S | ((((Finset.range (n p / r)).filter fun i ↦
      r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ + 1)).vert i).card :
        ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-αV1)}
  let GoodV : Set (Fin (K + 1) → Set (ℤ × ℤ)) :=
    {S | M2 * (p : ℝ) ^ (-αV2) <
      ((((Finset.range (n p / r)).filter fun i ↦
        r - 2 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).vert i).card :
          ℕ) : ℝ)}
  let GoodH : Set (Fin (K + 1) → Set (ℤ × ℤ)) :=
    {S | MH * (p : ℝ) ^ (-αH) <
      ((∑ j ∈ Finset.range (n p / s),
        (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).horiz j : ℕ) : ℝ)}
  let Good : Set (Fin (K + 1) → Set (ℤ × ℤ)) := GoodV ∩ GoodH
  have hmBad : MeasurableSet Bad := by
    refine measurableSet_pi_of_dependsOn_finset (K + 1) (latticeBox2D (n p)) fun S ↦ ?_
    simp only [← asymUpperHalfState_extendLayers_congr_box S (2 * ℓ + 1)]
  have hmGoodV : MeasurableSet GoodV := by
    refine measurableSet_pi_of_dependsOn_finset (K + 1) (latticeBox2D (n p)) fun S ↦ ?_
    simp only [← asymUpperHalfState_extendLayers_congr_box S (2 * ℓ)]
  have hmGoodH : MeasurableSet GoodH := by
    refine measurableSet_pi_of_dependsOn_finset (K + 1) (latticeBox2D (n p)) fun S ↦ ?_
    simp only [← asymUpperHalfState_extendLayers_congr_box S (2 * ℓ)]
  have hGood_indep : ∀ S X, S ∈ Good ↔ Function.update S idx X ∈ Good := fun S X ↦ by
    simp only [Good, GoodV, GoodH, Set.mem_inter_iff, Set.mem_ofPred_eq,
      asymUpperHalfState_extendLayers_update_of_le S idx X (le_refl (2 * ℓ))]
  have hpi := pi_measureReal_bad_le_compl_good_add μ idx hmBad (hmGoodV.inter hmGoodH)
    hGood_indep (δ := Real.exp (-(M / 4 * (p : ℝ) ^ (-αV1)))) (Real.exp_pos _).le (fun S hS ↦ ?_)
  · have hcompl_le : P.real Goodᶜ ≤ P.real GoodVᶜ + P.real GoodHᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le GoodVᶜ GoodHᶜ
    have hV_eq : GoodVᶜ = {S | ((((Finset.range (n p / r)).filter fun i ↦
        r - 2 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).vert i).card :
          ℕ) : ℝ) ≤ M2 * (p : ℝ) ^ (-αV2)} := by ext S; simp [GoodV]
    have hH_eq : GoodHᶜ = {S | ((∑ j ∈ Finset.range (n p / s),
        (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).horiz j : ℕ) : ℝ) ≤
        MH * (p : ℝ) ^ (-αH)} := by ext S; simp [GoodH]
    rw [hV_eq, hH_eq] at hcompl_le
    linarith
  · let st := asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)
    let I2 := (Finset.range (n p / r)).filter fun i ↦ r - 2 ≤ st.vert i
    let J1 := (Finset.range (n p / s)).filter fun j ↦ 1 ≤ st.horiz j
    let q : ℝ := min ((#J1 : ℝ) * (p' : ℝ) ^ (s - 1)) 1 / 2
    let mean : ℝ := (#I2 : ℝ) / 2 * q
    have hI2_ge : M2 * (p : ℝ) ^ (-αV2) ≤ (#I2 : ℝ) := le_of_lt hS.1
    have hH_le_sJ1 : ((∑ j ∈ Finset.range (n p / s), st.horiz j : ℕ) : ℝ) ≤
        (s : ℝ) * (#J1 : ℝ) := by
      exact_mod_cast sum_horiz_le_mul_card_pos (asymUpperHalfState_horiz_le r s (n p) _ _)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hJ1_ge : (1 / c ^ (s - 1)) * (p : ℝ) ^ (-αH) ≤ (#J1 : ℝ) := by
      have h1 : MH * (p : ℝ) ^ (-αH) ≤ (s : ℝ) * (#J1 : ℝ) := (le_of_lt hS.2).trans hH_le_sJ1
      dsimp only [MH] at h1
      have h2 : (s : ℝ) * ((1 / c ^ (s - 1)) * (p : ℝ) ^ (-αH)) ≤ (s : ℝ) * (#J1 : ℝ) := by
        linarith [show (s : ℝ) * ((1 / c ^ (s - 1)) * (p : ℝ) ^ (-αH)) =
          (s : ℝ) / c ^ (s - 1) * (p : ℝ) ^ (-αH) by ring]
      exact le_of_mul_le_mul_left h2 hs_pos
    have hmean_ge : 2 * M * (p : ℝ) ^ (-αV1) ≤ mean := by
      have hmean_eq : mean = (#I2 : ℝ) / 4 * min ((#J1 : ℝ) * (p' : ℝ) ^ (s - 1)) 1 := by
        dsimp only [mean, q]; ring
      rw [hmean_eq, mul_min_of_nonneg _ _ (by positivity)]
      refine le_min ?_ ?_
      · have hJ1_p : (p : ℝ) ^ (-αH) * (p : ℝ) ^ (s - 1) ≤ (#J1 : ℝ) * (p' : ℝ) ^ (s - 1) := by
          rw [hsc, mul_pow]
          have h1 := mul_le_mul_of_nonneg_right hJ1_ge
            (by positivity : 0 ≤ c ^ (s - 1) * (p : ℝ) ^ (s - 1))
          have hcancel : (1 / c ^ (s - 1)) * (p : ℝ) ^ (-αH) *
              (c ^ (s - 1) * (p : ℝ) ^ (s - 1)) = (p : ℝ) ^ (-αH) * (p : ℝ) ^ (s - 1) := by
            have hc0 : c ^ (s - 1) ≠ 0 := pow_ne_zero (s - 1) hc.ne'
            field_simp
          linarith
        have hI2_div : 2 * M * (p : ℝ) ^ (-αV2) ≤ (#I2 : ℝ) / 4 := by
          dsimp only [M2] at hI2_ge; linarith
        have hrpow_id : (p : ℝ) ^ (-αV2) * ((p : ℝ) ^ (-αH) * (p : ℝ) ^ (s - 1)) =
            (p : ℝ) ^ (-αV1) := by
          rw [← Real.rpow_natCast (p : ℝ) (s - 1), ← Real.rpow_add hp, ← Real.rpow_add hp]
          congr 1
          have hsub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
          dsimp only [αV2, αH, αV1]
          rw [hsub]
          push_cast; ring
        calc
          2 * M * (p : ℝ) ^ (-αV1)
            = (2 * M * (p : ℝ) ^ (-αV2)) * ((p : ℝ) ^ (-αH) * (p : ℝ) ^ (s - 1)) := by
                rw [mul_assoc (2 * M), ← hrpow_id]
          _ ≤ (#I2 : ℝ) / 4 * ((#J1 : ℝ) * (p' : ℝ) ^ (s - 1)) :=
                mul_le_mul hI2_div hJ1_p (by positivity) (by positivity)
      · have hrpow_le : (p : ℝ) ^ (-αV1) ≤ (p : ℝ) ^ (-αV2) :=
          Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (neg_le_neg hαV1_lt.le)
        calc
          2 * M * (p : ℝ) ^ (-αV1) ≤ 2 * M * (p : ℝ) ^ (-αV2) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          _ ≤ (#I2 : ℝ) / 4 * 1 := by dsimp only [M2] at hI2_ge; linarith
    have hslice_sub : {X : Set (ℤ × ℤ) | Function.update S idx X ∈ Bad} ⊆
        {X : Set (ℤ × ℤ) | ((((Finset.range (n p / r)).filter fun i ↦
          r - 1 ≤ (asymUpperVertHalfStep r s (n p) X st).vert i).card : ℕ) : ℝ) ≤ mean / 2} := by
      intro X hX
      have hst_eq : asymUpperHalfState r s (n p) (extendLayers (Function.update S idx X))
          (2 * ℓ + 1) = asymUpperVertHalfStep r s (n p) X st := by
        rw [asymUpperHalfState_two_mul_add_one_of_pos r s (n p) _ hℓ1,
          asymUpperHalfState_extendLayers_update_of_le S idx X (le_refl (2 * ℓ))]
        have hlayer : extendLayers (Function.update S idx X) (2 * ℓ) = X := by
          rw [extendLayers_of_lt _ hK]
          exact Function.update_self idx X S
        rw [hlayer]
      change ((((Finset.range (n p / r)).filter fun i ↦
        r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers (Function.update S idx X))
          (2 * ℓ + 1)).vert i).card : ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-αV1) at hX
      rw [Set.mem_ofPred_eq]
      rw [hst_eq] at hX
      exact hX.trans (by linarith)
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hslice_sub)).trans ?_
    refine (prob_vertHalfStep_le_exp hs hsr p').trans (Real.exp_le_exp.mpr ?_)
    change -mean / 8 ≤ _
    linarith

/-- Full multi-layer induction on `Measure.pi` for all `1 ≤ ℓ ≤ asymUpperEllHat r s ε`. -/
private lemma pi_asym_upper_ind {r s K : ℕ} (hs : 2 ≤ s) (hsr : s < r)
    {ε c : ℝ} (hε : 0 < ε) (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ)) (hc : 0 < c)
    (hK : 2 * asymUpperEllHat r s ε < K + 1)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ)))
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ asymUpperEllHat r s ε) :
    (∀ M > 0, Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 2 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).vert i).card :
              ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-((s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε))})
      smallProbFilter (nhds 0)) ∧
    (∀ M > 0, Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).vert i).card :
              ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε))})
      smallProbFilter (nhds 0)) ∧
    (∀ M > 0, Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((∑ j ∈ Finset.range (n p / s),
            (asymUpperHalfState r s (n p) (extendLayers S) (2 * ℓ)).horiz j : ℕ) : ℝ) ≤
            M * (p : ℝ) ^ (-((ℓ : ℝ) * (r : ℝ) * ε + ε + (s : ℝ) - (s : ℝ) / (r : ℝ) - 1))})
      smallProbFilter (nhds 0)) := by
  have hV2_base : ∀ M > 0, Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 2 ≤ (asymUpperHalfState r s (n p) (extendLayers S) 1).vert i).card :
              ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-((s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε))})
      smallProbFilter (nhds 0) := fun M hM ↦ by
    have hpos : 0 < (s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have : 0 ≤ ((r : ℝ) - 1) * ε := mul_nonneg (by linarith) hε.le
      linarith [div_pos hs_pos hr_pos]
    exact pi_base_vert_tendsto_zero hs hsr (Nat.sub_le r 2) hε hε_small hc hn
      (asymUpper_base_exp_rSubTwo (by omega : 2 ≤ r) ε).symm hpos M hM
  have hV2_all : ∀ t ≥ 1, ∀ M > 0, Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 2 ≤ (asymUpperHalfState r s (n p) (extendLayers S) t).vert i).card :
              ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-((s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε))})
      smallProbFilter (nhds 0) := fun t ht M hM ↦ by
    refine tendsto_measureReal_zero_of_eventually_subset (hV2_base M hM)
      (Eventually.of_forall fun p S hS ↦ ?_)
    have hcard : ((Finset.range (n p / r)).filter fun i ↦
        r - 2 ≤ (asymUpperHalfState r s (n p) (extendLayers S) 1).vert i).card ≤
      ((Finset.range (n p / r)).filter fun i ↦
        r - 2 ≤ (asymUpperHalfState r s (n p) (extendLayers S) t).vert i).card :=
      Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, hi.2.trans
          (((asymUpperState_le_def _ _).mp (asymUpperHalfState_mono_time r s (n p) _ ht)).1 i)⟩
    exact (Nat.cast_le.mpr hcard).trans (Set.mem_ofPred_eq.mp hS)
  have hV_eq_prev : ∀ k ≥ 1, ∀ (p : unitInterval) (S : Fin (K + 1) → Set (ℤ × ℤ)),
      (asymUpperHalfState r s (n p) (extendLayers S) (2 * k)).vert =
        (asymUpperHalfState r s (n p) (extendLayers S) (2 * k - 1)).vert := fun k hk p S ↦ by
    rw [asymUpperHalfState_two_mul_of_pos r s (n p) _ hk, asymUpperHorizHalfStep_vert]
  induction ℓ with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hV1_one : ∀ M > 0, Tendsto (fun p : unitInterval ↦
          (Measure.pi (fun _ : Fin (K + 1) ↦
            setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
              {S | ((((Finset.range (n p / r)).filter fun i ↦
                r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) 1).vert i).card :
                  ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-(((1 : ℕ) : ℝ) * (r : ℝ) * ε))})
          smallProbFilter (nhds 0) := fun M hM ↦ by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hpos : 0 < ((1 : ℕ) : ℝ) * (r : ℝ) * ε := by positivity
        have heq : ((1 : ℕ) : ℝ) * (r : ℝ) * ε =
            (asymLineGamma r s + ε) + ((r - 1 : ℕ) : ℝ) * (-(s : ℝ) / (r : ℝ) + ε) := by
          rw [asymUpper_base_exp_rSubOne (by omega : 1 ≤ r) ε]; simp
        exact pi_base_vert_tendsto_zero hs hsr (Nat.sub_le r 1) hε hε_small hc hn heq hpos M hM
      refine ⟨hV2_all 2 (by omega), fun M hM ↦ ?_,
        pi_horiz_step_tendsto_zero hs hsr hε hε_small hc le_rfl hℓ (by omega) hn
          (by simpa using hV1_one)⟩
      simpa only [hV_eq_prev 1 le_rfl] using hV1_one M hM
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := Nat.succ_pos k'
      have hk_lt : k' + 1 < asymUpperEllHat r s ε := by omega
      obtain ⟨ihV2, _, ihH⟩ := ih hk1 hk_lt.le
      have hV1_odd := pi_vert_step_tendsto_zero hs hsr hε hc hk1 hk_lt (by omega) ihV2 ihH
      have h2k_sub : 2 * (k' + 1 + 1) - 1 = 2 * (k' + 1) + 1 := by omega
      have hV1_even : ∀ M > 0, Tendsto (fun p : unitInterval ↦
          (Measure.pi (fun _ : Fin (K + 1) ↦
            setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
              {S | ((((Finset.range (n p / r)).filter fun i ↦
                r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S)
                  (2 * (k' + 1 + 1))).vert i).card : ℕ) : ℝ) ≤
                M * (p : ℝ) ^ (-(((k' + 1 + 1 : ℕ) : ℝ) * (r : ℝ) * ε))})
          smallProbFilter (nhds 0) := fun M hM ↦ by
        simpa only [hV_eq_prev (k' + 1 + 1) (by omega), h2k_sub] using hV1_odd M hM
      refine ⟨hV2_all (2 * (k' + 1 + 1)) (by omega), hV1_even,
        pi_horiz_step_tendsto_zero hs hsr hε hε_small hc (by omega) hℓ (by omega) hn ?_⟩
      simpa only [h2k_sub] using hV1_odd

/-- Final vertical half-step (`2 * ℓ̂ + 1`) on `Measure.pi`: the probability that no vertical strip
reaches $r$ occupied lines tends to $0$. -/
private lemma pi_final_no_full_strip_tendsto_zero {r s : ℕ} (hs : 2 ≤ s) (hsr : s < r)
    {ε c : ℝ} (hε : 0 < ε) (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ)) (hc : 0 < c)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ))) :
    let K := 2 * asymUpperEllHat r s ε
    Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ∀ i < n p / r,
            (asymUpperHalfState r s (n p) (extendLayers S) (K + 1)).vert i < r})
      smallProbFilter (nhds 0) := by
  intro K
  let lhat := asymUpperEllHat r s ε
  have hlhat1 : 1 ≤ lhat := one_le_asymUpperEllHat hs hsr hε hε_small
  obtain ⟨_, hV1, hH⟩ := pi_asym_upper_ind (K := K) hs hsr hε hε_small hc (Nat.lt_succ_self K) hn
    hlhat1 le_rfl
  let αV1 : ℝ := (lhat : ℝ) * (r : ℝ) * ε
  let αH : ℝ := (lhat : ℝ) * (r : ℝ) * ε + ε + (s : ℝ) - (s : ℝ) / (r : ℝ) - 1
  have hαV1_pos : 0 < αV1 := by
    dsimp only [αV1]
    have hℓ_pos : (0 : ℝ) < (lhat : ℝ) := by exact_mod_cast (by omega : 0 < lhat)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    positivity
  let MH : ℝ := (s : ℝ) / c ^ (s - 1)
  have hMH_pos : 0 < MH := by
    dsimp only [MH]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    positivity
  have hsum_zero : Tendsto (fun p : unitInterval ↦
      ((Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) K).vert i).card : ℕ) : ℝ) ≤
            1 * (p : ℝ) ^ (-αV1)} +
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((∑ j ∈ Finset.range (n p / s),
            (asymUpperHalfState r s (n p) (extendLayers S) K).horiz j : ℕ) : ℝ) ≤
            MH * (p : ℝ) ^ (-αH)}) +
      Real.exp (-(1 / 2 * (p : ℝ) ^ (-αV1)))) smallProbFilter (nhds 0) := by
    simpa only [add_zero] using ((hV1 1 zero_lt_one).add (hH MH hMH_pos)).add
      (tendsto_exp_neg_rpow_zero hαV1_pos (c₀ := 1 / 2) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, eventually_coe_scaleUnit_eq hc] with p hp hsc
  let p' := scaleUnit c p
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  let P := Measure.pi (fun _ : Fin (K + 1) ↦ μ)
  let idx : Fin (K + 1) := ⟨K, Nat.lt_succ_self K⟩
  let Bad : Set (Fin (K + 1) → Set (ℤ × ℤ)) :=
    {S | ∀ i < n p / r, (asymUpperHalfState r s (n p) (extendLayers S) (K + 1)).vert i < r}
  let GoodV : Set (Fin (K + 1) → Set (ℤ × ℤ)) :=
    {S | 1 * (p : ℝ) ^ (-αV1) <
      ((((Finset.range (n p / r)).filter fun i ↦
        r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) K).vert i).card : ℕ) : ℝ)}
  let GoodH : Set (Fin (K + 1) → Set (ℤ × ℤ)) :=
    {S | MH * (p : ℝ) ^ (-αH) <
      ((∑ j ∈ Finset.range (n p / s),
        (asymUpperHalfState r s (n p) (extendLayers S) K).horiz j : ℕ) : ℝ)}
  let Good : Set (Fin (K + 1) → Set (ℤ × ℤ)) := GoodV ∩ GoodH
  have hmBad : MeasurableSet Bad := by
    refine measurableSet_pi_of_dependsOn_finset (K + 1) (latticeBox2D (n p)) fun S ↦ ?_
    simp only [← asymUpperHalfState_extendLayers_congr_box S (K + 1)]
  have hmGoodV : MeasurableSet GoodV := by
    refine measurableSet_pi_of_dependsOn_finset (K + 1) (latticeBox2D (n p)) fun S ↦ ?_
    simp only [← asymUpperHalfState_extendLayers_congr_box S K]
  have hmGoodH : MeasurableSet GoodH := by
    refine measurableSet_pi_of_dependsOn_finset (K + 1) (latticeBox2D (n p)) fun S ↦ ?_
    simp only [← asymUpperHalfState_extendLayers_congr_box S K]
  have hGood_indep : ∀ S X, S ∈ Good ↔ Function.update S idx X ∈ Good := fun S X ↦ by
    simp only [Good, GoodV, GoodH, Set.mem_inter_iff, Set.mem_ofPred_eq,
      asymUpperHalfState_extendLayers_update_of_le S idx X (le_refl K)]
  have hpi := pi_measureReal_bad_le_compl_good_add μ idx hmBad (hmGoodV.inter hmGoodH)
    hGood_indep (δ := Real.exp (-(1 / 2 * (p : ℝ) ^ (-αV1)))) (Real.exp_pos _).le (fun S hS ↦ ?_)
  · have hcompl_le : P.real Goodᶜ ≤ P.real GoodVᶜ + P.real GoodHᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le GoodVᶜ GoodHᶜ
    have hV_eq : GoodVᶜ = {S | ((((Finset.range (n p / r)).filter fun i ↦
        r - 1 ≤ (asymUpperHalfState r s (n p) (extendLayers S) K).vert i).card : ℕ) : ℝ) ≤
        1 * (p : ℝ) ^ (-αV1)} := by ext S; simp [GoodV]
    have hH_eq : GoodHᶜ = {S | ((∑ j ∈ Finset.range (n p / s),
        (asymUpperHalfState r s (n p) (extendLayers S) K).horiz j : ℕ) : ℝ) ≤
        MH * (p : ℝ) ^ (-αH)} := by ext S; simp [GoodH]
    rw [hV_eq, hH_eq] at hcompl_le
    linarith
  · let st := asymUpperHalfState r s (n p) (extendLayers S) K
    let I1 := (Finset.range (n p / r)).filter fun i ↦ r - 1 ≤ st.vert i
    let J1 := (Finset.range (n p / s)).filter fun j ↦ 1 ≤ st.horiz j
    let q : ℝ := min ((#J1 : ℝ) * (p' : ℝ) ^ (s - 1)) 1 / 2
    have hI1_ge : (p : ℝ) ^ (-αV1) ≤ (#I1 : ℝ) := by
      have hS1 : 1 * (p : ℝ) ^ (-αV1) < (#I1 : ℝ) := hS.1
      linarith
    have hH_le_sJ1 : ((∑ j ∈ Finset.range (n p / s), st.horiz j : ℕ) : ℝ) ≤
        (s : ℝ) * (#J1 : ℝ) := by
      exact_mod_cast sum_horiz_le_mul_card_pos (asymUpperHalfState_horiz_le r s (n p) _ _)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hJ1_ge : (1 / c ^ (s - 1)) * (p : ℝ) ^ (-αH) ≤ (#J1 : ℝ) := by
      have h1 : MH * (p : ℝ) ^ (-αH) ≤ (s : ℝ) * (#J1 : ℝ) := (le_of_lt hS.2).trans hH_le_sJ1
      dsimp only [MH] at h1
      have h2 : (s : ℝ) * ((1 / c ^ (s - 1)) * (p : ℝ) ^ (-αH)) ≤ (s : ℝ) * (#J1 : ℝ) := by
        linarith [show (s : ℝ) * ((1 / c ^ (s - 1)) * (p : ℝ) ^ (-αH)) =
          (s : ℝ) / c ^ (s - 1) * (p : ℝ) ^ (-αH) by ring]
      exact le_of_mul_le_mul_left h2 hs_pos
    have hJ1p_ge_one : 1 ≤ (#J1 : ℝ) * (p' : ℝ) ^ (s - 1) := by
      rw [hsc, mul_pow]
      have h1 := mul_le_mul_of_nonneg_right hJ1_ge
        (by positivity : 0 ≤ c ^ (s - 1) * (p : ℝ) ^ (s - 1))
      have hcancel : (1 / c ^ (s - 1)) * (p : ℝ) ^ (-αH) * (c ^ (s - 1) * (p : ℝ) ^ (s - 1)) =
          (p : ℝ) ^ (-αH) * (p : ℝ) ^ (s - 1) := by
        have hc0 : c ^ (s - 1) ≠ 0 := pow_ne_zero (s - 1) hc.ne'
        field_simp
      have hexp_le : -αH + ((s - 1 : ℕ) : ℝ) ≤ 0 := by
        have hstop := le_mul_asymUpperEllHat (s := s) (by omega : 0 < r) hε
        have hsub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
        dsimp only [αH, lhat]
        rw [hsub]
        linarith
      have hge1 : 1 ≤ (p : ℝ) ^ (-αH) * (p : ℝ) ^ (s - 1) := by
        rw [← Real.rpow_natCast (p : ℝ) (s - 1), ← Real.rpow_add hp]
        simpa using Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) hexp_le
      linarith
    have hq_eq : q = 1 / 2 := by
      dsimp only [q]; rw [min_eq_right hJ1p_ge_one]
    have hslice_sub : {X : Set (ℤ × ℤ) | Function.update S idx X ∈ Bad} ⊆
        {X : Set (ℤ × ℤ) |
          ∀ i < n p / r, (asymUpperVertHalfStep r s (n p) X st).vert i < r} := by
      intro X hX
      have hst_eq : asymUpperHalfState r s (n p) (extendLayers (Function.update S idx X)) (K + 1) =
          asymUpperVertHalfStep r s (n p) X st := by
        dsimp only [K, st]
        rw [asymUpperHalfState_two_mul_add_one_of_pos r s (n p) _ hlhat1,
          asymUpperHalfState_extendLayers_update_of_le S idx X (le_refl K)]
        have hlayer : extendLayers (Function.update S idx X) K = X := by
          rw [extendLayers_of_lt _ (Nat.lt_succ_self K)]
          exact Function.update_self idx X S
        rw [hlayer]
      change ∀ i < n p / r,
        (asymUpperHalfState r s (n p) (extendLayers (Function.update S idx X)) (K + 1)).vert i <
          r at hX
      rw [Set.mem_ofPred_eq]
      rwa [hst_eq] at hX
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hslice_sub)).trans ?_
    refine (prob_finalVertHalfStep_no_full_le_exp hs hsr p').trans (Real.exp_le_exp.mpr ?_)
    change -((#I1 : ℝ) * q) ≤ _
    rw [hq_eq]
    linarith

end SprinkledInduction

/-! ### 2. Main theorems -/

section MainTheorems

/-- **`\label{lemma-asym-upper-ind}`**: for $2 \le s < r$, small $\varepsilon > 0$ satisfying
$2 r \varepsilon < 1 - s / r$, $p^{-(\gamma + \varepsilon)} = o(n(p))$, and
$1 \le \ell \le \hat\ell$, the comparison process on $B_{n(p)}$ satisfies the three lower power
bounds
$$
V^{(\ell)}_{r - 2} \ge_{\mathrm{p}} \frac{s}{r} + (r - 1) \varepsilon, \qquad
V^{(\ell)}_{r - 1} \ge_{\mathrm{p}} \ell r \varepsilon, \qquad
H^{(\ell)} \ge_{\mathrm{p}} \ell r \varepsilon + \varepsilon + s - \frac{s}{r} - 1.
$$ -/
theorem lemma_asym_upper_ind {r s : ℕ} (hs : 2 ≤ s) (hsr : s < r) {ε : ℝ} (hε : 0 < ε)
    (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ))
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ)))
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ asymUpperEllHat r s ε) :
    PowerLower (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymUpperVertCount r s (n p) (r - 2) ξ₀ ℓ : ℝ≥0∞))
      ((s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε) ∧
    PowerLower (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymUpperVertCount r s (n p) (r - 1) ξ₀ ℓ : ℝ≥0∞))
      ((ℓ : ℝ) * (r : ℝ) * ε) ∧
    PowerLower (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymUpperHorizCount r s (n p) ξ₀ ℓ : ℝ≥0∞))
      ((ℓ : ℝ) * (r : ℝ) * ε + ε + (s : ℝ) - (s : ℝ) / (r : ℝ) - 1) := by
  let K := 2 * asymUpperEllHat r s ε
  let c : ℝ := 1 / ((K + 1 : ℕ) : ℝ)
  have hc : 0 < c := by positivity
  have hspr : ∀ p : unitInterval, ((K + 1 : ℕ) : ℝ) * (scaleUnit c p : ℝ) ≤ (p : ℝ) := fun p ↦ by
    calc
      ((K + 1 : ℕ) : ℝ) * (scaleUnit c p : ℝ)
        ≤ ((K + 1 : ℕ) : ℝ) * (c * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (coe_scaleUnit_le_of_nonneg hc.le p) (Nat.cast_nonneg _)
      _ = (p : ℝ) := by
          dsimp only [c]
          rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  obtain ⟨hV2, hV1, hH⟩ := pi_asym_upper_ind (K := K) hs hsr hε hε_small hc (Nat.lt_succ_self K) hn
    hℓ1 hℓ
  have htransfer : ∀ (α : ℝ) (f : ℕ → Set (ℤ × ℤ) → ℕ)
      (g : ℕ → (Fin (K + 1) → Set (ℤ × ℤ)) → ℕ),
      (∀ m ξ₀ ξ₀', ξ₀ ⊆ ξ₀' → f m ξ₀ ≤ f m ξ₀') →
      (∀ m ξ₀, f m ξ₀ = f m (ξ₀ ∩ (latticeBox2D m : Set (ℤ × ℤ)))) →
      (∀ m S, g m S ≤ f m (⋃ i : Fin (K + 1), S i)) →
      (∀ M > 0, Tendsto (fun p : unitInterval ↦
        (Measure.pi (fun _ : Fin (K + 1) ↦
          setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
            {S | (g (n p) S : ℝ) ≤ M * (p : ℝ) ^ (-α)})
        smallProbFilter (nhds 0)) →
      PowerLower (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (f (n p) ξ₀ : ℝ≥0∞)) α := by
    intro α f g hf_mono hf_box hgf hg_tend
    rw [powerLower_def, powerLowerRaw_def]
    refine Or.inr fun M hM ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg_tend M hM)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    let A : Set (Set (ℤ × ℤ)) :=
      {ξ₀ | ENNReal.ofReal (M * (p : ℝ) ^ (-α)) < (f (n p) ξ₀ : ℝ≥0∞)}
    have hA_upper : IsUpperSet A := fun ξ₀ ξ₀' hsub hξ ↦
      Set.mem_ofPred_eq.mpr
        (lt_of_lt_of_le (Set.mem_ofPred_eq.mp hξ) (Nat.cast_le.mpr (hf_mono (n p) ξ₀ ξ₀' hsub)))
    have hmA : MeasurableSet A := by
      refine measurableSet_of_dependsOn_finset (latticeBox2D (n p)) fun ξ₀ ↦ ?_
      simp only [← hf_box (n p) ξ₀]
    have hA_compl : Aᶜ = {ξ₀ | (f (n p) ξ₀ : ℝ≥0∞) ≤ ENNReal.ofReal (M * (p : ℝ) ^ (-α))} := by
      ext ξ₀; simp [A]
    rw [← hA_compl]
    refine setBernoulli_real_iUnion_fin_le_of_isUpperSet (hspr p) hA_upper hmA fun S hnotA ↦ ?_
    rw [Set.mem_ofPred_eq]
    have hle_enn : (f (n p) (⋃ i : Fin (K + 1), S i) : ℝ≥0∞) ≤
        ENNReal.ofReal (M * (p : ℝ) ^ (-α)) := not_lt.mp hnotA
    have hnn : 0 ≤ M * (p : ℝ) ^ (-α) := mul_nonneg hM.le (Real.rpow_pos_of_pos hp (-α)).le
    have hle_real : (f (n p) (⋃ i : Fin (K + 1), S i) : ℝ) ≤ M * (p : ℝ) ^ (-α) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hnn] at hle_enn
      exact hle_enn
    exact (Nat.cast_le.mpr (hgf (n p) S)).trans hle_real
  refine ⟨htransfer _ (fun m ξ₀ ↦ asymUpperVertCount r s m (r - 2) ξ₀ ℓ)
      (fun m S ↦ ((Finset.range (m / r)).filter fun i ↦
        r - 2 ≤ (asymUpperHalfState r s m (extendLayers S) (2 * ℓ)).vert i).card)
      (fun _ _ _ h ↦ asymUpperVertCount_mono h ℓ)
      (fun m ξ₀ ↦ asymUpperVertCount_dependsOn_box r s m (r - 2) ξ₀ ℓ)
      (fun m S ↦ by
        rw [asymUpperVertCount_def, asymUpperStep_def]
        exact Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, hi.2.trans (((asymUpperState_le_def _ _).mp
            (asymUpperHalfState_mono_layers (extendLayers_subset_iUnion S) (2 * ℓ))).1 i)⟩)
      hV2,
    htransfer _ (fun m ξ₀ ↦ asymUpperVertCount r s m (r - 1) ξ₀ ℓ)
      (fun m S ↦ ((Finset.range (m / r)).filter fun i ↦
        r - 1 ≤ (asymUpperHalfState r s m (extendLayers S) (2 * ℓ)).vert i).card)
      (fun _ _ _ h ↦ asymUpperVertCount_mono h ℓ)
      (fun m ξ₀ ↦ asymUpperVertCount_dependsOn_box r s m (r - 1) ξ₀ ℓ)
      (fun m S ↦ by
        rw [asymUpperVertCount_def, asymUpperStep_def]
        exact Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, hi.2.trans (((asymUpperState_le_def _ _).mp
            (asymUpperHalfState_mono_layers (extendLayers_subset_iUnion S) (2 * ℓ))).1 i)⟩)
      hV1,
    htransfer _ (fun m ξ₀ ↦ asymUpperHorizCount r s m ξ₀ ℓ)
      (fun m S ↦ ∑ j ∈ Finset.range (m / s),
        (asymUpperHalfState r s m (extendLayers S) (2 * ℓ)).horiz j)
      (fun _ _ _ h ↦ asymUpperHorizCount_mono h ℓ)
      (fun m ξ₀ ↦ asymUpperHorizCount_dependsOn_box r s m ξ₀ ℓ)
      (fun m S ↦ by
        rw [asymUpperHorizCount_def, asymUpperStep_def]
        exact Finset.sum_le_sum fun j _ ↦ ((asymUpperState_le_def _ _).mp
          (asymUpperHalfState_mono_layers (extendLayers_subset_iUnion S) (2 * ℓ))).2 j)
      hH⟩

private lemma lemma_line_asym_upper_small {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s < r) (hrρ : r ≤ ρ)
    {ε : ℝ} (hε : 0 < ε) (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ))
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ))) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpannedAt (lineGrowthZeroSet r s) ρ (n p)
        ((2 * asymUpperEllHat r s ε + 2) * n p) ξ₀}) := by
  let K := 2 * asymUpperEllHat r s ε
  let C := K + 2
  let c : ℝ := 1 / ((K + 1 : ℕ) : ℝ)
  have hc : 0 < c := by positivity
  have hspr : ∀ p : unitInterval, ((K + 1 : ℕ) : ℝ) * (scaleUnit c p : ℝ) ≤ (p : ℝ) := fun p ↦ by
    calc
      ((K + 1 : ℕ) : ℝ) * (scaleUnit c p : ℝ)
        ≤ ((K + 1 : ℕ) : ℝ) * (c * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (coe_scaleUnit_le_of_nonneg hc.le p) (Nat.cast_nonneg _)
      _ = (p : ℝ) := by
          dsimp only [c]
          rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  rw [withHighProb_iff_tendsto_compl_zero
    (Eventually.of_forall fun p ↦ measurableSet_isBoxSpannedAt _ _ _ _)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (pi_final_no_full_strip_tendsto_zero hs hsr hε hε_small hc hn)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun p ↦ ?_)
  refine setBernoulli_real_iUnion_fin_le_of_isUpperSet (hspr p)
    (isUpperSet_isBoxSpannedAt (isLowerSet_lineGrowthZeroSet r s) ρ (n p) (C * n p))
    (measurableSet_isBoxSpannedAt (lineGrowthZeroSet r s) ρ (n p) (C * n p)) fun S hnot ↦ ?_
  rw [Set.mem_ofPred_eq]
  intro i hi
  by_contra hfull
  apply hnot
  have hdom := asymUpperOccupied_subset_crossGrowthOn (r := r) (s := s) (ρ := ρ) (n := n p)
    (t := K + 1) (S := extendLayers S) (ξ₀ := ⋃ j : Fin (K + 1), S j)
    (by omega) hsr hrρ (fun k _ ↦ extendLayers_subset_iUnion S k)
  have hspan := isBoxSpannedAt_of_asymUpper_full_strip (by omega : 1 ≤ r) hrρ hdom hi
    (not_lt.mp hfull)
  have htime : (K + 1) * n p + n p = C * n p := by dsimp only [C]; ring
  rwa [htime] at hspan

/-- **`\label{lemma-line-asym-upper}`**: for $2 \le s < r \le \rho$, any $\varepsilon > 0$, and
$n(p)$ with $p^{-(\gamma + \varepsilon)} = o(n(p))$, there exists a constant $C \ge 1$ such that
the dynamics spans $B_{n(p)}$ by time $C \, n(p)$ with high probability. -/
theorem lemma_line_asym_upper {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s < r) (hrρ : r ≤ ρ)
    {ε : ℝ} (hε : 0 < ε) {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ))) :
    ∃ C : ℕ, 0 < C ∧ WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpannedAt (lineGrowthZeroSet r s) ρ (n p) (C * n p) ξ₀}) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr_lt : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  let ε' : ℝ := min ε ((1 - (s : ℝ) / (r : ℝ)) / (4 * (r : ℝ)))
  have hε'_pos : 0 < ε' := lt_min hε (div_pos (by linarith) (by positivity))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_small : 2 * (r : ℝ) * ε' < 1 - (s : ℝ) / (r : ℝ) := by
    have hle : ε' ≤ (1 - (s : ℝ) / (r : ℝ)) / (4 * (r : ℝ)) := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (r : ℝ))
    have h2 : 2 * (r : ℝ) * ((1 - (s : ℝ) / (r : ℝ)) / (4 * (r : ℝ))) =
        (1 - (s : ℝ) / (r : ℝ)) / 2 := by field_simp; ring
    linarith
  have hn' : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε'))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ)) := by
    refine Asymptotics.IsLittleO.of_bound fun δ hδ ↦ ?_
    filter_upwards [eventually_pos_smallProbFilter, hn.bound hδ] with p hp hb
    have hle : (p : ℝ) ^ (-(asymLineGamma r s + ε')) ≤ (p : ℝ) ^ (-(asymLineGamma r s + ε)) :=
      Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hb ⊢
    exact hle.trans hb
  exact ⟨2 * asymUpperEllHat r s ε' + 2, by omega,
    lemma_line_asym_upper_small hs hsr hrρ hε'_pos hε'_small hn'⟩

/-- **Asymmetric line-growth upper power**: for $2 \le s < r \le \rho$,
$\gamma = (r - 1) s / r$ (`asymLineGamma r s`) is an upper power for `lineGrowthZeroSet r s`. -/
theorem isUpperPower_lineGrowthZeroSet_asym {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s < r) (hrρ : r ≤ ρ) :
    IsUpperPower (lineGrowthZeroSet r s) ρ (asymLineGamma r s) := by
  rw [isUpperPower_def]
  refine ⟨asymLineGamma_pos hs hsr, fun ε hε ↦ ?_⟩
  let n : unitInterval → ℕ := fun p ↦ ⌊(p : ℝ) ^ (-(asymLineGamma r s + ε))⌋₊
  have hγ_pos : 0 < asymLineGamma r s + ε := add_pos (asymLineGamma_pos hs hsr) hε
  have htop : Tendsto (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε)))
      smallProbFilter atTop := tendsto_rpow_neg_atTop_smallProbFilter hγ_pos
  have hn_o : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε / 2))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ)) := by
    refine Asymptotics.IsLittleO.of_bound fun δ hδ ↦ ?_
    filter_upwards [eventually_pos_smallProbFilter, htop.eventually_ge_atTop 2,
      (tendsto_rpow_pos_zero_smallProbFilter (half_pos hε)).eventually
        (gt_mem_nhds (half_pos hδ))] with p hp hge2 hsmall
    have hfl : (p : ℝ) ^ (-(asymLineGamma r s + ε)) / 2 ≤ (n p : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (-(asymLineGamma r s + ε)))
      dsimp only [n]; linarith
    have hexp : -(asymLineGamma r s + ε / 2) = ε / 2 + -(asymLineGamma r s + ε) := by ring
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _), hexp, Real.rpow_add hp]
    calc
      (p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (-(asymLineGamma r s + ε))
        ≤ (δ / 2) * (p : ℝ) ^ (-(asymLineGamma r s + ε)) :=
          mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_pos_of_pos hp _).le
      _ = δ * ((p : ℝ) ^ (-(asymLineGamma r s + ε)) / 2) := by ring
      _ ≤ δ * (n p : ℝ) := mul_le_mul_of_nonneg_left hfl hδ.le
  obtain ⟨C, _, hspan⟩ := lemma_line_asym_upper hs hsr hrρ (half_pos hε) hn_o
  have hn1 : ∀ᶠ p in smallProbFilter, 1 ≤ n p :=
    htop.eventually_ge_atTop 1 |>.mono fun _ h ↦ Nat.le_floor (by simpa using h)
  have hhit := withHighProb_crossOriginHitTime_le_of_isBoxSpannedAt
    (isLowerSet_lineGrowthZeroSet r s) (C := (C : ℝ)) hn1
    (Eventually.of_forall fun p ↦ by push_cast; exact le_rfl) hspan
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter,
      0 < (p : ℝ) ^ (-(asymLineGamma r s + ε)) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  have hhit' : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | ennrealLeReal
        (crossOriginHitTime (lineGrowthZeroSet r s) ρ ξ₀ : ℝ≥0∞)
        ((C : ℝ) * (p : ℝ) ^ (-(asymLineGamma r s + ε)))}) := by
    refine hhit.mono ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp ξ₀ hle
    refine hle.mono le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg C))
    exact Nat.floor_le (Real.rpow_pos_of_pos hp _).le
  exact stochLe_of_withHighProb_le ha_pos
    (Eventually.of_forall fun p ↦ measurableSet_ennrealLeReal
      ((measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)) _) hhit'

end MainTheorems

end Papers.arxiv_2305_04378
