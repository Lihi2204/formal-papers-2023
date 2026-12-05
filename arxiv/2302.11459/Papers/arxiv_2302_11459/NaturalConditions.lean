/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Johnston, Michael Tait, "Extremal
   values for the spectral radius of the normalized distance Laplacian", arXiv:2302.11459v1,
   https://arxiv.org/abs/2302.11459v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11459.SpectralBalance

/-!
# Section 4.2 Natural Conditions for Extremal Graphs

This module formalizes Section 4.2 Theorem `\label{natural conditions}`
(`paper.tex`, ll. 395–428), establishing two-sided `O(√|V|)`
diameter bounds, spectral gap upper bounds, and `=Θ[atTop]` asymptotics for extremal graphs under
any one of three natural conditions on a harmonic eigenvector `y₀` and sign-compatible partition
`(P, N)`:

1. **Uniform `ℓ²` mass balance**: `ε ∑ y₀^2 ≤ ∑_P y₀^2, ∑_N y₀^2` (`bounds_of_cond1`,
   `isTheta_diam_and_spectralRadius_of_cond1`).
2. **Geodesic segment cardinality balance**: `ε diam(G) ≤ |P'|, |N'|` (`bounds_of_cond2`,
   `isTheta_diam_and_spectralRadius_of_cond2`, noting the corrected constant `128 / ε^2` in place
   of `64 / ε^2` from double-counting `|P'|^2 + |N'|^2 ≥ 2 ε^2 diam(G)^2`).
3. **Partial transmission balance**: `ε Tr_G(v) ≤ t_P(v), t_N(v)` for all `v` with
   `c / √|V| ≤ ε` (`Connected.normDistLapSpectralRadius_le_of_cond3`, `bounds_of_cond3`,
   `isTheta_diam_and_spectralRadius_of_cond3`).
-/

@[expose] public section

namespace Papers.arxiv_2302_11459

open Filter SimpleGraph

open scoped Matrix InnerProductSpace Topology

section NaturalConditions

variable {V : Type*} [Fintype V]

private lemma cond1_gap_bound [Nontrivial V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {P N P' N' : Finset V} (hgeom : IsGeodesicSignPartition G P N P' N') {y₀ : V → ℝ}
    (hfeas : IsSignFeasible P N y₀)
    (heig : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y₀) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y₀))
    {ε : ℝ} (hε : 0 < ε) (hnot1 : ¬(P'.card = 1 ∧ N'.card = 1))
    (hP : ε * ∑ v : V, y₀ v ^ 2 ≤ ∑ v ∈ P, y₀ v ^ 2)
    (hN : ε * ∑ v : V, y₀ v ^ 2 ≤ ∑ v ∈ N, y₀ v ^ 2) :
    ε * (G.diam : ℝ) / (32 * (Fintype.card V : ℝ)) ≤ 2 - G.normDistLapSpectralRadius := by
  have hy₀_ne : y₀ ≠ 0 := hfeas.1
  have hobj0 := Connected.obj0_eq_two_sub_spectralRadius hG hy₀_ne heig
  have hobj3 := (Connected.obj3Guarded_le_obj2 hG hgeom hfeas).trans
    ((obj2_le_obj0 G hgeom.1 y₀).trans_eq hobj0)
  have hden_le := Connected.sum_sq_mul_transmission_le_card_mul_diam hG Finset.univ y₀
  have hden_pos := Connected.sum_sq_mul_transmission_pos hG hy₀_ne
  have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hdp : 0 < G.diam := hG.diam_pos
  have hsum_card : P'.card + N'.card = G.diam + 1 := hgeom.card_add_card
  have hnum_ge : ε * (G.diam : ℝ) ^ 2 / 32 * ∑ v : V, y₀ v ^ 2 ≤
      ∑ u ∈ P, (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8) * y₀ u ^ 2 +
        ∑ u ∈ N, (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8) * y₀ u ^ 2 := by
    rcases le_or_gt N'.card P'.card with hNP | hPN_lt
    · have hP'_ne : P'.card ≠ 1 := by
        intro hp1
        rcases Nat.eq_zero_or_pos N'.card with h0 | _
        · omega
        · exact hnot1 ⟨hp1, by omega⟩
      have hP'_r : (G.diam : ℝ) / 2 ≤ P'.card := by
        have : G.diam ≤ 2 * P'.card := by omega
        have hcast : (G.diam : ℝ) ≤ 2 * (P'.card : ℝ) := by exact_mod_cast this
        linarith
      simp only [hP'_ne, ↓reduceIte, ← Finset.mul_sum]
      have hN_nn : 0 ≤ (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8) *
          ∑ u ∈ N, y₀ u ^ 2 :=
        mul_nonneg (by split_ifs <;> positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsq : (G.diam : ℝ) ^ 2 / 32 ≤ (P'.card : ℝ) ^ 2 / 8 := by nlinarith
      have hterm1 : ε * (G.diam : ℝ) ^ 2 / 32 * ∑ v : V, y₀ v ^ 2 ≤
          ((G.diam : ℝ) ^ 2 / 32) * ∑ v ∈ P, y₀ v ^ 2 := by
        have := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (G.diam : ℝ) ^ 2 / 32)
        linarith
      have hterm2 : ((G.diam : ℝ) ^ 2 / 32) * ∑ v ∈ P, y₀ v ^ 2 ≤
          ((P'.card : ℝ) ^ 2 / 8) * ∑ v ∈ P, y₀ v ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    · have hN'_ne : N'.card ≠ 1 := by omega
      have hN'_r : (G.diam : ℝ) / 2 ≤ N'.card := by
        have : G.diam ≤ 2 * N'.card := by omega
        have hcast : (G.diam : ℝ) ≤ 2 * (N'.card : ℝ) := by exact_mod_cast this
        linarith
      simp only [hN'_ne, ↓reduceIte, ← Finset.mul_sum]
      have hP_nn : 0 ≤ (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8) *
          ∑ u ∈ P, y₀ u ^ 2 :=
        mul_nonneg (by split_ifs <;> positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsq : (G.diam : ℝ) ^ 2 / 32 ≤ (N'.card : ℝ) ^ 2 / 8 := by nlinarith
      have hterm1 : ε * (G.diam : ℝ) ^ 2 / 32 * ∑ v : V, y₀ v ^ 2 ≤
          ((G.diam : ℝ) ^ 2 / 32) * ∑ v ∈ N, y₀ v ^ 2 := by
        have := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ (G.diam : ℝ) ^ 2 / 32)
        linarith
      have hterm2 : ((G.diam : ℝ) ^ 2 / 32) * ∑ v ∈ N, y₀ v ^ 2 ≤
          ((N'.card : ℝ) ^ 2 / 8) * ∑ v ∈ N, y₀ v ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
  have hstep : ε * (G.diam : ℝ) / (32 * (Fintype.card V : ℝ)) ≤ obj3Guarded G P N P' N' y₀ := by
    rw [obj3Guarded_def, le_div_iff₀ hden_pos]
    have hmul : ε * (G.diam : ℝ) / (32 * (Fintype.card V : ℝ)) *
        ((Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y₀ v ^ 2) =
        ε * (G.diam : ℝ) ^ 2 / 32 * ∑ v : V, y₀ v ^ 2 := by
      field_simp [hn_pos.ne']
    have hleft : ε * (G.diam : ℝ) / (32 * (Fintype.card V : ℝ)) *
        ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ) ≤
        ε * (G.diam : ℝ) / (32 * (Fintype.card V : ℝ)) *
          ((Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y₀ v ^ 2) :=
      mul_le_mul_of_nonneg_left hden_le (by positivity)
    linarith
  exact hstep.trans hobj3

/-- Under the `ℓ²` mass natural condition `ε ∑ y_0^2 ≤ ∑_P y_0^2, ∑_N y_0^2` with `ε > 0`,
an extremal graph on `|V| ≥ 2` satisfies `√|V| / 48 ≤ diam(G) ≤ (512 / ε) √|V|`, and on `|V| ≥ 3`
satisfies `2 - 16 / √|V| ≤ ∂_n^L(G) ≤ 2 - (ε / 1536) / √|V|`. -/
theorem IsExtremalNormDistLap.bounds_of_cond1 [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsExtremalNormDistLap) (hcard : 2 ≤ Fintype.card V) {P N P' N' : Finset V}
    (hgeom : IsGeodesicSignPartition G P N P' N') {y₀ : V → ℝ}
    (hfeas : IsSignFeasible P N y₀)
    (heig : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y₀) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y₀))
    {ε : ℝ} (hε : 0 < ε) (hP : ε * ∑ v : V, y₀ v ^ 2 ≤ ∑ v ∈ P, y₀ v ^ 2)
    (hN : ε * ∑ v : V, y₀ v ^ 2 ≤ ∑ v ∈ N, y₀ v ^ 2) :
    (Real.sqrt (Fintype.card V) / 48 ≤ (G.diam : ℝ) ∧
        (G.diam : ℝ) ≤ 512 / ε * Real.sqrt (Fintype.card V)) ∧
      (3 ≤ Fintype.card V →
        2 - 16 / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius ∧
          G.normDistLapSpectralRadius ≤ 2 - ε / 1536 / Real.sqrt (Fintype.card V)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hy₀_ne : y₀ ≠ 0 := hfeas.1
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy₀_ne
  have hysq_pos : 0 < ∑ v : V, y₀ v ^ 2 :=
    lt_of_lt_of_le (sq_pos_iff.mpr hv₀) <|
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v₀)
  have hsum_sq : ∑ v ∈ P, y₀ v ^ 2 + ∑ v ∈ N, y₀ v ^ 2 = ∑ v : V, y₀ v ^ 2 :=
    hgeom.1.sum_add_sum (fun v ↦ y₀ v ^ 2)
  have hε_le : ε ≤ 1 / 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Fintype.card V))
  have hsq_ge1 : 1 ≤ Real.sqrt (Fintype.card V) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
  have hlo : 2 - 16 / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius := by
    rw [hG.2]; exact two_sub_maxNormDistLapSpectralRadius_le hcard
  have hdiam_lo := IsExtremalNormDistLap.sqrt_card_div_le_diam hG hcard
  have hgap_obj3 : (P'.card = 1 ∧ N'.card = 1 ∧ G.diam ≤ 2) ∨
      ε * (G.diam : ℝ) / (32 * (Fintype.card V : ℝ)) ≤ 2 - G.normDistLapSpectralRadius := by
    have hsum_card : P'.card + N'.card = G.diam + 1 := hgeom.card_add_card
    by_cases h1 : P'.card = 1 ∧ N'.card = 1
    · exact Or.inl ⟨h1.1, h1.2, by omega⟩
    · exact Or.inr (cond1_gap_bound hG.1 hgeom hfeas heig hε h1 hP hN)
  have hdiam_up : (G.diam : ℝ) ≤ 512 / ε * Real.sqrt (Fintype.card V) := by
    rcases hgap_obj3 with ⟨_, _, h2⟩ | hgap
    · have h2r : (G.diam : ℝ) ≤ 2 := by exact_mod_cast h2
      have h1024 : (1024 : ℝ) ≤ 512 / ε := (le_div_iff₀ hε).mpr (by linarith)
      nlinarith
    · have hcomb : ε * (G.diam : ℝ) / (32 * (Fintype.card V : ℝ)) ≤
          16 / Real.sqrt (Fintype.card V) := hgap.trans (by linarith)
      have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
      rw [div_le_div_iff₀ (by positivity) hsq_pos] at hcomb
      have hsq_sq : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) = Fintype.card V :=
        Real.mul_self_sqrt hn_pos.le
      have hmul_sq : (ε * (G.diam : ℝ)) * Real.sqrt (Fintype.card V) ≤
          (512 * Real.sqrt (Fintype.card V)) * Real.sqrt (Fintype.card V) := by
        have hrhs : (512 * Real.sqrt (Fintype.card V)) * Real.sqrt (Fintype.card V) =
            16 * (32 * (Fintype.card V : ℝ)) := by
          calc (512 * Real.sqrt (Fintype.card V)) * Real.sqrt (Fintype.card V)
              = 512 * (Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V)) := by ring
            _ = 16 * (32 * (Fintype.card V : ℝ)) := by rw [hsq_sq]; ring
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hε, mul_comm (G.diam : ℝ) ε]
      exact le_of_mul_le_mul_right hmul_sq hsq_pos
  refine ⟨⟨hdiam_lo, hdiam_up⟩, fun hcard3 ↦ ⟨hlo, ?_⟩⟩
  rcases hgap_obj3 with ⟨_, _, h2⟩ | hgap
  · have hdiam_pos : (0 : ℝ) < G.diam := Nat.cast_pos.mpr hG.1.diam_pos
    have hup := IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_diam hG hcard3
    have h2r : (G.diam : ℝ) ≤ 2 := by exact_mod_cast h2
    have h16 : (1 / 6 : ℝ) ≤ 1 / (3 * (G.diam : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have htiny : ε / 1536 / Real.sqrt (Fintype.card V) ≤ 1 / 6 := by
      calc ε / 1536 / Real.sqrt (Fintype.card V)
          ≤ ε / 1536 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq_ge1
        _ ≤ (1 / 2) / 1536 := by linarith
        _ ≤ 1 / 6 := by norm_num
    linarith
  · have hstep : ε / 1536 / Real.sqrt (Fintype.card V) ≤
        ε * (G.diam : ℝ) / (32 * (Fintype.card V : ℝ)) := by
      have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
      have hsq_sq : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) = Fintype.card V :=
        Real.mul_self_sqrt hn_pos.le
      have hdg : (Fintype.card V : ℝ) / 48 ≤ (G.diam : ℝ) * Real.sqrt (Fintype.card V) := by
        have hmul := mul_le_mul_of_nonneg_right hdiam_lo hsq_pos.le
        rw [div_mul_eq_mul_div, hsq_sq] at hmul
        exact hmul
      have hmul_ε := mul_le_mul_of_nonneg_left hdg hε.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show ε / 1536 * (32 * (Fintype.card V : ℝ)) = ε * ((Fintype.card V : ℝ) / 48) by
        ring, show ε * (G.diam : ℝ) * Real.sqrt (Fintype.card V) =
        ε * ((G.diam : ℝ) * Real.sqrt (Fintype.card V)) by ring]
    linarith

/-- Under the geodesic cardinality natural condition `ε diam(G) ≤ |P'|, |N'|` with `ε > 0`,
an extremal graph on `|V| ≥ 2` satisfies `√|V| / 48 ≤ diam(G) ≤ (128 / ε^2) √|V|` (corrected
from the double-counted constant `64 / ε^2`), and on `|V| ≥ 3` satisfies
`2 - 16 / √|V| ≤ ∂_n^L(G) ≤ 2 - (ε^2 / 384) / √|V|`. -/
theorem IsExtremalNormDistLap.bounds_of_cond2 [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsExtremalNormDistLap) (hcard : 2 ≤ Fintype.card V) {P N P' N' : Finset V}
    (hgeom : IsGeodesicSignPartition G P N P' N') {y₀ : V → ℝ}
    (hfeas : IsSignFeasible P N y₀)
    (heig : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y₀) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y₀))
    {ε : ℝ} (hε : 0 < ε) (hP' : ε * (G.diam : ℝ) ≤ P'.card) (hN' : ε * (G.diam : ℝ) ≤ N'.card) :
    (Real.sqrt (Fintype.card V) / 48 ≤ (G.diam : ℝ) ∧
        (G.diam : ℝ) ≤ 128 / ε ^ 2 * Real.sqrt (Fintype.card V)) ∧
      (3 ≤ Fintype.card V →
        2 - 16 / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius ∧
          G.normDistLapSpectralRadius ≤ 2 - ε ^ 2 / 384 / Real.sqrt (Fintype.card V)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hy₀_ne : y₀ ≠ 0 := hfeas.1
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy₀_ne
  have hysq_pos : 0 < ∑ v : V, y₀ v ^ 2 :=
    lt_of_lt_of_le (sq_pos_iff.mpr hv₀) <|
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v₀)
  have hdiam_pos : (0 : ℝ) < G.diam := Nat.cast_pos.mpr hG.1.diam_pos
  have hdiam1 : (1 : ℝ) ≤ G.diam := Nat.one_le_cast.mpr hG.1.diam_pos
  have hsum_card : (P'.card : ℝ) + N'.card = (G.diam : ℝ) + 1 := by
    exact_mod_cast hgeom.card_add_card
  have hε_le : ε ≤ 1 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Fintype.card V))
  have hsq_ge1 : 1 ≤ Real.sqrt (Fintype.card V) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
  have hlo : 2 - 16 / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius := by
    rw [hG.2]; exact two_sub_maxNormDistLapSpectralRadius_le hcard
  have hdiam_lo := IsExtremalNormDistLap.sqrt_card_div_le_diam hG hcard
  rcases le_or_gt (G.diam : ℝ) (1 / ε) with hdiam_small | hdiam_big
  · have hdiam_up : (G.diam : ℝ) ≤ 128 / ε ^ 2 * Real.sqrt (Fintype.card V) := by
      have h1 : 1 / ε ≤ 128 / ε ^ 2 := by
        rw [div_le_div_iff₀ hε (sq_pos_of_pos hε)]; nlinarith
      nlinarith
    refine ⟨⟨hdiam_lo, hdiam_up⟩, fun hcard3 ↦ ⟨hlo, ?_⟩⟩
    have hup := IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_diam hG hcard3
    have hinv : ε / 3 ≤ 1 / (3 * (G.diam : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc ε * (3 * (G.diam : ℝ)) = 3 * (ε * (G.diam : ℝ)) := by ring
        _ ≤ 3 * 1 := by nlinarith [(le_div_iff₀' hε).mp hdiam_small]
        _ = 1 * 3 := by ring
    have htiny : ε ^ 2 / 384 / Real.sqrt (Fintype.card V) ≤ ε / 3 := by
      calc ε ^ 2 / 384 / Real.sqrt (Fintype.card V)
          ≤ ε ^ 2 / 384 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsq_ge1
        _ ≤ (ε * 1) / 384 := by nlinarith [mul_le_mul_of_nonneg_left hε_le hε.le]
        _ ≤ ε / 3 := by linarith
    linarith
  · have h1lt : (1 : ℝ) < ε * (G.diam : ℝ) := (div_lt_iff₀' hε).mp hdiam_big
    have hP'_ge2 : 2 ≤ P'.card := by
      by_contra hlt
      have hcast : (P'.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : P'.card ≤ 1)
      linarith
    have hN'_ge2 : 2 ≤ N'.card := by
      by_contra hlt
      have hcast : (N'.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : N'.card ≤ 1)
      linarith
    have hP'_ne : P'.card ≠ 1 := by omega
    have hN'_ne : N'.card ≠ 1 := by omega
    have hobj0 := Connected.obj0_eq_two_sub_spectralRadius hG.1 hy₀_ne heig
    have hobj3 := (Connected.obj3_le_obj2 hG.1 hgeom hP'_ne hN'_ne hfeas).trans
      ((obj2_le_obj0 G hgeom.1 y₀).trans_eq hobj0)
    have hden_le := Connected.sum_sq_mul_transmission_le_card_mul_diam hG.1 Finset.univ y₀
    have hden_pos := Connected.sum_sq_mul_transmission_pos hG.1 hy₀_ne
    have hsum_sq : ∑ v ∈ P, y₀ v ^ 2 + ∑ v ∈ N, y₀ v ^ 2 = ∑ v : V, y₀ v ^ 2 :=
      hgeom.1.sum_add_sum (fun v ↦ y₀ v ^ 2)
    have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hnum_ge : ε ^ 2 * (G.diam : ℝ) ^ 2 / 8 * ∑ v : V, y₀ v ^ 2 ≤
        ∑ u ∈ P, ((P'.card : ℝ) ^ 2 / 8) * y₀ u ^ 2 +
          ∑ u ∈ N, ((N'.card : ℝ) ^ 2 / 8) * y₀ u ^ 2 := by
      have hP_sq : ε ^ 2 * (G.diam : ℝ) ^ 2 / 8 ≤ (P'.card : ℝ) ^ 2 / 8 := by nlinarith
      have hN_sq : ε ^ 2 * (G.diam : ℝ) ^ 2 / 8 ≤ (N'.card : ℝ) ^ 2 / 8 := by nlinarith
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hP_nonneg : 0 ≤ ∑ u ∈ P, y₀ u ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hN_nonneg : 0 ≤ ∑ u ∈ N, y₀ u ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hP_sq hP_nonneg,
        mul_le_mul_of_nonneg_right hN_sq hN_nonneg]
    have hgap : ε ^ 2 * (G.diam : ℝ) / (8 * (Fintype.card V : ℝ)) ≤
        2 - G.normDistLapSpectralRadius := by
      have hstep : ε ^ 2 * (G.diam : ℝ) / (8 * (Fintype.card V : ℝ)) ≤ obj3 G P N P' N' y₀ := by
        rw [obj3_def, le_div_iff₀ hden_pos]
        have hmul : ε ^ 2 * (G.diam : ℝ) / (8 * (Fintype.card V : ℝ)) *
            ((Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y₀ v ^ 2) =
            ε ^ 2 * (G.diam : ℝ) ^ 2 / 8 * ∑ v : V, y₀ v ^ 2 := by
          field_simp [hn_pos.ne']
        have hleft : ε ^ 2 * (G.diam : ℝ) / (8 * (Fintype.card V : ℝ)) *
            ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ) ≤
            ε ^ 2 * (G.diam : ℝ) / (8 * (Fintype.card V : ℝ)) *
              ((Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y₀ v ^ 2) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        linarith
      exact hstep.trans hobj3
    have hdiam_up : (G.diam : ℝ) ≤ 128 / ε ^ 2 * Real.sqrt (Fintype.card V) := by
      have hcomb : ε ^ 2 * (G.diam : ℝ) / (8 * (Fintype.card V : ℝ)) ≤
          16 / Real.sqrt (Fintype.card V) := hgap.trans (by linarith)
      rw [div_le_div_iff₀ (by positivity) hsq_pos] at hcomb
      have hsq_sq : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) = Fintype.card V :=
        Real.mul_self_sqrt hn_pos.le
      have hmul_sq : ((G.diam : ℝ) * ε ^ 2) * Real.sqrt (Fintype.card V) ≤
          (128 * Real.sqrt (Fintype.card V)) * Real.sqrt (Fintype.card V) := by
        have hlhs : ((G.diam : ℝ) * ε ^ 2) * Real.sqrt (Fintype.card V) =
            ε ^ 2 * (G.diam : ℝ) * Real.sqrt (Fintype.card V) := by ring
        have hrhs : (128 * Real.sqrt (Fintype.card V)) * Real.sqrt (Fintype.card V) =
            16 * (8 * (Fintype.card V : ℝ)) := by
          calc (128 * Real.sqrt (Fintype.card V)) * Real.sqrt (Fintype.card V)
              = 128 * (Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V)) := by ring
            _ = 16 * (8 * (Fintype.card V : ℝ)) := by rw [hsq_sq]; ring
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hε)]
      exact le_of_mul_le_mul_right hmul_sq hsq_pos
    refine ⟨⟨hdiam_lo, hdiam_up⟩, fun _ ↦ ⟨hlo, ?_⟩⟩
    have hstep : ε ^ 2 / 384 / Real.sqrt (Fintype.card V) ≤
        ε ^ 2 * (G.diam : ℝ) / (8 * (Fintype.card V : ℝ)) := by
      have hsq_sq : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) = Fintype.card V :=
        Real.mul_self_sqrt hn_pos.le
      have hdg : (Fintype.card V : ℝ) / 48 ≤ (G.diam : ℝ) * Real.sqrt (Fintype.card V) := by
        have hmul := mul_le_mul_of_nonneg_right hdiam_lo hsq_pos.le
        rw [div_mul_eq_mul_div, hsq_sq] at hmul
        exact hmul
      have hmul_ε := mul_le_mul_of_nonneg_left hdg (sq_nonneg ε)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show ε ^ 2 / 384 * (8 * (Fintype.card V : ℝ)) =
        ε ^ 2 * ((Fintype.card V : ℝ) / 48) by ring,
        show ε ^ 2 * (G.diam : ℝ) * Real.sqrt (Fintype.card V) =
        ε ^ 2 * ((G.diam : ℝ) * Real.sqrt (Fintype.card V)) by ring]
    linarith

/-- Spectral upper bound under the partial transmission balance condition
`ε Tr_G(v) ≤ t_P(v), t_N(v)` and `c / √|V| ≤ ε` for any connected graph on `|V| ≥ 2` vertices. -/
theorem Connected.normDistLapSpectralRadius_le_of_cond3 [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {P N : Finset V} (hPN : IsSignPartition P N)
    {y₀ : V → ℝ} (hfeas : IsSignFeasible P N y₀)
    (heig : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y₀) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y₀))
    {c ε : ℝ} (hc : c / Real.sqrt (Fintype.card V) ≤ ε)
    (hP_tr : ∀ v : V, ε * (G.transmission v : ℝ) ≤ subTransmission G P v)
    (hN_tr : ∀ v : V, ε * (G.transmission v : ℝ) ≤ subTransmission G N v) :
    G.normDistLapSpectralRadius ≤ 2 - c / Real.sqrt (Fintype.card V) := by
  have hy₀_ne : y₀ ≠ 0 := hfeas.1
  have hobj0 := Connected.obj0_eq_two_sub_spectralRadius hG hy₀_ne heig
  have hobj2_le := (obj2_le_obj0 G hPN y₀).trans_eq hobj0
  have hden_pos := Connected.sum_sq_mul_transmission_pos hG hy₀_ne
  have hsum_ge : ∀ (S : Finset V) (hS : (∀ u ∈ S, 0 ≤ y₀ u) ∨ (∀ u ∈ S, y₀ u ≤ 0)),
      2 * ∑ u ∈ S, (subTransmission G S u : ℝ) * y₀ u ^ 2 ≤
        ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * (y₀ u + y₀ v) ^ 2 := by
    intro S hS
    have hterm : ∀ u ∈ S, ∀ v ∈ S,
        (G.dist u v : ℝ) * (y₀ u ^ 2 + y₀ v ^ 2) ≤ (G.dist u v : ℝ) * (y₀ u + y₀ v) ^ 2 := by
      intro u hu v hv
      have hmul : 0 ≤ y₀ u * y₀ v := by
        rcases hS with hp | hn
        · exact mul_nonneg (hp u hu) (hp v hv)
        · exact mul_nonneg_of_nonpos_of_nonpos (hn u hu) (hn v hv)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith [show (y₀ u + y₀ v) ^ 2 = y₀ u ^ 2 + y₀ v ^ 2 + 2 * (y₀ u * y₀ v) by ring]
    have h1 : ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y₀ v ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y₀ u ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [G.dist_comm]
    have h2 : ∑ u ∈ S, (subTransmission G S u : ℝ) * y₀ u ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y₀ u ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ by rw [subTransmission_def, Nat.cast_sum, Finset.sum_mul]
    calc 2 * ∑ u ∈ S, (subTransmission G S u : ℝ) * y₀ u ^ 2
        = ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y₀ u ^ 2 +
            ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * y₀ v ^ 2 := by rw [h1, h2, two_mul]
      _ = ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * (y₀ u ^ 2 + y₀ v ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ ≤ ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * (y₀ u + y₀ v) ^ 2 :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm u hu v hv
  have hP_ge := hsum_ge P (Or.inl hfeas.2.1)
  have hN_ge := hsum_ge N (Or.inr hfeas.2.2)
  have htr_P : ε * ∑ u ∈ P, y₀ u ^ 2 * (G.transmission u : ℝ) ≤
      ∑ u ∈ P, (subTransmission G P u : ℝ) * y₀ u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have := hP_tr u
    nlinarith [sq_nonneg (y₀ u)]
  have htr_N : ε * ∑ u ∈ N, y₀ u ^ 2 * (G.transmission u : ℝ) ≤
      ∑ u ∈ N, (subTransmission G N u : ℝ) * y₀ u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have := hN_tr u
    nlinarith [sq_nonneg (y₀ u)]
  have htot := hPN.sum_add_sum (fun v ↦ y₀ v ^ 2 * (G.transmission v : ℝ))
  have hε_le : ε ≤ obj2 G P N y₀ := by
    rw [obj2_def, le_div_iff₀ hden_pos]
    have hadd : ε * ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ) =
        ε * ∑ u ∈ P, y₀ u ^ 2 * (G.transmission u : ℝ) +
          ε * ∑ u ∈ N, y₀ u ^ 2 * (G.transmission u : ℝ) := by
      rw [← htot, mul_add]
    linarith
  linarith

/-- Two-sided diameter and spectral radius bounds under the partial transmission balance natural
condition (`c / √|V| ≤ ε`), combining `Connected.normDistLapSpectralRadius_le_of_cond3` with
`IsExtremalNormDistLap.diam_le_sqrt_card` (`≤ 1536 √|V|`). -/
theorem IsExtremalNormDistLap.bounds_of_cond3 [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsExtremalNormDistLap) (hcard : 2 ≤ Fintype.card V) {P N : Finset V}
    (hPN : IsSignPartition P N) {y₀ : V → ℝ} (hfeas : IsSignFeasible P N y₀)
    (heig : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y₀) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y₀))
    {c ε : ℝ} (hc : c / Real.sqrt (Fintype.card V) ≤ ε)
    (hP_tr : ∀ v : V, ε * (G.transmission v : ℝ) ≤ subTransmission G P v)
    (hN_tr : ∀ v : V, ε * (G.transmission v : ℝ) ≤ subTransmission G N v) :
    (Real.sqrt (Fintype.card V) / 48 ≤ (G.diam : ℝ) ∧
        (G.diam : ℝ) ≤ 1536 * Real.sqrt (Fintype.card V)) ∧
      (2 - 16 / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius ∧
        G.normDistLapSpectralRadius ≤ 2 - c / Real.sqrt (Fintype.card V)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hlo : 2 - 16 / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius := by
    rw [hG.2]; exact two_sub_maxNormDistLapSpectralRadius_le hcard
  exact ⟨⟨IsExtremalNormDistLap.sqrt_card_div_le_diam hG hcard,
      IsExtremalNormDistLap.diam_le_sqrt_card hG hcard⟩,
    ⟨hlo, Connected.normDistLapSpectralRadius_le_of_cond3 hG.1 hPN hfeas heig hc hP_tr hN_tr⟩⟩

private lemma two_sub_isExtremal_isBigO (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (hG : ∀ᶠ n in atTop, (G n).IsExtremalNormDistLap) :
    (fun n : ℕ ↦ 2 - (G n).normDistLapSpectralRadius) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound 16 ((hG.and (eventually_ge_atTop 2)).mono fun n ⟨hGn, hn⟩ ↦ ?_)
  have hlo : 2 - 16 / Real.sqrt n ≤ (G n).normDistLapSpectralRadius := by
    rw [hGn.2]; simpa only [Fintype.card_fin] using two_sub_maxNormDistLapSpectralRadius_le hn
  have h1 : 0 ≤ 2 - (G n).normDistLapSpectralRadius :=
    sub_nonneg.mpr (G n).normDistLapSpectralRadius_le_two
  have h2 : (0 : ℝ) ≤ 1 / Real.sqrt n := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  linarith [show (16 : ℝ) * (1 / Real.sqrt n) = 16 / Real.sqrt n by ring]

private lemma two_sub_isBigOmega_of_eventually (G : ∀ n : ℕ, SimpleGraph (Fin n)) {c : ℝ}
    (hc : 0 < c) (hup : ∀ᶠ n in atTop, (G n).normDistLapSpectralRadius ≤ 2 - c / Real.sqrt n) :
    (fun n : ℕ ↦ 2 - (G n).normDistLapSpectralRadius) =Ω[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) := by
  rw [isBigOmega_iff_pos]
  refine ⟨c, hc, hup.mono fun n hle ↦ ?_⟩
  have h1 : 0 ≤ 2 - (G n).normDistLapSpectralRadius :=
    sub_nonneg.mpr (G n).normDistLapSpectralRadius_le_two
  have hsq : (0 : ℝ) ≤ 1 / Real.sqrt n := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg hsq]
  linarith [show c * (1 / Real.sqrt n) = c / Real.sqrt n by ring]

/-- Asymptotic `=Θ[atTop]` diameter and spectral radius bounds for any eventually extremal
family satisfying the uniform `ℓ²` mass natural condition with a fixed `ε > 0`. -/
theorem isTheta_diam_and_spectralRadius_of_cond1 (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (ε : ℝ) (hε : 0 < ε)
    (hcond : ∀ᶠ n in atTop, (G n).IsExtremalNormDistLap ∧
      ∃ (P N P' N' : Finset (Fin n)) (y₀ : Fin n → ℝ),
        IsGeodesicSignPartition (G n) P N P' N' ∧ IsSignFeasible P N y₀ ∧
        (G n).normDistLapMatrix *ᵥ ((G n).sqrtTransmissionMatrix *ᵥ y₀) =
          (G n).normDistLapSpectralRadius • ((G n).sqrtTransmissionMatrix *ᵥ y₀) ∧
        (ε * ∑ v : Fin n, y₀ v ^ 2 ≤ ∑ v ∈ P, y₀ v ^ 2) ∧
        (ε * ∑ v : Fin n, y₀ v ^ 2 ≤ ∑ v ∈ N, y₀ v ^ 2)) :
    (fun n : ℕ ↦ ((G n).diam : ℝ)) =Θ[atTop] (fun n : ℕ ↦ Real.sqrt n) ∧
      (fun n : ℕ ↦ 2 - (G n).normDistLapSpectralRadius) =Θ[atTop]
        (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) := by
  constructor
  · refine ⟨Asymptotics.IsBigO.of_bound (512 / ε)
        ((hcond.and (eventually_ge_atTop 2)).mono fun n ⟨⟨hG, P, N, P', N', y₀, hgeom, hfeas, heig,
          hP, hN⟩, hn⟩ ↦ ?_),
      isBigOmega_sqrt_diam_of_isExtremalNormDistLap G (hcond.mono fun _ h ↦ h.1)⟩
    have h1 := (IsExtremalNormDistLap.bounds_of_cond1 hG (by simp [hn]) hgeom hfeas heig hε
      hP hN).1.2
    simp only [Fintype.card_fin] at h1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact h1
  · refine ⟨two_sub_isExtremal_isBigO G (hcond.mono fun _ h ↦ h.1),
      two_sub_isBigOmega_of_eventually G (c := ε / 1536) (by positivity)
        ((hcond.and (eventually_ge_atTop 3)).mono fun n
          ⟨⟨hG, P, N, P', N', y₀, hgeom, hfeas, heig, hP, hN⟩, hn⟩ ↦ ?_)⟩
    simpa only [Fintype.card_fin] using
      ((IsExtremalNormDistLap.bounds_of_cond1 hG (by simp; omega) hgeom hfeas heig hε hP hN).2
        (by simp [hn])).2

/-- Asymptotic `=Θ[atTop]` diameter and spectral radius bounds for any eventually extremal
family satisfying the geodesic cardinality natural condition with a fixed `ε > 0`. -/
theorem isTheta_diam_and_spectralRadius_of_cond2 (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (ε : ℝ) (hε : 0 < ε)
    (hcond : ∀ᶠ n in atTop, (G n).IsExtremalNormDistLap ∧
      ∃ (P N P' N' : Finset (Fin n)) (y₀ : Fin n → ℝ),
        IsGeodesicSignPartition (G n) P N P' N' ∧ IsSignFeasible P N y₀ ∧
        (G n).normDistLapMatrix *ᵥ ((G n).sqrtTransmissionMatrix *ᵥ y₀) =
          (G n).normDistLapSpectralRadius • ((G n).sqrtTransmissionMatrix *ᵥ y₀) ∧
        ε * ((G n).diam : ℝ) ≤ P'.card ∧ ε * ((G n).diam : ℝ) ≤ N'.card) :
    (fun n : ℕ ↦ ((G n).diam : ℝ)) =Θ[atTop] (fun n : ℕ ↦ Real.sqrt n) ∧
      (fun n : ℕ ↦ 2 - (G n).normDistLapSpectralRadius) =Θ[atTop]
        (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) := by
  constructor
  · refine ⟨Asymptotics.IsBigO.of_bound (128 / ε ^ 2)
        ((hcond.and (eventually_ge_atTop 2)).mono fun n ⟨⟨hG, P, N, P', N', y₀, hgeom, hfeas, heig,
          hP', hN'⟩, hn⟩ ↦ ?_),
      isBigOmega_sqrt_diam_of_isExtremalNormDistLap G (hcond.mono fun _ h ↦ h.1)⟩
    have h1 := (IsExtremalNormDistLap.bounds_of_cond2 hG (by simp [hn]) hgeom hfeas heig hε
      hP' hN').1.2
    simp only [Fintype.card_fin] at h1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact h1
  · refine ⟨two_sub_isExtremal_isBigO G (hcond.mono fun _ h ↦ h.1),
      two_sub_isBigOmega_of_eventually G (c := ε ^ 2 / 384) (by positivity)
        ((hcond.and (eventually_ge_atTop 3)).mono fun n
          ⟨⟨hG, P, N, P', N', y₀, hgeom, hfeas, heig, hP', hN'⟩, hn⟩ ↦ ?_)⟩
    simpa only [Fintype.card_fin] using
      ((IsExtremalNormDistLap.bounds_of_cond2 hG (by simp; omega) hgeom hfeas heig hε hP' hN').2
        (by simp [hn])).2

/-- Asymptotic `=Θ[atTop]` diameter and spectral radius bounds for any eventually extremal
family satisfying the partial transmission natural condition with `c / √n ≤ ε`. -/
theorem isTheta_diam_and_spectralRadius_of_cond3 (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (c : ℝ) (hc_pos : 0 < c)
    (hcond : ∀ᶠ n in atTop, (G n).IsExtremalNormDistLap ∧
      ∃ (P N : Finset (Fin n)) (y₀ : Fin n → ℝ) (ε : ℝ),
        IsSignPartition P N ∧ IsSignFeasible P N y₀ ∧
        (G n).normDistLapMatrix *ᵥ ((G n).sqrtTransmissionMatrix *ᵥ y₀) =
          (G n).normDistLapSpectralRadius • ((G n).sqrtTransmissionMatrix *ᵥ y₀) ∧
        c / Real.sqrt n ≤ ε ∧
        (∀ v : Fin n, ε * ((G n).transmission v : ℝ) ≤ subTransmission (G n) P v) ∧
        (∀ v : Fin n, ε * ((G n).transmission v : ℝ) ≤ subTransmission (G n) N v)) :
    (fun n : ℕ ↦ ((G n).diam : ℝ)) =Θ[atTop] (fun n : ℕ ↦ Real.sqrt n) ∧
      (fun n : ℕ ↦ 2 - (G n).normDistLapSpectralRadius) =Θ[atTop]
        (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) := by
  refine ⟨isTheta_sqrt_diam_of_isExtremalNormDistLap G (hcond.mono fun _ h ↦ h.1),
    two_sub_isExtremal_isBigO G (hcond.mono fun _ h ↦ h.1),
    two_sub_isBigOmega_of_eventually G (c := c) hc_pos
      ((hcond.and (eventually_ge_atTop 2)).mono fun n
        ⟨⟨hG, P, N, y₀, ε, hPN, hfeas, heig, hε, hPtr, hNtr⟩, hn⟩ ↦ ?_)⟩
  simpa only [Fintype.card_fin] using
    (IsExtremalNormDistLap.bounds_of_cond3 hG (by simp [hn]) hPN hfeas heig
      (by simpa only [Fintype.card_fin] using hε) hPtr hNtr).2.2

end NaturalConditions

end Papers.arxiv_2302_11459
