module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junkai Zhang, Tharmalingam Ratnarajah,
   "Performance Analysis of In-Band-Full-Duplex Multi-Cell Wideband IAB Networks",
   arXiv:2305.04615 (v1), https://arxiv.org/abs/2305.04615, DOI:
   https://doi.org/10.1109/ACCESS.2024.3382719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Quantized UPA Steering Vectors and Inter-Cell Beamforming Gain

This module formalizes Proposition 1 (`\label{BFpenlty}`, Eqs. 9–10) and the virtual uniform
planar array (UPA) steering quantization model from Section II-C.3 of `arXiv:2305.04615v1`.

## Main declarations

- `Papers.«arxiv-2305.04615».virtualAzimuth`, `virtualElevation`, `quantizedAzimuthGrid`,
  `quantizedElevationGrid`: virtual AoD/AoA quantization grids on `Fin N_x` and `Fin N_y`.
- `Papers.«arxiv-2305.04615».sidelobeGainOneMismatch`, `sidelobeGainBothMismatch`,
  `steeringInnerGain`: three-state beamforming inner product with sidelobe gains (Eq. 10).
- `Papers.«arxiv-2305.04615».angleMatchProb`, `angleBothMismatchProb`, `angleOneMismatchProb`:
  exact uniform-quantization match probabilities on `Fin N_x × Fin N_y` summing to `1`.
- `Papers.«arxiv-2305.04615».intercellBeamGainVal`, `intercellBeamGainProb`,
  `intercellBeamGainProb_sum_eq_one`: exact discrete distribution of the inter-cell beamforming
  gain `p_BF(N_T^i, N_R^j, N_i)` over `(rxState, p, q)` with total probability `1` (Eq. 9).

## Source correspondence

- `access.tex` Section II-C.3: virtual UPA angles and quantized grid.
- `access.tex` Section IV-A, Proposition 1, Eqs. (9)–(10): inter-cell beamforming gain
  distribution including sidelobe gains.
-/

public section

namespace Papers.arxiv_2305_04615

open Finset BigOperators Real

/-! ### Virtual UPA Quantization and Three-State Steering Inner Product (Section II-C.3, Eq. 10) -/

/-- Virtual azimuth angle `θ̄ = π * cos θ * cos φ` (`access.tex` Section II-C.3). -/
noncomputable def virtualAzimuth (theta phi : ℝ) : ℝ :=
  Real.pi * Real.cos theta * Real.cos phi

/-- Virtual elevation angle `φ̄ = π * sin θ * cos φ` (`access.tex` Section II-C.3). -/
noncomputable def virtualElevation (theta phi : ℝ) : ℝ :=
  Real.pi * Real.sin theta * Real.cos phi

/-- Quantized virtual azimuth angle `-π + 2 * π * k / N_x` for `k < N_x` (`access.tex`
Section II-C.3). -/
noncomputable def quantizedAzimuthGrid (nx : ℕ) (k : Fin nx) : ℝ :=
  -Real.pi + 2 * Real.pi * (k : ℝ) / (nx : ℝ)

/-- Quantized virtual elevation angle `π * l / N_y` for `l < N_y` (`access.tex`
Section II-C.3). -/
noncomputable def quantizedElevationGrid (ny : ℕ) (l : Fin ny) : ℝ :=
  Real.pi * (l : ℝ) / (ny : ℝ)

theorem quantizedAzimuthGrid_injective {nx : ℕ} (hnx : 0 < nx) :
    Function.Injective (quantizedAzimuthGrid nx) := by
  intro k₁ k₂ h
  have hnx_pos : (0 : ℝ) < (nx : ℝ) := Nat.cast_pos.mpr hnx
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [quantizedAzimuthGrid] at h
  have h2 : 2 * Real.pi * (k₁ : ℝ) / (nx : ℝ) = 2 * Real.pi * (k₂ : ℝ) / (nx : ℝ) :=
    add_left_cancel h
  have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by
    field_simp [hpi, hnx_pos.ne'] at h2
    exact h2
  exact Fin.ext (Nat.cast_injective hcast)

theorem quantizedElevationGrid_injective {ny : ℕ} (hny : 0 < ny) :
    Function.Injective (quantizedElevationGrid ny) := by
  intro l₁ l₂ h
  have hny_pos : (0 : ℝ) < (ny : ℝ) := Nat.cast_pos.mpr hny
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [quantizedElevationGrid] at h
  have hcast : (l₁ : ℝ) = (l₂ : ℝ) := by
    field_simp [hpi, hny_pos.ne'] at h
    exact h
  exact Fin.ext (Nat.cast_injective hcast)

/-- Constant `c_0 = 0.244` used in the UPA sidelobe gain formula (`access.tex` Eq. 10). -/
noncomputable def sidelobeAngleConst : ℝ := 244 / 1000

/-- Sidelobe gain when both azimuth and elevation angles mismatch:
`g = 1 / (sin^2(0.244) * N_x * N_y)` (`access.tex` Eq. 10). -/
noncomputable def sidelobeGainBothMismatch (nx ny : ℕ) : ℝ :=
  1 / (Real.sin sidelobeAngleConst ^ 2 * (nx : ℝ) * (ny : ℝ))

/-- Sidelobe gain when exactly one of azimuth or elevation matches:
`ĝ = 1 / (sin(0.244) * N_x)` (`access.tex` Eq. 10). -/
noncomputable def sidelobeGainOneMismatch (nx : ℕ) : ℝ :=
  1 / (Real.sin sidelobeAngleConst * (nx : ℝ))

/-- Three-state UPA inner-product gain `|a^H(θ̄₁, φ̄₁) a(θ̄₂, φ̄₂)|` (`access.tex` Eq. 10). -/
noncomputable def steeringInnerGain (nx ny : ℕ) (theta1 phi1 theta2 phi2 : ℝ) : ℝ :=
  if theta1 = theta2 ∧ phi1 = phi2 then 1
  else if theta1 ≠ theta2 ∧ phi1 ≠ phi2 then sidelobeGainBothMismatch nx ny
  else sidelobeGainOneMismatch nx

theorem steeringInnerGain_pos {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    (theta1 phi1 theta2 phi2 : ℝ) :
    0 < steeringInnerGain nx ny theta1 phi1 theta2 phi2 := by
  have hsin : 0 < Real.sin sidelobeAngleConst := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · norm_num [sidelobeAngleConst]
    · have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      norm_num [sidelobeAngleConst]
      linarith
  rw [steeringInnerGain]
  split_ifs
  · norm_num
  · rw [sidelobeGainBothMismatch]
    have hnx' : (0 : ℝ) < nx := Nat.cast_pos.mpr hnx
    have hny' : (0 : ℝ) < ny := Nat.cast_pos.mpr hny
    positivity
  · rw [sidelobeGainOneMismatch]
    have hnx' : (0 : ℝ) < nx := Nat.cast_pos.mpr hnx
    positivity

/-! ### Uniform Quantized Angle Match Probabilities and Proposition 1 (Eq. 9) -/

/-- Probability that two independent uniformly chosen points on `Fin nx × Fin ny` coincide:
`1 / (nx * ny)`. -/
noncomputable def angleMatchProb (nx ny : ℕ) : ℝ :=
  1 / ((nx : ℝ) * (ny : ℝ))

/-- Probability that two independent uniformly chosen points on `Fin nx × Fin ny` differ in
both coordinates: `1 - 1 / nx - 1 / ny + 1 / (nx * ny)`. -/
noncomputable def angleBothMismatchProb (nx ny : ℕ) : ℝ :=
  1 - 1 / (nx : ℝ) - 1 / (ny : ℝ) + 1 / ((nx : ℝ) * (ny : ℝ))

/-- Probability that two independent uniformly chosen points on `Fin nx × Fin ny` match in
exactly one coordinate: `1 / nx + 1 / ny - 2 / (nx * ny)`. -/
noncomputable def angleOneMismatchProb (nx ny : ℕ) : ℝ :=
  1 / (nx : ℝ) + 1 / (ny : ℝ) - 2 / ((nx : ℝ) * (ny : ℝ))

/-- The three-outcome partition of unity `(p_match + p_both + p_one = 1)` for uniform quantized
angles on a `nx × ny` UPA (`access.tex` Eq. 9). -/
theorem angleMatchProb_add_both_add_one (nx ny : ℕ) :
    angleMatchProb nx ny + angleBothMismatchProb nx ny + angleOneMismatchProb nx ny = 1 := by
  simp only [angleMatchProb, angleBothMismatchProb, angleOneMismatchProb]
  ring

/-- Combinatorial proof that among all `nx * ny` uniform pairs `(k', l')`, the fraction matching
`(k, l)` in both coordinates equals `angleMatchProb nx ny`. -/
theorem card_match_div {nx ny : ℕ} (k : Fin nx) (l : Fin ny) :
    (((Finset.univ : Finset (Fin nx × Fin ny)).filter
      (fun p ↦ p.1 = k ∧ p.2 = l)).card : ℝ) / ((nx : ℝ) * (ny : ℝ)) =
      angleMatchProb nx ny := by
  have hset :
      (Finset.univ : Finset (Fin nx × Fin ny)).filter (fun p ↦ p.1 = k ∧ p.2 = l) = {(k, l)} := by
    ext ⟨a, b⟩
    simp [Prod.ext_iff]
  rw [hset, Finset.card_singleton, Nat.cast_one, angleMatchProb]

/-- Combinatorial proof that among all `nx * ny` uniform pairs `(k', l')`, the fraction differing
from a fixed `(k, l)` in both coordinates equals `angleBothMismatchProb nx ny`. -/
theorem card_bothMismatch_div {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) (k : Fin nx) (l : Fin ny) :
    (((Finset.univ : Finset (Fin nx × Fin ny)).filter
      (fun p ↦ p.1 ≠ k ∧ p.2 ≠ l)).card : ℝ) / ((nx : ℝ) * (ny : ℝ)) =
      angleBothMismatchProb nx ny := by
  have hnx_pos : (0 : ℝ) < nx := Nat.cast_pos.mpr hnx
  have hny_pos : (0 : ℝ) < ny := Nat.cast_pos.mpr hny
  have hset :
      (Finset.univ : Finset (Fin nx × Fin ny)).filter (fun p ↦ p.1 ≠ k ∧ p.2 ≠ l) =
        ((Finset.univ : Finset (Fin nx)).filter (· ≠ k)) ×ˢ
          ((Finset.univ : Finset (Fin ny)).filter (· ≠ l)) := by
    ext ⟨a, b⟩
    simp
  have hk_card : ((Finset.univ : Finset (Fin nx)).filter (· ≠ k)).card = nx - 1 := by
    simp [Finset.filter_ne']
  have hl_card : ((Finset.univ : Finset (Fin ny)).filter (· ≠ l)).card = ny - 1 := by
    simp [Finset.filter_ne']
  rw [hset, Finset.card_product, hk_card, hl_card]
  have hk_cast : ((nx - 1 : ℕ) : ℝ) = (nx : ℝ) - 1 := by
    rw [Nat.cast_sub hnx]
    norm_num
  have hl_cast : ((ny - 1 : ℕ) : ℝ) = (ny : ℝ) - 1 := by
    rw [Nat.cast_sub hny]
    norm_num
  rw [Nat.cast_mul, hk_cast, hl_cast, angleBothMismatchProb]
  field_simp [hnx_pos.ne', hny_pos.ne']
  ring

/-- Combinatorial proof that among all `nx * ny` uniform pairs `(k', l')`, the fraction matching
`(k, l)` in exactly one coordinate equals `angleOneMismatchProb nx ny`. -/
theorem card_oneMismatch_div {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) (k : Fin nx) (l : Fin ny) :
    (((Finset.univ : Finset (Fin nx × Fin ny)).filter
      (fun p ↦ (p.1 = k ∧ p.2 ≠ l) ∨ (p.1 ≠ k ∧ p.2 = l))).card : ℝ) / ((nx : ℝ) * (ny : ℝ)) =
      angleOneMismatchProb nx ny := by
  have hnx_pos : (0 : ℝ) < nx := Nat.cast_pos.mpr hnx
  have hny_pos : (0 : ℝ) < ny := Nat.cast_pos.mpr hny
  have hsplit :
      (Finset.univ : Finset (Fin nx × Fin ny)).filter
        (fun p ↦ (p.1 = k ∧ p.2 ≠ l) ∨ (p.1 ≠ k ∧ p.2 = l)) =
        ({k} ×ˢ ((Finset.univ : Finset (Fin ny)).filter (· ≠ l))) ∪
          (((Finset.univ : Finset (Fin nx)).filter (· ≠ k)) ×ˢ {l}) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, eq_comm]
  have hdisj :
      Disjoint ({k} ×ˢ ((Finset.univ : Finset (Fin ny)).filter (· ≠ l)))
        (((Finset.univ : Finset (Fin nx)).filter (· ≠ k)) ×ˢ {l}) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hab1 hab2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hab1 hab2
    exact hab2.1 hab1.1
  have hk_card : ((Finset.univ : Finset (Fin nx)).filter (· ≠ k)).card = nx - 1 := by
    simp [Finset.filter_ne']
  have hl_card : ((Finset.univ : Finset (Fin ny)).filter (· ≠ l)).card = ny - 1 := by
    simp [Finset.filter_ne']
  have hk_cast : ((nx - 1 : ℕ) : ℝ) = (nx : ℝ) - 1 := by
    rw [Nat.cast_sub hnx]
    norm_num
  have hl_cast : ((ny - 1 : ℕ) : ℝ) = (ny : ℝ) - 1 := by
    rw [Nat.cast_sub hny]
    norm_num
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_singleton, Finset.card_singleton, hk_card, hl_card, one_mul, mul_one,
    Nat.cast_add, hk_cast, hl_cast, angleOneMismatchProb]
  field_simp [hnx_pos.ne', hny_pos.ne']
  ring

theorem angleMatchProb_nonneg (nx ny : ℕ) : 0 ≤ angleMatchProb nx ny := by
  rw [angleMatchProb]
  positivity

theorem angleBothMismatchProb_nonneg {nx ny : ℕ} (hnx : 1 ≤ nx) (hny : 1 ≤ ny) :
    0 ≤ angleBothMismatchProb nx ny := by
  have hnx' : (1 : ℝ) ≤ nx := by exact_mod_cast hnx
  have hny' : (1 : ℝ) ≤ ny := by exact_mod_cast hny
  have hnx_pos : (0 : ℝ) < nx := by linarith
  have hny_pos : (0 : ℝ) < ny := by linarith
  rw [angleBothMismatchProb]
  have hfac : 1 - 1 / (nx : ℝ) - 1 / (ny : ℝ) + 1 / ((nx : ℝ) * (ny : ℝ)) =
      (1 - 1 / (nx : ℝ)) * (1 - 1 / (ny : ℝ)) := by
    field_simp [hnx_pos.ne', hny_pos.ne']
    ring
  rw [hfac]
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one hnx_pos).mpr hnx'))
    (sub_nonneg.mpr ((div_le_one hny_pos).mpr hny'))

theorem angleOneMismatchProb_nonneg {nx ny : ℕ} (hnx : 1 ≤ nx) (hny : 1 ≤ ny) :
    0 ≤ angleOneMismatchProb nx ny := by
  have hnx' : (1 : ℝ) ≤ nx := by exact_mod_cast hnx
  have hny' : (1 : ℝ) ≤ ny := by exact_mod_cast hny
  have hnx_pos : (0 : ℝ) < nx := by linarith
  have hny_pos : (0 : ℝ) < ny := by linarith
  rw [angleOneMismatchProb]
  have hfac : 1 / (nx : ℝ) + 1 / (ny : ℝ) - 2 / ((nx : ℝ) * (ny : ℝ)) =
      (1 / (nx : ℝ)) * (1 - 1 / (ny : ℝ)) + (1 / (ny : ℝ)) * (1 - 1 / (nx : ℝ)) := by
    field_simp [hnx_pos.ne', hny_pos.ne']
    ring
  rw [hfac]
  exact add_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hny_pos).mpr hny')))
    (mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hnx_pos).mpr hnx')))

/-- Receiver steering mismatch classification (`match`, `bothMismatch`, `oneMismatch`) in
Proposition 1 (`access.tex` Eq. 9). -/
inductive RxBeamState
  | matchBoth
  | bothMismatch
  | oneMismatch
  deriving DecidableEq

/-- Finite enumeration of `RxBeamState` without macro-derived `Fintype` metavariables. -/
instance instFintypeRxBeamState : Fintype RxBeamState where
  elems := {.matchBoth, .bothMismatch, .oneMismatch}
  complete s := by cases s <;> simp

/-- Receiver scale factor multiplying `[p + q g_T^2 + (N_i - p - q) ĝ_T^2]` in Proposition 1
(`access.tex` Eq. 9). -/
noncomputable def rxBeamFactor (gR gRHat : ℝ) : RxBeamState → ℝ
  | .matchBoth => 1
  | .bothMismatch => gR ^ 2
  | .oneMismatch => gRHat ^ 2

/-- Receiver probability weight for each `RxBeamState` (`access.tex` Eq. 9). -/
noncomputable def rxBeamStateProb (nRx nRy : ℕ) : RxBeamState → ℝ
  | .matchBoth => angleMatchProb nRx nRy
  | .bothMismatch => angleBothMismatchProb nRx nRy
  | .oneMismatch => angleOneMismatchProb nRx nRy

/-- Value of the inter-cell beamforming gain `p_BF(N_T^i, N_R^j, N_i)` for state `s` and
subarray counts `(p, q)` with `p + q ≤ N_i` (`access.tex` Eq. 9). -/
noncomputable def intercellBeamGainVal (nStreams : ℕ) (gT gTHat gR gRHat : ℝ)
    (s : RxBeamState) (p q : ℕ) : ℝ :=
  rxBeamFactor gR gRHat s *
    ((p : ℝ) + (q : ℝ) * gT ^ 2 + ((nStreams - p - q : ℕ) : ℝ) * gTHat ^ 2)

/-- Exact multinomial probability of `(s, p, q)` in Proposition 1 (`access.tex` Eq. 9), where
`p + q ≤ N_i` is supported on `beamPairs nStreams`. -/
noncomputable def intercellBeamGainProb (nTx nTy nRx nRy nStreams : ℕ)
    (s : RxBeamState) (p q : ℕ) : ℝ :=
  if _ : p + q ≤ nStreams then
    rxBeamStateProb nRx nRy s *
      (Nat.choose nStreams p : ℝ) * (Nat.choose (nStreams - p) q : ℝ) *
        (angleMatchProb nTx nTy) ^ p * (angleBothMismatchProb nTx nTy) ^ q *
        (angleOneMismatchProb nTx nTy) ^ (nStreams - p - q)
  else 0

/-- Support finset of valid `(p, q)` pairs with `p + q ≤ nStreams` for Proposition 1 (`access.tex`
Eq. 9). -/
def beamPairs (nStreams : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (nStreams + 1) ×ˢ Finset.range (nStreams + 1)).filter
    (fun pq ↦ pq.1 + pq.2 ≤ nStreams)

theorem mem_beamPairs_iff {nStreams p q : ℕ} :
    (p, q) ∈ beamPairs nStreams ↔ p + q ≤ nStreams := by
  simp only [beamPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; refine ⟨⟨by omega, by omega⟩, h⟩

/-- Multinomial summation identity for the transmitter subarray counts `(p, q)` with
`p + q ≤ N_i`:
`∑_{p+q ≤ N_i} C_{N_i}^p C_{N_i-p}^q p_1^p p_2^q p_3^{N_i-p-q} = (p_1 + p_2 + p_3)^{N_i}`. -/
private theorem sum_trinomial (n : ℕ) (a b c : ℝ) :
    ∑ pq ∈ beamPairs n,
      (Nat.choose n pq.1 : ℝ) * (Nat.choose (n - pq.1) pq.2 : ℝ) *
        a ^ pq.1 * b ^ pq.2 * c ^ (n - pq.1 - pq.2) =
      (a + b + c) ^ n := by
  let emb (p : ℕ) : ℕ ↪ ℕ × ℕ :=
    ⟨fun q ↦ (p, q), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hemb : ∀ p q, emb p q = (p, q) := fun _ _ ↦ rfl
  have hsigma :
      beamPairs n =
        (Finset.range (n + 1)).biUnion (fun p ↦ (Finset.range (n - p + 1)).map (emb p)) := by
    ext ⟨p, q⟩
    simp only [mem_beamPairs_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, hemb,
      Prod.ext_iff]
    constructor
    · intro hpq
      exact ⟨p, by omega, q, by omega, rfl, rfl⟩
    · rintro ⟨p', _, q', hq', rfl, rfl⟩
      omega
  have hdisj :
      ∀ p₁ ∈ Finset.range (n + 1), ∀ p₂ ∈ Finset.range (n + 1), p₁ ≠ p₂ →
        Disjoint ((Finset.range (n - p₁ + 1)).map (emb p₁))
          ((Finset.range (n - p₂ + 1)).map (emb p₂)) := by
    intro p₁ _ p₂ _ hne
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hx1 hx2
    simp only [Finset.mem_map, hemb, Prod.ext_iff] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl, _⟩
    rcases hx2 with ⟨_, _, hEq, _⟩
    exact hne hEq.symm
  have hsplit :
      (∑ pq ∈ beamPairs n,
        (Nat.choose n pq.1 : ℝ) * (Nat.choose (n - pq.1) pq.2 : ℝ) *
          a ^ pq.1 * b ^ pq.2 * c ^ (n - pq.1 - pq.2)) =
      ∑ p ∈ Finset.range (n + 1),
        (Nat.choose n p : ℝ) * a ^ p *
          ∑ q ∈ Finset.range (n - p + 1),
            (Nat.choose (n - p) q : ℝ) * b ^ q * c ^ ((n - p) - q) := by
    rw [hsigma, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hemb]
    ring
  rw [hsplit]
  have hinner : ∀ p ∈ Finset.range (n + 1),
      (∑ q ∈ Finset.range (n - p + 1),
        (Nat.choose (n - p) q : ℝ) * b ^ q * c ^ ((n - p) - q)) = (b + c) ^ (n - p) := by
    intro p _
    rw [add_pow]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have houter :
      (∑ p ∈ Finset.range (n + 1),
        (Nat.choose n p : ℝ) * a ^ p *
          ∑ q ∈ Finset.range (n - p + 1),
            (Nat.choose (n - p) q : ℝ) * b ^ q * c ^ ((n - p) - q)) =
      ∑ p ∈ Finset.range (n + 1),
        (Nat.choose n p : ℝ) * a ^ p * (b + c) ^ (n - p) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hinner p hp]
  rw [houter, add_assoc, add_pow]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- **Proposition 1** (`access.tex` Eq. 9): the discrete probabilities of the inter-cell
beamforming gain `p_BF(N_T^i, N_R^j, N_i)` over `(s, p, q)` sum to `1` and are non-negative when
`N_{T,x}, N_{T,y}, N_{R,x}, N_{R,y} ≥ 1`. -/
theorem intercellBeamGainProb_sum_eq_one (nTx nTy nRx nRy nStreams : ℕ) :
    ∑ s : RxBeamState, ∑ pq ∈ beamPairs nStreams,
      intercellBeamGainProb nTx nTy nRx nRy nStreams s pq.1 pq.2 = 1 := by
  have hterm : ∀ s : RxBeamState,
      (∑ pq ∈ beamPairs nStreams,
        intercellBeamGainProb nTx nTy nRx nRy nStreams s pq.1 pq.2) =
      rxBeamStateProb nRx nRy s *
        (angleMatchProb nTx nTy + angleBothMismatchProb nTx nTy + angleOneMismatchProb nTx nTy) ^
          nStreams := by
    intro s
    have hinner :
        (∑ pq ∈ beamPairs nStreams,
          intercellBeamGainProb nTx nTy nRx nRy nStreams s pq.1 pq.2) =
        rxBeamStateProb nRx nRy s *
          ∑ pq ∈ beamPairs nStreams,
            (Nat.choose nStreams pq.1 : ℝ) * (Nat.choose (nStreams - pq.1) pq.2 : ℝ) *
              (angleMatchProb nTx nTy) ^ pq.1 * (angleBothMismatchProb nTx nTy) ^ pq.2 *
              (angleOneMismatchProb nTx nTy) ^ (nStreams - pq.1 - pq.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hpq' : pq.1 + pq.2 ≤ nStreams := mem_beamPairs_iff.mp hpq
      simp only [intercellBeamGainProb, hpq', ↓reduceDIte]
      ring
    rw [hinner, sum_trinomial]
  simp_rw [hterm, angleMatchProb_add_both_add_one, one_pow, mul_one]
  have hcard :
      (Finset.univ : Finset RxBeamState) =
        {.matchBoth, .bothMismatch, .oneMismatch} := by
    ext s; cases s <;> simp
  rw [hcard, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [rxBeamStateProb]
  rw [← add_assoc]
  exact angleMatchProb_add_both_add_one nRx nRy

/-- Nonnegativity of every outcome probability in Proposition 1 (`access.tex` Eq. 9) whenever
transmit and receive UPA dimensions satisfy `N_{T,x}, N_{T,y}, N_{R,x}, N_{R,y} ≥ 1`. -/
theorem intercellBeamGainProb_nonneg {nTx nTy nRx nRy : ℕ} (hTx : 1 ≤ nTx) (hTy : 1 ≤ nTy)
    (hRx : 1 ≤ nRx) (hRy : 1 ≤ nRy) (nStreams : ℕ) (s : RxBeamState) (p q : ℕ) :
    0 ≤ intercellBeamGainProb nTx nTy nRx nRy nStreams s p q := by
  rw [intercellBeamGainProb]
  split_ifs
  · have hrx : 0 ≤ rxBeamStateProb nRx nRy s := by
      cases s <;> simp only [rxBeamStateProb]
      · exact angleMatchProb_nonneg nRx nRy
      · exact angleBothMismatchProb_nonneg hRx hRy
      · exact angleOneMismatchProb_nonneg hRx hRy
    have hp1 : 0 ≤ angleMatchProb nTx nTy := angleMatchProb_nonneg nTx nTy
    have hp2 : 0 ≤ angleBothMismatchProb nTx nTy := angleBothMismatchProb_nonneg hTx hTy
    have hp3 : 0 ≤ angleOneMismatchProb nTx nTy := angleOneMismatchProb_nonneg hTx hTy
    positivity
  · rfl

theorem intercellBeamGainVal_nonneg (nStreams : ℕ) (gT gTHat gR gRHat : ℝ)
    (s : RxBeamState) (p q : ℕ) :
    0 ≤ intercellBeamGainVal nStreams gT gTHat gR gRHat s p q := by
  rw [intercellBeamGainVal]
  have hrx : 0 ≤ rxBeamFactor gR gRHat s := by
    cases s <;> simp only [rxBeamFactor] <;> positivity
  have hinner :
      0 ≤ (p : ℝ) + (q : ℝ) * gT ^ 2 + ((nStreams - p - q : ℕ) : ℝ) * gTHat ^ 2 := by
    positivity
  exact mul_nonneg hrx hinner

end Papers.arxiv_2305_04615
