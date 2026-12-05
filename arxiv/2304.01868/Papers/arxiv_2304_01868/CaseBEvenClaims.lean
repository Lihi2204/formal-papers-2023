module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Berk, Frank Trujillo, "On the
   ergodicity of infinite antisymmetric extensions of symmetric IETs", arXiv:2304.01868,
   https://arxiv.org/abs/2304.01868v1, DOI: https://doi.org/10.4171/jems/1635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01868.Defs

import Papers.arxiv_2304_01868.SymmetricIET

/-!
# Case B (Even Alphabet Size `d ≥ 4`): Claims B1, B2, and Induced Itineraries

Formalizes the geometric and combinatorial estimates in Section 7, Case B (`d = Fintype.card 𝒜`
even, `4 ≤ d`) of Przemysław Berk and Frank Trujillo, *"On the ergodicity of infinite antisymmetric
extensions of symmetric IETs"* (`arXiv:2304.01868v1`, *J. Eur. Math. Soc.*, 2025), under standard
Lean axioms, incorporating the sharp repairs for Notes N3, N4, and N5:

- **Claim B1 (N4 repair)**: `scaleFactor`, `length_lt_three_mul_of_mem_simplexSetEven`,
  `claimB1_scaled_abs_sub_lt_uniform` (`< 7 v α / (120 d^2)` for all `α`), and
  `claimB1_scaled_abs_sub_lt_nonSpecial` (`< v α / (40 d^2)` for non-special `α`).
- **Claim B2 / B3(iii)**: `half_totalLength_mem_Ioo_mid_of_even`,
  `claimB2_eq_center_of_special`, `claimB2_half_close_to_center`.
- **Claim B3 (N3 & N5 repairs)**: `evenPartner`, `evenRigidityTime`,
  `ietMap_ietCenter_evenPartner_dist_lt`, `claimB3_nonSpecial_itinerary`,
  `claimB3_special_zero_itinerary`, `claimB3_special_one_itinerary`,
  `claimB3_special_last_itinerary` (2-step itinerary `[α_d, α₁]` with time `h_{α₁} + h_{α_d}`).

## Source correspondence

- `one-half_v6_essential_one.tex` (`arXiv:2304.01868v1`),
  Section 7, Case B (Claims B1–B3), with the N3–N5 repairs documented under
  `## Formalization Notes` in `Papers/arxiv_2304_01868/README.md`.
-/

public section

namespace Papers.arxiv_2304_01868

open Dynamics Set

/-! ### 1. Scaling Factor, Even Partner, Rigidity Time, and Repaired Claim B1 -/

section ScalingAndClaimB1

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Rescaling factor normalizing `simplexSetEven π` lengths to the common scale `1 / (d - 1)`. -/
noncomputable def scaleFactor (π : PermPair 𝒜) (β : 𝒜) : ℝ :=
  if (π.top β : ℕ) = 0 then 7 / 3 else if (π.top β : ℕ) = 1 then 7 / 4 else 1

lemma scaleFactor_def (π : PermPair 𝒜) (β : 𝒜) :
    scaleFactor π β =
      if (π.top β : ℕ) = 0 then 7 / 3 else if (π.top β : ℕ) = 1 then 7 / 4 else 1 := by rfl

@[simp, grind =]
lemma scaleFactor_of_top_eq_zero {π : PermPair 𝒜} {β : 𝒜} (h : (π.top β : ℕ) = 0) :
    scaleFactor π β = 7 / 3 := by
  rw [scaleFactor_def]; simp [h]

@[simp, grind =]
lemma scaleFactor_of_top_eq_one {π : PermPair 𝒜} {β : 𝒜} (h : (π.top β : ℕ) = 1) :
    scaleFactor π β = 7 / 4 := by
  rw [scaleFactor_def]; simp [h]

lemma scaleFactor_of_top_ne {π : PermPair 𝒜} {β : 𝒜} (h0 : (π.top β : ℕ) ≠ 0)
    (h1 : (π.top β : ℕ) ≠ 1) : scaleFactor π β = 1 := by
  rw [scaleFactor_def]; simp [h0, h1]

lemma one_le_scaleFactor (π : PermPair 𝒜) (β : 𝒜) : 1 ≤ scaleFactor π β := by
  rw [scaleFactor_def]; split_ifs <;> norm_num

lemma scaleFactor_le (π : PermPair 𝒜) (β : 𝒜) : scaleFactor π β ≤ 7 / 3 := by
  rw [scaleFactor_def]; split_ifs <;> norm_num

/-- Partner label `evenPartner π α` for non-special labels `2 ≤ (π.top α : ℕ) < d - 1`: the label
with top index `d - (π.top α : ℕ)` (acting as the identity on special labels). -/
def evenPartner (π : PermPair 𝒜) (α : 𝒜) : 𝒜 :=
  if h : 2 ≤ (π.top α : ℕ) ∧ (π.top α : ℕ) < Fintype.card 𝒜 - 1 then
    π.top.symm ⟨Fintype.card 𝒜 - (π.top α : ℕ), by omega⟩
  else α

lemma evenPartner_def (π : PermPair 𝒜) (α : 𝒜) :
    evenPartner π α =
      if h : 2 ≤ (π.top α : ℕ) ∧ (π.top α : ℕ) < Fintype.card 𝒜 - 1 then
        π.top.symm ⟨Fintype.card 𝒜 - (π.top α : ℕ), by omega⟩
      else α := by rfl

theorem coe_top_evenPartner {π : PermPair 𝒜} {α : 𝒜}
    (h2 : 2 ≤ (π.top α : ℕ)) (hlast : (π.top α : ℕ) < Fintype.card 𝒜 - 1) :
    (π.top (evenPartner π α) : ℕ) = Fintype.card 𝒜 - (π.top α : ℕ) := by
  rw [evenPartner_def]; split_ifs with h
  · simp
  · exact absurd ⟨h2, hlast⟩ h

theorem evenPartner_evenPartner (π : PermPair 𝒜) (α : 𝒜) :
    evenPartner π (evenPartner π α) = α := by
  by_cases h : 2 ≤ (π.top α : ℕ) ∧ (π.top α : ℕ) < Fintype.card 𝒜 - 1
  · have htop := coe_top_evenPartner h.1 h.2
    exact π.top.injective (Fin.ext (by rw [coe_top_evenPartner (by omega) (by omega), htop]; omega))
  · have heq : evenPartner π α = α := by rw [evenPartner_def]; simp [h]
    rw [heq, heq]

theorem evenPartner_eq_self_iff {π : PermPair 𝒜} (hd_even : Even (Fintype.card 𝒜)) {α : 𝒜}
    (h2 : 2 ≤ (π.top α : ℕ)) (hlast : (π.top α : ℕ) < Fintype.card 𝒜 - 1) :
    evenPartner π α = α ↔ (π.top α : ℕ) = Fintype.card 𝒜 / 2 := by
  rcases hd_even with ⟨m, hm⟩
  have htop := coe_top_evenPartner h2 hlast
  exact ⟨fun heq ↦ by rw [heq] at htop; omega,
    fun hmid ↦ π.top.injective (Fin.ext (by rw [htop]; omega))⟩

/-- Repaired rigidity time `evenRigidityTime π ℓ n α` for even alphabet size `d ≥ 4`:
`h_{α₀} + h_{α₁} + 2 h_{α_d}` for `α ∈ {α₀, α₁}`, `h_{α₁} + h_{α_d}` for `α = topRightLabel π`
(Note N5 repair), `h_α` for non-special `α` with `evenPartner π α = α` (Note N3 repair), and
`h_α + h_{evenPartner π α}` otherwise. -/
noncomputable def evenRigidityTime [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (α : 𝒜) :
    ℕ :=
  if (π.top α : ℕ) = 0 ∨ (π.top α : ℕ) = 1 then
    if h2 : 2 ≤ Fintype.card 𝒜 then
      rauzyTowerHeightIter π ℓ n (π.top.symm ⟨0, by omega⟩) +
        rauzyTowerHeightIter π ℓ n (π.top.symm ⟨1, by omega⟩) +
        2 * rauzyTowerHeightIter π ℓ n (topRightLabel π)
    else rauzyTowerHeightIter π ℓ n α
  else if (π.top α : ℕ) = Fintype.card 𝒜 - 1 then
    if h2 : 2 ≤ Fintype.card 𝒜 then
      rauzyTowerHeightIter π ℓ n (π.top.symm ⟨1, by omega⟩) +
        rauzyTowerHeightIter π ℓ n (topRightLabel π)
    else rauzyTowerHeightIter π ℓ n α
  else if (π.top (evenPartner π α) : ℕ) = (π.top α : ℕ) then
    rauzyTowerHeightIter π ℓ n α
  else
    rauzyTowerHeightIter π ℓ n α + rauzyTowerHeightIter π ℓ n (evenPartner π α)

lemma evenRigidityTime_def [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (α : 𝒜) :
    evenRigidityTime π ℓ n α =
      if (π.top α : ℕ) = 0 ∨ (π.top α : ℕ) = 1 then
        if h2 : 2 ≤ Fintype.card 𝒜 then
          rauzyTowerHeightIter π ℓ n (π.top.symm ⟨0, by omega⟩) +
            rauzyTowerHeightIter π ℓ n (π.top.symm ⟨1, by omega⟩) +
            2 * rauzyTowerHeightIter π ℓ n (topRightLabel π)
        else rauzyTowerHeightIter π ℓ n α
      else if (π.top α : ℕ) = Fintype.card 𝒜 - 1 then
        if h2 : 2 ≤ Fintype.card 𝒜 then
          rauzyTowerHeightIter π ℓ n (π.top.symm ⟨1, by omega⟩) +
            rauzyTowerHeightIter π ℓ n (topRightLabel π)
        else rauzyTowerHeightIter π ℓ n α
      else if (π.top (evenPartner π α) : ℕ) = (π.top α : ℕ) then
        rauzyTowerHeightIter π ℓ n α
      else
        rauzyTowerHeightIter π ℓ n α + rauzyTowerHeightIter π ℓ n (evenPartner π α) := by rfl

lemma evenRigidityTime_of_top_eq_zero_or_one [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ)
    {α : 𝒜} (h2 : 2 ≤ Fintype.card 𝒜) (h01 : (π.top α : ℕ) = 0 ∨ (π.top α : ℕ) = 1) :
    evenRigidityTime π ℓ n α =
      rauzyTowerHeightIter π ℓ n (π.top.symm ⟨0, by omega⟩) +
        rauzyTowerHeightIter π ℓ n (π.top.symm ⟨1, by omega⟩) +
        2 * rauzyTowerHeightIter π ℓ n (topRightLabel π) := by
  rw [evenRigidityTime_def]; split_ifs; omega

lemma evenRigidityTime_of_top_eq_last [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ)
    {α : 𝒜} (h4 : 4 ≤ Fintype.card 𝒜) (hlast : (π.top α : ℕ) = Fintype.card 𝒜 - 1) :
    evenRigidityTime π ℓ n α =
      rauzyTowerHeightIter π ℓ n (π.top.symm ⟨1, by omega⟩) +
        rauzyTowerHeightIter π ℓ n (topRightLabel π) := by
  rw [evenRigidityTime_def]; split_ifs <;> omega

lemma evenRigidityTime_of_nonSpecial_eq [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ)
    {α : 𝒜} (h2 : 2 ≤ (π.top α : ℕ)) (hlast : (π.top α : ℕ) < Fintype.card 𝒜 - 1)
    (heq : evenPartner π α = α) :
    evenRigidityTime π ℓ n α = rauzyTowerHeightIter π ℓ n α := by
  have hval := congrArg (fun x ↦ (π.top x : ℕ)) heq
  rw [evenRigidityTime_def]; split_ifs <;> omega

lemma evenRigidityTime_of_nonSpecial_ne [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ)
    {α : 𝒜} (h2 : 2 ≤ (π.top α : ℕ)) (hlast : (π.top α : ℕ) < Fintype.card 𝒜 - 1)
    (hne_p : evenPartner π α ≠ α) :
    evenRigidityTime π ℓ n α =
      rauzyTowerHeightIter π ℓ n α + rauzyTowerHeightIter π ℓ n (evenPartner π α) := by
  have hne : (π.top (evenPartner π α) : ℕ) ≠ (π.top α : ℕ) :=
    fun h ↦ hne_p (π.top.injective (Fin.ext h))
  rw [evenRigidityTime_def]; split_ifs <;> omega

lemma minTowerHeight_le_evenRigidityTime [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ)
    (α : 𝒜) : minTowerHeight n π ℓ ≤ evenRigidityTime π ℓ n α := by
  rw [evenRigidityTime_def]; split_ifs
  · exact (minTowerHeight_le n π ℓ (topRightLabel π)).trans (by omega)
  · exact minTowerHeight_le n π ℓ α
  · exact (minTowerHeight_le n π ℓ (topRightLabel π)).trans (by omega)
  · exact minTowerHeight_le n π ℓ α
  · exact minTowerHeight_le n π ℓ α
  · exact (minTowerHeight_le n π ℓ α).trans (Nat.le_add_right _ _)

private lemma scaled_bounds_of_mem_simplexSetEven [Nonempty 𝒜] {π : PermPair 𝒜}
    (hd4 : 4 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v)
    (hsimp : rvProj v ∈ simplexSetEven π) :
    let d : ℝ := (Fintype.card 𝒜 : ℝ)
    let L : ℝ := ietTotalLength v
    let U : ℝ := L / (d - 1)
    let E : ℝ := L / (100 * d ^ 3)
    0 < L ∧ 0 < U ∧ 0 < E ∧ 1600 * E < U ∧
      (∀ β : 𝒜, U - E < scaleFactor π β * v β ∧ scaleFactor π β * v β < U + E) ∧
      (∀ β : 𝒜, L / d < scaleFactor π β * v β) ∧
      (U - E < v (π.top.symm ⟨0, by omega⟩) + v (π.top.symm ⟨1, by omega⟩) ∧
        v (π.top.symm ⟨0, by omega⟩) + v (π.top.symm ⟨1, by omega⟩) < U + E) ∧
      (∀ α β : 𝒜, v β < 3 * v α) := by
  intro d L U E
  have hL : 0 < L := hv.ietTotalLength_pos
  have hd_ge4 : (4 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd4
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hU : 0 < U := div_pos hL hd1_pos
  have hE : 0 < E := div_pos hL (by positivity)
  have h1600 : 1600 * E < U := by
    rw [show 1600 * E = L * (16 / d ^ 3) by dsimp [E]; ring,
      show U = L * (1 / (d - 1)) by dsimp [U]; ring]
    exact mul_lt_mul_of_pos_left
      ((div_lt_div_iff₀ (by positivity) hd1_pos).mpr (by nlinarith [sq_nonneg d])) hL
  have hbox : rvProj v ∈ openBoxEven π := (mem_simplexSetEven_iff.mp hsimp).1
  rw [openBoxEven_def] at hbox
  rcases hbox with ⟨hrest, h0, h1⟩
  have hUE_sub : U - E = L * (1 / (d - 1) - 1 / (100 * d ^ 3)) := by dsimp [U, E]; ring
  have hUE_add : U + E = L * (1 / (d - 1) + 1 / (100 * d ^ 3)) := by dsimp [U, E]; ring
  have hrv : ∀ β, v β = L * rvProj v β := fun β ↦ by
    rw [rvProj_def, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  have hscaled : ∀ β : 𝒜, U - E < scaleFactor π β * v β ∧ scaleFactor π β * v β < U + E := by
    intro β
    by_cases hp0 : (π.top β : ℕ) = 0
    · obtain ⟨hlo, hhi⟩ := h0 β hp0
      rw [scaleFactor_of_top_eq_zero hp0, hrv β, hUE_sub, hUE_add,
        show (7 / 3 : ℝ) * (L * rvProj v β) = L * ((7 / 3 : ℝ) * rvProj v β) by ring]
      exact ⟨mul_lt_mul_of_pos_left (by dsimp [d]; linarith) hL,
        mul_lt_mul_of_pos_left (by dsimp [d]; linarith) hL⟩
    · by_cases hp1 : (π.top β : ℕ) = 1
      · obtain ⟨hlo, hhi⟩ := h1 β hp1
        rw [scaleFactor_of_top_eq_one hp1, hrv β, hUE_sub, hUE_add,
          show (7 / 4 : ℝ) * (L * rvProj v β) = L * ((7 / 4 : ℝ) * rvProj v β) by ring]
        exact ⟨mul_lt_mul_of_pos_left (by dsimp [d]; linarith) hL,
          mul_lt_mul_of_pos_left (by dsimp [d]; linarith) hL⟩
      · obtain ⟨hlo, hhi⟩ := hrest β hp0 hp1
        rw [scaleFactor_of_top_ne hp0 hp1, one_mul, hrv β, hUE_sub, hUE_add]
        exact ⟨mul_lt_mul_of_pos_left hlo hL, mul_lt_mul_of_pos_left hhi hL⟩
  have hgt_div : ∀ β : 𝒜, L / d < scaleFactor π β * v β := fun β ↦ by
    have hsub : U - L / d = L / (d * (d - 1)) := by
      dsimp [U]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
    have hlt : E < L / (d * (d - 1)) := by
      dsimp [E]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hd3 : d * (d - 1) < 100 * d ^ 3 := by nlinarith [sq_nonneg d]
      exact mul_lt_mul_of_pos_left hd3 hL
    linarith [(hscaled β).1]
  have hsum01 :
      U - E < v (π.top.symm ⟨0, by omega⟩) + v (π.top.symm ⟨1, by omega⟩) ∧
        v (π.top.symm ⟨0, by omega⟩) + v (π.top.symm ⟨1, by omega⟩) < U + E := by
    have hs0 := hscaled (π.top.symm ⟨0, by omega⟩)
    have hs1 := hscaled (π.top.symm ⟨1, by omega⟩)
    rw [scaleFactor_of_top_eq_zero (by simp)] at hs0
    rw [scaleFactor_of_top_eq_one (by simp)] at hs1
    exact ⟨by linarith, by linarith⟩
  have h3 : ∀ α β : 𝒜, v β < 3 * v α := fun α β ↦ by
    have hα_m := mul_le_mul_of_nonneg_right (scaleFactor_le π α) (hv.pos α).le
    have hβ_m : v β ≤ scaleFactor π β * v β := by nlinarith [one_le_scaleFactor π β, hv.pos β]
    linarith [(hscaled α).1, (hscaled β).2]
  exact ⟨hL, hU, hE, h1600, hscaled, hgt_div, hsum01, h3⟩

/-- Length comparability on `simplexSetEven π`: every subinterval length is bounded by `3` times
any other subinterval length. -/
theorem length_lt_three_mul_of_mem_simplexSetEven [Nonempty 𝒜] {π : PermPair 𝒜}
    (hd4 : 4 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v)
    (hsimp : rvProj v ∈ simplexSetEven π) (α β : 𝒜) :
    v β < 3 * v α :=
  (scaled_bounds_of_mem_simplexSetEven hd4 hv hsimp).2.2.2.2.2.2.2 α β

/-- Repaired Claim B1 (Note N4): for `rvProj v ∈ simplexSetEven π` and all `α β β' : 𝒜`,
`|scaleFactor π β * v β - scaleFactor π β' * v β'| < 7 * v α / (120 * d^2)`. -/
theorem claimB1_scaled_abs_sub_lt_uniform [Nonempty 𝒜] {π : PermPair 𝒜}
    (hd4 : 4 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v)
    (hsimp : rvProj v ∈ simplexSetEven π) (α β β' : 𝒜) :
    |scaleFactor π β * v β - scaleFactor π β' * v β'| <
      7 * v α / (120 * (Fintype.card 𝒜 : ℝ) ^ 2) := by
  obtain ⟨_, _, _, _, hscaled, hgt_div, _, _⟩ := scaled_bounds_of_mem_simplexSetEven hd4 hv hsimp
  set d : ℝ := (Fintype.card 𝒜 : ℝ)
  have hd_ge4 : (4 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd4
  have hd_pos : 0 < d := by linarith
  have hdiff : |scaleFactor π β * v β - scaleFactor π β' * v β'| <
      (ietTotalLength v / d) / (50 * d ^ 2) := by
    rw [show (ietTotalLength v / d) / (50 * d ^ 2) = 2 * (ietTotalLength v / (100 * d ^ 3)) by
      field_simp [hd_pos.ne']; ring, abs_lt]
    exact ⟨by linarith [(hscaled β).1, (hscaled β').2], by linarith [(hscaled β).2, (hscaled β').1]⟩
  have hα_lo : ietTotalLength v / d < (7 / 3 : ℝ) * v α :=
    (hgt_div α).trans_le (mul_le_mul_of_nonneg_right (scaleFactor_le π α) (hv.pos α).le)
  have h2 := div_lt_div_of_pos_right hα_lo (by positivity : 0 < 50 * d ^ 2)
  have h3 : ((7 / 3 : ℝ) * v α) / (50 * d ^ 2) < 7 * v α / (120 * d ^ 2) :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [sq_pos_of_pos hd_pos, hv.pos α])
  linarith

/-- Claim B1 for non-special labels `α` (`(π.top α : ℕ) ≠ 0`, `(π.top α : ℕ) ≠ 1`): on
`simplexSetEven π`, `|scaleFactor π β * v β - scaleFactor π β' * v β'| < v α / (40 * d^2)`. -/
theorem claimB1_scaled_abs_sub_lt_nonSpecial [Nonempty 𝒜] {π : PermPair 𝒜}
    (hd4 : 4 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v)
    (hsimp : rvProj v ∈ simplexSetEven π) {α : 𝒜}
    (h0 : (π.top α : ℕ) ≠ 0) (h1 : (π.top α : ℕ) ≠ 1) (β β' : 𝒜) :
    |scaleFactor π β * v β - scaleFactor π β' * v β'| <
      v α / (40 * (Fintype.card 𝒜 : ℝ) ^ 2) := by
  obtain ⟨_, _, _, _, hscaled, hgt_div, _, _⟩ := scaled_bounds_of_mem_simplexSetEven hd4 hv hsimp
  set d : ℝ := (Fintype.card 𝒜 : ℝ)
  have hd_ge4 : (4 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd4
  have hd_pos : 0 < d := by linarith
  have hdiff : |scaleFactor π β * v β - scaleFactor π β' * v β'| <
      (ietTotalLength v / d) / (50 * d ^ 2) := by
    rw [show (ietTotalLength v / d) / (50 * d ^ 2) = 2 * (ietTotalLength v / (100 * d ^ 3)) by
      field_simp [hd_pos.ne']; ring, abs_lt]
    exact ⟨by linarith [(hscaled β).1, (hscaled β').2], by linarith [(hscaled β).2, (hscaled β').1]⟩
  have hα_lo : ietTotalLength v / d < v α := by
    have h := hgt_div α; rwa [scaleFactor_of_top_ne h0 h1, one_mul] at h
  have h2 := div_lt_div_of_pos_right hα_lo (by positivity : 0 < 50 * d ^ 2)
  have h3 : v α / (50 * d ^ 2) < v α / (40 * d ^ 2) :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [sq_pos_of_pos hd_pos, hv.pos α])
  linarith

end ScalingAndClaimB1

/-! ### 2. Top-Endpoint Estimates and Location of `1/2` (Claim B2) -/

section LocationOfHalf

variable {𝒜 : Type*} [Fintype 𝒜]

private lemma ietTopLeft_top_zero (π : PermPair 𝒜) (v : 𝒜 → ℝ) {α : 𝒜}
    (h0 : (π.top α : ℕ) = 0) : ietTopLeft π v α = 0 := by
  rw [ietTopLeft_def]
  exact Finset.sum_eq_zero fun β hβ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, h0] at hβ; omega

private lemma ietTopLeft_top_one (π : PermPair 𝒜) (v : 𝒜 → ℝ)
    (hd : 2 ≤ Fintype.card 𝒜) {α : 𝒜} (h1 : (π.top α : ℕ) = 1) :
    ietTopLeft π v α = v (π.top.symm ⟨0, by omega⟩) := by
  rw [ietTopLeft_def]
  have hset : Finset.univ.filter (fun β : 𝒜 ↦ π.top β < π.top α) = {π.top.symm ⟨0, by omega⟩} := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def, h1]
    exact ⟨fun hlt ↦ π.top.injective (Fin.ext (by simp only [Equiv.apply_symm_apply]; omega)),
      fun h ↦ by subst h; simp only [Equiv.apply_symm_apply]; omega⟩
  rw [hset, Finset.sum_singleton]

private lemma ietTopLeft_approx_of_mem_simplexSetEven [Nonempty 𝒜] {π : PermPair 𝒜}
    (hd4 : 4 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v)
    (hsimp : rvProj v ∈ simplexSetEven π) {β : 𝒜} (hβ2 : 2 ≤ (π.top β : ℕ)) :
    let d : ℝ := (Fintype.card 𝒜 : ℝ)
    let U : ℝ := ietTotalLength v / (d - 1)
    let E : ℝ := ietTotalLength v / (100 * d ^ 3)
    (((π.top β : ℕ) : ℝ) - 1) * (U - E) < ietTopLeft π v β ∧
      ietTopLeft π v β < (((π.top β : ℕ) : ℝ) - 1) * (U + E) := by
  classical
  intro d U E
  obtain ⟨_, _, _, _, hscaled, _, hsum01, _⟩ := scaled_bounds_of_mem_simplexSetEven hd4 hv hsimp
  set α₀ : 𝒜 := π.top.symm ⟨0, by omega⟩
  set α₁ : 𝒜 := π.top.symm ⟨1, by omega⟩
  have hne01 : α₀ ≠ α₁ := fun h ↦ by
    have := congrArg (fun x ↦ (π.top x : ℕ)) h; simp [α₀, α₁] at this
  set S : Finset 𝒜 := Finset.univ.filter (fun γ : 𝒜 ↦ π.top γ < π.top β)
  set S' : Finset 𝒜 := Finset.univ.filter (fun γ : 𝒜 ↦ 2 ≤ (π.top γ : ℕ) ∧ π.top γ < π.top β)
  have hS_eq : S = insert α₀ (insert α₁ S') := by
    ext γ
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def]
    constructor
    · intro hlt
      by_cases hp0 : (π.top γ : ℕ) = 0
      · exact Or.inl (π.top.injective (Fin.ext (by simp [α₀, hp0])))
      · by_cases hp1 : (π.top γ : ℕ) = 1
        · exact Or.inr (Or.inl (π.top.injective (Fin.ext (by simp [α₁, hp1]))))
        · exact Or.inr (Or.inr ⟨by omega, hlt⟩)
    · rintro (rfl | rfl | ⟨_, hlt⟩)
      · simp only [α₀, Equiv.apply_symm_apply]; omega
      · simp only [α₁, Equiv.apply_symm_apply]; omega
      · exact hlt
  have hα₀_not : α₀ ∉ insert α₁ S' := by
    simp only [Finset.mem_insert, S', Finset.mem_filter, Finset.mem_univ, true_and, α₀,
      Equiv.apply_symm_apply]
    rintro (h | ⟨h, _⟩)
    · exact hne01 h
    · omega
  have hα₁_not : α₁ ∉ S' := by
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, α₁, Equiv.apply_symm_apply]; omega
  have hS_sum : ietTopLeft π v β = (v α₀ + v α₁) + ∑ γ ∈ S', v γ := by
    rw [ietTopLeft_def]; change ∑ γ ∈ S, v γ = _
    rw [hS_eq, Finset.sum_insert hα₀_not, Finset.sum_insert hα₁_not]; ring
  have hcard : S'.card = (π.top β : ℕ) - 2 := by
    have hbij : S'.card = (Finset.Ico 2 (π.top β : ℕ)).card :=
      Finset.card_bij (fun γ _ ↦ (π.top γ : ℕ))
        (fun γ hγ ↦ Finset.mem_Ico.mpr (by
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hγ; exact hγ))
        (fun _ _ _ _ h ↦ π.top.injective (Fin.ext h))
        (fun m hm ↦ by
          rw [Finset.mem_Ico] at hm
          exact ⟨π.top.symm ⟨m, hm.2.trans (π.top β).isLt⟩, by
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              Equiv.apply_symm_apply]; exact hm, by simp⟩)
    rw [hbij, Nat.card_Ico]
  have hS'_lo : (S'.card : ℝ) * (U - E) ≤ ∑ γ ∈ S', v γ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun γ hγ ↦ by
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      have h := (hscaled γ).1
      rw [scaleFactor_of_top_ne (by omega) (by omega), one_mul] at h; exact h.le
  have hS'_hi : ∑ γ ∈ S', v γ ≤ (S'.card : ℝ) * (U + E) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun γ hγ ↦ by
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      have h := (hscaled γ).2
      rw [scaleFactor_of_top_ne (by omega) (by omega), one_mul] at h; exact h.le
  have hcard_cast : (S'.card : ℝ) = ((π.top β : ℕ) : ℝ) - 2 := by
    rw [hcard, Nat.cast_sub hβ2]; norm_num
  rw [hcard_cast] at hS'_lo hS'_hi; rw [hS_sum]
  exact ⟨by linarith [hsum01.1], by linarith [hsum01.2]⟩

/-- For even `d ≥ 4` and `rvProj v ∈ simplexSetEven π`, `ietTotalLength v / 2` lies strictly inside
the middle top subinterval with `(π.top α_mid : ℕ) = d / 2` and within `v α_mid / 10` of its
center. -/
theorem half_totalLength_mem_Ioo_mid_of_even [Nonempty 𝒜] {π : PermPair 𝒜}
    (hd_even : Even (Fintype.card 𝒜)) (hd4 : 4 ≤ Fintype.card 𝒜)
    {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (hsimp : rvProj v ∈ simplexSetEven π) :
    let α_mid : 𝒜 := π.top.symm ⟨Fintype.card 𝒜 / 2, by omega⟩
    ietTotalLength v / 2 ∈ Ioo (ietTopLeft π v α_mid) (ietTopRight π v α_mid) ∧
      |ietCenter π v α_mid - ietTotalLength v / 2| < v α_mid / 10 := by
  intro α_mid
  rcases hd_even with ⟨m, hm⟩
  have hmid_val : (π.top α_mid : ℕ) = m := by simp only [α_mid, Equiv.apply_symm_apply]; omega
  obtain ⟨hL, _, hE, _, hscaled, hgt_div, _, _⟩ := scaled_bounds_of_mem_simplexSetEven hd4 hv hsimp
  obtain ⟨hleft_lo, hleft_hi⟩ :=
    ietTopLeft_approx_of_mem_simplexSetEven hd4 hv hsimp (β := α_mid) (by omega)
  set d : ℝ := (Fintype.card 𝒜 : ℝ)
  set L : ℝ := ietTotalLength v
  set U : ℝ := L / (d - 1)
  set E : ℝ := L / (100 * d ^ 3)
  have hd_ge4 : (4 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd4
  have hd_eq : d = 2 * (m : ℝ) := by dsimp [d]; exact_mod_cast hm.trans (two_mul m).symm
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hhalf_eq : (2 * (m : ℝ) - 1) * U = L := by rw [← hd_eq]; exact mul_div_cancel₀ L hd1_pos.ne'
  have hmid_scale : U - E < v α_mid ∧ v α_mid < U + E := by
    have h := hscaled α_mid; rwa [scaleFactor_of_top_ne (by omega) (by omega), one_mul] at h
  have htop_cast : ((π.top α_mid : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hmid_val
  rw [htop_cast] at hleft_lo hleft_hi
  have hmE_eq : (m : ℝ) * E = L / (200 * d ^ 2) := by
    dsimp [E]; rw [hd_eq]; field_simp [hd_pos.ne']; ring
  have hmE_lt : (m : ℝ) * E < U / 2 := by
    rw [hmE_eq, show U / 2 = L / (2 * (d - 1)) by dsimp [U]; rw [div_div]; ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    exact mul_lt_mul_of_pos_left (by nlinarith) hL
  refine ⟨by rw [mem_Ioo, ietTopRight_eq_add]
             exact ⟨by nlinarith [hleft_hi, hhalf_eq, hmE_lt, hE],
               by nlinarith [hleft_lo, hmid_scale.1, hhalf_eq, hmE_lt]⟩, ?_⟩
  rw [ietCenter_eq_left_add_half, abs_lt]
  have hv_lo : L / d < v α_mid := by
    have h := hgt_div α_mid; rwa [scaleFactor_of_top_ne (by omega) (by omega), one_mul] at h
  have herr : (m : ℝ) * E < v α_mid / 10 := by
    have h2 : L / (200 * d ^ 2) < L / (10 * d) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
        (mul_lt_mul_of_pos_left (by nlinarith) hL)
    linarith [hmE_eq, show L / (10 * d) = (L / d) / 10 by ring]
  exact ⟨by nlinarith [hleft_lo, hmid_scale.1, hhalf_eq, herr, hE],
    by nlinarith [hleft_hi, hmid_scale.2, hhalf_eq, herr, hE]⟩

/-- Claim B2 / B3(iii) for special labels `α ∈ {α₀, α₁, topRightLabel π}`: `rauzyProj π ℓ n (1 / 2)`
equals `rvCenter n π ℓ α` exactly. -/
theorem claimB2_eq_center_of_special [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd_even : Even (Fintype.card 𝒜)) (hd4 : 4 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π)
    (hsimp : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetEven π)
    {α : 𝒜} (hspec : (π.top α : ℕ) = 0 ∨ (π.top α : ℕ) = 1 ∨
      (π.top α : ℕ) = Fintype.card 𝒜 - 1)
    (hmem_sub : rauzyProj π ℓ n (1 / 2) ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hmem_set : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}) :
    rauzyProj π ℓ n (1 / 2) = rvCenter n π ℓ α := by
  have hℓn := hind.isPosLengthVec (hπ.isIrreduciblePermPair (by omega)) (by omega) n
  set α_mid : 𝒜 := π.top.symm ⟨Fintype.card 𝒜 / 2, by omega⟩
  have hne_mid : α ≠ α_mid := fun h ↦ by
    have hv := congrArg (fun x ↦ (π.top x : ℕ)) h
    simp only [α_mid, Equiv.apply_symm_apply] at hv; omega
  rcases hmem_set with ⟨β, hβ⟩ | hhalf
  · have hβ_mem : rvCenter n π ℓ β ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β := by
      rw [rvCenter_def, hperm]; exact ietCenter_mem_ietTopSubinterval π hℓn β
    have hαβ : α = β := by_contra fun hne ↦
      Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓn.nonneg hne)
        hmem_sub (hβ ▸ hβ_mem)
    rw [← hβ, hαβ]
  · rw [Set.mem_singleton_iff] at hhalf
    have hmid_mem :=
      Ioo_subset_Ico_self (half_totalLength_mem_Ioo_mid_of_even hd_even hd4 hℓn hsimp).1
    exact absurd hmid_mem
      (Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓn.nonneg hne_mid)
        (hhalf ▸ hmem_sub))

/-- Claim B2 for all labels `α : 𝒜`: `|rauzyProj π ℓ n (1 / 2) - rvCenter n π ℓ α| < ℓ_n α / 10`. -/
theorem claimB2_half_close_to_center [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd_even : Even (Fintype.card 𝒜)) (hd4 : 4 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π)
    (hsimp : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetEven π) {α : 𝒜}
    (hmem_sub : rauzyProj π ℓ n (1 / 2) ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hmem_set : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}) :
    |rauzyProj π ℓ n (1 / 2) - rvCenter n π ℓ α| < rauzyVeechLenIter n π ℓ α / 10 := by
  have hℓn := hind.isPosLengthVec (hπ.isIrreduciblePermPair (by omega)) (by omega) n
  rcases hmem_set with ⟨β, hβ⟩ | hhalf
  · have hβ_mem : rvCenter n π ℓ β ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β := by
      rw [rvCenter_def, hperm]; exact ietCenter_mem_ietTopSubinterval π hℓn β
    have hαβ : α = β := by_contra fun hne ↦
      Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓn.nonneg hne)
        hmem_sub (hβ ▸ hβ_mem)
    rw [← hβ, hαβ, sub_self, abs_zero]; linarith [hℓn.pos β]
  · rw [Set.mem_singleton_iff] at hhalf
    set α_mid : 𝒜 := π.top.symm ⟨Fintype.card 𝒜 / 2, by omega⟩
    obtain ⟨hmid_Ioo, hmid_dist⟩ := half_totalLength_mem_Ioo_mid_of_even hd_even hd4 hℓn hsimp
    have hα_eq : α = α_mid := by_contra fun hne ↦
      Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓn.nonneg hne)
        (hhalf ▸ hmem_sub) (Ioo_subset_Ico_self hmid_Ioo)
    subst hα_eq; rw [hhalf, rvCenter_def, hperm, abs_sub_comm]; exact hmid_dist

end LocationOfHalf

/-! ### 3. Induced Itineraries for Non-Special and Special Labels (Claims B3 & N5 Repair) -/

section InducedItineraries

variable {𝒜 : Type*} [Fintype 𝒜]

private lemma ietMap_of_mem_Ioo_symm {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    {v : 𝒜 → ℝ} (hv : ∀ α, 0 ≤ v α) {α : 𝒜} {x : ℝ}
    (hx : x ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α)) :
    ietMap π v x = x + (ietTotalLength v - 2 * ietCenter π v α) := by
  rw [ietMap_of_mem_ietTopSubinterval hv (Ioo_subset_Ico_self hx),
    hπ.ietTranslationVec_eq_sub_two_ietCenter]

private lemma ietMap_swap_of_mem_Ioo_symm {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    {v : 𝒜 → ℝ} (hv : ∀ α, 0 ≤ v α) {α : 𝒜} {x : ℝ}
    (hx : x ∈ Ioo (ietTotalLength v - ietTopRight π v α) (ietTotalLength v - ietTopLeft π v α)) :
    ietMap π.swap v x = x - (ietTotalLength v - 2 * ietCenter π v α) := by
  have hmem : x ∈ ietTopSubinterval π.swap v α := by
    rw [mem_ietTopSubinterval_iff, hπ.ietTopLeft_swap_eq, hπ.ietTopRight_swap_eq]
    exact Ioo_subset_Ico_self hx
  rw [ietMap_of_mem_ietTopSubinterval (π := π.swap) hv hmem, ietTranslationVec_swap, Pi.neg_apply,
    hπ.ietTranslationVec_eq_sub_two_ietCenter]; ring

/-- For a non-special label `α` (`2 ≤ (π.top α : ℕ) < d - 1`), `ietMap π v` maps `ietCenter π v α`
within `v α / 40` of `ietCenter π v (evenPartner π α)`. -/
theorem ietMap_ietCenter_evenPartner_dist_lt [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd4 : 4 ≤ Fintype.card 𝒜)
    {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (hsimp : rvProj v ∈ simplexSetEven π)
    {α : 𝒜} (h2 : 2 ≤ (π.top α : ℕ)) (hlast : (π.top α : ℕ) < Fintype.card 𝒜 - 1) :
    |ietMap π v (ietCenter π v α) - ietCenter π v (evenPartner π α)| < v α / 40 := by
  set α' := evenPartner π α
  have htop' : (π.top α' : ℕ) = Fintype.card 𝒜 - (π.top α : ℕ) := coe_top_evenPartner h2 hlast
  obtain ⟨hL, _, hE, _, hscaled, hgt_div, _, _⟩ := scaled_bounds_of_mem_simplexSetEven hd4 hv hsimp
  obtain ⟨hl_lo, hl_hi⟩ := ietTopLeft_approx_of_mem_simplexSetEven hd4 hv hsimp h2
  obtain ⟨hl'_lo, hl'_hi⟩ :=
    ietTopLeft_approx_of_mem_simplexSetEven hd4 hv hsimp (β := α') (by omega)
  set d : ℝ := (Fintype.card 𝒜 : ℝ)
  set L : ℝ := ietTotalLength v
  set U : ℝ := L / (d - 1)
  set E : ℝ := L / (100 * d ^ 3)
  have hd_ge4 : (4 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd4
  have hd_pos : 0 < d := by linarith
  have hU_mul : (d - 1) * U = L := mul_div_cancel₀ L (by linarith)
  have hvα_b : U - E < v α ∧ v α < U + E := by
    have h := hscaled α; rwa [scaleFactor_of_top_ne (by omega) (by omega), one_mul] at h
  have hvα'_b : U - E < v α' ∧ v α' < U + E := by
    have h := hscaled α'; rwa [scaleFactor_of_top_ne (by omega) (by omega), one_mul] at h
  have hc_map : ietMap π v (ietCenter π v α) = L - ietCenter π v α := by
    have hmem : ietCenter π v α ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α) := by
      rw [mem_Ioo, ietCenter_eq_left_add_half, ietTopRight_eq_add]
      exact ⟨by linarith [hv.pos α], by linarith [hv.pos α]⟩
    rw [ietMap_of_mem_Ioo_symm hπ hv.nonneg hmem]; ring
  have htop_sum : ((π.top α : ℕ) : ℝ) + ((π.top α' : ℕ) : ℝ) = d := by
    dsimp [d]; exact_mod_cast (show (π.top α : ℕ) + (π.top α' : ℕ) = Fintype.card 𝒜 by omega)
  have hsum_target :
      (((π.top α : ℕ) : ℝ) - 1 + 1 / 2) * U + (((π.top α' : ℕ) : ℝ) - 1 + 1 / 2) * U = L :=
    calc _ = (((π.top α : ℕ) : ℝ) + ((π.top α' : ℕ) : ℝ) - 1) * U := by ring
      _ = (d - 1) * U := by rw [htop_sum]
      _ = L := hU_mul
  have h2dE_lt : 2 * d * E < v α / 40 := by
    have hvα_lo : L / d < v α := by
      have h := hgt_div α; rwa [scaleFactor_of_top_ne (by omega) (by omega), one_mul] at h
    have h1 : 2 * d * E = (L / d) / (50 * d) := by dsimp [E]; field_simp [hd_pos.ne']; ring
    have h2' : (L / d) / (50 * d) < (L / d) / 40 :=
      (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [div_pos hL hd_pos])
    linarith
  have htop_le : ((π.top α : ℕ) : ℝ) ≤ d := by dsimp [d]; exact_mod_cast (π.top α).isLt.le
  have htop'_le : ((π.top α' : ℕ) : ℝ) ≤ d := by dsimp [d]; exact_mod_cast (π.top α').isLt.le
  rw [hc_map, ietCenter_eq_left_add_half, ietCenter_eq_left_add_half, abs_lt]
  have h1 : (((π.top α : ℕ) : ℝ) - 1 + 1 / 2) * E < d * E := by nlinarith
  have h2'' : (((π.top α' : ℕ) : ℝ) - 1 + 1 / 2) * E < d * E := by nlinarith
  exact ⟨by linarith [hl_lo, hl'_lo, hvα_b.1, hvα'_b.1, hsum_target, h1, h2'', h2dE_lt],
    by linarith [hl_hi, hl'_hi, hvα_b.2, hvα'_b.2, hsum_target, h1, h2'', h2dE_lt]⟩

/-- Claim B3 for non-special labels `α` (`2 ≤ (π.top α : ℕ) < d - 1`). -/
theorem claimB3_nonSpecial_itinerary [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd4 : 4 ≤ Fintype.card 𝒜)
    {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (hsimp : rvProj v ∈ simplexSetEven π)
    {α : 𝒜} (h2 : 2 ≤ (π.top α : ℕ)) (hlast : (π.top α : ℕ) < Fintype.card 𝒜 - 1) :
    let α' := evenPartner π α
    let J := Ioo (ietCenter π v α - 2 * v α / 5) (ietCenter π v α + 2 * v α / 5)
    (∀ z ∈ J,
      z ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α) ∧
      ietMap π v z ∈ Ioo (ietTopLeft π v α') (ietTopRight π v α') ∧
      ietMap π.swap v z ∈ Ioo (ietTopLeft π v α') (ietTopRight π v α') ∧
      (ietMap π v)^[2] z ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α)) ∧
    (∀ z ∈ Ioo (ietCenter π v α - v α / 10) (ietCenter π v α + v α / 10),
      (ietMap π.swap v)^[2] z ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α)) := by
  intro α' J
  have htop' : (π.top α' : ℕ) = Fintype.card 𝒜 - (π.top α : ℕ) := coe_top_evenPartner h2 hlast
  have hdist := ietMap_ietCenter_evenPartner_dist_lt hπ hd4 hv hsimp h2 hlast
  have hc_map : ietMap π v (ietCenter π v α) = ietTotalLength v - ietCenter π v α := by
    have hmem : ietCenter π v α ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α) := by
      rw [mem_Ioo, ietCenter_eq_left_add_half, ietTopRight_eq_add]
      exact ⟨by linarith [hv.pos α], by linarith [hv.pos α]⟩
    rw [ietMap_of_mem_Ioo_symm hπ hv.nonneg hmem]; ring
  rw [hc_map] at hdist; have hΔ := abs_lt.mp hdist
  have hv_diff : |v α - v α'| < v α / (40 * (Fintype.card 𝒜 : ℝ) ^ 2) := by
    have h := claimB1_scaled_abs_sub_lt_nonSpecial (α := α) hd4 hv hsimp (by omega) (by omega) α α'
    rwa [scaleFactor_of_top_ne (by omega) (by omega),
      scaleFactor_of_top_ne (by omega) (by omega), one_mul, one_mul] at h
  have hd_ge4 : (4 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast hd4
  have hvα'_lo : (639 / 640 : ℝ) * v α < v α' := by
    have hle : v α / (40 * (Fintype.card 𝒜 : ℝ) ^ 2) ≤ v α / 640 :=
      div_le_div_of_nonneg_left (hv.pos α).le (by norm_num) (by nlinarith)
    linarith [(abs_lt.mp (hv_diff.trans_le hle)).2]
  have hIoo_iff : ∀ (β : 𝒜) (x : ℝ),
      x ∈ Ioo (ietTopLeft π v β) (ietTopRight π v β) ↔
        |x - ietCenter π v β| < v β / 2 := fun β x ↦ by
    rw [mem_Ioo, abs_lt, ietCenter_eq_left_add_half, ietTopRight_eq_add]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hswap_mem : ∀ (β : 𝒜) (x : ℝ), |x - (ietTotalLength v - ietCenter π v β)| < v β / 2 →
      x ∈ Ioo (ietTotalLength v - ietTopRight π v β) (ietTotalLength v - ietTopLeft π v β) := by
    intro β x hx; rw [abs_lt] at hx
    rw [mem_Ioo, ietTopRight_eq_add,
      show ietTopLeft π v β = ietCenter π v β - v β / 2 by rw [ietCenter_eq_left_add_half]; ring]
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz_Ioo := (hIoo_iff α z).mpr
      (abs_lt.mpr ⟨by linarith [hz.1, hv.pos α], by linarith [hz.2, hv.pos α]⟩)
    have hTz_eq := ietMap_of_mem_Ioo_symm hπ hv.nonneg hz_Ioo
    have hTz_Ioo := (hIoo_iff α' (ietMap π v z)).mpr
      (by rw [hTz_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hTinv_eq := ietMap_swap_of_mem_Ioo_symm hπ hv.nonneg (α := α') (hswap_mem α' z (abs_lt.mpr
      ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    have hTinv_Ioo := (hIoo_iff α' (ietMap π.swap v z)).mpr
      (by rw [hTinv_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hT2_eq : (ietMap π v)^[2] z = ietMap π v z + (ietTotalLength v - 2 * ietCenter π v α') :=
      ietMap_of_mem_Ioo_symm hπ hv.nonneg hTz_Ioo
    exact ⟨hz_Ioo, hTz_Ioo, hTinv_Ioo,
      (hIoo_iff α ((ietMap π v)^[2] z)).mpr
        (by rw [hT2_eq, hTz_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)⟩
  · have hTinv_eq := ietMap_swap_of_mem_Ioo_symm hπ hv.nonneg (α := α') (hswap_mem α' z (abs_lt.mpr
      ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    have hTinv2_eq : (ietMap π.swap v)^[2] z =
        ietMap π.swap v z - (ietTotalLength v - 2 * ietCenter π v α) :=
      ietMap_swap_of_mem_Ioo_symm hπ hv.nonneg (α := α) (hswap_mem α (ietMap π.swap v z) (by
        rw [hTinv_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    exact (hIoo_iff α ((ietMap π.swap v)^[2] z)).mpr
      (by rw [hTinv2_eq, hTinv_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)

private lemma special_endpoints_and_maps [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd4 : 4 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) :
    let α₀ : 𝒜 := π.top.symm ⟨0, by omega⟩
    let α₁ : 𝒜 := π.top.symm ⟨1, by omega⟩
    let α_d : 𝒜 := topRightLabel π
    let L : ℝ := ietTotalLength v
    ietTopLeft π v α₀ = 0 ∧ ietTopRight π v α₀ = v α₀ ∧
    ietTopLeft π v α₁ = v α₀ ∧ ietTopRight π v α₁ = v α₀ + v α₁ ∧
    ietTopLeft π v α_d = L - v α_d ∧ ietTopRight π v α_d = L ∧
    (∀ x ∈ Ioo 0 (v α₀), ietMap π v x = x + (L - v α₀)) ∧
    (∀ x ∈ Ioo (v α₀) (v α₀ + v α₁), ietMap π v x = x + (L - 2 * v α₀ - v α₁)) ∧
    (∀ x ∈ Ioo (L - v α_d) L, ietMap π v x = x - (L - v α_d)) ∧
    (∀ x ∈ Ioo (L - v α₀) L, ietMap π.swap v x = x - (L - v α₀)) ∧
    (∀ x ∈ Ioo (L - v α₀ - v α₁) (L - v α₀), ietMap π.swap v x = x - (L - 2 * v α₀ - v α₁)) ∧
    (∀ x ∈ Ioo 0 (v α_d), ietMap π.swap v x = x + (L - v α_d)) := by
  intro α₀ α₁ α_d L
  have hl0 : ietTopLeft π v α₀ = 0 := ietTopLeft_top_zero π v (by simp [α₀])
  have hr0 : ietTopRight π v α₀ = v α₀ := by rw [ietTopRight_eq_add, hl0, zero_add]
  have hl1 : ietTopLeft π v α₁ = v α₀ := ietTopLeft_top_one π v (by omega) (by simp [α₁])
  have hr1 : ietTopRight π v α₁ = v α₀ + v α₁ := by rw [ietTopRight_eq_add, hl1]
  have hld : ietTopLeft π v α_d = L - v α_d := ietTopLeft_topRightLabel π v
  have hrd : ietTopRight π v α_d = L := ietTopRight_topRightLabel π v
  have hc0 : ietCenter π v α₀ = v α₀ / 2 := by rw [ietCenter_def, hl0, hr0, zero_add]
  have hc1 : ietCenter π v α₁ = v α₀ + v α₁ / 2 := by rw [ietCenter_def, hl1, hr1]; ring
  have hcd : ietCenter π v α_d = L - v α_d / 2 := by rw [ietCenter_def, hld, hrd]; ring
  refine ⟨hl0, hr0, hl1, hr1, hld, hrd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := ietMap_of_mem_Ioo_symm hπ hv.nonneg (α := α₀) (x := x) (by rwa [hl0, hr0])
    rw [hc0] at h; linarith
  · intro x hx
    have h := ietMap_of_mem_Ioo_symm hπ hv.nonneg (α := α₁) (x := x) (by rwa [hl1, hr1])
    rw [hc1] at h; linarith
  · intro x hx
    have h := ietMap_of_mem_Ioo_symm hπ hv.nonneg (α := α_d) (x := x) (by rwa [hld, hrd])
    rw [hcd] at h; linarith
  · intro x hx
    have h := ietMap_swap_of_mem_Ioo_symm hπ hv.nonneg (α := α₀) (x := x)
      (by rwa [hl0, hr0, sub_zero])
    rw [hc0] at h; linarith
  · intro x hx
    have h := ietMap_swap_of_mem_Ioo_symm hπ hv.nonneg (α := α₁) (x := x)
      (by rw [hl1, hr1]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [hc1] at h; linarith
  · intro x hx
    have h := ietMap_swap_of_mem_Ioo_symm hπ hv.nonneg (α := α_d) (x := x)
      (by rw [hld, hrd, sub_self, sub_sub_cancel]; exact hx)
    rw [hcd] at h; linarith

private lemma special_scaled_bounds [Nonempty 𝒜] {π : PermPair 𝒜}
    (hd4 : 4 ≤ Fintype.card 𝒜) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v)
    (hsimp : rvProj v ∈ simplexSetEven π) :
    let d : ℝ := (Fintype.card 𝒜 : ℝ)
    let U : ℝ := ietTotalLength v / (d - 1)
    let E : ℝ := ietTotalLength v / (100 * d ^ 3)
    let α₀ : 𝒜 := π.top.symm ⟨0, by omega⟩
    let α₁ : 𝒜 := π.top.symm ⟨1, by omega⟩
    let α_d : 𝒜 := topRightLabel π
    0 < U ∧ 0 < E ∧ 1600 * E < U ∧
      (U - E < 7 / 3 * v α₀ ∧ 7 / 3 * v α₀ < U + E) ∧
      (U - E < 7 / 4 * v α₁ ∧ 7 / 4 * v α₁ < U + E) ∧
      (U - E < v α_d ∧ v α_d < U + E) := by
  intro d U E α₀ α₁ α_d
  obtain ⟨_, hU, hE, h1600, hscaled, _, _, _⟩ := scaled_bounds_of_mem_simplexSetEven hd4 hv hsimp
  have hb0 := hscaled α₀; rw [scaleFactor_of_top_eq_zero (by simp [α₀])] at hb0
  have hb1 := hscaled α₁; rw [scaleFactor_of_top_eq_one (by simp [α₁])] at hb1
  have hbd := hscaled α_d
  rw [scaleFactor_of_top_ne (by simp [α_d]; omega) (by simp [α_d]; omega), one_mul] at hbd
  exact ⟨hU, hE, h1600, hb0, hb1, hbd⟩

/-- Claim B3(ii) for `α = α₀`: forward itinerary `[α₀, α_d, α₁, α_d, α₀]` and backward itinerary
`[α_d, α₁, α_d, α₀]` on `Ioo (c₀ - v α₀ / 50) (c₀ + v α₀ / 50)`. -/
theorem claimB3_special_zero_itinerary [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd4 : 4 ≤ Fintype.card 𝒜)
    {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (hsimp : rvProj v ∈ simplexSetEven π) :
    let α₀ : 𝒜 := π.top.symm ⟨0, by omega⟩
    let α₁ : 𝒜 := π.top.symm ⟨1, by omega⟩
    let α_d : 𝒜 := topRightLabel π
    ∀ z ∈ Ioo (ietCenter π v α₀ - v α₀ / 50) (ietCenter π v α₀ + v α₀ / 50),
      z ∈ Ioo (ietTopLeft π v α₀) (ietTopRight π v α₀) ∧
      ietMap π v z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      (ietMap π v)^[2] z ∈ Ioo (ietTopLeft π v α₁) (ietTopRight π v α₁) ∧
      (ietMap π v)^[3] z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      (ietMap π v)^[4] z ∈ Ioo (ietTopLeft π v α₀) (ietTopRight π v α₀) ∧
      ietMap π.swap v z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      (ietMap π.swap v)^[2] z ∈ Ioo (ietTopLeft π v α₁) (ietTopRight π v α₁) ∧
      (ietMap π.swap v)^[3] z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      (ietMap π.swap v)^[4] z ∈ Ioo (ietTopLeft π v α₀) (ietTopRight π v α₀) := by
  intro α₀ α₁ α_d z hz
  obtain ⟨hU, hE, h1600, hb0, hb1, hbd⟩ := special_scaled_bounds hd4 hv hsimp
  obtain ⟨hl0, hr0, hl1, hr1, hld, hrd, hm0, hm1, hmd, hs0, hs1, hsd⟩ :=
    special_endpoints_and_maps hπ hd4 hv
  rw [show ietCenter π v α₀ = v α₀ / 2 by rw [ietCenter_def, hl0, hr0, zero_add]] at hz
  rw [hl0, hr0, hl1, hr1, hld, hrd]
  have h0 : z ∈ Ioo 0 (v α₀) := ⟨by linarith [hz.1, hb0.1], by linarith [hz.2, hb0.1]⟩
  have hT1 := hm0 z h0
  have h1 : ietMap π v z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) := by
    rw [hT1]; exact ⟨by linarith [hz.1, hb0.2, hbd.1], by linarith [hz.2, hb0.1]⟩
  have hT2 : (ietMap π v)^[2] z = ietMap π v z - (ietTotalLength v - v α_d) := hmd _ h1
  have h2 : (ietMap π v)^[2] z ∈ Ioo (v α₀) (v α₀ + v α₁) := by
    rw [hT2, hT1]; exact ⟨by linarith [hz.1, hb0.2, hbd.1], by linarith [hz.2, hb0.1, hb1.1, hbd.2]⟩
  have hT3 : (ietMap π v)^[3] z = (ietMap π v)^[2] z + (ietTotalLength v - 2 * v α₀ - v α₁) :=
    hm1 ((ietMap π v)^[2] z) h2
  have h3 : (ietMap π v)^[3] z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) := by
    rw [hT3, hT2, hT1]
    exact ⟨by linarith [hz.1, hb0.2, hb1.2, hbd.1], by linarith [hz.2, hb0.1, hb1.1, hbd.2]⟩
  have hT4 : (ietMap π v)^[4] z = (ietMap π v)^[3] z - (ietTotalLength v - v α_d) :=
    hmd ((ietMap π v)^[3] z) h3
  have h4 : (ietMap π v)^[4] z ∈ Ioo 0 (v α₀) := by
    rw [hT4, hT3, hT2, hT1]
    exact ⟨by linarith [hz.1, hb0.2, hb1.2, hbd.1], by linarith [hz.2, hb0.1, hb1.1, hbd.2]⟩
  have hS1 := hsd z ⟨h0.1, by linarith [hz.2, hb0.2, hbd.1]⟩
  have hS1m : ietMap π.swap v z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) := by
    rw [hS1]; exact ⟨by linarith [h0.1], by linarith [hz.2, hb0.2, hbd.1]⟩
  have hS2 : (ietMap π.swap v)^[2] z = ietMap π.swap v z - (ietTotalLength v - 2 * v α₀ - v α₁) :=
    hs1 (ietMap π.swap v z) (by
      rw [hS1]; exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hbd.1]⟩)
  have hS2m : (ietMap π.swap v)^[2] z ∈ Ioo (v α₀) (v α₀ + v α₁) := by
    rw [hS2, hS1]; exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hbd.1]⟩
  have hS3 : (ietMap π.swap v)^[3] z = (ietMap π.swap v)^[2] z + (ietTotalLength v - v α_d) :=
    hsd ((ietMap π.swap v)^[2] z) (by
      rw [hS2, hS1]
      exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hb1.2, hbd.1]⟩)
  have hS3m : (ietMap π.swap v)^[3] z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) := by
    rw [hS3, hS2, hS1]
    exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hb1.2, hbd.1]⟩
  have hS4 : (ietMap π.swap v)^[4] z = (ietMap π.swap v)^[3] z - (ietTotalLength v - v α₀) :=
    hs0 ((ietMap π.swap v)^[3] z) (by
      rw [hS3, hS2, hS1]
      exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hb1.2, hbd.1]⟩)
  have hS4m : (ietMap π.swap v)^[4] z ∈ Ioo 0 (v α₀) := by
    rw [hS4, hS3, hS2, hS1]
    exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hb1.2, hbd.1]⟩
  exact ⟨h0, h1, h2, h3, h4, hS1m, hS2m, hS3m, hS4m⟩

/-- Claim B3(ii) for `α = α₁`: forward itinerary `[α₁, α_d, α₀, α_d, α₁]` and backward itinerary
`[α_d, α₀, α_d, α₁]` on `Ioo (c₁ - v α₁ / 50) (c₁ + v α₁ / 50)`. -/
theorem claimB3_special_one_itinerary [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd4 : 4 ≤ Fintype.card 𝒜)
    {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (hsimp : rvProj v ∈ simplexSetEven π) :
    let α₀ : 𝒜 := π.top.symm ⟨0, by omega⟩
    let α₁ : 𝒜 := π.top.symm ⟨1, by omega⟩
    let α_d : 𝒜 := topRightLabel π
    ∀ z ∈ Ioo (ietCenter π v α₁ - v α₁ / 50) (ietCenter π v α₁ + v α₁ / 50),
      z ∈ Ioo (ietTopLeft π v α₁) (ietTopRight π v α₁) ∧
      ietMap π v z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      (ietMap π v)^[2] z ∈ Ioo (ietTopLeft π v α₀) (ietTopRight π v α₀) ∧
      (ietMap π v)^[3] z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      (ietMap π v)^[4] z ∈ Ioo (ietTopLeft π v α₁) (ietTopRight π v α₁) ∧
      ietMap π.swap v z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      (ietMap π.swap v)^[2] z ∈ Ioo (ietTopLeft π v α₀) (ietTopRight π v α₀) ∧
      (ietMap π.swap v)^[3] z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      (ietMap π.swap v)^[4] z ∈ Ioo (ietTopLeft π v α₁) (ietTopRight π v α₁) := by
  intro α₀ α₁ α_d z hz
  obtain ⟨hU, hE, h1600, hb0, hb1, hbd⟩ := special_scaled_bounds hd4 hv hsimp
  obtain ⟨hl0, hr0, hl1, hr1, hld, hrd, hm0, hm1, hmd, hs0, hs1, hsd⟩ :=
    special_endpoints_and_maps hπ hd4 hv
  rw [show ietCenter π v α₁ = v α₀ + v α₁ / 2 by rw [ietCenter_def, hl1, hr1]; ring] at hz
  rw [hl0, hr0, hl1, hr1, hld, hrd]
  have h0 : z ∈ Ioo (v α₀) (v α₀ + v α₁) := ⟨by linarith [hz.1, hb1.1], by linarith [hz.2, hb1.1]⟩
  have hT1 := hm1 z h0
  have h1 : ietMap π v z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) := by
    rw [hT1]; exact ⟨by linarith [hz.1, hb0.2, hb1.2, hbd.1], by linarith [hz.2, hb0.1, hb1.1]⟩
  have hT2 : (ietMap π v)^[2] z = ietMap π v z - (ietTotalLength v - v α_d) := hmd _ h1
  have h2 : (ietMap π v)^[2] z ∈ Ioo 0 (v α₀) := by
    rw [hT2, hT1]
    exact ⟨by linarith [hz.1, hb0.2, hb1.2, hbd.1], by linarith [hz.2, hb0.1, hb1.1, hbd.2]⟩
  have hT3 : (ietMap π v)^[3] z = (ietMap π v)^[2] z + (ietTotalLength v - v α₀) :=
    hm0 ((ietMap π v)^[2] z) h2
  have h3 : (ietMap π v)^[3] z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) := by
    rw [hT3, hT2, hT1]
    exact ⟨by linarith [hz.1, hb0.2, hb1.2, hbd.1], by linarith [hz.2, hb0.1, hb1.1, hbd.2]⟩
  have hT4 : (ietMap π v)^[4] z = (ietMap π v)^[3] z - (ietTotalLength v - v α_d) :=
    hmd ((ietMap π v)^[3] z) h3
  have h4 : (ietMap π v)^[4] z ∈ Ioo (v α₀) (v α₀ + v α₁) := by
    rw [hT4, hT3, hT2, hT1]
    exact ⟨by linarith [hz.1, hb0.2, hb1.2, hbd.1], by linarith [hz.2, hb0.1, hb1.1, hbd.2]⟩
  have hz_d : z ∈ Ioo 0 (v α_d) :=
    ⟨by linarith [hz.1, hb0.1, hb1.1], by linarith [hz.2, hb0.2, hb1.2, hbd.1]⟩
  have hS1 := hsd z hz_d
  have hS1m : ietMap π.swap v z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) := by
    rw [hS1]; exact ⟨by linarith [hz_d.1], by linarith [hz_d.2]⟩
  have hS2 : (ietMap π.swap v)^[2] z = ietMap π.swap v z - (ietTotalLength v - v α₀) :=
    hs0 (ietMap π.swap v z) (by
      rw [hS1]; exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz_d.2]⟩)
  have hS2m : (ietMap π.swap v)^[2] z ∈ Ioo 0 (v α₀) := by
    rw [hS2, hS1]
    exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hb1.2, hbd.1]⟩
  have hS3 : (ietMap π.swap v)^[3] z = (ietMap π.swap v)^[2] z + (ietTotalLength v - v α_d) :=
    hsd ((ietMap π.swap v)^[2] z) ⟨hS2m.1, by linarith [hS2m.2, hb0.2, hbd.1, h1600]⟩
  have hS3m : (ietMap π.swap v)^[3] z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) := by
    rw [hS3]; exact ⟨by linarith [hS2m.1], by linarith [hS2m.2, hb0.2, hbd.1, h1600]⟩
  have hS4 : (ietMap π.swap v)^[4] z =
      (ietMap π.swap v)^[3] z - (ietTotalLength v - 2 * v α₀ - v α₁) :=
    hs1 ((ietMap π.swap v)^[3] z) (by
      rw [hS3, hS2, hS1]
      exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hb1.2, hbd.1]⟩)
  have hS4m : (ietMap π.swap v)^[4] z ∈ Ioo (v α₀) (v α₀ + v α₁) := by
    rw [hS4, hS3, hS2, hS1]
    exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hb1.2, hbd.1]⟩
  exact ⟨h0, h1, h2, h3, h4, hS1m, hS2m, hS3m, hS4m⟩

/-- Repaired Claim B3 for `α = topRightLabel π` (Note N5 repair): 2-step forward itinerary
`[α_d, α₁, α_d]` and backward itinerary `[α₁, α_d]` on
`Ioo (c_d - v α_d / 50) (c_d + v α_d / 50)`. -/
theorem claimB3_special_last_itinerary [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd4 : 4 ≤ Fintype.card 𝒜)
    {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) (hsimp : rvProj v ∈ simplexSetEven π) :
    let α₁ : 𝒜 := π.top.symm ⟨1, by omega⟩
    let α_d : 𝒜 := topRightLabel π
    ∀ z ∈ Ioo (ietCenter π v α_d - v α_d / 50) (ietCenter π v α_d + v α_d / 50),
      z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      ietMap π v z ∈ Ioo (ietTopLeft π v α₁) (ietTopRight π v α₁) ∧
      (ietMap π v)^[2] z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) ∧
      ietMap π.swap v z ∈ Ioo (ietTopLeft π v α₁) (ietTopRight π v α₁) ∧
      (ietMap π.swap v)^[2] z ∈ Ioo (ietTopLeft π v α_d) (ietTopRight π v α_d) := by
  intro α₁ α_d z hz
  set α₀ : 𝒜 := π.top.symm ⟨0, by omega⟩
  obtain ⟨hU, hE, h1600, hb0, hb1, hbd⟩ := special_scaled_bounds hd4 hv hsimp
  obtain ⟨_, _, hl1, hr1, hld, hrd, _, hm1, hmd, _, hs1, hsd⟩ :=
    special_endpoints_and_maps hπ hd4 hv
  rw [show ietCenter π v α_d = ietTotalLength v - v α_d / 2 by
    rw [ietCenter_def, hld, hrd]; ring] at hz
  rw [hl1, hr1, hld, hrd]
  have h0 : z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) :=
    ⟨by linarith [hz.1, hbd.1], by linarith [hz.2, hbd.1]⟩
  have hT1 := hmd z h0
  have h1 : ietMap π v z ∈ Ioo (v α₀) (v α₀ + v α₁) := by
    rw [hT1]; exact ⟨by linarith [hz.1, hb0.2, hbd.1], by linarith [hz.2, hb0.1, hb1.1, hbd.2]⟩
  have hT2 : (ietMap π v)^[2] z = ietMap π v z + (ietTotalLength v - 2 * v α₀ - v α₁) := hm1 _ h1
  have h2 : (ietMap π v)^[2] z ∈ Ioo (ietTotalLength v - v α_d) (ietTotalLength v) := by
    rw [hT2, hT1]
    exact ⟨by linarith [hz.1, hb0.2, hb1.2, hbd.1], by linarith [hz.2, hb0.1, hb1.1, hbd.2]⟩
  have hS1 := hs1 z ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hbd.1]⟩
  have hS1m : ietMap π.swap v z ∈ Ioo (v α₀) (v α₀ + v α₁) := by
    rw [hS1]; exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hbd.1]⟩
  have hS1d : ietMap π.swap v z ∈ Ioo 0 (v α_d) := by
    rw [hS1]
    exact ⟨by linarith [hz.1, hb0.1, hb1.1, hbd.2], by linarith [hz.2, hb0.2, hb1.2, hbd.1]⟩
  have hS2 : (ietMap π.swap v)^[2] z = ietMap π.swap v z + (ietTotalLength v - v α_d) := hsd _ hS1d
  exact ⟨h0, h1, h2, hS1m, by rw [hS2]; exact ⟨by linarith [hS1d.1], by linarith [hS1d.2]⟩⟩

end InducedItineraries

end Papers.arxiv_2304_01868
