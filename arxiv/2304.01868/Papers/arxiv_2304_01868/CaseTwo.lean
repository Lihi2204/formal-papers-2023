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

import PaperLib.Dynamics.Ergodic.PartialRigidity
import PaperLib.Dynamics.Ergodic.SkewErgodicity
import PaperLib.Dynamics.Teichmuller.RauzyVeech.Towers
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2304_01868.SymmetricIET
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Case `d = 2` (Irrational Rotations): Partial Rigidity and Ergodicity

Formalizes the `d = Fintype.card 𝒜 = 2` case of Theorem 2.1 in Przemysław Berk and Frank Trujillo,
*"On the ergodicity of infinite antisymmetric extensions of symmetric IETs"* (`arXiv:2304.01868v1`,
*J. Eur. Math. Soc.*, 2025), under standard Lean axioms.

For a symmetric two-interval exchange `π` (`α₀ = botRightLabel π`, `α₁ = topRightLabel π`) and a
renormalization return inside the simplex neighborhood `simplexSetTwo π` around `(1/5, 4/5)`:
- When `1/2` lies in the `α₁`-tower, the single-return rigidity time `h = h^n_{α₁}` shifts the
  orbit within the `α₁`-tower by `-λ^n_{α₀}` and forces `S_h f = -1` on a Rohlin tower of measure
  `q_n · λ^n_{α₁} / 40 ≥ 1 / (80 ρ)`.
- When `1/2` lies in the `α₀`-tower, its projection is the exact center `c^n_{α₀} = λ^n_{α₀} / 2`,
  and the 5-step rigidity time `h = h^n_{α₀} + 4 h^n_{α₁}` traverses the `α₀`-tower once and the
  `α₁`-tower four times with total displacement `L_n - 5 λ^n_{α₀}`, forcing `S_h f = -1` on a
  Rohlin tower of measure `q_n · λ^n_{α₀} / 8 ≥ 1 / (80 ρ)`.

## Main declarations

- `Papers.arxiv_2304_01868.openBoxTwo`, `Papers.arxiv_2304_01868.simplexSetTwo`,
  `Papers.arxiv_2304_01868.isOpen_openBoxTwo`,
  `Papers.arxiv_2304_01868.simplexSetTwo_subset_rvSimplex`,
  `Papers.arxiv_2304_01868.rvSimplexLebesgue_simplexSetTwo_pos`.
- `Papers.arxiv_2304_01868.twoRigidityTime`.
- `Papers.arxiv_2304_01868.ergodic_skewProduct_antisym_of_two_renorm`,
  `Papers.arxiv_2304_01868.ergodic_skewProduct_antisym_of_two_renorm_of_loop`.

## Source correspondence

- `one-half_v6_essential_one.tex` (`arXiv:2304.01868v1`), Theorem 2.1
  (`\label{thm: ergodicity1}`, `d = 2` case of even alphabet size).
-/

public section

namespace Papers.arxiv_2304_01868

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Target Simplex Neighborhood `simplexSetTwo` -/

section TargetSetTwo

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Ambient open box in `𝒜 → ℝ` around `(1/5, 4/5)` for `d = 2` symmetric IETs, constraining the
length of `botRightLabel π` to `(1/5 - 1/200, 1/5 + 1/200)`. -/
def openBoxTwo (π : PermPair 𝒜) : Set (𝒜 → ℝ) :=
  {ℓ : 𝒜 → ℝ |
    1 / 5 - 1 / 200 < ℓ (botRightLabel π) ∧ ℓ (botRightLabel π) < 1 / 5 + 1 / 200}

lemma openBoxTwo_def (π : PermPair 𝒜) :
    openBoxTwo π = {ℓ : 𝒜 → ℝ |
      1 / 5 - 1 / 200 < ℓ (botRightLabel π) ∧ ℓ (botRightLabel π) < 1 / 5 + 1 / 200} := by
  rfl

@[simp, grind =]
lemma mem_openBoxTwo_iff {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} :
    ℓ ∈ openBoxTwo π ↔
      1 / 5 - 1 / 200 < ℓ (botRightLabel π) ∧ ℓ (botRightLabel π) < 1 / 5 + 1 / 200 := by
  rfl

theorem isOpen_openBoxTwo (π : PermPair 𝒜) : IsOpen (openBoxTwo π) := by
  have heq : openBoxTwo π =
      (fun ℓ : 𝒜 → ℝ ↦ ℓ (botRightLabel π)) ⁻¹' Ioo (1 / 5 - 1 / 200 : ℝ) (1 / 5 + 1 / 200) := by
    ext ℓ; simp [openBoxTwo_def, mem_Ioo]
  rw [heq]
  exact isOpen_Ioo.preimage (continuous_apply (botRightLabel π))

/-- Target simplex neighborhood `openBoxTwo π ∩ rvSimplex 𝒜` around `(1/5, 4/5)` for `d = 2`. -/
def simplexSetTwo (π : PermPair 𝒜) : Set (𝒜 → ℝ) :=
  openBoxTwo π ∩ rvSimplex 𝒜

lemma simplexSetTwo_def (π : PermPair 𝒜) :
    simplexSetTwo π = openBoxTwo π ∩ rvSimplex 𝒜 := by
  rfl

@[simp, grind =]
lemma mem_simplexSetTwo_iff {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} :
    ℓ ∈ simplexSetTwo π ↔ ℓ ∈ openBoxTwo π ∧ ℓ ∈ rvSimplex 𝒜 := by
  rfl

theorem simplexSetTwo_subset_rvSimplex (π : PermPair 𝒜) :
    simplexSetTwo π ⊆ rvSimplex 𝒜 :=
  inter_subset_right

private lemma rvSimplexLebesgue_inter_rvSimplex_two {U : Set (𝒜 → ℝ)} (hU : MeasurableSet U) :
    rvSimplexLebesgue 𝒜 (U ∩ rvSimplex 𝒜) = rvSimplexLebesgue 𝒜 U := by
  rw [rvSimplexLebesgue_def,
    Measure.map_apply measurable_rvProj (hU.inter measurableSet_rvSimplex),
    Measure.map_apply measurable_rvProj hU,
    Measure.restrict_apply (measurable_rvProj (hU.inter measurableSet_rvSimplex)),
    Measure.restrict_apply (measurable_rvProj hU)]
  congr 1; ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  exact ⟨fun ⟨⟨hxU, _⟩, hcone⟩ ↦ ⟨hxU, hcone⟩,
    fun ⟨hxU, hcone⟩ ↦ ⟨⟨hxU, rvProj_mem_rvSimplex hcone.1⟩, hcone⟩⟩

/-- For `Fintype.card 𝒜 = 2`, `simplexSetTwo π` has strictly positive simplex Lebesgue measure,
witnessed by the normalized vector `(1/5, 4/5)`. -/
theorem rvSimplexLebesgue_simplexSetTwo_pos (π : PermPair 𝒜) (hd2 : Fintype.card 𝒜 = 2) :
    0 < rvSimplexLebesgue 𝒜 (simplexSetTwo π) := by
  classical
  let α₀ := botRightLabel π
  let c : 𝒜 → ℝ := fun β ↦ if β = α₀ then (1 / 5 : ℝ) else 4 / 5
  have hc_box : c ∈ openBoxTwo π := by
    rw [mem_openBoxTwo_iff]; simp only [c, α₀, ↓reduceIte]; constructor <;> norm_num
  have hc_simp : c ∈ rvSimplex 𝒜 := by
    refine ⟨fun β ↦ by dsimp only [c]; split_ifs <;> norm_num, ?_⟩
    rw [ietTotalLength_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ α₀)]
    have hcard : (Finset.univ.erase α₀).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ α₀), Finset.card_univ, hd2]
    obtain ⟨α₁, hα₁⟩ := Finset.card_eq_one.mp hcard
    have hne : α₁ ≠ α₀ := (Finset.mem_erase.mp (hα₁ ▸ Finset.mem_singleton_self α₁)).1
    rw [hα₁, Finset.sum_singleton]; simp only [c, ↓reduceIte, hne]; norm_num
  rw [simplexSetTwo_def, rvSimplexLebesgue_inter_rvSimplex_two (isOpen_openBoxTwo π).measurableSet]
  exact rvSimplexLebesgue_pos_of_open_inter (𝒜 := 𝒜) (isOpen_openBoxTwo π) ⟨c, hc_box, hc_simp⟩

end TargetSetTwo

/-! ### 2. `d = 2` Symmetric IET Geometry, Length Bounds, and Rigidity Time -/

section GeometryTwo

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Rigidity time for `d = 2`: `h^n_{α₁}` when `α = topRightLabel π`, and
`h^n_{α₀} + 4 * h^n_{α₁}` otherwise (when `α = botRightLabel π`). -/
noncomputable def twoRigidityTime (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (α : 𝒜) : ℕ :=
  let := Classical.propDecidable
  if α = topRightLabel π then rauzyTowerHeightIter π ℓ n (topRightLabel π)
  else rauzyTowerHeightIter π ℓ n (botRightLabel π) +
    4 * rauzyTowerHeightIter π ℓ n (topRightLabel π)

lemma twoRigidityTime_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (α : 𝒜) :
    twoRigidityTime π ℓ n α =
      (let := Classical.propDecidable
       if α = topRightLabel π then rauzyTowerHeightIter π ℓ n (topRightLabel π)
       else rauzyTowerHeightIter π ℓ n (botRightLabel π) +
         4 * rauzyTowerHeightIter π ℓ n (topRightLabel π)) := by
  rfl

lemma twoRigidityTime_topRight (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) :
    twoRigidityTime π ℓ n (topRightLabel π) = rauzyTowerHeightIter π ℓ n (topRightLabel π) := by
  classical
  rw [twoRigidityTime_def]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma twoRigidityTime_of_ne_topRight (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) {α : 𝒜}
    (hne : α ≠ topRightLabel π) :
    twoRigidityTime π ℓ n α = rauzyTowerHeightIter π ℓ n (botRightLabel π) +
      4 * rauzyTowerHeightIter π ℓ n (topRightLabel π) := by
  classical
  rw [twoRigidityTime_def]; dsimp only
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

private lemma botRight_ne_topRight {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) : botRightLabel π ≠ topRightLabel π := by
  intro h
  have h0 := hπ.coe_top_botRightLabel
  have h1 : (π.top (topRightLabel π) : ℕ) = 1 := by rw [coe_top_topRightLabel, hd2]
  rw [h] at h0; omega

private lemma eq_botRight_or_topRight {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) (β : 𝒜) : β = botRightLabel π ∨ β = topRightLabel π := by
  have hlt : (π.top β : ℕ) < 2 := hd2 ▸ (π.top β).isLt
  have h0 := hπ.coe_top_botRightLabel
  have h1 : (π.top (topRightLabel π) : ℕ) = 1 := by rw [coe_top_topRightLabel, hd2]
  by_cases hb : (π.top β : ℕ) = 0
  · exact Or.inl (π.top.injective (Fin.ext (by omega)))
  · exact Or.inr (π.top.injective (Fin.ext (by omega)))

lemma rauzyTowerHeightIter_le_twoRigidityTime {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) (ℓ : 𝒜 → ℝ) (n : ℕ) (α : 𝒜) :
    rauzyTowerHeightIter π ℓ n α ≤ twoRigidityTime π ℓ n α := by
  rcases eq_botRight_or_topRight hπ hd2 α with rfl | rfl
  · rw [twoRigidityTime_of_ne_topRight π ℓ n (botRight_ne_topRight hπ hd2)]
    exact Nat.le_add_right _ _
  · rw [twoRigidityTime_topRight]

private lemma ietTotalLength_two {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) (v : 𝒜 → ℝ) :
    ietTotalLength v = v (botRightLabel π) + v (topRightLabel π) := by
  classical
  have huniv : (Finset.univ : Finset 𝒜) = {botRightLabel π, topRightLabel π} := by
    ext β; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_botRight_or_topRight hπ hd2 β
  rw [ietTotalLength_apply, huniv, Finset.sum_pair (botRight_ne_topRight hπ hd2)]

private lemma ietTopLeft_botRight {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (v : 𝒜 → ℝ) :
    ietTopLeft π v (botRightLabel π) = 0 := by
  rw [ietTopLeft_def]
  exact Finset.sum_eq_zero fun β hβ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    have hlt : (π.top β : ℕ) < (π.top (botRightLabel π) : ℕ) := hβ
    rw [hπ.coe_top_botRightLabel] at hlt; omega

private lemma ietTopRight_botRight {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (v : 𝒜 → ℝ) :
    ietTopRight π v (botRightLabel π) = v (botRightLabel π) := by
  rw [ietTopRight_eq_add, ietTopLeft_botRight hπ, zero_add]

private lemma ietTopLeft_topRight {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) (v : 𝒜 → ℝ) :
    ietTopLeft π v (topRightLabel π) = v (botRightLabel π) := by
  rw [ietTopLeft_topRightLabel, ietTotalLength_two hπ hd2]; ring

private lemma ietTopRight_topRight {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) (v : 𝒜 → ℝ) :
    ietTopRight π v (topRightLabel π) = v (botRightLabel π) + v (topRightLabel π) := by
  rw [ietTopRight_eq_add, ietTopLeft_topRight hπ hd2]

private lemma ietTopLeft_swap_topRight {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (v : 𝒜 → ℝ) :
    ietTopLeft π.swap v (topRightLabel π) = 0 := by
  rw [ietTopLeft_def]
  exact Finset.sum_eq_zero fun β hβ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    simp only [PermPair.swap_top] at hβ
    have hlt : (π.bot β : ℕ) < (π.bot (topRightLabel π) : ℕ) := hβ
    rw [hπ.coe_bot_topRightLabel] at hlt; omega

private lemma ietMap_two_left {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {v : 𝒜 → ℝ} (hv : ∀ β, 0 ≤ v β) {x : ℝ}
    (hx : x ∈ Ico 0 (v (botRightLabel π))) :
    ietMap π v x = x + v (topRightLabel π) := by
  have hmem : x ∈ ietTopSubinterval π v (botRightLabel π) := by
    rw [mem_ietTopSubinterval_iff, ietTopLeft_botRight hπ, ietTopRight_botRight hπ]; exact hx
  rw [ietMap_of_mem_ietTopSubinterval hv hmem, ietTranslationVec_apply,
    ietTopLeft_swap_botRightLabel, ietTotalLength_two hπ hd2, ietTopLeft_botRight hπ]; ring

private lemma ietMap_two_right {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {v : 𝒜 → ℝ} (hv : ∀ β, 0 ≤ v β) {x : ℝ}
    (hx : x ∈ Ico (v (botRightLabel π)) (v (botRightLabel π) + v (topRightLabel π))) :
    ietMap π v x = x - v (botRightLabel π) := by
  have hmem : x ∈ ietTopSubinterval π v (topRightLabel π) := by
    rw [mem_ietTopSubinterval_iff, ietTopLeft_topRight hπ hd2, ietTopRight_topRight hπ hd2]
    exact hx
  rw [ietMap_of_mem_ietTopSubinterval hv hmem, ietTranslationVec_apply,
    ietTopLeft_swap_topRight hπ, ietTopLeft_topRight hπ hd2]; ring

private lemma ietMap_swap_two_left {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {v : 𝒜 → ℝ} (hv : ∀ β, 0 ≤ v β) {x : ℝ}
    (hx : x ∈ Ico 0 (v (topRightLabel π))) :
    ietMap π.swap v x = x + v (botRightLabel π) := by
  have hmem : x ∈ ietTopSubinterval π.swap v (topRightLabel π) := by
    rw [mem_ietTopSubinterval_iff, ietTopLeft_swap_topRight hπ, ietTopRight_eq_add,
      ietTopLeft_swap_topRight hπ, zero_add]; exact hx
  rw [ietMap_of_mem_ietTopSubinterval hv hmem, ietTranslationVec_swap, Pi.neg_apply,
    ietTranslationVec_apply, ietTopLeft_swap_topRight hπ, ietTopLeft_topRight hπ hd2]; ring

private lemma bounds_of_mem_simplexSetTwo {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v)
    (hmem : rvProj v ∈ simplexSetTwo π) :
    (39 / 200 : ℝ) * ietTotalLength v < v (botRightLabel π) ∧
      v (botRightLabel π) < (41 / 200 : ℝ) * ietTotalLength v ∧
      (159 / 200 : ℝ) * ietTotalLength v < v (topRightLabel π) ∧
      v (topRightLabel π) < (161 / 200 : ℝ) * ietTotalLength v := by
  have hL := hv.ietTotalLength_pos
  have hbox := mem_openBoxTwo_iff.mp (mem_simplexSetTwo_iff.mp hmem).1
  have hscale : v (botRightLabel π) = ietTotalLength v * rvProj v (botRightLabel π) := by
    rw [rvProj_def, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  have hlo : (39 / 200 : ℝ) * ietTotalLength v < v (botRightLabel π) := by
    rw [hscale]; nlinarith [hbox.1]
  have hhi : v (botRightLabel π) < (41 / 200 : ℝ) * ietTotalLength v := by
    rw [hscale]; nlinarith [hbox.2]
  have hsum := ietTotalLength_two hπ hd2 v
  exact ⟨hlo, hhi, by linarith, by linarith⟩

end GeometryTwo

/-! ### 3. Floor Decomposition, Birkhoff Sums, and Distance Estimates -/

section CaseAnalysisTwo

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma hind_ne {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    (n : ℕ) :
    ∀ k < n, rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
      rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)) := fun k _ ↦ hind.2 k

omit [Nonempty 𝒜] in
private lemma iterate_ietMap_zpow_neg {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    (k : ℕ) (x : ℝ) :
    (ietMap π ℓ)^[k] ((ietRealPerm π hℓ ^ (-(k : ℤ))) x) = x := by
  rw [← ietRealPerm_zpow_natCast π hℓ, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
    zpow_zero, Equiv.Perm.coe_one, id_eq]

omit [Nonempty 𝒜] in
private lemma zpow_neg_iterate_ietMap {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    (k : ℕ) (x : ℝ) :
    (ietRealPerm π hℓ ^ (-(k : ℤ))) ((ietMap π ℓ)^[k] x) = x := by
  rw [← ietRealPerm_zpow_natCast π hℓ, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
    zpow_zero, Equiv.Perm.coe_one, id_eq]

omit [Nonempty 𝒜] in
private lemma zpow_neg_iterate_of_le (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    {i j : ℕ} (hij : i ≤ j) (x : ℝ) :
    (ietRealPerm π hℓ ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] x) = (ietMap π ℓ)^[j - i] x := by
  rw [← ietRealPerm_zpow_natCast π hℓ, ← ietRealPerm_zpow_natCast π hℓ,
    ← Equiv.Perm.mul_apply, ← zpow_add]
  congr 2; omega

omit [Nonempty 𝒜] in
private lemma zpow_neg_iterate_of_gt (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    {i j h : ℕ} (hij : j < i) (hi : i < h) (x : ℝ) :
    (ietRealPerm π hℓ ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] x) =
      (ietMap π ℓ)^[h - (i - j)] ((ietRealPerm π hℓ ^ (-(h : ℤ))) x) := by
  rw [← ietRealPerm_zpow_natCast π hℓ, ← ietRealPerm_zpow_natCast π hℓ,
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add]
  congr 2; omega

private lemma image_Ico_of_eq_add {f : ℝ → ℝ} {l r δ : ℝ} (h : ∀ x ∈ Ico l r, f x = x + δ) :
    f '' Ico l r = Ico (l + δ) (r + δ) :=
  Subset.antisymm (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ h x hx ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun y hy ↦ ⟨y - δ, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by
      rw [h _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring⟩

private lemma image_Ioo_of_eq_add {f : ℝ → ℝ} {l r δ : ℝ} (h : ∀ x ∈ Ioo l r, f x = x + δ) :
    f '' Ioo l r = Ioo (l + δ) (r + δ) :=
  Subset.antisymm (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ h x hx ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun y hy ↦ ⟨y - δ, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by
      rw [h _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring⟩

private lemma sum_range_cyclic_shift {G : Type*} [AddCommMonoid G] {N k : ℕ} (hk : k ≤ N)
    (f g : ℕ → G) :
    (∑ r ∈ Finset.range (N - k), g (r + k)) + (∑ r ∈ Finset.range k, f r) =
      ∑ m ∈ Finset.range N, if m < k then f m else g m := by
  have hsplit : Finset.range N = Finset.range k ∪ Finset.Ico k N := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm])
    (Finset.sum_nbij (· + k)
      (fun r hr ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun m hm ↦ ⟨m - k, by
        simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega, by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hm; dsimp only; omega⟩)
      (fun r _ ↦ by simp [show ¬ r + k < k by omega]))

private lemma birkhoffSum_split_range {X G : Type*} [AddCommMonoid G] (T : X → X) (φ : X → G)
    (a b : ℕ) (x : X) :
    birkhoffSum T φ (a + b) x =
      (∑ r ∈ Finset.range a, φ (T^[r] x)) + ∑ r ∈ Finset.range b, φ (T^[r] (T^[a] x)) := by
  rw [birkhoffSum_add_right_apply, birkhoffSum, birkhoffSum]

private lemma open_floor_subset_Ioo_unit {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1)
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (β : 𝒜) {m : ℕ} (hm : m < rauzyTowerHeightIter π ℓ n β) :
    ∃ a : ℝ,
      (ietMap π ℓ)^[m] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β =
        Ico a (a + rauzyVeechLenIter n π ℓ β) ∧
      (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
          (ietTopRight π (rauzyVeechLenIter n π ℓ) β) =
        Ioo a (a + rauzyVeechLenIter n π ℓ β) ∧
      0 ≤ a ∧ a + rauzyVeechLenIter n π ℓ β ≤ 1 := by
  have hπ_irred := hπ.isIrreduciblePermPair (by omega)
  have hℓn := hind.isPosLengthVec hπ_irred (by omega) n
  obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred (by omega)
    hind.1 (hind_ne hind n) β hm
  rw [hperm] at hδ
  set a := ietTopLeft π (rauzyVeechLenIter n π ℓ) β + δ
  have hsub_eq : ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β =
      Ico (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β) := by ext x; exact mem_ietTopSubinterval_iff
  have hR_eq : ietTopRight π (rauzyVeechLenIter n π ℓ) β + δ = a + rauzyVeechLenIter n π ℓ β := by
    rw [ietTopRight_eq_add]; dsimp only [a]; ring
  have hIco : (ietMap π ℓ)^[m] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β =
      Ico a (a + rauzyVeechLenIter n π ℓ β) := by
    rw [hsub_eq, image_Ico_of_eq_add (fun x hx ↦ hδ x (hsub_eq.symm ▸ hx)), hR_eq]
  have hIoo : (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β) =
      Ioo a (a + rauzyVeechLenIter n π ℓ β) := by
    rw [image_Ioo_of_eq_add (fun x hx ↦ hδ x (Ioo_subset_Ico_self hx)), hR_eq]
  have hsub_unit : Ico a (a + rauzyVeechLenIter n π ℓ β) ⊆ Ico (0 : ℝ) 1 := by
    rw [← hIco]; rintro _ ⟨x, hx, rfl⟩
    have hmem := ((bijOn_ietMap π hind.1.nonneg).iterate m).mapsTo
      (ietInterval_rauzyVeechLenIter_subset hπ_irred (by omega) hind n
        (ietTopSubinterval_subset_ietInterval π hℓn.nonneg β hx))
    rwa [ietInterval_def, hℓ_sum] at hmem
  have hpos := hℓn.pos β
  refine ⟨a, hIco, hIoo, (hsub_unit ⟨le_rfl, by linarith⟩).1, ?_⟩
  by_contra hgt; push Not at hgt
  have hz : max a (1 : ℝ) ∈ Ico a (a + rauzyVeechLenIter n π ℓ β) :=
    ⟨le_max_left _ _, max_lt (by linarith) hgt⟩
  linarith [(hsub_unit hz).2, le_max_right a (1 : ℝ)]

private lemma antisymCocycle_eq_on_open_floor {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1)
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    {α β : 𝒜} {j m : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hm : m < rauzyTowerHeightIter π ℓ n β)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hne_floor : β ≠ α ∨ m ≠ j) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β))
    (hu₂ : u₂ ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β)) :
    antisymCocycle u₁ = antisymCocycle u₂ := by
  have hπ_irred := hπ.isIrreduciblePermPair (by omega)
  obtain ⟨a, hIco, hIoo, ha0, ha1⟩ := open_floor_subset_Ioo_unit hπ hd2 hℓ_sum hind hperm β hm
  have hnot_half : (1 / 2 : ℝ) ∉ Ico a (a + rauzyVeechLenIter n π ℓ β) := by
    rw [← hIco]
    have hdisj := pairwise_disjoint_rokhlinTowerLevelIter_of_forall_lt hπ_irred (by omega) hind.1
      (hind_ne hind n)
      (show (⟨β, ⟨m, hm⟩⟩ : Σ γ : 𝒜, Fin (rauzyTowerHeightIter π ℓ n γ)) ≠ ⟨α, ⟨j, hj⟩⟩ from by
        intro heq; rcases hne_floor with hβα | hmj
        · exact hβα (congrArg Sigma.fst heq)
        · cases heq; exact hmj rfl)
    rw [Function.onFun, Set.disjoint_left] at hdisj; dsimp only at hdisj; rw [hperm] at hdisj
    exact fun hmem ↦ hdisj hmem hhalf_lvl
  rw [hIoo] at hu₁ hu₂; rw [mem_Ico, not_and_or, not_le, not_lt] at hnot_half
  rcases hnot_half with hgt | hle
  · rw [antisymCocycle_of_mem_right ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩,
      antisymCocycle_of_mem_right ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩]
  · rw [antisymCocycle_of_mem_left ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩,
      antisymCocycle_of_mem_left ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩]

private lemma birkhoffSum_half_eq_zero_of_sub {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    {h : ℕ}
    (hsub : birkhoffSum (ietMap π ℓ) antisymCocycle h
        ((ietRealPerm π hind.1.nonneg ^ (-(h : ℤ))) (1 / 2)) -
      birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) =
        antisymCocycle ((ietRealPerm π hind.1.nonneg ^ (-(h : ℤ))) (1 / 2)))
    (hfwd_Ioo : (ietMap π ℓ)^[h] (1 / 2) ∈ Ioo (0 : ℝ) 1) :
    birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) = 0 := by
  set e := ietRealPerm π hind.1.nonneg
  have havoid_nat : ∀ k < h, (ietMap π ℓ)^[k] (1 / 2) ∉ Set.range (ietTopLeft π ℓ) := fun k _ ↦ by
    have hk := havoid (k : ℤ); rwa [ietRealPerm_zpow_natCast] at hk
  have hcancel :=
    hπ.birkhoffSum_antisymCocycle_two_mul_zpow_neg_half hind.1.nonneg hℓ_sum havoid_nat
  have h2h : birkhoffSum (ietMap π ℓ) antisymCocycle (2 * h) ((e ^ (-(h : ℤ))) (1 / 2)) =
      birkhoffSum (ietMap π ℓ) antisymCocycle h ((e ^ (-(h : ℤ))) (1 / 2)) +
        birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) := by
    rw [two_mul, birkhoffSum_add_right_apply, iterate_ietMap_zpow_neg]
  have hconj : (e ^ (-(h : ℤ))) (1 / 2) = unitInvolution ((ietMap π ℓ)^[h] (1 / 2)) := by
    have horb : ∀ k < h, (e ^ (k : ℤ)) (1 / 2) ∈
        ⋃ β : 𝒜, Ioo (ietTopLeft π ℓ β) (ietTopRight π ℓ β) := fun k hk ↦ by
      rw [ietRealPerm_zpow_natCast, mem_iUnion_Ioo_ietTop_iff π hind.1.nonneg]
      exact ⟨((bijOn_ietMap π hind.1.nonneg).iterate k).mapsTo
        (by rw [ietInterval_def, hℓ_sum]; norm_num), havoid_nat k hk⟩
    have hc := hπ.ietRealPerm_zpow_neg_intervalInvolution hind.1.nonneg horb
    rwa [hℓ_sum, ← unitInvolution_def, unitInvolution_half, ietRealPerm_zpow_natCast] at hc
  have hodd_f : antisymCocycle ((ietMap π ℓ)^[h] (1 / 2)) =
      -antisymCocycle ((e ^ (-(h : ℤ))) (1 / 2)) := by
    rw [hconj, unitInvolution_apply]
    exact isOddCocycle_iff.mp isOddCocycle_antisymCocycle _ hfwd_Ioo
  dsimp only [e] at hcancel hsub h2h hodd_f; omega

private lemma cancel_alpha_tower {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1)
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    {α : 𝒜} {j : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    {y y' : ℕ → ℝ} {val : ℝ} (hyj : y j = val) (hy'j : y' j = 1 / 2)
    (hym : ∀ m < rauzyTowerHeightIter π ℓ n α,
      y m ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) α))
    (hy'm : ∀ m < rauzyTowerHeightIter π ℓ n α,
      y' m ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) α)) :
    (∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n α), antisymCocycle (y m)) -
      (∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n α), antisymCocycle (y' m)) =
      antisymCocycle val := by
  rw [← Finset.sum_sub_distrib,
    Finset.sum_eq_single j (fun m hm hmj ↦ by
      have hm_lt := Finset.mem_range.mp hm
      rw [antisymCocycle_eq_on_open_floor hπ hd2 hℓ_sum hind hperm hj hm_lt hhalf_lvl
        (Or.inr hmj) (hym m hm_lt) (hy'm m hm_lt), sub_self])
      (fun h ↦ absurd (Finset.mem_range.mpr hj) h),
    hyj, hy'j, antisymCocycle_half, sub_zero]

private lemma cancel_other_tower {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1)
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    {α β : 𝒜} (hβα : β ≠ α) {j : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    {w w' : ℕ → ℝ}
    (hwm : ∀ m < rauzyTowerHeightIter π ℓ n β,
      w m ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β))
    (hw'm : ∀ m < rauzyTowerHeightIter π ℓ n β,
      w' m ∈ (ietMap π ℓ)^[m] '' Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β)) :
    (∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n β), antisymCocycle (w m)) -
      (∑ m ∈ Finset.range (rauzyTowerHeightIter π ℓ n β), antisymCocycle (w' m)) = 0 := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun m hm ↦ by
    have hm_lt := Finset.mem_range.mp hm
    rw [antisymCocycle_eq_on_open_floor hπ hd2 hℓ_sum hind hperm hj hm_lt hhalf_lvl
      (Or.inl hβα) (hwm m hm_lt) (hw'm m hm_lt), sub_self]

/-- Unified single-step tower decomposition for a base point `z` in `I_{α₁}^\circ` with
`h = h_{α₁}`. -/
private lemma case1_floor_decomp {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π) {j i : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n (topRightLabel π))
    (hi : i < minTowerHeight n π ℓ) {z : ℝ}
    (hz : z ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) (topRightLabel π))
      (ietTopRight π (rauzyVeechLenIter n π ℓ) (topRightLabel π)))
    (hfwd : i ≤ j → ietMap π (rauzyVeechLenIter n π ℓ) z ∈
      Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) (topRightLabel π))
        (ietTopRight π (rauzyVeechLenIter n π ℓ) (topRightLabel π)))
    (hbwd : j < i → ietMap π.swap (rauzyVeechLenIter n π ℓ) z ∈
      Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) (topRightLabel π))
        (ietTopRight π (rauzyVeechLenIter n π ℓ) (topRightLabel π))) :
    let α₁ := topRightLabel π
    let h₁ := rauzyTowerHeightIter π ℓ n α₁
    let x := (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)
    ∃ y : ℕ → ℝ,
      birkhoffSum (ietMap π ℓ) antisymCocycle h₁ x = ∑ m ∈ Finset.range h₁, antisymCocycle (y m) ∧
      y j = (ietMap π ℓ)^[j] z ∧
      ∀ m < h₁, y m ∈ (ietMap π ℓ)^[m] ''
        Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α₁)
          (ietTopRight π (rauzyVeechLenIter n π ℓ) α₁) := by
  intro α₁ h₁ x
  change j < h₁ at hj
  have hπ_irred := hπ.isIrreduciblePermPair (by omega)
  have hℓn := hind.isPosLengthVec hπ_irred (by omega) n
  set ℓn := rauzyVeechLenIter n π ℓ
  have hi_lt : i < h₁ := lt_of_lt_of_le hi (minTowerHeight_le n π ℓ α₁)
  have hret : ∀ u ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁),
      (ietMap π ℓ)^[h₁] u = ietMap π ℓn u := fun u hu ↦ by
    have h1 := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred (by omega) hind.1
      (hind_ne hind n) (β := α₁) (by rw [hperm]; exact Ioo_subset_Ico_self hu)
    rwa [hperm] at h1
  by_cases hij : i ≤ j
  · have hx_eq : x = (ietMap π ℓ)^[j - i] z := zpow_neg_iterate_of_le π hind.1.nonneg hij z
    let y : ℕ → ℝ := fun m ↦
      if m < j - i then (ietMap π ℓ)^[m] (ietMap π ℓn z) else (ietMap π ℓ)^[m] z
    refine ⟨y, ?_, by simp [y, show ¬ j < j - i by omega], fun m _ ↦ by
      dsimp only [y]; split_ifs
      · exact ⟨ietMap π ℓn z, hfwd hij, rfl⟩
      · exact ⟨z, hz, rfl⟩⟩
    conv_lhs => rw [show h₁ = (h₁ - (j - i)) + (j - i) by omega]
    rw [birkhoffSum_split_range, hx_eq,
      show (ietMap π ℓ)^[h₁ - (j - i)] ((ietMap π ℓ)^[j - i] z) = ietMap π ℓn z by
        rw [← Function.iterate_add_apply, show h₁ - (j - i) + (j - i) = h₁ by omega, hret z hz]]
    simp only [← Function.iterate_add_apply]
    rw [sum_range_cyclic_shift (N := h₁) (k := j - i) (by omega)
      (fun m ↦ antisymCocycle ((ietMap π ℓ)^[m] (ietMap π ℓn z)))
      (fun m ↦ antisymCocycle ((ietMap π ℓ)^[m] z))]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [y]; split_ifs <;> rfl
  · push Not at hij
    have hb := hbwd hij
    have hinv : (ietRealPerm π hind.1.nonneg ^ (-(h₁ : ℤ))) z = ietMap π.swap ℓn z := by
      have h1 := hret _ hb; rw [ietMap_ietMap_swap π hℓn.nonneg] at h1
      conv_lhs => rw [← h1]
      exact zpow_neg_iterate_ietMap hind.1.nonneg _ _
    have hx_eq : x = (ietMap π ℓ)^[h₁ - (i - j)] (ietMap π.swap ℓn z) := by
      dsimp only [x]; rw [zpow_neg_iterate_of_gt π hind.1.nonneg hij hi_lt, hinv]
    let y : ℕ → ℝ := fun m ↦
      if m < h₁ - (i - j) then (ietMap π ℓ)^[m] z else (ietMap π ℓ)^[m] (ietMap π.swap ℓn z)
    refine ⟨y, ?_, by simp [y, show j < h₁ - (i - j) by omega], fun m _ ↦ by
      dsimp only [y]; split_ifs
      · exact ⟨z, hz, rfl⟩
      · exact ⟨ietMap π.swap ℓn z, hb, rfl⟩⟩
    conv_lhs => rw [show h₁ = (i - j) + (h₁ - (i - j)) by omega]
    rw [birkhoffSum_split_range, hx_eq,
      show (ietMap π ℓ)^[i - j] ((ietMap π ℓ)^[h₁ - (i - j)] (ietMap π.swap ℓn z)) = z by
        rw [← Function.iterate_add_apply, show (i - j) + (h₁ - (i - j)) = h₁ by omega,
          hret _ hb, ietMap_ietMap_swap π hℓn.nonneg]]
    have hrew := sum_range_cyclic_shift (N := h₁) (k := h₁ - (i - j)) (by omega)
      (fun m ↦ antisymCocycle ((ietMap π ℓ)^[m] z))
      (fun m ↦ antisymCocycle ((ietMap π ℓ)^[m] (ietMap π.swap ℓn z)))
    rw [show h₁ - (h₁ - (i - j)) = i - j by omega] at hrew
    simp only [← Function.iterate_add_apply]
    rw [hrew]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [y]; split_ifs <;> rfl

/-- Five-step tower decomposition in Case 2 (`α = α₀`, `h = h_{α₀} + 4 h_{α₁}`). -/
private lemma case2_floor_decomp {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π)
    (htwo : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetTwo π)
    {j i : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n (botRightLabel π))
    (hi : i < minTowerHeight n π ℓ) {z : ℝ}
    (hz : z ∈ Ioo (rauzyVeechLenIter n π ℓ (botRightLabel π) / 4)
      (3 * rauzyVeechLenIter n π ℓ (botRightLabel π) / 4)) :
    let α₀ := botRightLabel π; let α₁ := topRightLabel π
    let h₀ := rauzyTowerHeightIter π ℓ n α₀; let h₁ := rauzyTowerHeightIter π ℓ n α₁
    let x := (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)
    ∃ (y w₁ w₂ w₃ w₄ : ℕ → ℝ),
      birkhoffSum (ietMap π ℓ) antisymCocycle (h₀ + 4 * h₁) x =
        (∑ m ∈ Finset.range h₀, antisymCocycle (y m)) +
          (∑ m ∈ Finset.range h₁, antisymCocycle (w₁ m)) +
          (∑ m ∈ Finset.range h₁, antisymCocycle (w₂ m)) +
          (∑ m ∈ Finset.range h₁, antisymCocycle (w₃ m)) +
          (∑ m ∈ Finset.range h₁, antisymCocycle (w₄ m)) ∧
      y j = (ietMap π ℓ)^[j] z ∧
      (∀ m < h₀, y m ∈ (ietMap π ℓ)^[m] ''
        Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α₀)
          (ietTopRight π (rauzyVeechLenIter n π ℓ) α₀)) ∧
      (∀ w ∈ ({w₁, w₂, w₃, w₄} : Set (ℕ → ℝ)), ∀ m < h₁, w m ∈ (ietMap π ℓ)^[m] ''
        Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α₁)
          (ietTopRight π (rauzyVeechLenIter n π ℓ) α₁)) := by
  intro α₀ α₁ h₀ h₁ x
  change j < h₀ at hj
  have hπ_irred := hπ.isIrreduciblePermPair (by omega)
  have hℓn := hind.isPosLengthVec hπ_irred (by omega) n
  set ℓn := rauzyVeechLenIter n π ℓ; set L := ietTotalLength ℓn
  have hL_eq : L = ℓn α₀ + ℓn α₁ := ietTotalLength_two hπ hd2 ℓn
  obtain ⟨hα₀_lo, hα₀_hi, hα₁_lo, hα₁_hi⟩ := bounds_of_mem_simplexSetTwo hπ hd2 hℓn htwo
  have hL_pos := hℓn.ietTotalLength_pos
  have hI₀ : Ioo (ietTopLeft π ℓn α₀) (ietTopRight π ℓn α₀) = Ioo 0 (ℓn α₀) := by
    rw [ietTopLeft_botRight hπ, ietTopRight_botRight hπ]
  have hI₁ : Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) = Ioo (ℓn α₀) (ℓn α₀ + ℓn α₁) := by
    rw [ietTopLeft_topRight hπ hd2, ietTopRight_topRight hπ hd2]
  have hz₀ : z ∈ Ioo (ietTopLeft π ℓn α₀) (ietTopRight π ℓn α₀) := by
    rw [hI₀]; exact ⟨by linarith [hz.1, hℓn.pos α₀], by linarith [hz.2, hℓn.pos α₀]⟩
  set z₁ := z + ℓn α₁; set z₂ := z + ℓn α₁ - ℓn α₀; set z₃ := z + ℓn α₁ - 2 * ℓn α₀
  set z₄ := z + ℓn α₁ - 3 * ℓn α₀; set z₅ := z + ℓn α₁ - 4 * ℓn α₀; set zm1 := z + ℓn α₀
  have hz₁ : z₁ ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
    rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz₂ : z₂ ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
    rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz₃ : z₃ ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
    rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz₄ : z₄ ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
    rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz₅ : z₅ ∈ Ioo (ietTopLeft π ℓn α₀) (ietTopRight π ℓn α₀) := by
    rw [hI₀]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzm1 : zm1 ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
    rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hret : ∀ (β : 𝒜) {u : ℝ}, u ∈ Ioo (ietTopLeft π ℓn β) (ietTopRight π ℓn β) →
      (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β] u = ietMap π ℓn u := fun β u hu ↦ by
    have h1 := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred (by omega) hind.1
      (hind_ne hind n) (β := β) (by rw [hperm]; exact Ioo_subset_Ico_self hu)
    rwa [hperm] at h1
  have hs0 : (ietMap π ℓ)^[h₀] z = z₁ := by
    rw [hret α₀ hz₀, ietMap_two_left hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₀ ▸ hz₀))]
  have hs1 : (ietMap π ℓ)^[h₁] z₁ = z₂ := by
    rw [hret α₁ hz₁, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hz₁))]
  have hs2 : (ietMap π ℓ)^[h₁] z₂ = z₃ := by
    rw [hret α₁ hz₂, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hz₂))]
    dsimp only [z₂, z₃]; ring
  have hs3 : (ietMap π ℓ)^[h₁] z₃ = z₄ := by
    rw [hret α₁ hz₃, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hz₃))]
    dsimp only [z₃, z₄]; ring
  have hs4 : (ietMap π ℓ)^[h₁] z₄ = z₅ := by
    rw [hret α₁ hz₄, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hz₄))]
    dsimp only [z₄, z₅]; ring
  have hsm1 : (ietMap π ℓ)^[h₁] zm1 = z := by
    rw [hret α₁ hzm1, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hzm1))]
    dsimp only [zm1]; ring
  have hstep_birk : ∀ (a b : ℕ) (u : ℝ),
      birkhoffSum (ietMap π ℓ) antisymCocycle (a + b) u =
        (∑ r ∈ Finset.range a, antisymCocycle ((ietMap π ℓ)^[r] u)) +
          birkhoffSum (ietMap π ℓ) antisymCocycle b ((ietMap π ℓ)^[a] u) := fun a b u ↦ by
    rw [birkhoffSum_add_right_apply, birkhoffSum]
  by_cases hij : i ≤ j
  · have hx_eq : x = (ietMap π ℓ)^[j - i] z := zpow_neg_iterate_of_le π hind.1.nonneg hij z
    let y : ℕ → ℝ := fun m ↦ if m < j - i then (ietMap π ℓ)^[m] z₅ else (ietMap π ℓ)^[m] z
    refine ⟨y, fun m ↦ (ietMap π ℓ)^[m] z₁, fun m ↦ (ietMap π ℓ)^[m] z₂,
      fun m ↦ (ietMap π ℓ)^[m] z₃, fun m ↦ (ietMap π ℓ)^[m] z₄, ?_,
      by simp [y, show ¬ j < j - i by omega], fun m _ ↦ by
        dsimp only [y]; split_ifs
        · exact ⟨z₅, hz₅, rfl⟩
        · exact ⟨z, hz₀, rfl⟩,
      fun w hw m _ ↦ by
        rcases hw with rfl | rfl | rfl | rfl
        · exact ⟨z₁, hz₁, rfl⟩
        · exact ⟨z₂, hz₂, rfl⟩
        · exact ⟨z₃, hz₃, rfl⟩
        · exact ⟨z₄, hz₄, rfl⟩⟩
    rw [show h₀ + 4 * h₁ = (h₀ - (j - i)) + (h₁ + (h₁ + (h₁ + (h₁ + (j - i))))) by omega,
      hstep_birk, hx_eq,
      show (ietMap π ℓ)^[h₀ - (j - i)] ((ietMap π ℓ)^[j - i] z) = z₁ by
        rw [← Function.iterate_add_apply, show h₀ - (j - i) + (j - i) = h₀ by omega, hs0],
      hstep_birk, hs1, hstep_birk, hs2, hstep_birk, hs3, birkhoffSum_split_range, hs4]
    simp only [← Function.iterate_add_apply]
    have hrew := sum_range_cyclic_shift (N := h₀) (k := j - i) (by omega)
      (fun m ↦ antisymCocycle ((ietMap π ℓ)^[m] z₅))
      (fun m ↦ antisymCocycle ((ietMap π ℓ)^[m] z))
    have hy_eq : (∑ m ∈ Finset.range h₀,
        if m < j - i then antisymCocycle ((ietMap π ℓ)^[m] z₅)
        else antisymCocycle ((ietMap π ℓ)^[m] z)) = ∑ m ∈ Finset.range h₀, antisymCocycle (y m) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [y]; split_ifs <;> rfl
    rw [hy_eq] at hrew; linarith
  · push Not at hij
    have hi_lt₁ : i < h₁ := lt_of_lt_of_le hi (minTowerHeight_le n π ℓ α₁)
    have hinv : (ietRealPerm π hind.1.nonneg ^ (-(h₁ : ℤ))) z = zm1 := by
      conv_lhs => rw [← hsm1]
      exact zpow_neg_iterate_ietMap hind.1.nonneg _ _
    have hx_eq : x = (ietMap π ℓ)^[h₁ - (i - j)] zm1 := by
      dsimp only [x]; rw [zpow_neg_iterate_of_gt π hind.1.nonneg hij hi_lt₁, hinv]
    let w₄ : ℕ → ℝ := fun m ↦
      if m < h₁ - (i - j) then (ietMap π ℓ)^[m] z₄ else (ietMap π ℓ)^[m] zm1
    refine ⟨fun m ↦ (ietMap π ℓ)^[m] z, fun m ↦ (ietMap π ℓ)^[m] z₁,
      fun m ↦ (ietMap π ℓ)^[m] z₂, fun m ↦ (ietMap π ℓ)^[m] z₃, w₄, ?_, rfl,
      fun m _ ↦ ⟨z, hz₀, rfl⟩, fun w hw m _ ↦ by
        rcases hw with rfl | rfl | rfl | rfl
        · exact ⟨z₁, hz₁, rfl⟩
        · exact ⟨z₂, hz₂, rfl⟩
        · exact ⟨z₃, hz₃, rfl⟩
        · dsimp only [w₄]; split_ifs
          · exact ⟨z₄, hz₄, rfl⟩
          · exact ⟨zm1, hzm1, rfl⟩⟩
    rw [show h₀ + 4 * h₁ = (i - j) + (h₀ + (h₁ + (h₁ + (h₁ + (h₁ - (i - j)))))) by omega,
      hstep_birk, hx_eq,
      show (ietMap π ℓ)^[i - j] ((ietMap π ℓ)^[h₁ - (i - j)] zm1) = z by
        rw [← Function.iterate_add_apply, show (i - j) + (h₁ - (i - j)) = h₁ by omega, hsm1],
      hstep_birk, hs0, hstep_birk, hs1, hstep_birk, hs2, birkhoffSum_split_range, hs3]
    simp only [← Function.iterate_add_apply]
    have hrew := sum_range_cyclic_shift (N := h₁) (k := h₁ - (i - j)) (by omega)
      (fun m ↦ antisymCocycle ((ietMap π ℓ)^[m] z₄))
      (fun m ↦ antisymCocycle ((ietMap π ℓ)^[m] zm1))
    rw [show h₁ - (h₁ - (i - j)) = i - j by omega] at hrew
    have hw_eq : (∑ m ∈ Finset.range h₁,
        if m < h₁ - (i - j) then antisymCocycle ((ietMap π ℓ)^[m] z₄)
        else antisymCocycle ((ietMap π ℓ)^[m] zm1)) =
        ∑ m ∈ Finset.range h₁, antisymCocycle (w₄ m) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [w₄]; split_ifs <;> rfl
    rw [hw_eq] at hrew; linarith

/-- Base half-width `w` for the `d = 2` Rohlin tower base `Ioo (p + w) (p + 2 w)`:
`ℓn α₁ / 40` when `α = topRightLabel π`, and `ℓn α₀ / 8` when `α = botRightLabel π`. -/
private noncomputable def twoBaseWidth (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (α : 𝒜) : ℝ :=
  let := Classical.propDecidable
  if α = topRightLabel π then rauzyVeechLenIter n π ℓ (topRightLabel π) / 40
  else rauzyVeechLenIter n π ℓ (botRightLabel π) / 8

/-- Unified `d = 2` tower estimates covering both `α = topRightLabel π` and
`α = botRightLabel π`: base inclusion, width bounds, displacement `< L_n`, and `S_h f = -1`. -/
private theorem two_tower_estimates {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1)
    (hind : IsInfinitelyRauzyInducible π ℓ)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (htwo : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetTwo π)
    {α : 𝒜} {j : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf_lvl : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hhalf_proj : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}) :
    let p := rauzyProj π ℓ n (1 / 2)
    let w := twoBaseWidth π ℓ n α
    let h := twoRigidityTime π ℓ n α
    0 < w ∧
    ietTotalLength (rauzyVeechLenIter n π ℓ) ≤ 80 * w ∧
    2 * w ≤ ietTotalLength (rauzyVeechLenIter n π ℓ) ∧
    Ioo (p + w) (p + 2 * w) ⊆
      Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) α) ∧
    (∀ {i : ℕ}, i < minTowerHeight n π ℓ → ∀ {z : ℝ}, z ∈ Ioo (p + w) (p + 2 * w) →
      let x := (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)
      |(ietMap π ℓ)^[h] x - x| < ietTotalLength (rauzyVeechLenIter n π ℓ) ∧
      birkhoffSum (ietMap π ℓ) antisymCocycle h x = -1) := by
  classical
  intro p w h
  have hπ_irred := hπ.isIrreduciblePermPair (by omega)
  have hℓn := hind.isPosLengthVec hπ_irred (by omega) n
  set ℓn := rauzyVeechLenIter n π ℓ; set L := ietTotalLength ℓn
  set α₀ := botRightLabel π; set α₁ := topRightLabel π
  set e := ietRealPerm π hind.1.nonneg
  have hL_pos := hℓn.ietTotalLength_pos
  have hL_eq : L = ℓn α₀ + ℓn α₁ := ietTotalLength_two hπ hd2 ℓn
  obtain ⟨hα₀_lo, hα₀_hi, hα₁_lo, hα₁_hi⟩ := bounds_of_mem_simplexSetTwo hπ hd2 hℓn htwo
  obtain ⟨hp_sub, _, hp_it⟩ := rauzyProj_mem_base_of_mem_level_of_forall_lt hπ_irred (by omega)
    hind.1 (hind_ne hind n) hj (by rwa [hperm])
  rw [hperm] at hp_sub
  have h0_lt : 0 < minTowerHeight n π ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (le_minTowerHeight_iff.mpr fun β ↦ rauzyTowerHeightIter_pos hπ_irred (by omega) hind n β)
  have hret : ∀ (β : 𝒜) {u : ℝ}, u ∈ Ioo (ietTopLeft π ℓn β) (ietTopRight π ℓn β) →
      (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β] u = ietMap π ℓn u := fun β u hu ↦ by
    have h1 := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred (by omega) hind.1
      (hind_ne hind n) (β := β) (by rw [hperm]; exact Ioo_subset_Ico_self hu)
    rwa [hperm] at h1
  have hI₀ : Ioo (ietTopLeft π ℓn α₀) (ietTopRight π ℓn α₀) = Ioo 0 (ℓn α₀) := by
    rw [ietTopLeft_botRight hπ, ietTopRight_botRight hπ]
  have hI₁ : Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) = Ioo (ℓn α₀) (ℓn α₀ + ℓn α₁) := by
    rw [ietTopLeft_topRight hπ hd2, ietTopRight_topRight hπ hd2]
  have hf_neg1 : ∀ {z : ℝ}, z ∈ Ioo (ietTopLeft π ℓn α) (ietTopRight π ℓn α) → p < z →
      antisymCocycle ((ietMap π ℓ)^[j] z) = -1 := by
    intro z hz_Ioo hpz
    obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred (by omega)
      hind.1 (hind_ne hind n) α hj
    rw [hperm] at hδ
    have h1 := hδ _ (Ioo_subset_Ico_self hz_Ioo)
    have h2 := hδ _ hp_sub
    obtain ⟨a, _, hIoo, _, ha1⟩ := open_floor_subset_Ioo_unit hπ hd2 hℓ_sum hind hperm α hj
    have hlt1 : (ietMap π ℓ)^[j] z < 1 :=
      lt_of_lt_of_le ((hIoo.symm ▸ ⟨z, hz_Ioo, rfl⟩ : (ietMap π ℓ)^[j] z ∈ Ioo a (a + ℓn α)).2) ha1
    exact antisymCocycle_of_mem_right ⟨by linarith, hlt1⟩
  rcases eq_botRight_or_topRight hπ hd2 α with rfl | rfl
  · -- Case 2: α = α₀ = botRightLabel π, h = h₀ + 4 * h₁
    have hne : α₀ ≠ α₁ := botRight_ne_topRight hπ hd2
    have hw_eq : w = ℓn α₀ / 8 := by
      dsimp only [w, twoBaseWidth]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    have hh_eq : h = rauzyTowerHeightIter π ℓ n α₀ + 4 * rauzyTowerHeightIter π ℓ n α₁ :=
      twoRigidityTime_of_ne_topRight π ℓ n hne
    set h₀ := rauzyTowerHeightIter π ℓ n α₀; set h₁ := rauzyTowerHeightIter π ℓ n α₁
    have hp_eq : p = ℓn α₀ / 2 := by
      rw [mem_ietTopSubinterval_iff, ietTopLeft_botRight hπ, ietTopRight_botRight hπ] at hp_sub
      rcases hhalf_proj with ⟨β, hβ⟩ | hmid
      · rw [rvCenter_def, hperm, ietCenter_eq_left_add_half] at hβ
        rcases eq_botRight_or_topRight hπ hd2 β with rfl | rfl
        · rw [ietTopLeft_botRight hπ, zero_add] at hβ; exact hβ.symm
        · rw [ietTopLeft_topRight hπ hd2] at hβ; linarith [hp_sub.2, hℓn.pos α₁]
      · rw [mem_singleton_iff] at hmid; linarith [hp_sub.2]
    have hsub_J : Ioo (p + w) (p + 2 * w) ⊆ Ioo (ℓn α₀ / 4) (3 * ℓn α₀ / 4) := fun z hz ↦ by
      rw [hp_eq, hw_eq] at hz
      exact ⟨by linarith [hz.1, hℓn.pos α₀], by linarith [hz.2, hℓn.pos α₀]⟩
    have hsub_Ioo : Ioo (p + w) (p + 2 * w) ⊆ Ioo (ietTopLeft π ℓn α₀) (ietTopRight π ℓn α₀) :=
      fun z hz ↦ by
        rw [hI₀]; have hJ := hsub_J hz
        exact ⟨by linarith [hJ.1, hℓn.pos α₀], by linarith [hJ.2, hℓn.pos α₀]⟩
    have hTh_J : ∀ z ∈ Ioo (ℓn α₀ / 4) (3 * ℓn α₀ / 4),
        (ietMap π ℓ)^[h] z = z + (L - 5 * ℓn α₀) ∧
        (ietMap π ℓ)^[h] (z + ℓn α₀) = z + ℓn α₁ - 3 * ℓn α₀ ∧
        (ietMap π ℓ)^[h₁] (z + ℓn α₀) = z := by
      intro z hz
      have hz0 : z ∈ Ioo (ietTopLeft π ℓn α₀) (ietTopRight π ℓn α₀) := by
        rw [hI₀]; exact ⟨by linarith [hz.1, hℓn.pos α₀], by linarith [hz.2, hℓn.pos α₀]⟩
      have hz1 : z + ℓn α₁ ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
        rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hz2 : z + ℓn α₁ - ℓn α₀ ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
        rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hz3 : z + ℓn α₁ - 2 * ℓn α₀ ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
        rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hz4 : z + ℓn α₁ - 3 * ℓn α₀ ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
        rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hzm1 : z + ℓn α₀ ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
        rw [hI₁]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hs0 : (ietMap π ℓ)^[h₀] z = z + ℓn α₁ := by
        rw [hret α₀ hz0, ietMap_two_left hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₀ ▸ hz0))]
      have hs1 : (ietMap π ℓ)^[h₁] (z + ℓn α₁) = z + ℓn α₁ - ℓn α₀ := by
        rw [hret α₁ hz1, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hz1))]
      have hs2 : (ietMap π ℓ)^[h₁] (z + ℓn α₁ - ℓn α₀) = z + ℓn α₁ - 2 * ℓn α₀ := by
        rw [hret α₁ hz2, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hz2))]; ring
      have hs3 : (ietMap π ℓ)^[h₁] (z + ℓn α₁ - 2 * ℓn α₀) = z + ℓn α₁ - 3 * ℓn α₀ := by
        rw [hret α₁ hz3, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hz3))]; ring
      have hs4 : (ietMap π ℓ)^[h₁] (z + ℓn α₁ - 3 * ℓn α₀) = z + (L - 5 * ℓn α₀) := by
        rw [hret α₁ hz4, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hz4))]
        linarith
      have hsm1 : (ietMap π ℓ)^[h₁] (z + ℓn α₀) = z := by
        rw [hret α₁ hzm1, ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hzm1))]
        ring
      refine ⟨?_, ?_, hsm1⟩
      · rw [hh_eq, show h₀ + 4 * h₁ = h₁ + (h₁ + (h₁ + (h₁ + h₀))) by omega,
          iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
          hs0, hs1, hs2, hs3, hs4]
      · rw [hh_eq, show h₀ + 4 * h₁ = h₁ + (h₁ + (h₁ + (h₀ + h₁))) by omega,
          iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
          hsm1, hs0, hs1, hs2, hs3]
    have hp_J : p ∈ Ioo (ℓn α₀ / 4) (3 * ℓn α₀ / 4) := by
      rw [hp_eq]; exact ⟨by linarith [hℓn.pos α₀], by linarith [hℓn.pos α₀]⟩
    have hsub_half : ∀ {i : ℕ}, i < minTowerHeight n π ℓ → ∀ {z : ℝ},
        z ∈ Ioo (ℓn α₀ / 4) (3 * ℓn α₀ / 4) →
        birkhoffSum (ietMap π ℓ) antisymCocycle h ((e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)) -
          birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) =
            antisymCocycle ((ietMap π ℓ)^[j] z) := by
      intro i hi z hz
      obtain ⟨y, w₁, w₂, w₃, w₄, hsum, hyj, hym, hwm⟩ :=
        case2_floor_decomp hπ hd2 hind hperm htwo hj hi hz
      obtain ⟨y', w₁', w₂', w₃', w₄', hsum', hy'j, hy'm, hw'm⟩ :=
        case2_floor_decomp hπ hd2 hind hperm htwo hj h0_lt hp_J
      rw [show (e ^ (-((0 : ℕ) : ℤ))) ((ietMap π ℓ)^[j] p) = 1 / 2 by
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq]
        exact hp_it] at hsum'
      rw [hp_it] at hy'j
      have hcy := cancel_alpha_tower hπ hd2 hℓ_sum hind hperm hj hhalf_lvl hyj hy'j hym hy'm
      have hc1 := cancel_other_tower hπ hd2 hℓ_sum hind hperm hne.symm hj hhalf_lvl
        (hwm w₁ (by simp)) (hw'm w₁' (by simp))
      have hc2 := cancel_other_tower hπ hd2 hℓ_sum hind hperm hne.symm hj hhalf_lvl
        (hwm w₂ (by simp)) (hw'm w₂' (by simp))
      have hc3 := cancel_other_tower hπ hd2 hℓ_sum hind hperm hne.symm hj hhalf_lvl
        (hwm w₃ (by simp)) (hw'm w₃' (by simp))
      have hc4 := cancel_other_tower hπ hd2 hℓ_sum hind hperm hne.symm hj hhalf_lvl
        (hwm w₄ (by simp)) (hw'm w₄' (by simp))
      rw [hh_eq, hsum, hsum']; linarith
    have hzero : birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) = 0 := by
      set u := p - (L - 5 * ℓn α₀)
      have hu_J : u ∈ Ioo (ℓn α₀ / 4) (3 * ℓn α₀ / 4) := by
        dsimp only [u]; rw [hp_eq]; exact ⟨by linarith, by linarith⟩
      have hThu : (ietMap π ℓ)^[h] u = p := by rw [(hTh_J u hu_J).1]; dsimp only [u]; ring
      have hnegh_p : (e ^ (-(h : ℤ))) p = u := by
        conv_lhs => rw [← hThu]; exact zpow_neg_iterate_ietMap hind.1.nonneg h u
      have hnegh_half : (e ^ (-(h : ℤ))) (1 / 2) = (ietMap π ℓ)^[j] u := by
        rw [← hnegh_p, ← hp_it, ← ietRealPerm_zpow_natCast π hind.1.nonneg,
          ← ietRealPerm_zpow_natCast π hind.1.nonneg, ← Equiv.Perm.mul_apply,
          ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]
      have hsub0 := hsub_half h0_lt hu_J
      simp only [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hsub0
      rw [← hnegh_half] at hsub0
      have hfwd_half : (ietMap π ℓ)^[h] (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
        obtain ⟨a, _, hIoo, ha0, ha1⟩ := open_floor_subset_Ioo_unit hπ hd2 hℓ_sum hind hperm α₀ hj
        have hThp_Ioo : (ietMap π ℓ)^[h] p ∈ Ioo (ietTopLeft π ℓn α₀) (ietTopRight π ℓn α₀) := by
          rw [(hTh_J p hp_J).1, hI₀, hp_eq]; exact ⟨by linarith, by linarith⟩
        have hmem : (ietMap π ℓ)^[h] (1 / 2) ∈ Ioo a (a + ℓn α₀) := by
          rw [← hIoo, show (ietMap π ℓ)^[h] (1 / 2) = (ietMap π ℓ)^[j] ((ietMap π ℓ)^[h] p) by
            rw [← hp_it, ← iterate_add_apply, add_comm, iterate_add_apply]]
          exact ⟨(ietMap π ℓ)^[h] p, hThp_Ioo, rfl⟩
        exact ⟨lt_of_le_of_lt ha0 hmem.1, lt_of_lt_of_le hmem.2 ha1⟩
      exact birkhoffSum_half_eq_zero_of_sub hπ hℓ_sum hind havoid hsub0 hfwd_half
    refine ⟨by rw [hw_eq]; linarith [hℓn.pos α₀], by rw [hw_eq]; linarith,
      by rw [hw_eq]; linarith, hsub_Ioo, fun {i} hi {z} hzB ↦ ?_⟩
    have hzJ := hsub_J hzB
    obtain ⟨hThz, hThzm1, hsm1⟩ := hTh_J z hzJ
    refine ⟨?_, ?_⟩
    · by_cases hij : i ≤ j
      · obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred
          (by omega) hind.1 (hind_ne hind n) α₀ (show j - i < h₀ by omega)
        rw [hperm] at hδ
        have hx_eq := zpow_neg_iterate_of_le π hind.1.nonneg hij z
        have hz5_sub : (ietMap π ℓ)^[h] z ∈ ietTopSubinterval π ℓn α₀ := by
          rw [hThz, mem_ietTopSubinterval_iff, ietTopLeft_botRight hπ, ietTopRight_botRight hπ]
          exact ⟨by linarith [hzJ.1], by linarith [hzJ.2]⟩
        rw [show (ietMap π ℓ)^[h] ((e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)) =
            (ietMap π ℓ)^[j - i] ((ietMap π ℓ)^[h] z) by
            rw [hx_eq, ← iterate_add_apply, add_comm, iterate_add_apply],
          hx_eq, hδ _ hz5_sub, hδ _ (Ioo_subset_Ico_self (hsub_Ioo hzB)), hThz,
          show z + (L - 5 * ℓn α₀) + δ - (z + δ) = L - 5 * ℓn α₀ by ring, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · push Not at hij
        have hi_lt₁ : i < h₁ := lt_of_lt_of_le hi (minTowerHeight_le n π ℓ α₁)
        obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred
          (by omega) hind.1 (hind_ne hind n) α₁ (show h₁ - (i - j) < h₁ by omega)
        rw [hperm] at hδ
        have hinv : (e ^ (-(h₁ : ℤ))) z = z + ℓn α₀ := by
          conv_lhs => rw [← hsm1]; exact zpow_neg_iterate_ietMap hind.1.nonneg _ _
        have hx_eq : (e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z) =
            (ietMap π ℓ)^[h₁ - (i - j)] (z + ℓn α₀) := by
          rw [zpow_neg_iterate_of_gt π hind.1.nonneg hij hi_lt₁, hinv]
        have hzm1_sub : z + ℓn α₀ ∈ ietTopSubinterval π ℓn α₁ := by
          rw [mem_ietTopSubinterval_iff, ietTopLeft_topRight hπ hd2, ietTopRight_topRight hπ hd2]
          exact ⟨by linarith [hzJ.1], by linarith [hzJ.2]⟩
        have hz4_sub : (ietMap π ℓ)^[h] (z + ℓn α₀) ∈ ietTopSubinterval π ℓn α₁ := by
          rw [hThzm1, mem_ietTopSubinterval_iff, ietTopLeft_topRight hπ hd2,
            ietTopRight_topRight hπ hd2]
          exact ⟨by linarith [hzJ.1], by linarith [hzJ.2]⟩
        rw [show (ietMap π ℓ)^[h] ((e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)) =
            (ietMap π ℓ)^[h₁ - (i - j)] ((ietMap π ℓ)^[h] (z + ℓn α₀)) by
            rw [hx_eq, ← iterate_add_apply, add_comm, iterate_add_apply],
          hx_eq, hδ _ hz4_sub, hδ _ hzm1_sub, hThzm1,
          show z + ℓn α₁ - 3 * ℓn α₀ + δ - (z + ℓn α₀ + δ) = L - 5 * ℓn α₀ by linarith, abs_lt]
        exact ⟨by linarith, by linarith⟩
    · have hsub := hsub_half hi hzJ
      rw [hzero, sub_zero] at hsub
      rw [hsub]
      exact hf_neg1 (hsub_Ioo hzB) (by linarith [hzB.1, hw_eq, hℓn.pos α₀])
  · -- Case 1: α = α₁ = topRightLabel π, h = h₁
    have hw_eq : w = ℓn α₁ / 40 := by
      dsimp only [w, twoBaseWidth]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hh_eq : h = rauzyTowerHeightIter π ℓ n α₁ := twoRigidityTime_topRight π ℓ n
    set h₁ := rauzyTowerHeightIter π ℓ n α₁
    have hp_bounds : L / 2 ≤ p ∧ p ≤ ℓn α₀ + ℓn α₁ / 2 := by
      rw [mem_ietTopSubinterval_iff, ietTopLeft_topRight hπ hd2,
        ietTopRight_topRight hπ hd2] at hp_sub
      rcases hhalf_proj with ⟨β, hβ⟩ | hmid
      · rw [rvCenter_def, hperm, ietCenter_eq_left_add_half] at hβ
        rcases eq_botRight_or_topRight hπ hd2 β with rfl | rfl
        · rw [ietTopLeft_botRight hπ, zero_add] at hβ; linarith [hp_sub.1, hℓn.pos α₀]
        · rw [ietTopLeft_topRight hπ hd2] at hβ; exact ⟨by linarith, by linarith⟩
      · rw [mem_singleton_iff] at hmid; exact ⟨by linarith, by linarith⟩
    have hp_Ioo : p ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
      rw [hI₁]; exact ⟨by linarith, by linarith⟩
    have hTnp_Ioo : ietMap π ℓn p ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
      rw [ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hp_Ioo)), hI₁]
      exact ⟨by linarith, by linarith⟩
    have hsub_Ioo : Ioo (p + w) (p + 2 * w) ⊆ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) :=
      fun z hz ↦ by rw [hI₁]; rw [hw_eq] at hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hsub_half : ∀ {i : ℕ}, i < minTowerHeight n π ℓ → ∀ {z : ℝ},
        z ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) →
        (i ≤ j → ietMap π ℓn z ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁)) →
        (j < i → ietMap π.swap ℓn z ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁)) →
        birkhoffSum (ietMap π ℓ) antisymCocycle h ((e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)) -
          birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) =
            antisymCocycle ((ietMap π ℓ)^[j] z) := by
      intro i hi z hz hfwd hbwd
      obtain ⟨y, hsum, hyj, hym⟩ := case1_floor_decomp hπ hd2 hind hperm hj hi hz hfwd hbwd
      obtain ⟨y', hsum', hy'j, hy'm⟩ := case1_floor_decomp hπ hd2 hind hperm hj h0_lt hp_Ioo
        (fun _ ↦ hTnp_Ioo) (fun hlt ↦ by omega)
      rw [show (e ^ (-((0 : ℕ) : ℤ))) ((ietMap π ℓ)^[j] p) = 1 / 2 by
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq]
        exact hp_it] at hsum'
      rw [hp_it] at hy'j
      rw [hh_eq, hsum, hsum']
      exact cancel_alpha_tower hπ hd2 hℓ_sum hind hperm hj hhalf_lvl hyj hy'j hym hy'm
    have hzero : birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) = 0 := by
      set u := p + ℓn α₀
      have hu_Ioo : u ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
        rw [hI₁]; dsimp only [u]; exact ⟨by linarith, by linarith⟩
      have hTnu : ietMap π ℓn u = p := by
        rw [ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hu_Ioo))]
        dsimp only [u]; ring
      have hThu : (ietMap π ℓ)^[h] u = p := by rw [hh_eq, hret α₁ hu_Ioo, hTnu]
      have hnegh_p : (e ^ (-(h : ℤ))) p = u := by
        conv_lhs => rw [← hThu]; exact zpow_neg_iterate_ietMap hind.1.nonneg h u
      have hnegh_half : (e ^ (-(h : ℤ))) (1 / 2) = (ietMap π ℓ)^[j] u := by
        rw [← hnegh_p, ← hp_it, ← ietRealPerm_zpow_natCast π hind.1.nonneg,
          ← ietRealPerm_zpow_natCast π hind.1.nonneg, ← Equiv.Perm.mul_apply,
          ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]
      have hsub0 := hsub_half h0_lt hu_Ioo (fun _ ↦ by rwa [hTnu]) (fun hlt ↦ by omega)
      simp only [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hsub0
      rw [← hnegh_half] at hsub0
      have hfwd_half : (ietMap π ℓ)^[h] (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
        obtain ⟨a, _, hIoo, ha0, ha1⟩ := open_floor_subset_Ioo_unit hπ hd2 hℓ_sum hind hperm α₁ hj
        have hmem : (ietMap π ℓ)^[h] (1 / 2) ∈ Ioo a (a + ℓn α₁) := by
          rw [← hIoo, show (ietMap π ℓ)^[h] (1 / 2) = (ietMap π ℓ)^[j] ((ietMap π ℓ)^[h] p) by
            rw [← hp_it, ← iterate_add_apply, add_comm, iterate_add_apply], hh_eq, hret α₁ hp_Ioo]
          exact ⟨ietMap π ℓn p, hTnp_Ioo, rfl⟩
        exact ⟨lt_of_le_of_lt ha0 hmem.1, lt_of_lt_of_le hmem.2 ha1⟩
      exact birkhoffSum_half_eq_zero_of_sub hπ hℓ_sum hind havoid hsub0 hfwd_half
    refine ⟨by rw [hw_eq]; linarith [hℓn.pos α₁], by rw [hw_eq]; linarith,
      by rw [hw_eq]; linarith, hsub_Ioo, fun {i} hi {z} hzB ↦ ?_⟩
    have hz_Ioo := hsub_Ioo hzB
    have hTnz_eq : ietMap π ℓn z = z - ℓn α₀ :=
      ietMap_two_right hπ hd2 hℓn.nonneg (Ioo_subset_Ico_self (hI₁ ▸ hz_Ioo))
    have hTnz_Ioo : ietMap π ℓn z ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
      rw [hTnz_eq, hI₁]; rw [hw_eq] at hzB; exact ⟨by linarith [hzB.1], by linarith [hzB.2]⟩
    have hTnsz_eq : ietMap π.swap ℓn z = z + ℓn α₀ := by
      rw [hw_eq] at hzB
      exact ietMap_swap_two_left hπ hd2 hℓn.nonneg ⟨by linarith [hzB.1], by linarith [hzB.2]⟩
    have hTnsz_Ioo : ietMap π.swap ℓn z ∈ Ioo (ietTopLeft π ℓn α₁) (ietTopRight π ℓn α₁) := by
      rw [hTnsz_eq, hI₁]; rw [hw_eq] at hzB; exact ⟨by linarith [hzB.1], by linarith [hzB.2]⟩
    refine ⟨?_, ?_⟩
    · by_cases hij : i ≤ j
      · obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred
          (by omega) hind.1 (hind_ne hind n) α₁ (show j - i < h₁ by omega)
        rw [hperm] at hδ
        have hx_eq := zpow_neg_iterate_of_le π hind.1.nonneg hij z
        rw [show (ietMap π ℓ)^[h] ((e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)) =
            (ietMap π ℓ)^[j - i] ((ietMap π ℓ)^[h] z) by
            rw [hx_eq, ← iterate_add_apply, add_comm, iterate_add_apply],
          hh_eq, hret α₁ hz_Ioo, hx_eq, hδ _ (Ioo_subset_Ico_self hTnz_Ioo),
          hδ _ (Ioo_subset_Ico_self hz_Ioo), hTnz_eq,
          show z - ℓn α₀ + δ - (z + δ) = -ℓn α₀ by ring, abs_neg, abs_of_pos (hℓn.pos α₀)]
        linarith [hℓn.pos α₁]
      · push Not at hij
        have hi_lt₁ : i < h₁ := lt_of_lt_of_le hi (minTowerHeight_le n π ℓ α₁)
        obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred
          (by omega) hind.1 (hind_ne hind n) α₁ (show h₁ - (i - j) < h₁ by omega)
        rw [hperm] at hδ
        have hret_s : (ietMap π ℓ)^[h₁] (ietMap π.swap ℓn z) = z := by
          rw [hret α₁ hTnsz_Ioo, ietMap_ietMap_swap π hℓn.nonneg]
        have hinv : (e ^ (-(h₁ : ℤ))) z = ietMap π.swap ℓn z := by
          conv_lhs => rw [← hret_s]; exact zpow_neg_iterate_ietMap hind.1.nonneg _ _
        have hx_eq : (e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z) =
            (ietMap π ℓ)^[h₁ - (i - j)] (ietMap π.swap ℓn z) := by
          rw [zpow_neg_iterate_of_gt π hind.1.nonneg hij hi_lt₁, hinv]
        rw [show (ietMap π ℓ)^[h] ((e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)) =
            (ietMap π ℓ)^[h₁ - (i - j)] ((ietMap π ℓ)^[h] (ietMap π.swap ℓn z)) by
            rw [hx_eq, ← iterate_add_apply, add_comm, iterate_add_apply],
          hh_eq, hret_s, hx_eq, hδ _ (Ioo_subset_Ico_self hz_Ioo),
          hδ _ (Ioo_subset_Ico_self hTnsz_Ioo), hTnsz_eq,
          show z + δ - (z + ℓn α₀ + δ) = -ℓn α₀ by ring, abs_neg, abs_of_pos (hℓn.pos α₀)]
        linarith [hℓn.pos α₁]
    · have hsub := hsub_half hi hz_Ioo (fun _ ↦ hTnz_Ioo) (fun _ ↦ hTnsz_Ioo)
      rw [hzero, sub_zero] at hsub
      rw [hsub]
      exact hf_neg1 hz_Ioo (by linarith [hzB.1, hw_eq, hℓn.pos α₁])

end CaseAnalysisTwo

/-! ### 4. Partial Rigidity and Ergodicity (`d = 2`) -/

section ErgodicityTwo

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma exists_strictMono_subseq_of_tendsto_atTop {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (g ∘ φ) := by
  have hstep : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ g k < g m := fun k ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.eventually_ge_atTop (g k + 1))
    exact ⟨max N (k + 1), by omega, by have := hN _ (le_max_left N (k + 1)); omega⟩
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ (hstep prev).choose)
  exact ⟨φ, strictMono_nat_of_lt_succ fun m ↦ (hstep (φ m)).choose_spec.1,
    strictMono_nat_of_lt_succ fun m ↦ (hstep (φ m)).choose_spec.2⟩

private lemma symmDiff_rokhlinTower_subset {X : Type*} (T : X → X) (B : Set X) (q : ℕ) :
    symmDiff (⋃ i ∈ Finset.range q, T^[i] ⁻¹' B) (T ⁻¹' ⋃ i ∈ Finset.range q, T^[i] ⁻¹' B) ⊆
      B ∪ T^[q] ⁻¹' B := by
  intro x hx
  rcases hx with ⟨hxΞ, hxnot⟩ | ⟨hxpre, hxnot⟩
  · simp only [mem_iUnion, Finset.mem_range] at hxΞ
    obtain ⟨i, hi, hxi⟩ := hxΞ
    cases i with
    | zero => exact Or.inl (by simpa using hxi)
    | succ i' =>
      exfalso; apply hxnot
      simp only [mem_preimage, mem_iUnion, Finset.mem_range]
      exact ⟨i', by omega, by simpa only [mem_preimage, ← iterate_succ_apply] using hxi⟩
  · simp only [mem_preimage, mem_iUnion, Finset.mem_range] at hxpre
    obtain ⟨i, hi, hxi⟩ := hxpre
    by_cases hlast : i + 1 < q
    · exfalso; apply hxnot
      simp only [mem_iUnion, Finset.mem_range]
      exact ⟨i + 1, hlast, by simpa only [mem_preimage, iterate_succ_apply] using hxi⟩
    · have heq : i + 1 = q := by omega
      exact Or.inr (by simpa only [mem_preimage, ← heq, iterate_succ_apply] using hxi)

private lemma rvZeroPerm_injective : Function.Injective (rvZeroPerm (𝒜 := 𝒜)) := by
  intro π₁ π₂ h
  have htop : π₁.top = π₂.top := by
    have := congrArg PermPair.top h; rwa [rvZeroPerm_top, rvZeroPerm_top] at this
  have hα : topRightLabel π₁ = topRightLabel π₂ := by
    rw [topRightLabel_def, topRightLabel_def, htop]
  have hk : π₁.bot (topRightLabel π₁) = π₂.bot (topRightLabel π₂) := by
    have hb := congrArg (fun p : PermPair 𝒜 ↦ p.bot (topRightLabel π₁)) h
    rw [rvZeroPerm_bot_apply, rvZeroPerm_bot_apply] at hb
    conv_rhs at hb => rw [hα]
    exact Fin.ext <| (coe_rvCycle_of_le (k := π₁.bot (topRightLabel π₁))
      (i := π₁.bot (topRightLabel π₁)) le_rfl).symm.trans <|
      (congrArg Fin.val hb).trans (coe_rvCycle_of_le (k := π₂.bot (topRightLabel π₂))
        (i := π₂.bot (topRightLabel π₂)) le_rfl)
  have hbot : π₁.bot = π₂.bot := Equiv.ext fun α ↦ by
    have hb := congrArg (fun p : PermPair 𝒜 ↦ p.bot α) h
    rw [rvZeroPerm_bot_apply, rvZeroPerm_bot_apply, hk] at hb
    exact (rvCycle (π₂.bot (topRightLabel π₂))).injective hb
  exact PermPair.ext htop hbot

private lemma fvPathPerm_injective (γ : List Bool) :
    Function.Injective (fvPathPerm (𝒜 := 𝒜) γ) := by
  induction γ with
  | nil => intro π₁ π₂ h; simpa using h
  | cons t ts ih =>
    intro π₁ π₂ h; rw [fvPathPerm_cons, fvPathPerm_cons] at h
    have hstep : Function.Injective (fvStepPerm (𝒜 := 𝒜) t) := by
      cases t with
      | false =>
        intro p₁ p₂ hp; rw [fvStepPerm_false, fvStepPerm_false] at hp
        exact rvZeroPerm_injective hp
      | true =>
        intro p₁ p₂ hp; rw [fvStepPerm_true, fvStepPerm_true] at hp
        have h1 := congrArg PermPair.swap hp; rw [PermPair.swap_swap, PermPair.swap_swap] at h1
        have h2 := congrArg PermPair.swap (rvZeroPerm_injective h1)
        rwa [PermPair.swap_swap, PermPair.swap_swap] at h2
    exact hstep (ih h)

/-- **Main Theorem (`d = 2`)**: if a normalized ergodic symmetric 2-interval exchange avoids all
left endpoints along the two-sided orbit of `1/2`, has `ietTotalLength (rauzyVeechLenIter n π ℓ) →
0`, and admits a strictly increasing sequence `n_k` of returns to `π` inside `simplexSetTwo π`
following a positive Rauzy path `γ` and preserving the set of centers union midpoint, then the
antisymmetric `ℤ`-skew product is ergodic. -/
theorem ergodic_skewProduct_antisym_of_two_renorm {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd2 : Fintype.card 𝒜 = 2) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (herg : Ergodic (unitIETMap π hind.1.nonneg hℓ_sum) unitIntervalMeasure)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    (htend : Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter m π ℓ)) atTop (𝓝 0))
    (γ : List Bool) (n : ℕ → ℕ) (hn_mono : StrictMono n)
    (hgn : ∀ k, γ.length ≤ n k)
    (hperm : ∀ k, rauzyVeechPermIter (n k) π ℓ = π)
    (htwo : ∀ k, rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ simplexSetTwo π)
    (hpos : ∀ k, IsPositiveRauzyPath (rauzyVeechPermIter (n k - γ.length) π ℓ) γ)
    (hword : ∀ k, rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
      (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ)
    (hproj_eq : ∀ k,
      rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {1 / 2}) =
        Set.range (rvCenter (n k) π ℓ) ∪
          {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2}) :
    Ergodic (skewProduct (unitIETMap π hind.1.nonneg hℓ_sum) antisymCocycleUnit)
      (unitIntervalMeasure.prod Measure.count) := by
  classical
  have hπ_irred := hπ.isIrreduciblePermPair (by omega)
  have hhalf_int : (1 / 2 : ℝ) ∈ ietInterval ℓ := by rw [ietInterval_def, hℓ_sum]; norm_num
  have hloc : ∀ k : ℕ, ∃ (α : 𝒜) (j : ℕ), j < rauzyTowerHeightIter π ℓ (n k) α ∧
      (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] '' ietTopSubinterval π (rauzyVeechLenIter (n k) π ℓ) α := by
    intro k
    obtain ⟨α, j, _, hj, hp_mem, hp_it, _⟩ :=
      exists_lt_rauzyTowerHeightIter_iterate_rauzyProj_eq hπ_irred (by omega) hind (n k) hhalf_int
    rw [hperm k] at hp_mem; exact ⟨α, j, hj, ⟨rauzyProj π ℓ (n k) (1 / 2), hp_mem, hp_it⟩⟩
  let αOf : ℕ → 𝒜 := fun k ↦ (hloc k).choose
  obtain ⟨α, hα_inf⟩ := Finite.exists_infinite_fiber αOf
  have hstep_α : ∀ M : ℕ, ∃ k : ℕ, M < k ∧ αOf k = α := fun M ↦ by
    obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hα_inf).exists_gt M
    exact ⟨k, hk_gt, hk_mem⟩
  let φ₁ : ℕ → ℕ := Nat.rec ((hstep_α 0).choose) (fun _ prev ↦ (hstep_α prev).choose)
  have hφ₁_mono : StrictMono φ₁ := strictMono_nat_of_lt_succ fun m ↦ (hstep_α (φ₁ m)).choose_spec.1
  have hφ₁_eq : ∀ m : ℕ, αOf (φ₁ m) = α := fun m ↦ by
    cases m with
    | zero => exact (hstep_α 0).choose_spec.2
    | succ m => exact (hstep_α (φ₁ m)).choose_spec.2
  obtain ⟨ρ, hρ_pos, hρ_bd⟩ := exists_height_ratio_bound_for_rauzyPath (𝒜 := 𝒜) (by omega) γ
  let n₁ : ℕ → ℕ := fun m ↦ n (φ₁ m)
  let j₁ : ℕ → ℕ := fun m ↦ (hloc (φ₁ m)).choose_spec.choose
  have hj₁_lt : ∀ m, j₁ m < rauzyTowerHeightIter π ℓ (n₁ m) α := fun m ↦ by
    have h := (hloc (φ₁ m)).choose_spec.choose_spec.1
    change j₁ m < rauzyTowerHeightIter π ℓ (n (φ₁ m)) (αOf (φ₁ m)) at h; rwa [hφ₁_eq m] at h
  have hhalf_lvl₁ : ∀ m, (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j₁ m] ''
      ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α := fun m ↦ by
    have h := (hloc (φ₁ m)).choose_spec.choose_spec.2
    change (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j₁ m] ''
      ietTopSubinterval π (rauzyVeechLenIter (n (φ₁ m)) π ℓ) (αOf (φ₁ m)) at h; rwa [hφ₁_eq m] at h
  have hhalf_proj₁ : ∀ m, rauzyProj π ℓ (n₁ m) (1 / 2) ∈
      Set.range (rvCenter (n₁ m) π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ) / 2} :=
    fun m ↦ by rw [← hproj_eq (φ₁ m)]; exact ⟨1 / 2, Or.inr rfl, rfl⟩
  have hest := fun m ↦ two_tower_estimates hπ hd2 hℓ_sum hind havoid (hperm (φ₁ m)) (htwo (φ₁ m))
    (hj₁_lt m) (hhalf_lvl₁ m) (hhalf_proj₁ m)
  let e := ietRealPerm π hind.1.nonneg
  let eU := unitIETMeasurableEquiv π hind.1.nonneg hℓ_sum
  let TU := unitIETMap π hind.1.nonneg hℓ_sum
  have heU_eq : (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) = TU :=
    unitIETMeasurableEquiv_def π hind.1.nonneg hℓ_sum
  have herg_eU : Ergodic (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) unitIntervalMeasure :=
    heU_eq.symm ▸ herg
  have hmp_U := measurePreserving_unitIETMap π hind.1.nonneg hℓ_sum
  let p₁ : ℕ → ℝ := fun m ↦ rauzyProj π ℓ (n₁ m) (1 / 2)
  let w₁ : ℕ → ℝ := fun m ↦ twoBaseWidth π ℓ (n₁ m) α
  let B_R : ℕ → Set ℝ := fun m ↦ (ietMap π ℓ)^[j₁ m] '' Ioo (p₁ m + w₁ m) (p₁ m + 2 * w₁ m)
  let B_U : ℕ → Set (Ico (0 : ℝ) 1) := fun m ↦ Subtype.val ⁻¹' B_R m
  let q₁ : ℕ → ℕ := fun m ↦ minTowerHeight (n₁ m) π ℓ
  let h₁ : ℕ → ℕ := fun m ↦ twoRigidityTime π ℓ (n₁ m) α
  let Ξ_U : ℕ → Set (Ico (0 : ℝ) 1) := fun m ↦ ⋃ i ∈ Finset.range (q₁ m), TU^[i] ⁻¹' B_U m
  have hB_Ioo : ∀ m, ∃ c : ℝ, B_R m = Ioo c (c + w₁ m) ∧ B_R m ⊆ Ico (0 : ℝ) 1 := fun m ↦ by
    obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred (by omega)
      hind.1 (hind_ne hind (n₁ m)) α (hj₁_lt m)
    rw [hperm (φ₁ m)] at hδ
    have hℓn := hind.isPosLengthVec hπ_irred (by omega) (n₁ m)
    have hsub_top : Ioo (p₁ m + w₁ m) (p₁ m + 2 * w₁ m) ⊆
        ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α :=
      (hest m).2.2.2.1.trans Ioo_subset_Ico_self
    refine ⟨p₁ m + w₁ m + δ, ?_, ?_⟩
    · rw [show B_R m = (ietMap π ℓ)^[j₁ m] '' _ from rfl,
        image_Ioo_of_eq_add (fun z hz ↦ hδ z (hsub_top hz))]; congr 1; ring
    · rintro _ ⟨z, hz, rfl⟩
      have hm := ((bijOn_ietMap π hind.1.nonneg).iterate (j₁ m)).mapsTo
        (ietInterval_rauzyVeechLenIter_subset hπ_irred (by omega) hind (n₁ m)
          (ietTopSubinterval_subset_ietInterval π hℓn.nonneg α (hsub_top hz)))
      rwa [ietInterval_def, hℓ_sum] at hm
  have hB_meas : ∀ m, MeasurableSet (B_U m) := fun m ↦ by
    obtain ⟨_, hc, _⟩ := hB_Ioo m; exact measurable_subtype_coe (hc.symm ▸ measurableSet_Ioo)
  have hB_vol : ∀ m, unitIntervalMeasure (B_U m) = ENNReal.ofReal (w₁ m) := fun m ↦ by
    obtain ⟨_, hc, hsub⟩ := hB_Ioo m
    rw [unitIntervalMeasure_apply,
      show Subtype.val '' B_U m = B_R m from Subset.antisymm
        (fun _ ⟨_, hx, hxz⟩ ↦ hxz ▸ hx) (fun z hz ↦ ⟨⟨z, hsub hz⟩, hz, rfl⟩),
      hc, Real.volume_Ioo]; congr 1; ring
  have hΞ_meas : ∀ m, MeasurableSet (Ξ_U m) := fun m ↦
    Finset.measurableSet_biUnion _ fun i _ ↦ (hmp_U.measurable.iterate i) (hB_meas m)
  have hΞ_disj : ∀ m, Set.Pairwise (↑(Finset.range (q₁ m)) : Set ℕ)
      (fun i₁ i₂ ↦ Disjoint (TU^[i₁] ⁻¹' B_U m) (TU^[i₂] ⁻¹' B_U m)) := by
    intro m i₁ hi₁ i₂ hi₂ hne_i; rw [Set.disjoint_left]; intro x hx₁ hx₂
    simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have hℓn := hind.isPosLengthVec hπ_irred (by omega) (n₁ m)
    have hB_sub : B_R m ⊆ (ietMap π ℓ)^[j₁ m] ''
        ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α := fun _ ⟨z, hz, hzx⟩ ↦
      ⟨z, Ioo_subset_Ico_self ((hest m).2.2.2.1 hz), hzx⟩
    obtain ⟨z₁, hz₁, heq₁⟩ := hB_sub (by
      dsimp only [B_U, TU] at hx₁; simpa only [mem_preimage, coe_unitIETMap_iterate] using hx₁)
    obtain ⟨z₂, hz₂, heq₂⟩ := hB_sub (by
      dsimp only [B_U, TU] at hx₂; simpa only [mem_preimage, coe_unitIETMap_iterate] using hx₂)
    have hcontra : ∀ (a b : ℕ) (za zb : ℝ), a < b → b < q₁ m →
        za ∈ ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α →
        zb ∈ ietTopSubinterval π (rauzyVeechLenIter (n₁ m) π ℓ) α →
        (ietMap π ℓ)^[j₁ m] za = (ietMap π ℓ)^[a] x.1 →
        (ietMap π ℓ)^[j₁ m] zb = (ietMap π ℓ)^[b] x.1 → False := by
      intro a b za zb hab hb hza hzb ha_eq hb_eq
      have hstep : (ietMap π ℓ)^[j₁ m] ((ietMap π ℓ)^[b - a] za) = (ietMap π ℓ)^[j₁ m] zb := by
        rw [← iterate_add_apply, add_comm, iterate_add_apply, ha_eq,
          ← iterate_add_apply, show b - a + a = b by omega, hb_eq]
      have hinj : (ietMap π ℓ)^[b - a] za = zb := by
        have h1 := congrArg (e ^ (-(j₁ m : ℤ))) hstep
        rwa [zpow_neg_iterate_ietMap, zpow_neg_iterate_ietMap] at h1
      have hba_lt : b - a < rauzyTowerHeightIter π ℓ (n₁ m) α := by
        dsimp only [q₁] at hb; exact lt_of_lt_of_le (by omega) (minTowerHeight_le (n₁ m) π ℓ α)
      exact iterate_notMem_ietInterval_of_lt_rauzyTowerHeightIter_of_forall_lt hπ_irred (by omega)
        hind.1 (hind_ne hind (n₁ m)) (by omega) hba_lt (by rw [hperm (φ₁ m)]; exact hza)
        (hinj.symm ▸ ietTopSubinterval_subset_ietInterval π hℓn.nonneg α hzb)
    exact (lt_or_gt_of_ne hne_i).elim (fun h ↦ hcontra i₁ i₂ z₁ z₂ h hi₂ hz₁ hz₂ heq₁ heq₂)
      (fun h ↦ hcontra i₂ i₁ z₂ z₁ h hi₁ hz₂ hz₁ heq₂ heq₁)
  have hΞ_vol : ∀ m, unitIntervalMeasure.real (Ξ_U m) = (q₁ m : ℝ) * w₁ m := fun m ↦ by
    rw [Measure.real, measure_biUnion_finset (hΞ_disj m)
      (fun i _ ↦ (hmp_U.measurable.iterate i) (hB_meas m)),
      Finset.sum_congr rfl fun i _ ↦ by
        rw [(hmp_U.iterate i).measure_preimage (hB_meas m).nullMeasurableSet, hB_vol m],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (hest m).1.le]
  let c_low : ℝ := 1 / (80 * ρ)
  have hc_low_pos : 0 < c_low := by positivity
  have hΞ_mem_Icc : ∀ m, unitIntervalMeasure.real (Ξ_U m) ∈ Icc c_low 1 := fun m ↦ by
    have hℓn := hind.isPosLengthVec hπ_irred (by omega) (n₁ m)
    refine ⟨?_, ?_⟩
    · obtain ⟨β₀, _, hβ₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (rauzyTowerHeightIter π ℓ (n₁ m))
      have hq_eq : q₁ m = rauzyTowerHeightIter π ℓ (n₁ m) β₀ := by
        dsimp only [q₁]; rw [minTowerHeight_def, hβ₀]
      have hratio_h : ∀ β : 𝒜, (rauzyTowerHeightIter π ℓ (n₁ m) β : ℝ) ≤ ρ * (q₁ m : ℝ) := by
        intro β
        have hlt := hρ_bd π hπ_irred ℓ (n₁ m) (hgn (φ₁ m)) (fun k _ ↦ hind.2 k)
          (hpos (φ₁ m)) (hword (φ₁ m)) β β₀
        rw [← hq_eq] at hlt
        have hq_pos : (0 : ℝ) < (q₁ m : ℝ) := by
          exact_mod_cast (show 0 < q₁ m by
            rw [hq_eq]; exact rauzyTowerHeightIter_pos hπ_irred (by omega) hind (n₁ m) β₀)
        exact ((div_lt_iff₀ hq_pos).mp hlt).le
      have hsum_le : (1 : ℝ) ≤ 80 * ρ * unitIntervalMeasure.real (Ξ_U m) :=
        calc (1 : ℝ)
            = ∑ β : 𝒜, (rauzyTowerHeightIter π ℓ (n₁ m) β : ℝ) *
                rauzyVeechLenIter (n₁ m) π ℓ β := by
              rw [sum_rauzyTowerHeightIter_mul_lenIter hπ_irred (by omega) hind (n₁ m), hℓ_sum]
          _ ≤ ∑ β : 𝒜, (ρ * (q₁ m : ℝ)) * rauzyVeechLenIter (n₁ m) π ℓ β :=
              Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_right (hratio_h β) (hℓn.nonneg β)
          _ = ρ * (q₁ m : ℝ) * ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ) := by
              rw [← Finset.mul_sum, ietTotalLength_apply]
          _ ≤ ρ * (q₁ m : ℝ) * (80 * w₁ m) :=
              mul_le_mul_of_nonneg_left (hest m).2.1 (by positivity)
          _ = 80 * ρ * unitIntervalMeasure.real (Ξ_U m) := by rw [hΞ_vol m]; ring
      exact (div_le_iff₀ (by positivity : 0 < 80 * ρ)).mpr (by linarith)
    · have hle : unitIntervalMeasure (Ξ_U m) ≤ 1 := by
        simpa [measure_univ] using measure_mono (μ := unitIntervalMeasure) (subset_univ (Ξ_U m))
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hh₁_tendsto : Tendsto h₁ atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    have hL_tend : Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ)) atTop (𝓝 0) :=
      htend.comp (hn_mono.comp hφ₁_mono).tendsto_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hL_tend.eventually (gt_mem_nhds
      (by positivity : 0 < 2 * c_low / ((M : ℝ) + 1))))
    refine ⟨N, fun m hm ↦ ?_⟩
    have hℓn := hind.isPosLengthVec hπ_irred (by omega) (n₁ m)
    have hq_le_h : (q₁ m : ℝ) ≤ (h₁ m : ℝ) := by
      exact_mod_cast (minTowerHeight_le (n₁ m) π ℓ α).trans
        (rauzyTowerHeightIter_le_twoRigidityTime hπ hd2 ℓ (n₁ m) α)
    have hlow := (hΞ_mem_Icc m).1; rw [hΞ_vol m] at hlow
    have hprod : 2 * c_low ≤ (h₁ m : ℝ) * ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ) := by
      have := mul_le_mul hq_le_h (hest m).2.2.1 (by linarith [(hest m).1]) (Nat.cast_nonneg _)
      linarith
    have hgt : (M : ℝ) < (h₁ m : ℝ) := by
      by_contra hle; push Not at hle
      have h1 : (h₁ m : ℝ) * ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ) <
          ((M : ℝ) + 1) * (2 * c_low / ((M : ℝ) + 1)) :=
        mul_lt_mul'' (by linarith) (hN m hm) (Nat.cast_nonneg _) hℓn.ietTotalLength_pos.le
      rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
    exact_mod_cast hgt.le
  obtain ⟨δ, hδ_Icc, φ₂, hφ₂_mono, hφ₂_tend⟩ := isCompact_Icc.tendsto_subseq hΞ_mem_Icc
  obtain ⟨φ₃, hφ₃_mono, hh_strict⟩ :=
    exists_strictMono_subseq_of_tendsto_atTop (hh₁_tendsto.comp hφ₂_mono.tendsto_atTop)
  let φ : ℕ → ℕ := φ₂ ∘ φ₃
  let hSeq : ℕ → ℕ := fun m ↦ h₁ (φ m)
  let ΞSeq : ℕ → Set (Ico (0 : ℝ) 1) := fun m ↦ Ξ_U (φ m)
  have hL_sub_tend :
      Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter (n₁ (φ m)) π ℓ)) atTop (𝓝 0) :=
    htend.comp ((hn_mono.comp hφ₁_mono).comp (hφ₂_mono.comp hφ₃_mono)).tendsto_atTop
  have hsymm_tend :
      Tendsto (fun m ↦ unitIntervalMeasure.real (symmDiff (ΞSeq m) (TU ⁻¹' ΞSeq m)))
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hL_sub_tend
    have hB_real : unitIntervalMeasure.real (B_U (φ m)) = w₁ (φ m) := by
      rw [Measure.real, hB_vol, ENNReal.toReal_ofReal (hest (φ m)).1.le]
    have hpre_real : unitIntervalMeasure.real (TU^[q₁ (φ m)] ⁻¹' B_U (φ m)) = w₁ (φ m) := by
      rw [Measure.real, (hmp_U.iterate (q₁ (φ m))).measure_preimage
        (hB_meas (φ m)).nullMeasurableSet, ← Measure.real, hB_real]
    calc unitIntervalMeasure.real (symmDiff (Ξ_U (φ m)) (TU ⁻¹' Ξ_U (φ m)))
        ≤ unitIntervalMeasure.real (B_U (φ m) ∪ TU^[q₁ (φ m)] ⁻¹' B_U (φ m)) :=
          measureReal_mono (symmDiff_rokhlinTower_subset TU (B_U (φ m)) (q₁ (φ m)))
      _ ≤ unitIntervalMeasure.real (B_U (φ m)) +
            unitIntervalMeasure.real (TU^[q₁ (φ m)] ⁻¹' B_U (φ m)) := measureReal_union_le _ _
      _ = 2 * w₁ (φ m) := by rw [hB_real, hpre_real]; ring
      _ ≤ ietTotalLength (rauzyVeechLenIter (n₁ (φ m)) π ℓ) := (hest (φ m)).2.2.1
  have hmem_real_tower : ∀ (m : ℕ) (x : Ico (0 : ℝ) 1), x ∈ ΞSeq m →
      ∃ i < q₁ (φ m), ∃ z ∈ Ioo (p₁ (φ m) + w₁ (φ m)) (p₁ (φ m) + 2 * w₁ (φ m)),
        x.1 = (e ^ (-(i : ℤ))) ((ietMap π ℓ)^[j₁ (φ m)] z) := by
    intro m x hx
    simp only [ΞSeq, Ξ_U, mem_iUnion, Finset.mem_range] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    dsimp only [B_U, TU] at hxi
    rw [mem_preimage, mem_preimage, coe_unitIETMap_iterate] at hxi
    obtain ⟨z, hz, hzx⟩ := hxi
    exact ⟨i, hi, z, hz, by rw [hzx, zpow_neg_iterate_ietMap]⟩
  have hdist_ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ x ∈ ΞSeq m, dist x (TU^[hSeq m] x) < ε := by
    intro ε hε
    filter_upwards [hL_sub_tend.eventually (gt_mem_nhds hε)] with m hmL x hx
    obtain ⟨i, hi, z, hz, hx_eq⟩ := hmem_real_tower m x hx
    rw [Subtype.dist_eq, Real.dist_eq, coe_unitIETMap_iterate, abs_sub_comm, hx_eq]
    exact ((hest (φ m)).2.2.2.2 hi hz).1.trans hmL
  have hrig : IsPartialRigiditySeq (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1)
      unitIntervalMeasure δ hSeq ΞSeq := by
    rw [heU_eq, isPartialRigiditySeq_iff]
    exact ⟨lt_of_lt_of_le hc_low_pos hδ_Icc.1, hh_strict, fun m ↦ hΞ_meas (φ m),
      hφ₂_tend.comp hφ₃_mono.tendsto_atTop, hsymm_tend, hdist_ev⟩
  have hbirk_neg1 : ∀ᶠ m in atTop, ∀ x ∈ ΞSeq m,
      birkhoffSum (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) antisymCocycleUnit (hSeq m) x = -1 := by
    refine Eventually.of_forall fun m x hx ↦ ?_
    obtain ⟨i, hi, z, hz, hx_eq⟩ := hmem_real_tower m x hx
    rw [heU_eq, funext antisymCocycleUnit_apply, birkhoffSum_unitIETMap, hx_eq]
    exact ((hest (φ m)).2.2.2.2 hi hz).2
  have : Measure.InnerRegularCompactLTTop unitIntervalMeasure := by
    rw [unitIntervalMeasure_def]
    exact Measure.InnerRegularCompactLTTop.comap_subtype_coe measurableSet_Ico
  have hmem_ess := (mem_essentialValues_int_of_isPartialRigiditySeq (e := eU) herg_eU hrig
    hbirk_neg1).2
  have hskew := ergodic_skewProduct_int_of_mem_essentialValues (e := eU) herg_eU
    measurable_antisymCocycleUnit (Or.inr hmem_ess)
  rwa [heU_eq] at hskew

/-- Corollary of `ergodic_skewProduct_antisym_of_two_renorm` when `γ` is a positive Rauzy loop at
`π` (`IsPositiveRauzyPath π γ` and `fvPathPerm γ π = π`). -/
theorem ergodic_skewProduct_antisym_of_two_renorm_of_loop {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd2 : Fintype.card 𝒜 = 2) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (herg : Ergodic (unitIETMap π hind.1.nonneg hℓ_sum) unitIntervalMeasure)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    (htend : Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter m π ℓ)) atTop (𝓝 0))
    (γ : List Bool) (hpos : IsPositiveRauzyPath π γ) (hloop : fvPathPerm γ π = π)
    (n : ℕ → ℕ) (hn_mono : StrictMono n)
    (hgn : ∀ k, γ.length ≤ n k)
    (hperm : ∀ k, rauzyVeechPermIter (n k) π ℓ = π)
    (htwo : ∀ k, rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ simplexSetTwo π)
    (hword : ∀ k, rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
      (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ)
    (hproj_eq : ∀ k,
      rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {1 / 2}) =
        Set.range (rvCenter (n k) π ℓ) ∪
          {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2}) :
    Ergodic (skewProduct (unitIETMap π hind.1.nonneg hℓ_sum) antisymCocycleUnit)
      (unitIntervalMeasure.prod Measure.count) := by
  have hpos_start : ∀ k, IsPositiveRauzyPath (rauzyVeechPermIter (n k - γ.length) π ℓ) γ := by
    intro k; set m := n k - γ.length
    have hne_shift : ∀ r < γ.length,
        rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ)
            (topRightLabel (rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ)
              (rauzyVeechLenIter m π ℓ))) ≠
          rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ)
            (botRightLabel (rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ)
              (rauzyVeechLenIter m π ℓ))) := fun r _ ↦ by
      have hit := rauzyVeechIter_add m r π ℓ
      have hp : rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) =
          rauzyVeechPermIter (m + r) π ℓ := (congrArg Prod.fst hit).symm
      have hl : rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) =
          rauzyVeechLenIter (m + r) π ℓ := (congrArg Prod.snd hit).symm
      rw [hp, hl]; exact hind.2 (m + r)
    have hfp := (fvPathPerm_and_mat_rvOrbitWord hne_shift).1
    rw [hword k] at hfp
    have hend : rauzyVeechPermIter γ.length (rauzyVeechPermIter m π ℓ)
        (rauzyVeechLenIter m π ℓ) = π := by
      have hp : rauzyVeechPermIter γ.length (rauzyVeechPermIter m π ℓ)
          (rauzyVeechLenIter m π ℓ) = rauzyVeechPermIter (m + γ.length) π ℓ :=
        (congrArg Prod.fst (rauzyVeechIter_add m γ.length π ℓ)).symm
      rw [hp, Nat.sub_add_cancel (hgn k), hperm k]
    rw [hend] at hfp
    rw [fvPathPerm_injective γ (hfp.trans hloop.symm)]; exact hpos
  exact ergodic_skewProduct_antisym_of_two_renorm hπ hd2 hℓ_sum hind herg havoid htend γ n
    hn_mono hgn hperm htwo hpos_start hword hproj_eq

end ErgodicityTwo

end Papers.arxiv_2304_01868
