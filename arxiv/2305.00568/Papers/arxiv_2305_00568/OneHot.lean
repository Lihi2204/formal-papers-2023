module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Zaborniak, Ulrike Stege, "Discrete
   quadratic model QUBO solution landscapes", arXiv:2305.00568,
   https://arxiv.org/abs/2305.00568. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00568.Encodings
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Hot QUBO-Encoded DQM Solution Landscapes

This module formalizes Section 3.1 of *Discrete quadratic model QUBO solution landscapes*
by Tristan Zaborniak and Ulrike Stege (`arXiv:2305.00568`):

- **Lemma 1** (`\label{lemma_1}`, `main.tex:253-255`): single-bit flips always change the one-hot
  penalty (`ohPenalty x_b - ohPenalty x_a ≠ 0`), with exact formulas `1 - 2 N_{i'}` (`0 → 1`) and
  `2 N_{i'} - 3` (`1 → 0`) (Eq. 12).
- **Theorem 1** (`\label{theorem_oh_no_invalid_local_minima}`, `main.tex:285-287`): existence of an
  explicit threshold `γ'_{OH}` (`ohGammaPrime`, Eq. 17) above which no invalid solution occupies a
  local minimum.
- **Corollary 1.1** (`\label{theorem_oh_gammastar_neq_gammaprime}`, `main.tex:351-353`):
  counterexample (`ohCounterexample1`, Eq. 18, `k = 2, l = 2`) with `γ*_{OH} = 5 < 6 = γ'_{OH}`
  and invalid local minimum `(1, 0, 0, 0)` for all `γ ∈ (5, 6)`.
- **Theorem 2** (`\label{theorem 3}`, `main.tex:377-379`): existence of exact thresholds
  `γ''_{OH}` (`ohGammaDoublePrime`, Eq. 20) and `γ'''_{OH}` (`ohGammaTriplePrime`, Eq. 21) below
  which no valid solution is a local minimum and above which all valid solutions are local minima.
- **Corollary 2.1** (`main.tex:414-416`): counterexample (`ohCounterexample2`, Eq. 22,
  `k = 2, l = 2`) with `γ''_{OH} = 11 < 12 = γ*_{OH}` and non-optimal valid local minimum
  `(1, 0, 0, 1)` for all `γ > 11`.
-/

public section

namespace Papers.arxiv_2305_00568

open Finset Function
open scoped BigOperators

/-! ### Lemma 1: One-hot penalty change on 1-local neighbors -/

/-- Exact change `p(x_a) - p(x_b) = 1 - 2 N_{i'}` upon flipping a `0`-bit to `1` in register `i'`
(Eq. 12, first branch). -/
theorem ohPenalty_sub_update_false {k l : ℕ} (x : OHVec k l) (i : Fin k) (α : Fin l)
    (h : x (i, α) = false) :
    ohPenalty x - ohPenalty (update x (i, α) true) = 1 - 2 * (ohRegSum x i : ℝ) := by
  rw [ohPenalty_eq_sum_ohRegSum, ohPenalty_eq_sum_ohRegSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ ((ohRegSum (update x (i, α) true) j : ℝ) - 1) ^ 2)
      (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, ((ohRegSum (update x (i, α) true) j : ℝ) - 1) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, ((ohRegSum x j : ℝ) - 1) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ohRegSum_update_ne x α true (Finset.ne_of_mem_erase hj)]
  rw [hrest, ohRegSum_update_false x i α h]
  push_cast
  ring

/-- Exact change `p(x_a) - p(x_b) = 2 N_{i'} - 3` upon flipping a `1`-bit to `0` in register `i'`
(Eq. 12, second branch). -/
theorem ohPenalty_sub_update_true {k l : ℕ} (x : OHVec k l) (i : Fin k) (α : Fin l)
    (h : x (i, α) = true) :
    ohPenalty x - ohPenalty (update x (i, α) false) = 2 * (ohRegSum x i : ℝ) - 3 := by
  rw [ohPenalty_eq_sum_ohRegSum, ohPenalty_eq_sum_ohRegSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ ((ohRegSum (update x (i, α) false) j : ℝ) - 1) ^ 2)
      (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, ((ohRegSum (update x (i, α) false) j : ℝ) - 1) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, ((ohRegSum x j : ℝ) - 1) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ohRegSum_update_ne x α false (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  have hsum : (ohRegSum (update x (i, α) false) i : ℝ) + 1 = (ohRegSum x i : ℝ) := by
    exact_mod_cast ohRegSum_update_true x i α h
  have hsub : (ohRegSum (update x (i, α) false) i : ℝ) = (ohRegSum x i : ℝ) - 1 := by linarith
  rw [hsub]
  ring

/-- **Lemma 1** (`\label{lemma_1}`, `main.tex:253-255`): for any 1-local neighboring one-hot vectors
`x_a` and `x_b` (`hammingDist x_a x_b = 1`), `p(x_b) - p(x_a) ≠ 0`. -/
theorem lemma_1_ohPenalty_diff_ne_zero {k l : ℕ} {x_a x_b : OHVec k l}
    (hdist : hammingDist x_a x_b = 1) :
    ohPenalty x_b - ohPenalty x_a ≠ 0 := by
  obtain ⟨⟨i, α⟩, hne, _⟩ := hammingDist_eq_one_iff.mp hdist
  have hxb : update x_a (i, α) (!x_a (i, α)) = x_b :=
    update_not_eq_of_hammingDist_le_one (le_of_eq hdist) hne
  intro hzero
  have hdiff0 : ohPenalty x_a - ohPenalty x_b = 0 := by linarith
  rw [← hxb] at hdiff0
  cases hxa : x_a (i, α)
  · simp only [hxa, Bool.not_false] at hdiff0
    rw [ohPenalty_sub_update_false x_a i α hxa] at hdiff0
    have hnat : (2 * ohRegSum x_a i : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
    have heq : 2 * ohRegSum x_a i = 1 := Nat.cast_injective (by exact_mod_cast hnat)
    omega
  · simp only [hxa, Bool.not_true] at hdiff0
    rw [ohPenalty_sub_update_true x_a i α hxa] at hdiff0
    have hnat : (2 * ohRegSum x_a i : ℝ) = ((3 : ℕ) : ℝ) := by push_cast; linarith
    have heq : 2 * ohRegSum x_a i = 3 := Nat.cast_injective (by exact_mod_cast hnat)
    omega

/-! ### Theorem 1: No invalid one-hot local minima above `γ'_{OH}` -/

/-- Every invalid one-hot vector (when `l ≥ 1`) admits a 1-local neighbor with strictly smaller
one-hot penalty (proof of Theorem 1, `main.tex:307-327`). -/
theorem exists_ohPenalty_decrease_neighbor {k l : ℕ} (hl : 1 ≤ l) {x_a : OHVec k l}
    (hinv : ¬IsOHValid x_a) :
    ∃ x_b : OHVec k l, hammingDist x_a x_b = 1 ∧ 0 < ohPenalty x_a - ohPenalty x_b := by
  rw [isOHValid_iff] at hinv
  push Not at hinv
  obtain ⟨i, hi⟩ := hinv
  by_cases h0 : ohRegSum x_a i = 0
  · let α0 : Fin l := ⟨0, hl⟩
    have hxa : x_a (i, α0) = false := ohRegSum_eq_zero_iff.mp h0 α0
    refine ⟨update x_a (i, α0) true, hammingDist_update_of_ne (by simp [hxa]), ?_⟩
    rw [ohPenalty_sub_update_false x_a i α0 hxa, h0]
    norm_num
  · have hge2 : 2 ≤ ohRegSum x_a i := by omega
    obtain ⟨α, hxa⟩ := exists_true_of_ohRegSum_pos (by omega : 0 < ohRegSum x_a i)
    refine ⟨update x_a (i, α) false, hammingDist_update_of_ne (by simp [hxa]), ?_⟩
    rw [ohPenalty_sub_update_true x_a i α hxa]
    have hreal : (2 : ℝ) ≤ ohRegSum x_a i := by exact_mod_cast hge2
    linarith

/-- Finset of penalty-decreasing 1-local neighbors of a one-hot vector `x_a`. -/
noncomputable def ohDownNeighbors {k l : ℕ} (x_a : OHVec k l) : Finset (OHVec k l) := by
  classical
  exact Finset.univ.filter fun x_b ↦ hammingDist x_a x_b = 1 ∧ 0 < ohPenalty x_a - ohPenalty x_b

theorem ohDownNeighbors_nonempty {k l : ℕ} (hl : 1 ≤ l) {x_a : OHVec k l}
    (hinv : ¬IsOHValid x_a) :
    (ohDownNeighbors x_a).Nonempty := by
  classical
  obtain ⟨x_b, hdist, hpos⟩ := exists_ohPenalty_decrease_neighbor hl hinv
  exact ⟨x_b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist, hpos⟩⟩

/-- Global-minimum penalty threshold `γ*_{OH}` for a one-hot QUBO-encoded DQM (Eq. 9). -/
noncomputable def ohGammaStar {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 1 ≤ l) : ℝ :=
  gammaStar (ohCost M) ohPenalty (ohValidFinset_nonempty hl) (ohInvalidFinset_nonempty hk)

/-- Explicit upper threshold `γ'_{OH}` from Eq. (17) (`main.tex:340`):
`max_{x_a ∈ S'} min_{x_b : |x_b - x_a| = 1, Δp > 0} (c(x_b) - c(x_a)) / (p(x_a) - p(x_b))`. -/
noncomputable def ohGammaPrime {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 1 ≤ l) : ℝ :=
  (invalidFinset (@ohPenalty k l)).sup' (ohInvalidFinset_nonempty hk) fun x_a ↦
    if hinv : ¬IsOHValid x_a then
      (ohDownNeighbors x_a).inf' (ohDownNeighbors_nonempty hl hinv) fun x_b ↦
        (ohCost M x_b - ohCost M x_a) / (ohPenalty x_a - ohPenalty x_b)
    else 0

/-- For every `γ > γ'_{OH}` (Eq. 17), every invalid one-hot solution has a strictly lower-energy
1-local neighbor (hence no invalid solution occupies a local minimum). -/
theorem oh_exists_lower_neighbor_of_gt_gammaPrime {k l : ℕ} (M : DQM k l)
    (hk : 1 ≤ k) (hl : 1 ≤ l) {γ : ℝ} (hγ : ohGammaPrime M hk hl < γ)
    {x_a : OHVec k l} (hinv : ¬IsOHValid x_a) :
    ∃ x_b : OHVec k l, hammingDist x_a x_b = 1 ∧ ohEnergy M γ x_b < ohEnergy M γ x_a := by
  classical
  have hx_mem : x_a ∈ invalidFinset (@ohPenalty k l) := by
    rw [mem_invalidFinset, ne_eq, ohPenalty_eq_zero_iff]
    exact hinv
  rw [ohGammaPrime, Finset.sup'_lt_iff] at hγ
  have hlt_xa :
      (ohDownNeighbors x_a).inf' (ohDownNeighbors_nonempty hl hinv)
        (fun x_b ↦ (ohCost M x_b - ohCost M x_a) / (ohPenalty x_a - ohPenalty x_b)) < γ := by
    have hsup := hγ x_a hx_mem
    simpa [hinv] using hsup
  obtain ⟨x_b, hxb_mem, hxb_eq⟩ :=
    Finset.exists_mem_eq_inf' (ohDownNeighbors_nonempty hl hinv)
      (fun x_b ↦ (ohCost M x_b - ohCost M x_a) / (ohPenalty x_a - ohPenalty x_b))
  have hxb_prop := (Finset.mem_filter.mp hxb_mem).2
  have hlt_ratio : (ohCost M x_b - ohCost M x_a) / (ohPenalty x_a - ohPenalty x_b) < γ := by
    rwa [← hxb_eq]
  have hmul : ohCost M x_b - ohCost M x_a < γ * (ohPenalty x_a - ohPenalty x_b) :=
    (div_lt_iff₀ hxb_prop.2).mp hlt_ratio
  refine ⟨x_b, hxb_prop.1, ?_⟩
  rw [ohEnergy_eq, ohEnergy_eq]
  linarith

/-- **Theorem 1** (`\label{theorem_oh_no_invalid_local_minima}`, `main.tex:285-287`): for any
one-hot QUBO-encoded DQM (`l ≥ 1`), there exists `γ'_{OH}` such that for all `γ > γ'_{OH}` and
every invalid solution `x_a ∈ S'`, there exists a 1-local neighbor `x_b` with
`f_{OH}(x_b) < f_{OH}(x_a)` (so no invalid solution occupies a local minimum). -/
theorem theorem_1_oh_no_invalid_local_minima {k l : ℕ} (M : DQM k l) (hl : 1 ≤ l) :
    ∃ γ' : ℝ, ∀ γ : ℝ, γ' < γ → ∀ x_a : OHVec k l, ¬IsOHValid x_a →
      ∃ x_b : OHVec k l, hammingDist x_a x_b = 1 ∧ ohEnergy M γ x_b < ohEnergy M γ x_a := by
  by_cases hk : 1 ≤ k
  · exact ⟨ohGammaPrime M hk hl, fun γ hγ x_a hinv ↦
      oh_exists_lower_neighbor_of_gt_gammaPrime M hk hl hγ hinv⟩
  · refine ⟨0, fun _ _ x_a hinv ↦ ?_⟩
    exfalso
    apply hinv
    rw [isOHValid_iff]
    intro i
    exact absurd i.isLt (by omega)

theorem theorem_1_oh_no_invalid_local_min {k l : ℕ} (M : DQM k l) (hl : 1 ≤ l) :
    ∃ γ' : ℝ, ∀ γ : ℝ, γ' < γ → ∀ x_a : OHVec k l, ¬IsOHValid x_a →
      ¬IsHammingLocalMin (ohEnergy M γ) x_a := by
  obtain ⟨γ', hγ'⟩ := theorem_1_oh_no_invalid_local_minima M hl
  refine ⟨γ', fun γ hγ x_a hinv ↦ ?_⟩
  obtain ⟨x_b, hdist, hlt⟩ := hγ' γ hγ x_a hinv
  exact not_isHammingLocalMin_of_lt hdist hlt

/-! ### Theorem 2: Valid one-hot local-minimum thresholds `γ''_{OH}` and `γ'''_{OH}` -/

/-- Every 1-local neighbor of a valid one-hot solution has penalty `1` (hence is invalid, and
`p(x_a) - p(x_b) = -1`; proof of Theorem 2 / `\label{theorem 3}`, `main.tex:382`). -/
theorem ohPenalty_neighbor_of_valid {k l : ℕ} {x_a x_b : OHVec k l}
    (hval : IsOHValid x_a) (hdist : hammingDist x_a x_b = 1) :
    ohPenalty x_b = 1 := by
  obtain ⟨⟨i, α⟩, hne, _⟩ := hammingDist_eq_one_iff.mp hdist
  have hxb : update x_a (i, α) (!x_a (i, α)) = x_b :=
    update_not_eq_of_hammingDist_le_one (le_of_eq hdist) hne
  have hpa : ohPenalty x_a = 0 := ohPenalty_eq_zero_iff.mpr hval
  have hreg : ohRegSum x_a i = 1 := isOHValid_iff.mp hval i
  rw [← hxb]
  cases hxa : x_a (i, α)
  · simp only [Bool.not_false]
    have hdiff := ohPenalty_sub_update_false x_a i α hxa
    rw [hpa, hreg] at hdiff
    push_cast at hdiff
    linarith
  · simp only [Bool.not_true]
    have hdiff := ohPenalty_sub_update_true x_a i α hxa
    rw [hpa, hreg] at hdiff
    push_cast at hdiff
    linarith

/-- Finset of all 1-local Hamming neighbors of a one-hot vector `x_a`. -/
def ohNeighbors {k l : ℕ} (x_a : OHVec k l) : Finset (OHVec k l) :=
  Finset.univ.filter fun x_b ↦ hammingDist x_a x_b = 1

theorem ohNeighbors_nonempty {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (x_a : OHVec k l) :
    (ohNeighbors x_a).Nonempty := by
  let p : Fin k × Fin l := (⟨0, hk⟩, ⟨0, hl⟩)
  exact ⟨update x_a p (!x_a p),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingDist_update_of_ne (by simp)⟩⟩

/-- Exact lower threshold `γ''_{OH} = min_{x_a ∈ S} max_{|x_b - x_a| = 1} (c(x_a) - c(x_b))`
(Eq. 20, `main.tex:397`). -/
noncomputable def ohGammaDoublePrime {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 1 ≤ l) : ℝ :=
  (validFinset (@ohPenalty k l)).inf' (ohValidFinset_nonempty hl) fun x_a ↦
    (ohNeighbors x_a).sup' (ohNeighbors_nonempty hk hl x_a) fun x_b ↦
      ohCost M x_a - ohCost M x_b

/-- Exact upper threshold `γ'''_{OH} = max_{x_a ∈ S} max_{|x_b - x_a| = 1} (c(x_a) - c(x_b))`
(Eq. 21, `main.tex:403`). -/
noncomputable def ohGammaTriplePrime {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 1 ≤ l) : ℝ :=
  (validFinset (@ohPenalty k l)).sup' (ohValidFinset_nonempty hl) fun x_a ↦
    (ohNeighbors x_a).sup' (ohNeighbors_nonempty hk hl x_a) fun x_b ↦
      ohCost M x_a - ohCost M x_b

theorem ohGammaDoublePrime_le_triplePrime {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ohGammaDoublePrime M hk hl ≤ ohGammaTriplePrime M hk hl := by
  obtain ⟨x_a, hx_a⟩ := ohValidFinset_nonempty (k := k) hl
  let g : OHVec k l → ℝ := fun x_a ↦
    (ohNeighbors x_a).sup' (ohNeighbors_nonempty hk hl x_a) fun x_b ↦
      ohCost M x_a - ohCost M x_b
  exact (Finset.inf'_le g hx_a).trans (Finset.le_sup' g hx_a)

/-- Exact characterization of when a valid one-hot vector `x_a` is a strict local minimum. -/
theorem oh_valid_isHammingLocalMin_iff {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 1 ≤ l)
    {γ : ℝ} {x_a : OHVec k l} (hval : IsOHValid x_a) :
    IsHammingLocalMin (ohEnergy M γ) x_a ↔
      (ohNeighbors x_a).sup' (ohNeighbors_nonempty hk hl x_a)
        (fun x_b ↦ ohCost M x_a - ohCost M x_b) < γ := by
  rw [isHammingLocalMin_iff, Finset.sup'_lt_iff]
  have hpa : ohPenalty x_a = 0 := ohPenalty_eq_zero_iff.mpr hval
  constructor
  · intro h x_b hxb
    have hdist : hammingDist x_a x_b = 1 := (Finset.mem_filter.mp hxb).2
    have hpb : ohPenalty x_b = 1 := ohPenalty_neighbor_of_valid hval hdist
    have hlt := h x_b hdist
    simp only [ohEnergy_eq, hpa, hpb, mul_zero, add_zero, mul_one] at hlt
    linarith
  · intro h x_b hdist
    have hpb : ohPenalty x_b = 1 := ohPenalty_neighbor_of_valid hval hdist
    have hlt := h x_b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩)
    simp only [ohEnergy_eq, hpa, hpb, mul_zero, add_zero, mul_one]
    linarith

/-- For `γ < γ''_{OH}`, no valid one-hot solution occupies a local minimum (in fact, each valid
solution has a strictly lower-energy neighbor). -/
theorem oh_no_valid_local_min_of_lt_gammaDoublePrime {k l : ℕ} (M : DQM k l)
    (hk : 1 ≤ k) (hl : 1 ≤ l) {γ : ℝ} (hγ : γ < ohGammaDoublePrime M hk hl)
    {x_a : OHVec k l} (hval : IsOHValid x_a) :
    ¬IsHammingLocalMin (ohEnergy M γ) x_a := by
  rw [oh_valid_isHammingLocalMin_iff M hk hl hval]
  have hmem : x_a ∈ validFinset (@ohPenalty k l) :=
    mem_validFinset.mpr (ohPenalty_eq_zero_iff.mpr hval)
  have hle : ohGammaDoublePrime M hk hl ≤
      (ohNeighbors x_a).sup' (ohNeighbors_nonempty hk hl x_a)
        (fun x_b ↦ ohCost M x_a - ohCost M x_b) :=
    Finset.inf'_le _ hmem
  linarith

/-- Sharpness of `γ''_{OH}`: for every `γ > γ''_{OH}`, at least one valid one-hot solution
occupies a strict local minimum. -/
theorem oh_exists_valid_local_min_of_gt_gammaDoublePrime {k l : ℕ} (M : DQM k l)
    (hk : 1 ≤ k) (hl : 1 ≤ l) {γ : ℝ} (hγ : ohGammaDoublePrime M hk hl < γ) :
    ∃ x_a : OHVec k l, IsOHValid x_a ∧ IsHammingLocalMin (ohEnergy M γ) x_a := by
  obtain ⟨x_a, hx_mem, hx_eq⟩ := Finset.exists_mem_eq_inf' (ohValidFinset_nonempty (k := k) hl)
    (fun x_a ↦ (ohNeighbors x_a).sup' (ohNeighbors_nonempty hk hl x_a)
      fun x_b ↦ ohCost M x_a - ohCost M x_b)
  have hval : IsOHValid x_a := ohPenalty_eq_zero_iff.mp (mem_validFinset.mp hx_mem)
  refine ⟨x_a, hval, (oh_valid_isHammingLocalMin_iff M hk hl hval).mpr ?_⟩
  rw [← hx_eq]
  exact hγ

/-- For `γ > γ'''_{OH}`, every valid one-hot solution occupies a strict local minimum. -/
theorem oh_all_valid_local_min_of_gt_gammaTriplePrime {k l : ℕ} (M : DQM k l)
    (hk : 1 ≤ k) (hl : 1 ≤ l) {γ : ℝ} (hγ : ohGammaTriplePrime M hk hl < γ)
    {x_a : OHVec k l} (hval : IsOHValid x_a) :
    IsHammingLocalMin (ohEnergy M γ) x_a := by
  rw [oh_valid_isHammingLocalMin_iff M hk hl hval]
  have hmem : x_a ∈ validFinset (@ohPenalty k l) :=
    mem_validFinset.mpr (ohPenalty_eq_zero_iff.mpr hval)
  let g : OHVec k l → ℝ := fun x_a ↦
    (ohNeighbors x_a).sup' (ohNeighbors_nonempty hk hl x_a) fun x_b ↦
      ohCost M x_a - ohCost M x_b
  exact lt_of_le_of_lt (Finset.le_sup' g hmem) hγ

/-- **Theorem 2** (`\label{theorem 3}`, `main.tex:377-379`): for any one-hot QUBO-encoded DQM
(`k ≥ 1, l ≥ 1`), there exist `γ''_{OH}` and `γ'''_{OH}` such that no valid solution is a local
minimum for `γ < γ''_{OH}`, and all valid solutions are local minima for `γ > γ'''_{OH}`. -/
theorem theorem_2_oh_valid_local_minima {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (∃ γ'' : ℝ, ∀ γ : ℝ, γ < γ'' →
      ∀ x_a : OHVec k l, IsOHValid x_a → ¬IsHammingLocalMin (ohEnergy M γ) x_a) ∧
    (∃ γ''' : ℝ, ∀ γ : ℝ, γ''' < γ →
      ∀ x_a : OHVec k l, IsOHValid x_a → IsHammingLocalMin (ohEnergy M γ) x_a) :=
  ⟨⟨ohGammaDoublePrime M hk hl, fun _ hγ _ hval ↦
      oh_no_valid_local_min_of_lt_gammaDoublePrime M hk hl hγ hval⟩,
   ⟨ohGammaTriplePrime M hk hl, fun _ hγ _ hval ↦
      oh_all_valid_local_min_of_gt_gammaTriplePrime M hk hl hγ hval⟩⟩

/-! ### Corollary 1.1: `γ*_{OH} ≠ γ'_{OH}` in general -/

/-- Helper constructor for a `k = 2, l = 2` standard DQM from the upper-triangular `4 × 4` QUBO
cost matrix entries: diagonal `(d00, d01, d10, d11)` and cross block
`(c00, c01, c10, c11)` coupling register 0 bits `(0, 1)` with register 1 bits `(0, 1)`. -/
def dqm22 (d00 d01 d10 d11 c00 c01 c10 c11 : ℝ) : DQM 2 2 where
  coeff i j α β :=
    match i.val, j.val, α.val, β.val with
    | 0, 0, 0, 0 => d00
    | 0, 0, 1, 1 => d01
    | 1, 1, 0, 0 => d10
    | 1, 1, 1, 1 => d11
    | 1, 0, 0, 0 => c00
    | 1, 0, 1, 0 => c01
    | 1, 0, 0, 1 => c10
    | 1, 0, 1, 1 => c11
    | _, _, _, _ => 0

theorem dqm22_isStandard (d00 d01 d10 d11 c00 c01 c10 c11 : ℝ) :
    (dqm22 d00 d01 d10 d11 c00 c01 c10 c11).IsStandard := by
  rw [DQM.isStandard_iff]
  refine ⟨fun i j α β hij ↦ ?_, fun i α β hαβ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
      simp_all [dqm22]
  · fin_cases i <;> fin_cases α <;> fin_cases β <;>
      simp_all [dqm22]

/-- Explicit expansion of `ohCost` for `dqm22`, matching the matrix quadratic form `x^T Q x`. -/
theorem ohCost_dqm22 (d00 d01 d10 d11 c00 c01 c10 c11 : ℝ) (x : OHVec 2 2) :
    ohCost (dqm22 d00 d01 d10 d11 c00 c01 c10 c11) x =
      d00 * bitVal (x (0, 0)) + d01 * bitVal (x (0, 1)) +
      d10 * bitVal (x (1, 0)) + d11 * bitVal (x (1, 1)) +
      c00 * bitVal (x (0, 0)) * bitVal (x (1, 0)) +
      c01 * bitVal (x (0, 0)) * bitVal (x (1, 1)) +
      c10 * bitVal (x (0, 1)) * bitVal (x (1, 0)) +
      c11 * bitVal (x (0, 1)) * bitVal (x (1, 1)) := by
  rw [ohCost_of_isStandard (dqm22_isStandard d00 d01 d10 d11 c00 c01 c10 c11)]
  simp only [Fin.sum_univ_two, dqm22, Fin.val_zero, Fin.val_one, lt_self_iff_false, ↓reduceIte,
    Fin.zero_lt_one, not_lt_of_ge (Fin.zero_le _)]
  ring

/-- Helper formula for `ohPenalty` on `OHVec 2 2`. -/
private theorem ohPenalty_22 (x : OHVec 2 2) :
    ohPenalty x =
      (bitVal (x (0, 0)) + bitVal (x (0, 1)) - 1) ^ 2 +
      (bitVal (x (1, 0)) + bitVal (x (1, 1)) - 1) ^ 2 := by
  rw [ohPenalty_eq_sum_ohRegSum, Fin.sum_univ_two]
  simp only [← sum_bitVal_eq_ohRegSum, Fin.sum_univ_two]

/-- The `k = 2, l = 2` one-hot DQM counterexample of Eq. (18) (`main.tex:360-366`). -/
def ohCounterexample1 : DQM 2 2 := dqm22 3 3 4 7 2 4 1 2

theorem ohCounterexample1_isStandard : ohCounterexample1.IsStandard :=
  dqm22_isStandard 3 3 4 7 2 4 1 2

/-- Helper constructing an `OHVec 2 2` from four explicit Booleans `(b00, b01, b10, b11)`. -/
def ohVec22 (b00 b01 b10 b11 : Bool) : OHVec 2 2 :=
  fun p ↦ match p.1.val, p.2.val with
    | 0, 0 => b00
    | 0, 1 => b01
    | 1, 0 => b10
    | _, _ => b11

private theorem forall_ohVec22 {P : OHVec 2 2 → Prop}
    (h : ∀ b00 b01 b10 b11 : Bool, P (ohVec22 b00 b01 b10 b11)) (x : OHVec 2 2) : P x := by
  have heq : x = ohVec22 (x (0, 0)) (x (0, 1)) (x (1, 0)) (x (1, 1)) := by
    funext ⟨i, α⟩
    fin_cases i <;> fin_cases α <;> rfl
  rw [heq]
  exact h _ _ _ _

private theorem optValidCost_ohCounterexample1 :
    optValidCost (ohCost ohCounterexample1) ohPenalty (ohValidFinset_nonempty (by omega)) = 8 := by
  refine optValidCost_eq_of_bounds _ (fun x hval ↦ ?_) ⟨ohVec22 false true true false, ?_, ?_⟩
  · revert hval
    refine forall_ohVec22 (P := fun x ↦ ohPenalty x = 0 → 8 ≤ ohCost ohCounterexample1 x)
      (fun b00 b01 b10 b11 ↦ ?_) x
    cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;>
      simp [ohPenalty_22, ohCounterexample1, ohCost_dqm22, ohVec22] <;> norm_num
  · rw [ohPenalty_22]; norm_num [ohVec22]
  · rw [ohCounterexample1, ohCost_dqm22]; norm_num [ohVec22]

/-- In Eq. (18), `γ*_{OH} = 5` (`main.tex:369`). -/
theorem ohGammaStar_ohCounterexample1 :
    ohGammaStar ohCounterexample1 (by omega) (by omega) = 5 := by
  unfold ohGammaStar
  refine gammaStar_eq_of_bounds _ _ (fun x hne ↦ ?_) ⟨ohVec22 true false false false, ?_, ?_⟩
  · rw [optValidCost_ohCounterexample1]
    revert hne
    refine forall_ohVec22
      (P := fun x ↦ ohPenalty x ≠ 0 → (8 - ohCost ohCounterexample1 x) / ohPenalty x ≤ 5)
      (fun b00 b01 b10 b11 ↦ ?_) x
    cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;>
      simp [ohPenalty_22, ohCounterexample1, ohCost_dqm22, ohVec22] <;> norm_num
  · rw [ohPenalty_22]; norm_num [ohVec22]
  · rw [optValidCost_ohCounterexample1, ohCounterexample1, ohCost_dqm22, ohPenalty_22]
    norm_num [ohVec22]

/-- In Eq. (18), the invalid vector `(1, 0, 0, 0)` is a strict local minimum for every `γ ∈ (3, 6)`,
and in particular for every `γ ∈ (5, 6) = (γ*_{OH}, γ'_{OH})` (`main.tex:373`). -/
theorem ohCounterexample1_invalid_local_min {γ : ℝ} (hlo : 3 < γ) (hhi : γ < 6) :
    ¬IsOHValid (ohVec22 true false false false) ∧
      IsHammingLocalMin (ohEnergy ohCounterexample1 γ) (ohVec22 true false false false) := by
  constructor
  · rw [← ohPenalty_eq_zero_iff, ohPenalty_22]
    norm_num [ohVec22]
  · rw [isHammingLocalMin_iff_update]
    intro ⟨i, α⟩
    fin_cases i <;> fin_cases α <;>
      simp [ohEnergy_eq, ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22] <;>
      linarith

/-- In Eq. (18), `γ'_{OH} = 6` (`main.tex:369`). -/
theorem ohGammaPrime_ohCounterexample1 :
    ohGammaPrime ohCounterexample1 (by omega) (by omega) = 6 := by
  apply le_antisymm
  · unfold ohGammaPrime
    rw [Finset.sup'_le_iff]
    intro x hx
    have hinv : ¬IsOHValid x := by
      rw [← ohPenalty_eq_zero_iff]
      exact mem_invalidFinset.mp hx
    simp only [hinv]
    -- Show every invalid vector `x` has a penalty-decreasing neighbor with ratio `≤ 6`.
    suffices h : ∃ y ∈ ohDownNeighbors x,
        (ohCost ohCounterexample1 y - ohCost ohCounterexample1 x) /
          (ohPenalty x - ohPenalty y) ≤ 6 by
      obtain ⟨y, hy, hle⟩ := h
      exact (Finset.inf'_le
        (fun x_b ↦ (ohCost ohCounterexample1 x_b - ohCost ohCounterexample1 x) /
          (ohPenalty x - ohPenalty x_b)) hy).trans hle
    have hstep : ∀ (v : OHVec 2 2) (p : Fin 2 × Fin 2) (b : Bool),
        v p ≠ b → 0 < ohPenalty v - ohPenalty (update v p b) →
        (ohCost ohCounterexample1 (update v p b) - ohCost ohCounterexample1 v) /
          (ohPenalty v - ohPenalty (update v p b)) ≤ 6 →
        ∃ y ∈ ohDownNeighbors v,
          (ohCost ohCounterexample1 y - ohCost ohCounterexample1 v) /
            (ohPenalty v - ohPenalty y) ≤ 6 :=
      fun v p b hne hpos hle ↦
        ⟨update v p b, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hammingDist_update_of_ne hne, hpos⟩, hle⟩
    have hpx : ohPenalty x ≠ 0 := mem_invalidFinset.mp hx
    revert hpx
    refine forall_ohVec22
      (P := fun x ↦ ohPenalty x ≠ 0 → ∃ y ∈ ohDownNeighbors x,
        (ohCost ohCounterexample1 y - ohCost ohCounterexample1 x) /
          (ohPenalty x - ohPenalty y) ≤ 6)
      (fun b00 b01 b10 b11 ↦ ?_) x
    cases b00 <;> cases b01 <;> cases b10 <;> cases b11
    · intro _; exact hstep _ (0, 0) true (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro _; exact hstep _ (0, 1) true (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro _; exact hstep _ (0, 1) true (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro _; exact hstep _ (1, 1) false (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro _; exact hstep _ (1, 0) true (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro h; exfalso; apply h; rw [ohPenalty_22]; norm_num [ohVec22]
    · intro h; exfalso; apply h; rw [ohPenalty_22]; norm_num [ohVec22]
    · intro _; exact hstep _ (1, 1) false (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro _; exact hstep _ (1, 0) true (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro h; exfalso; apply h; rw [ohPenalty_22]; norm_num [ohVec22]
    · intro h; exfalso; apply h; rw [ohPenalty_22]; norm_num [ohVec22]
    · intro _; exact hstep _ (1, 1) false (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro _; exact hstep _ (0, 0) false (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro _; exact hstep _ (0, 0) false (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro _; exact hstep _ (0, 0) false (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
    · intro _; exact hstep _ (0, 0) false (by decide)
        (by simp [ohPenalty_22, ohVec22])
        (by simp [ohCounterexample1, ohCost_dqm22, ohPenalty_22, ohVec22]; norm_num)
  · -- Lower bound: if `γ' < 6`, pick `γ = max 4 ((γ' + 6) / 2) ∈ (3, 6)`, contradicting Theorem 1.
    by_contra hlt
    push Not at hlt
    have hk : 1 ≤ 2 := by omega
    set g : ℝ := ohGammaPrime ohCounterexample1 hk hk
    set γ : ℝ := max 4 ((g + 6) / 2)
    have hgt : g < γ := by
      have : (g + 6) / 2 ≤ γ := le_max_right _ _
      linarith
    have h3 : 3 < γ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have h6 : γ < 6 := max_lt (by norm_num) (by linarith)
    have ⟨hinv, hlmin⟩ := ohCounterexample1_invalid_local_min h3 h6
    obtain ⟨x_b, hdist, hlt_e⟩ :=
      oh_exists_lower_neighbor_of_gt_gammaPrime ohCounterexample1 hk hk hgt hinv
    exact not_isHammingLocalMin_of_lt hdist hlt_e hlmin

/-- **Corollary 1.1** (`\label{theorem_oh_gammastar_neq_gammaprime}`, `main.tex:351-353`):
it is not true in general that `γ*_{OH} = γ'_{OH}`; specifically, for Eq. (18),
`γ*_{OH} = 5 < 6 = γ'_{OH}`, and any penalty threshold `γ'` above which no invalid solution is a
local minimum must satisfy `γ*_{OH} < γ'`. -/
theorem corollary_1_1_oh_gammaStar_ne_gammaPrime :
    ∃ (M : DQM 2 2), M.IsStandard ∧
      ohGammaStar M (by omega) (by omega) < ohGammaPrime M (by omega) (by omega) ∧
      (∀ γ' : ℝ,
        (∀ γ : ℝ, γ' < γ → ∀ x_a : OHVec 2 2, ¬IsOHValid x_a →
          ¬IsHammingLocalMin (ohEnergy M γ) x_a) →
        ohGammaStar M (by omega) (by omega) < γ') := by
  refine ⟨ohCounterexample1, ohCounterexample1_isStandard, ?_, ?_⟩
  · rw [ohGammaStar_ohCounterexample1, ohGammaPrime_ohCounterexample1]
    norm_num
  · intro γ' hγ'
    rw [ohGammaStar_ohCounterexample1]
    by_contra hle
    push Not at hle
    have h55 : γ' < (11 / 2 : ℝ) := by linarith
    have ⟨hinv, hlmin⟩ :=
      ohCounterexample1_invalid_local_min (γ := 11 / 2) (by norm_num) (by norm_num)
    exact hγ' (11 / 2) h55 _ hinv hlmin

/-! ### Corollary 2.1: `γ''_{OH} < γ*_{OH}` in general (`main.tex:414-416`) -/

/-- The `k = 2, l = 2` one-hot DQM counterexample of Eq. (22) (`main.tex:423-429`). -/
def ohCounterexample2 : DQM 2 2 := dqm22 7 7 2 6 5 4 5 9

theorem ohCounterexample2_isStandard : ohCounterexample2.IsStandard :=
  dqm22_isStandard 7 7 2 6 5 4 5 9

private theorem optValidCost_ohCounterexample2 :
    optValidCost (ohCost ohCounterexample2) ohPenalty (ohValidFinset_nonempty (by omega)) = 14 := by
  refine optValidCost_eq_of_bounds _ (fun x hval ↦ ?_) ⟨ohVec22 false true true false, ?_, ?_⟩
  · revert hval
    refine forall_ohVec22 (P := fun x ↦ ohPenalty x = 0 → 14 ≤ ohCost ohCounterexample2 x)
      (fun b00 b01 b10 b11 ↦ ?_) x
    cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;>
      simp [ohPenalty_22, ohCounterexample2, ohCost_dqm22, ohVec22] <;> norm_num
  · rw [ohPenalty_22]; norm_num [ohVec22]
  · rw [ohCounterexample2, ohCost_dqm22]; norm_num [ohVec22]

/-- In Eq. (22), `γ*_{OH} = 12` (`main.tex:432`). -/
theorem ohGammaStar_ohCounterexample2 :
    ohGammaStar ohCounterexample2 (by omega) (by omega) = 12 := by
  unfold ohGammaStar
  refine gammaStar_eq_of_bounds _ _ (fun x hne ↦ ?_) ⟨ohVec22 false false true false, ?_, ?_⟩
  · rw [optValidCost_ohCounterexample2]
    revert hne
    refine forall_ohVec22
      (P := fun x ↦ ohPenalty x ≠ 0 → (14 - ohCost ohCounterexample2 x) / ohPenalty x ≤ 12)
      (fun b00 b01 b10 b11 ↦ ?_) x
    cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;>
      simp [ohPenalty_22, ohCounterexample2, ohCost_dqm22, ohVec22] <;> norm_num
  · rw [ohPenalty_22]; norm_num [ohVec22]
  · rw [optValidCost_ohCounterexample2, ohCounterexample2, ohCost_dqm22, ohPenalty_22]
    norm_num [ohVec22]

/-- In Eq. (22), the non-optimal valid solution `(1, 0, 0, 1)` (cost `17 > 14`) is already a
strict local minimum for every `γ > 11` (`main.tex:432`). -/
theorem ohCounterexample2_nonopt_valid_local_min {γ : ℝ} (hγ : 11 < γ) :
    IsOHValid (ohVec22 true false false true) ∧
      optValidCost (ohCost ohCounterexample2) ohPenalty (ohValidFinset_nonempty (by omega)) <
        ohCost ohCounterexample2 (ohVec22 true false false true) ∧
      IsHammingLocalMin (ohEnergy ohCounterexample2 γ) (ohVec22 true false false true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← ohPenalty_eq_zero_iff, ohPenalty_22]
    norm_num [ohVec22]
  · rw [optValidCost_ohCounterexample2, ohCounterexample2, ohCost_dqm22]
    norm_num [ohVec22]
  · rw [isHammingLocalMin_iff_update]
    intro ⟨i, α⟩
    fin_cases i <;> fin_cases α <;>
      simp [ohEnergy_eq, ohCounterexample2, ohCost_dqm22, ohPenalty_22, ohVec22] <;>
      linarith

/-- In Eq. (22), `γ''_{OH} = 11` (`main.tex:432`). -/
theorem ohGammaDoublePrime_ohCounterexample2 :
    ohGammaDoublePrime ohCounterexample2 (by omega) (by omega) = 11 := by
  have hk : 1 ≤ 2 := by omega
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    set g : ℝ := ohGammaDoublePrime ohCounterexample2 hk hk
    have h11 : 11 < (11 + g) / 2 := by linarith
    have hlt : (11 + g) / 2 < g := by linarith
    have ⟨hval, _, hlmin⟩ := ohCounterexample2_nonopt_valid_local_min h11
    exact oh_no_valid_local_min_of_lt_gammaDoublePrime ohCounterexample2 hk hk hlt hval hlmin
  · unfold ohGammaDoublePrime
    rw [Finset.le_inf'_iff]
    intro x hx
    have hval : ohPenalty x = 0 := mem_validFinset.mp hx
    -- Show each of the 4 valid vectors has a neighbor with `c(x) - c(y) ≥ 11`.
    suffices h :
        ∃ y ∈ ohNeighbors x, 11 ≤ ohCost ohCounterexample2 x - ohCost ohCounterexample2 y by
      obtain ⟨y, hy, hle⟩ := h
      exact hle.trans (Finset.le_sup'
        (f := fun x_b ↦ ohCost ohCounterexample2 x - ohCost ohCounterexample2 x_b) hy)
    revert hval
    refine forall_ohVec22
      (P := fun x ↦ ohPenalty x = 0 → ∃ y ∈ ohNeighbors x,
        11 ≤ ohCost ohCounterexample2 x - ohCost ohCounterexample2 y)
      (fun b00 b01 b10 b11 ↦ ?_) x
    cases b00 <;> cases b01 <;> cases b10 <;> cases b11
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro _; refine ⟨update (ohVec22 false true false true) (0, 1) false,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingDist_update_of_ne (by decide)⟩, ?_⟩
      simp [ohCounterexample2, ohCost_dqm22, ohVec22]; norm_num
    · intro _; refine ⟨update (ohVec22 false true true false) (0, 1) false,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingDist_update_of_ne (by decide)⟩, ?_⟩
      simp [ohCounterexample2, ohCost_dqm22, ohVec22]; norm_num
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro _; refine ⟨update (ohVec22 true false false true) (0, 0) false,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingDist_update_of_ne (by decide)⟩, ?_⟩
      simp [ohCounterexample2, ohCost_dqm22, ohVec22]; norm_num
    · intro _; refine ⟨update (ohVec22 true false true false) (0, 0) false,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingDist_update_of_ne (by decide)⟩, ?_⟩
      simp [ohCounterexample2, ohCost_dqm22, ohVec22]; norm_num
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h
    · intro h; exfalso; rw [ohPenalty_22] at h; norm_num [ohVec22] at h

/-- **Corollary 2.1** (unlabeled corollary after `\label{theorem 3}`, `main.tex:414-416`):
it is not true in general that `γ*_{OH} = γ''_{OH}`; specifically, for Eq. (22),
`γ''_{OH} = 11 < 12 = γ*_{OH}`, and any threshold `γ''` below which no valid solution is a local
minimum must satisfy `γ'' < γ*_{OH}`. -/
theorem corollary_2_1_oh_gammaDoublePrime_lt_gammaStar :
    ∃ (M : DQM 2 2), M.IsStandard ∧
      ohGammaDoublePrime M (by omega) (by omega) < ohGammaStar M (by omega) (by omega) ∧
      (∀ γ'' : ℝ,
        (∀ γ : ℝ, γ < γ'' → ∀ x_a : OHVec 2 2, IsOHValid x_a →
          ¬IsHammingLocalMin (ohEnergy M γ) x_a) →
        γ'' < ohGammaStar M (by omega) (by omega)) := by
  refine ⟨ohCounterexample2, ohCounterexample2_isStandard, ?_, ?_⟩
  · rw [ohGammaDoublePrime_ohCounterexample2, ohGammaStar_ohCounterexample2]
    norm_num
  · intro γ'' hγ''
    rw [ohGammaStar_ohCounterexample2]
    by_contra hge
    push Not at hge
    have hlt : (23 / 2 : ℝ) < γ'' := by linarith
    have ⟨hval, _, hlmin⟩ := ohCounterexample2_nonopt_valid_local_min (γ := 23 / 2) (by norm_num)
    exact hγ'' (23 / 2) hlt _ hval hlmin

end Papers.arxiv_2305_00568
