module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling-Hua Chang, Po-Ning Chen, Fady Alajaji,
   "On Decoder Ties for the Binary Symmetric Channel with Arbitrarily Distributed Input",
   arXiv:2303.08175 (v1), https://arxiv.org/abs/2303.08175v1, DOI:
   https://doi.org/10.3390/e25040668. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08175.FiberBound

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Main Theorem, Error Exponent Corollary, and Non-Uniform Code Witness

This file completes the formalization of Chang, Chen, and Alajaji (`arXiv:2303.08175v1`):

- **Three-level partition assembly (`\eqref{Tk}`, `\eqref{u}`, `\eqref{Last}`)**: Aggregating
  Proposition 9 across Proposition 4's representative fibers and Proposition 3's stage cells
  yields the linear tie-to-tie-free error ratio bound
  $$\delta_n \le 2 q n \, b_n, \qquad q = \frac{1 - p}{p}.$$
- **Main Theorem (`Theorem` `\ref{theorem}`, `\eqref{eq:bnan}`)**: For every blocklength $n$,
  crossover probability $0 < p < 1/2$, codebook $\mathcal{C}_n \subseteq \{0, 1\}^n$ of size $M$,
  and arbitrary prior $P_{X^n}$ on $\mathcal{C}_n$, the minimum MAP decoding error probability
  $a_n$ satisfies
  $$b_n \le a_n \le (1 + 2 q n) \, b_n.$$
  We provide both the indexed codebook theorem (`minMapErrProb_bounds`) and the `Finset`-support
  formulation (`codebook_minMapErrProb_bounds`).
- **Error Exponent Equality (`Remark` `\ref{Remark1}`)**: Using `InformationTheory.errExponent`,
  we establish the non-asymptotic sandwich
  $$E_n((1 + 2 q n) b_n) \le E_n(a_n) \le E_n(b_n)$$
  and prove that the additive gap $\frac{1}{n} \log_2(1 + 2 q n) \to 0$ as $n \to \infty$, so
  decoder ties do not affect the error exponent.
- **Example 1 / Appendix A Non-Uniform Witness (`M = n = 4`)**: Explicit instantiation on
  $\mathcal{C}_4 = \{0000, 0101, 0110, 0111\}$ with prior weights
  $(q^2, 1, 1, q^{-2}) / (2 + q^2 + q^{-2})$, verifying strict positivity of $b_4, \delta_4, a_4$
  and nonemptiness of the unflippable tie branch $\mathscr{T}_{2|1}$.
-/

namespace Papers.arxiv_2303_08175

open InformationTheory

public section

/-! ### Aggregation across the three-level partition (`\eqref{Tk}`, `\eqref{u}`, `\eqref{Last}`) -/

section Assembly

/-- Aggregation over Proposition 4's representative fibers (`\eqref{u}`):
the joint probability mass of `tieBranchStage ... i j k` is at most `bscRatio p * n` times
that of `noTieBranchStage ... i j k`. -/
theorem tieBranchStage_mass_le_bscRatio_mul_n_mul_noTieBranchStage_mass {n M : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M))
    {i j : Fin M} (hij : i ≠ j) {k : ℕ} (hk : k < (diffCoords c i j).card) :
    (∑ y ∈ tieBranchStage p hp0.le (by linarith) c π i j k,
        jointProb p hp0.le (by linarith) c π i y) ≤
      (bscRatio p * (n : ℝ)) *
        (∑ w ∈ noTieBranchStage p hp0.le (by linarith) c π i j k,
          jointProb p hp0.le (by linarith) c π i w) := by
  have hp1 : p ≤ 1 := by linarith
  have hq_pos : 0 < bscRatio p := lt_trans zero_lt_one (one_lt_bscRatio hp0 hp_half)
  have hqn_nonneg : 0 ≤ bscRatio p * (n : ℝ) := by positivity
  obtain ⟨U, hU_sub, hU_disj_tie, hU_cover, hU_disj_notie⟩ :=
    exists_repSet_tieBranchFiber_partition p hp0.le hp1 c π i j k
  have h_tie_sum : (∑ y ∈ tieBranchStage p hp0.le hp1 c π i j k,
        jointProb p hp0.le hp1 c π i y) =
      ∑ u ∈ U, ∑ y ∈ tieBranchFiber p hp0.le hp1 c π i j k u,
        jointProb p hp0.le hp1 c π i y := by
    rw [← hU_cover, Finset.sum_biUnion]
    intro u₁ hu₁ u₂ hu₂ hne
    exact hU_disj_tie hu₁ hu₂ hne
  have h_notie_sum : (∑ u ∈ U, ∑ w ∈ noTieBranchFiber p hp0.le hp1 c π i j k u,
        jointProb p hp0.le hp1 c π i w) ≤
      ∑ w ∈ noTieBranchStage p hp0.le hp1 c π i j k,
        jointProb p hp0.le hp1 c π i w := by
    rw [← Finset.sum_biUnion (fun u₁ hu₁ u₂ hu₂ hne ↦ hU_disj_notie hu₁ hu₂ hne)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun w _ _ ↦ jointProb_nonneg p hp0.le hp1 c π i w)
    intro w hw
    obtain ⟨u, _, hwu⟩ := Finset.mem_biUnion.mp hw
    exact noTieBranchFiber_subset_noTieBranchStage p hp0.le hp1 c π i j k u hwu
  rw [h_tie_sum]
  calc
    (∑ u ∈ U, ∑ y ∈ tieBranchFiber p hp0.le hp1 c π i j k u,
        jointProb p hp0.le hp1 c π i y)
        ≤ ∑ u ∈ U, (bscRatio p * (n : ℝ)) *
            (∑ w ∈ noTieBranchFiber p hp0.le hp1 c π i j k u,
              jointProb p hp0.le hp1 c π i w) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          exact tieBranchFiber_mass_le_bscRatio_mul_n_mul_noTieBranchFiber_mass
            hp0 hp_half c π hij hk (hU_sub hu)
    _ = (bscRatio p * (n : ℝ)) *
          (∑ u ∈ U, ∑ w ∈ noTieBranchFiber p hp0.le hp1 c π i j k u,
            jointProb p hp0.le hp1 c π i w) := by
          rw [← Finset.mul_sum]
    _ ≤ (bscRatio p * (n : ℝ)) *
          (∑ w ∈ noTieBranchStage p hp0.le hp1 c π i j k,
            jointProb p hp0.le hp1 c π i w) :=
          mul_le_mul_of_nonneg_left h_notie_sum hqn_nonneg

/-- Aggregation over Proposition 3's stage cells (`\eqref{Tk}`):
the joint probability mass of `tieBranch ... i j` is at most `bscRatio p * n` times
that of `noTieBranch ... i j`. -/
theorem tieBranch_mass_le_bscRatio_mul_n_mul_noTieBranch_mass {n M : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M))
    {i j : Fin M} (hij : i ≠ j) :
    (∑ y ∈ tieBranch p hp0.le (by linarith) c π i j,
        jointProb p hp0.le (by linarith) c π i y) ≤
      (bscRatio p * (n : ℝ)) *
        (∑ w ∈ noTieBranch p hp0.le (by linarith) c π i j,
          jointProb p hp0.le (by linarith) c π i w) := by
  have hp1 : p ≤ 1 := by linarith
  have hq_pos : 0 < bscRatio p := lt_trans zero_lt_one (one_lt_bscRatio hp0 hp_half)
  have hqn_nonneg : 0 ≤ bscRatio p * (n : ℝ) := by positivity
  have h_tie_sum : (∑ y ∈ tieBranch p hp0.le hp1 c π i j,
        jointProb p hp0.le hp1 c π i y) =
      ∑ k ∈ Finset.range (diffCoords c i j).card,
        ∑ y ∈ tieBranchStage p hp0.le hp1 c π i j k,
          jointProb p hp0.le hp1 c π i y := by
    rw [← biUnion_tieBranchStage_eq p hp0.le hp1 c π hij, Finset.sum_biUnion]
    intro k₁ hk₁ k₂ hk₂ hkne
    exact tieBranchStage_pairwiseDisjoint p hp0.le hp1 c π hij
      (Set.mem_Iio.mpr (Finset.mem_range.mp hk₁))
      (Set.mem_Iio.mpr (Finset.mem_range.mp hk₂)) hkne
  have h_notie_sum : (∑ k ∈ Finset.range (diffCoords c i j).card,
        ∑ w ∈ noTieBranchStage p hp0.le hp1 c π i j k,
          jointProb p hp0.le hp1 c π i w) ≤
      ∑ w ∈ noTieBranch p hp0.le hp1 c π i j,
        jointProb p hp0.le hp1 c π i w := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun w _ _ ↦ jointProb_nonneg p hp0.le hp1 c π i w)
      intro w hw
      obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp hw
      exact (mem_noTieBranchStage_iff.mp hwk).1
    · intro k₁ hk₁ k₂ hk₂ hkne
      exact noTieBranchStage_pairwiseDisjoint p hp0.le hp1 c π hij
        (Set.mem_Iio.mpr (Finset.mem_range.mp hk₁))
        (Set.mem_Iio.mpr (Finset.mem_range.mp hk₂)) hkne
  rw [h_tie_sum]
  calc
    (∑ k ∈ Finset.range (diffCoords c i j).card,
        ∑ y ∈ tieBranchStage p hp0.le hp1 c π i j k,
          jointProb p hp0.le hp1 c π i y)
        ≤ ∑ k ∈ Finset.range (diffCoords c i j).card,
            (bscRatio p * (n : ℝ)) *
              (∑ w ∈ noTieBranchStage p hp0.le hp1 c π i j k,
                jointProb p hp0.le hp1 c π i w) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact tieBranchStage_mass_le_bscRatio_mul_n_mul_noTieBranchStage_mass
            hp0 hp_half c π hij (Finset.mem_range.mp hk)
    _ = (bscRatio p * (n : ℝ)) *
          (∑ k ∈ Finset.range (diffCoords c i j).card,
            ∑ w ∈ noTieBranchStage p hp0.le hp1 c π i j k,
              jointProb p hp0.le hp1 c π i w) := by
          rw [← Finset.mul_sum]
    _ ≤ (bscRatio p * (n : ℝ)) *
          (∑ w ∈ noTieBranch p hp0.le hp1 c π i j,
            jointProb p hp0.le hp1 c π i w) :=
          mul_le_mul_of_nonneg_left h_notie_sum hqn_nonneg

/-- Aggregation over branches `j ≠ i`:
`∑ j ∈ Finset.univ.erase i, ∑ y ∈ tieBranch ... i j, jointProb ... i y ≤
  (bscRatio p * n) * ∑ w ∈ noTieErrSet ... i, jointProb ... i w`. -/
theorem sum_tieBranch_le_bscRatio_mul_n_mul_noTieErrSet {n M : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) (c : Fin M → (Fin n → Bool)) (π : PMF (Fin M))
    (i : Fin M) :
    (∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ tieBranch p hp0.le (by linarith) c π i j,
          jointProb p hp0.le (by linarith) c π i y) ≤
      (bscRatio p * (n : ℝ)) *
        (∑ w ∈ noTieErrSet p hp0.le (by linarith) c π i,
          jointProb p hp0.le (by linarith) c π i w) := by
  have hp_lt1 : p < 1 := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hq_pos : 0 < bscRatio p := lt_trans zero_lt_one (one_lt_bscRatio hp0 hp_half)
  have hqn_nonneg : 0 ≤ bscRatio p * (n : ℝ) := by positivity
  have h_notie_sum : (∑ j ∈ Finset.univ.erase i,
        ∑ w ∈ noTieBranch p hp0.le hp1 c π i j,
          jointProb p hp0.le hp1 c π i w) ≤
      ∑ w ∈ noTieErrSet p hp0.le hp1 c π i,
        jointProb p hp0.le hp1 c π i w := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun w _ _ ↦ jointProb_nonneg p hp0.le hp1 c π i w)
      intro w hw
      obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hw
      exact noTieBranch_subset_noTieErrSet p hp0.le hp1 c π i j hwj
    · intro j₁ _ j₂ _ hjne
      exact noTieBranch_pairwiseDisjoint hp0 hp_lt1 c π i
        (Set.mem_univ j₁) (Set.mem_univ j₂) hjne
  calc
    (∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ tieBranch p hp0.le hp1 c π i j,
          jointProb p hp0.le hp1 c π i y)
        ≤ ∑ j ∈ Finset.univ.erase i,
            (bscRatio p * (n : ℝ)) *
              (∑ w ∈ noTieBranch p hp0.le hp1 c π i j,
                jointProb p hp0.le hp1 c π i w) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact tieBranch_mass_le_bscRatio_mul_n_mul_noTieBranch_mass
            hp0 hp_half c π (Finset.ne_of_mem_erase hj).symm
    _ = (bscRatio p * (n : ℝ)) *
          (∑ j ∈ Finset.univ.erase i,
            ∑ w ∈ noTieBranch p hp0.le hp1 c π i j,
              jointProb p hp0.le hp1 c π i w) := by
          rw [← Finset.mul_sum]
    _ ≤ (bscRatio p * (n : ℝ)) *
          (∑ w ∈ noTieErrSet p hp0.le hp1 c π i,
            jointProb p hp0.le hp1 c π i w) :=
          mul_le_mul_of_nonneg_left h_notie_sum hqn_nonneg

/-- Linear upper bound $\delta_n \le 2 q n \, b_n$ (`\eqref{Last}`):
for any injective codebook `c : Fin M → (Fin n → Bool)` and arbitrary prior `π : PMF (Fin M)`
over the BSC with crossover probability `0 < p < 1/2`, the MAP tie probability `tieProb` is at
most `2 * bscRatio p * n * noTieErrProb`. -/
theorem tieProb_le_two_mul_bscRatio_mul_n_mul_noTieErrProb {n M : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) {c : Fin M → (Fin n → Bool)}
    (hc : Function.Injective c) (π : PMF (Fin M)) :
    tieProb p hp0.le (by linarith) c π ≤
      2 * bscRatio p * (n : ℝ) * noTieErrProb p hp0.le (by linarith) c π := by
  have hp1 : p ≤ 1 := by linarith
  have h1 := tieProb_le_two_mul_sum_tieBranch hp0.le hp1 hc π
  have h2 : (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ tieBranch p hp0.le hp1 c π i j, jointProb p hp0.le hp1 c π i y) ≤
      (bscRatio p * (n : ℝ)) * noTieErrProb p hp0.le hp1 c π := by
    rw [noTieErrProb_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact sum_tieBranch_le_bscRatio_mul_n_mul_noTieErrSet hp0 hp_half c π i
  linarith

end Assembly

/-! ### Main Theorem (`Theorem` `\ref{theorem}`, `\eqref{eq:bnan}`) -/

section MainTheorem

/-- **Main Theorem (`Theorem` `\ref{theorem}`, `\eqref{eq:bnan}`)**:
For any blocklength `n`, crossover probability `0 < p < 1/2`, injective codebook
`c : Fin M → (Fin n → Bool)`, and arbitrary prior distribution `π : PMF (Fin M)` sent over
the memoryless BSC, the minimum MAP decoding error probability `a_n = minMapErrProb` satisfies
$$b_n \le a_n \le (1 + 2 q n) \, b_n, \qquad q = \frac{1 - p}{p}.$$ -/
theorem minMapErrProb_bounds {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    {c : Fin M → (Fin n → Bool)} (hc : Function.Injective c) (π : PMF (Fin M)) :
    noTieErrProb p hp0.le (by linarith) c π ≤
      minMapErrProb p hp0.le (by linarith) c π ∧
    minMapErrProb p hp0.le (by linarith) c π ≤
      (1 + 2 * bscRatio p * (n : ℝ)) * noTieErrProb p hp0.le (by linarith) c π := by
  have hp1 : p ≤ 1 := by linarith
  refine ⟨noTieErrProb_le_minMapErrProb p hp0.le hp1 c π, ?_⟩
  have h_sand := minMapErrProb_le_noTieErrProb_add_tieProb p hp0.le hp1 c π
  have h_tie := tieProb_le_two_mul_bscRatio_mul_n_mul_noTieErrProb hp0 hp_half hc π
  linarith

/-- **Uniform-prior specialization (`Theorem` `\ref{us-thm}`, Section 3.2)**:
under a uniform input prior `PMF.uniformFintype (Fin M)` over an injective codebook
`c : Fin M → (Fin n → Bool)`, all unflippable tie branches $\mathscr{T}_{j|i}$ vanish, so the
factor `2` in `tieProb_le_two_mul_bscRatio_mul_n_mul_noTieErrProb` sharpens to `1`:
$\delta_n \le q n \, b_n$. -/
theorem tieProb_uniform_le_bscRatio_mul_n_mul_noTieErrProb {n M : ℕ} [Nonempty (Fin M)]
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) {c : Fin M → (Fin n → Bool)}
    (hc : Function.Injective c) :
    tieProb p hp0.le (by linarith) c (PMF.uniformFintype (Fin M)) ≤
      bscRatio p * (n : ℝ) *
        noTieErrProb p hp0.le (by linarith) c (PMF.uniformFintype (Fin M)) := by
  have hp1 : p ≤ 1 := by linarith
  have h_tie_eq : tieProb p hp0.le hp1 c (PMF.uniformFintype (Fin M)) =
      ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ tieBranch p hp0.le hp1 c (PMF.uniformFintype (Fin M)) i j,
          jointProb p hp0.le hp1 c (PMF.uniformFintype (Fin M)) i y := by
    rw [tieProb_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← biUnion_tieBranch_union_unflippableTieBranch_eq p hp0.le hp1 c
      (PMF.uniformFintype (Fin M)) i, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [unflippableTieBranch_uniform_eq_empty hp0 hp_half hc i j, Finset.union_empty]
    · intro j₁ _ j₂ _ hjne
      simp only [Function.onFun,
        unflippableTieBranch_uniform_eq_empty hp0 hp_half hc i, Finset.union_empty]
      exact tieBranch_pairwiseDisjoint p hp0.le hp1 c (PMF.uniformFintype (Fin M)) i
        (Set.mem_univ j₁) (Set.mem_univ j₂) hjne
  have h2 : (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        ∑ y ∈ tieBranch p hp0.le hp1 c (PMF.uniformFintype (Fin M)) i j,
          jointProb p hp0.le hp1 c (PMF.uniformFintype (Fin M)) i y) ≤
      (bscRatio p * (n : ℝ)) *
        noTieErrProb p hp0.le hp1 c (PMF.uniformFintype (Fin M)) := by
    rw [noTieErrProb_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact sum_tieBranch_le_bscRatio_mul_n_mul_noTieErrSet hp0 hp_half c
      (PMF.uniformFintype (Fin M)) i
  linarith

/-- **Uniform-prior specialization (`Theorem` `\ref{us-thm}`, `\eqref{us-eq:bnan}`)**:
under a uniform input prior over an injective codebook,
$b_n \le a_n \le (1 + q n) \, b_n$. -/
theorem minMapErrProb_uniform_bounds {n M : ℕ} [Nonempty (Fin M)]
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) {c : Fin M → (Fin n → Bool)}
    (hc : Function.Injective c) :
    noTieErrProb p hp0.le (by linarith) c (PMF.uniformFintype (Fin M)) ≤
      minMapErrProb p hp0.le (by linarith) c (PMF.uniformFintype (Fin M)) ∧
    minMapErrProb p hp0.le (by linarith) c (PMF.uniformFintype (Fin M)) ≤
      (1 + bscRatio p * (n : ℝ)) *
        noTieErrProb p hp0.le (by linarith) c (PMF.uniformFintype (Fin M)) := by
  have hp1 : p ≤ 1 := by linarith
  refine ⟨noTieErrProb_le_minMapErrProb p hp0.le hp1 c _, ?_⟩
  have h_sand := minMapErrProb_le_noTieErrProb_add_tieProb p hp0.le hp1 c
    (PMF.uniformFintype (Fin M))
  have h_tie := tieProb_uniform_le_bscRatio_mul_n_mul_noTieErrProb hp0 hp_half hc
  linarith

/-- Codebook-subset enumeration `Fin C.card → (Fin n → Bool)` for `C : Finset (Fin n → Bool)`. -/
noncomputable def codebookEnum {n : ℕ} (C : Finset (Fin n → Bool)) :
    Fin C.card → (Fin n → Bool) :=
  fun i ↦ (C.equivFin.symm i).1

/-- `codebookEnum C` is injective. -/
theorem codebookEnum_injective {n : ℕ} (C : Finset (Fin n → Bool)) :
    Function.Injective (codebookEnum C) := by
  intro i j hij
  exact C.equivFin.symm.injective (Subtype.ext hij)

/-- Prior distribution on `Fin C.card` induced by `pX : PMF (Fin n → Bool)` supported on `C`. -/
noncomputable def codebookPrior {n : ℕ} (C : Finset (Fin n → Bool))
    (pX : PMF (Fin n → Bool)) (hpX : ∀ x ∉ C, pX x = 0) : PMF (Fin C.card) :=
  PMF.ofFinset (fun i : Fin C.card ↦ pX (codebookEnum C i)) Finset.univ
    (by
      have hsum_C : ∑ x ∈ C, pX x = 1 := by
        rw [← pX.tsum_coe]
        exact (tsum_eq_sum fun x hx ↦ hpX x hx).symm
      rw [← hsum_C]
      refine Finset.sum_bij (fun (i : Fin C.card) _ ↦ codebookEnum C i)
        (fun i _ ↦ (C.equivFin.symm i).2)
        (fun i _ j _ hij ↦ codebookEnum_injective C hij)
        (fun x hx ↦ ⟨C.equivFin ⟨x, hx⟩, Finset.mem_univ _, by simp [codebookEnum]⟩)
        (fun _ _ ↦ rfl))
    (fun i hi ↦ absurd (Finset.mem_univ i) hi)

/-- **Main Theorem (`Theorem` `\ref{theorem}`, `\eqref{eq:bnan}`, `Finset`-support form)**:
For any binary code `C : Finset (Fin n → Bool)` and input distribution `pX : PMF (Fin n → Bool)`
supported on `C` (`∀ x ∉ C, pX x = 0`), sent over the BSC with crossover probability `0 < p < 1/2`,
$$b_n \le a_n \le (1 + 2 q n) \, b_n.$$ -/
theorem codebook_minMapErrProb_bounds {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (C : Finset (Fin n → Bool)) (pX : PMF (Fin n → Bool)) (hpX : ∀ x ∉ C, pX x = 0) :
    noTieErrProb p hp0.le (by linarith) (codebookEnum C) (codebookPrior C pX hpX) ≤
      minMapErrProb p hp0.le (by linarith) (codebookEnum C) (codebookPrior C pX hpX) ∧
    minMapErrProb p hp0.le (by linarith) (codebookEnum C) (codebookPrior C pX hpX) ≤
      (1 + 2 * bscRatio p * (n : ℝ)) *
        noTieErrProb p hp0.le (by linarith) (codebookEnum C) (codebookPrior C pX hpX) :=
  minMapErrProb_bounds hp0 hp_half (codebookEnum_injective C) (codebookPrior C pX hpX)

end MainTheorem

/-! ### Error exponent invariance (`Remark` `\ref{Remark1}`) -/

section ErrorExponentRemark

/-- Non-asymptotic error exponent sandwich (`Remark` `\ref{Remark1}`):
$E_n((1 + 2 q n) b_n) \le E_n(a_n) \le E_n(b_n)$. -/
theorem errExponent_minMapErrProb_bounds {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    {c : Fin M → (Fin n → Bool)} (hc : Function.Injective c) (π : PMF (Fin M)) :
    errExponent n
        ((1 + 2 * bscRatio p * (n : ℝ)) * noTieErrProb p hp0.le (by linarith) c π) ≤
      errExponent n (minMapErrProb p hp0.le (by linarith) c π) ∧
    errExponent n (minMapErrProb p hp0.le (by linarith) c π) ≤
      errExponent n (noTieErrProb p hp0.le (by linarith) c π) := by
  obtain ⟨hlow, hup⟩ := minMapErrProb_bounds hp0 hp_half hc π
  exact ⟨errExponent_antitone n hup, errExponent_antitone n hlow⟩

/-- Explicit finite-blocklength error exponent slack (`Remark` `\ref{Remark1}`):
when `0 < noTieErrProb`,
$$E_n(b_n) - \frac{\log_2(1 + 2 q n)}{n} \le E_n(a_n) \le E_n(b_n).$$ -/
theorem errExponent_minMapErrProb_ge_sub_logb {n M : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) {c : Fin M → (Fin n → Bool)} (hc : Function.Injective c)
    (π : PMF (Fin M)) (hb_pos : 0 < noTieErrProb p hp0.le (by linarith) c π) :
    (((-Real.logb 2 (noTieErrProb p hp0.le (by linarith) c π) -
          Real.logb 2 (1 + 2 * bscRatio p * (n : ℝ))) / (n : ℝ) : ℝ) : WithTop ℝ) ≤
      errExponent n (minMapErrProb p hp0.le (by linarith) c π) := by
  have hp_lt1 : p < 1 := by linarith
  have hq_pos : 0 < bscRatio p := bscRatio_pos hp0 hp_lt1
  have hfac_pos : 0 < 1 + 2 * bscRatio p * (n : ℝ) := by positivity
  have hprod_pos : 0 < (1 + 2 * bscRatio p * (n : ℝ)) *
      noTieErrProb p hp0.le (by linarith) c π :=
    mul_pos hfac_pos hb_pos
  have h_le := (errExponent_minMapErrProb_bounds hp0 hp_half hc π).1
  rw [errExponent_of_pos n hprod_pos] at h_le
  have hlog_mul : Real.logb 2
      ((1 + 2 * bscRatio p * (n : ℝ)) * noTieErrProb p hp0.le (by linarith) c π) =
      Real.logb 2 (1 + 2 * bscRatio p * (n : ℝ)) +
        Real.logb 2 (noTieErrProb p hp0.le (by linarith) c π) :=
    Real.logb_mul (ne_of_gt hfac_pos) (ne_of_gt hb_pos)
  have heq : ((-Real.logb 2 (noTieErrProb p hp0.le (by linarith) c π) -
        Real.logb 2 (1 + 2 * bscRatio p * (n : ℝ))) / (n : ℝ)) =
      (-Real.logb 2 ((1 + 2 * bscRatio p * (n : ℝ)) *
        noTieErrProb p hp0.le (by linarith) c π) / (n : ℝ)) := by
    rw [hlog_mul]
    ring
  rw [heq]
  exact h_le

/-- Sub-exponentiality of the linear tie factor (`Remark` `\ref{Remark1}`):
for any fixed `q > 0`, `Real.logb 2 (1 + 2 * q * (n : ℝ)) / (n : ℝ) → 0` as `n → ∞`. -/
theorem tendsto_logb_one_add_two_mul_div_atTop {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (1 + 2 * q * (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have h_log_tendsto : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h_scale : Filter.Tendsto (fun n : ℕ ↦ 1 + 2 * q * (n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_add_const_left Filter.atTop 1 ?_
    exact Filter.Tendsto.const_mul_atTop (mul_pos zero_lt_two hq) tendsto_natCast_atTop_atTop
  have h_comp : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (1 + 2 * q * (n : ℝ)) / (1 + 2 * q * (n : ℝ)))
      Filter.atTop (nhds 0) :=
    h_log_tendsto.comp h_scale
  have h_mul_const : Filter.Tendsto
      (fun n : ℕ ↦ ((1 + 2 * q) / Real.log 2) *
        (Real.log (1 + 2 * q * (n : ℝ)) / (1 + 2 * q * (n : ℝ))))
      Filter.atTop (nhds (((1 + 2 * q) / Real.log 2) * 0)) :=
    h_comp.const_mul ((1 + 2 * q) / Real.log 2)
  rw [mul_zero] at h_mul_const
  refine Filter.Tendsto.squeeze' (g := fun _ ↦ (0 : ℝ))
    (h := fun n : ℕ ↦ ((1 + 2 * q) / Real.log 2) *
      (Real.log (1 + 2 * q * (n : ℝ)) / (1 + 2 * q * (n : ℝ))))
    tendsto_const_nhds h_mul_const ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1_le : (1 : ℝ) ≤ 1 + 2 * q * (n : ℝ) := by
      linarith [mul_pos (mul_pos zero_lt_two hq) hn_pos]
    have hlog_nonneg : 0 ≤ Real.logb 2 (1 + 2 * q * (n : ℝ)) :=
      Real.logb_nonneg one_lt_two h1_le
    exact div_nonneg hlog_nonneg hn_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hden_pos : 0 < 1 + 2 * q * (n : ℝ) := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_nonneg : 0 ≤ Real.log (1 + 2 * q * (n : ℝ)) :=
      Real.log_nonneg (by linarith [show 0 ≤ 2 * q * (n : ℝ) by positivity])
    rw [Real.logb]
    have h_ratio : 1 + 2 * q * (n : ℝ) ≤ (1 + 2 * q) * (n : ℝ) := by nlinarith
    have h_div_le : Real.log (1 + 2 * q * (n : ℝ)) / ((1 + 2 * q) * (n : ℝ)) ≤
        Real.log (1 + 2 * q * (n : ℝ)) / (1 + 2 * q * (n : ℝ)) :=
      div_le_div_of_nonneg_left hlog_nonneg hden_pos h_ratio
    have h_eq : ((1 + 2 * q) / Real.log 2) *
        (Real.log (1 + 2 * q * (n : ℝ)) / ((1 + 2 * q) * (n : ℝ))) =
        Real.log (1 + 2 * q * (n : ℝ)) / Real.log 2 / (n : ℝ) := by
      have h12q_ne : 1 + 2 * q ≠ 0 := by positivity
      field_simp [h12q_ne, ne_of_gt hlog2_pos, ne_of_gt hn_pos]
    calc
      Real.log (1 + 2 * q * (n : ℝ)) / Real.log 2 / (n : ℝ)
          = ((1 + 2 * q) / Real.log 2) *
              (Real.log (1 + 2 * q * (n : ℝ)) / ((1 + 2 * q) * (n : ℝ))) := h_eq.symm
      _ ≤ ((1 + 2 * q) / Real.log 2) *
            (Real.log (1 + 2 * q * (n : ℝ)) / (1 + 2 * q * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h_div_le (by positivity)

/-- **Asymptotic error-exponent equality (`Remark` `\ref{Remark1}`)**:
for any sequence of injective block codes `{c n}` and arbitrary input priors `{π n}` over the
BSC with crossover probability `0 < p < 1/2` and eventually positive `noTieErrProb`, the
error exponents $-\frac{1}{n}\log_2 a_n$ and $-\frac{1}{n}\log_2 b_n$ have the exact same
asymptotic limit `r : ℝ` as `n → ∞`. -/
theorem tendsto_neg_logb_div_minMapErrProb_iff {M : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) (c : ∀ n, Fin (M n) → (Fin n → Bool))
    (hc : ∀ n, Function.Injective (c n)) (π : ∀ n, PMF (Fin (M n)))
    (hb_pos : ∀ᶠ n in Filter.atTop,
      0 < noTieErrProb p hp0.le (by linarith) (c n) (π n)) (r : ℝ) :
    Filter.Tendsto
        (fun n ↦ -Real.logb 2 (minMapErrProb p hp0.le (by linarith) (c n) (π n)) / (n : ℝ))
        Filter.atTop (nhds r) ↔
      Filter.Tendsto
        (fun n ↦ -Real.logb 2 (noTieErrProb p hp0.le (by linarith) (c n) (π n)) / (n : ℝ))
        Filter.atTop (nhds r) := by
  have hp_lt1 : p < 1 := by linarith
  have hq_pos : 0 < bscRatio p := bscRatio_pos hp0 hp_lt1
  have hg_tendsto := tendsto_logb_one_add_two_mul_div_atTop hq_pos
  let a : ℕ → ℝ := fun n ↦ minMapErrProb p hp0.le (by linarith) (c n) (π n)
  let b : ℕ → ℝ := fun n ↦ noTieErrProb p hp0.le (by linarith) (c n) (π n)
  have ha_pos : ∀ᶠ n in Filter.atTop, 0 < a n := by
    filter_upwards [hb_pos] with n hbn
    exact lt_of_lt_of_le hbn (minMapErrProb_bounds hp0 hp_half (hc n) (π n)).1
  refine ⟨fun ha_lim ↦ ?_, fun hb_lim ↦ ?_⟩
  · refine Filter.Tendsto.squeeze' (g := fun n : ℕ ↦ -Real.logb 2 (a n) / (n : ℝ))
      (h := fun n : ℕ ↦ -Real.logb 2 (a n) / (n : ℝ) +
        Real.logb 2 (1 + 2 * bscRatio p * (n : ℝ)) / (n : ℝ))
      ha_lim (by simpa using ha_lim.add hg_tendsto) ?_ ?_
    · filter_upwards [hb_pos, ha_pos, Filter.eventually_ge_atTop 1] with n hbn han hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle : b n ≤ a n := (minMapErrProb_bounds hp0 hp_half (hc n) (π n)).1
      exact div_le_div_of_nonneg_right
        (neg_le_neg (Real.logb_le_logb_of_le one_lt_two hbn hle)) hn_pos.le
    · filter_upwards [hb_pos, ha_pos, Filter.eventually_ge_atTop 1] with n hbn han hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hfac_pos : 0 < 1 + 2 * bscRatio p * (n : ℝ) := by positivity
      have hup : a n ≤ (1 + 2 * bscRatio p * (n : ℝ)) * b n :=
        (minMapErrProb_bounds hp0 hp_half (hc n) (π n)).2
      have hlog : Real.logb 2 (a n) ≤
          Real.logb 2 (1 + 2 * bscRatio p * (n : ℝ)) + Real.logb 2 (b n) := by
        rw [← Real.logb_mul hfac_pos.ne' hbn.ne']
        exact Real.logb_le_logb_of_le one_lt_two han hup
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  · refine Filter.Tendsto.squeeze'
      (g := fun n : ℕ ↦ -Real.logb 2 (b n) / (n : ℝ) -
        Real.logb 2 (1 + 2 * bscRatio p * (n : ℝ)) / (n : ℝ))
      (h := fun n : ℕ ↦ -Real.logb 2 (b n) / (n : ℝ))
      (by simpa using hb_lim.sub hg_tendsto) hb_lim ?_ ?_
    · filter_upwards [hb_pos, ha_pos, Filter.eventually_ge_atTop 1] with n hbn han hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hfac_pos : 0 < 1 + 2 * bscRatio p * (n : ℝ) := by positivity
      have hup : a n ≤ (1 + 2 * bscRatio p * (n : ℝ)) * b n :=
        (minMapErrProb_bounds hp0 hp_half (hc n) (π n)).2
      have hlog : Real.logb 2 (a n) ≤
          Real.logb 2 (1 + 2 * bscRatio p * (n : ℝ)) + Real.logb 2 (b n) := by
        rw [← Real.logb_mul hfac_pos.ne' hbn.ne']
        exact Real.logb_le_logb_of_le one_lt_two han hup
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    · filter_upwards [hb_pos, ha_pos, Filter.eventually_ge_atTop 1] with n hbn han hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle : b n ≤ a n := (minMapErrProb_bounds hp0 hp_half (hc n) (π n)).1
      exact div_le_div_of_nonneg_right
        (neg_le_neg (Real.logb_le_logb_of_le one_lt_two hbn hle)) hn_pos.le

end ErrorExponentRemark

/-! ### Example 1 and Appendix A non-uniform witness (`M = n = 4`) -/

section Example1Witness

/-- The four-codeword binary code $\mathcal{C}_4 = \{0000, 0101, 0110, 0111\}$ of length `n = 4`
from Example 1 and Appendix A (`\eqref{AA}`). -/
def exampleCode4 : Fin 4 → (Fin 4 → Bool)
  | 0 => ![false, false, false, false]
  | 1 => ![false, true, false, true]
  | 2 => ![false, true, true, false]
  | 3 => ![false, true, true, true]

/-- `exampleCode4` has `4` distinct codewords. -/
theorem exampleCode4_injective : Function.Injective exampleCode4 := by
  decide

/-- The non-uniform prior distribution on $\mathcal{C}_4$ from Example 1 / Appendix A
(`\eqref{AA}`): $P_{X^4}(\mathbf{c}_1) = \frac{q^2}{Z}$,
$P_{X^4}(\mathbf{c}_2) = P_{X^4}(\mathbf{c}_3) = \frac{1}{Z}$, and
$P_{X^4}(\mathbf{c}_4) = \frac{q^{-2}}{Z}$ where $Z = 2 + q^2 + q^{-2}$. -/
noncomputable def examplePrior4 {p : ℝ} (hp0 : 0 < p) (hp_lt1 : p < 1) : PMF (Fin 4) :=
  let q := bscRatio p
  let Z := 2 + q ^ 2 + q ^ (-2 : ℤ)
  let w : Fin 4 → ENNReal
    | 0 => ENNReal.ofReal (q ^ 2 / Z)
    | 1 => ENNReal.ofReal (1 / Z)
    | 2 => ENNReal.ofReal (1 / Z)
    | 3 => ENNReal.ofReal (q ^ (-2 : ℤ) / Z)
  PMF.ofFintype w (by
    have hq_pos : 0 < q := bscRatio_pos hp0 hp_lt1
    have hZ_pos : 0 < Z := by
      dsimp only [Z]
      positivity
    rw [Fin.sum_univ_four]
    dsimp only [w]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum1 : q ^ 2 / Z + 1 / Z + 1 / Z + q ^ (-2 : ℤ) / Z = 1 := by
      have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
      calc
        q ^ 2 / Z + 1 / Z + 1 / Z + q ^ (-2 : ℤ) / Z
            = (2 + q ^ 2 + q ^ (-2 : ℤ)) / Z := by ring
        _ = Z / Z := rfl
        _ = 1 := div_self hZ_ne
    rw [hsum1, ENNReal.ofReal_one])

private lemma examplePrior4_toReal_eq {p : ℝ} (hp0 : 0 < p) (hp_lt1 : p < 1) (i : Fin 4) :
    ((examplePrior4 hp0 hp_lt1) i).toReal =
      (match i with
       | 0 => bscRatio p ^ 2
       | 1 => 1
       | 2 => 1
       | 3 => bscRatio p ^ (-2 : ℤ)) /
        (2 + bscRatio p ^ 2 + bscRatio p ^ (-2 : ℤ)) := by
  have hq_pos : 0 < bscRatio p := bscRatio_pos hp0 hp_lt1
  have hZ_pos : 0 < 2 + bscRatio p ^ 2 + bscRatio p ^ (-2 : ℤ) := by positivity
  fin_cases i <;>
    · simp only [examplePrior4, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (by positivity)

private lemma example4_jointProb_eq {p : ℝ} (hp0 : 0 < p) (hp_lt1 : p < 1)
    (i : Fin 4) (y : Fin 4 → Bool) :
    jointProb p hp0.le hp_lt1.le exampleCode4 (examplePrior4 hp0 hp_lt1) i y =
      ((match i with
        | 0 => bscRatio p ^ 2
        | 1 => 1
        | 2 => 1
        | 3 => bscRatio p ^ (-2 : ℤ)) /
          (2 + bscRatio p ^ 2 + bscRatio p ^ (-2 : ℤ))) *
        p ^ 4 * bscRatio p ^ (4 - hammingDist (exampleCode4 i) y) := by
  rw [jointProb_eq_pow_mul_bscRatio_pow hp0 hp_lt1, examplePrior4_toReal_eq hp0 hp_lt1 i]

private lemma example4_jointProb_eval {p : ℝ} (hp0 : 0 < p) (hp_lt1 : p < 1)
    (i : Fin 4) (y : Fin 4 → Bool) (d : ℕ) (hd : hammingDist (exampleCode4 i) y = d) :
    jointProb p hp0.le hp_lt1.le exampleCode4 (examplePrior4 hp0 hp_lt1) i y =
      ((match (generalizing := false) i with
        | 0 => bscRatio p ^ 2
        | 1 => 1
        | 2 => 1
        | 3 => bscRatio p ^ (-2 : ℤ)) /
          (2 + bscRatio p ^ 2 + bscRatio p ^ (-2 : ℤ))) *
        p ^ 4 * bscRatio p ^ (4 - d) := by
  rw [example4_jointProb_eq hp0 hp_lt1 i y, hd]

private lemma example4_y0101_mem_tieSet_zero {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    (![false, true, false, true] : Fin 4 → Bool) ∈
      tieSet p hp0.le (by linarith) exampleCode4 (examplePrior4 hp0 (by linarith)) 0 := by
  have hp_lt1 : p < 1 := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hq_pos : 0 < bscRatio p := bscRatio_pos hp0 hp_lt1
  have hq_gt1 : 1 < bscRatio p := one_lt_bscRatio hp0 hp_half
  set q := bscRatio p
  set Z := 2 + q ^ 2 + q ^ (-2 : ℤ)
  have hZ_pos : 0 < Z := by positivity
  let y : Fin 4 → Bool := ![false, true, false, true]
  have hp0_val : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y =
      (q ^ 2 / Z) * p ^ 4 * q ^ 2 := by
    rw [example4_jointProb_eq hp0 hp_lt1 0 y]
    have hd : hammingDist (exampleCode4 0) y = 2 := by decide
    rw [hd]
  have hp1_val : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 1 y =
      (1 / Z) * p ^ 4 * q ^ 4 := by
    rw [example4_jointProb_eq hp0 hp_lt1 1 y]
    have hd : hammingDist (exampleCode4 1) y = 0 := by decide
    rw [hd]
  have hp2_val : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 2 y =
      (1 / Z) * p ^ 4 * q ^ 2 := by
    rw [example4_jointProb_eq hp0 hp_lt1 2 y]
    have hd : hammingDist (exampleCode4 2) y = 2 := by decide
    rw [hd]
  have hp3_val : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 3 y =
      (q ^ (-2 : ℤ) / Z) * p ^ 4 * q ^ 3 := by
    rw [example4_jointProb_eq hp0 hp_lt1 3 y]
    have hd : hammingDist (exampleCode4 3) y = 1 := by decide
    rw [hd]
  have heq01 : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y =
      jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 1 y := by
    rw [hp0_val, hp1_val]
    ring
  refine mem_tieSet_iff.mpr ⟨⟨1, by decide, heq01⟩, fun h hh0 ↦ ?_⟩
  fin_cases h <;> dsimp only
  · exact absurd rfl hh0
  · exact le_of_eq heq01.symm
  · change jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 2 y ≤
      jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y
    rw [hp2_val, hp0_val]
    have hcoef : 0 < (p ^ 4 / Z) * q ^ 2 := by positivity
    have h1_le_q2 : 1 ≤ q ^ 2 := by nlinarith
    calc
      1 / Z * p ^ 4 * q ^ 2 = ((p ^ 4 / Z) * q ^ 2) * 1 := by ring
      _ ≤ ((p ^ 4 / Z) * q ^ 2) * q ^ 2 := mul_le_mul_of_nonneg_left h1_le_q2 hcoef.le
      _ = q ^ 2 / Z * p ^ 4 * q ^ 2 := by ring
  · change jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 3 y ≤
      jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y
    rw [hp3_val, hp0_val]
    have hcoef : 0 < p ^ 4 / Z := by positivity
    have hq_le_q4 : q ≤ q ^ 4 := by
      have hq2_gt1 : 1 < q ^ 2 := by nlinarith
      have hq3_gt1 : 1 < q ^ 3 := by nlinarith
      nlinarith
    have hq_inv2 : q ^ (-2 : ℤ) * q ^ 3 = q := by
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      field_simp [hq_ne]
    calc
      q ^ (-2 : ℤ) / Z * p ^ 4 * q ^ 3
          = (p ^ 4 / Z) * (q ^ (-2 : ℤ) * q ^ 3) := by ring
      _ = (p ^ 4 / Z) * q := by rw [hq_inv2]
      _ ≤ (p ^ 4 / Z) * q ^ 4 := mul_le_mul_of_nonneg_left hq_le_q4 hcoef.le
      _ = q ^ 2 / Z * p ^ 4 * q ^ 2 := by ring

/-- In Example 1 (`M = n = 4`), `0101` induces a tie for $\mathbf{c}_1 = 0000$
(`0101 ∈ tieSet ... 0`), so `0 < tieProb`. -/
theorem example4_mem_tieSet_zero {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    (![false, true, false, true] : Fin 4 → Bool) ∈
      tieSet p hp0.le (by linarith) exampleCode4 (examplePrior4 hp0 (by linarith)) 0 :=
  example4_y0101_mem_tieSet_zero hp0 hp_half

/-- In Example 1 (`M = n = 4`), `0101` belongs to the unflippable tie branch
$\mathscr{T}_{2|1}$ (`unflippableTieBranch ... 0 1`), confirming Remark 3 / Table 3. -/
theorem example4_mem_unflippableTieBranch_zero_one {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    (![false, true, false, true] : Fin 4 → Bool) ∈
      unflippableTieBranch p hp0.le (by linarith) exampleCode4
        (examplePrior4 hp0 (by linarith)) 0 1 := by
  have hp_lt1 : p < 1 := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hq_gt1 : 1 < bscRatio p := one_lt_bscRatio hp0 hp_half
  have hq_pos : 0 < bscRatio p := lt_trans zero_lt_one hq_gt1
  set q := bscRatio p
  set Z := 2 + q ^ 2 + q ^ (-2 : ℤ)
  have hZ_pos : 0 < Z := by positivity
  let y : Fin 4 → Bool := ![false, true, false, true]
  have hy_ts : y ∈ tieSet p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 :=
    example4_y0101_mem_tieSet_zero hp0 hp_half
  have hp0_val : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y =
      (q ^ 2 / Z) * p ^ 4 * q ^ 2 := by
    rw [example4_jointProb_eq hp0 hp_lt1 0 y]
    have hd : hammingDist (exampleCode4 0) y = 2 := by decide
    rw [hd]
  have hp1_val : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 1 y =
      (1 / Z) * p ^ 4 * q ^ 4 := by
    rw [example4_jointProb_eq hp0 hp_lt1 1 y]
    have hd : hammingDist (exampleCode4 1) y = 0 := by decide
    rw [hd]
  have h1_comp : (1 : Fin 4) ∈ competingTieIndices p hp0.le hp1 exampleCode4
      (examplePrior4 hp0 hp_lt1) 0 y := by
    refine mem_competingTieIndices_iff.mpr ⟨by decide, ?_, (mem_tieSet_iff.mp hy_ts).2⟩
    rw [hp0_val, hp1_val]
    ring
  refine mem_unflippableTieBranch_iff.mpr ⟨hy_ts, fun h hh ↦ ?_, h1_comp, fun r hr ↦ ?_⟩
  · have hh_ne0 : h ≠ 0 := (mem_competingTieIndices_iff.mp hh).1
    have hh_eq := (mem_competingTieIndices_iff.mp hh).2.1
    fin_cases h <;> dsimp only at hh_ne0 hh_eq ⊢
    · exact absurd rfl hh_ne0
    · rw [hammingDistOn_eq_card_iff]
      intro t ht
      rw [mem_diffCoords_iff] at ht
      revert t ht
      decide
    · exfalso
      change jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y =
        jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 2 y at hh_eq
      rw [hp0_val, example4_jointProb_eq hp0 hp_lt1 2 y] at hh_eq
      have hd : hammingDist (exampleCode4 2) y = 2 := by decide
      rw [hd] at hh_eq
      have hcoef : (p ^ 4 / Z) * q ^ 2 ≠ 0 := by positivity
      have hmul : ((p ^ 4 / Z) * q ^ 2) * q ^ 2 = ((p ^ 4 / Z) * q ^ 2) * 1 := by
        calc
          ((p ^ 4 / Z) * q ^ 2) * q ^ 2 = q ^ 2 / Z * p ^ 4 * q ^ 2 := by ring
          _ = 1 / Z * p ^ 4 * q ^ 2 := hh_eq
          _ = ((p ^ 4 / Z) * q ^ 2) * 1 := by ring
      have h1 : q ^ 2 = 1 := mul_left_cancel₀ hcoef hmul
      have hq2_gt1 : 1 < q ^ 2 := by nlinarith
      linarith
    · exfalso
      change jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y =
        jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 3 y at hh_eq
      rw [hp0_val, example4_jointProb_eq hp0 hp_lt1 3 y] at hh_eq
      have hd : hammingDist (exampleCode4 3) y = 1 := by decide
      rw [hd] at hh_eq
      have hq_inv2 : q ^ (-2 : ℤ) * q ^ 3 = q := by
        have hq_ne : q ≠ 0 := ne_of_gt hq_pos
        field_simp [hq_ne]
      have hcoef : p ^ 4 / Z ≠ 0 := by positivity
      have hq4_eq_q : q ^ 4 = q := by
        have hmul : (p ^ 4 / Z) * q ^ 4 = (p ^ 4 / Z) * q := by
          calc
            (p ^ 4 / Z) * q ^ 4 = q ^ 2 / Z * p ^ 4 * q ^ 2 := by ring
            _ = q ^ (-2 : ℤ) / Z * p ^ 4 * q ^ 3 := hh_eq
            _ = (p ^ 4 / Z) * (q ^ (-2 : ℤ) * q ^ 3) := by ring
            _ = (p ^ 4 / Z) * q := by rw [hq_inv2]
        exact mul_left_cancel₀ hcoef hmul
      have hq2_gt1 : 1 < q ^ 2 := by nlinarith
      have hq3_gt1 : 1 < q ^ 3 := by nlinarith
      nlinarith
  · have hr_ne0 : r ≠ 0 := (mem_competingTieIndices_iff.mp hr).1
    fin_cases r <;> dsimp only at hr_ne0 ⊢
    · exact absurd rfl hr_ne0
    · exact le_rfl
    · decide
    · decide

/-- Strict positivity of `tieProb`, `noTieErrProb`, and `minMapErrProb` on Example 1 (`M = n = 4`),
establishing joint non-vacuity of the main theorem's hypotheses and bounds. -/
theorem example4_probs_pos {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    0 < tieProb p hp0.le (by linarith) exampleCode4 (examplePrior4 hp0 (by linarith)) ∧
    0 < noTieErrProb p hp0.le (by linarith) exampleCode4 (examplePrior4 hp0 (by linarith)) ∧
    0 < minMapErrProb p hp0.le (by linarith) exampleCode4 (examplePrior4 hp0 (by linarith)) := by
  have hp_lt1 : p < 1 := by linarith
  have hp1 : p ≤ 1 := by linarith
  let y : Fin 4 → Bool := ![false, true, false, true]
  have hy_ts := example4_y0101_mem_tieSet_zero hp0 hp_half
  have hy_pos : 0 < jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y := by
    rw [example4_jointProb_eq hp0 hp_lt1 0 y]
    have hq_pos : 0 < bscRatio p := bscRatio_pos hp0 hp_lt1
    have hZ_pos : 0 < 2 + bscRatio p ^ 2 + bscRatio p ^ (-2 : ℤ) := by positivity
    positivity
  have htie_pos : 0 < tieProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) := by
    rw [tieProb_def]
    have hrow0 : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y ≤
        ∑ z ∈ tieSet p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0,
          jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 z :=
      Finset.single_le_sum (fun z _ ↦ jointProb_nonneg p hp0.le hp1 exampleCode4 _ 0 z) hy_ts
    have houter : (∑ z ∈ tieSet p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0,
          jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 z) ≤
        ∑ i : Fin 4, ∑ z ∈ tieSet p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) i,
          jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) i z :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun z _ ↦
        jointProb_nonneg p hp0.le hp1 exampleCode4 _ i z) (Finset.mem_univ 0)
    linarith
  have hq_pos : 0 < bscRatio p := bscRatio_pos hp0 hp_lt1
  have h_tie_le := tieProb_le_two_mul_bscRatio_mul_n_mul_noTieErrProb hp0 hp_half
    exampleCode4_injective (examplePrior4 hp0 hp_lt1)
  norm_num at h_tie_le
  have hb_pos : 0 < noTieErrProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) := by
    by_contra hnot_pos
    have hb_le0 : noTieErrProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) ≤ 0 :=
      not_lt.mp hnot_pos
    have h_rhs_le0 : 8 * bscRatio p *
        noTieErrProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) ≤ 0 := by
      nlinarith
    linarith
  have ha_pos : 0 < minMapErrProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) :=
    lt_of_lt_of_le hb_pos (noTieErrProb_le_minMapErrProb p hp0.le hp1 exampleCode4 _)
  exact ⟨htie_pos, hb_pos, ha_pos⟩

/-- In Example 1 (`M = n = 4`, `\eqref{19}`), `0111` belongs to the unflippable tie branch
$\mathscr{T}_{2|1}$ (`unflippableTieBranch ... 0 1`), illustrating why single-bit flipping
fails on $\mathscr{T}_{2|1}$. -/
theorem example4_0111_mem_unflippableTieBranch_zero_one {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    :
    (![false, true, true, true] : Fin 4 → Bool) ∈
      unflippableTieBranch p hp0.le (by linarith) exampleCode4
        (examplePrior4 hp0 (by linarith)) 0 1 := by
  have hp1 : p ≤ 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have hq_gt1 : 1 < bscRatio p := one_lt_bscRatio hp0 hp_half
  have hq_pos : 0 < bscRatio p := lt_trans zero_lt_one hq_gt1
  set q := bscRatio p
  set Z := 2 + q ^ 2 + q ^ (-2 : ℤ)
  have hZ_pos : 0 < Z := by positivity
  let y : Fin 4 → Bool := ![false, true, true, true]
  have hp0_val := example4_jointProb_eval hp0 hp_lt1 0 y 3 (by decide)
  have hp1_val := example4_jointProb_eval hp0 hp_lt1 1 y 1 (by decide)
  have hp2_val := example4_jointProb_eval hp0 hp_lt1 2 y 1 (by decide)
  have hp3_val := example4_jointProb_eval hp0 hp_lt1 3 y 0 (by decide)
  dsimp only at hp0_val hp1_val hp2_val hp3_val
  have heq01 : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y =
      jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 1 y := by
    rw [hp0_val, hp1_val]; ring
  have heq02 : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y =
      jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 2 y := by
    rw [hp0_val, hp2_val]; ring
  have hlt30 : jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 3 y <
      jointProb p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 y := by
    rw [hp3_val, hp0_val]
    have hcoef : 0 < p ^ 4 / Z := by positivity
    have hq_inv2 : q ^ (-2 : ℤ) * q ^ 4 = q ^ 2 := by
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos; field_simp [hq_ne]
    have hq2_pos : 0 < q ^ 2 := by positivity
    have hq2_lt_q3 : q ^ 2 < q ^ 3 := by nlinarith
    calc
      q ^ (-2 : ℤ) / Z * p ^ 4 * q ^ (4 - 0)
          = (p ^ 4 / Z) * (q ^ (-2 : ℤ) * q ^ 4) := by ring
      _ = (p ^ 4 / Z) * q ^ 2 := by rw [hq_inv2]
      _ < (p ^ 4 / Z) * q ^ 3 := mul_lt_mul_of_pos_left hq2_lt_q3 hcoef
      _ = q ^ 2 / Z * p ^ 4 * q ^ (4 - 3) := by ring
  have hy_ts : y ∈ tieSet p hp0.le hp1 exampleCode4 (examplePrior4 hp0 hp_lt1) 0 := by
    refine mem_tieSet_iff.mpr ⟨⟨1, by decide, heq01⟩, fun h hh0 ↦ ?_⟩
    fin_cases h <;> dsimp only
    · exact absurd rfl hh0
    · exact le_of_eq heq01.symm
    · exact le_of_eq heq02.symm
    · exact hlt30.le
  refine mem_unflippableTieBranch_iff.mpr ⟨hy_ts, fun h hh ↦ ?_,
    mem_competingTieIndices_iff.mpr ⟨by decide, heq01, (mem_tieSet_iff.mp hy_ts).2⟩,
    fun r hr ↦ ?_⟩
  · have hh_ne0 : h ≠ 0 := (mem_competingTieIndices_iff.mp hh).1
    have hh_eq := (mem_competingTieIndices_iff.mp hh).2.1
    fin_cases h <;> dsimp only at hh_ne0 hh_eq ⊢
    · exact absurd rfl hh_ne0
    · rw [hammingDistOn_eq_card_iff]
      intro t ht
      rw [mem_diffCoords_iff] at ht
      revert t ht
      decide
    · rw [hammingDistOn_eq_card_iff]
      intro t ht
      rw [mem_diffCoords_iff] at ht
      revert t ht
      decide
    · exact absurd hh_eq hlt30.ne'
  · have hr_ne0 : r ≠ 0 := (mem_competingTieIndices_iff.mp hr).1
    fin_cases r <;> dsimp only at hr_ne0 ⊢
    · exact absurd rfl hr_ne0
    · exact le_rfl
    · decide
    · decide

end Example1Witness

end

end Papers.arxiv_2303_08175
