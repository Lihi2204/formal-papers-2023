module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Load Vectors, Hyperbolic Cosine Potentials, and Majorization Sums

This module defines the core load-vector, potential-function, and majorization carriers for
balanced allocation processes in `arXiv:2308.11083`:
1. Raw, normalized, and non-increasingly sorted load vectors (`totalWeight`, `normLoad`,
   `sortedNormLoad`), stable bin-rank permutations (`binRank`), higher-index tie-breaking
   (`chooseLighterHigherIndex`), allocation gap (`allocGap`), and maximum absolute normalized load
   (`maxAbsNormLoad`).
2. Per-bin and aggregate overload, underload, and hyperbolic cosine potentials (`overloadPotBin`,
   `underloadPotBin`, `coshPotBin`, `overloadPot`, `underloadPot`, `coshPot`) and deterministic
   gap and tail-count extraction from potential bounds.
3. Probability vectors (`IsProbVec`), prefix majorization (`PrefixMajorizes`), the majorization
   inner-product inequality (`sum_mul_ge_of_prefixMajorizes`), and monotonicity of
   $z \mapsto z \exp(k / z)$ on $(0, k]$ (`antitoneOn_mul_exp_div`).

## Main declarations

* `Papers.arxiv_2308_11083.totalWeight`, `Papers.arxiv_2308_11083.normLoad`,
  `Papers.arxiv_2308_11083.sortedNormLoad`, `Papers.arxiv_2308_11083.binRank`,
  `Papers.arxiv_2308_11083.chooseLighterHigherIndex`, `Papers.arxiv_2308_11083.allocGap`,
  `Papers.arxiv_2308_11083.maxAbsNormLoad`
* `Papers.arxiv_2308_11083.overloadPotBin`, `Papers.arxiv_2308_11083.underloadPotBin`,
  `Papers.arxiv_2308_11083.coshPotBin`, `Papers.arxiv_2308_11083.overloadPot`,
  `Papers.arxiv_2308_11083.underloadPot`, `Papers.arxiv_2308_11083.coshPot`,
  `Papers.arxiv_2308_11083.maxAbsNormLoad_le_of_coshPot_le`,
  `Papers.arxiv_2308_11083.allocGap_le_of_coshPot_le`,
  `Papers.arxiv_2308_11083.card_overload_le_of_coshPot_le`,
  `Papers.arxiv_2308_11083.card_underload_le_of_coshPot_le`
* `Papers.arxiv_2308_11083.IsProbVec`, `Papers.arxiv_2308_11083.PrefixMajorizes`,
  `Papers.arxiv_2308_11083.sum_mul_ge_of_prefixMajorizes`,
  `Papers.arxiv_2308_11083.sum_mul_le_of_prefixMajorizes_monotone`,
  `Papers.arxiv_2308_11083.antitoneOn_mul_exp_div`

## Source correspondence

* `arXiv:2308.11083`, `\label{sec:notation_and_processes}`: `totalWeight`, `normLoad`,
  `sortedNormLoad`, `binRank`, `chooseLighterHigherIndex`, `allocGap`, `maxAbsNormLoad`,
  `IsProbVec`, `PrefixMajorizes`.
* `arXiv:2308.11083`, `\label{eq:hyperbolic}`: `overloadPotBin`, `underloadPotBin`, `coshPotBin`,
  `overloadPot`, `underloadPot`, `coshPot`.
* `arXiv:2308.11083`, `\label{lem:quasilem2}`: `sum_mul_ge_of_prefixMajorizes`,
  `sum_mul_le_of_prefixMajorizes_monotone`.
* `arXiv:2308.11083`, `\label{lem:decreasing_fn}`: `antitoneOn_mul_exp_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset TauCeti

/-! ### 1. Load Vectors, Ranks, Tie-Breaking, and Allocation Gap -/

section LoadsAndRanks

/-- Total weight $W = \sum_{i=1}^n x_i$ across all $n$ bins. -/
def totalWeight {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i

lemma totalWeight_def {n : ℕ} (x : Fin n → ℝ) : totalWeight x = ∑ i, x i := by rfl

@[simp, grind =]
lemma totalWeight_zero (n : ℕ) : totalWeight (0 : Fin n → ℝ) = 0 := by
  simp [totalWeight_def]

lemma totalWeight_update_add {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (w : ℝ) :
    totalWeight (Function.update x i (x i + w)) = totalWeight x + w := by
  classical
  rw [totalWeight_def, totalWeight_def, ← add_sum_erase univ _ (mem_univ i),
    ← add_sum_erase univ x (mem_univ i), Function.update_self]
  have hrest : ∑ j ∈ univ.erase i, Function.update x i (x i + w) j = ∑ j ∈ univ.erase i, x j :=
    sum_congr rfl fun j hj ↦ Function.update_of_ne (mem_erase.mp hj).1 _ _
  linarith

/-- Normalized load vector $\tilde{x}_i = x_i - W / n$. -/
noncomputable def normLoad {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i - totalWeight x / (n : ℝ)

lemma normLoad_def {n : ℕ} (x : Fin n → ℝ) :
    normLoad x = fun i ↦ x i - totalWeight x / (n : ℝ) := by rfl

@[simp, grind =]
lemma normLoad_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    normLoad x i = x i - totalWeight x / (n : ℝ) := by rfl

@[simp, grind =]
lemma normLoad_zero (n : ℕ) : normLoad (0 : Fin n → ℝ) = 0 := by
  ext i
  simp [normLoad_apply]

/-- When $n > 0$, the coordinates of `normLoad x` sum to $0$. -/
theorem sum_normLoad {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i, normLoad x i = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [normLoad_apply, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← totalWeight_def]
  field_simp [hn']
  ring

lemma normLoad_update_add {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) (w : ℝ) :
    normLoad (Function.update x i (x i + w)) j =
      normLoad x j + ((if j = i then w else 0) - w / (n : ℝ)) := by
  classical
  rw [normLoad_apply, normLoad_apply, totalWeight_update_add]
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self, ite_eq_left rfl]
    ring
  · rw [Function.update_of_ne hji, ite_eq_right hji]
    ring

/-- Non-increasingly sorted normalized load vector $y = \mathrm{decSort}(\tilde{x})$. -/
noncomputable def sortedNormLoad {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  decSort (normLoad x)

lemma sortedNormLoad_def {n : ℕ} (x : Fin n → ℝ) :
    sortedNormLoad x = decSort (normLoad x) := by rfl

@[simp, grind =]
lemma sortedNormLoad_zero (n : ℕ) : sortedNormLoad (0 : Fin n → ℝ) = 0 := by
  rw [sortedNormLoad_def, normLoad_zero]
  exact decSort_eq_self_of_antitone fun _ _ _ ↦ le_rfl

theorem antitone_sortedNormLoad {n : ℕ} (x : Fin n → ℝ) :
    Antitone (sortedNormLoad x) := by
  rw [sortedNormLoad_def]
  exact decSort_antitone (normLoad x)

theorem sum_sortedNormLoad {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i, sortedNormLoad x i = 0 := by
  rw [sortedNormLoad_def, sum_decSort, sum_normLoad hn]

theorem sortedNormLoad_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sortedNormLoad (x ∘ σ) = sortedNormLoad x := by
  have hW : totalWeight (x ∘ σ) = totalWeight x := by
    rw [totalWeight_def, totalWeight_def]
    exact Equiv.sum_comp σ x
  have hnorm : normLoad (x ∘ σ) = normLoad x ∘ σ := by
    ext i
    simp [normLoad_apply, hW]
  rw [sortedNormLoad_def, sortedNormLoad_def, hnorm, decSort_comp_perm]

private lemma sortDesc_add_const {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    Tuple.sortDesc (fun i ↦ x i + c) = Tuple.sortDesc x := by
  symm
  rw [Tuple.eq_sortDesc_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
  · have h := Tuple.antitone_sortDesc x hij
    dsimp only [Function.comp_apply] at h ⊢
    linarith
  · dsimp only [Function.comp_apply] at heq
    exact Tuple.isStable_sortDesc x hij (by linarith)

lemma sortDesc_normLoad {n : ℕ} (x : Fin n → ℝ) :
    Tuple.sortDesc (normLoad x) = Tuple.sortDesc x := by
  have hfn : normLoad x = fun i ↦ x i + (-(totalWeight x / (n : ℝ))) := by
    ext i
    simp [normLoad_apply, sub_eq_add_neg]
  rw [hfn, sortDesc_add_const]

/-- Stable rank permutation $\mathrm{Rank}(x) = (\mathrm{sortDesc}(x))^{-1}$ ordering bins by
non-increasing load and breaking ties by increasing bin index (so heavier or lower-indexed tied
bins have smaller rank index in `Fin n`). -/
noncomputable def binRank {n : ℕ} (x : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  (Tuple.sortDesc x).symm

lemma binRank_def {n : ℕ} (x : Fin n → ℝ) :
    binRank x = (Tuple.sortDesc x).symm := by rfl

@[simp, grind =]
theorem sortedNormLoad_binRank {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sortedNormLoad x (binRank x i) = normLoad x i := by
  rw [sortedNormLoad_def, decSort_eq_comp_sortDesc, sortDesc_normLoad, binRank_def]
  simp

theorem normLoad_binRank_symm {n : ℕ} (x : Fin n → ℝ) (r : Fin n) :
    normLoad x ((binRank x).symm r) = sortedNormLoad x r := by
  rw [sortedNormLoad_def, decSort_eq_comp_sortDesc, sortDesc_normLoad, binRank_def]
  simp

/-- `binRank x i ≤ binRank x j` holds iff bin `i` is strictly heavier than bin `j`, or they have
equal load and `i ≤ j`. -/
theorem binRank_le_iff {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    binRank x i ≤ binRank x j ↔ x j < x i ∨ (x i = x j ∧ i ≤ j) := by
  rw [binRank_def]
  set σ := Tuple.sortDesc x
  have hanti : Antitone (x ∘ σ) := Tuple.antitone_sortDesc x
  have hstab := (Tuple.isStable_iff x σ).mp (Tuple.isStable_sortDesc x)
  constructor
  · intro hle
    have hxge : x j ≤ x i := by
      have h := hanti hle
      simpa [Function.comp_apply, σ] using h
    rcases lt_or_eq_of_le hxge with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, (hstab heq.symm).mpr hle⟩
  · rintro (hlt | ⟨heq, hij⟩)
    · by_contra hgt
      push Not at hgt
      have h := hanti hgt.le
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      linarith
    · exact (hstab heq).mp hij

/-- Selects the lesser-loaded of two candidate bins `i₁, i₂`, favoring the bin with the higher
index in case of a tie. -/
noncomputable def chooseLighterHigherIndex {n : ℕ} (x : Fin n → ℝ) (i₁ i₂ : Fin n) : Fin n :=
  if x i₂ < x i₁ ∨ (x i₁ = x i₂ ∧ i₁ ≤ i₂) then i₂ else i₁

lemma chooseLighterHigherIndex_def {n : ℕ} (x : Fin n → ℝ) (i₁ i₂ : Fin n) :
    chooseLighterHigherIndex x i₁ i₂ =
      if x i₂ < x i₁ ∨ (x i₁ = x i₂ ∧ i₁ ≤ i₂) then i₂ else i₁ := by rfl

/-- `chooseLighterHigherIndex x i₁ i₂` attains $\min(x_{i_1}, x_{i_2})$. -/
theorem apply_chooseLighterHigherIndex {n : ℕ} (x : Fin n → ℝ) (i₁ i₂ : Fin n) :
    x (chooseLighterHigherIndex x i₁ i₂) = min (x i₁) (x i₂) := by
  rw [chooseLighterHigherIndex_def]
  split_ifs with h
  · rcases h with hlt | ⟨heq, _⟩
    · exact (min_eq_right hlt.le).symm
    · simp [heq]
  · push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · exact (min_eq_left hlt.le).symm
    · simp [heq]

/-- Under `binRank x`, `chooseLighterHigherIndex x i₁ i₂` selects the candidate with the larger
rank index $\max(\mathrm{binRank}_x(i_1), \mathrm{binRank}_x(i_2))$. -/
theorem binRank_chooseLighterHigherIndex {n : ℕ} (x : Fin n → ℝ) (i₁ i₂ : Fin n) :
    binRank x (chooseLighterHigherIndex x i₁ i₂) = max (binRank x i₁) (binRank x i₂) := by
  rw [chooseLighterHigherIndex_def]
  split_ifs with h
  · exact (max_eq_right ((binRank_le_iff x i₁ i₂).mpr h)).symm
  · exact (max_eq_left (le_of_not_ge (mt (binRank_le_iff x i₁ i₂).mp h))).symm

/-- Allocation gap $\mathrm{Gap}(x) = y_1 = \max_i x_i - W / n$ (and $0$ when $n = 0$). -/
noncomputable def allocGap {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then sortedNormLoad x ⟨0, hn⟩ else 0

lemma allocGap_def {n : ℕ} (x : Fin n → ℝ) :
    allocGap x = if hn : 0 < n then sortedNormLoad x ⟨0, hn⟩ else 0 := by rfl

@[simp, grind =]
lemma allocGap_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    allocGap x = sortedNormLoad x ⟨0, hn⟩ := by
  simp [allocGap_def, hn]

@[simp, grind =]
lemma allocGap_zero (n : ℕ) : allocGap (0 : Fin n → ℝ) = 0 := by
  by_cases hn : 0 < n <;> simp [allocGap_def, hn]

theorem normLoad_le_allocGap {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    normLoad x i ≤ allocGap x := by
  have hn : 0 < n := Fin.pos i
  rw [allocGap_of_pos hn, sortedNormLoad_def]
  exact le_decSort_zero (normLoad x) hn i

theorem sortedNormLoad_le_allocGap {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    sortedNormLoad x i ≤ allocGap x := by
  have hn : 0 < n := Fin.pos i
  rw [allocGap_of_pos hn]
  exact antitone_sortedNormLoad x (Fin.le_def.mpr (Nat.zero_le i.1))

/-- For $n > 0$, `allocGap x` equals $\max_{i \in [n]} x_i - W / n$. -/
theorem allocGap_eq_sup'_sub_avg {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    allocGap x = univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x - totalWeight x / (n : ℝ) := by
  apply le_antisymm
  · rw [allocGap_of_pos hn, ← normLoad_binRank_symm, normLoad_apply]
    gcongr
    exact le_sup' x (mem_univ _)
  · rw [sub_le_iff_le_add]
    refine sup'_le _ _ fun i _ ↦ ?_
    have h := normLoad_le_allocGap x i
    rw [normLoad_apply] at h
    linarith

/-- Maximum absolute normalized load $\max_{i \in [n]} |y_i| = \max_{i \in [n]} |\tilde{x}_i|$
(and $0$ when $n = 0$). -/
noncomputable def maxAbsNormLoad {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i ↦ |sortedNormLoad x i|) else 0

lemma maxAbsNormLoad_def {n : ℕ} (x : Fin n → ℝ) :
    maxAbsNormLoad x =
      if hn : 0 < n then univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i ↦ |sortedNormLoad x i|) else 0 := by
  rfl

@[simp, grind =]
lemma maxAbsNormLoad_zero (n : ℕ) : maxAbsNormLoad (0 : Fin n → ℝ) = 0 := by
  rw [maxAbsNormLoad_def]
  split_ifs with hn
  · simp only [sortedNormLoad_zero, Pi.zero_apply, abs_zero]
    exact le_antisymm (sup'_le _ _ fun _ _ ↦ le_rfl)
      (le_sup' (fun _ : Fin n ↦ (0 : ℝ)) (mem_univ ⟨0, hn⟩))
  · rfl

theorem maxAbsNormLoad_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ maxAbsNormLoad x := by
  rw [maxAbsNormLoad_def]
  split_ifs with hn
  · exact le_trans (abs_nonneg _) (le_sup' (fun i ↦ |sortedNormLoad x i|) (mem_univ ⟨0, hn⟩))
  · exact le_rfl

theorem abs_sortedNormLoad_le_maxAbsNormLoad {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |sortedNormLoad x i| ≤ maxAbsNormLoad x := by
  have hn : 0 < n := Fin.pos i
  rw [maxAbsNormLoad_def, dite_eq_left hn]
  exact le_sup' (fun j ↦ |sortedNormLoad x j|) (mem_univ i)

theorem abs_normLoad_le_maxAbsNormLoad {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |normLoad x i| ≤ maxAbsNormLoad x := by
  rw [← sortedNormLoad_binRank x i]
  exact abs_sortedNormLoad_le_maxAbsNormLoad x (binRank x i)

theorem maxAbsNormLoad_eq_sup'_normLoad {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    maxAbsNormLoad x = univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i ↦ |normLoad x i|) := by
  apply le_antisymm
  · rw [maxAbsNormLoad_def, dite_eq_left hn]
    refine sup'_le _ _ fun r _ ↦ ?_
    rw [← normLoad_binRank_symm x r]
    exact le_sup' (fun i ↦ |normLoad x i|) (mem_univ _)
  · refine sup'_le _ _ fun i _ ↦ abs_normLoad_le_maxAbsNormLoad x i

theorem allocGap_le_maxAbsNormLoad {n : ℕ} (x : Fin n → ℝ) :
    allocGap x ≤ maxAbsNormLoad x := by
  by_cases hn : 0 < n
  · rw [allocGap_of_pos hn]
    exact (le_abs_self _).trans (abs_sortedNormLoad_le_maxAbsNormLoad x ⟨0, hn⟩)
  · simp [allocGap_def, maxAbsNormLoad_def, hn]

/-- Updating one coordinate of `x` by adding weight `w` changes `maxAbsNormLoad` by at most
`|w|`. -/
theorem maxAbsNormLoad_update_add_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (w : ℝ) :
    maxAbsNormLoad (Function.update x i (x i + w)) ≤ maxAbsNormLoad x + |w| := by
  have hn : 0 < n := Fin.pos i
  rw [maxAbsNormLoad_eq_sup'_normLoad hn]
  refine sup'_le _ _ fun j _ ↦ ?_
  rw [normLoad_update_add]
  have h1 : |normLoad x j| ≤ maxAbsNormLoad x := abs_normLoad_le_maxAbsNormLoad x j
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hw_div : |w / (n : ℝ)| ≤ |w| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
    exact div_le_self (abs_nonneg w) hn1
  have hstep : |(if j = i then w else 0) - w / (n : ℝ)| ≤ |w| := by
    by_cases hji : j = i
    · rw [ite_eq_left hji]
      have hfactor : w - w / (n : ℝ) = w * (1 - 1 / (n : ℝ)) := by ring
      rw [hfactor, abs_mul]
      have h01 : 0 ≤ 1 - 1 / (n : ℝ) ∧ 1 - 1 / (n : ℝ) ≤ 1 :=
        ⟨sub_nonneg.mpr (div_le_one_of_le₀ hn1 (by positivity)),
          sub_le_self 1 (by positivity)⟩
      rw [abs_of_nonneg h01.1]
      exact mul_le_of_le_one_right (abs_nonneg w) h01.2
    · rw [ite_eq_right hji, zero_sub, abs_neg]
      exact hw_div
  exact (abs_add_le _ _).trans (add_le_add h1 hstep)

end LoadsAndRanks

/-! ### 2. Hyperbolic Cosine, Overload, and Underload Potentials -/

section Potentials

/-- Overload potential $\Phi_i = \exp(\gamma y_i)$ of the $i$-th sorted bin. -/
noncomputable def overloadPotBin {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (γ * sortedNormLoad x i)

/-- Underload potential $\Psi_i = \exp(-\gamma y_i)$ of the $i$-th sorted bin. -/
noncomputable def underloadPotBin {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (-γ * sortedNormLoad x i)

/-- Hyperbolic cosine potential $\Gamma_i = \Phi_i + \Psi_i$ of the $i$-th sorted bin. -/
noncomputable def coshPotBin {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  overloadPotBin γ x i + underloadPotBin γ x i

/-- Aggregate overload exponential potential $\Phi(\gamma, x) = \sum_{i=1}^n \exp(\gamma y_i)$. -/
noncomputable def overloadPot {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, overloadPotBin γ x i

/-- Aggregate underload exponential potential
$\Psi(\gamma, x) = \sum_{i=1}^n \exp(-\gamma y_i)$. -/
noncomputable def underloadPot {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, underloadPotBin γ x i

/-- Aggregate hyperbolic cosine potential
$\Gamma(\gamma, x) = \Phi(\gamma, x) + \Psi(\gamma, x)$. -/
noncomputable def coshPot {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) : ℝ :=
  overloadPot γ x + underloadPot γ x

@[simp, grind =]
lemma overloadPotBin_apply {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    overloadPotBin γ x i = Real.exp (γ * sortedNormLoad x i) := by rfl

@[simp, grind =]
lemma underloadPotBin_apply {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    underloadPotBin γ x i = Real.exp (-γ * sortedNormLoad x i) := by rfl

@[simp, grind =]
lemma coshPotBin_apply {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    coshPotBin γ x i = overloadPotBin γ x i + underloadPotBin γ x i := by rfl

lemma overloadPot_def {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    overloadPot γ x = ∑ i, overloadPotBin γ x i := by rfl

lemma underloadPot_def {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    underloadPot γ x = ∑ i, underloadPotBin γ x i := by rfl

lemma coshPot_def {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    coshPot γ x = overloadPot γ x + underloadPot γ x := by rfl

theorem coshPot_eq_sum_coshPotBin {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    coshPot γ x = ∑ i, coshPotBin γ x i := by
  rw [coshPot_def, overloadPot_def, underloadPot_def, ← sum_add_distrib]
  rfl

/-- Permutation invariance: `overloadPot γ x` equals $\sum_i \exp(\gamma \tilde{x}_i)$ over unsorted
bins. -/
theorem overloadPot_eq_sum_normLoad {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    overloadPot γ x = ∑ i, Real.exp (γ * normLoad x i) := by
  rw [overloadPot_def]
  simp only [overloadPotBin_apply]
  rw [← Equiv.sum_comp (binRank x)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [sortedNormLoad_binRank]

/-- Permutation invariance: `underloadPot γ x` equals $\sum_i \exp(-\gamma \tilde{x}_i)$ over
unsorted bins. -/
theorem underloadPot_eq_sum_normLoad {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) :
    underloadPot γ x = ∑ i, Real.exp (-γ * normLoad x i) := by
  rw [underloadPot_def]
  simp only [underloadPotBin_apply]
  rw [← Equiv.sum_comp (binRank x)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [sortedNormLoad_binRank]

@[simp, grind =]
theorem overloadPot_zero (n : ℕ) (γ : ℝ) : overloadPot γ (0 : Fin n → ℝ) = (n : ℝ) := by
  simp [overloadPot_def]

@[simp, grind =]
theorem underloadPot_zero (n : ℕ) (γ : ℝ) : underloadPot γ (0 : Fin n → ℝ) = (n : ℝ) := by
  simp [underloadPot_def]

@[simp, grind =]
theorem coshPot_zero (n : ℕ) (γ : ℝ) : coshPot γ (0 : Fin n → ℝ) = 2 * (n : ℝ) := by
  rw [coshPot_def, overloadPot_zero, underloadPot_zero]
  ring

theorem overloadPotBin_pos {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    0 < overloadPotBin γ x i :=
  Real.exp_pos _

theorem underloadPotBin_pos {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    0 < underloadPotBin γ x i :=
  Real.exp_pos _

theorem overloadPot_nonneg {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) : 0 ≤ overloadPot γ x :=
  sum_nonneg fun i _ ↦ (overloadPotBin_pos γ x i).le

theorem underloadPot_nonneg {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) : 0 ≤ underloadPot γ x :=
  sum_nonneg fun i _ ↦ (underloadPotBin_pos γ x i).le

theorem coshPot_nonneg {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) : 0 ≤ coshPot γ x :=
  add_nonneg (overloadPot_nonneg γ x) (underloadPot_nonneg γ x)

theorem antitone_overloadPotBin {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin n → ℝ) :
    Antitone (overloadPotBin γ x) := fun _ _ hij ↦
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (antitone_sortedNormLoad x hij) hγ)

theorem monotone_underloadPotBin {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin n → ℝ) :
    Monotone (underloadPotBin γ x) := fun _ _ hij ↦ by
  simp only [underloadPotBin_apply, neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (antitone_sortedNormLoad x hij) hγ))

/-- Pointwise bound $\exp(\gamma |y_i|) \le \Gamma_i(\gamma, x) \le \Gamma(\gamma, x)$. -/
theorem exp_mul_abs_sortedNormLoad_le_coshPot {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    Real.exp (γ * |sortedNormLoad x i|) ≤ coshPot γ x := by
  have hbin : Real.exp (γ * |sortedNormLoad x i|) ≤ coshPotBin γ x i := by
    rw [coshPotBin_apply, overloadPotBin_apply, underloadPotBin_apply]
    rcases le_total 0 (sortedNormLoad x i) with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos (-γ * sortedNormLoad x i)]
    · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (γ * sortedNormLoad x i)]
  rw [coshPot_eq_sum_coshPotBin]
  exact hbin.trans (single_le_sum (fun j _ ↦ add_nonneg (overloadPotBin_pos γ x j).le
    (underloadPotBin_pos γ x j).le) (mem_univ i))

/-- Deterministic extraction of a `maxAbsNormLoad` bound from a `coshPot` bound: if $\gamma > 0$
and $\Gamma(\gamma, x) \le B$ with $B \ge 1$, then $\max_i |y_i| \le \log(B) / \gamma$. -/
theorem maxAbsNormLoad_le_of_coshPot_le {n : ℕ} {γ B : ℝ} (hγ : 0 < γ) (hB1 : 1 ≤ B)
    {x : Fin n → ℝ} (hpot : coshPot γ x ≤ B) :
    maxAbsNormLoad x ≤ Real.log B / γ := by
  have hlog_nn : 0 ≤ Real.log B / γ := div_nonneg (Real.log_nonneg hB1) hγ.le
  rw [maxAbsNormLoad_def]
  split_ifs with hn
  · refine sup'_le _ _ fun i _ ↦ ?_
    have hexp : Real.exp (γ * |sortedNormLoad x i|) ≤ B :=
      (exp_mul_abs_sortedNormLoad_le_coshPot γ x i).trans hpot
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    exact (le_div_iff₀ hγ).mpr (by linarith)
  · exact hlog_nn

/-- Deterministic extraction of an `allocGap` bound from a `coshPot` bound. -/
theorem allocGap_le_of_coshPot_le {n : ℕ} {γ B : ℝ} (hγ : 0 < γ) (hB1 : 1 ≤ B)
    {x : Fin n → ℝ} (hpot : coshPot γ x ≤ B) :
    allocGap x ≤ Real.log B / γ :=
  (allocGap_le_maxAbsNormLoad x).trans (maxAbsNormLoad_le_of_coshPot_le hγ hB1 hpot)

/-- Deterministic bound on the number of bins with normalized load $\ge z$ in terms of
$\Gamma(\gamma, x)$. -/
theorem card_overload_le_of_coshPot_le {n : ℕ} {γ z B : ℝ} (hγ : 0 ≤ γ) {x : Fin n → ℝ}
    (hpot : coshPot γ x ≤ B) :
    ((univ.filter fun i : Fin n ↦ z ≤ normLoad x i).card : ℝ) ≤ B * Real.exp (-γ * z) := by
  let S := univ.filter fun i : Fin n ↦ z ≤ normLoad x i
  have hsum : (S.card : ℝ) * Real.exp (γ * z) ≤ coshPot γ x := by
    calc
      (S.card : ℝ) * Real.exp (γ * z)
        = ∑ _i ∈ S, Real.exp (γ * z) := by simp
      _ ≤ ∑ i ∈ S, Real.exp (γ * normLoad x i) := by
          refine sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 hγ
      _ ≤ ∑ i, Real.exp (γ * normLoad x i) :=
          sum_le_univ_sum_of_nonneg fun _ ↦ Real.exp_nonneg _
      _ = overloadPot γ x := (overloadPot_eq_sum_normLoad γ x).symm
      _ ≤ coshPot γ x := by
          rw [coshPot_def]
          linarith [underloadPot_nonneg γ x]
  have hB : (S.card : ℝ) * Real.exp (γ * z) ≤ B := hsum.trans hpot
  have hmul := mul_le_mul_of_nonneg_right hB (Real.exp_nonneg (-γ * z))
  have hcancel : (S.card : ℝ) * Real.exp (γ * z) * Real.exp (-γ * z) = (S.card : ℝ) := by
    rw [mul_assoc, ← Real.exp_add]
    have hz0 : γ * z + -γ * z = 0 := by ring
    rw [hz0, Real.exp_zero, mul_one]
  linarith

/-- Deterministic bound on the number of bins with normalized load $\le -z$ in terms of
$\Gamma(\gamma, x)$. -/
theorem card_underload_le_of_coshPot_le {n : ℕ} {γ z B : ℝ} (hγ : 0 ≤ γ) {x : Fin n → ℝ}
    (hpot : coshPot γ x ≤ B) :
    ((univ.filter fun i : Fin n ↦ normLoad x i ≤ -z).card : ℝ) ≤ B * Real.exp (-γ * z) := by
  let S := univ.filter fun i : Fin n ↦ normLoad x i ≤ -z
  have hsum : (S.card : ℝ) * Real.exp (γ * z) ≤ coshPot γ x := by
    calc
      (S.card : ℝ) * Real.exp (γ * z)
        = ∑ _i ∈ S, Real.exp (γ * z) := by simp
      _ ≤ ∑ i ∈ S, Real.exp (-γ * normLoad x i) := by
          refine sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr ?_
          have hni : z ≤ -normLoad x i := by linarith [(mem_filter.mp hi).2]
          have hm := mul_le_mul_of_nonneg_left hni hγ
          linarith
      _ ≤ ∑ i, Real.exp (-γ * normLoad x i) :=
          sum_le_univ_sum_of_nonneg fun _ ↦ Real.exp_nonneg _
      _ = underloadPot γ x := (underloadPot_eq_sum_normLoad γ x).symm
      _ ≤ coshPot γ x := by
          rw [coshPot_def]
          linarith [overloadPot_nonneg γ x]
  have hB : (S.card : ℝ) * Real.exp (γ * z) ≤ B := hsum.trans hpot
  have hmul := mul_le_mul_of_nonneg_right hB (Real.exp_nonneg (-γ * z))
  have hcancel : (S.card : ℝ) * Real.exp (γ * z) * Real.exp (-γ * z) = (S.card : ℝ) := by
    rw [mul_assoc, ← Real.exp_add]
    have hz0 : γ * z + -γ * z = 0 := by ring
    rw [hz0, Real.exp_zero, mul_one]
  linarith

end Potentials

/-! ### 3. Probability Vectors, Majorization, and Deterministic Inequalities -/

section ProbVecAndMajorization

/-- Predicate asserting that $p \in \mathbb{R}^n$ is a probability vector:
$p_i \in [0, 1]$ for all $i$ and $\sum_{i=1}^n p_i = 1$. -/
def IsProbVec {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, p i = 1

lemma isProbVec_def {n : ℕ} (p : Fin n → ℝ) :
    IsProbVec p = ((∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, p i = 1) := by rfl

@[simp, grind =]
lemma isProbVec_iff {n : ℕ} {p : Fin n → ℝ} :
    IsProbVec p ↔ (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, p i = 1 := by rfl

lemma IsProbVec.nonneg {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (i : Fin n) : 0 ≤ p i :=
  (hp.1 i).1

lemma IsProbVec.le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (i : Fin n) : p i ≤ 1 :=
  (hp.1 i).2

lemma IsProbVec.sum_eq_one {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) : ∑ i, p i = 1 :=
  hp.2

lemma IsProbVec.pos_len {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) : 0 < n := by
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  have hsum := hp.sum_eq_one
  simp at hsum

/-- Prefix majorization $p \succeq q$: $\sum_{i=1}^k p_i \ge \sum_{i=1}^k q_i$ for every prefix
length $k$. -/
def PrefixMajorizes {n : ℕ} (p q : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, prefixSum k q ≤ prefixSum k p

lemma prefixMajorizes_def {n : ℕ} (p q : Fin n → ℝ) :
    PrefixMajorizes p q = ∀ k : ℕ, prefixSum k q ≤ prefixSum k p := by rfl

@[simp, grind =]
lemma prefixMajorizes_iff {n : ℕ} {p q : Fin n → ℝ} :
    PrefixMajorizes p q ↔ ∀ k : ℕ, prefixSum k q ≤ prefixSum k p := by rfl

theorem PrefixMajorizes.le {n : ℕ} {p q : Fin n → ℝ} (h : PrefixMajorizes p q) (k : ℕ) :
    prefixSum k q ≤ prefixSum k p :=
  h k

theorem PrefixMajorizes.refl {n : ℕ} (p : Fin n → ℝ) : PrefixMajorizes p p :=
  fun _ ↦ le_rfl

theorem PrefixMajorizes.trans {n : ℕ} {p q r : Fin n → ℝ}
    (hpq : PrefixMajorizes p q) (hqr : PrefixMajorizes q r) : PrefixMajorizes p r :=
  fun k ↦ (hqr k).trans (hpq k)

/-- On antitone vectors with equal total sum, `PrefixMajorizes y z` is equivalent to
`TauCeti.MajorizedBy z y`. -/
theorem prefixMajorizes_iff_majorizedBy_of_antitone {n : ℕ} {y z : Fin n → ℝ}
    (hy : Antitone y) (hz : Antitone z) (hsum : ∑ i, z i = ∑ i, y i) :
    PrefixMajorizes y z ↔ MajorizedBy z y := by
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_def,
    prefixMajorizes_iff]
  simp [decSort_eq_self_of_antitone hy, decSort_eq_self_of_antitone hz, hsum]

/-- Prefix-majorization inner-product inequality for equal-sum vectors: if $p \succeq q$,
$\sum_i p_i = \sum_i q_i$, and $c$ is antitone, then $\sum_k p_k c_k \ge \sum_k q_k c_k$. -/
theorem sum_mul_ge_of_prefixMajorizes_of_sum_eq {n : ℕ} {p q c : Fin n → ℝ}
    (hpq : PrefixMajorizes p q) (hsum : ∑ i, p i = ∑ i, q i) (hc : Antitone c) :
    ∑ k, q k * c k ≤ ∑ k, p k * c k := by
  let cNat : ℕ → ℝ := fun k ↦ if hk : k < n then c ⟨k, hk⟩ else 0
  let d : Fin n → ℝ := fun i ↦ p i - q i
  have partial_abel : ∀ m : ℕ, m ≤ n →
      ∑ i : Fin n with i.1 < m, d i * c i =
        if 0 < m then
          prefixSum m d * cNat (m - 1) +
            ∑ k ∈ range (m - 1), prefixSum (k + 1) d * (cNat k - cNat (k + 1))
        else 0 := by
    intro m hm_le
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le' : m ≤ n := Nat.le_of_succ_le hm_le
      have hsplit : ∑ i : Fin n with i.1 < m + 1, d i * c i =
          (∑ i : Fin n with i.1 < m, d i * c i) + d ⟨m, hm_le⟩ * c ⟨m, hm_le⟩ := by
        have hset : (univ.filter fun i : Fin n ↦ i.1 < m + 1) =
            insert (⟨m, hm_le⟩ : Fin n) (univ.filter fun i : Fin n ↦ i.1 < m) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega
        rw [hset, sum_insert (by simp)]
        ring
      have hcm : cNat m = c ⟨m, hm_le⟩ := dite_eq_left hm_le
      rw [hsplit, ih hm_le', ← hcm]
      rcases m with _ | r
      · simp [prefixSum_succ hm_le, prefixSum_zero]
      · rw [ite_eq_left (Nat.succ_pos _), ite_eq_left (Nat.succ_pos _)]
        simp only [Nat.add_sub_cancel]
        rw [sum_range_succ, prefixSum_succ hm_le]
        ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hfilt : (∑ i : Fin n with i.1 < n, d i * c i) = ∑ i, d i * c i := by
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp
    have hd_ps : ∀ k, prefixSum k d = prefixSum k p - prefixSum k q := fun k ↦ by
      simp [d, prefixSum_def, sum_sub_distrib]
    have hd_n : prefixSum n d = 0 := by
      rw [hd_ps, prefixSum_of_le le_rfl, prefixSum_of_le le_rfl, hsum, sub_self]
    have hdiff_eq : ∑ i, d i * c i =
        ∑ k ∈ range (n - 1), prefixSum (k + 1) d * (cNat k - cNat (k + 1)) := by
      rw [← hfilt, partial_abel n le_rfl, ite_eq_left hn, hd_n, zero_mul, zero_add]
    have hnn : 0 ≤ ∑ i, d i * c i := by
      rw [hdiff_eq]
      refine sum_nonneg fun k hk ↦ mul_nonneg ?_ ?_
      · rw [hd_ps]
        exact sub_nonneg.mpr (hpq (k + 1))
      · have hk1 : k + 1 < n := by
          rw [mem_range] at hk
          omega
        have hk0 : k < n := Nat.lt_of_succ_lt hk1
        rw [show cNat k = c ⟨k, hk0⟩ from dite_eq_left hk0,
          show cNat (k + 1) = c ⟨k + 1, hk1⟩ from dite_eq_left hk1]
        exact sub_nonneg.mpr (hc (Fin.le_def.mpr (Nat.le_succ k)))
    have hexpand : ∑ i, d i * c i = (∑ i, p i * c i) - ∑ i, q i * c i := by
      simp only [d, sub_mul, sum_sub_distrib]
    linarith

/-- Majorization inner-product inequality for probability vectors: if $p, q$ are probability
vectors with $p \succeq q$ and $c$ is antitone, then $\sum_k p_k c_k \ge \sum_k q_k c_k$. -/
theorem sum_mul_ge_of_prefixMajorizes {n : ℕ} {p q c : Fin n → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (hpq : PrefixMajorizes p q) (hc : Antitone c) :
    ∑ k, q k * c k ≤ ∑ k, p k * c k :=
  sum_mul_ge_of_prefixMajorizes_of_sum_eq hpq (hp.sum_eq_one.trans hq.sum_eq_one.symm) hc

/-- Dual majorization inner-product inequality: if $p, q$ are probability vectors with $p \succeq q$
and $c$ is monotone, then $\sum_k p_k c_k \le \sum_k q_k c_k$. -/
theorem sum_mul_le_of_prefixMajorizes_monotone {n : ℕ} {p q c : Fin n → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (hpq : PrefixMajorizes p q) (hc : Monotone c) :
    ∑ k, p k * c k ≤ ∑ k, q k * c k := by
  have h := sum_mul_ge_of_prefixMajorizes hp hq hpq hc.neg
  simp only [mul_neg, sum_neg_distrib] at h
  linarith

/-- For any $k > 0$, the function $z \mapsto z \exp(k / z)$ is non-increasing on $(0, k]$. -/
theorem antitoneOn_mul_exp_div {k : ℝ} (hk : 0 < k) :
    AntitoneOn (fun z : ℝ ↦ z * Real.exp (k / z)) (Set.Ioc 0 k) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hb_le_k : b ≤ k := hb.2
  have hdiff_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hlin : b / a ≤ 1 + k / a - k / b := by
    have hmul : b * (b - a) ≤ k * (b - a) := mul_le_mul_of_nonneg_right hb_le_k hdiff_nn
    have hdiv : b * (b - a) / (a * b) ≤ k * (b - a) / (a * b) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    have hl : b * (b - a) / (a * b) = b / a - 1 := by field_simp [ha0.ne', hb0.ne']
    have hr : k * (b - a) / (a * b) = k / a - k / b := by field_simp [ha0.ne', hb0.ne']
    linarith
  have hexp : 1 + k / a - k / b ≤ Real.exp (k / a - k / b) := by
    linarith [Real.add_one_le_exp (k / a - k / b)]
  have hba : b / a ≤ Real.exp (k / a - k / b) := hlin.trans hexp
  have hmul1 := mul_le_mul_of_nonneg_left hba ha0.le
  have hcancel : a * (b / a) = b := mul_div_cancel₀ b ha0.ne'
  rw [hcancel] at hmul1
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.exp_nonneg (k / b))
  calc
    b * Real.exp (k / b) ≤ a * Real.exp (k / a - k / b) * Real.exp (k / b) := hmul2
    _ = a * (Real.exp (k / a - k / b) * Real.exp (k / b)) := by ring
    _ = a * Real.exp (k / a) := by
        rw [← Real.exp_add]
        congr 2
        ring

end ProbVecAndMajorization

end Papers.arxiv_2308_11083
