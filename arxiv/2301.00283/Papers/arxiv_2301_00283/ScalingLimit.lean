module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, "Scaling limit of the time
   averaged distribution for continuous time quantum walk and Szegedy's walk on the path",
   arXiv:2301.00283 (v1), https://arxiv.org/abs/2301.00283v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00283/README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2301_00283.DiscreteWalk

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf

/-!
# Scaling Limit of Time-Averaged Distributions on the Path Graph

Formalizes Section 4 (, Theorem 4.1 / ) of Yusuke
Ide, `arXiv:2301.00283v1`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Second-largest Jacobi eigenvalue and spectral gap (`secondJacobiEig`)**:
   Establishes `|λ_ℓ| ≤ λ_1 < 1` for all interior modes `0 < ℓ < n`, boundedness of the sequence
   `n ↦ (B n).secondJacobiEig` in `[-1, 1]`, and the `Filter.limsup` characterization
   `limsup_{n→∞} λ_1 < 1 ↔ ∃ γ < 1, ∀ᶠ n, λ_1 ≤ γ`.
2. **Intermediate Section 4 limit identities (`eq:ScalingLimitC`, `eq:SumC`, `eq:zero`,
   `eq:sum`)**:
   Proves the rescaled cumulative distribution formulas `P(X̄_n^C / n ≤ x) = F̄_n^C(nx) =
   F̄_n^C(⌊nx⌋₊)` and `P(X̄_n^D / n ≤ x) = F̄_n^D(nx) = F̄_n^D(⌊nx⌋₊)`, vanishing of the interior
   spectral mass at `⌊nx⌋₊` and `⌊nx⌋₊ + 1` at continuity points `x ∈ [0, 1)` of the limiting CDF,
   and vanishing of the `(1 - λ_ℓ^2)⁻¹`-weighted sums under the spectral gap hypothesis.
3. **Main scaling-limit theorem (`tendstoInDistribution_dtqw_of_ctqw`,
   `tendstoInDistribution_dtqw_of_ctqw_rv`)**:
   Proves that if `limsup_{n→∞} λ_1 < 1` and `X̄_n^C / n` converges in distribution to `X̄` as
   `n → ∞`, then `X̄_n^D / n` converges in distribution to the same limiting random variable `X̄`.
   A concrete non-degenerate joint witness family (`biasedChain` with `1 / 2 < p < 1` converging
   weakly to the uniform distribution on `[0, 1]`) is constructed in
   `Papers.arxiv_2301_00283.BiasedChainLimit`.

## Main declarations

- `Papers.arxiv_2301_00283.BirthDeathChain.secondJacobiEig`: second-largest eigenvalue `λ_1`.
- `Papers.arxiv_2301_00283.BirthDeathChain.scaledPos`: rescaled vertex coordinate `j / n`.
- `Papers.arxiv_2301_00283.limsup_secondJacobiEig_lt_one_iff`: bounded-sequence `limsup`
  characterization of the spectral gap.
- `Papers.arxiv_2301_00283.tendsto_ctqwCDF_floor_of_continuousAt`: Eq. `(4.1)` and Eq. `(4.2)`.
- `Papers.arxiv_2301_00283.tendsto_interior_spectral_floor_eq_zero`,
  `Papers.arxiv_2301_00283.tendsto_interior_spectral_floor_succ_eq_zero`: Eq. `(4.4)`.
- `Papers.arxiv_2301_00283.tendsto_weighted_spectral_floor_eq_zero`,
  `Papers.arxiv_2301_00283.tendsto_weighted_spectral_floor_succ_eq_zero`: Eq. `(4.3)`.
- `Papers.arxiv_2301_00283.tendstoInDistribution_dtqw_of_ctqw`,
  `Papers.arxiv_2301_00283.tendstoInDistribution_dtqw_of_ctqw_rv`: Theorem 4.1.

## Source correspondence

- `main.tex`: Section 1 (line 136) and Section 4
  (, , lines 668–900).

## Formalization Notes

None for Theorem 4.1. Note that at the right endpoint `x = 1`, both
rescaled cumulative distributions equal `1` identically (`F̄_n^C(n) = F̄_n^D(n) = 1`), while the
interior boundary convention `p^L_{n+1} = v_ℓ(n+1) = 0` from Section 3 (lines 506–515) makes the
`⌊nx⌋ + 1` term at `x = 1` vanish trivially; for `0 ≤ x < 1`, both `⌊nx⌋₊` and `⌊nx⌋₊ + 1` lie in
`{0, ..., n}`.
-/

public section

namespace Papers.arxiv_2301_00283

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology

namespace BirthDeathChain

section SecondEigenvalueAndScaledCDF

variable {n : ℕ} (B : BirthDeathChain n)

/-- Second-largest eigenvalue `λ_1` of the symmetric Jacobi matrix `B.jacobiMatrix`. -/
noncomputable def secondJacobiEig : ℝ :=
  B.jacobiEig ⟨1, Nat.succ_lt_succ B.one_le⟩

/-- Definitional formula for `secondJacobiEig`. -/
theorem secondJacobiEig_def :
    B.secondJacobiEig = B.jacobiEig ⟨1, Nat.succ_lt_succ B.one_le⟩ := by
  rw [secondJacobiEig]

/-- `B.secondJacobiEig` agrees with `B.jacobiEig 1`. -/
@[simp]
theorem secondJacobiEig_eq_jacobiEig_one : B.secondJacobiEig = B.jacobiEig 1 := by
  rw [secondJacobiEig_def]
  congr 1
  ext
  exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ B.one_le)).symm

/-- Strict upper bound `λ_1 < 1 = λ_0`. -/
theorem secondJacobiEig_lt_one : B.secondJacobiEig < 1 := by
  rw [secondJacobiEig_def, ← B.jacobiEig_zero]
  exact B.jacobiEig_strictAnti (Fin.lt_def.mpr Nat.zero_lt_one)

/-- Lower bound `-1 ≤ λ_1`. -/
theorem neg_one_le_secondJacobiEig : -1 ≤ B.secondJacobiEig := by
  rw [secondJacobiEig_def]
  exact (abs_le.mp (B.abs_jacobiEig_le_one _)).1

/-- Upper bound `λ_1 ≤ 1`. -/
theorem secondJacobiEig_le_one : B.secondJacobiEig ≤ 1 :=
  B.secondJacobiEig_lt_one.le

/-- `B.secondJacobiEig` is the greatest eigenvalue of the Markov transition matrix
`B.transitionMatrix` strictly less than `1` (`main.tex` line 136). -/
theorem secondJacobiEig_isGreatest_transitionMatrix_eigenvalues_lt_one :
    IsGreatest
      {μ : ℝ | μ < 1 ∧ ∃ w : Fin (n + 1) → ℝ, w ≠ 0 ∧ B.transitionMatrix *ᵥ w = μ • w}
      B.secondJacobiEig :=
  B.jacobiEig_one_isGreatest_transitionMatrix_eigenvalues_lt_one

/-- When `n = 1`, `λ_1 = λ_n = -1`. -/
theorem secondJacobiEig_of_eq_one (hn : n = 1) : B.secondJacobiEig = -1 := by
  rw [secondJacobiEig_def]
  have hlast : (⟨1, Nat.succ_lt_succ B.one_le⟩ : Fin (n + 1)) = Fin.last n := by
    ext
    simp [hn]
  rw [hlast, B.jacobiEig_last]

/-- For `2 ≤ n`, parity symmetry `λ_{n-1} = -λ_1 ≤ λ_1` implies `0 ≤ λ_1`. -/
theorem secondJacobiEig_nonneg_of_two_le (hn : 2 ≤ n) : 0 ≤ B.secondJacobiEig := by
  have hrev := B.jacobiEig_rev ⟨1, Nat.succ_lt_succ B.one_le⟩
  have hle : (⟨1, Nat.succ_lt_succ B.one_le⟩ : Fin (n + 1)) ≤
      Fin.rev ⟨1, Nat.succ_lt_succ B.one_le⟩ := by
    simp only [Fin.le_def, Fin.val_rev]
    omega
  have hant := B.jacobiEig_antitone hle
  rw [hrev, ← secondJacobiEig_def] at hant
  linarith

/-- Every interior Jacobi eigenvalue (`0 < ℓ < n`) satisfies `|λ_ℓ| ≤ λ_1`. -/
theorem abs_jacobiEig_le_secondJacobiEig {ℓ : Fin (n + 1)}
    (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    |B.jacobiEig ℓ| ≤ B.secondJacobiEig := by
  rw [secondJacobiEig_def, abs_le]
  constructor
  · have hle : (⟨1, Nat.succ_lt_succ B.one_le⟩ : Fin (n + 1)) ≤ Fin.rev ℓ := by
      simp only [Fin.le_def, Fin.val_rev]
      have := ℓ.isLt
      omega
    have hant := B.jacobiEig_antitone hle
    rw [B.jacobiEig_rev] at hant
    linarith
  · exact B.jacobiEig_antitone (Fin.le_def.mpr hℓ0)

/-- Spectral denominator bound `(1 - λ_ℓ^2)⁻¹ ≤ (1 - λ_1^2)⁻¹` for every interior index
`0 < ℓ < n`. -/
theorem one_div_one_sub_jacobiEig_sq_le {ℓ : Fin (n + 1)}
    (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    1 / (1 - B.jacobiEig ℓ ^ 2) ≤ 1 / (1 - B.secondJacobiEig ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  have habs : |B.jacobiEig ℓ| ≤ B.secondJacobiEig :=
    B.abs_jacobiEig_le_secondJacobiEig hℓ0 hℓn
  have hsq : B.jacobiEig ℓ ^ 2 ≤ B.secondJacobiEig ^ 2 := by
    rw [← sq_abs (B.jacobiEig ℓ)]
    exact sq_le_sq' (by linarith [abs_nonneg (B.jacobiEig ℓ)]) habs
  have hpos1 : 0 < 1 - B.secondJacobiEig ^ 2 := by
    have hlt : B.secondJacobiEig < 1 := B.secondJacobiEig_lt_one
    have hnn : 0 ≤ B.secondJacobiEig := B.secondJacobiEig_nonneg_of_two_le hn2
    nlinarith
  exact one_div_le_one_div_of_le hpos1 (by linarith)

/-- Vanishing `F̄_n^C(x) = 0` for `x < 0`. -/
theorem ctqwCDF_of_lt_zero {x : ℝ} (hx : x < 0) : B.ctqwCDF x = 0 := by
  rw [B.ctqwCDF_eq_sum x]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  have hnn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
  linarith

/-- Saturation `F̄_n^C(x) = 1` for `n ≤ x`. -/
theorem ctqwCDF_of_ge_nat {x : ℝ} (hx : (n : ℝ) ≤ x) : B.ctqwCDF x = 1 := by
  rw [B.ctqwCDF_eq_sum x]
  have hall : (Finset.univ.filter fun j : Fin (n + 1) ↦ (j.1 : ℝ) ≤ x) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hj : (j.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    linarith
  rw [hall, B.sum_ctqwTimeAvg_eq_one]

/-- Floor invariance `F̄_n^C(y) = F̄_n^C(⌊y⌋₊)` for nonnegative `y : ℝ`. -/
theorem ctqwCDF_eq_ctqwCDF_floor {y : ℝ} (hy : 0 ≤ y) :
    B.ctqwCDF y = B.ctqwCDF (Nat.floor y : ℝ) := by
  rw [B.ctqwCDF_eq_sum y, B.ctqwCDF_eq_sum (Nat.floor y : ℝ)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_le]
  exact (Nat.le_floor_iff hy).symm

/-- Monotonicity of `B.ctqwCDF`. -/
theorem monotone_ctqwCDF : Monotone B.ctqwCDF := by
  intro x y hxy
  rw [B.ctqwCDF_def x, B.ctqwCDF_def y]
  exact ProbabilityTheory.monotone_cdf _ hxy

/-- Monotonicity of `B.dtqwCDF`. -/
theorem monotone_dtqwCDF : Monotone B.dtqwCDF := by
  intro x y hxy
  rw [B.dtqwCDF_def x, B.dtqwCDF_def y]
  exact ProbabilityTheory.monotone_cdf _ hxy

/-- Rescaled vertex position `j ↦ (j : ℝ) / (n : ℝ)` on `Fin (n + 1)`. -/
noncomputable def scaledPos (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (j : ℝ) / (n : ℝ)

/-- Definitional formula for `scaledPos`. -/
@[simp]
theorem scaledPos_apply (n : ℕ) (j : Fin (n + 1)) :
    scaledPos n j = (j : ℝ) / (n : ℝ) := by
  rw [scaledPos]

/-- Measurability of `scaledPos n`. -/
theorem measurable_scaledPos (n : ℕ) : Measurable (scaledPos n) :=
  measurable_of_finite _

/-- Cumulative distribution of `X̄_n^C / n` equals `F̄_n^C(n * x)` for all `x : ℝ`. -/
theorem cdf_map_ctqwPMF_scaledPos (x : ℝ) :
    ProbabilityTheory.cdf (B.ctqwPMF.toMeasure.map (scaledPos n)) x = B.ctqwCDF (n * x) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr B.pos_n
  have hmeas : Measurable (scaledPos n) := measurable_scaledPos n
  rw [Measure.cdf_map B.ctqwPMF.toMeasure (scaledPos n) hmeas.aemeasurable x,
    B.ctqwCDF_eq_sum (n * x), Measure.real, PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_Iic, scaledPos_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (j : ℝ) / (n : ℝ) ≤ x ↔ (j : ℝ) ≤ (n : ℝ) * x := by
      rw [div_le_iff₀ hn_pos, mul_comm]
    simp only [hiff]
    split_ifs
    · exact B.ctqwPMF_toReal j
    · exact ENNReal.toReal_zero
  · intro j _
    simp only [Set.indicator_apply]
    split_ifs
    · exact B.ctqwPMF.apply_ne_top j
    · exact ENNReal.zero_ne_top

/-- Cumulative distribution of `X̄_n^D / n` equals `F̄_n^D(n * x)` for all `x : ℝ`. -/
theorem cdf_map_dtqwPMF_scaledPos (x : ℝ) :
    ProbabilityTheory.cdf (B.dtqwPMF.toMeasure.map (scaledPos n)) x = B.dtqwCDF (n * x) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr B.pos_n
  have hmeas : Measurable (scaledPos n) := measurable_scaledPos n
  rw [Measure.cdf_map B.dtqwPMF.toMeasure (scaledPos n) hmeas.aemeasurable x,
    B.dtqwCDF_eq_sum (n * x), Measure.real, PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_Iic, scaledPos_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (j : ℝ) / (n : ℝ) ≤ x ↔ (j : ℝ) ≤ (n : ℝ) * x := by
      rw [div_le_iff₀ hn_pos, mul_comm]
    simp only [hiff]
    split_ifs
    · exact B.dtqwPMF_toReal j
    · exact ENNReal.toReal_zero
  · intro j _
    simp only [Set.indicator_apply]
    split_ifs
    · exact B.dtqwPMF.apply_ne_top j
    · exact ENNReal.zero_ne_top

/-- One-step left difference `F̄_n^C(y) - F̄_n^C(y - 1) = p̄_C(⌊y⌋₊)` for `0 ≤ y < n`. -/
theorem ctqwCDF_sub_ctqwCDF_sub_one {y : ℝ} (hy0 : 0 ≤ y) (hyn : y < (n : ℝ)) :
    B.ctqwCDF y - B.ctqwCDF (y - 1) =
      B.ctqwTimeAvg ⟨Nat.floor y, Nat.lt_succ_of_le (Nat.floor_lt hy0 |>.mpr hyn).le⟩ := by
  let k : ℕ := Nat.floor y
  have hk_lt : k < n := (Nat.floor_lt hy0).mpr hyn
  let km : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk_lt.le⟩
  rw [B.ctqwCDF_eq_sum y, B.ctqwCDF_eq_sum (y - 1)]
  have hset : (Finset.univ.filter fun j : Fin (n + 1) ↦ (j.1 : ℝ) ≤ y) =
      insert km (Finset.univ.filter fun j : Fin (n + 1) ↦ (j.1 : ℝ) ≤ y - 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, km]
    constructor
    · intro hjy
      have hjk : j.1 ≤ k := Nat.le_floor hjy
      rcases eq_or_lt_of_le hjk with hjk_eq | hlt
      · exact Or.inl hjk_eq
      · right
        have hsucc : ((j.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
        have hky : (k : ℝ) ≤ y := Nat.floor_le hy0
        push_cast at hsucc
        linarith
    · rintro (hjk_eq | hj1)
      · rw [hjk_eq]
        exact Nat.floor_le hy0
      · linarith
  have hnotmem : km ∉ Finset.univ.filter (fun j : Fin (n + 1) ↦ (j.1 : ℝ) ≤ y - 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, km, not_le]
    have hlt1 : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
    linarith
  rw [hset, Finset.sum_insert hnotmem]
  ring

/-- One-step right difference `F̄_n^C(y + 1) - F̄_n^C(y) = p̄_C(⌊y⌋₊ + 1)` for `0 ≤ y < n`. -/
theorem ctqwCDF_add_one_sub_ctqwCDF {y : ℝ} (hy0 : 0 ≤ y) (hyn : y < (n : ℝ)) :
    B.ctqwCDF (y + 1) - B.ctqwCDF y =
      B.ctqwTimeAvg ⟨Nat.floor y + 1, Nat.succ_lt_succ ((Nat.floor_lt hy0).mpr hyn)⟩ := by
  have hy1 : 0 ≤ y + 1 := by linarith
  have hk1 : Nat.floor (y + 1) = Nat.floor y + 1 := Nat.floor_add_one hy0
  rw [B.ctqwCDF_eq_ctqwCDF_floor hy1, B.ctqwCDF_eq_ctqwCDF_floor hy0, hk1]
  let k := Nat.floor y
  have hk_lt : k < n := (Nat.floor_lt hy0).mpr hyn
  rw [B.ctqwCDF_nat_eq_sum hk_lt, B.ctqwCDF_nat_eq_sum hk_lt.le]
  let m : Fin (n + 1) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
  have hset : (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 ≤ k + 1) =
      insert m (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 ≤ k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, m]
    omega
  have hnotmem : m ∉ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 ≤ k) := by
    simp [m]
  rw [hset, Finset.sum_insert hnotmem]
  ring

end SecondEigenvalueAndScaledCDF

end BirthDeathChain

section ScalingLimitProof

open BirthDeathChain

/-- The sequence `n ↦ (B n).secondJacobiEig` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_secondJacobiEig (B : (n : ℕ+) → BirthDeathChain n) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ+ ↦ (B n).secondJacobiEig) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (B n).secondJacobiEig_le_one)⟩

/-- The sequence `n ↦ (B n).secondJacobiEig` is cobounded along `Filter.atTop` (bounded below by
`-1`). -/
theorem isCoboundedUnder_secondJacobiEig (B : (n : ℕ+) → BirthDeathChain n) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ+ ↦ (B n).secondJacobiEig) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall fun n ↦ (B n).neg_one_le_secondJacobiEig)

/-- Explicit eventual-upper-bound characterization of the spectral gap hypothesis
`limsup_{n→∞} λ_1 < 1`. -/
theorem limsup_secondJacobiEig_lt_one_iff (B : (n : ℕ+) → BirthDeathChain n) :
    Filter.limsup (fun n : ℕ+ ↦ (B n).secondJacobiEig) Filter.atTop < 1 ↔
      ∃ γ < 1, ∀ᶠ n : ℕ+ in Filter.atTop, (B n).secondJacobiEig ≤ γ := by
  constructor
  · intro hlt
    obtain ⟨γ, hlimsup_lt, hγ1⟩ := exists_between hlt
    exact ⟨γ, hγ1, (Filter.eventually_lt_of_limsup_lt hlimsup_lt
      (isBoundedUnder_secondJacobiEig B)).mono fun _ h ↦ h.le⟩
  · rintro ⟨γ, hγ1, hγ⟩
    exact lt_of_le_of_lt
      (Filter.limsup_le_of_le (isCoboundedUnder_secondJacobiEig B) hγ) hγ1

private theorem tendsto_monotone_eval_of_continuousAt {ι : Type*} {l : Filter ι}
    {Fn : ι → ℝ → ℝ} (hmono : ∀ i, Monotone (Fn i))
    (F : StieltjesFunction ℝ)
    (hconv : ∀ y, ContinuousAt F y → Filter.Tendsto (fun i ↦ Fn i y) l (𝓝 (F y)))
    {x : ℝ} (hx : ContinuousAt F x)
    {yn : ι → ℝ} (hyn : Filter.Tendsto yn l (𝓝 x)) :
    Filter.Tendsto (fun i ↦ Fn i (yn i)) l (𝓝 (F x)) := by
  have hdense : Dense {z : ℝ | ContinuousAt F z} := by
    have hc := F.mono.countable_not_continuousAt.dense_compl ℝ
    convert hc using 1
    ext z
    simp
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hx ((F x - a) / 2) (by linarith)
    have hne : (Set.Ioo (x - δ) x ∩ {z : ℝ | ContinuousAt F z}).Nonempty :=
      hdense.inter_open_nonempty (Set.Ioo (x - δ) x) isOpen_Ioo
        ⟨x - δ / 2, by constructor <;> linarith⟩
    rcases hne with ⟨z, ⟨hzx_lo, hzx_hi⟩, hz_cont⟩
    have hFz : a < F z := by
      have hdist : |F z - F x| < (F x - a) / 2 := by
        simpa [Real.dist_eq] using hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      linarith [(abs_lt.mp hdist).1]
    filter_upwards [(tendsto_order.1 hyn).1 z hzx_hi,
      (tendsto_order.1 (hconv z hz_cont)).1 a hFz] with i hzy hFna
    exact hFna.trans_le (hmono i hzy.le)
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hx ((b - F x) / 2) (by linarith)
    have hne : (Set.Ioo x (x + δ) ∩ {z : ℝ | ContinuousAt F z}).Nonempty :=
      hdense.inter_open_nonempty (Set.Ioo x (x + δ)) isOpen_Ioo
        ⟨x + δ / 2, by constructor <;> linarith⟩
    rcases hne with ⟨z, ⟨hzx_lo, hzx_hi⟩, hz_cont⟩
    have hFz : F z < b := by
      have hdist : |F z - F x| < (b - F x) / 2 := by
        simpa [Real.dist_eq] using hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      linarith [(abs_lt.mp hdist).2]
    filter_upwards [(tendsto_order.1 hyn).2 z hzx_lo,
      (tendsto_order.1 (hconv z hz_cont)).2 b hFz] with i hyz hFnb
    exact (hmono i hyz.le).trans_lt hFnb

/-- Equation `(4.1)` and Equation `(4.2)`: at
every continuity point `x ≥ 0` of the limiting CDF `F̄`, `F̄_n^C(⌊nx⌋₊) → F̄(x)`. -/
theorem tendsto_ctqwCDF_floor_of_continuousAt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : (n : ℕ+) → BirthDeathChain n) (Xbar : Ω → ℝ)
    (hC : MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
      (fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure) μ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : ContinuousAt (ProbabilityTheory.cdf (μ.map Xbar)) x) :
    Filter.Tendsto
      (fun n : ℕ+ ↦ (B n).ctqwCDF (Nat.floor ((n : ℝ) * x) : ℝ))
      Filter.atTop
      (𝓝 (ProbabilityTheory.cdf (μ.map Xbar) x)) := by
  have h1 := hC.tendsto_cdf_of_continuousAt hx
  refine h1.congr fun n ↦ ?_
  rw [cdf_map_ctqwPMF_scaledPos,
    (B n).ctqwCDF_eq_ctqwCDF_floor (mul_nonneg (Nat.cast_nonneg _) hx0)]

private theorem tendsto_inv_pnat :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) := by
  have hsub : Filter.Tendsto (Subtype.val : ℕ+ → ℕ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 1, by positivity⟩, fun a ha ↦ le_trans (le_max_left b 1) ha⟩
  exact tendsto_one_div_atTop_nhds_zero_nat.comp hsub

private theorem tendsto_ctqwCDF_shifted
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : (n : ℕ+) → BirthDeathChain n) (Xbar : Ω → ℝ)
    (hC : MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
      (fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure) μ)
    {x : ℝ} (hx : ContinuousAt (ProbabilityTheory.cdf (μ.map Xbar)) x) (δ : ℝ) :
    Filter.Tendsto
      (fun n : ℕ+ ↦ (B n).ctqwCDF ((n : ℝ) * x + δ))
      Filter.atTop
      (𝓝 (ProbabilityTheory.cdf (μ.map Xbar) x)) := by
  let F := ProbabilityTheory.cdf (μ.map Xbar)
  let Fn : ℕ+ → ℝ → ℝ := fun n y ↦ (B n).ctqwCDF ((n : ℝ) * y)
  have hmono : ∀ n : ℕ+, Monotone (Fn n) := fun n a b hab ↦
    (B n).monotone_ctqwCDF (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _))
  have hconv : ∀ y, ContinuousAt F y →
      Filter.Tendsto (fun n ↦ Fn n y) Filter.atTop (𝓝 (F y)) := fun y hy ↦ by
    simpa only [Fn, cdf_map_ctqwPMF_scaledPos] using hC.tendsto_cdf_of_continuousAt hy
  have h_shift : Filter.Tendsto (fun n : ℕ+ ↦ x + δ * (1 / (n : ℝ))) Filter.atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_pnat.const_mul δ)
  refine (tendsto_monotone_eval_of_continuousAt hmono F hconv hx h_shift).congr fun n ↦ ?_
  have hn_ne : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  dsimp only [Fn]
  congr 1
  field_simp [hn_ne]

/-- First limit in Equation `(4.4)`: for `0 ≤ x < 1` at which `F̄` is
continuous, `∑_{1 ≤ ℓ < n} v_ℓ(⌊nx⌋₊)^2 v_ℓ(0)^2 → 0` as `n → ∞`. -/
theorem tendsto_interior_spectral_floor_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : (n : ℕ+) → BirthDeathChain n) (Xbar : Ω → ℝ)
    (hC : MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
      (fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure) μ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hx : ContinuousAt (ProbabilityTheory.cdf (μ.map Xbar)) x) :
    Filter.Tendsto
      (fun n : ℕ+ ↦
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (B n).jacobiEigVec ℓ
              ⟨Nat.floor ((n : ℝ) * x),
                Nat.lt_succ_of_le ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx0)).mpr
                  (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr n.pos])).le⟩ ^ 2 *
            (B n).jacobiEigVec ℓ 0 ^ 2)
      Filter.atTop (𝓝 0) := by
  have hdiff : Filter.Tendsto
      (fun n : ℕ+ ↦ (B n).ctqwCDF ((n : ℝ) * x + 0) - (B n).ctqwCDF ((n : ℝ) * x + (-1)))
      Filter.atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_ctqwCDF_shifted B Xbar hC hx 0).sub (tendsto_ctqwCDF_shifted B Xbar hC hx (-1))
  have hp_tendsto := hdiff.congr fun n ↦ by
    simpa only [add_zero, ← sub_eq_add_neg] using
      (B n).ctqwCDF_sub_ctqwCDF_sub_one (mul_nonneg (Nat.cast_nonneg _) hx0)
        (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr n.pos])
  refine squeeze_zero
    (fun n ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun n ↦ ?_) hp_tendsto
  rw [(B n).ctqwTimeAvg_eq_sum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Second limit in Equation `(4.4)`: for `0 ≤ x < 1` at which `F̄` is
continuous, `∑_{1 ≤ ℓ < n} v_ℓ(⌊nx⌋₊ + 1)^2 v_ℓ(0)^2 → 0` as `n → ∞`. -/
theorem tendsto_interior_spectral_floor_succ_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : (n : ℕ+) → BirthDeathChain n) (Xbar : Ω → ℝ)
    (hC : MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
      (fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure) μ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hx : ContinuousAt (ProbabilityTheory.cdf (μ.map Xbar)) x) :
    Filter.Tendsto
      (fun n : ℕ+ ↦
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (B n).jacobiEigVec ℓ
              ⟨Nat.floor ((n : ℝ) * x) + 1,
                Nat.succ_lt_succ ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx0)).mpr
                  (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr n.pos]))⟩ ^ 2 *
            (B n).jacobiEigVec ℓ 0 ^ 2)
      Filter.atTop (𝓝 0) := by
  have hdiff : Filter.Tendsto
      (fun n : ℕ+ ↦ (B n).ctqwCDF ((n : ℝ) * x + 1) - (B n).ctqwCDF ((n : ℝ) * x + 0))
      Filter.atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_ctqwCDF_shifted B Xbar hC hx 1).sub (tendsto_ctqwCDF_shifted B Xbar hC hx 0)
  have hp_tendsto := hdiff.congr fun n ↦ by
    simpa only [add_zero] using
      (B n).ctqwCDF_add_one_sub_ctqwCDF (mul_nonneg (Nat.cast_nonneg _) hx0)
        (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr n.pos])
  refine squeeze_zero
    (fun n ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun n ↦ ?_) hp_tendsto
  rw [(B n).ctqwTimeAvg_eq_sum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem tendsto_weighted_of_unweighted
    (B : (n : ℕ+) → BirthDeathChain n)
    (j : ∀ n : ℕ+, Fin ((n : ℕ) + 1))
    (hgap : Filter.limsup (fun n : ℕ+ ↦ (B n).secondJacobiEig) Filter.atTop < 1)
    (hunw : Filter.Tendsto
      (fun n : ℕ+ ↦
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (B n).jacobiEigVec ℓ (j n) ^ 2 * (B n).jacobiEigVec ℓ 0 ^ 2)
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun n : ℕ+ ↦
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
            (B n).jacobiEigVec ℓ (j n) ^ 2 * (B n).jacobiEigVec ℓ 0 ^ 2)
      Filter.atTop (𝓝 0) := by
  obtain ⟨γ₀, hγ₀, hev⟩ := (limsup_secondJacobiEig_lt_one_iff B).mp hgap
  let γ : ℝ := max γ₀ 0
  have hγ_nn : 0 ≤ γ := le_max_right γ₀ 0
  have hγ_lt : γ < 1 := max_lt hγ₀ zero_lt_one
  have hpos_denom : 0 < 1 - γ ^ 2 := by nlinarith
  let C : ℝ := 1 / (1 - γ ^ 2)
  have hev2 : ∀ᶠ n : ℕ+ in Filter.atTop, (2 : ℕ+) ≤ n := Filter.eventually_ge_atTop 2
  have hupper : Filter.Tendsto
      (fun n : ℕ+ ↦
        C * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (B n).jacobiEigVec ℓ (j n) ^ 2 * (B n).jacobiEigVec ℓ 0 ^ 2)
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hunw.const_mul C
  refine squeeze_zero' ?_ ?_ hupper
  · refine Filter.Eventually.of_forall fun n ↦ Finset.sum_nonneg fun ℓ hℓ ↦ ?_
    rw [Finset.mem_filter] at hℓ
    have hpos := (B n).one_sub_jacobiEig_sq_pos hℓ.2.1 hℓ.2.2
    exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hpos.le) (sq_nonneg _)) (sq_nonneg _)
  · filter_upwards [hev, hev2] with n hn_gap hn2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [Finset.mem_filter] at hℓ
    have hn2' : 2 ≤ (n : ℕ) := hn2
    have hnn1 : 0 ≤ (B n).secondJacobiEig := (B n).secondJacobiEig_nonneg_of_two_le hn2'
    have hleγ : (B n).secondJacobiEig ≤ γ := hn_gap.trans (le_max_left γ₀ 0)
    have hsq : (B n).secondJacobiEig ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith) hleγ
    have hpos1 : 0 < 1 - (B n).secondJacobiEig ^ 2 := by
      have hlt1 := (B n).secondJacobiEig_lt_one
      nlinarith
    have hC_le : 1 / (1 - (B n).jacobiEig ℓ ^ 2) ≤ C :=
      ((B n).one_div_one_sub_jacobiEig_sq_le hℓ.2.1 hℓ.2.2).trans
        (one_div_le_one_div_of_le hpos_denom (by linarith))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hC_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- First limit in Equation `(4.3)`: under the spectral gap hypothesis
`limsup_{n→∞} λ_1 < 1`, for `0 ≤ x < 1` at which `F̄` is continuous,
`∑_{1 ≤ ℓ < n} (1 - λ_ℓ^2)⁻¹ v_ℓ(⌊nx⌋₊)^2 v_ℓ(0)^2 → 0`. -/
theorem tendsto_weighted_spectral_floor_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : (n : ℕ+) → BirthDeathChain n) (Xbar : Ω → ℝ)
    (hgap : Filter.limsup (fun n : ℕ+ ↦ (B n).secondJacobiEig) Filter.atTop < 1)
    (hC : MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
      (fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure) μ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hx : ContinuousAt (ProbabilityTheory.cdf (μ.map Xbar)) x) :
    Filter.Tendsto
      (fun n : ℕ+ ↦
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
            (B n).jacobiEigVec ℓ
              ⟨Nat.floor ((n : ℝ) * x),
                Nat.lt_succ_of_le ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx0)).mpr
                  (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr n.pos])).le⟩ ^ 2 *
            (B n).jacobiEigVec ℓ 0 ^ 2)
      Filter.atTop (𝓝 0) :=
  tendsto_weighted_of_unweighted B _ hgap
    (tendsto_interior_spectral_floor_eq_zero B Xbar hC hx0 hx1 hx)

/-- Second limit in Equation `(4.3)`: under the spectral gap hypothesis
`limsup_{n→∞} λ_1 < 1`, for `0 ≤ x < 1` at which `F̄` is continuous,
`∑_{1 ≤ ℓ < n} (1 - λ_ℓ^2)⁻¹ v_ℓ(⌊nx⌋₊ + 1)^2 v_ℓ(0)^2 → 0`. -/
theorem tendsto_weighted_spectral_floor_succ_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : (n : ℕ+) → BirthDeathChain n) (Xbar : Ω → ℝ)
    (hgap : Filter.limsup (fun n : ℕ+ ↦ (B n).secondJacobiEig) Filter.atTop < 1)
    (hC : MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
      (fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure) μ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hx : ContinuousAt (ProbabilityTheory.cdf (μ.map Xbar)) x) :
    Filter.Tendsto
      (fun n : ℕ+ ↦
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
            (B n).jacobiEigVec ℓ
              ⟨Nat.floor ((n : ℝ) * x) + 1,
                Nat.succ_lt_succ ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx0)).mpr
                  (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr n.pos]))⟩ ^ 2 *
            (B n).jacobiEigVec ℓ 0 ^ 2)
      Filter.atTop (𝓝 0) :=
  tendsto_weighted_of_unweighted B _ hgap
    (tendsto_interior_spectral_floor_succ_eq_zero B Xbar hC hx0 hx1 hx)

/-- Main scaling-limit theorem: if the Jacobi matrices `B n` satisfy
the spectral gap condition `limsup_{n→∞} λ_1 < 1`, then weak convergence of the rescaled CTQW
time-averaged position `X̄_n^C / n` to `Xbar` implies weak convergence of the rescaled Szegedy walk
time-averaged position `X̄_n^D / n` to the same limiting random variable `Xbar`. -/
theorem tendstoInDistribution_dtqw_of_ctqw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : (n : ℕ+) → BirthDeathChain n)
    (Xbar : Ω → ℝ)
    (hgap : Filter.limsup (fun n : ℕ+ ↦ (B n).secondJacobiEig) Filter.atTop < 1)
    (hC : MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
      (fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure) μ) :
    MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
      (fun n : ℕ+ ↦ (B n).dtqwPMF.toMeasure) μ := by
  rw [MeasureTheory.tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf
    (X := fun n : ℕ+ ↦ scaledPos n) (l := Filter.atTop)
    (μ := fun n : ℕ+ ↦ (B n).dtqwPMF.toMeasure)
    (fun n : ℕ+ ↦ (measurable_scaledPos n).aemeasurable) hC.aemeasurable_limit]
  intro x hx
  have hC_cdf := hC.tendsto_cdf_of_continuousAt hx
  by_cases hx0 : x < 0
  · refine hC_cdf.congr fun n ↦ ?_
    have hnx : ((n : ℕ) : ℝ) * x < 0 :=
      mul_neg_of_pos_of_neg (Nat.cast_pos.mpr n.pos) hx0
    rw [cdf_map_ctqwPMF_scaledPos, cdf_map_dtqwPMF_scaledPos,
      (B n).ctqwCDF_of_lt_zero hnx, (B n).dtqwCDF_of_lt_zero hnx]
  · push Not at hx0
    by_cases hx1 : 1 ≤ x
    · refine hC_cdf.congr fun n ↦ ?_
      have hnx : ((n : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) * x :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hx1
      rw [cdf_map_ctqwPMF_scaledPos, cdf_map_dtqwPMF_scaledPos,
        (B n).ctqwCDF_of_ge_nat hnx, (B n).dtqwCDF_of_ge_nat hnx]
    · push Not at hx1
      have hfloorC := tendsto_ctqwCDF_floor_of_continuousAt B Xbar hC hx0 hx
      have hw0 := tendsto_weighted_spectral_floor_eq_zero B Xbar hgap hC hx0 hx1 hx
      have hw1 := tendsto_weighted_spectral_floor_succ_eq_zero B Xbar hgap hC hx0 hx1 hx
      have hw01 := hw0.add hw1
      rw [add_zero] at hw01
      let k0 : ∀ n : ℕ+, Fin ((n : ℕ) + 1) := fun n ↦
        ⟨Nat.floor ((n : ℝ) * x),
          Nat.lt_succ_of_le ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx0)).mpr
            (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr n.pos])).le⟩
      let k1 : ∀ n : ℕ+, Fin ((n : ℕ) + 1) := fun n ↦
        ⟨Nat.floor ((n : ℝ) * x) + 1,
          Nat.succ_lt_succ ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx0)).mpr
            (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr n.pos]))⟩
      have hrem : Filter.Tendsto
          (fun n : ℕ+ ↦
            (1 / 2 : ℝ) *
              ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
                (1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
                  (-(B n).pR (k0 n) * (B n).jacobiEigVec ℓ (k0 n) ^ 2 +
                    (B n).pL (k1 n) * (B n).jacobiEigVec ℓ (k1 n) ^ 2) *
                  (B n).jacobiEigVec ℓ 0 ^ 2)
          Filter.atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hw01
        let k0 : Fin ((n : ℕ) + 1) := k0 n
        let k1 : Fin ((n : ℕ) + 1) := k1 n
        rw [Real.norm_eq_abs, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        calc (1 / 2 : ℝ) *
              |∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
                (1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
                  (-(B n).pR k0 * (B n).jacobiEigVec ℓ k0 ^ 2 +
                    (B n).pL k1 * (B n).jacobiEigVec ℓ k1 ^ 2) *
                  (B n).jacobiEigVec ℓ 0 ^ 2|
            ≤ 1 *
              ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
                |(1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
                  (-(B n).pR k0 * (B n).jacobiEigVec ℓ k0 ^ 2 +
                    (B n).pL k1 * (B n).jacobiEigVec ℓ k1 ^ 2) *
                  (B n).jacobiEigVec ℓ 0 ^ 2| := by
              gcongr
              · norm_num
              · exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
                ((1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
                    (B n).jacobiEigVec ℓ k0 ^ 2 * (B n).jacobiEigVec ℓ 0 ^ 2 +
                  (1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
                    (B n).jacobiEigVec ℓ k1 ^ 2 * (B n).jacobiEigVec ℓ 0 ^ 2) := by
              rw [one_mul]
              refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
              rw [Finset.mem_filter] at hℓ
              have hpos : 0 ≤ 1 / (1 - (B n).jacobiEig ℓ ^ 2) :=
                one_div_nonneg.mpr ((B n).one_sub_jacobiEig_sq_pos hℓ.2.1 hℓ.2.2).le
              have hpR0 := (B n).right_nonneg k0
              have hpR1 := (B n).right_le_one k0
              have hpL0 := (B n).left_nonneg k1
              have hpL1 := (B n).left_le_one k1
              have hmid :
                  |-(B n).pR k0 * (B n).jacobiEigVec ℓ k0 ^ 2 +
                      (B n).pL k1 * (B n).jacobiEigVec ℓ k1 ^ 2| ≤
                    (B n).jacobiEigVec ℓ k0 ^ 2 + (B n).jacobiEigVec ℓ k1 ^ 2 := by
                have h1 : (B n).pR k0 * (B n).jacobiEigVec ℓ k0 ^ 2 ≤
                    1 * (B n).jacobiEigVec ℓ k0 ^ 2 :=
                  mul_le_mul_of_nonneg_right hpR1 (sq_nonneg _)
                have h2 : (B n).pL k1 * (B n).jacobiEigVec ℓ k1 ^ 2 ≤
                    1 * (B n).jacobiEigVec ℓ k1 ^ 2 :=
                  mul_le_mul_of_nonneg_right hpL1 (sq_nonneg _)
                have h3 : 0 ≤ (B n).pR k0 * (B n).jacobiEigVec ℓ k0 ^ 2 :=
                  mul_nonneg hpR0 (sq_nonneg _)
                have h4 : 0 ≤ (B n).pL k1 * (B n).jacobiEigVec ℓ k1 ^ 2 :=
                  mul_nonneg hpL0 (sq_nonneg _)
                rw [abs_le]
                constructor <;> linarith
              rw [abs_mul, abs_mul, abs_of_nonneg hpos,
                abs_of_nonneg (sq_nonneg ((B n).jacobiEigVec ℓ 0))]
              calc 1 / (1 - (B n).jacobiEig ℓ ^ 2) *
                    |-(B n).pR k0 * (B n).jacobiEigVec ℓ k0 ^ 2 +
                        (B n).pL k1 * (B n).jacobiEigVec ℓ k1 ^ 2| *
                    (B n).jacobiEigVec ℓ 0 ^ 2
                  ≤ 1 / (1 - (B n).jacobiEig ℓ ^ 2) *
                      ((B n).jacobiEigVec ℓ k0 ^ 2 + (B n).jacobiEigVec ℓ k1 ^ 2) *
                      (B n).jacobiEigVec ℓ 0 ^ 2 :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hmid hpos) (sq_nonneg _)
                _ = 1 / (1 - (B n).jacobiEig ℓ ^ 2) *
                      (B n).jacobiEigVec ℓ k0 ^ 2 * (B n).jacobiEigVec ℓ 0 ^ 2 +
                    1 / (1 - (B n).jacobiEig ℓ ^ 2) *
                      (B n).jacobiEigVec ℓ k1 ^ 2 * (B n).jacobiEigVec ℓ 0 ^ 2 := by ring
          _ = (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
                (1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
                  (B n).jacobiEigVec ℓ k0 ^ 2 * (B n).jacobiEigVec ℓ 0 ^ 2) +
              (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin ((n : ℕ) + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
                (1 / (1 - (B n).jacobiEig ℓ ^ 2)) *
                  (B n).jacobiEigVec ℓ k1 ^ 2 * (B n).jacobiEigVec ℓ 0 ^ 2) :=
              Finset.sum_add_distrib
      have hsum := hfloorC.add hrem
      have hnhds : 𝓝 (ProbabilityTheory.cdf (μ.map Xbar) x + 0) =
          𝓝 (ProbabilityTheory.cdf (μ.map Xbar) x) := by rw [add_zero]
      rw [hnhds] at hsum
      refine hsum.congr fun n ↦ ?_
      have hk_lt : Nat.floor ((n : ℝ) * x) < (n : ℕ) :=
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx0)).mpr
          (by nlinarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr n.pos])
      rw [cdf_map_dtqwPMF_scaledPos,
        (B n).dtqwCDF_eq_dtqwCDF_floor (mul_nonneg (Nat.cast_nonneg _) hx0),
        (B n).dtqwCDF_nat_eq_ctqwCDF_add hk_lt]

/-- Random-variable form of Theorem 4.1 on arbitrary probability
spaces: if `XC n : ΩC n → Fin (n + 1)` has law `(B n).ctqwPMF.toMeasure` and
`XD n : ΩD n → Fin (n + 1)` has law `(B n).dtqwPMF.toMeasure`, then under
`limsup_{n→∞} λ_1 < 1`, weak convergence of `(XC n · : ℝ) / n` to `Xbar` implies weak convergence
of `(XD n · : ℝ) / n` to `Xbar`. -/
theorem tendstoInDistribution_dtqw_of_ctqw_rv
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ΩC ΩD : ℕ+ → Type*} [∀ n, MeasurableSpace (ΩC n)] [∀ n, MeasurableSpace (ΩD n)]
    {μC : (n : ℕ+) → Measure (ΩC n)} [∀ n, IsProbabilityMeasure (μC n)]
    {μD : (n : ℕ+) → Measure (ΩD n)} [∀ n, IsProbabilityMeasure (μD n)]
    (B : (n : ℕ+) → BirthDeathChain n)
    (XC : (n : ℕ+) → ΩC n → Fin ((n : ℕ) + 1))
    (XD : (n : ℕ+) → ΩD n → Fin ((n : ℕ) + 1))
    (Xbar : Ω → ℝ)
    (hXC_meas : ∀ n, AEMeasurable (XC n) (μC n))
    (hXD_meas : ∀ n, AEMeasurable (XD n) (μD n))
    (hXC_law : ∀ n, (μC n).map (XC n) = (B n).ctqwPMF.toMeasure)
    (hXD_law : ∀ n, (μD n).map (XD n) = (B n).dtqwPMF.toMeasure)
    (hgap : Filter.limsup (fun n : ℕ+ ↦ (B n).secondJacobiEig) Filter.atTop < 1)
    (hC : MeasureTheory.TendstoInDistribution
      (fun n ω ↦ (XC n ω : ℝ) / (n : ℝ)) Filter.atTop Xbar μC μ) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ (XD n ω : ℝ) / (n : ℝ)) Filter.atTop Xbar μD μ := by
  have hC_can : MeasureTheory.TendstoInDistribution
      (fun n : ℕ+ ↦ scaledPos n) Filter.atTop Xbar
      (fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure) μ := by
    rw [MeasureTheory.tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf
      (X := fun n : ℕ+ ↦ scaledPos n) (l := Filter.atTop)
      (μ := fun n : ℕ+ ↦ (B n).ctqwPMF.toMeasure)
      (fun n : ℕ+ ↦ (measurable_scaledPos n).aemeasurable) hC.aemeasurable_limit]
    intro x hx
    refine (hC.tendsto_cdf_of_continuousAt hx).congr fun n ↦ ?_
    have hmap : (μC n).map (fun ω ↦ (XC n ω : ℝ) / (n : ℝ)) =
        (B n).ctqwPMF.toMeasure.map (scaledPos n) := by
      rw [← hXC_law n, AEMeasurable.map_map_of_aemeasurable (measurable_scaledPos n).aemeasurable
        (hXC_meas n)]
      rfl
    rw [hmap]
  have hD_can := tendstoInDistribution_dtqw_of_ctqw B Xbar hgap hC_can
  rw [MeasureTheory.tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf
    (X := fun (n : ℕ+) ω ↦ (XD n ω : ℝ) / (n : ℝ)) (l := Filter.atTop) (μ := μD)
    (fun n : ℕ+ ↦ (measurable_scaledPos n).comp_aemeasurable (hXD_meas n)) hC.aemeasurable_limit]
  intro x hx
  refine (hD_can.tendsto_cdf_of_continuousAt hx).congr fun n ↦ ?_
  have hmap : (μD n).map (fun ω ↦ (XD n ω : ℝ) / (n : ℝ)) =
      (B n).dtqwPMF.toMeasure.map (scaledPos n) := by
    rw [← hXD_law n, AEMeasurable.map_map_of_aemeasurable (measurable_scaledPos n).aemeasurable
      (hXD_meas n)]
    rfl
  rw [hmap]

end ScalingLimitProof

end Papers.arxiv_2301_00283
