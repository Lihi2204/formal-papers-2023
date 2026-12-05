module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_02502/README.md.
-/

public import Papers.arxiv_2303_02502.DiscretizationTiling

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Oscillatory Exterior-Tail Counterexample Profile

Constructs the globally `C^∞` and globally bounded one-dimensional oscillatory-bump profile
`oscProfile` together with its finite truncations `oscTrunc` and tails `oscTail`, establishes
their Lipschitz and grid-point coincidence properties, and records the 1D tiling-tail integral
identities needed in `DiscretizationTailCounterexamples`.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  `\label{estT1}` (lines 1214–1257) and `\label{estT2}` (lines 1259–1294).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: One-Dimensional Tiling and Measure Helpers -/

private lemma volume_coord_eq_const_zero_tc (i : Fin 1) (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) {y | y i = c} = 0 := by
  let S : Set (Fin 1 → ℝ) := Set.pi Set.univ fun j ↦ if j = i then ({c} : Set ℝ) else Set.univ
  have hmeas : MeasurableSet S := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> [exact measurableSet_singleton c; exact MeasurableSet.univ]
  have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ)) ⁻¹' S = {y | y i = c} := by
    ext y; simp only [S, mem_preimage, mem_univ_pi, mem_ofPred_eq]
    exact ⟨fun h ↦ by simpa using h i, fun h j ↦ by split_ifs with hj <;> simp [hj, h]⟩
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage hmeas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma neg_preimage_gridCube_ae_eq_tc (h : ℝ) (α : Fin 1 → ℤ) :
    ((fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) ⁻¹' gridCube h (-α)) =ᵐ[volume]
      gridCube h α := by
  rw [ae_eq_set]; constructor
  · refine measure_mono_null (t := ⋃ i : Fin 1, {y | y i = h * (α i : ℝ) + h / 2}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero_tc i _)
    rcases hy with ⟨hA, hB⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hB; obtain ⟨i, hi⟩ := hB; have hiA := hA i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith) (hi (by linarith))⟩
  · refine measure_mono_null (t := ⋃ i : Fin 1, {y | y i = h * (α i : ℝ) - h / 2}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero_tc i _)
    rcases hy with ⟨hB, hA⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hA; obtain ⟨i, hi⟩ := hA; have hiB := hB i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith [hi (by linarith)]) hiB.1⟩

private lemma finset_biUnion_ae_eq_tc {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f g : ι → Set α} (hfg : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (⋃ i ∈ s, f i) =ᵐ[μ] (⋃ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact (hfg a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))

private lemma neg_preimage_compl_tilingBall_ae_eq_tc (h r : ℝ) :
    ((fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) ⁻¹' (tilingBall h r)ᶜ) =ᵐ[volume]
      (tilingBall h r)ᶜ := by
  have htiling_ae : ((fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) ⁻¹' tilingBall h r) =ᵐ[volume]
      tilingBall h r := by
    by_cases hh : 0 < h
    · have hmem_neg (α : Fin 1 → ℤ) :
          -α ∈ gridBallFinset (d := 1) h r ↔ α ∈ gridBallFinset (d := 1) h r := by
        simp [mem_gridBallFinset_iff hh]
      have hpre : (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) ⁻¹' tilingBall h r =
          ⋃ α ∈ gridBallFinset (d := 1) h r, (fun y ↦ -y) ⁻¹' gridCube h (-α) := by
        ext y; simp only [tilingBall_def, mem_preimage, mem_iUnion, exists_prop]
        exact ⟨fun ⟨β, hβ, hy⟩ ↦ ⟨-β, (hmem_neg _).mp (by simpa using hβ), by simpa using hy⟩,
          fun ⟨α, hα, hy⟩ ↦ ⟨-α, (hmem_neg α).mpr hα, hy⟩⟩
      rw [hpre, tilingBall_def]
      exact finset_biUnion_ae_eq_tc _ fun α _ ↦ neg_preimage_gridCube_ae_eq_tc h α
    · have hemp : gridBallFinset (d := 1) h r = ∅ := by simp [gridBallFinset_def, hh]
      simp [tilingBall_def, hemp]
  exact htiling_ae.compl

theorem norm_fin1_eq_abs_tc (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

theorem measureReal_Ico_fin1_tc (a b : ℝ) (hab : a ≤ b) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).real {y : EuclideanSpace ℝ (Fin 1) |
      a ≤ y 0 ∧ y 0 < b} = b - a := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | a ≤ y 0 ∧ y 0 < b}
  have hmeas : MeasurableSet S :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Ico
  have hpre : (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ⁻¹' S =
      Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ico a b) := by
    ext z; simp only [S, mem_preimage, mem_univ_pi, Fin.forall_fin_one, Set.mem_Ico]; rfl
  rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
    hmeas.nullMeasurableSet, hpre, Real.volume_pi_Ico]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hab)

/-! ### Section 2: Globally `C^∞ ∩ L^∞` Oscillatory Profile and Lipschitz Bounds -/

private def bump01 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth unit bump function supported in `(0, 1)` and identically `1` on `[1 / 4, 3 / 4]`. -/
def unitBump01 (t : ℝ) : ℝ := bump01 (t - 1 / 2)

private lemma unitBump01_contDiff : ContDiff ℝ (⊤ : ℕ∞) unitBump01 :=
  bump01.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma unitBump01_bounds (t : ℝ) : 0 ≤ unitBump01 t ∧ unitBump01 t ≤ 1 :=
  ⟨bump01.nonneg, bump01.le_one⟩

private lemma unitBump01_zero_of_notMem {t : ℝ} (ht : t ∉ Set.Ioo (0 : ℝ) 1) :
    unitBump01 t = 0 := by
  dsimp [unitBump01]
  apply bump01.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with h | h
  · rw [abs_of_nonpos (by linarith)]; change (1 / 2 : ℝ) ≤ _; linarith
  · rw [abs_of_nonneg (by linarith)]; change (1 / 2 : ℝ) ≤ _; linarith

theorem unitBump01_one_of_mem {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    unitBump01 t = 1 := by
  dsimp [unitBump01]
  apply bump01.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
  change -(1 / 4 : ℝ) ≤ _ ∧ _ ≤ (1 / 4 : ℝ)
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Spatial center `4 ^ (k + 1)` of the `k`-th disjoint oscillatory bump interval. -/
def oscCenter (k : ℕ) : ℝ := (4 : ℝ) ^ (k + 1)

theorem oscCenter_def (k : ℕ) : oscCenter k = (4 : ℝ) ^ (k + 1) := by rfl

/-- Dyadic oscillation frequency `2 ^ (6 * (k + 1) ^ 2)` on the `k`-th bump interval. -/
def oscFreq (k : ℕ) : ℝ := (2 : ℝ) ^ (6 * (k + 1) ^ 2)

theorem oscFreq_def (k : ℕ) : oscFreq k = (2 : ℝ) ^ (6 * (k + 1) ^ 2) := by rfl

/-- The `k`-th smooth oscillatory bump term supported on `(oscCenter k, oscCenter k + 1)`. -/
def oscTerm (k : ℕ) (t : ℝ) : ℝ :=
  unitBump01 (t - oscCenter k) * Real.sin (Real.pi * oscFreq k * t) ^ 2

theorem oscTerm_def (k : ℕ) (t : ℝ) :
    oscTerm k t = unitBump01 (t - oscCenter k) * Real.sin (Real.pi * oscFreq k * t) ^ 2 := by rfl

private lemma oscTerm_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (oscTerm k) :=
  (unitBump01_contDiff.comp (contDiff_id.sub contDiff_const)).mul
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)

private lemma oscTerm_bounds (k : ℕ) (t : ℝ) : 0 ≤ oscTerm k t ∧ oscTerm k t ≤ 1 := by
  have hb := unitBump01_bounds (t - oscCenter k)
  have hs : 0 ≤ Real.sin (Real.pi * oscFreq k * t) ^ 2 ∧
      Real.sin (Real.pi * oscFreq k * t) ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  exact ⟨mul_nonneg hb.1 hs.1, (mul_le_of_le_one_left hs.1 hb.2).trans hs.2⟩

theorem oscTerm_zero_of_notMem {k : ℕ} {t : ℝ}
    (ht : t ∉ Set.Ioo (oscCenter k) (oscCenter k + 1)) : oscTerm k t = 0 := by
  have hsub : t - oscCenter k ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦
    ht ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [oscTerm, unitBump01_zero_of_notMem hsub, zero_mul]

private lemma oscCenter_add_one_lt_succ (k : ℕ) : oscCenter k + 1 < oscCenter (k + 1) := by
  dsimp [oscCenter]
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_add_left 1 k)
  rw [pow_succ _ (k + 1)]; linarith [h4]

private lemma oscCenter_strictMono : StrictMono oscCenter :=
  fun _ _ h ↦ pow_lt_pow_right₀ (by norm_num) (by omega)

theorem oscIntervals_disjoint {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Set.Ioo (oscCenter j) (oscCenter j + 1))
      (Set.Ioo (oscCenter k) (oscCenter k + 1)) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  rw [Set.disjoint_left]; intro t htj htk
  have h1 : oscCenter j + 1 < oscCenter k :=
    (oscCenter_add_one_lt_succ j).trans_le (oscCenter_strictMono.monotone hlt)
  linarith [htj.2, htk.1]

/-- Globally `C^∞ ∩ L^∞` one-dimensional profile summing the disjoint oscillatory terms. -/
def oscProfile : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun z ↦ ∑' k : ℕ, oscTerm k (z 0)

theorem oscProfile_def (z : EuclideanSpace ℝ (Fin 1)) :
    oscProfile z = ∑' k : ℕ, oscTerm k (z 0) := by rfl

/-- Finite partial sum of the first `N` oscillatory bump terms in `oscProfile`. -/
def oscTrunc (N : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun z ↦ ∑ k ∈ Finset.range N, oscTerm k (z 0)

theorem oscTrunc_def (N : ℕ) (z : EuclideanSpace ℝ (Fin 1)) :
    oscTrunc N z = ∑ k ∈ Finset.range N, oscTerm k (z 0) := by rfl

/-- Remainder series `oscProfile - oscTrunc N` capturing bumps with index `k ≥ N`. -/
def oscTail (N : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun z ↦ ∑' k : ℕ, if N ≤ k then oscTerm k (z 0) else 0

theorem oscTail_def (N : ℕ) (z : EuclideanSpace ℝ (Fin 1)) :
    oscTail N z = ∑' k : ℕ, if N ≤ k then oscTerm k (z 0) else 0 := by rfl

private lemma oscTerm_eq_zero_of_lt_oscCenter {N k : ℕ} (hk : N ≤ k) {t : ℝ}
    (ht : t ≤ oscCenter N) : oscTerm k t = 0 :=
  oscTerm_zero_of_notMem fun h ↦ by
    have hle := oscCenter_strictMono.monotone hk
    linarith [h.1]

private lemma oscProfile_eq_oscTrunc_of_lt {N : ℕ} {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z 0 ≤ oscCenter N) : oscProfile z = oscTrunc N z := by
  dsimp [oscProfile, oscTrunc]
  exact tsum_eq_sum fun k hk ↦
    oscTerm_eq_zero_of_lt_oscCenter (not_lt.mp (Finset.mem_range.not.mp hk)) hz

theorem oscProfile_bounds (z : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ oscProfile z ∧ oscProfile z ≤ 1 := by
  dsimp [oscProfile]
  by_cases hex : ∃ k : ℕ, z 0 ∈ Set.Ioo (oscCenter k) (oscCenter k + 1)
  · obtain ⟨k₀, hk₀⟩ := hex
    have heq : (∑' k : ℕ, oscTerm k (z 0)) = oscTerm k₀ (z 0) :=
      tsum_eq_single k₀ fun k hk ↦
        oscTerm_zero_of_notMem fun h ↦ Set.disjoint_left.mp (oscIntervals_disjoint hk) h hk₀
    rw [heq]; exact oscTerm_bounds k₀ (z 0)
  · push Not at hex
    have h0 : ∀ k : ℕ, oscTerm k (z 0) = 0 := fun k ↦ oscTerm_zero_of_notMem (hex k)
    simp only [h0, tsum_zero]; exact ⟨le_rfl, zero_le_one⟩

theorem oscTrunc_bounds (N : ℕ) (z : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ oscTrunc N z ∧ oscTrunc N z ≤ 1 := by
  dsimp [oscTrunc]
  by_cases hex : ∃ k ∈ Finset.range N, z 0 ∈ Set.Ioo (oscCenter k) (oscCenter k + 1)
  · obtain ⟨k₀, hk₀_mem, hk₀⟩ := hex
    have heq : ∑ k ∈ Finset.range N, oscTerm k (z 0) = oscTerm k₀ (z 0) :=
      Finset.sum_eq_single k₀
        (fun k _ hk ↦ oscTerm_zero_of_notMem fun h ↦
          Set.disjoint_left.mp (oscIntervals_disjoint hk) h hk₀)
        (fun h ↦ False.elim (h hk₀_mem))
    rw [heq]; exact oscTerm_bounds k₀ (z 0)
  · push Not at hex
    have heq : ∑ k ∈ Finset.range N, oscTerm k (z 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ oscTerm_zero_of_notMem (hex k hk)
    rw [heq]; exact ⟨le_rfl, zero_le_one⟩

private lemma oscTrunc_contDiff (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (oscTrunc N) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hsum : oscTrunc N = fun w ↦ ∑ k ∈ Finset.range N, oscTerm k (L w) := rfl
  rw [hsum]
  exact ContDiff.sum fun k _ ↦ (oscTerm_contDiff k).comp L.contDiff

theorem oscProfile_contDiff : ContDiff ℝ (⊤ : ℕ∞) oscProfile := by
  rw [contDiff_iff_contDiffAt]; intro z
  let N : ℕ := ⌈max (z 0 + 1) 0⌉₊ + 1
  have hz_lt : z 0 + 1 < oscCenter N := by
    have h1 : z 0 + 1 ≤ (N : ℝ) :=
      (le_max_left (z 0 + 1) 0).trans ((Nat.le_ceil (max (z 0 + 1) 0)).trans
        (by exact_mod_cast Nat.le_succ ⌈max (z 0 + 1) 0⌉₊))
    have h2 : (N : ℝ) < (4 : ℝ) ^ (N + 1) := by
      have hpow : N < 2 ^ (2 * (N + 1)) := (by omega : N < 2 * (N + 1)).trans Nat.lt_two_pow_self
      have hcast : (N : ℝ) < ((2 ^ (2 * (N + 1)) : ℕ) : ℝ) := by exact_mod_cast hpow
      refine hcast.trans_eq ?_; push_cast; rw [pow_mul]; norm_num
    exact h1.trans_lt h2
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 < oscCenter N}
  have hU_open : IsOpen U :=
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0) continuous_const
  have hz_mem : z ∈ U := by change z 0 < oscCenter N; linarith
  have hev : oscProfile =ᶠ[𝓝 z] oscTrunc N := by
    filter_upwards [hU_open.mem_nhds hz_mem] with w hw
    exact oscProfile_eq_oscTrunc_of_lt (le_of_lt hw)
  exact (oscTrunc_contDiff N).contDiffAt.congr_of_eventuallyEq hev

theorem oscProfile_eq_zero_of_lt_four {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 ≤ 4) :
    oscProfile z = 0 := by
  have h0 : z 0 ≤ oscCenter 0 := by simpa [oscCenter] using hz
  rw [oscProfile_eq_oscTrunc_of_lt h0]
  simp [oscTrunc]

theorem oscProfile_eq_oscTrunc_split (N : ℕ) (z : EuclideanSpace ℝ (Fin 1)) :
    oscProfile z = oscTrunc N z + oscTail N z ∧
      (oscTrunc N z = 0 ∨ oscTail N z = 0) := by
  have hdisj_or : ∀ (f : ℕ → ℝ) (hf_supp : ∀ j k, j ≠ k → f j = 0 ∨ f k = 0),
      (∑' k : ℕ, f k) = (∑ k ∈ Finset.range N, f k) +
        (∑' k : ℕ, if N ≤ k then f k else 0) ∧
      ((∑ k ∈ Finset.range N, f k) = 0 ∨
        (∑' k : ℕ, if N ≤ k then f k else 0) = 0) := by
    intro f hsupp
    have hsplit : (∑' k : ℕ, f k) =
        (∑ k ∈ Finset.range N, f k) + ∑' k : ℕ, if N ≤ k then f k else 0 := by
      by_cases hex : ∃ k₀, f k₀ ≠ 0
      · obtain ⟨k₀, hk₀⟩ := hex
        have hall : ∀ k ≠ k₀, f k = 0 := fun k hk ↦ (hsupp k k₀ hk).resolve_right hk₀
        rw [tsum_eq_single k₀ hall]
        by_cases hk0N : k₀ < N
        · have h1 : ∑ k ∈ Finset.range N, f k = f k₀ :=
            Finset.sum_eq_single k₀ (fun k _ hk ↦ hall k hk)
              (fun h ↦ False.elim (h (Finset.mem_range.mpr hk0N)))
          have hzero : ∀ k, (if N ≤ k then f k else 0) = 0 := fun k ↦ by
            split_ifs with hNk
            · exact hall k (by omega)
            · rfl
          rw [h1, tsum_congr hzero, tsum_zero, add_zero]
        · have hNk0 : N ≤ k₀ := not_lt.mp hk0N
          have h1 : ∑ k ∈ Finset.range N, f k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ hall k (by have := Finset.mem_range.mp hk; omega)
          have h2 : (∑' k : ℕ, if N ≤ k then f k else 0) = f k₀ :=
            (tsum_eq_single k₀ fun k hk ↦ by
              split_ifs
              · exact hall k hk
              · rfl).trans (ite_eq_left hNk0)
          rw [h1, h2, zero_add]
      · push Not at hex; simp [hex]
    refine ⟨hsplit, ?_⟩
    by_cases hex : ∃ k₀, f k₀ ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hex
      have hall : ∀ k ≠ k₀, f k = 0 := fun k hk ↦ (hsupp k k₀ hk).resolve_right hk₀
      by_cases hk0N : k₀ < N
      · right
        have hzero : ∀ k, (if N ≤ k then f k else 0) = 0 := fun k ↦ by
          split_ifs with hNk
          · exact hall k (by omega)
          · rfl
        rw [tsum_congr hzero, tsum_zero]
      · left; exact Finset.sum_eq_zero fun k hk ↦
          hall k (by have := Finset.mem_range.mp hk; omega)
    · push Not at hex; left; simp [hex]
  refine hdisj_or (fun k ↦ oscTerm k (z 0)) fun j k hjk ↦ ?_
  by_cases hj : z 0 ∈ Set.Ioo (oscCenter j) (oscCenter j + 1)
  · right; exact oscTerm_zero_of_notMem fun hk ↦
      Set.disjoint_left.mp (oscIntervals_disjoint hjk) hj hk
  · left; exact oscTerm_zero_of_notMem hj

theorem oscProfile_rpow3_split (N : ℕ) (z : EuclideanSpace ℝ (Fin 1)) :
    oscProfile z ^ 3 = oscTrunc N z ^ 3 + oscTail N z ^ 3 := by
  obtain ⟨hadd, hzero⟩ := oscProfile_eq_oscTrunc_split N z
  rw [hadd]; rcases hzero with h0 | h0 <;> simp [h0]

private lemma oscProfile_gridPoint_eq_oscTrunc (k : ℕ) (α : Fin 1 → ℤ) :
    let h := (oscFreq k)⁻¹
    oscProfile (gridPoint h α) = oscTrunc k (gridPoint h α) := by
  intro h
  obtain ⟨hadd, _⟩ := oscProfile_eq_oscTrunc_split k (gridPoint h α)
  rw [hadd]
  have htail0 : oscTail k (gridPoint h α) = 0 := by
    dsimp [oscTail]
    have hzero : ∀ j, (if k ≤ j then oscTerm j ((gridPoint h α) 0) else 0) = 0 := fun j ↦ by
      split_ifs with hkj
      · rw [gridPoint_apply]; dsimp [oscTerm, h]
        let e : ℕ := 6 * (j + 1) ^ 2 - 6 * (k + 1) ^ 2
        have he : 6 * (j + 1) ^ 2 = 6 * (k + 1) ^ 2 + e := by
          have : (k + 1) ^ 2 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          dsimp [e]; omega
        have hfreq : oscFreq j = ((2 ^ e : ℕ) : ℝ) * oscFreq k := by
          dsimp [oscFreq]; rw [he, pow_add, pow_mul]; push_cast; ring
        have hpos : 0 < oscFreq k := by dsimp [oscFreq]; positivity
        have harg : Real.pi * oscFreq j * ((oscFreq k)⁻¹ * (α 0 : ℝ)) =
            (((2 ^ e : ℤ) * α 0 : ℤ) : ℝ) * Real.pi := by
          rw [hfreq]; push_cast; field_simp [hpos.ne']
        rw [harg, Real.sin_int_mul_pi]; ring
      · rfl
    exact (tsum_congr hzero).trans tsum_zero
  rw [htail0, add_zero]

private def oscBumpLip : ℝ :=
  (Real.pi + 1) + |deriv unitBump01 0| +
    sSup ((fun t ↦ |deriv unitBump01 t|) '' Set.Icc (0 : ℝ) 1)

private lemma oscBumpLip_pos : 0 < oscBumpLip := by
  have hs_nn : 0 ≤ sSup ((fun t ↦ |deriv unitBump01 t|) '' Set.Icc (0 : ℝ) 1) :=
    Real.sSup_nonneg fun y hy ↦ by rcases hy with ⟨t, _, rfl⟩; exact abs_nonneg _
  dsimp [oscBumpLip]; positivity

private lemma lipschitzWith_oscTerm (k : ℕ) :
    LipschitzWith (Real.toNNReal (oscBumpLip + 2 * Real.pi * oscFreq k)) (oscTerm k) := by
  have hLb_pos := oscBumpLip_pos
  have hdiff_b : Differentiable ℝ unitBump01 := unitBump01_contDiff.differentiable (by simp)
  have hcont_db : Continuous (deriv unitBump01) := by
    have hfd := (unitBump01_contDiff.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
    exact hfd.congr fun t ↦ by simp
  have hbdd_db : BddAbove ((fun t ↦ |deriv unitBump01 t|) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image (continuous_abs.comp hcont_db).continuousOn
  have hsupp_db : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) 1 → deriv unitBump01 t = 0 := fun t ht ↦ by
    have ht_out : t < 0 ∨ 1 < t := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht; exact ht
    rcases ht_out with ht0 | ht1
    · have hev : unitBump01 =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds ht0] with u hu
        exact unitBump01_zero_of_notMem fun h ↦ by linarith [h.1]
      exact hev.deriv_eq.trans (by simp)
    · have hev : unitBump01 =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [eventually_gt_nhds ht1] with u hu
        exact unitBump01_zero_of_notMem fun h ↦ by linarith [h.2]
      exact hev.deriv_eq.trans (by simp)
  have hdb_le : ∀ t : ℝ, |deriv unitBump01 t| ≤ oscBumpLip := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact (le_csSup hbdd_db ⟨t, ht, rfl⟩).trans
        (by dsimp [oscBumpLip]; linarith [abs_nonneg (deriv unitBump01 0), Real.pi_pos])
    · rw [hsupp_db t ht, abs_zero]; exact hLb_pos.le
  have hderiv : ∀ t : ℝ, HasDerivAt (oscTerm k)
      (deriv unitBump01 (t - oscCenter k) * Real.sin (Real.pi * oscFreq k * t) ^ 2 +
        unitBump01 (t - oscCenter k) * (2 * Real.sin (Real.pi * oscFreq k * t) *
          (Real.cos (Real.pi * oscFreq k * t) * (Real.pi * oscFreq k)))) t := fun t ↦ by
    have hb : HasDerivAt (fun s ↦ unitBump01 (s - oscCenter k))
        (deriv unitBump01 (t - oscCenter k)) t := by
      simpa [Function.comp_def] using
        ((hdiff_b (t - oscCenter k)).hasDerivAt.comp t
          ((hasDerivAt_id t).sub_const _)).congr_deriv (mul_one _)
    have hs : HasDerivAt (fun s ↦ Real.sin (Real.pi * oscFreq k * s) ^ 2)
        (2 * Real.sin (Real.pi * oscFreq k * t) *
          (Real.cos (Real.pi * oscFreq k * t) * (Real.pi * oscFreq k))) t := by
      have harg : HasDerivAt (fun s ↦ Real.pi * oscFreq k * s) (Real.pi * oscFreq k) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.pi * oscFreq k)
      have hs1 : HasDerivAt (fun s ↦ Real.sin (Real.pi * oscFreq k * s))
          (Real.cos (Real.pi * oscFreq k * t) * (Real.pi * oscFreq k)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin _).comp t harg
      simpa [Function.comp_def] using
        ((hasDerivAt_pow 2 (Real.sin (Real.pi * oscFreq k * t))).comp t hs1).congr_deriv (by simp)
    exact hb.mul hs
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
  have hfreq_nn : 0 ≤ oscFreq k := by dsimp [oscFreq]; positivity
  rw [(hderiv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (by positivity)]
  have hb_bd := unitBump01_bounds (t - oscCenter k)
  have hdb := hdb_le (t - oscCenter k)
  have hsin := Real.abs_sin_le_one (Real.pi * oscFreq k * t)
  have hcos := Real.abs_cos_le_one (Real.pi * oscFreq k * t)
  have htrig : |2 * Real.sin (Real.pi * oscFreq k * t) *
      (Real.cos (Real.pi * oscFreq k * t) * (Real.pi * oscFreq k))| ≤ 2 * Real.pi * oscFreq k := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_nonneg (mul_nonneg Real.pi_pos.le hfreq_nn)]
    calc 2 * |Real.sin (Real.pi * oscFreq k * t)| *
          (|Real.cos (Real.pi * oscFreq k * t)| * (Real.pi * oscFreq k))
        ≤ 2 * 1 * (1 * (Real.pi * oscFreq k)) := by gcongr
      _ = 2 * Real.pi * oscFreq k := by ring
  have hterm1 : |deriv unitBump01 (t - oscCenter k) * Real.sin (Real.pi * oscFreq k * t) ^ 2| ≤
      oscBumpLip := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (Real.pi * oscFreq k * t)))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.sin_sq_le_one _)).trans hdb
  have hterm2 : |unitBump01 (t - oscCenter k) * (2 * Real.sin (Real.pi * oscFreq k * t) *
      (Real.cos (Real.pi * oscFreq k * t) * (Real.pi * oscFreq k)))| ≤
      2 * Real.pi * oscFreq k := by
    rw [abs_mul, abs_of_nonneg hb_bd.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb_bd.2).trans htrig
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

theorem exists_lipschitz_oscTrunc :
    ∃ C_lip : ℝ≥0, 0 < C_lip ∧ ∀ k : ℕ, 1 ≤ k →
      LipschitzWith (C_lip * (k : ℝ≥0) * (2 : ℝ≥0) ^ (6 * k ^ 2)) (oscTrunc k) := by
  have hLb_pos := oscBumpLip_pos
  let C_lip : ℝ≥0 := Real.toNNReal (oscBumpLip + 2 * Real.pi)
  have hC_pos : 0 < C_lip := Real.toNNReal_pos.mpr (by positivity)
  have hC_coe : (C_lip : ℝ) = oscBumpLip + 2 * Real.pi :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨C_lip, hC_pos, fun k _ ↦ ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro u v; rw [Real.dist_eq, dist_eq_norm]
  push_cast [hC_coe]
  have hdiff : |oscTrunc k u - oscTrunc k v| ≤
      ∑ j ∈ Finset.range k, |oscTerm j (u 0) - oscTerm j (v 0)| := by
    dsimp [oscTrunc]; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
  have hcoord : |u 0 - v 0| ≤ ‖u - v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      |oscTerm j (u 0) - oscTerm j (v 0)| ≤
        (oscBumpLip + 2 * Real.pi) * (2 : ℝ) ^ (6 * k ^ 2) * ‖u - v‖ := by
    have hj_lt : j < k := Finset.mem_range.mp hj
    have h1 := (lipschitzWith_oscTerm j).dist_le_mul (u 0) (v 0)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by dsimp [oscFreq]; positivity)] at h1
    have hfreq_le : oscFreq j ≤ (2 : ℝ) ^ (6 * k ^ 2) := by
      dsimp [oscFreq]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hfreq_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * k ^ 2) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hc : oscBumpLip + 2 * Real.pi * oscFreq j ≤
        (oscBumpLip + 2 * Real.pi) * (2 : ℝ) ^ (6 * k ^ 2) := by
      have : oscBumpLip ≤ oscBumpLip * (2 : ℝ) ^ (6 * k ^ 2) :=
        le_mul_of_one_le_right hLb_pos.le hfreq_ge
      nlinarith [Real.pi_pos]
    exact h1.trans (mul_le_mul hc hcoord (abs_nonneg _) (by positivity))
  refine hdiff.trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### Section 3: One-Dimensional Tiling Integral Identities -/

theorem integral_inv_norm_rpow_compl_ball_fin1 {q R : ℝ} (hq : 0 < q) (hR : 0 < R) :
    ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ,
        (‖y‖ ^ ((1 : ℝ) + q))⁻¹ =
      ((volume : Measure (EuclideanSpace ℝ (Fin 1))).real (Metric.ball 0 1) / q) * R ^ (-q) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hclosed_ae : ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ :
      Set (EuclideanSpace ℝ (Fin 1))) =ᵐ[volume] (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ :=
    (Measure.addHaar_closedBall_ae_eq_ball volume (0 : EuclideanSpace ℝ (Fin 1)) R).compl
  rw [← setIntegral_congr_set hclosed_ae]
  let f : ℝ → ℝ := (Set.Ioi R).indicator fun t ↦ t ^ (-((1 : ℝ) + q))
  have hind : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ.indicator
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (‖y‖ ^ ((1 : ℝ) + q))⁻¹) = fun y ↦ f ‖y‖ := by
    ext y; by_cases hy : R < ‖y‖
    · have hm : y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ := by simpa using hy
      rw [indicator_of_mem hm]; dsimp [f]
      rw [indicator_of_mem (hy : ‖y‖ ∈ Set.Ioi R), ← Real.rpow_neg (norm_nonneg y)]
    · have hm : y ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ := by simpa using hy
      rw [indicator_of_notMem hm]; dsimp [f]; rw [indicator_of_notMem (hy : ‖y‖ ∉ Set.Ioi R)]
  rw [← integral_indicator isClosed_closedBall.measurableSet.compl, hind,
    MeasureTheory.integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
  have hrad_eq : Set.EqOn (fun t : ℝ ↦ t ^ (1 - 1) • f t)
      ((Set.Ioi R).indicator fun t ↦ t ^ (-1 - q)) (Set.Ioi 0) := fun t (_ : 0 < t) ↦ by
    simp only [f, Set.indicator_apply, smul_eq_mul, Nat.sub_self, pow_zero, one_mul]
    split_ifs with hI
    · rw [show -((1 : ℝ) + q) = -1 - q by ring]
    · rfl
  rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq, setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_right hR.le,
    integral_Ioi_rpow_of_lt (by linarith : -1 - q < -1) hR]
  simp only [Nat.cast_one, one_mul, nsmul_eq_mul, smul_eq_mul, show -1 - q + 1 = -q by ring]
  field_simp [hq.ne']

theorem tilingTailIntegral_eq_integral_fin1 {s p h r : ℝ} (hs₀ : 0 < s) (hp : 1 < p)
    (hh : 0 < h) (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) :
    tilingTailIntegral s p φ h r 0 =
      ∫ y in (tilingBall (d := 1) h r)ᶜ,
        pLaplaceVec p (φ y - φ 0) / ‖y‖ ^ ((1 : ℝ) + s * p) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let f : E₁ → ℝ := fun y ↦ pLaplaceVec p (φ (0 + y) - φ 0) / ‖y‖ ^ ((1 : ℝ) + s * p)
  have hf_half : IntegrableOn f (Metric.ball (0 : E₁) (r / 2))ᶜ volume := by
    simpa [f, E₁, finrank_euclideanSpace_fin] using
      integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove (E := E₁) (s := s) (p := p)
        (by simp [E₁]) hs₀ hp (half_pos hr) (0 : E₁) hφ_meas hbdd
  have hf_til : IntegrableOn f (tilingBall (d := 1) h r)ᶜ volume :=
    hf_half.mono_set fun y hy ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact half_radius_le_norm_of_notMem_tilingBall hh hy
  have hf_neg_til : IntegrableOn (fun y ↦ f (-y)) (tilingBall (d := 1) h r)ᶜ volume :=
    (((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg _).measurableEmbedding).mpr hf_til).congr_set_ae
      (neg_preimage_compl_tilingBall_ae_eq_tc h r).symm
  have heq_neg : ∫ y in (tilingBall (d := 1) h r)ᶜ, f (-y) =
      ∫ y in (tilingBall (d := 1) h r)ᶜ, f y := by
    rw [← setIntegral_congr_set (neg_preimage_compl_tilingBall_ae_eq_tc h r)]
    exact (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg _).measurableEmbedding f (tilingBall (d := 1) h r)ᶜ
  rw [tilingTailIntegral_def, Nat.cast_one]
  have hcongr : ∀ y : E₁, (pLaplaceVec p (φ (0 + y) - φ 0) +
        pLaplaceVec p (φ (0 - y) - φ 0)) / ‖y‖ ^ ((1 : ℝ) + s * p) = f y + f (-y) := fun y ↦ by
    dsimp [f]; rw [norm_neg, ← add_div, sub_eq_add_neg (0 : E₁) y]
  simp_rw [hcongr]
  rw [integral_add hf_til hf_neg_til, heq_neg]
  have h_eq : ∫ y in (tilingBall (d := 1) h r)ᶜ, f y =
      ∫ y in (tilingBall (d := 1) h r)ᶜ, pLaplaceVec p (φ y - φ 0) / ‖y‖ ^ ((1 : ℝ) + s * p) :=
    setIntegral_congr_fun (measurableSet_tilingBall h r).compl fun y _ ↦ by
      dsimp only [f]; rw [zero_add]
  linarith

theorem tilingTailIntegral_eq_tsum_gridCube_fin1 {s p h r : ℝ} (hs₀ : 0 < s) (hp : 1 < p)
    (hh : 0 < h) (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hbdd : BddAbove ((fun z ↦ |φ z|) '' Set.univ)) :
    tilingTailIntegral s p φ h r 0 =
      ∑' α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 r},
        ∫ y in gridCube h α.1, pLaplaceVec p (φ y - φ 0) / ‖y‖ ^ ((1 : ℝ) + s * p) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let f : E₁ → ℝ := fun y ↦ pLaplaceVec p (φ y - φ 0) / ‖y‖ ^ ((1 : ℝ) + s * p)
  have hf_half : IntegrableOn f (Metric.ball (0 : E₁) (r / 2))ᶜ volume := by
    simpa [f, E₁, finrank_euclideanSpace_fin, zero_add] using
      integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove (E := E₁) (s := s) (p := p)
        (by simp [E₁]) hs₀ hp (half_pos hr) (0 : E₁) hφ_meas hbdd
  have hf_til : IntegrableOn f (tilingBall (d := 1) h r)ᶜ volume :=
    hf_half.mono_set fun y hy ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact half_radius_le_norm_of_notMem_tilingBall hh hy
  have hpart : (tilingBall (d := 1) h r)ᶜ =
      ⋃ α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 r}, gridCube h α.1 := by
    ext y; rw [mem_compl_iff, mem_tilingBall_iff, mem_iUnion]; constructor
    · intro hy
      obtain ⟨α, hyα⟩ := mem_iUnion.mp ((iUnion_gridCube (d := 1) hh).symm ▸ mem_univ y)
      exact ⟨⟨α, fun hmem ↦ hy ⟨α, (mem_gridBallFinset_iff hh).mpr hmem, hyα⟩⟩, hyα⟩
    · rintro ⟨⟨α, hα_out⟩, hyα⟩ ⟨β, hβ_in, hyβ⟩
      have hαβ : α = β := by
        by_contra hne
        exact Set.disjoint_left.mp (pairwise_disjoint_gridCube hh hne) hyα hyβ
      subst hαβ; exact hα_out ((mem_gridBallFinset_iff hh).mp hβ_in)
  rw [tilingTailIntegral_eq_integral_fin1 hs₀ hp hh hr hφ_meas hbdd, hpart,
    integral_iUnion (fun α ↦ measurableSet_gridCube h α.1)
      (fun _ _ hne ↦ pairwise_disjoint_gridCube hh (fun h ↦ hne (Subtype.ext h)))
      (by rwa [← hpart])]

theorem oscTrunc_cont_bdd_zero (k : ℕ) :
    Continuous (oscTrunc k) ∧ BddAbove ((fun z ↦ |oscTrunc k z|) '' Set.univ) ∧
      oscTrunc k 0 = 0 := by
  have hcont : Continuous (oscTrunc k) := (oscTrunc_contDiff k).continuous
  have hbdd : BddAbove ((fun z ↦ |oscTrunc k z|) '' Set.univ) :=
    ⟨1, by rintro _ ⟨z, _, rfl⟩; dsimp only
           rw [abs_of_nonneg (oscTrunc_bounds k z).1]; exact (oscTrunc_bounds k z).2⟩
  have h0 : oscTrunc k 0 = 0 := by
    dsimp [oscTrunc]
    exact Finset.sum_eq_zero fun j _ ↦ oscTerm_zero_of_notMem (by
      dsimp [oscCenter]; simp only [Set.mem_Ioo, not_and_or, not_lt]; left; positivity)
  exact ⟨hcont, hbdd, h0⟩

theorem oscTail_cont_bdd_zero (k : ℕ) :
    Continuous (oscTail k) ∧ BddAbove ((fun z ↦ |oscTail k z|) '' Set.univ) ∧
      oscTail k 0 = 0 := by
  have hcont : Continuous (oscTail k) := by
    have h1 : oscTail k = fun z ↦ oscProfile z - oscTrunc k z := funext fun z ↦ by
      linarith [(oscProfile_eq_oscTrunc_split k z).1]
    rw [h1]; exact oscProfile_contDiff.continuous.sub (oscTrunc_cont_bdd_zero k).1
  have hbdd : BddAbove ((fun z ↦ |oscTail k z|) '' Set.univ) := by
    refine ⟨1, ?_⟩; rintro _ ⟨z, _, rfl⟩; dsimp only
    obtain ⟨hadd, hzero⟩ := oscProfile_eq_oscTrunc_split k z
    rcases hzero with h0 | h0
    · rw [h0, zero_add] at hadd; rw [← hadd, abs_of_nonneg (oscProfile_bounds z).1]
      exact (oscProfile_bounds z).2
    · rw [h0, abs_zero]; exact zero_le_one
  have h0 : oscTail k 0 = 0 := by
    dsimp [oscTail]
    have hzero : ∀ j, (if k ≤ j then oscTerm j ((0 : EuclideanSpace ℝ (Fin 1)) 0) else 0) = 0 :=
      fun j ↦ by
        split_ifs with hkj
        · exact oscTerm_zero_of_notMem (by
            dsimp [oscCenter]; simp only [Set.mem_Ioo, not_and_or, not_lt]; left; positivity)
        · rfl
    exact (tsum_congr hzero).trans tsum_zero
  exact ⟨hcont, hbdd, h0⟩

theorem oscTail_nonneg (k : ℕ) (z : EuclideanSpace ℝ (Fin 1)) : 0 ≤ oscTail k z :=
  tsum_nonneg fun j ↦ by
    split_ifs
    · exact (oscTerm_bounds j (z 0)).1
    · exact le_rfl

theorem tilingTailIntegral_oscProfile_eq_add (k : ℕ) :
    let h := (oscFreq k)⁻¹
    tilingTailIntegral (1 / 2) 4 oscProfile h (1 / 8) 0 =
      tilingTailIntegral (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 +
        tilingTailIntegral (1 / 2) 4 (oscTail k) h (1 / 8) 0 := by
  intro h
  let E₁ := EuclideanSpace ℝ (Fin 1)
  have hh_pos : 0 < h := by dsimp [h, oscFreq]; positivity
  have hr_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hp_bdd : BddAbove ((fun z : E₁ ↦ |oscProfile z|) '' Set.univ) :=
    ⟨1, by rintro _ ⟨z, _, rfl⟩; dsimp only
           rw [abs_of_nonneg (oscProfile_bounds z).1]; exact (oscProfile_bounds z).2⟩
  obtain ⟨ht_cont, ht_bdd, ht0⟩ := oscTrunc_cont_bdd_zero k
  obtain ⟨hl_cont, hl_bdd, hl0⟩ := oscTail_cont_bdd_zero k
  have hp0 : oscProfile 0 = 0 := oscProfile_eq_zero_of_lt_four (by simp)
  rw [tilingTailIntegral_eq_integral_fin1 (by norm_num) (by norm_num) hh_pos hr_pos
      oscProfile_contDiff.continuous.aestronglyMeasurable hp_bdd,
    tilingTailIntegral_eq_integral_fin1 (by norm_num) (by norm_num) hh_pos hr_pos
      ht_cont.aestronglyMeasurable ht_bdd,
    tilingTailIntegral_eq_integral_fin1 (by norm_num) (by norm_num) hh_pos hr_pos
      hl_cont.aestronglyMeasurable hl_bdd]
  have hint_fn : ∀ (φ : E₁ → ℝ), AEStronglyMeasurable φ volume →
      BddAbove ((fun z ↦ |φ z|) '' Set.univ) →
      IntegrableOn (fun y : E₁ ↦ pLaplaceVec 4 (φ y - φ 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4))
        (tilingBall (d := 1) h (1 / 8))ᶜ volume := fun φ hφm hφb ↦ by
    have h1 := integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove (E := E₁)
      (s := 1 / 2) (p := 4) (by simp [E₁]) (by norm_num) (by norm_num) (half_pos hr_pos) (0 : E₁)
      hφm hφb
    rw [finrank_euclideanSpace_fin] at h1
    refine (h1.mono_set fun y hy ↦ ?_).congr_fun
      (fun y _ ↦ by dsimp only; rw [zero_add, Nat.cast_one])
      (measurableSet_tilingBall h (1 / 8)).compl
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact half_radius_le_norm_of_notMem_tilingBall hh_pos hy
  have hint_t := hint_fn (oscTrunc k) ht_cont.aestronglyMeasurable ht_bdd
  have hint_l := hint_fn (oscTail k) hl_cont.aestronglyMeasurable hl_bdd
  have hcongr : Set.EqOn
      (fun y : E₁ ↦ pLaplaceVec 4 (oscProfile y - oscProfile 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4))
      (fun y : E₁ ↦ pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4) +
        pLaplaceVec 4 (oscTail k y - oscTail k 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4))
      (tilingBall (d := 1) h (1 / 8))ᶜ := fun y _ ↦ by
    dsimp only
    rw [hp0, ht0, hl0, sub_zero, sub_zero, sub_zero,
      pLaplaceVec_real_of_nonneg (by norm_num) (oscProfile_bounds y).1,
      pLaplaceVec_real_of_nonneg (by norm_num) (oscTrunc_bounds k y).1,
      pLaplaceVec_real_of_nonneg (by norm_num) (oscTail_nonneg k y),
      show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_natCast, oscProfile_rpow3_split k y, add_div]
  rw [setIntegral_congr_fun (measurableSet_tilingBall h (1 / 8)).compl hcongr,
    integral_add hint_t hint_l]

theorem discreteTailSum_oscProfile_eq_oscTrunc {s p : ℝ} (k : ℕ) (r : ℝ) :
    let h := (oscFreq k)⁻¹
    discreteTailSumInt s p oscProfile h r 0 = discreteTailSumInt s p (oscTrunc k) h r 0 ∧
      discreteTailSumMid s p oscProfile h r 0 = discreteTailSumMid s p (oscTrunc k) h r 0 := by
  intro h
  rw [discreteTailSumInt_def, discreteTailSumInt_def, discreteTailSumMid_def,
    discreteTailSumMid_def]
  refine ⟨tsum_congr fun α ↦ ?_, tsum_congr fun α ↦ ?_⟩ <;>
  · rw [zero_add, oscProfile_gridPoint_eq_oscTrunc k α.1,
      oscProfile_eq_zero_of_lt_four (by simp), (oscTrunc_cont_bdd_zero k).2.2]

end Papers.arxiv_2303_02502

end
