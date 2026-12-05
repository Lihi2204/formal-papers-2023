module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael
   Morales, Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502,
   https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael Morales,
and Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502 (v1),
https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_03502/README.md.
-/

public import Papers.arxiv_2311_03502.BumpPotential
public import Papers.arxiv_2311_03502.ConvolutionRegularity
public import Papers.arxiv_2311_03502.LinearizedSpectrum

/-!
# One-Dimensional Fixed Points, Translation Equivariance, and Single-Cluster Stability

This module formalizes the fixed-point characterization and single-cluster stability results of
Section 3.2 of Graber, Matter, Morales, and North (`arXiv:2311.03502v1`):

1. **Characterization of fixed points and inflection counterexample**:
   Under `IsAttractiveClusterPotential φ r` (`φ` $C^3$, even, minimized at `0`, `φ' > 0` on
   `(0, r)`, `φ(x) = 0` for `x ≥ r`, `φ''(0) > 0`, globally bounded derivatives), `x` is a fixed
   point of `discreteEquilibrium1D (convolutionCost φ) t` if and only if
   `x j = x k ∨ r ≤ |x j - x k|` for all `j, k`. We instantiate `IsAttractiveClusterPotential` on
   `bumpPotential` (`r = 1`) and prove that `inflectionBumpPotential` (`r = 2`, `ψ'(±1) = 0`)
   admits a spurious equilibrium at separation `1 < 2`.
2. **Sufficiently spread-out equilibria and translation equivariance**:
   We define `IsSufficientlySpreadOut r x` (`x j = x k ∨ r < |x j - x k|`), prove translation
   equivariance `Ẽ_n^t(x + α • 1) = Ẽ_n^t(x) + α • 1`, center-of-mass preservation
   `meanCoord (Ẽ_n^t(x)) = meanCoord x`, and invariance of `zeroMeanSubspace n`.
3. **Single-cluster asymptotic and Lyapunov stability**:
   At any single-cluster equilibrium `x* = c • onesVec n`, we prove exact Fréchet derivative
   action `(1 + t φ''(0))⁻¹ • w` on `zeroMeanSubspace n`, local asymptotic stability on
   `zeroMeanSubspace n`, strict one-step contraction
   `‖Ẽ_n^t(x* + w) - x*‖ < ‖w‖`, Lyapunov stability and exponential
   convergence to `meanCoord x • onesVec n` on `EuclideanSpace ℝ (Fin n)`,
   and non-convergence to `x*` along the translation line `span {onesVec n}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix ENNReal NNReal ContDiff

namespace Papers.arxiv_2311_03502

/-! ### 1. Fixed Points of `Ẽ_n^t` and Inflection Counterexample -/

section FixedPoints

/-- Attractive short-range interaction potential `φ : ℝ → ℝ` with interaction radius `r > 0`
(`arXiv:2311.03502v1`, Section 3.2): `φ` is `C^3`, even, minimized at `0`, strictly increasing on
`(0, r)` with `φ'(x) > 0`, supported in `[-r, r]`, strictly convex at `0` (`φ''(0) > 0`), and
has globally bounded derivatives up to order two. -/
structure IsAttractiveClusterPotential (φ : ℝ → ℝ) (r : ℝ) : Prop where
  r_pos : 0 < r
  contDiff : ContDiff ℝ 3 φ
  even : Function.Even φ
  isMinOn_zero : IsMinOn φ Set.univ 0
  deriv_pos_on_Ioo : ∀ x ∈ Set.Ioo 0 r, 0 < deriv φ x
  eq_zero_of_le : ∀ x : ℝ, r ≤ x → φ x = 0
  deriv_deriv_zero_pos : 0 < deriv (deriv φ) 0
  exists_abs_le : ∃ M₀ ≥ 0, ∀ x : ℝ, |φ x| ≤ M₀
  exists_abs_deriv_le : ∃ M₁ ≥ 0, ∀ x : ℝ, |deriv φ x| ≤ M₁
  exists_abs_deriv_deriv_le : ∃ M₂ ≥ 0, ∀ x : ℝ, |deriv (deriv φ) x| ≤ M₂

theorem IsAttractiveClusterPotential.odd_deriv {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r) (x : ℝ) :
    deriv φ (-x) = -deriv φ x := by
  have hd : HasDerivAt (fun w ↦ φ (-w)) (-deriv φ (-x)) x := by
    have hd0 := ((hφ.contDiff.differentiable (by decide)).differentiableAt.hasDerivAt.comp x
      (hasDerivAt_neg x))
    change HasDerivAt (fun w ↦ φ (-w)) (deriv φ (-x) * (-1)) x at hd0
    simpa using hd0
  have heq : (fun w ↦ φ (-w)) = φ := funext fun w ↦ hφ.even w
  rw [heq] at hd
  linarith [hd.deriv]

theorem IsAttractiveClusterPotential.deriv_zero {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r) :
    deriv φ 0 = 0 := by
  have h := hφ.odd_deriv 0
  rw [neg_zero] at h
  linarith

theorem IsAttractiveClusterPotential.deriv_eq_zero_of_le_abs {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r) {x : ℝ} (hx : r ≤ |x|) :
    deriv φ x = 0 := by
  have hzero : ∀ z : ℝ, r < |z| → φ z = 0 := by
    intro z hz
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at hz
      exact hφ.eq_zero_of_le z hz.le
    · rw [abs_of_nonpos h0] at hz
      rw [← hφ.even z]
      exact hφ.eq_zero_of_le (-z) hz.le
  rcases hx.eq_or_lt with heq | hgt
  · let dir : ℝ := if 0 ≤ x then 1 else -1
    have hlim : Tendsto (fun k : ℕ ↦ x + (1 / ((k : ℝ) + 1)) * dir) atTop (𝓝 x) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * dir) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const dir
        simpa using this
      simpa using tendsto_const_nhds.add h0
    have hcont : ContinuousAt (deriv φ) x :=
      ((hφ.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuous_deriv
        (by decide)).continuousAt
    have hval : ∀ k : ℕ, deriv φ (x + (1 / ((k : ℝ) + 1)) * dir) = 0 := by
      intro k
      have hk_pos : 0 < (1 / ((k : ℝ) + 1)) := by positivity
      have habs_gt : r < |x + (1 / ((k : ℝ) + 1)) * dir| := by
        dsimp [dir]
        split_ifs with h0
        · rw [abs_of_nonneg h0] at heq
          rw [abs_of_nonneg (by linarith)]
          linarith
        · push Not at h0
          rw [abs_of_nonpos h0.le] at heq
          have hneg : x + (1 / ((k : ℝ) + 1)) * (-1) ≤ 0 := by linarith
          rw [abs_of_nonpos hneg]
          linarith
      have hev : ∀ᶠ z in 𝓝 (x + (1 / ((k : ℝ) + 1)) * dir), φ z = 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs_gt] with z hz
        exact hzero z hz
      exact (Filter.EventuallyEq.deriv_eq hev).trans (by simp)
    exact tendsto_nhds_unique (hcont.tendsto.comp hlim)
      (tendsto_const_nhds.congr fun k ↦ (hval k).symm)
  · have hev : ∀ᶠ z in 𝓝 x, φ z = 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with z hz
      exact hzero z hz
    exact (Filter.EventuallyEq.deriv_eq hev).trans (by simp)

theorem IsAttractiveClusterPotential.hasRegularFinalCost {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r) :
    HasRegularFinalCost (convolutionCost φ) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hφ.exists_abs_deriv_le
  obtain ⟨M₂, hM₂0, hM₂⟩ := hφ.exists_abs_deriv_deriv_le
  exact hasRegularFinalCost_convolutionCost (hφ.contDiff.of_le (by decide))
    hM₁0 hM₁ hM₂0 hM₂ hM₂0 fun x ↦ (abs_le.mp (hM₂ x)).1

/-- The standard smooth bump potential `bumpPotential` (`\label{eq:bump}`, `r = 1`) satisfies
`IsAttractiveClusterPotential bumpPotential 1`. -/
theorem isAttractiveClusterPotential_bumpPotential :
    IsAttractiveClusterPotential bumpPotential 1 where
  r_pos := zero_lt_one
  contDiff := contDiff_bumpPotential
  even := even_bumpPotential
  isMinOn_zero := isMinOn_bumpPotential_zero
  deriv_pos_on_Ioo := fun _ hx ↦ deriv_bumpPotential_pos hx
  eq_zero_of_le := fun _ hx ↦ bumpPotential_eq_zero_of_one_le hx
  deriv_deriv_zero_pos := deriv_deriv_bumpPotential_zero_pos
  exists_abs_le := by
    refine ⟨|bumpPotential 0|, abs_nonneg _, fun x ↦ ?_⟩
    have h1 := bumpPotential_zero_le x
    have h2 := bumpPotential_nonpos x
    rw [abs_of_nonpos (bumpPotential_nonpos 0), abs_of_nonpos h2]
    linarith
  exists_abs_deriv_le := exists_abs_deriv_bumpPotential_le
  exists_abs_deriv_deriv_le := exists_abs_deriv_deriv_bumpPotential_le

/-- **Theorem 3.3**: under `IsAttractiveClusterPotential φ r`,
`x` is a fixed point of `discreteEquilibrium1D (convolutionCost φ) t` if and only if every pair
of particles either coincides (`x j = x k`) or is separated by at least `r` (`r ≤ |x j - x k|`). -/
theorem isFixedPt_discreteEquilibrium1D_iff {n : ℕ} [NeZero n] {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    discreteEquilibrium1D (convolutionCost φ) t x = x ↔
      ∀ j k : Fin n, x j = x k ∨ r ≤ |x j - x k| := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hφ.exists_abs_deriv_le
  have hspec := discreteEquilibrium1D_spec (hφ.contDiff.of_le (by decide)) hM₁0 hM₁ hG ht_pos ht x x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have htn_ne : t / n ≠ 0 := (div_pos ht_pos hn_pos).ne'
  rw [eq_comm, hspec]
  refine ⟨fun hfix ↦ ?_, fun hsep j ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    let S : Finset ℝ :=
      (Finset.univ.image (fun j : Fin n ↦ x j)).filter
        (fun a : ℝ ↦ ∃ k : Fin n, a ≠ x k ∧ |a - x k| < r)
    have hS_ne : S.Nonempty := by
      obtain ⟨j₀, k₀, hne₀, hlt₀⟩ := hnot
      refine ⟨x j₀, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j₀), ?_⟩⟩
      exact ⟨k₀, hne₀, hlt₀⟩
    let amin : ℝ := S.min' hS_ne
    have hamin_mem : amin ∈ S := S.min'_mem hS_ne
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hamin_mem).1
    obtain ⟨k₀, hne₀, hlt₀⟩ := (Finset.mem_filter.mp hamin_mem).2
    have hsum_zero : ∑ k : Fin n, deriv φ (x j₀ - x k) = 0 := by
      have h1 := hfix j₀
      have h2 : (t / n) * ∑ k : Fin n, deriv φ (x j₀ - x k) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left htn_ne
    have hterm_nonpos : ∀ k : Fin n, deriv φ (x j₀ - x k) ≤ 0 := by
      intro k
      rcases lt_trichotomy (x k) (x j₀) with hlt | heq | hgt
      · have hge_r : r ≤ |x j₀ - x k| := by
          by_contra hlt_r
          push Not at hlt_r
          have hxk_mem : x k ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
            refine ⟨j₀, hlt.ne, ?_⟩
            rwa [abs_sub_comm]
          have hle_min : amin ≤ x k := S.min'_le _ hxk_mem
          linarith
        exact (hφ.deriv_eq_zero_of_le_abs hge_r).le
      · rw [heq, sub_self, hφ.deriv_zero]
      · have hpos_diff : 0 < x k - x j₀ := sub_pos.mpr hgt
        have hodd : deriv φ (x j₀ - x k) = -deriv φ (x k - x j₀) := by
          have : x j₀ - x k = -(x k - x j₀) := by ring
          rw [this, hφ.odd_deriv]
        rw [hodd, neg_nonpos]
        by_cases hlt_r : x k - x j₀ < r
        · exact (hφ.deriv_pos_on_Ioo (x k - x j₀) ⟨hpos_diff, hlt_r⟩).le
        · push Not at hlt_r
          have habs_ge : r ≤ |x k - x j₀| := by rwa [abs_of_pos hpos_diff]
          exact (hφ.deriv_eq_zero_of_le_abs habs_ge).ge
    have hk₀_gt : x j₀ < x k₀ := by
      rcases lt_trichotomy (x k₀) (x j₀) with hlt | heq | hgt
      · have hxk_mem : x k₀ ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k₀), ?_⟩
          refine ⟨j₀, hlt.ne, ?_⟩
          rwa [hj₀, abs_sub_comm]
        have hle_min : amin ≤ x k₀ := S.min'_le _ hxk_mem
        linarith
      · exact absurd (hj₀.symm.trans heq.symm) hne₀
      · exact hgt
    have hk₀_neg : deriv φ (x j₀ - x k₀) < 0 := by
      have hpos_diff : 0 < x k₀ - x j₀ := sub_pos.mpr hk₀_gt
      have hlt_r : x k₀ - x j₀ < r := by
        have h1 : |x k₀ - x j₀| < r := by
          rw [abs_sub_comm, hj₀]
          exact hlt₀
        rwa [abs_of_pos hpos_diff] at h1
      have hodd : deriv φ (x j₀ - x k₀) = -deriv φ (x k₀ - x j₀) := by
        have : x j₀ - x k₀ = -(x k₀ - x j₀) := by ring
        rw [this, hφ.odd_deriv]
      rw [hodd, neg_lt_zero]
      exact hφ.deriv_pos_on_Ioo _ ⟨hpos_diff, hlt_r⟩
    have hsum_neg : ∑ k : Fin n, deriv φ (x j₀ - x k) < ∑ _k : Fin n, (0 : ℝ) :=
      Finset.sum_lt_sum (fun k _ ↦ hterm_nonpos k) ⟨k₀, Finset.mem_univ k₀, hk₀_neg⟩
    simp only [Finset.sum_const_zero] at hsum_neg
    linarith
  · have hzero : ∀ k : Fin n, deriv φ (x j - x k) = 0 := by
      intro k
      rcases hsep j k with heq | hge
      · rw [heq, sub_self, hφ.deriv_zero]
      · exact hφ.deriv_eq_zero_of_le_abs hge
    simp [hzero]

/-- **Erratum counterexample for Theorem 3.3**: `inflectionBumpPotential`
is `C^∞`, even, strictly minimized at `0`, strictly increasing on `(0, 2)`, and vanishes for
`x ≥ 2`, yet admits the two-point configuration `(0, 1)` (`|0 - 1| = 1 < 2`) as a fixed point
because `deriv inflectionBumpPotential 1 = 0`. -/
theorem inflectionBumpPotential_spurious_equilibrium :
    ∃ (hG : HasRegularFinalCost (convolutionCost inflectionBumpPotential)),
      ∀ {t : ℝ}, 0 < t → t * (hG.hypomonotoneConst + hG.lipConst) < 1 →
        let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
        discreteEquilibrium1D (convolutionCost inflectionBumpPotential) t x = x ∧
          x 0 ≠ x 1 ∧ |x 0 - x 1| < 2 := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_abs_deriv_inflectionBumpPotential_le
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_abs_deriv_deriv_inflectionBumpPotential_le
  have hcd2 : ContDiff ℝ 2 inflectionBumpPotential :=
    contDiff_inflectionBumpPotential
  let hG := hasRegularFinalCost_convolutionCost hcd2
    hM₁0 hM₁ hM₂0 hM₂ hM₂0 fun x ↦ (abs_le.mp (hM₂ x)).1
  refine ⟨hG, fun {t} ht_pos ht ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ⟨?_, by norm_num [x], by norm_num [x]⟩
  symm
  rw [discreteEquilibrium1D_spec hcd2 hM₁0 hM₁ hG ht_pos ht x x]
  intro j
  fin_cases j <;> simp [x, Fin.sum_univ_two]

end FixedPoints

/-! ### 2. Spread-Out Equilibria, Translation,
and Single-Cluster Stability -/

section SingleClusterStability

/-- **Definition 3.4**: a configuration `x : EuclideanSpace ℝ (Fin n)` is
*sufficiently spread out* at interaction radius `r` if distinct particle coordinates are separated
by strictly more than `r` (`x j = x k ∨ r < |x j - x k|`). -/
def IsSufficientlySpreadOut {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ j k : Fin n, x j = x k ∨ r < |x j - x k|

theorem IsSufficientlySpreadOut.isFixedPt {n : ℕ} [NeZero n] {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    {x : EuclideanSpace ℝ (Fin n)} (hspread : IsSufficientlySpreadOut r x) :
    discreteEquilibrium1D (convolutionCost φ) t x = x :=
  (isFixedPt_discreteEquilibrium1D_iff hφ hG ht_pos ht x).mpr
    fun j k ↦ (hspread j k).imp id le_of_lt

/-- **Proposition 3.7**: translation equivariance
`Ẽ_n^t(x + α • (1, ..., 1)) = Ẽ_n^t(x) + α • (1, ..., 1)`. -/
theorem discreteEquilibrium1D_add_smul_onesVec {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) {M₁ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ x : ℝ, |deriv φ x| ≤ M₁)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    discreteEquilibrium1D (convolutionCost φ) t (x + α • onesVec n) =
      discreteEquilibrium1D (convolutionCost φ) t x + α • onesVec n := by
  rw [eq_comm, discreteEquilibrium1D_spec hφ hM₁0 hM₁ hG ht_pos ht]
  intro j
  have hy := (discreteEquilibrium1D_spec hφ hM₁0 hM₁ hG ht_pos ht x
    (discreteEquilibrium1D (convolutionCost φ) t x)).mp rfl j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  have hdiff : ∀ k : Fin n,
      (discreteEquilibrium1D (convolutionCost φ) t x j + α) -
        (discreteEquilibrium1D (convolutionCost φ) t x k + α) =
      discreteEquilibrium1D (convolutionCost φ) t x j -
        discreteEquilibrium1D (convolutionCost φ) t x k := fun _ ↦ by ring
  simp only [hdiff]
  linarith

/-- Conservation of center of mass `meanCoord (Ẽ_n^t(x)) = meanCoord x` for even interaction
potentials `φ` (Eq. 830). -/
theorem meanCoord_discreteEquilibrium1D {n : ℕ} [NeZero n] {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    meanCoord (discreteEquilibrium1D (convolutionCost φ) t x) = meanCoord x := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hφ.exists_abs_deriv_le
  let y := discreteEquilibrium1D (convolutionCost φ) t x
  have hspec :=
    (discreteEquilibrium1D_spec (hφ.contDiff.of_le (by decide)) hM₁0 hM₁ hG ht_pos ht x y).mp rfl
  have hsum_antisymm :
      ∑ j : Fin n, ∑ k : Fin n, deriv φ (y j - y k) = 0 := by
    have hswap :
        ∑ j : Fin n, ∑ k : Fin n, deriv φ (y j - y k) =
        ∑ j : Fin n, ∑ k : Fin n, (-deriv φ (y j - y k)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have : y k - y j = -(y j - y k) := by ring
      rw [this, hφ.odd_deriv]
    simp only [Finset.sum_neg_distrib] at hswap
    linarith
  have hsum_eq : ∑ j : Fin n, y j = ∑ j : Fin n, x j := by
    calc ∑ j : Fin n, y j
        = ∑ j : Fin n, (y j + (t / n) * ∑ k : Fin n, deriv φ (y j - y k)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_antisymm, mul_zero, add_zero]
      _ = ∑ j : Fin n, x j := Finset.sum_congr rfl fun j _ ↦ hspec j
  simp only [meanCoord_def, y, hsum_eq]

/-- Invariance of the zero-mean subspace `zeroMeanSubspace n` under `Ẽ_n^t` (Eq. 830). -/
theorem discreteEquilibrium1D_mem_zeroMeanSubspace {n : ℕ} [NeZero n] {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ zeroMeanSubspace n) :
    discreteEquilibrium1D (convolutionCost φ) t w ∈ zeroMeanSubspace n := by
  rw [mem_zeroMeanSubspace_iff] at hw ⊢
  have hm := meanCoord_discreteEquilibrium1D hφ hG ht_pos ht w
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [meanCoord_def, hw, zero_div] at hm
  exact (div_eq_zero_iff.mp hm).resolve_right hn_ne

/-- Restriction of `w ↦ Ẽ_n^t(x* + w) - x*` to `zeroMeanSubspace n` around a single-cluster
equilibrium `x* = c • onesVec n`. -/
def discreteEquilibrium1DZeroMean {n : ℕ} [NeZero n] {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (c : ℝ) (w : zeroMeanSubspace n) : zeroMeanSubspace n :=
  ⟨discreteEquilibrium1D (convolutionCost φ) t (c • onesVec n + (w : EuclideanSpace ℝ (Fin n))) -
      c • onesVec n, by
    obtain ⟨M₁, hM₁0, hM₁⟩ := hφ.exists_abs_deriv_le
    rw [add_comm, discreteEquilibrium1D_add_smul_onesVec (hφ.contDiff.of_le (by decide))
      hM₁0 hM₁ hG ht_pos ht (w : EuclideanSpace ℝ (Fin n)) c, add_sub_cancel_right]
    exact discreteEquilibrium1D_mem_zeroMeanSubspace hφ hG ht_pos ht w.2⟩

theorem subtypeVal_discreteEquilibrium1DZeroMean {n : ℕ} [NeZero n] {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (c : ℝ) (w : zeroMeanSubspace n) :
    (discreteEquilibrium1DZeroMean hφ hG ht_pos ht c w : EuclideanSpace ℝ (Fin n)) =
      discreteEquilibrium1D (convolutionCost φ) t (w : EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hφ.exists_abs_deriv_le
  change discreteEquilibrium1D (convolutionCost φ) t
      (c • onesVec n + (w : EuclideanSpace ℝ (Fin n))) - c • onesVec n = _
  rw [add_comm, discreteEquilibrium1D_add_smul_onesVec (hφ.contDiff.of_le (by decide))
    hM₁0 hM₁ hG ht_pos ht (w : EuclideanSpace ℝ (Fin n)) c, add_sub_cancel_right]

@[simp] theorem discreteEquilibrium1DZeroMean_zero {n : ℕ} [NeZero n] {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (c : ℝ) :
    discreteEquilibrium1DZeroMean (n := n) hφ hG ht_pos ht c 0 = 0 := by
  ext j
  rw [subtypeVal_discreteEquilibrium1DZeroMean]
  have hfix : discreteEquilibrium1D (convolutionCost φ) t (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
    (isFixedPt_discreteEquilibrium1D_iff hφ hG ht_pos ht 0).mpr fun _ _ ↦ Or.inl rfl
  simp [hfix]

/-- Exact Fréchet derivative of `discreteEquilibrium1DZeroMean` at `0`:
`DF_W(0) w = (1 + t φ''(0))⁻¹ • w` (Theorem 3.10 proof, lines 854–862). -/
theorem hasFDerivAt_discreteEquilibrium1DZeroMean {n : ℕ} [NeZero n] {φ : ℝ → ℝ} {r : ℝ}
    (hφ : IsAttractiveClusterPotential φ r)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (c : ℝ) :
    HasFDerivAt (discreteEquilibrium1DZeroMean hφ hG ht_pos ht c)
      ((1 + t * deriv (deriv φ) 0)⁻¹ • ContinuousLinearMap.id ℝ (zeroMeanSubspace n)) 0 := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hφ.exists_abs_deriv_le
  have hcd := contDiff_discreteEquilibrium1D (n := n) hφ.even hφ.contDiff hM₁0 hM₁
    hlam₁0 hlam₁ hG ht_pos ht ht_lam₁
  have hd0 : HasFDerivAt (discreteEquilibrium1D (convolutionCost φ) t :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (discreteEquilibrium1D (convolutionCost φ) t :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 0) 0 :=
    (hcd.differentiable (by decide)).differentiableAt.hasFDerivAt
  have hfix0 : discreteEquilibrium1D (convolutionCost φ) t (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
    (isFixedPt_discreteEquilibrium1D_iff hφ hG ht_pos ht 0).mpr fun _ _ ↦ Or.inl rfl
  have had := dphiMap1D_comp_fderiv_discreteEquilibrium1D (n := n) hφ.even hφ.contDiff hM₁0 hM₁
    hlam₁0 hlam₁ hG ht_pos ht ht_lam₁ 0
  rw [hfix0] at had
  have hden_pos : 0 < 1 + t * deriv (deriv φ) 0 := by
    nlinarith [hφ.deriv_deriv_zero_pos]
  have haction : ∀ w : zeroMeanSubspace n,
      fderiv ℝ (discreteEquilibrium1D (convolutionCost φ) t :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 0 (w : EuclideanSpace ℝ (Fin n)) =
      (1 + t * deriv (deriv φ) 0)⁻¹ • (w : EuclideanSpace ℝ (Fin n)) := by
    intro w
    let u : EuclideanSpace ℝ (Fin n) :=
      fderiv ℝ (discreteEquilibrium1D (convolutionCost φ) t :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 0 (w : EuclideanSpace ℝ (Fin n))
    have hAu : dphiMap1D φ t 0 u = (w : EuclideanSpace ℝ (Fin n)) := by
      have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        L (w : EuclideanSpace ℝ (Fin n))) had
      simpa [u] using this
    have hu_mem : u ∈ zeroMeanSubspace n := by
      rw [mem_zeroMeanSubspace_iff]
      have hsum_w : ∑ j : Fin n, (w : EuclideanSpace ℝ (Fin n)) j = 0 :=
        mem_zeroMeanSubspace_iff.mp w.2
      have hsum_Au : ∑ j : Fin n, dphiMap1D φ t 0 u j = ∑ j : Fin n, u j := by
        simp only [dphiMap1D_apply, PiLp.zero_apply, sub_zero, Finset.sum_add_distrib]
        have hanti : ∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) 0 * (u j - u k) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        rw [← Finset.mul_sum, hanti, mul_zero, add_zero]
      rw [← hsum_Au, hAu]
      exact hsum_w
    have hAu_smul : dphiMap1D φ t 0 u = (1 + t * deriv (deriv φ) 0) • u := by
      ext j
      rw [dphiMap1D_apply]
      simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, mem_zeroMeanSubspace_iff.mp hu_mem, mul_zero, sub_zero]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      field_simp [hn_ne]
    rw [hAu_smul] at hAu
    have hinv := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 + t * deriv (deriv φ) 0)⁻¹ • z) hAu
    simpa [smul_smul, inv_mul_cancel₀ hden_pos.ne'] using hinv
  have hd0' := hd0.comp (0 : zeroMeanSubspace n) (zeroMeanSubspace n).subtypeL.hasFDerivAt
  rw [hasFDerivAt_iff_tendsto] at hd0' ⊢
  refine hd0'.congr' ?_
  filter_upwards with w
  have hval : (discreteEquilibrium1DZeroMean (n := n) hφ hG ht_pos ht c w :
      EuclideanSpace ℝ (Fin n)) =
      discreteEquilibrium1D (convolutionCost φ) t (w : EuclideanSpace ℝ (Fin n)) :=
    subtypeVal_discreteEquilibrium1DZeroMean hφ hG ht_pos ht c w
  have hval0 : (discreteEquilibrium1DZeroMean (n := n) hφ hG ht_pos ht c 0 :
      EuclideanSpace ℝ (Fin n)) =
      discreteEquilibrium1D (convolutionCost φ) t ((0 : zeroMeanSubspace n) :
        EuclideanSpace ℝ (Fin n)) :=
    subtypeVal_discreteEquilibrium1DZeroMean hφ hG ht_pos ht c 0
  have hder : (((1 + t * deriv (deriv φ) 0)⁻¹ • ContinuousLinearMap.id ℝ (zeroMeanSubspace n))
      (w - 0) : EuclideanSpace ℝ (Fin n)) =
      ((fderiv ℝ (discreteEquilibrium1D (convolutionCost φ) t :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 0).comp
        (zeroMeanSubspace n).subtypeL) (w - 0) :=
    (haction (w - 0)).symm
  have hnorm_eq : ‖discreteEquilibrium1DZeroMean (n := n) hφ hG ht_pos ht c w -
      discreteEquilibrium1DZeroMean (n := n) hφ hG ht_pos ht c 0 -
      ((1 + t * deriv (deriv φ) 0)⁻¹ • ContinuousLinearMap.id ℝ (zeroMeanSubspace n)) (w - 0)‖ =
    ‖discreteEquilibrium1D (convolutionCost φ) t (w : EuclideanSpace ℝ (Fin n)) -
      discreteEquilibrium1D (convolutionCost φ) t ((0 : zeroMeanSubspace n) :
        EuclideanSpace ℝ (Fin n)) -
      ((fderiv ℝ (discreteEquilibrium1D (convolutionCost φ) t :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 0).comp
        (zeroMeanSubspace n).subtypeL) (w - 0)‖ := by
    change ‖((discreteEquilibrium1DZeroMean (n := n) hφ hG ht_pos ht c w -
      discreteEquilibrium1DZeroMean (n := n) hφ hG ht_pos ht c 0 -
      ((1 + t * deriv (deriv φ) 0)⁻¹ • ContinuousLinearMap.id ℝ (zeroMeanSubspace n)) (w - 0) :
      zeroMeanSubspace n) : EuclideanSpace ℝ (Fin n))‖ = _
    simp only [Submodule.coe_sub, hval, hval0, hder]
  simp only [Function.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply, hnorm_eq]

private lemma singleClusterZeroMean_deriv_norm_lt_one {n : ℕ}
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    {t : ℝ} (ht_pos : 0 < t) :
    ‖(1 + t * deriv (deriv φ) 0)⁻¹ • ContinuousLinearMap.id ℝ (zeroMeanSubspace n)‖ < 1 := by
  have hden_gt : 1 < 1 + t * deriv (deriv φ) 0 := by
    nlinarith [hφ.deriv_deriv_zero_pos]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans hden_gt))]
  calc (1 + t * deriv (deriv φ) 0)⁻¹ * ‖ContinuousLinearMap.id ℝ (zeroMeanSubspace n)‖
      ≤ (1 + t * deriv (deriv φ) 0)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le)
          (inv_nonneg.mpr (zero_lt_one.trans hden_gt).le)
    _ < 1 := by
        rw [mul_one]
        exact inv_lt_one_of_one_lt₀ hden_gt

/-- **Theorem 3.10**: every single-cluster equilibrium
`x* = c • onesVec n` is locally asymptotically stable under `discreteEquilibrium1D` restricted
to the zero-mean subspace `W = zeroMeanSubspace n`. -/
theorem isDiscreteLocallyAsymptoticallyStable_singleCluster_zeroMean {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (c : ℝ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (discreteEquilibrium1DZeroMean (n := n) hφ hG ht_pos ht c) 0 :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_norm_lt_one
    (discreteEquilibrium1DZeroMean_zero hφ hG ht_pos ht c)
    (hasFDerivAt_discreteEquilibrium1DZeroMean hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁ c)
    (singleClusterZeroMean_deriv_norm_lt_one hφ ht_pos)

/-- **Strict one-step contraction near a single-cluster equilibrium**:
for `w ∈ zeroMeanSubspace n` sufficiently close to `0` and `w ≠ 0`,
`‖Ẽ_n^t(x* + w) - x*‖ < ‖w‖`. -/
theorem exists_norm_sub_lt_singleCluster_zeroMean {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (c : ℝ) :
    ∃ δ > 0, ∀ w ∈ zeroMeanSubspace n, ‖w‖ < δ → w ≠ 0 →
      ‖discreteEquilibrium1D (convolutionCost φ) t (c • onesVec n + w) - c • onesVec n‖ < ‖w‖ := by
  obtain ⟨δ, hδ_pos, hstep⟩ := exists_norm_sub_lt_of_hasFDerivAt_of_norm_lt_one
    (discreteEquilibrium1DZeroMean_zero hφ hG ht_pos ht c)
    (hasFDerivAt_discreteEquilibrium1DZeroMean hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁ c)
    (singleClusterZeroMean_deriv_norm_lt_one (n := n) hφ ht_pos)
  refine ⟨δ, hδ_pos, fun w hw hnorm hw0 ↦ ?_⟩
  have hnorm' : ‖(⟨w, hw⟩ : zeroMeanSubspace n) - 0‖ < δ := by simpa using hnorm
  have hw0' : (⟨w, hw⟩ : zeroMeanSubspace n) ≠ 0 := by
    intro h0
    exact hw0 (congrArg Subtype.val h0)
  have h1 := hstep ⟨w, hw⟩ hnorm' hw0'
  simpa [discreteEquilibrium1DZeroMean] using h1

private lemma iterate_discreteEquilibrium1D_decompose {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (discreteEquilibrium1D (convolutionCost φ) t)^[k] x =
      ((discreteEquilibrium1DZeroMean hφ hG ht_pos ht 0)^[k]
        ⟨zeroMeanPart x, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) x⟩ :
        EuclideanSpace ℝ (Fin n)) + meanCoord x • onesVec n := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hφ.exists_abs_deriv_le
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact eq_zeroMeanPart_add_smul_onesVec n x
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        discreteEquilibrium1D_add_smul_onesVec (hφ.contDiff.of_le (by decide))
          hM₁0 hM₁ hG ht_pos ht _ (meanCoord x),
        subtypeVal_discreteEquilibrium1DZeroMean]

/-- **Corollary 3.11 (`\label{cor:stability}`, Part 1 — Lyapunov stability on $\mathbb{R}^n$)**:
every single-cluster equilibrium `x* = c • onesVec n` is Lyapunov stable under
`discreteEquilibrium1D` on all of `EuclideanSpace ℝ (Fin n)`. -/
theorem isDiscreteLyapunovStable_singleCluster {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (c : ℝ) :
    Dynamics.IsDiscreteLyapunovStable (discreteEquilibrium1D (convolutionCost φ) t)
      (c • onesVec n) := by
  have hlas := isDiscreteLocallyAsymptoticallyStable_singleCluster_zeroMean (n := n)
    hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁ 0
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm] at hlas
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hlyap₀⟩ := hlas.1 (ε / 2) (half_pos hε)
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀_pos (half_pos hε), fun x hx k ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := x - c • onesVec n
  have hx_eq : x = y + c • onesVec n := by simp [y]
  have hiter_shift : (discreteEquilibrium1D (convolutionCost φ) t)^[k] x =
      (discreteEquilibrium1D (convolutionCost φ) t)^[k] y + c • onesVec n := by
    obtain ⟨M₁, hM₁0, hM₁⟩ := hφ.exists_abs_deriv_le
    rw [hx_eq]
    induction k with
    | zero => simp
    | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk, Function.iterate_succ_apply',
          discreteEquilibrium1D_add_smul_onesVec (hφ.contDiff.of_le (by decide))
            hM₁0 hM₁ hG ht_pos ht _ c]
  have hdecomp := iterate_discreteEquilibrium1D_decompose hφ hG ht_pos ht y k
  have hy_norm_sq : ‖y‖ ^ 2 = ‖zeroMeanPart y‖ ^ 2 + n * meanCoord y ^ 2 :=
    norm_sq_eq_norm_zeroMeanPart_sq_add (NeZero.pos n) y
  have hw0_norm : ‖(⟨zeroMeanPart y, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) y⟩ :
      zeroMeanSubspace n)‖ ≤ ‖y‖ := by
    change ‖zeroMeanPart y‖ ≤ ‖y‖
    have : ‖zeroMeanPart y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (meanCoord y), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith [norm_nonneg (zeroMeanPart y), norm_nonneg y]
  have hw0_lt : ‖(⟨zeroMeanPart y, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) y⟩ :
      zeroMeanSubspace n)‖ < δ₀ :=
    hw0_norm.trans_lt (hx.trans_le (min_le_left _ _))
  have hwk_lt : ‖((discreteEquilibrium1DZeroMean hφ hG ht_pos ht 0)^[k]
      ⟨zeroMeanPart y, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) y⟩ :
      EuclideanSpace ℝ (Fin n))‖ < ε / 2 := by
    have hw0_sub : ‖(⟨zeroMeanPart y, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) y⟩ :
        zeroMeanSubspace n) - 0‖ < δ₀ := by simpa using hw0_lt
    simpa using
      hlyap₀ ⟨zeroMeanPart y, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) y⟩ hw0_sub k
  have hpyth_k :
      ‖(discreteEquilibrium1D (convolutionCost φ) t)^[k] x - c • onesVec n‖ ^ 2 =
      ‖((discreteEquilibrium1DZeroMean hφ hG ht_pos ht 0)^[k]
        ⟨zeroMeanPart y, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) y⟩ :
        EuclideanSpace ℝ (Fin n))‖ ^ 2 + n * meanCoord y ^ 2 := by
    rw [hiter_shift, add_sub_cancel_right, hdecomp]
    exact norm_add_smul_onesVec_sq_of_mem_zeroMeanSubspace
      ((discreteEquilibrium1DZeroMean hφ hG ht_pos ht 0)^[k]
        ⟨zeroMeanPart y, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) y⟩).2 (meanCoord y)
  have hy_half : ‖y‖ < ε / 2 := hx.trans_le (min_le_right _ _)
  have hy_sq : ‖y‖ ^ 2 < (ε / 2) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hε)]; exact hy_half)
  have hwk_sq :
      ‖((discreteEquilibrium1DZeroMean hφ hG ht_pos ht 0)^[k]
        ⟨zeroMeanPart y, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) y⟩ :
        EuclideanSpace ℝ (Fin n))‖ ^ 2 < (ε / 2) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hε)]; exact hwk_lt)
  have hnorm_sq_lt :
      ‖(discreteEquilibrium1D (convolutionCost φ) t)^[k] x - c • onesVec n‖ ^ 2 < ε ^ 2 := by
    have : (ε / 2) ^ 2 + (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖zeroMeanPart y‖]
  nlinarith [norm_nonneg ((discreteEquilibrium1D (convolutionCost φ) t)^[k] x - c • onesVec n)]

/-- **Corollary 3.11 (`\label{cor:stability}`, Part 2 — exponential convergence to the cluster
mean on $\mathbb{R}^n$)**: for every `x : EuclideanSpace ℝ (Fin n)` sufficiently close to a
single-cluster equilibrium `c • onesVec n`, the iterates `(Ẽ_n^t)^[k] x` converge exponentially
fast to the shifted single-cluster equilibrium `meanCoord x • onesVec n`. -/
theorem exists_tendsto_singleCluster_shifted {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (c : ℝ) :
    ∃ δ > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - c • onesVec n‖ < δ →
        (∀ k : ℕ, ‖(discreteEquilibrium1D (convolutionCost φ) t)^[k] x -
            meanCoord x • onesVec n‖ ≤ γ ^ k * ‖x - meanCoord x • onesVec n‖) ∧
        Tendsto (fun k : ℕ ↦ (discreteEquilibrium1D (convolutionCost φ) t)^[k] x)
          atTop (𝓝 (meanCoord x • onesVec n)) := by
  obtain ⟨δ, hδ_pos, γ, hγ_mem, horbit⟩ := exists_norm_iterate_sub_le_of_hasFDerivAt_of_norm_lt_one
    (discreteEquilibrium1DZeroMean_zero hφ hG ht_pos ht 0)
    (hasFDerivAt_discreteEquilibrium1DZeroMean hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁ 0)
    (singleClusterZeroMean_deriv_norm_lt_one (n := n) hφ ht_pos)
  refine ⟨δ, hδ_pos, γ, hγ_mem, fun x hx ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin n) := x - c • onesVec n
  have hzero_mean_eq : zeroMeanPart x = zeroMeanPart y := by
    dsimp [y]
    rw [zeroMeanPart_sub, zeroMeanPart_smul_onesVec, sub_zero]
  have hw_norm : ‖(⟨zeroMeanPart x, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) x⟩ :
      zeroMeanSubspace n) - 0‖ < δ := by
    have hy_sq : ‖y‖ ^ 2 = ‖zeroMeanPart y‖ ^ 2 + n * meanCoord y ^ 2 :=
      norm_sq_eq_norm_zeroMeanPart_sq_add (NeZero.pos n) y
    have hle : ‖zeroMeanPart y‖ ≤ ‖y‖ := by
      have : ‖zeroMeanPart y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        nlinarith [sq_nonneg (meanCoord y), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith [norm_nonneg (zeroMeanPart y), norm_nonneg y]
    have h1 : ‖zeroMeanPart x‖ < δ := by
      rw [hzero_mean_eq]
      exact hle.trans_lt hx
    simpa using h1
  have hbound : ∀ k : ℕ, ‖(discreteEquilibrium1D (convolutionCost φ) t)^[k] x -
      meanCoord x • onesVec n‖ ≤ γ ^ k * ‖x - meanCoord x • onesVec n‖ := by
    intro k
    have hdecomp := iterate_discreteEquilibrium1D_decompose hφ hG ht_pos ht x k
    rw [hdecomp, add_sub_cancel_right]
    simpa [zeroMeanPart_def] using
      horbit ⟨zeroMeanPart x, zeroMeanPart_mem_zeroMeanSubspace (NeZero.pos n) x⟩ hw_norm k
  refine ⟨hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ ‖x - meanCoord x • onesVec n‖ * γ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_mem.1.le hγ_mem.2).const_mul
      ‖x - meanCoord x • onesVec n‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (hbound k).trans_eq (mul_comm _ _)) hlim

/-- **Erratum counterexample for unconstrained $\mathbb{R}^n$ asymptotic stability in
Corollary 3.11**: because `Ẽ_n^t(x* + α • 1) = x* + α • 1` for every
`α ∈ ℝ`, no single-cluster equilibrium `x* = c • onesVec n` is locally asymptotically stable on the
full ambient space `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem not_isDiscreteLocallyAsymptoticallyStable_singleCluster_full {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (c : ℝ) :
    ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (discreteEquilibrium1D (convolutionCost φ) t) (c • onesVec n) := by
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm]
  rintro ⟨_, δ, hδ_pos, hattr⟩
  have hn_pos : 0 < ‖onesVec n‖ := norm_pos_iff.mpr (onesVec_ne_zero (NeZero.pos n))
  let α : ℝ := δ / (2 * ‖onesVec n‖)
  have hα_pos : 0 < α := by positivity
  let x : EuclideanSpace ℝ (Fin n) := (c + α) • onesVec n
  have hx_diff : x - c • onesVec n = α • onesVec n := by
    dsimp [x]
    rw [add_smul, add_sub_cancel_left]
  have hx_norm : ‖x - c • onesVec n‖ < δ := by
    rw [hx_diff, norm_smul, Real.norm_of_nonneg hα_pos.le]
    dsimp [α]
    have heq : δ / (2 * ‖onesVec n‖) * ‖onesVec n‖ = δ / 2 := by
      field_simp [hn_pos.ne']
    linarith
  have hx_fix : discreteEquilibrium1D (convolutionCost φ) t x = x :=
    (isFixedPt_discreteEquilibrium1D_iff hφ hG ht_pos ht x).mpr fun _ _ ↦ Or.inl rfl
  have hiter : ∀ k : ℕ, (discreteEquilibrium1D (convolutionCost φ) t)^[k] x = x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hx_fix]
  have hconv := hattr x hx_norm
  have hconst_conv : Tendsto (fun _ : ℕ ↦ ‖x - c • onesVec n‖) atTop (𝓝 0) :=
    hconv.congr fun k ↦ by rw [hiter k]
  have hnorm_zero : ‖x - c • onesVec n‖ = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖x - c • onesVec n‖) atTop
        (𝓝 ‖x - c • onesVec n‖))
      hconst_conv
  have hzero : α • onesVec n = 0 := by
    rw [← hx_diff]
    exact norm_eq_zero.mp hnorm_zero
  rcases smul_eq_zero.mp hzero with hα0 | h10
  · exact hα_pos.ne' hα0
  · exact onesVec_ne_zero (NeZero.pos n) h10

end SingleClusterStability

end Papers.arxiv_2311_03502
