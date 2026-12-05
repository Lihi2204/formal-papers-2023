module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.BootstrapPercolation
public import Papers.arxiv_2305_04378.ContigIntervals
public import Papers.arxiv_2305_04378.PrelimBounds

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Small Zero-Set Examples: Zero-Sets, and `\label{prop-small-L}`

This module defines the canonical zero-sets for the remaining small examples in
`\label{sec-examples}` and proves the pure critical power propositions for one-row line growth
and height-2 L-shaped rules under standard Lean
axioms:

1. **Zero-set definitions and API**: `smallLZeroSet`, `example223ZeroSet`, `example224ZeroSet`,
   and `example334ZeroSet`, with membership, lower-set, minimal-count, height/width, supercritical
   range, and bootstrap-inclusion lemmas.
2. **One-row line growth**: for $1 \le r \le \rho$, `lineGrowthZeroSet r 1`
   has pure critical power $\gamma_c = r / (r + 1)$ (`prop_s_eq_one`), matching $r = 1$ bootstrap
   percolation (`lineGrowthZeroSet_one_one`).
3. **Height-2 L-shape**: for $2 \le r \le \rho$, `smallLZeroSet r`
   (minimal counts $(0, 2), (1, 1), (r, 0)$) has pure critical power $\gamma_c = 1$
   (`prop_small_L`).

## Main declarations

- `Papers.arxiv_2305_04378.smallLZeroSet`,
  `Papers.arxiv_2305_04378.example223ZeroSet`,
  `Papers.arxiv_2305_04378.example224ZeroSet`,
  `Papers.arxiv_2305_04378.example334ZeroSet`.
- `Papers.arxiv_2305_04378.stochLe_crossOriginHitTime_of_isBoxSpannedAt_linear`.
- `Papers.arxiv_2305_04378.stochAsymp_crossOriginHitTime_lineGrowthZeroSet_one`,
  `Papers.arxiv_2305_04378.prop_s_eq_one`,
  `Papers.arxiv_2305_04378.prop_s_eq_one_of_isSupercriticalCrossRange`.
- `Papers.arxiv_2305_04378.stochAsymp_crossOriginHitTime_smallLZeroSet`,
  `Papers.arxiv_2305_04378.prop_small_L`,
  `Papers.arxiv_2305_04378.prop_small_L_of_isSupercriticalCrossRange`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-examples}` (lines 670–735, 755–765, 861–866): small $3 \times 3$ zero-set examples,
  `\label{prop-s=1}` (lines 697–710), `\label{prop-small-L}` (lines 721–734), and unresolved
  examples `\ydiagram{2,2,4}` and `\ydiagram{3,3,4}` (lines 861–865).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal Finset unitInterval

/-! ### 1. Zero-sets for the small examples -/

section SmallExampleZeroSets

private lemma encard_lt_eq_small (s : ℕ) {P : ℕ → Prop} (h : ∀ k, P k ↔ k < s) :
    {k | P k}.encard = (s : ℕ∞) := by
  rw [show {k | P k} = {k | k < s} from Set.ext h, Set.Nat.encard_range]

/-- Height-2 L-shaped zero-set $\{(u, v) \in \mathbb{N}^2 : u < r \land v < 2 \land (u < 1 \lor
v < 1)\}$, with minimal counts $(0, 2)$, $(1, 1)$, and $(r, 0)$ for $r \ge 2$. -/
def smallLZeroSet (r : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 < r ∧ p.2 < 2 ∧ (p.1 < 1 ∨ p.2 < 1)}

theorem smallLZeroSet_def (r : ℕ) :
    smallLZeroSet r = {p | p.1 < r ∧ p.2 < 2 ∧ (p.1 < 1 ∨ p.2 < 1)} := by rfl

@[simp, grind =] theorem mem_smallLZeroSet {r : ℕ} {p : ℕ × ℕ} :
    p ∈ smallLZeroSet r ↔ p.1 < r ∧ p.2 < 2 ∧ (p.1 < 1 ∨ p.2 < 1) := by exact Iff.rfl

theorem isLowerSet_smallLZeroSet (r : ℕ) : IsLowerSet (smallLZeroSet r) :=
  fun _ _ hpq hq ↦ ⟨lt_of_le_of_lt hpq.1 hq.1, lt_of_le_of_lt hpq.2 hq.2.1,
    hq.2.2.imp (lt_of_le_of_lt hpq.1) (lt_of_le_of_lt hpq.2)⟩

theorem minimalCounts_smallLZeroSet {r : ℕ} (hr : 2 ≤ r) :
    {p | IsCrossMinimalCount (smallLZeroSet r) p} = {(0, 2), (1, 1), (r, 0)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, isCrossMinimalCount_iff, mem_smallLZeroSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

theorem smallLZeroSet_eq_zeroSetOfMinimalCounts {r : ℕ} (hr : 2 ≤ r) :
    smallLZeroSet r = zeroSetOfMinimalCounts {(0, 2), (1, 1), (r, 0)} := by
  rw [eq_zeroSetOfMinimalCounts_of_isLowerSet (isLowerSet_smallLZeroSet r),
    minimalCounts_smallLZeroSet hr]

theorem zeroSetHeight_smallLZeroSet {r : ℕ} (hr : 1 ≤ r) :
    zeroSetHeight (smallLZeroSet r) = (2 : ℕ∞) := by
  rw [zeroSetHeight_def]; exact encard_lt_eq_small 2 fun _ ↦ by simp; omega

theorem zeroSetWidth_smallLZeroSet (r : ℕ) :
    zeroSetWidth (smallLZeroSet r) = (r : ℕ∞) := by
  rw [zeroSetWidth_def]; exact encard_lt_eq_small r fun _ ↦ by simp

theorem isSupercriticalCrossRange_smallLZeroSet {r ρ : ℕ} (hr : 2 ≤ r) :
    IsSupercriticalCrossRange (smallLZeroSet r) ρ ↔ r ≤ ρ := by
  simp [isSupercriticalCrossRange_def, isLowerSet_smallLZeroSet,
    zeroSetHeight_smallLZeroSet (by omega : 1 ≤ r), zeroSetWidth_smallLZeroSet r]
  omega

theorem bootstrapZeroSet_two_subset_smallLZeroSet {r : ℕ} (hr : 2 ≤ r) :
    bootstrapZeroSet 2 ⊆ smallLZeroSet r := by
  intro ⟨u, v⟩ h; simp only [mem_bootstrapZeroSet, mem_smallLZeroSet] at h ⊢; omega

/-- Zero-set with French Young diagram $\ydiagram{2, 2, 3}$ (minimal counts $(0, 3)$, $(2, 1)$,
$(3, 0)$). -/
def example223ZeroSet : Set (ℕ × ℕ) :=
  {p | p.2 < 3 ∧ (p.2 = 0 ∧ p.1 < 3 ∨ 1 ≤ p.2 ∧ p.1 < 2)}

theorem example223ZeroSet_def :
    example223ZeroSet = {p | p.2 < 3 ∧ (p.2 = 0 ∧ p.1 < 3 ∨ 1 ≤ p.2 ∧ p.1 < 2)} := by rfl

@[simp, grind =] theorem mem_example223ZeroSet {p : ℕ × ℕ} :
    p ∈ example223ZeroSet ↔ p.2 < 3 ∧ (p.2 = 0 ∧ p.1 < 3 ∨ 1 ≤ p.2 ∧ p.1 < 2) := by exact Iff.rfl

theorem isLowerSet_example223ZeroSet : IsLowerSet example223ZeroSet := by
  intro a b hba ha
  simp only [mem_example223ZeroSet] at ha ⊢
  have h1 : b.1 ≤ a.1 := hba.1; have h2 : b.2 ≤ a.2 := hba.2; omega

theorem minimalCounts_example223ZeroSet :
    {p | IsCrossMinimalCount example223ZeroSet p} = {(0, 3), (2, 1), (3, 0)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, isCrossMinimalCount_iff, mem_example223ZeroSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

theorem example223ZeroSet_eq_zeroSetOfMinimalCounts :
    example223ZeroSet = zeroSetOfMinimalCounts {(0, 3), (2, 1), (3, 0)} := by
  rw [eq_zeroSetOfMinimalCounts_of_isLowerSet isLowerSet_example223ZeroSet,
    minimalCounts_example223ZeroSet]

@[simp] theorem zeroSetHeight_example223ZeroSet :
    zeroSetHeight example223ZeroSet = (3 : ℕ∞) := by
  rw [zeroSetHeight_def]; exact encard_lt_eq_small 3 fun _ ↦ by simp; omega

@[simp] theorem zeroSetWidth_example223ZeroSet :
    zeroSetWidth example223ZeroSet = (3 : ℕ∞) := by
  rw [zeroSetWidth_def]; exact encard_lt_eq_small 3 fun _ ↦ by simp

@[simp] theorem isSupercriticalCrossRange_example223ZeroSet {ρ : ℕ} :
    IsSupercriticalCrossRange example223ZeroSet ρ ↔ 3 ≤ ρ := by
  simp [isSupercriticalCrossRange_def, isLowerSet_example223ZeroSet]

theorem bootstrapZeroSet_three_subset_example223ZeroSet :
    bootstrapZeroSet 3 ⊆ example223ZeroSet := by
  intro ⟨u, v⟩ h; simp only [mem_bootstrapZeroSet, mem_example223ZeroSet] at h ⊢; omega

/-- Zero-set with French Young diagram $\ydiagram{2, 2, 4}$ (minimal counts $(0, 3)$, $(2, 1)$,
$(4, 0)$). -/
def example224ZeroSet : Set (ℕ × ℕ) :=
  {p | p.2 < 3 ∧ (p.2 = 0 ∧ p.1 < 4 ∨ 1 ≤ p.2 ∧ p.1 < 2)}

theorem example224ZeroSet_def :
    example224ZeroSet = {p | p.2 < 3 ∧ (p.2 = 0 ∧ p.1 < 4 ∨ 1 ≤ p.2 ∧ p.1 < 2)} := by rfl

@[simp, grind =] theorem mem_example224ZeroSet {p : ℕ × ℕ} :
    p ∈ example224ZeroSet ↔ p.2 < 3 ∧ (p.2 = 0 ∧ p.1 < 4 ∨ 1 ≤ p.2 ∧ p.1 < 2) := by exact Iff.rfl

theorem isLowerSet_example224ZeroSet : IsLowerSet example224ZeroSet := by
  intro a b hba ha
  simp only [mem_example224ZeroSet] at ha ⊢
  have h1 : b.1 ≤ a.1 := hba.1; have h2 : b.2 ≤ a.2 := hba.2; omega

theorem minimalCounts_example224ZeroSet :
    {p | IsCrossMinimalCount example224ZeroSet p} = {(0, 3), (2, 1), (4, 0)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, isCrossMinimalCount_iff, mem_example224ZeroSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

@[simp] theorem zeroSetHeight_example224ZeroSet :
    zeroSetHeight example224ZeroSet = (3 : ℕ∞) := by
  rw [zeroSetHeight_def]; exact encard_lt_eq_small 3 fun _ ↦ by simp; omega

@[simp] theorem zeroSetWidth_example224ZeroSet :
    zeroSetWidth example224ZeroSet = (4 : ℕ∞) := by
  rw [zeroSetWidth_def]; exact encard_lt_eq_small 4 fun _ ↦ by simp

@[simp] theorem isSupercriticalCrossRange_example224ZeroSet {ρ : ℕ} :
    IsSupercriticalCrossRange example224ZeroSet ρ ↔ 4 ≤ ρ := by
  simp [isSupercriticalCrossRange_def, isLowerSet_example224ZeroSet]; omega

/-- Zero-set with French Young diagram $\ydiagram{3, 3, 4}$ (minimal counts $(0, 3)$, $(3, 1)$,
$(4, 0)$). -/
def example334ZeroSet : Set (ℕ × ℕ) :=
  {p | p.2 < 3 ∧ (p.2 = 0 ∧ p.1 < 4 ∨ 1 ≤ p.2 ∧ p.1 < 3)}

theorem example334ZeroSet_def :
    example334ZeroSet = {p | p.2 < 3 ∧ (p.2 = 0 ∧ p.1 < 4 ∨ 1 ≤ p.2 ∧ p.1 < 3)} := by rfl

@[simp, grind =] theorem mem_example334ZeroSet {p : ℕ × ℕ} :
    p ∈ example334ZeroSet ↔ p.2 < 3 ∧ (p.2 = 0 ∧ p.1 < 4 ∨ 1 ≤ p.2 ∧ p.1 < 3) := by exact Iff.rfl

theorem isLowerSet_example334ZeroSet : IsLowerSet example334ZeroSet := by
  intro a b hba ha
  simp only [mem_example334ZeroSet] at ha ⊢
  have h1 : b.1 ≤ a.1 := hba.1; have h2 : b.2 ≤ a.2 := hba.2; omega

theorem minimalCounts_example334ZeroSet :
    {p | IsCrossMinimalCount example334ZeroSet p} = {(0, 3), (3, 1), (4, 0)} := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, isCrossMinimalCount_iff, mem_example334ZeroSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

@[simp] theorem zeroSetHeight_example334ZeroSet :
    zeroSetHeight example334ZeroSet = (3 : ℕ∞) := by
  rw [zeroSetHeight_def]; exact encard_lt_eq_small 3 fun _ ↦ by simp; omega

@[simp] theorem zeroSetWidth_example334ZeroSet :
    zeroSetWidth example334ZeroSet = (4 : ℕ∞) := by
  rw [zeroSetWidth_def]; exact encard_lt_eq_small 4 fun _ ↦ by simp

@[simp] theorem isSupercriticalCrossRange_example334ZeroSet {ρ : ℕ} :
    IsSupercriticalCrossRange example334ZeroSet ρ ↔ 4 ≤ ρ := by
  simp [isSupercriticalCrossRange_def, isLowerSet_example334ZeroSet]; omega

theorem lineGrowthZeroSet_one_one : lineGrowthZeroSet 1 1 = bootstrapZeroSet 1 := by
  ext ⟨u, v⟩; simp only [mem_lineGrowthZeroSet, mem_bootstrapZeroSet]; omega

end SmallExampleZeroSets

/-! ### 2. Shared box-spanning-to-`StochLe` and `IsLittleO` bridges -/

section SharedAsymptoticHelpers

theorem tendsto_mul_rpow_atTop_of_isLittleO_rpow {γ : ℝ} {f : unitInterval → ℝ}
    (hf_nn : ∀ᶠ p in smallProbFilter, 0 ≤ f p)
    (ho : (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] f) :
    Tendsto (fun p : unitInterval ↦ f p * (p : ℝ) ^ γ) smallProbFilter atTop := by
  rw [tendsto_atTop]; intro M
  have hM'_pos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [eventually_pos_smallProbFilter, hf_nn,
    ho.bound (inv_pos.mpr hM'_pos)] with p hp hpf hbound
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp (-γ)).le, Real.norm_of_nonneg hpf] at hbound
  have hmul := mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hM'_pos).mp hbound)
    (Real.rpow_pos_of_pos hp γ).le
  rw [mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact (le_max_left M 1).trans hmul

theorem tendsto_atTop_of_isLittleO_rpow_neg {γ : ℝ} (hγ : 0 < γ) {f : unitInterval → ℝ}
    (hf_nn : ∀ᶠ p in smallProbFilter, 0 ≤ f p)
    (ho : (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] f) :
    Tendsto f smallProbFilter atTop := by
  rw [tendsto_atTop]; intro B
  filter_upwards [(tendsto_rpow_neg_atTop_smallProbFilter hγ).eventually_ge_atTop (max B 0),
    ho.bound zero_lt_one, eventually_pos_smallProbFilter, hf_nn] with p hpB hb hp hpf
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
    Real.norm_of_nonneg hpf] at hb
  exact (le_max_left B 0).trans (hpB.trans hb)

/-- Bridge from linear-time box spanning on $B_{a n(p)}$ (for every $n(p) \gg p^{-\gamma}$) to
$T \lesssim p^{-\gamma}$ via `\label{lemma-prelim-1}` and `\label{lemma-ub-easy}`. -/
theorem stochLe_crossOriginHitTime_of_isBoxSpannedAt_linear {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    {ρ a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {γ : ℝ} (hγ : 0 < γ)
    (hspan : ∀ n : unitInterval → ℕ,
      (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] (fun p ↦ (n p : ℝ)) →
      WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ {ξ₀ | IsBoxSpannedAt Z ρ (a * n p) (b * n p) ξ₀})) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ)) := by
  have hmX : ∀ p : unitInterval, Measurable (fun ξ₀ : Set (ℤ × ℤ) ↦
      (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) :=
    fun _ ↦ (measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-γ) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochLe_iff_withHighProb_le hmX ha_pos]
  intro t ht_pos ho
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have ha_real_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  let n : unitInterval → ℕ := fun p ↦ ⌊t p / (b : ℝ)⌋₊
  have ht_top : Tendsto t smallProbFilter atTop :=
    tendsto_atTop_of_isLittleO_rpow_neg hγ (ht_pos.mono fun _ h ↦ h.le) ho
  have hn_o : (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] (fun p ↦ (n p : ℝ)) := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [ha_pos, ht_pos, ht_top.eventually_ge_atTop (2 * (b : ℝ)),
      ho.bound (by positivity : 0 < ε / (2 * (b : ℝ)))] with p hpa hpt htp_ge hbd
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg hpt.le] at hbd
    have hdiv_ge : 2 ≤ t p / (b : ℝ) := (le_div_iff₀ hb_pos).mpr (by linarith)
    have hfl : t p / (b : ℝ) < (n p : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_ge : t p / (2 * (b : ℝ)) ≤ (n p : ℝ) := by
      have hhalf : t p / (2 * (b : ℝ)) = (t p / (b : ℝ)) / 2 := by field_simp
      linarith
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg (Nat.cast_nonneg (n p))]
    exact (hbd.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hn_ge hε.le)
  have han1 : ∀ᶠ p in smallProbFilter, 1 ≤ a * n p := by
    filter_upwards [ht_top.eventually_ge_atTop (b : ℝ)] with p htp
    have hn1 : 1 ≤ n p := Nat.le_floor ((le_div_iff₀ hb_pos).mpr (by push_cast; linarith))
    exact Nat.mul_pos ha hn1
  have ht_le : ∀ᶠ p in smallProbFilter,
      ((b * n p : ℕ) : ℝ) ≤ ((b : ℝ) / (a : ℝ)) * ((a * n p : ℕ) : ℝ) :=
    Eventually.of_forall fun p ↦ by push_cast; field_simp; exact le_rfl
  have hhit_le := withHighProb_crossOriginHitTime_le_of_isBoxSpannedAt hZ han1 ht_le (hspan n hn_o)
  refine hhit_le.mono ?_
  filter_upwards [ht_pos] with p hpt ξ₀ hle
  refine hle.mono le_rfl ?_
  have hfl : (n p : ℝ) ≤ t p / (b : ℝ) := Nat.floor_le (div_nonneg hpt.le hb_pos.le)
  have hcancel : (b : ℝ) / (a : ℝ) * ((a * n p : ℕ) : ℝ) = (b : ℝ) * (n p : ℝ) := by
    push_cast; field_simp
  rw [hcancel]
  exact (mul_le_mul_of_nonneg_left hfl hb_pos.le).trans_eq (mul_div_cancel₀ _ hb_pos.ne')

end SharedAsymptoticHelpers

/-! ### 3. One-row line growth -/

section PropSEqOne

private lemma vertLine_filled_lineGrowthOne {r ρ n : ℕ} (hρ : 1 ≤ ρ) {x : ℤ}
    (hx0 : 0 ≤ x) (hxn : x < (n : ℤ)) {y₀ : ℤ} {ξ₀ : Set (ℤ × ℤ)}
    (hy₀ : (x, y₀) ∈ ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) :
    ∀ (t : ℕ) (y : ℤ), 0 ≤ y → y < (n : ℤ) → |y - y₀| ≤ (t : ℤ) →
      (x, y) ∈ crossGrowthOn (lineGrowthZeroSet r 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t := by
  intro t; induction t with
  | zero =>
    intro y _ _ hdist
    have hyeq : y = y₀ := by rw [Nat.cast_zero, abs_le] at hdist; omega
    rw [crossGrowthOn_zero]; exact hyeq ▸ hy₀
  | succ t ih =>
    intro y hy0 hyn hdist
    by_cases hprev : |y - y₀| ≤ (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t) (ih y hy0 hyn hprev)
    · rw [crossGrowthOn_succ]
      refine ⟨mem_crossStep.mpr (Or.inr ?_),
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
      rw [mem_lineGrowthZeroSet]; intro hmem
      have hy0_box := hy₀.2
      rw [Finset.mem_coe, mem_latticeBox2D] at hy0_box
      have hne : y ≠ y₀ := fun h ↦ hprev (by simp [h])
      let y' : ℤ := if y₀ < y then y - 1 else y + 1
      have hy'_mem : (x, y') ∈
          crossGrowthOn (lineGrowthZeroSet r 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t := by
        apply ih y'
        · dsimp only [y']; split_ifs <;> omega
        · dsimp only [y']; split_ifs <;> omega
        · rw [abs_le] at hprev hdist ⊢; dsimp only [y']; split_ifs <;> omega
      have hy'_nhd : (x, y') ∈ crossVertNhd ρ (x, y) := by
        rw [mem_crossVertNhd]; refine ⟨rfl, ?_⟩
        rw [abs_le]; dsimp only [y']; split_ifs <;> omega
      have hv_pos : 0 < crossVertCount ρ (x, y)
          (crossGrowthOn (lineGrowthZeroSet r 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t) := by
        rw [crossVertCount_def]
        exact Set.Nonempty.ncard_pos ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
          ⟨(x, y'), Finset.mem_coe.mpr hy'_nhd, hy'_mem⟩
      omega

private lemma horiz_expand_from_r_cols {Z : Set (ℕ × ℕ)} {r ρ n x₀ : ℕ}
    (hfire : ∀ u v, r ≤ u → (u, v) ∉ Z) (hρ : r ≤ ρ) (hx₀ : x₀ + r ≤ n)
    {A : Set (ℤ × ℤ)}
    (hcols : ∀ k < r, ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) → (((x₀ + k : ℕ) : ℤ), y) ∈ A) :
    ∀ (t : ℕ) (x y : ℤ), 0 ≤ x → x < (n : ℤ) → 0 ≤ y → y < (n : ℤ) →
      (x₀ : ℤ) - (t : ℤ) ≤ x → x < (x₀ : ℤ) + (r : ℤ) + (t : ℤ) →
      (x, y) ∈ crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) A t := by
  intro t; induction t with
  | zero =>
    intro x y hx0 hxn hy0 hyn hlx hrx
    rw [crossGrowthOn_zero]
    have hk : (x - (x₀ : ℤ)).toNat < r := by omega
    have hxeq : (((x₀ + (x - (x₀ : ℤ)).toNat : ℕ) : ℤ), y) = (x, y) := by ext <;> [omega; rfl]
    exact ⟨hxeq ▸ hcols _ hk y hy0 hyn,
      Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
  | succ t ih =>
    intro x y hx0 hxn hy0 hyn hlx hrx
    by_cases hprev : (x₀ : ℤ) - (t : ℤ) ≤ x ∧ x < (x₀ : ℤ) + (r : ℤ) + (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t)
        (ih x y hx0 hxn hy0 hyn hprev.1 hprev.2)
    · rw [crossGrowthOn_succ]
      refine ⟨mem_crossStep.mpr (Or.inr ?_),
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
      let B := crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) A t
      refine hfire _ _ ?_
      change r ≤ crossHorizCount ρ (x, y) B
      rw [crossHorizCount_def]
      by_cases hleft : x = (x₀ : ℤ) - ((t + 1 : ℕ) : ℤ)
      · let seg : Finset (ℤ × ℤ) := (Finset.range r).image fun j : ℕ ↦ (x + 1 + (j : ℤ), y)
        have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossHorizNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
          intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨j, hj, rfl⟩ := hz
          rw [Finset.mem_range] at hj
          exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
            ih (x + 1 + (j : ℤ)) y (by omega) (by omega) hy0 hyn (by omega) (by omega)⟩
        have hcard : #seg = r := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h; omega),
            Finset.card_range]
        have hle := Set.ncard_le_ncard hsub
          ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle
      · have hright : x = (x₀ : ℤ) + (r : ℤ) + (t : ℤ) := by omega
        let seg : Finset (ℤ × ℤ) := (Finset.range r).image fun j : ℕ ↦ (x - 1 - (j : ℤ), y)
        have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossHorizNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
          intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨j, hj, rfl⟩ := hz
          rw [Finset.mem_range] at hj
          exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
            ih (x - 1 - (j : ℤ)) y (by omega) (by omega) hy0 hyn (by omega) (by omega)⟩
        have hcard : #seg = r := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h; omega),
            Finset.card_range]
        have hle := Set.ncard_le_ncard hsub
          ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle

private def HasNonemptyVertBlock (r n x₀ : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  ∀ k < r, HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) 1 n ξ₀

private lemma isBoxSpannedAt_lineGrowthOne_of_block {r ρ n x₀ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ)
    (hx₀ : x₀ + r ≤ n) {ξ₀ : Set (ℤ × ℤ)} (hblk : HasNonemptyVertBlock r n x₀ ξ₀) :
    IsBoxSpannedAt (lineGrowthZeroSet r 1) ρ n (2 * n) ξ₀ := by
  rw [isBoxSpannedAt_def]
  refine Set.Subset.antisymm (crossGrowthOn_subset _ _ _ _ _) fun z hz ↦ ?_
  rcases z with ⟨x, y⟩
  rw [Finset.mem_coe, mem_latticeBox2D] at hz
  have hcols : ∀ k < r, ∀ y' : ℤ, 0 ≤ y' → y' < (n : ℤ) →
      (((x₀ + k : ℕ) : ℤ), y') ∈
        crossGrowthOn (lineGrowthZeroSet r 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ n := by
    intro k hk y' hy'0 hy'n
    obtain ⟨i, hi, hmem⟩ := (hasContigIntervalIn_def ..).mp (hblk k hk)
    have hpt : (((x₀ + k : ℕ) : ℤ), (i : ℤ)) ∈ ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) := by
      refine ⟨by simpa [vertLineMap_def] using hmem 0 zero_lt_one,
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩)⟩
    exact vertLine_filled_lineGrowthOne (by omega) (by omega) (by omega) hpt n y' hy'0 hy'n
      (by rw [abs_le]; omega)
  have hexp := horiz_expand_from_r_cols (Z := lineGrowthZeroSet r 1)
    (fun u _ hu h ↦ by rw [mem_lineGrowthZeroSet] at h; omega) hρ hx₀ hcols n x y
    hz.1.1 hz.1.2 hz.2.1 hz.2.2 (by omega) (by omega)
  rwa [crossGrowthOn_add, show n + n = 2 * n by ring] at hexp

private lemma measurableSet_hasNonemptyVertBlock (r n x₀ : ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | HasNonemptyVertBlock r n x₀ ξ₀} := by
  have heq : {ξ₀ : Set (ℤ × ℤ) | HasNonemptyVertBlock r n x₀ ξ₀} =
      ⋂ k ∈ Finset.range r,
        {ξ₀ : Set (ℤ × ℤ) | HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) 1 n ξ₀} := by
    ext ξ₀; simp [HasNonemptyVertBlock]
  rw [heq]
  exact (Finset.range r).measurableSet_biInter fun k _ ↦ measurableSet_hasContigIntervalIn _ _ _

private lemma hasNonemptyVertBlock_prob_ge {r n x₀ : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    (min ((n : ℝ) * (p : ℝ)) 1 / 4) ^ r ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | HasNonemptyVertBlock r n x₀ ξ₀} := by
  let colSet : ℕ → Set (ℤ × ℤ) := fun k ↦ {z | z.1 = ((x₀ + k : ℕ) : ℤ)}
  let E : ℕ → Set (Set (ℤ × ℤ)) := fun k ↦
    {ξ₀ | HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) 1 n ξ₀}
  have hdisj : (Finset.range r : Set ℕ).PairwiseDisjoint colSet := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    dsimp only [colSet, Set.mem_ofPred_eq] at hza hzb
    have heq : x₀ + a = x₀ + b := by exact_mod_cast hza.symm.trans hzb
    exact hab (Nat.add_left_cancel heq)
  have hmE : ∀ k ∈ Finset.range r, MeasurableSet (E k) := fun k _ ↦
    measurableSet_hasContigIntervalIn _ _ _
  have hdep : ∀ k ∈ Finset.range r, ∀ S : Set (ℤ × ℤ), S ∈ E k ↔ S ∩ colSet k ∈ E k := by
    intro k _ S
    simp only [E, Set.mem_ofPred_eq, hasContigIntervalIn_def]
    refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, by rw [vertLineMap_def]; rfl⟩⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
  have heq_inter : {ξ₀ : Set (ℤ × ℤ) | HasNonemptyVertBlock r n x₀ ξ₀} =
      ⋂ k ∈ Finset.range r, E k := by ext ξ₀; simp [HasNonemptyVertBlock, E]
  rw [heq_inter, setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
    (Finset.range r) hdisj hmE hdep]
  have hfactor : ∀ k ∈ Finset.range r,
      min ((n : ℝ) * (p : ℝ)) 1 / 4 ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) := by
    intro k _
    have hinj : Set.InjOn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) (Finset.range n : Set ℕ) :=
      (vertLineMap_injective _ _).injOn
    dsimp only [E]
    simpa [pow_one] using hasContigIntervalIn_prob_ge le_rfl hn hinj p
  have hnn : 0 ≤ min ((n : ℝ) * (p : ℝ)) 1 / 4 :=
    div_nonneg (le_min (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p)) zero_le_one)
      (by norm_num)
  calc
    (min ((n : ℝ) * (p : ℝ)) 1 / 4) ^ r = ∏ _k ∈ Finset.range r, (min ((n : ℝ) * (p : ℝ)) 1 / 4) :=
      by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ k ∈ Finset.range r, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) := by
      gcongr with k hk; exact hfactor k hk

private lemma withHighProb_isBoxSpannedAt_lineGrowthOne {r ρ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-((r : ℝ) / ((r : ℝ) + 1)))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ))) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpannedAt (lineGrowthZeroSet r 1) ρ (n p) (2 * n p) ξ₀}) := by
  let γ : ℝ := (r : ℝ) / ((r : ℝ) + 1)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hnp_top := tendsto_mul_rpow_atTop_of_isLittleO_rpow
    (Eventually.of_forall fun p ↦ Nat.cast_nonneg (n p)) hn
  have hn_top := tendsto_atTop_of_isLittleO_rpow_neg hγ_pos
    (Eventually.of_forall fun p ↦ Nat.cast_nonneg (n p)) hn
  rw [withHighProb_iff_tendsto_compl_zero
    (Eventually.of_forall fun p ↦ measurableSet_isBoxSpannedAt _ _ _ _)]
  let C_den : ℝ := 2 * (r : ℝ) * (4 : ℝ) ^ r
  have hexp_zero : Tendsto
      (fun p : unitInterval ↦ Real.exp (-((n p : ℝ) * (p : ℝ) ^ γ / C_den)))
      smallProbFilter (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hnp_top.atTop_div_const (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, hnp_top.eventually_ge_atTop 1,
    hn_top.eventually_ge_atTop (r : ℝ)] with p hp hnp1 hnr_real
  have hrn : r ≤ n p := by exact_mod_cast hnr_real
  have hn1 : 1 ≤ n p := le_trans hr hrn
  let M : ℕ := n p / r
  let slab : ℕ → Set (ℤ × ℤ) := fun s ↦
    {z | ((s * r : ℕ) : ℤ) ≤ z.1 ∧ z.1 < (((s + 1) * r : ℕ) : ℤ)}
  let F : ℕ → Set (Set (ℤ × ℤ)) := fun s ↦ {ξ₀ | HasNonemptyVertBlock r (n p) (s * r) ξ₀}ᶜ
  have hsub_compl : {ξ₀ : Set (ℤ × ℤ) |
      IsBoxSpannedAt (lineGrowthZeroSet r 1) ρ (n p) (2 * n p) ξ₀}ᶜ ⊆
      ⋂ s ∈ Finset.range M, F s := by
    intro ξ₀ hnot; rw [Set.mem_iInter₂]; intro s hs hblk; rw [Finset.mem_range] at hs
    have hsr : s * r + r ≤ n p := by
      calc s * r + r = (s + 1) * r := by ring
        _ ≤ M * r := Nat.mul_le_mul_right r hs
        _ ≤ n p := Nat.div_mul_le_self (n p) r
    exact hnot (isBoxSpannedAt_lineGrowthOne_of_block hr hρ hsr hblk)
  have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint slab := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    dsimp only [slab, Set.mem_ofPred_eq] at hza hzb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : (((a + 1) * r : ℕ) : ℤ) ≤ ((b * r : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right r hlt
      omega
    · have hle : (((b + 1) * r : ℕ) : ℤ) ≤ ((a * r : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right r hgt
      omega
  have hmF : ∀ s ∈ Finset.range M, MeasurableSet (F s) := fun s _ ↦
    (measurableSet_hasNonemptyVertBlock r (n p) (s * r)).compl
  have hFdep : ∀ s ∈ Finset.range M, ∀ S : Set (ℤ × ℤ), S ∈ F s ↔ S ∩ slab s ∈ F s := by
    intro s _ S
    simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, HasNonemptyVertBlock,
      hasContigIntervalIn_def]
    refine not_congr (forall₂_congr fun k hk ↦ ?_)
    refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, ?_⟩⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
    have hlt_sr : s * r + k < (s + 1) * r := by nlinarith
    rw [vertLineMap_def]; dsimp only [slab, Set.mem_ofPred_eq]
    exact ⟨by omega, by exact_mod_cast hlt_sr⟩
  have hprod := setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
    (Finset.range M) hdisj hmF hFdep
  let q : ℝ := (min ((n p : ℝ) * (p : ℝ)) 1 / 4) ^ r
  have hF_le : ∀ s ∈ Finset.range M,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F s) ≤ 1 - q := fun s _ ↦ by
    rw [show F s = {ξ₀ | HasNonemptyVertBlock r (n p) (s * r) ξ₀}ᶜ from rfl,
      probReal_compl_eq_one_sub (measurableSet_hasNonemptyVertBlock r (n p) (s * r))]
    linarith [hasNonemptyVertBlock_prob_ge (r := r) (x₀ := s * r) hn1 p]
  have hM_ge : (n p : ℝ) / (2 * (r : ℝ)) ≤ (M : ℝ) := by
    have hM1 : 1 ≤ M := Nat.div_pos hrn hr
    have hmod := Nat.div_add_mod (n p) r
    have hlt := Nat.mod_lt (n p) hr
    have hr_le : r ≤ r * M := Nat.le_mul_of_pos_right r hM1
    have hnat : n p ≤ M * (2 * r) := by dsimp only [M] at hM1 hr_le ⊢; nlinarith
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
  have hMq_ge : (n p : ℝ) * (p : ℝ) ^ γ / C_den ≤ (M : ℝ) * q := by
    have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
    have hmul := mul_le_mul_of_nonneg_right hM_ge hq_nn
    refine le_trans ?_ hmul
    rcases le_or_gt ((n p : ℝ) * (p : ℝ)) 1 with hle1 | hgt1
    · have hmin : min ((n p : ℝ) * (p : ℝ)) 1 = (n p : ℝ) * (p : ℝ) := min_eq_left hle1
      have hpow_eq : (n p : ℝ) * ((n p : ℝ) * (p : ℝ)) ^ r =
          ((n p : ℝ) * (p : ℝ) ^ γ) ^ (r + 1) := by
        rw [mul_pow, mul_pow, pow_succ', ← mul_assoc, ← Real.rpow_natCast (p : ℝ) r,
          ← Real.rpow_natCast ((p : ℝ) ^ γ) (r + 1), ← Real.rpow_mul hp.le]
        have hexp : γ * ((r + 1 : ℕ) : ℝ) = (r : ℝ) := by
          dsimp only [γ]; push_cast; field_simp
        rw [hexp]
      have hpow_ge : (n p : ℝ) * (p : ℝ) ^ γ ≤ ((n p : ℝ) * (p : ℝ) ^ γ) ^ (r + 1) := by
        simpa [pow_one] using pow_le_pow_right₀ hnp1 (by omega : 1 ≤ r + 1)
      have hrew : (n p : ℝ) / (2 * (r : ℝ)) * q =
          ((n p : ℝ) * ((n p : ℝ) * (p : ℝ)) ^ r) / C_den := by
        dsimp only [q, C_den]; rw [hmin, div_pow]; ring
      rw [hrew, hpow_eq]
      exact div_le_div_of_nonneg_right hpow_ge (by positivity)
    · have hmin : min ((n p : ℝ) * (p : ℝ)) 1 = 1 := min_eq_right hgt1.le
      have hpγ_le : (p : ℝ) ^ γ ≤ 1 := Real.rpow_le_one hp.le (unitInterval.le_one p) hγ_pos.le
      have hrew : (n p : ℝ) / (2 * (r : ℝ)) * q = (n p : ℝ) / C_den := by
        dsimp only [q, C_den]; rw [hmin, div_pow, one_pow]; ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simpa using mul_le_mul_of_nonneg_left hpγ_le (Nat.cast_nonneg (n p))
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpannedAt (lineGrowthZeroSet r 1) ρ (n p) (2 * n p) ξ₀}ᶜ
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋂ s ∈ Finset.range M, F s) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_compl)
    _ = ∏ s ∈ Finset.range M, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F s) := hprod
    _ ≤ ∏ _s ∈ Finset.range M, (1 - q) := by gcongr with s hs; exact hF_le s hs
    _ = (1 - q) ^ M := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ (Real.exp (-q)) ^ M := by
        have h0M : 0 ∈ Finset.range M := Finset.mem_range.mpr (Nat.div_pos hrn hr)
        exact pow_le_pow_left₀ (measureReal_nonneg.trans (hF_le 0 h0M))
          (Real.one_sub_le_exp_neg q) M
    _ = Real.exp (-((M : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-((n p : ℝ) * (p : ℝ) ^ γ / C_den)) := Real.exp_le_exp.mpr (by linarith)

/-- Upper bound of `\label{prop-s=1}`: for $1 \le r \le \rho$, $T \lesssim p^{-r / (r + 1)}$ for
`lineGrowthZeroSet r 1`. -/
theorem stochLe_crossOriginHitTime_lineGrowthZeroSet_one {r ρ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet r 1) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((r : ℝ) / ((r : ℝ) + 1)))) := by
  refine stochLe_crossOriginHitTime_of_isBoxSpannedAt_linear (isLowerSet_lineGrowthZeroSet r 1)
    (a := 1) (b := 2) le_rfl (by decide) (by positivity) fun n hn ↦ ?_
  simpa [one_mul] using withHighProb_isBoxSpannedAt_lineGrowthOne hr hρ hn

private def periodicHorizCols (ρ n : ℕ) (x₀ : ℤ) : Finset ℤ :=
  (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun i ↦ (x₀ + i).emod (n : ℤ)

private lemma card_periodicHorizCols_le (ρ n : ℕ) (x₀ : ℤ) :
    #(periodicHorizCols ρ n x₀) ≤ 2 * ρ + 1 := by
  refine (Finset.card_image_le).trans ?_
  rw [Int.card_Icc]; omega

private def nonemptyVertColsSet (n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {z ∈ (latticeBox2D n : Set (ℤ × ℤ)) | HasContigIntervalIn (vertLineMap z.1 0) 1 n ξ₀}

private def HasBadPeriodicVertStrip (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  ∃ x₀ ∈ Finset.Ico (0 : ℤ) (n : ℤ),
    ∃ S ∈ (periodicHorizCols ρ n x₀).powersetCard r,
      ∀ c ∈ S, HasContigIntervalIn (vertLineMap c 0) 1 n ξ₀

private lemma crossGrowthPeriodicInf_lineGrowthOne_subset_of_not_bad {r ρ n : ℕ}
    {ξ₀ : Set (ℤ × ℤ)} (hgood : ¬ HasBadPeriodicVertStrip r ρ n ξ₀) :
    crossGrowthPeriodicInf (lineGrowthZeroSet r 1) ρ n ξ₀ ⊆ nonemptyVertColsSet n ξ₀ := by
  have hstep : ∀ t, crossGrowthPeriodic (lineGrowthZeroSet r 1) ρ n ξ₀ t ⊆
      nonemptyVertColsSet n ξ₀ := by
    intro t; induction t with
    | zero =>
      intro z hz; rw [crossGrowthPeriodic_zero] at hz
      rcases hz with ⟨hzξ, hzB⟩
      have hzB' := hzB; rw [Finset.mem_coe, mem_latticeBox2D] at hzB'
      refine ⟨hzB, (hasContigIntervalIn_def ..).mpr ⟨z.2.toNat, by omega, fun j hj ↦ ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0
      have heq : vertLineMap z.1 0 z.2.toNat = z := by
        rw [vertLineMap_def]; ext
        · rfl
        · dsimp; omega
      simpa [heq] using hzξ
    | succ t ih =>
      intro z hz
      rw [crossGrowthPeriodic_succ, crossPeriodicStep_def] at hz
      rcases hz with ⟨hzA, _⟩ | ⟨hzB, hfire⟩
      · exact ih hzA
      · by_contra hnot
        have hzB' := hzB; rw [Finset.mem_coe, mem_latticeBox2D] at hzB'
        have hz_empty : ¬ HasContigIntervalIn (vertLineMap z.1 0) 1 n ξ₀ :=
          fun h ↦ hnot ⟨hzB, h⟩
        have hv0 : crossPeriodicVertCount ρ n z
            (crossGrowthPeriodic (lineGrowthZeroSet r 1) ρ n ξ₀ t) = 0 := by
          rw [crossPeriodicVertCount_def]
          have hemp : (crossPeriodicVertNhd ρ n z : Set (ℤ × ℤ)) ∩
              crossGrowthPeriodic (lineGrowthZeroSet r 1) ρ n ξ₀ t = ∅ := by
            ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hwN, hwA⟩
            have hwU := ih hwA
            rw [Finset.mem_coe, crossPeriodicVertNhd_def, Finset.mem_image] at hwN
            obtain ⟨j, _, rfl⟩ := hwN
            have hmod : z.1.emod (n : ℤ) = z.1 := Int.emod_eq_of_lt hzB'.1.1 hzB'.1.2
            exact hz_empty (by simpa [hmod] using hwU.2)
          rw [hemp, Set.ncard_empty]
        classical
        let cols : Finset ℤ :=
          (periodicHorizCols ρ n z.1).filter fun c ↦ HasContigIntervalIn (vertLineMap c 0) 1 n ξ₀
        have hh_le : crossPeriodicHorizCount ρ n z
            (crossGrowthPeriodic (lineGrowthZeroSet r 1) ρ n ξ₀ t) ≤ #cols := by
          rw [crossPeriodicHorizCount_def]
          let T : Finset (ℤ × ℤ) := cols.image fun c ↦ (c, z.2)
          have hsub : (crossPeriodicHorizNhd ρ n z : Set (ℤ × ℤ)) ∩
              crossGrowthPeriodic (lineGrowthZeroSet r 1) ρ n ξ₀ t ⊆ (T : Set (ℤ × ℤ)) := by
            rintro w ⟨hwN, hwA⟩
            have hwU := ih hwA
            rw [Finset.mem_coe, crossPeriodicHorizNhd_def, Finset.mem_image] at hwN
            obtain ⟨i, hi, rfl⟩ := hwN
            have hmod2 : z.2.emod (n : ℤ) = z.2 := Int.emod_eq_of_lt hzB'.2.1 hzB'.2.2
            rw [Finset.mem_coe, Finset.mem_image]
            refine ⟨(z.1 + i).emod (n : ℤ), Finset.mem_filter.mpr ⟨?_, hwU.2⟩, by simp [hmod2]⟩
            exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
          calc
            ((crossPeriodicHorizNhd ρ n z : Set (ℤ × ℤ)) ∩
                crossGrowthPeriodic (lineGrowthZeroSet r 1) ρ n ξ₀ t).ncard
              ≤ (T : Set (ℤ × ℤ)).ncard := Set.ncard_le_ncard hsub T.finite_toSet
            _ = #T := Set.ncard_coe_finset T
            _ ≤ #cols := Finset.card_image_le
        have hcols_lt : #cols < r := by
          by_contra hge
          obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (not_lt.mp hge)
          refine hgood ⟨z.1, Finset.mem_Ico.mpr hzB'.1, S,
            Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩,
            fun c hc ↦ (Finset.mem_filter.mp (hSsub hc)).2⟩
        exact hfire (mem_lineGrowthZeroSet.mpr ⟨lt_of_le_of_lt hh_le hcols_lt, by omega⟩)
  rw [crossGrowthPeriodicInf_def]; exact Set.iUnion_subset hstep

private lemma prob_hasBadPeriodicVertStrip_le {r ρ n : ℕ} (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | HasBadPeriodicVertStrip r ρ n ξ₀} ≤
      (n : ℝ) * ((2 * ρ + 1 : ℕ) : ℝ) ^ r * ((n : ℝ) * (p : ℝ)) ^ r := by
  classical
  let E_S : Finset ℤ → Set (Set (ℤ × ℤ)) := fun S ↦
    ⋂ c ∈ S, {ξ₀ : Set (ℤ × ℤ) | HasContigIntervalIn (vertLineMap c 0) 1 n ξ₀}
  have heq : {ξ₀ : Set (ℤ × ℤ) | HasBadPeriodicVertStrip r ρ n ξ₀} =
      ⋃ x₀ ∈ Finset.Ico (0 : ℤ) (n : ℤ),
        ⋃ S ∈ (periodicHorizCols ρ n x₀).powersetCard r, E_S S := by
    ext ξ₀
    simp only [HasBadPeriodicVertStrip, E_S, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico,
      Finset.mem_powersetCard, Set.mem_iInter]
    exact ⟨fun ⟨x₀, hx₀, S, hS, hall⟩ ↦ ⟨x₀, hx₀, S, hS, hall⟩,
      fun ⟨x₀, hx₀, S, hS, hall⟩ ↦ ⟨x₀, hx₀, S, hS, hall⟩⟩
  have hE_S_le : ∀ S : Finset ℤ, #S = r →
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E_S S) ≤ ((n : ℝ) * (p : ℝ)) ^ r := by
    intro S hS
    let colSet : ℤ → Set (ℤ × ℤ) := fun c ↦ {z | z.1 = c}
    have hdisj : (S : Set ℤ).PairwiseDisjoint colSet := by
      intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
      exact hab (hza.symm.trans hzb)
    have hm : ∀ c ∈ S,
        MeasurableSet {ξ₀ : Set (ℤ × ℤ) | HasContigIntervalIn (vertLineMap c 0) 1 n ξ₀} :=
      fun _ _ ↦ measurableSet_hasContigIntervalIn _ _ _
    have hdep : ∀ c ∈ S, ∀ A : Set (ℤ × ℤ),
        A ∈ {ξ₀ : Set (ℤ × ℤ) | HasContigIntervalIn (vertLineMap c 0) 1 n ξ₀} ↔
          A ∩ colSet c ∈ {ξ₀ : Set (ℤ × ℤ) | HasContigIntervalIn (vertLineMap c 0) 1 n ξ₀} := by
      intro c _ A
      simp only [Set.mem_ofPred_eq, hasContigIntervalIn_def]
      refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, by rw [vertLineMap_def]; rfl⟩⟩,
        fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
    rw [show E_S S = ⋂ c ∈ S, {ξ₀ | HasContigIntervalIn (vertLineMap c 0) 1 n ξ₀} from rfl,
      setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p S hdisj hm hdep]
    calc
      ∏ c ∈ S, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | HasContigIntervalIn (vertLineMap c 0) 1 n ξ₀}
        ≤ ∏ _c ∈ S, ((n : ℝ) * (p : ℝ)) := by
          gcongr with c _
          simpa [pow_one] using hasContigIntervalIn_prob_le (k := 1) le_rfl
            ((vertLineMap_injective c 0).injOn) Set.univ p
      _ = ((n : ℝ) * (p : ℝ)) ^ r := by rw [Finset.prod_const, hS]
  have hinner : ∀ x₀ ∈ Finset.Ico (0 : ℤ) (n : ℤ),
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (⋃ S ∈ (periodicHorizCols ρ n x₀).powersetCard r, E_S S) ≤
        ((2 * ρ + 1 : ℕ) : ℝ) ^ r * ((n : ℝ) * (p : ℝ)) ^ r := by
    intro x₀ _
    have hfin : ∑ S ∈ (periodicHorizCols ρ n x₀).powersetCard r,
        (setBer((Set.univ : Set (ℤ × ℤ)), p)) (E_S S) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
    have hcard_le : (#((periodicHorizCols ρ n x₀).powersetCard r) : ℝ) ≤
        ((2 * ρ + 1 : ℕ) : ℝ) ^ r := by
      rw [Finset.card_powersetCard]
      have h1 : (#(periodicHorizCols ρ n x₀)).choose r ≤ (2 * ρ + 1).choose r :=
        Nat.choose_le_choose r (card_periodicHorizCols_le ρ n x₀)
      have h2 : ((2 * ρ + 1).choose r : ℝ) ≤ ((2 * ρ + 1 : ℕ) : ℝ) ^ r :=
        (Nat.choose_le_pow_div r _).trans
          (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos r)))
      exact (Nat.cast_le.mpr h1).trans h2
    calc
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (⋃ S ∈ (periodicHorizCols ρ n x₀).powersetCard r, E_S S)
        ≤ (∑ S ∈ (periodicHorizCols ρ n x₀).powersetCard r,
            (setBer((Set.univ : Set (ℤ × ℤ)), p)) (E_S S)).toReal :=
          ENNReal.toReal_mono hfin (measure_biUnion_finset_le _ _)
      _ = ∑ S ∈ (periodicHorizCols ρ n x₀).powersetCard r,
            (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E_S S) :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
      _ ≤ ∑ _S ∈ (periodicHorizCols ρ n x₀).powersetCard r, ((n : ℝ) * (p : ℝ)) ^ r :=
          Finset.sum_le_sum fun S hS ↦ hE_S_le S (Finset.mem_powersetCard.mp hS).2
      _ = (#((periodicHorizCols ρ n x₀).powersetCard r) : ℝ) * ((n : ℝ) * (p : ℝ)) ^ r := by
          simp [nsmul_eq_mul]
      _ ≤ ((2 * ρ + 1 : ℕ) : ℝ) ^ r * ((n : ℝ) * (p : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_right hcard_le
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p)) r)
  have hfin_out : ∑ x₀ ∈ Finset.Ico (0 : ℤ) (n : ℤ),
      (setBer((Set.univ : Set (ℤ × ℤ)), p))
        (⋃ S ∈ (periodicHorizCols ρ n x₀).powersetCard r, E_S S) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
  rw [heq]
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        (⋃ x₀ ∈ Finset.Ico (0 : ℤ) (n : ℤ),
          ⋃ S ∈ (periodicHorizCols ρ n x₀).powersetCard r, E_S S)
      ≤ (∑ x₀ ∈ Finset.Ico (0 : ℤ) (n : ℤ),
          (setBer((Set.univ : Set (ℤ × ℤ)), p))
            (⋃ S ∈ (periodicHorizCols ρ n x₀).powersetCard r, E_S S)).toReal :=
        ENNReal.toReal_mono hfin_out (measure_biUnion_finset_le _ _)
    _ = ∑ x₀ ∈ Finset.Ico (0 : ℤ) (n : ℤ),
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            (⋃ S ∈ (periodicHorizCols ρ n x₀).powersetCard r, E_S S) :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    _ ≤ ∑ _x₀ ∈ Finset.Ico (0 : ℤ) (n : ℤ),
          ((2 * ρ + 1 : ℕ) : ℝ) ^ r * ((n : ℝ) * (p : ℝ)) ^ r :=
        Finset.sum_le_sum hinner
    _ = (n : ℝ) * ((2 * ρ + 1 : ℕ) : ℝ) ^ r * ((n : ℝ) * (p : ℝ)) ^ r := by
        rw [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]; ring

private lemma ncard_nonemptyVertColsSet_eq (n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    ((nonemptyVertColsSet n ξ₀).ncard : ℝ) =
      (n : ℝ) * ∑ c ∈ Finset.Ico (0 : ℤ) (n : ℤ),
        ({ξ : Set (ℤ × ℤ) | HasContigIntervalIn (vertLineMap c 0) 1 n ξ}).indicator
          (1 : Set (ℤ × ℤ) → ℝ) ξ₀ := by
  classical
  let cols := (Finset.Ico (0 : ℤ) (n : ℤ)).filter fun c ↦
    HasContigIntervalIn (vertLineMap c 0) 1 n ξ₀
  have heq : nonemptyVertColsSet n ξ₀ =
      ((cols ×ˢ Finset.Ico (0 : ℤ) (n : ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [nonemptyVertColsSet, Set.mem_ofPred_eq, Finset.mem_coe, mem_latticeBox2D,
      Finset.mem_product, cols, Finset.mem_filter, Finset.mem_Ico]
    tauto
  rw [heq, Set.ncard_coe_finset, Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
  push_cast
  rw [mul_comm, Finset.sum_indicator_eq_sum_filter]
  simp [cols]

/-- Lower bound of `\label{prop-s=1}`: for $1 \le r$ and $1 \le \rho$,
$T \gtrsim p^{-r / (r + 1)}$ for `lineGrowthZeroSet r 1`. -/
theorem stochGe_crossOriginHitTime_lineGrowthZeroSet_one {r ρ : ℕ} (hr : 1 ≤ r) (hρ : 1 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet r 1) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((r : ℝ) / ((r : ℝ) + 1)))) := by
  let γ : ℝ := (r : ℝ) / ((r : ℝ) + 1)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-γ) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochGe_iff_tendsto_prob_le ha_pos]
  intro t ht_nn ho
  let n : unitInterval → ℕ := fun p ↦ ⌊(2 * (ρ : ℝ) + 1) * t p⌋₊ + 1
  have hn1 : ∀ᶠ p in smallProbFilter, 1 ≤ n p := Eventually.of_forall fun _ ↦ Nat.le_add_left 1 _
  have hn_o : (fun p ↦ (n p : ℝ)) =o[smallProbFilter] (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) := by
    have hconst : (fun _ : unitInterval ↦ (1 : ℝ)) =o[smallProbFilter]
        (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) := by
      rw [Asymptotics.isLittleO_iff_tendsto' (ha_pos.mono fun _ h h0 ↦ absurd h0 h.ne')]
      simpa only [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp (tendsto_rpow_neg_atTop_smallProbFilter hγ_pos)
    have hmul : (fun p : unitInterval ↦ (2 * (ρ : ℝ) + 1) * t p + 1) =o[smallProbFilter]
        (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) :=
      (ho.const_mul_left (2 * (ρ : ℝ) + 1)).add hconst
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hmul
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [ht_nn] with p hpt
    have hfl : (⌊(2 * (ρ : ℝ) + 1) * t p⌋₊ : ℝ) ≤ (2 * (ρ : ℝ) + 1) * t p :=
      Nat.floor_le (by positivity)
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    push_cast [n]; linarith
  have hnpγ_zero : Tendsto (fun p : unitInterval ↦ (n p : ℝ) * (p : ℝ) ^ γ)
      smallProbFilter (nhds 0) := by
    have hdiv := hn_o.tendsto_div_nhds_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    rw [Real.rpow_neg hp.le γ, div_inv_eq_mul]
  have hdens : ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ε * (n p : ℝ) ^ 2 ≤
        ((crossGrowthPeriodicInf (lineGrowthZeroSet r 1) ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0) := by
    intro ε hε
    have hbad_zero : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | HasBadPeriodicVertStrip r ρ (n p) ξ₀}) smallProbFilter (nhds 0) := by
      have hub_zero : Tendsto (fun p : unitInterval ↦
          ((2 * ρ + 1 : ℕ) : ℝ) ^ r * ((n p : ℝ) * (p : ℝ) ^ γ) ^ (r + 1))
          smallProbFilter (nhds 0) := by
        simpa using (hnpγ_zero.pow (r + 1)).const_mul (((2 * ρ + 1 : ℕ) : ℝ) ^ r)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_zero
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [eventually_pos_smallProbFilter] with p hp
      refine (prob_hasBadPeriodicVertStrip_le p).trans_eq ?_
      have hpow_eq : (n p : ℝ) * ((n p : ℝ) * (p : ℝ)) ^ r =
          ((n p : ℝ) * (p : ℝ) ^ γ) ^ (r + 1) := by
        rw [mul_pow, mul_pow, pow_succ', ← mul_assoc, ← Real.rpow_natCast (p : ℝ) r,
          ← Real.rpow_natCast ((p : ℝ) ^ γ) (r + 1), ← Real.rpow_mul hp.le]
        have hexp : γ * ((r + 1 : ℕ) : ℝ) = (r : ℝ) := by
          dsimp only [γ]; push_cast; field_simp
        rw [hexp]
      calc
        (n p : ℝ) * ((2 * ρ + 1 : ℕ) : ℝ) ^ r * ((n p : ℝ) * (p : ℝ)) ^ r
          = ((2 * ρ + 1 : ℕ) : ℝ) ^ r * ((n p : ℝ) * ((n p : ℝ) * (p : ℝ)) ^ r) := by ring
        _ = ((2 * ρ + 1 : ℕ) : ℝ) ^ r * ((n p : ℝ) * (p : ℝ) ^ γ) ^ (r + 1) := by rw [hpow_eq]
    have hU_zero : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((nonemptyVertColsSet (n p) ξ₀).ncard : ℝ)})
        smallProbFilter (nhds 0) := by
      let Y : ∀ p : unitInterval, Set (ℤ × ℤ) → ℝ :=
        fun p ξ₀ ↦ ((nonemptyVertColsSet (n p) ξ₀).ncard : ℝ)
      have hY_int : ∀ᶠ p in smallProbFilter,
          Integrable (Y p) (setBer((Set.univ : Set (ℤ × ℤ)), p)) := by
        refine Eventually.of_forall fun p ↦ ?_
        have hYeq : Y p = fun ξ₀ ↦ (n p : ℝ) * ∑ c ∈ Finset.Ico (0 : ℤ) (n p : ℤ),
            ({ξ : Set (ℤ × ℤ) | HasContigIntervalIn (vertLineMap c 0) 1 (n p) ξ}).indicator
              (fun _ ↦ (1 : ℝ)) ξ₀ := by
          ext ξ₀; exact ncard_nonemptyVertColsSet_eq (n p) ξ₀
        rw [hYeq]
        exact (integrable_finsetSum _ fun c _ ↦
          (integrable_const (1 : ℝ)).indicator
            (measurableSet_hasContigIntervalIn _ _ _)).const_mul _
      have hY_nn : ∀ᶠ p in smallProbFilter,
          0 ≤ᵐ[setBer((Set.univ : Set (ℤ × ℤ)), p)] Y p :=
        Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
      have ha2 : ∀ᶠ p in smallProbFilter, (0 : ℝ) < (n p : ℝ) ^ 2 :=
        hn1.mono fun _ h ↦ sq_pos_of_pos (Nat.cast_pos.mpr h)
      have hnp_zero : Tendsto (fun p : unitInterval ↦ (n p : ℝ) * (p : ℝ))
          smallProbFilter (nhds 0) := by
        have h1γ : 0 < 1 - γ := by
          dsimp only [γ]; have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hden : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          rw [sub_pos, div_lt_one hden]; linarith
        have hmul := hnpγ_zero.mul (tendsto_rpow_pos_zero_smallProbFilter h1γ)
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_pos_smallProbFilter] with p hp
        rw [mul_assoc, ← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
      have hEY_o : (fun p ↦ ∫ ξ₀, Y p ξ₀ ∂(setBer((Set.univ : Set (ℤ × ℤ)), p)))
          =o[smallProbFilter] (fun p ↦ (n p : ℝ) ^ 2) := by
        rw [Asymptotics.isLittleO_iff_tendsto' (ha2.mono fun _ h h0 ↦ absurd h0 h.ne')]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnp_zero
          (Eventually.of_forall fun p ↦ div_nonneg
            (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (sq_nonneg _)) ?_
        filter_upwards [hn1] with p hpn
        have hYeq : Y p = fun ξ₀ ↦ (n p : ℝ) * ∑ c ∈ Finset.Ico (0 : ℤ) (n p : ℤ),
            ({ξ : Set (ℤ × ℤ) | HasContigIntervalIn (vertLineMap c 0) 1 (n p) ξ}).indicator
              (fun _ ↦ (1 : ℝ)) ξ₀ := by
          ext ξ₀; exact ncard_nonemptyVertColsSet_eq (n p) ξ₀
        have hint_le : ∫ ξ₀, Y p ξ₀ ∂(setBer((Set.univ : Set (ℤ × ℤ)), p)) ≤
            (n p : ℝ) ^ 2 * ((n p : ℝ) * (p : ℝ)) := by
          rw [hYeq, integral_const_mul, integral_finsetSum _ fun c _ ↦
            (integrable_const (1 : ℝ)).indicator (measurableSet_hasContigIntervalIn _ _ _)]
          have hsum_le : ∑ c ∈ Finset.Ico (0 : ℤ) (n p : ℤ),
              ∫ ξ₀, ({ξ : Set (ℤ × ℤ) | HasContigIntervalIn (vertLineMap c 0) 1 (n p) ξ}).indicator
                (fun _ ↦ (1 : ℝ)) ξ₀ ∂(setBer((Set.univ : Set (ℤ × ℤ)), p)) ≤
              (n p : ℝ) * ((n p : ℝ) * (p : ℝ)) := by
            calc
              ∑ c ∈ Finset.Ico (0 : ℤ) (n p : ℤ),
                  ∫ ξ₀, ({ξ | HasContigIntervalIn (vertLineMap c 0) 1 (n p) ξ}).indicator
                    (fun _ ↦ (1 : ℝ)) ξ₀ ∂(setBer((Set.univ : Set (ℤ × ℤ)), p))
                = ∑ c ∈ Finset.Ico (0 : ℤ) (n p : ℤ),
                    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
                      {ξ | HasContigIntervalIn (vertLineMap c 0) 1 (n p) ξ} :=
                  Finset.sum_congr rfl fun c _ ↦
                    integral_indicator_one (measurableSet_hasContigIntervalIn _ _ _)
              _ ≤ ∑ _c ∈ Finset.Ico (0 : ℤ) (n p : ℤ), ((n p : ℝ) * (p : ℝ)) :=
                  Finset.sum_le_sum fun c _ ↦ by
                    simpa [pow_one] using hasContigIntervalIn_prob_le (k := 1) le_rfl
                      ((vertLineMap_injective c 0).injOn) Set.univ p
              _ = (n p : ℝ) * ((n p : ℝ) * (p : ℝ)) := by
                  rw [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]
          calc
            (n p : ℝ) * ∑ c ∈ Finset.Ico (0 : ℤ) (n p : ℤ),
                ∫ ξ₀, ({ξ | HasContigIntervalIn (vertLineMap c 0) 1 (n p) ξ}).indicator
                  (1 : Set (ℤ × ℤ) → ℝ) ξ₀ ∂(setBer((Set.univ : Set (ℤ × ℤ)), p))
              ≤ (n p : ℝ) * ((n p : ℝ) * ((n p : ℝ) * (p : ℝ))) :=
                mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
            _ = (n p : ℝ) ^ 2 * ((n p : ℝ) * (p : ℝ)) := by ring
        have hn2_pos : (0 : ℝ) < (n p : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hpn)
        exact (div_le_iff₀ hn2_pos).mpr (by linarith)
      have hmk := tendsto_prob_div_zero_of_integral_isLittleO hY_int hY_nn ha2 hEY_o ε hε
      refine tendsto_measureReal_zero_of_eventually_subset hmk ?_
      filter_upwards [ha2] with p hpa2 ξ₀ hle
      exact (le_div_iff₀ hpa2).mpr hle
    have hsum_zero : Tendsto (fun p ↦
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | HasBadPeriodicVertStrip r ρ (n p) ξ₀} +
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((nonemptyVertColsSet (n p) ξ₀).ncard : ℝ)})
        smallProbFilter (nhds 0) := by simpa using hbad_zero.add hU_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards with p
    have hsub : {ξ₀ : Set (ℤ × ℤ) | ε * (n p : ℝ) ^ 2 ≤
          ((crossGrowthPeriodicInf (lineGrowthZeroSet r 1) ρ (n p) ξ₀).ncard : ℝ)} ⊆
        {ξ₀ | HasBadPeriodicVertStrip r ρ (n p) ξ₀} ∪
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((nonemptyVertColsSet (n p) ξ₀).ncard : ℝ)} := by
      intro ξ₀ hξ
      by_cases hbad : HasBadPeriodicVertStrip r ρ (n p) ξ₀
      · exact Or.inl hbad
      · refine Or.inr ?_
        have hsubU := crossGrowthPeriodicInf_lineGrowthOne_subset_of_not_bad hbad
        have hfinU : (nonemptyVertColsSet (n p) ξ₀).Finite :=
          (latticeBox2D (n p)).finite_toSet.subset (fun _ h ↦ h.1)
        have hnc : ((crossGrowthPeriodicInf (lineGrowthZeroSet r 1) ρ (n p) ξ₀).ncard : ℝ) ≤
            ((nonemptyVertColsSet (n p) ξ₀).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsubU hfinU
        exact le_trans hξ hnc
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (measureReal_union_le _ _)
  have hwhp := withHighProb_crossOriginHitTime_ge_of_periodic_density
    (Z := lineGrowthZeroSet r 1) hρ hn1 hdens
  have hm_ge : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | ennrealGeReal
      (crossOriginHitTime (lineGrowthZeroSet r 1) ρ ξ₀ : ℝ≥0∞) ((n p : ℝ) / (2 * (ρ : ℝ)))} :=
    fun _ ↦ measurableSet_ennrealGeReal
      ((measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)) _
  have hcompl := (withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_ge)).mp hwhp
  refine tendsto_measureReal_zero_of_eventually_subset hcompl ?_
  filter_upwards [ht_nn] with p hpt ξ₀ hle
  have hρ_pos : (0 : ℝ) < 2 * (ρ : ℝ) := by positivity
  have ht_lt : t p < (n p : ℝ) / (2 * (ρ : ℝ)) := by
    rw [lt_div_iff₀ hρ_pos]
    have hfl : (2 * (ρ : ℝ) + 1) * t p < (n p : ℝ) := by
      simpa [n] using Nat.lt_floor_add_one ((2 * (ρ : ℝ) + 1) * t p)
    nlinarith
  exact fun hge ↦ not_ennrealLeReal_of_ennrealGeReal_of_lt ht_lt hge hle

/-- Tight hitting-time scaling $T \asymp p^{-r / (r + 1)}$ for `lineGrowthZeroSet r 1` when
$1 \le r \le \rho$. -/
theorem stochAsymp_crossOriginHitTime_lineGrowthZeroSet_one {r ρ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ) :
    StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet r 1) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((r : ℝ) / ((r : ℝ) + 1)))) :=
  (stochAsymp_def _ _ _).mpr
    ⟨stochLe_crossOriginHitTime_lineGrowthZeroSet_one hr hρ,
      stochGe_crossOriginHitTime_lineGrowthZeroSet_one hr (le_trans hr hρ)⟩

/-- **`\label{prop-s=1}`**: One-row line growth (`lineGrowthZeroSet r 1`) with $1 \le r \le \rho$
has pure critical power $\gamma_c = r / (r + 1)$. -/
theorem prop_s_eq_one {r ρ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ) :
    IsPureCriticalPower (lineGrowthZeroSet r 1) ρ ((r : ℝ) / ((r : ℝ) + 1)) :=
  isPureCriticalPower_of_stochAsymp (by positivity)
    (stochAsymp_crossOriginHitTime_lineGrowthZeroSet_one hr hρ)

/-- **`\label{prop-s=1}` (supercritical-range form)**. -/
theorem prop_s_eq_one_of_isSupercriticalCrossRange {r ρ : ℕ} (hr : 1 ≤ r)
    (hρ : IsSupercriticalCrossRange (lineGrowthZeroSet r 1) ρ) :
    IsPureCriticalPower (lineGrowthZeroSet r 1) ρ ((r : ℝ) / ((r : ℝ) + 1)) :=
  prop_s_eq_one hr ((isSupercriticalCrossRange_lineGrowthZeroSet hr le_rfl).mp hρ).2

end PropSEqOne

/-! ### 4. Height-2 L-shaped zero-set -/

section PropSmallL

private lemma vertLine_filled_of_two_contig_smallL {r ρ n : ℕ} (hρ : 2 ≤ ρ) {x : ℤ}
    (hx0 : 0 ≤ x) (hxn : x < (n : ℤ)) {y₀ : ℕ} (hy₀ : y₀ + 2 ≤ n) {ξ₀ : Set (ℤ × ℤ)}
    (hpair : ∀ j < 2, (x, ((y₀ + j : ℕ) : ℤ)) ∈ ξ₀) :
    ∀ (t : ℕ) (y : ℤ), 0 ≤ y → y < (n : ℤ) →
      (y₀ : ℤ) - (t : ℤ) ≤ y → y < (y₀ : ℤ) + 2 + (t : ℤ) →
      (x, y) ∈ crossGrowthOn (smallLZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t := by
  intro t; induction t with
  | zero =>
    intro y hy0 hyn hly hry
    rw [crossGrowthOn_zero]
    have hj : (y - (y₀ : ℤ)).toNat < 2 := by omega
    have hyeq : (x, ((y₀ + (y - (y₀ : ℤ)).toNat : ℕ) : ℤ)) = (x, y) := by ext <;> [rfl; omega]
    exact ⟨hyeq ▸ hpair _ hj, Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
  | succ t ih =>
    intro y hy0 hyn hly hry
    by_cases hprev : (y₀ : ℤ) - (t : ℤ) ≤ y ∧ y < (y₀ : ℤ) + 2 + (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t)
        (ih y hy0 hyn hprev.1 hprev.2)
    · rw [crossGrowthOn_succ]
      refine ⟨mem_crossStep.mpr (Or.inr ?_),
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
      rw [mem_smallLZeroSet]; intro hmem
      let B := crossGrowthOn (smallLZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t
      suffices hv : 2 ≤ crossVertCount ρ (x, y) B by dsimp only [B] at hv; omega
      rw [crossVertCount_def]
      by_cases hbot : y = (y₀ : ℤ) - ((t + 1 : ℕ) : ℤ)
      · let seg : Finset (ℤ × ℤ) := {(x, y + 1), (x, y + 2)}
        have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossVertNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
          intro z hz; simp only [seg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, by rw [abs_le]; omega⟩),
              ih (y + 1) (by omega) (by omega) (by omega) (by omega)⟩
          · exact ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, by rw [abs_le]; omega⟩),
              ih (y + 2) (by omega) (by omega) (by omega) (by omega)⟩
        have hcard : #seg = 2 := by
          dsimp only [seg]
          rw [Finset.card_pair (by intro h; injection h with _ h2; omega)]
        have hle := Set.ncard_le_ncard hsub
          ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle
      · have htop : y = (y₀ : ℤ) + 2 + (t : ℤ) := by omega
        let seg : Finset (ℤ × ℤ) := {(x, y - 1), (x, y - 2)}
        have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossVertNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
          intro z hz; simp only [seg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, by rw [abs_le]; omega⟩),
              ih (y - 1) (by omega) (by omega) (by omega) (by omega)⟩
          · exact ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, by rw [abs_le]; omega⟩),
              ih (y - 2) (by omega) (by omega) (by omega) (by omega)⟩
        have hcard : #seg = 2 := by
          dsimp only [seg]
          rw [Finset.card_pair (by intro h; injection h with _ h2; omega)]
        have hle := Set.ncard_le_ncard hsub
          ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle

private lemma vertLine_filled_of_seed_and_full_col_smallL {r ρ n : ℕ} (hρ : 1 ≤ ρ) {x x' : ℤ}
    (hx0 : 0 ≤ x) (hxn : x < (n : ℤ)) (hdistx : |x - x'| ≤ (ρ : ℤ)) {y₀ : ℤ}
    {A : Set (ℤ × ℤ)} (hy₀ : (x, y₀) ∈ A ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (hfull : ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) → (x', y) ∈ A ∩ (latticeBox2D n : Set (ℤ × ℤ))) :
    ∀ (t : ℕ) (y : ℤ), 0 ≤ y → y < (n : ℤ) → |y - y₀| ≤ (t : ℤ) →
      (x, y) ∈ crossGrowthOn (smallLZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) A t := by
  intro t; induction t with
  | zero =>
    intro y _ _ hdist
    have hyeq : y = y₀ := by rw [Nat.cast_zero, abs_le] at hdist; omega
    rw [crossGrowthOn_zero]; exact hyeq ▸ hy₀
  | succ t ih =>
    intro y hy0 hyn hdist
    by_cases hprev : |y - y₀| ≤ (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t) (ih y hy0 hyn hprev)
    · rw [crossGrowthOn_succ]
      refine ⟨mem_crossStep.mpr (Or.inr ?_),
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
      rw [mem_smallLZeroSet]; intro hmem
      have hy0_box := hy₀.2
      rw [Finset.mem_coe, mem_latticeBox2D] at hy0_box
      let B := crossGrowthOn (smallLZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) A t
      have hx'_mem : (x', y) ∈ B :=
        crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le t)
          (by rw [crossGrowthOn_zero]; exact hfull y hy0 hyn)
      have hh_pos : 0 < crossHorizCount ρ (x, y) B := by
        rw [crossHorizCount_def]
        exact Set.Nonempty.ncard_pos ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
          ⟨(x', y), Finset.mem_coe.mpr (mem_crossHorizNhd.mpr
            ⟨by rw [abs_le] at hdistx ⊢; omega, rfl⟩), hx'_mem⟩
      have hne : y ≠ y₀ := fun h ↦ hprev (by simp [h])
      let y' : ℤ := if y₀ < y then y - 1 else y + 1
      have hy'_mem : (x, y') ∈ B := by
        apply ih y'
        · dsimp only [y']; split_ifs <;> omega
        · dsimp only [y']; split_ifs <;> omega
        · rw [abs_le] at hprev hdist ⊢; dsimp only [y']; split_ifs <;> omega
      have hv_pos : 0 < crossVertCount ρ (x, y) B := by
        rw [crossVertCount_def]
        exact Set.Nonempty.ncard_pos ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
          ⟨(x, y'), Finset.mem_coe.mpr (mem_crossVertNhd.mpr
            ⟨rfl, by rw [abs_le]; dsimp only [y']; split_ifs <;> omega⟩), hy'_mem⟩
      dsimp only [B] at hh_pos hv_pos; omega

private def HasSmallLStrip (r n x₀ : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  HasContigIntervalIn (vertLineMap (x₀ : ℤ) 0) 2 n ξ₀ ∧
    ∀ k ∈ Finset.Ico 1 r, HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) 1 n ξ₀

private lemma isBoxSpannedAt_smallL_of_strip {r ρ n x₀ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ)
    (hx₀ : x₀ + r ≤ n) {ξ₀ : Set (ℤ × ℤ)} (hstrip : HasSmallLStrip r n x₀ ξ₀) :
    IsBoxSpannedAt (smallLZeroSet r) ρ n (4 * n) ξ₀ := by
  rw [isBoxSpannedAt_def]
  refine Set.Subset.antisymm (crossGrowthOn_subset _ _ _ _ _) fun z hz ↦ ?_
  rcases z with ⟨x, y⟩
  rw [Finset.mem_coe, mem_latticeBox2D] at hz
  obtain ⟨hpair0, hothers⟩ := hstrip
  obtain ⟨y₀, hy₀_le, hpair⟩ := (hasContigIntervalIn_def ..).mp hpair0
  have hcol0 : ∀ y' : ℤ, 0 ≤ y' → y' < (n : ℤ) →
      ((x₀ : ℤ), y') ∈ crossGrowthOn (smallLZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ n := by
    intro y' hy'0 hy'n
    exact vertLine_filled_of_two_contig_smallL (by omega) (by omega) (by omega) hy₀_le
      (fun j hj ↦ by simpa [vertLineMap_def] using hpair j hj) n y' hy'0 hy'n
      (by omega) (by omega)
  have hall_cols : ∀ k < r, ∀ y' : ℤ, 0 ≤ y' → y' < (n : ℤ) →
      (((x₀ + k : ℕ) : ℤ), y') ∈
        crossGrowthOn (smallLZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (2 * n) := by
    intro k hk y' hy'0 hy'n
    rcases eq_or_ne k 0 with rfl | hk0
    · exact crossGrowthOn_mono_time _ _ _ _ (by omega : n ≤ 2 * n)
        (by simpa using hcol0 y' hy'0 hy'n)
    · obtain ⟨i, hi, hmem⟩ :=
        (hasContigIntervalIn_def ..).mp (hothers k (Finset.mem_Ico.mpr ⟨by omega, hk⟩))
      have hseed : (((x₀ + k : ℕ) : ℤ), (i : ℤ)) ∈
          crossGrowthOn (smallLZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ n ∩
            (latticeBox2D n : Set (ℤ × ℤ)) := by
        have hB : (((x₀ + k : ℕ) : ℤ), (i : ℤ)) ∈ (latticeBox2D n : Set (ℤ × ℤ)) :=
          Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
        refine ⟨crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le n) ?_, hB⟩
        rw [crossGrowthOn_zero]
        exact ⟨by simpa [vertLineMap_def] using hmem 0 zero_lt_one, hB⟩
      have hfull0 : ∀ w : ℤ, 0 ≤ w → w < (n : ℤ) →
          ((x₀ : ℤ), w) ∈ crossGrowthOn (smallLZeroSet r) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ n ∩
            (latticeBox2D n : Set (ℤ × ℤ)) := fun w hw0 hwn ↦
        ⟨hcol0 w hw0 hwn,
          Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨by omega, by omega⟩, hw0, hwn⟩)⟩
      have hfill := vertLine_filled_of_seed_and_full_col_smallL (r := r) (ρ := ρ) (by omega)
        (x := ((x₀ + k : ℕ) : ℤ)) (x' := (x₀ : ℤ)) (by omega) (by omega)
        (by rw [abs_le]; omega) hseed hfull0 n y' hy'0 hy'n (by rw [abs_le]; omega)
      rwa [crossGrowthOn_add, show n + n = 2 * n by ring] at hfill
  have hexp := horiz_expand_from_r_cols (Z := smallLZeroSet r)
    (fun u _ hu h ↦ by rw [mem_smallLZeroSet] at h; omega) hρ hx₀ hall_cols n x y
    hz.1.1 hz.1.2 hz.2.1 hz.2.2 (by omega) (by omega)
  rw [crossGrowthOn_add, show 2 * n + n = 3 * n by ring] at hexp
  exact crossGrowthOn_mono_time _ _ _ _ (by omega : 3 * n ≤ 4 * n) hexp

private lemma measurableSet_hasSmallLStrip (r n x₀ : ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | HasSmallLStrip r n x₀ ξ₀} := by
  have heq : {ξ₀ : Set (ℤ × ℤ) | HasSmallLStrip r n x₀ ξ₀} =
      {ξ₀ | HasContigIntervalIn (vertLineMap (x₀ : ℤ) 0) 2 n ξ₀} ∩
      ⋂ k ∈ Finset.Ico 1 r,
        {ξ₀ | HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) 1 n ξ₀} := by
    ext ξ₀; simp [HasSmallLStrip]
  rw [heq]
  exact (measurableSet_hasContigIntervalIn _ _ _).inter
    ((Finset.Ico 1 r).measurableSet_biInter fun _ _ ↦ measurableSet_hasContigIntervalIn _ _ _)

private lemma hasSmallLStrip_prob_ge {r n x₀ : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n)
    {p : unitInterval} (hnp : 1 ≤ (n : ℝ) * (p : ℝ)) :
    min ((n : ℝ) * (p : ℝ) ^ 2) 1 / (2 * (4 : ℝ) ^ r) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | HasSmallLStrip r n x₀ ξ₀} := by
  let colSet : ℕ → Set (ℤ × ℤ) := fun k ↦ {z | z.1 = ((x₀ + k : ℕ) : ℤ)}
  let E : ℕ → Set (Set (ℤ × ℤ)) := fun k ↦
    if k = 0 then {ξ₀ | HasContigIntervalIn (vertLineMap (x₀ : ℤ) 0) 2 n ξ₀}
    else {ξ₀ | HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) 1 n ξ₀}
  have hdisj : (Finset.range r : Set ℕ).PairwiseDisjoint colSet := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    dsimp only [colSet, Set.mem_ofPred_eq] at hza hzb
    have heq : x₀ + a = x₀ + b := by exact_mod_cast hza.symm.trans hzb
    exact hab (Nat.add_left_cancel heq)
  have hmE : ∀ k ∈ Finset.range r, MeasurableSet (E k) := fun k _ ↦ by
    dsimp only [E]; split_ifs <;> exact measurableSet_hasContigIntervalIn _ _ _
  have hdep : ∀ k ∈ Finset.range r, ∀ S : Set (ℤ × ℤ), S ∈ E k ↔ S ∩ colSet k ∈ E k := by
    intro k _ S; dsimp only [E]; split_ifs with hk
    · subst hk; simp only [Set.mem_ofPred_eq, hasContigIntervalIn_def]
      refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, by rw [vertLineMap_def]; simp [colSet]⟩⟩,
        fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
    · simp only [Set.mem_ofPred_eq, hasContigIntervalIn_def]
      refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, by rw [vertLineMap_def]; rfl⟩⟩,
        fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
  have heq_inter : {ξ₀ : Set (ℤ × ℤ) | HasSmallLStrip r n x₀ ξ₀} =
      ⋂ k ∈ Finset.range r, E k := by
    ext ξ₀; simp only [Set.mem_ofPred_eq, HasSmallLStrip, Set.mem_iInter, Finset.mem_range,
      Finset.mem_Ico]
    constructor
    · rintro ⟨h0, hrest⟩ k hk
      by_cases hk0 : k = 0
      · subst hk0; simpa [E] using h0
      · simpa [E, hk0] using hrest k ⟨by omega, hk⟩
    · intro h
      refine ⟨by simpa [E] using h 0 (by omega), fun k ⟨hk1, hkr⟩ ↦ ?_⟩
      have hk0 : k ≠ 0 := by omega
      simpa [E, hk0] using h k hkr
  rw [heq_inter, setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
    (Finset.range r) hdisj hmE hdep]
  have h0_ge : min ((n : ℝ) * (p : ℝ) ^ 2) 1 / 8 ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E 0) := by
    have hinj : Set.InjOn (vertLineMap (x₀ : ℤ) 0) (Finset.range n : Set ℕ) :=
      (vertLineMap_injective _ _).injOn
    have hge := hasContigIntervalIn_prob_ge (k := 2) (by decide) hn hinj p
    have h8 : (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 := by norm_num
    rw [h8] at hge
    simpa [E] using hge
  have hrest_ge : ∀ k ∈ Finset.Ico 1 r,
      (1 / 4 : ℝ) ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) := by
    intro k hk
    have hk0 : k ≠ 0 := by rw [Finset.mem_Ico] at hk; omega
    have hinj : Set.InjOn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) (Finset.range n : Set ℕ) :=
      (vertLineMap_injective _ _).injOn
    have hge := hasContigIntervalIn_prob_ge (k := 1) le_rfl (by omega : 1 ≤ n) hinj p
    have hmin : min ((n : ℝ) * (p : ℝ) ^ 1) 1 = 1 := min_eq_right (by simpa [pow_one] using hnp)
    rw [hmin] at hge
    simpa [E, hk0] using hge
  have hsplit : Finset.range r = insert 0 (Finset.Ico 1 r) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.prod_insert (by simp)]
  have hprod_rest : (1 / 4 : ℝ) ^ (r - 1) ≤
      ∏ k ∈ Finset.Ico 1 r, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) := by
    calc
      (1 / 4 : ℝ) ^ (r - 1) = ∏ _k ∈ Finset.Ico 1 r, (1 / 4 : ℝ) := by
        rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ k ∈ Finset.Ico 1 r, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) := by
        gcongr with k hk; exact hrest_ge k hk
  have hmul := mul_le_mul h0_ge hprod_rest (by positivity) measureReal_nonneg
  refine le_trans ?_ hmul
  have hpow : (4 : ℝ) ^ r = 4 * (4 : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ'];
  rw [hpow, one_div, inv_pow]; ring_nf; exact le_rfl

private lemma withHighProb_isBoxSpannedAt_smallL {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-(1 : ℝ))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ))) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpannedAt (smallLZeroSet r) ρ (n p) (4 * n p) ξ₀}) := by
  have hnp_top : Tendsto (fun p : unitInterval ↦ (n p : ℝ) * (p : ℝ)) smallProbFilter atTop := by
    simpa [Real.rpow_one] using tendsto_mul_rpow_atTop_of_isLittleO_rpow
      (Eventually.of_forall fun p ↦ Nat.cast_nonneg (n p)) hn
  have hn_top := tendsto_atTop_of_isLittleO_rpow_neg zero_lt_one
    (Eventually.of_forall fun p ↦ Nat.cast_nonneg (n p)) hn
  rw [withHighProb_iff_tendsto_compl_zero
    (Eventually.of_forall fun p ↦ measurableSet_isBoxSpannedAt _ _ _ _)]
  let C_den : ℝ := 4 * (r : ℝ) * (4 : ℝ) ^ r
  have hexp_zero : Tendsto
      (fun p : unitInterval ↦ Real.exp (-((n p : ℝ) * (p : ℝ) / C_den)))
      smallProbFilter (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hnp_top.atTop_div_const (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, hnp_top.eventually_ge_atTop 1,
    hn_top.eventually_ge_atTop (r : ℝ)] with p hp hnp1 hnr_real
  have hrn : r ≤ n p := by exact_mod_cast hnr_real
  have hn2 : 2 ≤ n p := le_trans hr hrn
  let M : ℕ := n p / r
  let slab : ℕ → Set (ℤ × ℤ) := fun s ↦
    {z | ((s * r : ℕ) : ℤ) ≤ z.1 ∧ z.1 < (((s + 1) * r : ℕ) : ℤ)}
  let F : ℕ → Set (Set (ℤ × ℤ)) := fun s ↦ {ξ₀ | HasSmallLStrip r (n p) (s * r) ξ₀}ᶜ
  have hsub_compl : {ξ₀ : Set (ℤ × ℤ) |
      IsBoxSpannedAt (smallLZeroSet r) ρ (n p) (4 * n p) ξ₀}ᶜ ⊆
      ⋂ s ∈ Finset.range M, F s := by
    intro ξ₀ hnot; rw [Set.mem_iInter₂]; intro s hs hstrip; rw [Finset.mem_range] at hs
    have hsr : s * r + r ≤ n p := by
      calc s * r + r = (s + 1) * r := by ring
        _ ≤ M * r := Nat.mul_le_mul_right r hs
        _ ≤ n p := Nat.div_mul_le_self (n p) r
    exact hnot (isBoxSpannedAt_smallL_of_strip hr hρ hsr hstrip)
  have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint slab := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    dsimp only [slab, Set.mem_ofPred_eq] at hza hzb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : (((a + 1) * r : ℕ) : ℤ) ≤ ((b * r : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right r hlt
      omega
    · have hle : (((b + 1) * r : ℕ) : ℤ) ≤ ((a * r : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right r hgt
      omega
  have hmF : ∀ s ∈ Finset.range M, MeasurableSet (F s) := fun s _ ↦
    (measurableSet_hasSmallLStrip r (n p) (s * r)).compl
  have hFdep : ∀ s ∈ Finset.range M, ∀ S : Set (ℤ × ℤ), S ∈ F s ↔ S ∩ slab s ∈ F s := by
    intro s _ S
    simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, HasSmallLStrip, hasContigIntervalIn_def,
      Finset.mem_Ico]
    refine not_congr (and_congr ?_ (forall₂_congr fun k hk ↦ ?_))
    · refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, ?_⟩⟩,
        fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
      rw [vertLineMap_def]; dsimp only [slab, Set.mem_ofPred_eq]
      exact ⟨le_rfl, by exact_mod_cast (show s * r < (s + 1) * r by nlinarith)⟩
    · refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, ?_⟩⟩,
        fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩
      have hlt_sr : s * r + k < (s + 1) * r := by nlinarith
      rw [vertLineMap_def]; dsimp only [slab, Set.mem_ofPred_eq]
      exact ⟨by omega, by exact_mod_cast hlt_sr⟩
  have hprod := setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
    (Finset.range M) hdisj hmF hFdep
  let q : ℝ := min ((n p : ℝ) * (p : ℝ) ^ 2) 1 / (2 * (4 : ℝ) ^ r)
  have hF_le : ∀ s ∈ Finset.range M,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F s) ≤ 1 - q := fun s _ ↦ by
    rw [show F s = {ξ₀ | HasSmallLStrip r (n p) (s * r) ξ₀}ᶜ from rfl,
      probReal_compl_eq_one_sub (measurableSet_hasSmallLStrip r (n p) (s * r))]
    linarith [hasSmallLStrip_prob_ge (r := r) (x₀ := s * r) hr hn2 hnp1]
  have hM_ge : (n p : ℝ) / (2 * (r : ℝ)) ≤ (M : ℝ) := by
    have hr1 : 1 ≤ r := by omega
    have hM1 : 1 ≤ M := Nat.div_pos hrn hr1
    have hmod := Nat.div_add_mod (n p) r
    have hlt := Nat.mod_lt (n p) hr1
    have hr_le : r ≤ r * M := Nat.le_mul_of_pos_right r hM1
    have hnat : n p ≤ M * (2 * r) := by dsimp only [M] at hM1 hr_le ⊢; nlinarith
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
  have hMq_ge : (n p : ℝ) * (p : ℝ) / C_den ≤ (M : ℝ) * q := by
    have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
    have hmul := mul_le_mul_of_nonneg_right hM_ge hq_nn
    refine le_trans ?_ hmul
    rcases le_or_gt ((n p : ℝ) * (p : ℝ) ^ 2) 1 with hle1 | hgt1
    · have hmin : min ((n p : ℝ) * (p : ℝ) ^ 2) 1 = (n p : ℝ) * (p : ℝ) ^ 2 := min_eq_left hle1
      have hrew : (n p : ℝ) / (2 * (r : ℝ)) * q = ((n p : ℝ) * (p : ℝ)) ^ 2 / C_den := by
        dsimp only [q, C_den]; rw [hmin]; ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    · have hmin : min ((n p : ℝ) * (p : ℝ) ^ 2) 1 = 1 := min_eq_right hgt1.le
      have hrew : (n p : ℝ) / (2 * (r : ℝ)) * q = (n p : ℝ) / C_den := by
        dsimp only [q, C_den]; rw [hmin]; ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one p) (Nat.cast_nonneg (n p))
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpannedAt (smallLZeroSet r) ρ (n p) (4 * n p) ξ₀}ᶜ
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋂ s ∈ Finset.range M, F s) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_compl)
    _ = ∏ s ∈ Finset.range M, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F s) := hprod
    _ ≤ ∏ _s ∈ Finset.range M, (1 - q) := by gcongr with s hs; exact hF_le s hs
    _ = (1 - q) ^ M := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ (Real.exp (-q)) ^ M := by
        have h0M : 0 ∈ Finset.range M := Finset.mem_range.mpr (Nat.div_pos hrn (by omega))
        exact pow_le_pow_left₀ (measureReal_nonneg.trans (hF_le 0 h0M))
          (Real.one_sub_le_exp_neg q) M
    _ = Real.exp (-((M : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-((n p : ℝ) * (p : ℝ) / C_den)) := Real.exp_le_exp.mpr (by linarith)

/-- Upper bound of `\label{prop-small-L}`: for $2 \le r \le \rho$, $T \lesssim p^{-1}$ for
`smallLZeroSet r`. -/
theorem stochLe_crossOriginHitTime_smallLZeroSet {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (smallLZeroSet r) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ))) := by
  refine stochLe_crossOriginHitTime_of_isBoxSpannedAt_linear (isLowerSet_smallLZeroSet r)
    (a := 1) (b := 4) le_rfl (by decide) zero_lt_one fun n hn ↦ ?_
  simpa [one_mul] using withHighProb_isBoxSpannedAt_smallL hr hρ hn

/-- Lower bound of `\label{prop-small-L}`: by comparison with
`bootstrapZeroSet 2 ⊆ smallLZeroSet r`, $T \gtrsim p^{-1}$ for every $2 \le r$ and $2 \le \rho$. -/
theorem stochGe_crossOriginHitTime_smallLZeroSet {r ρ : ℕ} (hr : 2 ≤ r) (hρ : 2 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (smallLZeroSet r) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ))) := by
  have hbp := ((stochAsymp_def _ _ _).mp
    (stochAsymp_crossOriginHitTime_bootstrapZeroSet (r := 2) (by decide) hρ)).2
  rw [bootstrapGamma_two] at hbp
  exact hbp.mono (Eventually.of_forall fun _ ξ₀ ↦
    ENat.toENNReal_mono (crossOriginHitTime_anti_zeroSet (isLowerSet_bootstrapZeroSet 2)
      (bootstrapZeroSet_two_subset_smallLZeroSet hr) ρ ξ₀))

/-- Tight hitting-time scaling $T \asymp p^{-1}$ for `smallLZeroSet r` when $2 \le r \le \rho$. -/
theorem stochAsymp_crossOriginHitTime_smallLZeroSet {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (smallLZeroSet r) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(1 : ℝ))) :=
  (stochAsymp_def _ _ _).mpr
    ⟨stochLe_crossOriginHitTime_smallLZeroSet hr hρ,
      stochGe_crossOriginHitTime_smallLZeroSet hr (le_trans hr hρ)⟩

/-- **`\label{prop-small-L}`**: The zero-set with minimal counts $(0, 2)$, $(1, 1)$, and $(r, 0)$
(`smallLZeroSet r`, $2 \le r \le \rho$) has pure critical power $\gamma_c = 1$. -/
theorem prop_small_L {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    IsPureCriticalPower (smallLZeroSet r) ρ 1 :=
  isPureCriticalPower_of_stochAsymp zero_lt_one
    (stochAsymp_crossOriginHitTime_smallLZeroSet hr hρ)

/-- **`\label{prop-small-L}` (supercritical-range form)**. -/
theorem prop_small_L_of_isSupercriticalCrossRange {r ρ : ℕ} (hr : 2 ≤ r)
    (hρ : IsSupercriticalCrossRange (smallLZeroSet r) ρ) :
    IsPureCriticalPower (smallLZeroSet r) ρ 1 :=
  prop_small_L hr ((isSupercriticalCrossRange_smallLZeroSet hr).mp hρ)

end PropSmallL

end Papers.arxiv_2305_04378
