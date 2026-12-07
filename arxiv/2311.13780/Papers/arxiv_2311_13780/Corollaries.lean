module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Areshidze, L. -E. Persson, G. Tephnadze,
   "On the divergence of F\'ejer means with respect to Vilenkin systems on the set of measure
   zero", arXiv:2311.13780 (v2), https://arxiv.org/abs/2311.13780. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13780.Divergence

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Walsh Specialization, Partial-Sum Divergence Corollaries, and Source Discrepancy Witnesses

This module proves the Section 4 corollaries of `arXiv:2311.13780v2` (`Theorem_111` for
Walsh–Fejér means and `Theorem_11111` for Vilenkin and Walsh partial sums) directly on the
canonical `Vilenkin.Group` and `Vilenkin.haarMeasure` carriers (specializing to `walshModuli`,
`fun _ ↦ 2`), defines the maximal operators `maximalPartialSum` and `maximalFejerMean`
(`main.tex` L264–267), verifies joint satisfiability of all main-theorem hypotheses on a
non-degenerate uncountable null set in a strictly growing Vilenkin group, and provides explicit
counterexamples witnessing compiled-source indexing discrepancies.

## Main declarations

- `Papers.arxiv_2311_13780.walshModuli`, `Papers.arxiv_2311_13780.walshModuli_def`,
  `Papers.arxiv_2311_13780.walshModuli_two_le`: dyadic Walsh–Paley modulus sequence `m ≡ 2`.
- `Papers.arxiv_2311_13780.maximalPartialSum`,
  `Papers.arxiv_2311_13780.maximalFejerMean`: maximal operators `S* f` and `σ* f` in `[0, ∞]`.
- `Papers.arxiv_2311_13780.walshFejerMean_divergent_on_measure_zero`,
  `Papers.arxiv_2311_13780.walshFejerMean_divergent_on_measure_zero_Lp`,
  `Papers.arxiv_2311_13780.walshFejerMeanMultiplier_divergent_on_measure_zero`: Walsh–Fejér
  divergence on any dyadic Haar-null set (`Theorem_111`).
- `Papers.arxiv_2311_13780.vilenkinPartialSum_divergent_on_measure_zero`,
  `Papers.arxiv_2311_13780.vilenkinPartialSum_divergent_on_measure_zero_Lp`,
  `Papers.arxiv_2311_13780.walshPartialSum_divergent_on_measure_zero`,
  `Papers.arxiv_2311_13780.walshPartialSum_divergent_on_measure_zero_Lp`: divergence of
  Vilenkin and Walsh Fourier partial sums on any null set (`Theorem_11111`).
- `Papers.arxiv_2311_13780.unboundedVilenkinNullSet_divergent_witness`: joint intended-domain
  witness on an uncountable null subset of `Vilenkin.Group (fun k ↦ k + 2)`.
- `Papers.arxiv_2311_13780.fejerMean_zeroIdx_ne_multiplier_counterexample`,
  `Papers.arxiv_2311_13780.fejerKernel_zeroIdx_ne_multiplier_counterexample`,
  `Papers.arxiv_2311_13780.fourierCoeff_unshifted_counterexample`: explicit counterexamples
  witnessing the compiled-source indexing discrepancies documented in
  `README.md#formalization-notes`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.13780v2`):
- Dyadic modulus specialization (L236) and maximal operators (L264–267):
  `Papers.arxiv_2311_13780.walshModuli`,
  `Papers.arxiv_2311_13780.maximalPartialSum`,
  `Papers.arxiv_2311_13780.maximalFejerMean`.
- `Theorem_111` (L390–392):
  `Papers.arxiv_2311_13780.walshFejerMean_divergent_on_measure_zero`,
  `Papers.arxiv_2311_13780.walshFejerMean_divergent_on_measure_zero_Lp`,
  `Papers.arxiv_2311_13780.walshFejerMeanMultiplier_divergent_on_measure_zero`.
- `Theorem_11111` (L399–401):
  `Papers.arxiv_2311_13780.vilenkinPartialSum_divergent_on_measure_zero`,
  `Papers.arxiv_2311_13780.vilenkinPartialSum_divergent_on_measure_zero_Lp`,
  `Papers.arxiv_2311_13780.walshPartialSum_divergent_on_measure_zero`,
  `Papers.arxiv_2311_13780.walshPartialSum_divergent_on_measure_zero_Lp`.
- Source discrepancy witnesses (L259–261, L355, L364–365):
  `Papers.arxiv_2311_13780.fejerMean_zeroIdx_ne_multiplier_counterexample`,
  `Papers.arxiv_2311_13780.fejerKernel_zeroIdx_ne_multiplier_counterexample`,
  `Papers.arxiv_2311_13780.fourierCoeff_unshifted_counterexample`.

## Formalization Notes

Documents and witnesses two compiled-source indexing discrepancies (`L259–261` and
`L355/L364–365`); see `README.md#formalization-notes`.
-/

public section

open Filter Set Finset MeasureTheory PaperLib
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_13780

/-! ### Section 1: Dyadic Specialization, Maximal Operators, and Corollaries -/

/-- Constant modulus sequence `m ≡ 2` defining the Walsh–Paley system (`main.tex` L236). -/
def walshModuli : ℕ → ℕ :=
  fun _ ↦ 2

/-- Pointwise value `walshModuli k = 2`. -/
@[simp]
theorem walshModuli_apply (k : ℕ) : walshModuli k = 2 := by
  rw [walshModuli]

/-- Definitional formula for `walshModuli`. -/
theorem walshModuli_def : walshModuli = fun _ ↦ 2 :=
  funext walshModuli_apply

/-- Standing Vilenkin modulus lower bound `2 ≤ walshModuli k` for all `k`. -/
theorem walshModuli_two_le : ∀ k, 2 ≤ walshModuli k := by
  intro k
  rw [walshModuli_apply]

/-- Maximal partial sum operator `S* f(x) = ⨆ n, ‖S_n f(x)‖` in `[0, ∞]` (`main.tex` L266). -/
noncomputable def maximalPartialSum (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ, (‖Vilenkin.partialSum m hm n f x‖₊ : ℝ≥0∞)

/-- Definitional formula for `maximalPartialSum`. -/
theorem maximalPartialSum_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    maximalPartialSum m hm f x =
      ⨆ n : ℕ, (‖Vilenkin.partialSum m hm n f x‖₊ : ℝ≥0∞) := by
  rw [maximalPartialSum]

/-- Maximal Fejér mean operator `σ* f(x) = ⨆ n, ‖σ_n f(x)‖` in `[0, ∞]` (`main.tex` L267). -/
noncomputable def maximalFejerMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ, (‖Vilenkin.fejerMean m hm n f x‖₊ : ℝ≥0∞)

/-- Definitional formula for `maximalFejerMean`. -/
theorem maximalFejerMean_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    maximalFejerMean m hm f x =
      ⨆ n : ℕ, (‖Vilenkin.fejerMean m hm n f x‖₊ : ℝ≥0∞) := by
  rw [maximalFejerMean]

/-- For `1 ≤ p < ∞` and any dyadic Haar-null set `E ⊆ Vilenkin.Group walshModuli`, there exists
`f ∈ L^p(G_2, μ)` whose canonical Walsh–Fejér means `Vilenkin.fejerMean` diverge at every `x ∈ E`
(`Theorem_111`). -/
theorem walshFejerMean_divergent_on_measure_zero {p : ℝ} (hp : 1 ≤ p)
    {E : Set (Vilenkin.Group walshModuli)}
    (hE : Vilenkin.haarMeasure walshModuli walshModuli_two_le E = 0) :
    ∃ f : Vilenkin.Group walshModuli → ℂ,
      MemLp f (ENNReal.ofReal p) (Vilenkin.haarMeasure walshModuli walshModuli_two_le) ∧
      ∀ x ∈ E, ¬ ∃ L : ℂ,
        Tendsto (fun n ↦ Vilenkin.fejerMean walshModuli walshModuli_two_le n f x) atTop (𝓝 L) :=
  vilenkinFejerMean_divergent_on_measure_zero walshModuli_two_le hp hE

/-- Bundled `Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure walshModuli walshModuli_two_le)`
existence of a function whose Walsh–Fejér means diverge at every `x ∈ E` (`Theorem_111`). -/
theorem walshFejerMean_divergent_on_measure_zero_Lp {p : ℝ} (hp : 1 ≤ p)
    {E : Set (Vilenkin.Group walshModuli)}
    (hE : Vilenkin.haarMeasure walshModuli walshModuli_two_le E = 0) :
    ∃ f : Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure walshModuli walshModuli_two_le),
      ∀ x ∈ E, ¬ ∃ L : ℂ,
        Tendsto (fun n ↦
          Vilenkin.fejerMean walshModuli walshModuli_two_le n
            (f : Vilenkin.Group walshModuli → ℂ) x)
          atTop (𝓝 L) :=
  vilenkinFejerMean_divergent_on_measure_zero_Lp walshModuli_two_le hp hE

/-- Triangular-multiplier Walsh–Fejér divergence on any dyadic Haar-null set (`Theorem_111`,
`main.tex` L259 RHS convention). -/
theorem walshFejerMeanMultiplier_divergent_on_measure_zero {p : ℝ} (hp : 1 ≤ p)
    {E : Set (Vilenkin.Group walshModuli)}
    (hE : Vilenkin.haarMeasure walshModuli walshModuli_two_le E = 0) :
    ∃ f : Vilenkin.Group walshModuli → ℂ,
      MemLp f (ENNReal.ofReal p) (Vilenkin.haarMeasure walshModuli walshModuli_two_le) ∧
      ∀ x ∈ E, ¬ ∃ L : ℂ,
        Tendsto (fun n ↦ fejerMeanMultiplier walshModuli walshModuli_two_le n f x)
          atTop (𝓝 L) :=
  fejerMeanMultiplier_divergent_on_measure_zero walshModuli_two_le hp hE

/-- For `1 ≤ p < ∞` and any `Vilenkin.haarMeasure m hm`-null set `E ⊆ Vilenkin.Group m`
(`∀ k, 2 ≤ m k`), there exists `f ∈ L^p(G_m, μ)` whose Vilenkin–Fourier partial sums
`Vilenkin.partialSum m hm n f x` diverge at every point `x ∈ E` (`Theorem_11111`). -/
theorem vilenkinPartialSum_divergent_on_measure_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp : 1 ≤ p) {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    ∃ f : Vilenkin.Group m → ℂ,
      MemLp f (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) ∧
      ∀ x ∈ E, ¬ ∃ L : ℂ, Tendsto (fun n ↦ Vilenkin.partialSum m hm n f x) atTop (𝓝 L) := by
  obtain ⟨f, hf_mem, hf_div⟩ := vilenkinFejerMean_divergent_on_measure_zero hm hp hE
  exact ⟨f, hf_mem, fun x hx ↦
    not_tendsto_partialSum_of_not_tendsto_fejerMean m hm f x (hf_div x hx)⟩

/-- Bundled `Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm)` existence of a function whose
Vilenkin–Fourier partial sums diverge at every point `x ∈ E` (`Theorem_11111`). -/
theorem vilenkinPartialSum_divergent_on_measure_zero_Lp {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp : 1 ≤ p) {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    ∃ f : Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm),
      ∀ x ∈ E, ¬ ∃ L : ℂ,
        Tendsto (fun n ↦ Vilenkin.partialSum m hm n (f : Vilenkin.Group m → ℂ) x) atTop (𝓝 L) := by
  obtain ⟨f, hf_div⟩ := vilenkinFejerMean_divergent_on_measure_zero_Lp hm hp hE
  exact ⟨f, fun x hx ↦
    not_tendsto_partialSum_of_not_tendsto_fejerMean
      m hm (f : Vilenkin.Group m → ℂ) x (hf_div x hx)⟩

/-- For `1 ≤ p < ∞` and any dyadic Haar-null set `E ⊆ Vilenkin.Group walshModuli`, there exists
`f ∈ L^p(G_2, μ)` whose Walsh–Fourier partial sums diverge at every point `x ∈ E`
(`Theorem_11111`). -/
theorem walshPartialSum_divergent_on_measure_zero {p : ℝ} (hp : 1 ≤ p)
    {E : Set (Vilenkin.Group walshModuli)}
    (hE : Vilenkin.haarMeasure walshModuli walshModuli_two_le E = 0) :
    ∃ f : Vilenkin.Group walshModuli → ℂ,
      MemLp f (ENNReal.ofReal p) (Vilenkin.haarMeasure walshModuli walshModuli_two_le) ∧
      ∀ x ∈ E, ¬ ∃ L : ℂ,
        Tendsto (fun n ↦ Vilenkin.partialSum walshModuli walshModuli_two_le n f x) atTop (𝓝 L) :=
  vilenkinPartialSum_divergent_on_measure_zero walshModuli_two_le hp hE

/-- Bundled `Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure walshModuli walshModuli_two_le)`
existence of a function whose Walsh–Fourier partial sums diverge at every point `x ∈ E`
(`Theorem_11111`). -/
theorem walshPartialSum_divergent_on_measure_zero_Lp {p : ℝ} (hp : 1 ≤ p)
    {E : Set (Vilenkin.Group walshModuli)}
    (hE : Vilenkin.haarMeasure walshModuli walshModuli_two_le E = 0) :
    ∃ f : Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure walshModuli walshModuli_two_le),
      ∀ x ∈ E, ¬ ∃ L : ℂ,
        Tendsto (fun n ↦
          Vilenkin.partialSum walshModuli walshModuli_two_le n
            (f : Vilenkin.Group walshModuli → ℂ) x)
          atTop (𝓝 L) :=
  vilenkinPartialSum_divergent_on_measure_zero_Lp walshModuli_two_le hp hE

/-! ### Section 2: Concrete Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain witness verifying simultaneous satisfiability on a genuinely unbounded
Vilenkin group (`m k = k + 2`, `p = 2`) and an uncountable null subset
`E = {x | ∀ k, x (2 * k) = 0}` admitting an injection from `ℕ → Bool`. -/
theorem unboundedVilenkinNullSet_divergent_witness :
    let m : ℕ → ℕ := fun k ↦ k + 2
    let E : Set (Vilenkin.Group m) := {x | ∀ k : ℕ, x (2 * k) = 0}
    ∃ hm : (∀ k, 2 ≤ m k),
      (∃ φ : (ℕ → Bool) → Vilenkin.Group m, Function.Injective φ ∧ ∀ b, φ b ∈ E) ∧
      Vilenkin.haarMeasure m hm E = 0 ∧
      ∃ f : Vilenkin.Group m → ℂ,
        MemLp f (ENNReal.ofReal 2) (Vilenkin.haarMeasure m hm) ∧
        ∀ x ∈ E, ¬ ∃ L : ℂ, Tendsto (fun n ↦ Vilenkin.fejerMean m hm n f x) atTop (𝓝 L) := by
  let m : ℕ → ℕ := fun k ↦ k + 2
  let E : Set (Vilenkin.Group m) := {x | ∀ k : ℕ, x (2 * k) = 0}
  have hm : ∀ k, 2 ≤ m k := fun k ↦ by dsimp only [m]; omega
  have hm_pos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by decide) (hm k)
  let φ : (ℕ → Bool) → Vilenkin.Group m := fun b k ↦
    if k % 2 = 0 then 0 else if b (k / 2) then 1 else 0
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ h
    ext n
    have hval := congrArg (fun g ↦ g (2 * n + 1)) h
    have hdiv : (2 * n + 1) / 2 = n := by omega
    dsimp only [φ] at hval
    rw [ite_eq_right (by omega), hdiv] at hval
    have h10 : (1 : ZMod (m (2 * n + 1))) ≠ 0 := by
      intro heq
      have hv := congrArg ZMod.val heq
      have hlt : 1 < m (2 * n + 1) := by dsimp only [m]; omega
      have h1 : (1 : ZMod (m (2 * n + 1))) = ((1 : ℕ) : ZMod (m (2 * n + 1))) := by simp
      rw [h1, ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    cases hb1 : b₁ n <;> cases hb2 : b₂ n <;> simp_all
  have hφ_mem : ∀ b, φ b ∈ E := by
    intro b k
    dsimp only [φ]
    rw [ite_eq_left (by omega)]
  have hE_null : Vilenkin.haarMeasure m hm E = 0 := by
    have _ : ∀ k, NeZero (m k) := fun k ↦ ⟨(hm_pos k).ne'⟩
    have _ : ∀ k, IsProbabilityMeasure
        ((m k : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m k))) := by
      intro k
      constructor
      simp only [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
        ZMod.card, ENat.toENNReal_coe]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (hm_pos k).ne') (ENNReal.natCast_ne_top _)
    have hle : ∀ N : ℕ, Vilenkin.haarMeasure m hm E ≤ (2⁻¹ : ℝ≥0∞) ^ N := by
      intro N
      let s : Finset ℕ := (Finset.range N).image (2 * ·)
      let C : Set (Vilenkin.Group m) := (s : Set ℕ).pi (fun _ ↦ {0})
      have hEC : E ⊆ C := by
        intro x hx j hj
        rw [Finset.mem_coe, Finset.mem_image] at hj
        obtain ⟨k, _, rfl⟩ := hj
        exact hx k
      have hC_meas : Vilenkin.haarMeasure m hm C =
          ∏ j ∈ s, ((m j : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m j))) {0} := by
        rw [Vilenkin.haarMeasure_def]
        exact Measure.infinitePi_pi _ (fun _ _ ↦ trivial)
      have hprod : ∏ j ∈ s,
          ((m j : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m j))) {0} ≤ (2⁻¹ : ℝ≥0∞) ^ N := by
        have hle_term : ∀ j ∈ s,
            ((m j : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m j))) {0} ≤ (2⁻¹ : ℝ≥0∞) := by
          intro j _
          simp only [smul_apply, smul_eq_mul,
            Measure.count_singleton' (by trivial : MeasurableSet ({0} : Set (ZMod (m j)))),
            mul_one]
          exact ENNReal.inv_le_inv.2 (by exact_mod_cast hm j)
        calc ∏ j ∈ s, ((m j : ℝ≥0∞)⁻¹ • Measure.count : Measure (ZMod (m j))) {0}
            ≤ ∏ _j ∈ s, (2⁻¹ : ℝ≥0∞) := Finset.prod_le_prod hle_term
          _ = (2⁻¹ : ℝ≥0∞) ^ s.card := Finset.prod_const _
          _ = (2⁻¹ : ℝ≥0∞) ^ N := by
              congr 1
              rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
      exact (measure_mono hEC).trans (hC_meas ▸ hprod)
    have htend_real : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have htend : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ N) atTop (𝓝 0) := by
      have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real)
      simp only [Function.comp_def, ENNReal.ofReal_zero] at hcomp
      refine hcomp.congr fun N ↦ ?_
      have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [ENNReal.ofReal_pow (by norm_num), ← h2]
    exact le_zero_iff.1 (ge_of_tendsto htend (Filter.Eventually.of_forall hle))
  obtain ⟨f, hf_mem, hf_div⟩ :=
    vilenkinFejerMean_divergent_on_measure_zero hm (by norm_num : (1 : ℝ) ≤ 2) hE_null
  exact ⟨hm, ⟨φ, hφ_inj, hφ_mem⟩, hE_null, f, hf_mem, hf_div⟩

/-! ### Section 3: Explicit Counterexamples for Source Discrepancies -/

/-- Counterexample witnessing that with `S_k f = ∑ j < k, f^(j) ψ_j`, the zero-indexed Cesàro
average `n⁻¹ ∑ k < n, S_k f` (`Vilenkin.fejerMean`) differs from the triangular-multiplier sum
`∑ k < n, (1 - k / n) f^(k) ψ_k` (`fejerMeanMultiplier`) at `m = walshModuli`, `f = ψ_0 = 1`,
`n = 1`, `x = 0` (`0 ≠ 1`). -/
theorem fejerMean_zeroIdx_ne_multiplier_counterexample :
    ∃ (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Vilenkin.Group m → ℂ) (n : ℕ) (x : Vilenkin.Group m),
      Integrable f (Vilenkin.haarMeasure m hm) ∧
      1 ≤ n ∧
      (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, Vilenkin.partialSum m hm k f x ≠
        ∑ k ∈ Finset.range n,
          (1 - (k : ℂ) / (n : ℂ)) * Vilenkin.fourierCoeff m hm f k *
            Vilenkin.vilenkinFun m k x := by
  refine ⟨walshModuli, walshModuli_two_le, Vilenkin.vilenkinFun walshModuli 0, 1, 0,
    (Vilenkin.memLp_vilenkinFun walshModuli_two_le 0 1).integrable le_rfl, le_rfl, ?_⟩
  simp [Vilenkin.fourierCoeff_vilenkinFun]

/-- Counterexample witnessing that with `D_k = ∑ j < k, ψ_j`, the zero-indexed Cesàro average
`n⁻¹ ∑ k < n, D_k` (`Vilenkin.fejerKernel`) differs from `∑ k < n, (1 - k / n) ψ_k`
(`fejerKernelMultiplier`) at `m = walshModuli`, `n = 1`, `x = 0` (`0 ≠ 1`). -/
theorem fejerKernel_zeroIdx_ne_multiplier_counterexample :
    ∃ (m : ℕ → ℕ) (n : ℕ) (x : Vilenkin.Group m),
      (∀ k, 2 ≤ m k) ∧
      1 ≤ n ∧
      (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, Vilenkin.dirichletKernel m k x ≠
        ∑ k ∈ Finset.range n, (1 - (k : ℂ) / (n : ℂ)) * Vilenkin.vilenkinFun m k x := by
  refine ⟨walshModuli, 1, 0, walshModuli_two_le, le_rfl, ?_⟩
  simp

/-- Counterexample witnessing the shifted Fourier coefficient discrepancy: for `m = walshModuli`,
`E = {0}`, and `p = 2`, there exist `l ≥ 1` and a frequency `k` in block `l`
(`M_{α_l} + M_{β_{l+1}} ≤ k < M_{α_{l+1}} + M_{β_{l+1}}`) where the unshifted coefficient `c_k^l`
vanishes (`= 0`) while the actual Fourier coefficient `f^(k) = c_{k - M_{β_{l+1}}}^l` is nonzero. -/
theorem fourierCoeff_unshifted_counterexample :
    let m := walshModuli
    let hm := walshModuli_two_le
    let E : Set (Vilenkin.Group m) := {0}
    ∃ (hE : Vilenkin.haarMeasure m hm E = 0) (l k : ℕ),
      1 ≤ l ∧
      k ∈ Finset.Ico
        (Vilenkin.radix m (alphaSeq hm hE l) + Vilenkin.radix m (betaSeq hm hE (l + 1)))
        (Vilenkin.radix m (alphaSeq hm hE (l + 1)) + Vilenkin.radix m (betaSeq hm hE (l + 1))) ∧
      Vilenkin.fourierCoeff m hm (divergentFun hm hE (by norm_num : (1 : ℝ) ≤ 2)) k ≠
        blockPolyCoeff hm hE l k := by
  have hE : Vilenkin.haarMeasure walshModuli walshModuli_two_le
      ({0} : Set (Vilenkin.Group walshModuli)) = 0 := by
    have hle : ∀ N : ℕ, Vilenkin.haarMeasure walshModuli walshModuli_two_le
        ({0} : Set (Vilenkin.Group walshModuli)) ≤ (2⁻¹ : ℝ≥0∞) ^ N := by
      intro N
      have hsub : ({0} : Set (Vilenkin.Group walshModuli)) ⊆
          Vilenkin.cylinder walshModuli N 0 := by
        intro y hy
        rw [Set.mem_singleton_iff.1 hy]
        exact Vilenkin.mem_cylinder_self walshModuli N 0
      calc Vilenkin.haarMeasure walshModuli walshModuli_two_le
            ({0} : Set (Vilenkin.Group walshModuli))
          ≤ Vilenkin.haarMeasure walshModuli walshModuli_two_le
              (Vilenkin.cylinder walshModuli N 0) := measure_mono hsub
        _ = (Vilenkin.radix walshModuli N : ℝ≥0∞)⁻¹ :=
            Vilenkin.haarMeasure_cylinder walshModuli_two_le N 0
        _ = ((2 : ℝ≥0∞) ^ N)⁻¹ := by
            rw [walshModuli_def, Vilenkin.radix_const_two, Nat.cast_pow, Nat.cast_ofNat]
        _ = (2⁻¹ : ℝ≥0∞) ^ N := ENNReal.inv_pow
    have htend_real : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have htend : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ N) atTop (𝓝 0) := by
      have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real)
      simp only [Function.comp_def, ENNReal.ofReal_zero] at hcomp
      refine hcomp.congr fun N ↦ ?_
      have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [ENNReal.ofReal_pow (by norm_num), ← h2]
    exact le_zero_iff.1 (ge_of_tendsto htend (Filter.Eventually.of_forall hle))
  obtain ⟨l, hl_mem, hl_pos⟩ :=
    (mem_blockSet_infinite walshModuli_two_le hE
      (Set.mem_singleton (0 : Vilenkin.Group walshModuli))).exists_gt 0
  have hmem_block : (0 : Vilenkin.Group walshModuli) ∈ blockSet walshModuli_two_le hE l := hl_mem
  have hnorm : ‖blockPoly walshModuli_two_le hE l 0‖ = 1 := by
    rw [norm_blockPoly, Set.indicator_of_mem hmem_block]
  have hne_poly : blockPoly walshModuli_two_le hE l 0 ≠ 0 := by
    intro h0
    simp [h0] at hnorm
  rw [blockPoly_def] at hne_poly
  have hex : ∃ u ∈ Finset.Ico
      (Vilenkin.radix walshModuli (alphaSeq walshModuli_two_le hE l))
      (Vilenkin.radix walshModuli (alphaSeq walshModuli_two_le hE (l + 1))),
      blockPolyCoeff walshModuli_two_le hE l u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne_poly
    exact Finset.sum_eq_zero fun u hu ↦ by rw [hall u hu, zero_mul]
  obtain ⟨u, hu, hu_ne⟩ := hex
  set shift := Vilenkin.radix walshModuli (betaSeq walshModuli_two_le hE (l + 1))
  set k := u + shift
  have hk_mem : k ∈ Finset.Ico
      (Vilenkin.radix walshModuli (alphaSeq walshModuli_two_le hE l) + shift)
      (Vilenkin.radix walshModuli (alphaSeq walshModuli_two_le hE (l + 1)) + shift) := by
    rw [Finset.mem_Ico] at hu ⊢
    omega
  have hk_notMem : k ∉ Finset.Ico
      (Vilenkin.radix walshModuli (alphaSeq walshModuli_two_le hE l))
      (Vilenkin.radix walshModuli (alphaSeq walshModuli_two_le hE (l + 1))) := by
    rw [Finset.mem_Ico]
    have hlt := Vilenkin.radix_strictMono walshModuli_two_le
      (alphaSeq_lt_betaSeq walshModuli_two_le hE (l + 1))
    intro ⟨_, hkup⟩
    omega
  have hf_eq : Vilenkin.fourierCoeff walshModuli walshModuli_two_le
      (divergentFun walshModuli_two_le hE (by norm_num : (1 : ℝ) ≤ 2)) k =
      blockPolyCoeff walshModuli_two_le hE l u := by
    rw [fourierCoeff_divergentFun_mem walshModuli_two_le hE
      (by norm_num : (1 : ℝ) ≤ 2) hk_mem]
    dsimp only [k, shift]
    rw [Nat.add_sub_cancel]
  have hc_zero : blockPolyCoeff walshModuli_two_le hE l k = 0 :=
    blockPolyCoeff_eq_zero_of_notMem walshModuli_two_le hE hk_notMem
  refine ⟨hE, l, k, hl_pos, hk_mem, ?_⟩
  rw [hf_eq, hc_zero]
  exact hu_ne

end Papers.arxiv_2311_13780
