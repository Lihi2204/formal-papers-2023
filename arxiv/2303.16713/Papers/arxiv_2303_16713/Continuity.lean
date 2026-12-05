module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Michał Gaczkowski,
   Przemysław Górka, "Maximal operator in H\"older spaces", arXiv:2303.16713 (v1),
   https://arxiv.org/abs/2303.16713. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16713.Boundedness

import Papers.arxiv_2303_16713.PeriodicDiscontinuity

/-!
# Continuity and Endpoint Discontinuity of the Maximal Operator Between Hölder Spaces

This module formalizes Section 4 of Bies–Gaczkowski–Górka (`arXiv:2303.16713v1`). On a metric
measure space $(X, d, \mu)$ whose Borel measure is positive on nonempty open sets, finite on
bounded sets, and satisfies Buckley's $\delta$-annular decay property for $\delta \in (0, 1]$,
the centered Hardy–Littlewood maximal operator is continuous from
$C_b^{0,\alpha(\cdot)}(X, \mathbb{R})$ (`TauCeti.VariableHolderSpace α ℝ`) to
$C_b^{0,\beta(\cdot)}(X, \mathbb{R})$ (`TauCeti.VariableHolderSpace β ℝ`) whenever
$0 < \alpha(x) \le \delta$, $0 \le \beta(x)$, and $\sup_{x \in X} \beta(x) / \alpha(x) < 1$.
Conversely, at the endpoint $\beta = \alpha \equiv 1$ on $(\mathbb{R}, \mathrm{volume})$, the
maximal operator fails to be continuous on $C_b^{0,1}(\mathbb{R})$.

## Main declarations

* `Papers.arxiv_2303_16713.maximalVariableHolderLower`,
  `Papers.arxiv_2303_16713.norm_maximalVariableHolderLower_le`: target-lowered variable-exponent
  maximal operator mapping `TauCeti.VariableHolderSpace α ℝ` into `TauCeti.VariableHolderSpace β ℝ`
  when `0 < α x ≤ δ`, `0 ≤ β x`, and `(⨆ x : X, ENNReal.ofReal (β x / α x)) < 1`.
* `Papers.arxiv_2303_16713.continuous_maximalVariableHolderLower`: continuity of
  `maximalVariableHolderLower` from `TauCeti.VariableHolderSpace α ℝ` to
  `TauCeti.VariableHolderSpace β ℝ`.
* `Papers.arxiv_2303_16713.iSup_ofReal_div_lt_one_iff_bddAbove_and_sSup_lt_one`,
  `Papers.arxiv_2303_16713.continuous_maximalVariableHolderLower_of_sSup_lt_one`: guarded
  real-`sSup` characterization of the uniform ratio gap on nonempty spaces and the resulting
  continuity corollary.
* `Papers.arxiv_2303_16713.maximalVariableHolderMin`,
  `Papers.arxiv_2303_16713.continuous_maximalVariableHolderMin`: generalized truncated-exponent
  maximal operator and continuity under `(⨆ x : X, ENNReal.ofReal (β x / min (α x) δ)) < 1`.
* `Papers.arxiv_2303_16713.exists_nonconst_variable_exponents_continuous_maximal`:
  intended-domain joint non-vacuity witness on $(\mathbb{R}, \mathrm{volume})$ with genuinely
  non-constant exponents $\alpha$ and $\beta$.
* `Papers.arxiv_2303_16713.exists_tendsto_holderSpace_one_and_not_tendsto_maximal`,
  `Papers.arxiv_2303_16713.exists_tendsto_variableHolderSpace_one_and_not_tendsto_maximal`,
  `Papers.arxiv_2303_16713.not_continuous_maximalHolder_one_real`,
  `Papers.arxiv_2303_16713.not_continuous_maximalVariableHolder_one_real`: failure of sequential
  continuity and continuity of the maximal operator on `TauCeti.HolderSpace 1 ℝ ℝ` and
  `TauCeti.VariableHolderSpace (fun _ : ℝ ↦ (1 : ℝ)) ℝ`.

## Source correspondence

Corresponds to `HLMaximalFunctionJFA.tex` (`arXiv:2303.16713v1`,
Section 4, lines 414–555):
* Lines 415–423 (target-lowered operator $M \colon C^{0,\alpha(\cdot)}(X) \to
  C^{0,\beta(\cdot)}(X)$ and norm boundedness):
  `Papers.arxiv_2303_16713.maximalVariableHolderLower`,
  `Papers.arxiv_2303_16713.norm_maximalVariableHolderLower_le`.
* Lines 415–444 (Theorem 4.1, continuity under $\sup_{x \in X} \beta(x) / \alpha(x) < 1$):
  `Papers.arxiv_2303_16713.continuous_maximalVariableHolderLower`,
  `Papers.arxiv_2303_16713.iSup_ofReal_div_lt_one_iff_bddAbove_and_sSup_lt_one`,
  `Papers.arxiv_2303_16713.continuous_maximalVariableHolderLower_of_sSup_lt_one`,
  `Papers.arxiv_2303_16713.maximalVariableHolderMin`,
  `Papers.arxiv_2303_16713.continuous_maximalVariableHolderMin`.
* `\label{prz}` (Theorem 4.2, lines 445–447 and 549–555, discontinuity on $C^{0,1}(\mathbb{R})$):
  `Papers.arxiv_2303_16713.exists_tendsto_holderSpace_one_and_not_tendsto_maximal`,
  `Papers.arxiv_2303_16713.exists_tendsto_variableHolderSpace_one_and_not_tendsto_maximal`,
  `Papers.arxiv_2303_16713.not_continuous_maximalHolder_one_real`,
  `Papers.arxiv_2303_16713.not_continuous_maximalVariableHolder_one_real`.

## Formalization notes

Summarizes the repair recorded in `README.md#formalization-notes`:
1. **Source location**: `HLMaximalFunctionJFA.tex`
   (`arXiv:2303.16713v1`), Section 4, Theorem 4.1 (line 416) and its proof (lines 423 and 429).
2. **Mathematical issue**: Line 416 states $\alpha \colon X \to (0, 1]$ while assuming only the
   $\delta$-annular decay property for $\delta \in (0, 1]$, and lines 423 and 429 apply Theorem 3.1
   (`\label{t1}`) directly to $C^{0,\alpha(\cdot)}(X)$, which requires $\alpha \colon X \to
   [0, \delta]$. When $\delta < \beta(x) < \alpha(x) \le 1$, the maximal function of an
   $\alpha$-Hölder profile need not belong to $C^{0,\beta(\cdot)}(X)$.
3. **Counterexample disproof**: Formalized in `Papers.arxiv_2303_16713.ExponentSharpness`.
4. **Sharp repair**: `Papers.arxiv_2303_16713.continuous_maximalVariableHolderLower` replaces
   $\alpha \colon X \to (0, 1]$ by $\alpha \colon X \to (0, \delta]$, matching the proof at lines
   423 and 429, while `Papers.arxiv_2303_16713.continuous_maximalVariableHolderMin` recovers
   continuity for general $\alpha > 0$ (in particular $\alpha \colon X \to (0, 1]$) whenever
   $\sup_{x \in X} \beta(x) / \min(\alpha(x), \delta) < 1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_16713

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Target-Lowered Variable-Exponent Maximal Operator and Continuity -/

section MaximalVariableHolderLower

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Bundled centered Hardy–Littlewood maximal operator mapping `TauCeti.VariableHolderSpace α ℝ`
into the lower-exponent space `TauCeti.VariableHolderSpace β ℝ` when `0 < δ ≤ 1`, `μ` satisfies
`HasAnnularDecay μ δ`, `0 < α x ≤ δ`, `0 ≤ β x`, and
`(⨆ x : X, ENNReal.ofReal (β x / α x)) < 1`. -/
noncomputable def maximalVariableHolderLower (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnBounded μ] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ]
    {α β : X → ℝ} (hα0 : ∀ x, 0 < α x) (hαδ : ∀ x, α x ≤ δ) (hβ0 : ∀ x, 0 ≤ β x)
    (hsup : (⨆ x : X, ENNReal.ofReal (β x / α x)) < 1)
    (f : TauCeti.VariableHolderSpace α ℝ) : TauCeti.VariableHolderSpace β ℝ :=
  TauCeti.VariableHolderSpace.ofExponentLeCLM hβ0
    (TauCeti.le_of_iSup_ofReal_div_lt_one hα0 hβ0 hsup)
    (maximalVariableHolder μ hδ0 hδ1 (fun x ↦ (hα0 x).le) hαδ f)

section API

variable (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]
  {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ]
  {α β : X → ℝ} (hα0 : ∀ x, 0 < α x) (hαδ : ∀ x, α x ≤ δ)
  (hβ0 : ∀ x, 0 ≤ β x)
  (hsup : (⨆ x : X, ENNReal.ofReal (β x / α x)) < 1)

/-- Explicit definition of `maximalVariableHolderLower` via `ofExponentLeCLM` and
`maximalVariableHolder`. -/
theorem maximalVariableHolderLower_def (f : TauCeti.VariableHolderSpace α ℝ) :
    maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0 hsup f =
      TauCeti.VariableHolderSpace.ofExponentLeCLM hβ0
        (TauCeti.le_of_iSup_ofReal_div_lt_one hα0 hβ0 hsup)
        (maximalVariableHolder μ hδ0 hδ1 (fun x ↦ (hα0 x).le) hαδ f) := by
  rfl

@[simp, grind =] theorem maximalVariableHolderLower_apply
    (f : TauCeti.VariableHolderSpace α ℝ) (x : X) :
    maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0 hsup f x =
      realMaximalFunction μ (f : X → ℝ) x := by
  rw [maximalVariableHolderLower_def, TauCeti.VariableHolderSpace.ofExponentLeCLM_apply,
    maximalVariableHolder_apply]

@[simp, grind =] theorem toBoundedContinuousFunction_maximalVariableHolderLower
    (f : TauCeti.VariableHolderSpace α ℝ) :
    (maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0 hsup f).toBoundedContinuousFunction =
      maximalBCF μ hδ0 f.toBoundedContinuousFunction := by
  rw [maximalVariableHolderLower_def,
    TauCeti.VariableHolderSpace.toBoundedContinuousFunction_ofExponentLeCLM,
    toBoundedContinuousFunction_maximalVariableHolder]

@[simp, grind =] theorem maximalVariableHolderLower_zero :
    maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0 hsup 0 = 0 := by
  simp [maximalVariableHolderLower_def]

/-- Scalar homogeneity of `maximalVariableHolderLower` for `c : ℝ`. -/
theorem maximalVariableHolderLower_smul (c : ℝ) (f : TauCeti.VariableHolderSpace α ℝ) :
    maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0 hsup (c • f) =
      |c| • maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0 hsup f := by
  rw [maximalVariableHolderLower_def, maximalVariableHolderLower_def,
    maximalVariableHolder_smul, map_smul]

/-- Quantitative norm bound for `maximalVariableHolderLower` in terms of `annularDecayConst μ δ`. -/
theorem norm_maximalVariableHolderLower_le (f : TauCeti.VariableHolderSpace α ℝ) :
    ‖maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0 hsup f‖ ≤
      3 * (1 + max 7 (1 + 12 * annularDecayConst μ δ * 2 ^ δ)) * ‖f‖ := by
  rw [maximalVariableHolderLower_def, mul_assoc]
  exact (TauCeti.VariableHolderSpace.norm_ofExponentLeCLM_apply_le _ _ _).trans
    (mul_le_mul_of_nonneg_left
      (norm_maximalVariableHolder_le μ hδ0 hδ1 (fun x ↦ (hα0 x).le) hαδ f)
      (by norm_num))

/-- Continuity of the centered Hardy–Littlewood maximal operator from
`TauCeti.VariableHolderSpace α ℝ` to `TauCeti.VariableHolderSpace β ℝ`: when `0 < δ ≤ 1`,
`(X, d, μ)` satisfies `HasAnnularDecay μ δ`, `0 < α x ≤ δ`, `0 ≤ β x`, and
`(⨆ x : X, ENNReal.ofReal (β x / α x)) < 1`, the map `maximalVariableHolderLower` is continuous. -/
theorem continuous_maximalVariableHolderLower :
    Continuous (maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0 hsup) := by
  refine continuous_iff_seqContinuous.mpr fun u f hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  set B₀ : ℝ := max (((Finset.range N).sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ) (‖f‖ + 1)
  have hu_bdd : ∀ n, ‖u n‖ ≤ B₀ := fun n ↦ by
    rcases lt_or_ge n N with hn | hn
    · have hle : ‖u n‖₊ ≤ (Finset.range N).sup fun i ↦ ‖u i‖₊ :=
        Finset.le_sup (f := fun i ↦ ‖u i‖₊) (Finset.mem_range.mpr hn)
      exact (NNReal.coe_le_coe.mpr hle).trans (le_max_left _ _)
    · have hd : ‖u n - f‖ < 1 := by simpa only [dist_eq_norm] using hN n hn
      linarith [norm_sub_norm_le (u n) f,
        le_max_right (((Finset.range N).sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ) (‖f‖ + 1)]
  set C₁ : ℝ := 1 + max 7 (1 + 12 * annularDecayConst μ δ * 2 ^ δ)
  have hC₁0 : 0 ≤ C₁ := by
    linarith [le_max_left (7 : ℝ) (1 + 12 * annularDecayConst μ δ * 2 ^ δ)]
  let v : ℕ → TauCeti.VariableHolderSpace α ℝ :=
    fun n ↦ maximalVariableHolder μ hδ0 hδ1 (fun x ↦ (hα0 x).le) hαδ (u n)
  let g : TauCeti.VariableHolderSpace α ℝ :=
    maximalVariableHolder μ hδ0 hδ1 (fun x ↦ (hα0 x).le) hαδ f
  have hv_bdd : ∃ B : ℝ, ∀ n, ‖v n‖ ≤ B :=
    ⟨C₁ * B₀, fun n ↦ (norm_maximalVariableHolder_le μ hδ0 hδ1 (fun x ↦ (hα0 x).le) hαδ
      (u n)).trans (mul_le_mul_of_nonneg_left (hu_bdd n) hC₁0)⟩
  have hu_bcf : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop
      (𝓝 f.toBoundedContinuousFunction) := by
    simpa only [Function.comp_def, TauCeti.VariableHolderSpace.toBoundedContinuousFunctionCLM_apply]
      using (TauCeti.VariableHolderSpace.toBoundedContinuousFunctionCLM.continuous.tendsto f).comp
        hu
  have hv_bcf : Tendsto (fun n ↦ (v n).toBoundedContinuousFunction) atTop
      (𝓝 g.toBoundedContinuousFunction) := by
    simpa only [v, g, toBoundedContinuousFunction_maximalVariableHolder, Function.comp_def] using
      ((continuous_maximalBCF μ hδ0).tendsto f.toBoundedContinuousFunction).comp hu_bcf
  exact TauCeti.VariableHolderSpace.tendsto_ofExponentLeCLM hα0 hβ0
    (TauCeti.le_of_iSup_ofReal_div_lt_one hα0 hβ0 hsup) hsup hv_bdd hv_bcf

end API

end MaximalVariableHolderLower

/-! ### 2. Guarded Real-`sSup` Ratio Characterization and Continuity Corollary -/

section RealSSupRatio

/-- On a nonempty domain `X` with `0 < α x` and `0 ≤ β x`, the extended-real ratio condition
`(⨆ x : X, ENNReal.ofReal (β x / α x)) < 1` is equivalent to boundedness above of
`Set.range (fun x ↦ β x / α x)` together with `sSup (Set.range (fun x ↦ β x / α x)) < 1`. -/
theorem iSup_ofReal_div_lt_one_iff_bddAbove_and_sSup_lt_one {X : Type*} [Nonempty X]
    {α β : X → ℝ} (hα0 : ∀ x, 0 < α x) (hβ0 : ∀ x, 0 ≤ β x) :
    (⨆ x : X, ENNReal.ofReal (β x / α x)) < 1 ↔
      BddAbove (Set.range fun x ↦ β x / α x) ∧ sSup (Set.range fun x ↦ β x / α x) < 1 := by
  let ⟨x₀⟩ := ‹Nonempty X›
  have hne : (Set.range fun x ↦ β x / α x).Nonempty := ⟨β x₀ / α x₀, x₀, rfl⟩
  refine ⟨fun hsup ↦ ?_, fun ⟨hbdd, hsSup⟩ ↦ ?_⟩
  · obtain ⟨θ, ⟨_, hθ1⟩, hθ⟩ :=
      TauCeti.exists_mem_Ico_le_of_iSup_ofReal_div_lt_one hα0 hβ0 hsup
    refine ⟨⟨θ, ?_⟩, (csSup_le hne ?_).trans_lt hθ1⟩ <;>
      · rintro r ⟨x, rfl⟩; exact hθ x
  · have hle : (⨆ x : X, ENNReal.ofReal (β x / α x)) ≤
        ENNReal.ofReal (sSup (Set.range fun x ↦ β x / α x)) :=
      iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨x, rfl⟩)
    have hlt : ENNReal.ofReal (sSup (Set.range fun x ↦ β x / α x)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsSup
    exact hle.trans_lt hlt

/-- Real-`sSup` formulation of `continuous_maximalVariableHolderLower` on a nonempty metric
measure space: if `Set.range (fun x ↦ β x / α x)` is bounded above with supremum strictly less
than `1`, then `maximalVariableHolderLower` is continuous from `TauCeti.VariableHolderSpace α ℝ`
to `TauCeti.VariableHolderSpace β ℝ`. -/
theorem continuous_maximalVariableHolderLower_of_sSup_lt_one {X : Type*} [MetricSpace X]
    [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnBounded μ] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ]
    {α β : X → ℝ} (hα0 : ∀ x, 0 < α x) (hαδ : ∀ x, α x ≤ δ) (hβ0 : ∀ x, 0 ≤ β x)
    (hbdd : BddAbove (Set.range fun x ↦ β x / α x))
    (hsSup : sSup (Set.range fun x ↦ β x / α x) < 1) :
    Continuous (maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0
      ((iSup_ofReal_div_lt_one_iff_bddAbove_and_sSup_lt_one hα0 hβ0).mpr ⟨hbdd, hsSup⟩)) :=
  continuous_maximalVariableHolderLower μ hδ0 hδ1 hα0 hαδ hβ0 _

end RealSSupRatio

/-! ### 3. Generalized Truncated-Exponent Corollary (`β / min α δ < 1`) -/

section MaximalVariableHolderMin

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Bundled centered Hardy–Littlewood maximal operator from `TauCeti.VariableHolderSpace α ℝ` to
`TauCeti.VariableHolderSpace β ℝ` for arbitrary positive exponents `0 < α x` (without requiring
`α x ≤ δ`), provided `(⨆ x : X, ENNReal.ofReal (β x / min (α x) δ)) < 1`. -/
noncomputable def maximalVariableHolderMin (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnBounded μ] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ]
    {α β : X → ℝ} (hα0 : ∀ x, 0 < α x) (hβ0 : ∀ x, 0 ≤ β x)
    (hsup_min : (⨆ x : X, ENNReal.ofReal (β x / min (α x) δ)) < 1)
    (f : TauCeti.VariableHolderSpace α ℝ) : TauCeti.VariableHolderSpace β ℝ :=
  maximalVariableHolderLower μ hδ0 hδ1
    (fun x ↦ lt_min (hα0 x) hδ0) (fun x ↦ min_le_right (α x) δ) hβ0 hsup_min
    (TauCeti.VariableHolderSpace.ofExponentLeCLM
      (fun x ↦ (lt_min (hα0 x) hδ0).le) (fun x ↦ min_le_left (α x) δ) f)

section API

variable (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]
  {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ]
  {α β : X → ℝ} (hα0 : ∀ x, 0 < α x) (hβ0 : ∀ x, 0 ≤ β x)
  (hsup_min : (⨆ x : X, ENNReal.ofReal (β x / min (α x) δ)) < 1)

/-- Explicit definition of `maximalVariableHolderMin` via exponent truncation to `min (α x) δ`. -/
theorem maximalVariableHolderMin_def (f : TauCeti.VariableHolderSpace α ℝ) :
    maximalVariableHolderMin μ hδ0 hδ1 hα0 hβ0 hsup_min f =
      maximalVariableHolderLower μ hδ0 hδ1
        (fun x ↦ lt_min (hα0 x) hδ0) (fun x ↦ min_le_right (α x) δ) hβ0 hsup_min
        (TauCeti.VariableHolderSpace.ofExponentLeCLM
          (fun x ↦ (lt_min (hα0 x) hδ0).le) (fun x ↦ min_le_left (α x) δ) f) := by
  rfl

@[simp, grind =] theorem maximalVariableHolderMin_apply
    (f : TauCeti.VariableHolderSpace α ℝ) (x : X) :
    maximalVariableHolderMin μ hδ0 hδ1 hα0 hβ0 hsup_min f x =
      realMaximalFunction μ (f : X → ℝ) x := by
  rw [maximalVariableHolderMin_def, maximalVariableHolderLower_apply,
    TauCeti.VariableHolderSpace.coe_ofExponentLeCLM]

@[simp, grind =] theorem toBoundedContinuousFunction_maximalVariableHolderMin
    (f : TauCeti.VariableHolderSpace α ℝ) :
    (maximalVariableHolderMin μ hδ0 hδ1 hα0 hβ0 hsup_min f).toBoundedContinuousFunction =
      maximalBCF μ hδ0 f.toBoundedContinuousFunction := by
  rw [maximalVariableHolderMin_def, toBoundedContinuousFunction_maximalVariableHolderLower,
    TauCeti.VariableHolderSpace.toBoundedContinuousFunction_ofExponentLeCLM]

@[simp, grind =] theorem maximalVariableHolderMin_zero :
    maximalVariableHolderMin μ hδ0 hδ1 hα0 hβ0 hsup_min 0 = 0 := by
  simp [maximalVariableHolderMin_def]

/-- Scalar homogeneity of `maximalVariableHolderMin` for `c : ℝ`. -/
theorem maximalVariableHolderMin_smul (c : ℝ) (f : TauCeti.VariableHolderSpace α ℝ) :
    maximalVariableHolderMin μ hδ0 hδ1 hα0 hβ0 hsup_min (c • f) =
      |c| • maximalVariableHolderMin μ hδ0 hδ1 hα0 hβ0 hsup_min f := by
  rw [maximalVariableHolderMin_def, maximalVariableHolderMin_def, map_smul,
    maximalVariableHolderLower_smul]

/-- Continuity of `maximalVariableHolderMin` from `TauCeti.VariableHolderSpace α ℝ` to
`TauCeti.VariableHolderSpace β ℝ` whenever `0 < δ ≤ 1`, `μ` satisfies `HasAnnularDecay μ δ`,
`0 < α x`, `0 ≤ β x`, and `(⨆ x : X, ENNReal.ofReal (β x / min (α x) δ)) < 1`. -/
theorem continuous_maximalVariableHolderMin :
    Continuous (maximalVariableHolderMin μ hδ0 hδ1 hα0 hβ0 hsup_min) :=
  (continuous_maximalVariableHolderLower μ hδ0 hδ1
    (fun x ↦ lt_min (hα0 x) hδ0) (fun x ↦ min_le_right (α x) δ) hβ0 hsup_min).comp
    (TauCeti.VariableHolderSpace.ofExponentLeCLM
      (fun x ↦ (lt_min (hα0 x) hδ0).le) (fun x ↦ min_le_left (α x) δ)).continuous

end API

end MaximalVariableHolderMin

/-! ### 4. Intended-Domain Non-Vacuity Witness on `(ℝ, volume)` -/

/-- Joint non-vacuity witness on `(ℝ, volume)` (`δ = 1`): the smooth non-constant variable
exponents `α x = 1 / 2 + 1 / (4 * (1 + x ^ 2))` and `β x = 1 / 4 + 1 / (8 * (1 + x ^ 2))` satisfy
`α 0 ≠ α 1`, `β 0 ≠ β 1`, `0 < α x ≤ 1`, `0 ≤ β x ≤ 1`, and
`(⨆ x : ℝ, ENNReal.ofReal (β x / α x)) < 1`, `TauCeti.VariableHolderSpace α ℝ` contains a
non-constant profile (`f 0 ≠ f (Real.pi / 2)`), and `maximalVariableHolderLower` is continuous
between these genuinely variable-exponent spaces. -/
theorem exists_nonconst_variable_exponents_continuous_maximal :
    let α : ℝ → ℝ := fun x ↦ 1 / 2 + 1 / (4 * (1 + x ^ 2))
    let β : ℝ → ℝ := fun x ↦ 1 / 4 + 1 / (8 * (1 + x ^ 2))
    α 0 ≠ α 1 ∧ β 0 ≠ β 1 ∧ (∀ x, 0 < α x ∧ α x ≤ 1) ∧ (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧
      ∃ (hα0 : ∀ x, 0 < α x) (hα1 : ∀ x, α x ≤ 1) (hβ0 : ∀ x, 0 ≤ β x)
        (hsup : (⨆ x : ℝ, ENNReal.ofReal (β x / α x)) < 1),
        (∃ f : TauCeti.VariableHolderSpace α ℝ, f 0 ≠ f (Real.pi / 2)) ∧
          Continuous (maximalVariableHolderLower (volume : Measure ℝ) one_pos le_rfl
            hα0 hα1 hβ0 hsup) := by
  intro α β
  have hα0 : ∀ x, 0 < α x := fun x ↦ by dsimp [α]; positivity
  have hα1 : ∀ x, α x ≤ 1 := fun x ↦ by
    have hfrac : 1 / (4 * (1 + x ^ 2)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])
    dsimp [α]; linarith
  have hβα_half : ∀ x, β x = (1 / 2) * α x := fun x ↦ by
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    dsimp [α, β]; field_simp [hpos.ne']; ring
  have hβ0 : ∀ x, 0 ≤ β x := fun x ↦ by rw [hβα_half x]; linarith [hα0 x]
  have hβ1 : ∀ x, β x ≤ 1 := fun x ↦ by rw [hβα_half x]; linarith [hα1 x]
  have hsup : (⨆ x : ℝ, ENNReal.ofReal (β x / α x)) < 1 := by
    have hle : (⨆ x : ℝ, ENNReal.ofReal (β x / α x)) ≤ ENNReal.ofReal (1 / 2) :=
      iSup_le fun x ↦ by
        rw [hβα_half x, mul_div_cancel_right₀ _ (hα0 x).ne']
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact hle.trans_lt hlt
  obtain ⟨hα_ne, hex_f⟩ := TauCeti.VariableHolderSpace.exists_nonconst_variableHolderSpace_real
  refine ⟨hα_ne, by norm_num [β], fun x ↦ ⟨hα0 x, hα1 x⟩, fun x ↦ ⟨hβ0 x, hβ1 x⟩,
    hα0, hα1, hβ0, hsup, hex_f,
    continuous_maximalVariableHolderLower (volume : Measure ℝ) one_pos le_rfl hα0 hα1 hβ0 hsup⟩

/-! ### 5. Endpoint Discontinuity on $C_b^{0,1}(\mathbb{R})$ (`\label{prz}`) -/

section EndpointDiscontinuity

/-- Endpoint failure of sequential continuity on `TauCeti.HolderSpace 1 ℝ ℝ`: there exist
`f : TauCeti.HolderSpace 1 ℝ ℝ` and a sequence `u : ℕ → TauCeti.HolderSpace 1 ℝ ℝ` converging to
`f` in `TauCeti.HolderSpace 1 ℝ ℝ` whose centered Hardy–Littlewood maximal functions do not
converge to `maximalHolder volume one_pos le_rfl le_rfl f` in `TauCeti.HolderSpace 1 ℝ ℝ`. -/
theorem exists_tendsto_holderSpace_one_and_not_tendsto_maximal :
    ∃ (f : TauCeti.HolderSpace 1 ℝ ℝ) (u : ℕ → TauCeti.HolderSpace 1 ℝ ℝ),
      Tendsto u atTop (𝓝 f) ∧
        ¬ Tendsto
            (fun n ↦ maximalHolder (volume : Measure ℝ) one_pos le_rfl le_rfl (u n))
            atTop
            (𝓝 (maximalHolder (volume : Measure ℝ) one_pos le_rfl le_rfl f)) := by
  refine ⟨sawtoothHolder, sawtoothShiftSeq, tendsto_sawtoothShiftSeq, fun hconv ↦ ?_⟩
  let gSeq : ℕ → TauCeti.HolderSpace 1 ℝ ℝ :=
    fun n ↦ maximalHolder (volume : Measure ℝ) one_pos le_rfl le_rfl (sawtoothShiftSeq n)
  let gLim : TauCeti.HolderSpace 1 ℝ ℝ :=
    maximalHolder (volume : Measure ℝ) one_pos le_rfl le_rfl sawtoothHolder
  have hsmall : ∀ᶠ n in atTop, dist (gSeq n) gLim < 1 / 6 :=
    (tendsto_iff_dist_tendsto_zero.mp hconv).eventually (gt_mem_nhds (by norm_num))
  have hlarge : ∀ᶠ n in atTop, (1 / 6 : ℝ) ≤ dist (gSeq n) gLim := by
    filter_upwards [eventually_dist_realMaximalFunction_sawtoothShiftSeq_ge] with n ⟨y, hy, hle⟩
    let L := TauCeti.VariableHolderSpace.constLIE (X := ℝ) (Y := ℝ) 1
    let d := L.symm (gSeq n - gLim)
    have hd_norm : ‖d‖ = dist (gSeq n) gLim := by
      rw [LinearIsometryEquiv.norm_map, dist_eq_norm]
    have hd_apply : ∀ z : ℝ, d z =
        realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) z -
          realMaximalFunction (volume : Measure ℝ) (sawtoothHolder : ℝ → ℝ) z := fun z ↦
      (TauCeti.VariableHolderSpace.constLIE_symm_apply 1 (gSeq n - gLim) z).trans <|
        (TauCeti.HolderSpace.sub_apply (gSeq n) gLim z).trans <|
          congrArg₂ (· - ·)
            (maximalHolder_apply (volume : Measure ℝ) one_pos le_rfl le_rfl (sawtoothShiftSeq n) z)
            (maximalHolder_apply (volume : Measure ℝ) one_pos le_rfl le_rfl sawtoothHolder z)
    have hupper := d.dist_apply_le_norm_mul_rpow (Ne.symm hy)
    have hrpow1 : dist (1 / 2 : ℝ) y ^ ((1 : ℝ≥0) : ℝ) = dist (1 / 2 : ℝ) y := by
      rw [NNReal.coe_one, Real.rpow_one]
    rw [hrpow1, hd_norm, Real.dist_eq, hd_apply, hd_apply] at hupper
    exact le_of_mul_le_mul_right (hle.trans hupper) (dist_pos.mpr (Ne.symm hy))
  obtain ⟨n, hlt, hge⟩ := (hsmall.and hlarge).exists
  linarith

/-- Endpoint failure of sequential continuity on
`TauCeti.VariableHolderSpace (fun _ : ℝ ↦ (1 : ℝ)) ℝ`: there exist `f` and a sequence `u`
converging to `f` in `TauCeti.VariableHolderSpace (fun _ : ℝ ↦ (1 : ℝ)) ℝ` whose centered
Hardy–Littlewood maximal functions do not converge to `maximalVariableHolder ... f`. -/
theorem exists_tendsto_variableHolderSpace_one_and_not_tendsto_maximal :
    ∃ (f : TauCeti.VariableHolderSpace (fun _ : ℝ ↦ (1 : ℝ)) ℝ)
      (u : ℕ → TauCeti.VariableHolderSpace (fun _ : ℝ ↦ (1 : ℝ)) ℝ),
      Tendsto u atTop (𝓝 f) ∧
        ¬ Tendsto
            (fun n ↦ maximalVariableHolder (volume : Measure ℝ) one_pos le_rfl
              (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (u n))
            atTop
            (𝓝 (maximalVariableHolder (volume : Measure ℝ) one_pos le_rfl
              (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) f)) := by
  obtain ⟨f, u, hu, hnot⟩ := exists_tendsto_holderSpace_one_and_not_tendsto_maximal
  let L : TauCeti.VariableHolderSpace (fun _ : ℝ ↦ (1 : ℝ)) ℝ ≃ₗᵢ[ℝ] TauCeti.HolderSpace 1 ℝ ℝ :=
    TauCeti.VariableHolderSpace.constLIE (X := ℝ) (Y := ℝ) 1
  have hbridge : ∀ w : TauCeti.HolderSpace 1 ℝ ℝ,
      L (maximalVariableHolder (volume : Measure ℝ) one_pos le_rfl
          (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (L.symm w)) =
        maximalHolder (volume : Measure ℝ) one_pos le_rfl le_rfl w := fun w ↦
    TauCeti.HolderSpace.ext fun x ↦
      (TauCeti.VariableHolderSpace.constLIE_apply 1 _ x).trans <|
        (maximalVariableHolder_apply (volume : Measure ℝ) one_pos le_rfl
          (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (L.symm w) x).trans <|
          (congrArg (fun g : ℝ → ℝ ↦ realMaximalFunction (volume : Measure ℝ) g x)
            (funext (TauCeti.VariableHolderSpace.constLIE_symm_apply 1 w))).trans
            (maximalHolder_apply (volume : Measure ℝ) one_pos le_rfl le_rfl w x).symm
  refine ⟨L.symm f, fun n ↦ L.symm (u n), (L.symm.continuous.tendsto f).comp hu, fun hconv ↦ ?_⟩
  have hcomp := ((L.continuous.tendsto _).comp hconv).congr fun n ↦ hbridge (u n)
  rw [hbridge f] at hcomp
  exact hnot hcomp

/-- The centered Hardy–Littlewood maximal operator `maximalHolder` on
`TauCeti.HolderSpace 1 ℝ ℝ` is not continuous with respect to Lebesgue measure on `ℝ`. -/
theorem not_continuous_maximalHolder_one_real :
    ¬ Continuous (maximalHolder (volume : Measure ℝ) one_pos le_rfl (s := 1) le_rfl) := by
  intro hcont
  obtain ⟨f, u, hu, hnot⟩ := exists_tendsto_holderSpace_one_and_not_tendsto_maximal
  exact hnot ((hcont.tendsto f).comp hu)

/-- The centered Hardy–Littlewood maximal operator `maximalVariableHolder` on
`TauCeti.VariableHolderSpace (fun _ : ℝ ↦ (1 : ℝ)) ℝ` is not continuous with respect to Lebesgue
measure on `ℝ`. -/
theorem not_continuous_maximalVariableHolder_one_real :
    ¬ Continuous (maximalVariableHolder (volume : Measure ℝ) one_pos le_rfl
      (α := fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)) := by
  intro hcont
  obtain ⟨f, u, hu, hnot⟩ := exists_tendsto_variableHolderSpace_one_and_not_tendsto_maximal
  exact hnot ((hcont.tendsto f).comp hu)

end EndpointDiscontinuity

end Papers.arxiv_2303_16713
