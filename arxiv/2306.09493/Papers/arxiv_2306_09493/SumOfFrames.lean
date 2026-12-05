module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Divya Jindal, Jyoti, and Lalit Kumar Vashisht, "Sums of Frames from the Weyl--Heisenberg Group
and Applications to Frame Algorithm", arXiv:2306.09493 (v1), https://arxiv.org/abs/2306.09493
(also published in Advances in Pure and Applied Mathematics, 2026, DOI:
10.21494/ISTE.OP.2026.1441). Original paper copyright (c) 2023 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_09493/README.md. -/

public import PaperLib.Analysis.Gabor.WalnutCriterion
public import Papers.arxiv_2306_09493.WeylHeisenberg

import PaperLib.Analysis.InnerProductSpace.FrameAlgorithm
import Papers.arxiv_2306_09493.HilbertFrameSums

/-!
# Sums of Weyl--Heisenberg Frames

Formalization of tight-frame reconstruction (`\label{tightthm}`) from Section 1 and all main
theorems of Section 3 (`\label{sfn}`, `\label{te}`, `\label{dual}`, `\label{operator}`,
`\label{bddseq}`) of Divya Jindal, Jyoti, and Lalit Kumar Vashisht, *Sums of Frames from the
Weyl--Heisenberg Group and Applications to Frame Algorithm*, `arXiv:2306.09493v1`.

## Main declarations

- **Tight frame reconstruction** (`WeylHeisenberg`): `IsTightFrame.wh_reconstruction`.
- **Finite sum of Weyl--Heisenberg frames** (`WeylHeisenberg`): `theorem_sfn_le_two`,
  `theorem_sfn_repaired`, `theorem_sfn_dominant`, `theorem_sfn_finThree_counterexample`.
- **Walnut's Gabor frame criterion for Weyl--Heisenberg atoms** (`WeylHeisenberg`):
  `isHilbertFrame_whAtom_of_walnut`, `isHilbertFrame_whAtom_of_walnut_Ioc`.
- **Dual, operator-image, and bounded-sequence sums** (`WeylHeisenberg`): `theorem_dual`,
  `theorem_operator`, `theorem_operator_neg_counterexample`, `theorem_bddseq`.
- **Joint intended-domain non-vacuity witnesses** (`WeylHeisenberg`): `whUnitIndicatorLp`,
  `whUnitIndicatorLp_def`, `isTightFrame_whFamily_indicator_Ioc_one_one`,
  `isHilbertFrame_whFamily_stepIoc`, `witness_sfn_le_two`, `witness_dual`, `witness_operator`,
  `witness_bddseq`.

## Source correspondence

From `LKVashisht.tex`:
- Section 1, `\label{tightthm}` (Christensen, Corollary 5.1.7):
  `InnerProductSpace.IsTightFrame.hasSum_inner_smul` (abstract Hilbert-space theorem) and
  `IsTightFrame.wh_reconstruction` (specialization to `whFamily`).
- Section 3, `\label{sfn}`: `theorem_sfn_le_two` (for `k ≤ 2`), `theorem_sfn_repaired` (general
  `k` with all-pairs off-diagonal condition), `theorem_sfn_dominant` (dominant-index criterion),
  and `theorem_sfn_finThree_counterexample` (`k = 3` counterexample on `L²(ℝ, ℂ)`).
- Section 3, `\label{te}` (Christensen, Theorem 11.4.2):
  `Gabor.isHilbertFrame_gaborSystemLp_of_walnut` / `_Ioc`
  (`PaperLib.Analysis.Gabor.WalnutCriterion`) and Weyl--Heisenberg specializations
  `isHilbertFrame_whAtom_of_walnut`, `isHilbertFrame_whAtom_of_walnut_Ioc`.
- Section 3, `\label{dual}`: `theorem_dual`.
- Section 3, `\label{operator}`: `theorem_operator`, `theorem_operator_neg_counterexample`
  (`L²(ℝ, ℂ)` counterexample without `0 ≤ m₁`).
- Section 3, `\label{bddseq}`: `theorem_bddseq`.

## Implementation notes

- **`\label{sfn}` (`k ≥ 3` statement discrepancy)**: The single-index inequality `\eqref{sfc}`
  guarantees a Hilbert frame for `k ≤ 2` (`theorem_sfn_le_two`) and when the `j`-th term dominates
  alone (`theorem_sfn_dominant`), and holds generally when all off-diagonal pairs are subtracted
  (`theorem_sfn_repaired`), but is insufficient for `k ≥ 3` as stated because the pointwise bound
  `|\sum_{i=1}^k a_i|^2 ≥ (|a_j| - \sum_{i ≠ j} |a_i|)^2` fails when `|a_j| < \sum_{i ≠ j} |a_i|`.
  `theorem_sfn_finThree_counterexample` gives a `k = 3` counterexample on genuine `L²(ℝ, ℂ)`
  Weyl--Heisenberg frames satisfying every standing and local hypothesis.
- **`\label{operator}` (nonnegativity of lower bounds)**: The proof assumes `0 ≤ m₁` and
  `0 ≤ m₂` when squaring `m_i * ‖f‖ ≤ ‖Θ_i^* f‖`; these nonnegativity hypotheses are made explicit
  in `theorem_operator`, and `theorem_operator_neg_counterexample` shows on a genuine `L²(ℝ, ℂ)`
  Weyl--Heisenberg Parseval frame that omitting `0 ≤ m₁` falsifies the claimed frame bounds.
- **`\label{bddseq}` (nonempty generator index)**: Taking `sInf` / `sSup` over
  `Fin N × ℤ × ℤ` requires `N ≥ 1` (`[NeZero N]`).
- **`\label{te}` (nonzero window)**: Strict positivity of `b⁻¹ * sInf (walnutLower ...)` already
  implies `φ ≠ 0` in `L²(ℝ, ℂ)`, so no separate `φ ≠ 0` hypothesis is required.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2306_09493

namespace WeylHeisenberg

/-! ### Tight-frame reconstruction (`\label{tightthm}`) -/

section TightFrameReconstruction

/-- **Weyl--Heisenberg tight-frame reconstruction**: if a multi-generator Weyl--Heisenberg family
`whFamily N P Q q₀ p₀ φ` forms an `A₀`-tight frame in `L²(ℝ, ℂ)`, then every `f : Lp ℂ 2 volume`
admits the unconditional series representation
`∑' idx, ((A₀⁻¹ : ℝ) : ℂ) • ⟪whFamily N P Q q₀ p₀ φ idx, f⟫_ℂ • whFamily N P Q q₀ p₀ φ idx = f`.
-/
theorem IsTightFrame.wh_reconstruction {N : ℕ} {P Q : ℝ} {q₀ p₀ : Fin N → ℝ}
    {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A₀ : ℝ}
    (hv : InnerProductSpace.IsTightFrame ℂ (whFamily N P Q q₀ p₀ φ) A₀)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun idx ↦ ((A₀⁻¹ : ℝ) : ℂ) •
      ⟪whFamily N P Q q₀ p₀ φ idx, f⟫_ℂ • whFamily N P Q q₀ p₀ φ idx) f :=
  InnerProductSpace.IsTightFrame.hasSum_inner_smul hv f

end TightFrameReconstruction

/-! ### Finite sums of Weyl--Heisenberg frames (`\label{sfn}`) -/

section SumOfFrames

/-- **Finite sum of Weyl--Heisenberg frames (`k ≤ 2`)**: for at most two Weyl--Heisenberg frames
`whFamily N P Q (q₀ i) (p₀ i) (φ i)` with bounds `(A i, B i)` and scalar weights `c : Fin k → ℂ`
satisfying `c j ≠ 0` and the single-index diagonal-dominance inequality at `j`, the weighted sum
`idx ↦ ∑ i, c i • whFamily N P Q (q₀ i) (p₀ i) (φ i) idx` is a Hilbert frame for `L²(ℝ, ℂ)` with
lower bound `∑ i, ‖c i‖ ^ 2 * A i - 2 * ∑ i ∈ Finset.univ.erase j, ‖c j * c i‖ * √(B j * B i)`
and upper bound `k * ∑ i, ‖c i‖ ^ 2 * B i`. -/
theorem theorem_sfn_le_two {k N : ℕ} (hk : k ≤ 2) {P Q : ℝ}
    {q₀ p₀ : Fin k → Fin N → ℝ} {φ : Fin k → Fin N → Lp ℂ 2 (volume : Measure ℝ)}
    {c : Fin k → ℂ} {A B : Fin k → ℝ}
    (hv : ∀ i : Fin k, InnerProductSpace.IsHilbertFrame ℂ
      (whFamily N P Q (q₀ i) (p₀ i) (φ i)) (A i) (B i))
    (j : Fin k) (hcj : c j ≠ 0)
    (hcond : 2 * Real.sqrt (B j) *
        (∑ i ∈ Finset.univ.erase j, ‖c i‖ * Real.sqrt (B i)) <
      ‖c j‖ * A j + ∑ i ∈ Finset.univ.erase j, ‖c i ^ 2 / c j‖ * A i) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun idx ↦ ∑ i : Fin k, c i • whFamily N P Q (q₀ i) (p₀ i) (φ i) idx)
      (∑ i : Fin k, ‖c i‖ ^ 2 * A i -
        2 * ∑ i ∈ Finset.univ.erase j, ‖c j * c i‖ * Real.sqrt (B j * B i))
      ((k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2 * B i) := by
  have hcond' : 2 * Real.sqrt (B j) *
      (∑ i ∈ Finset.univ.erase j, ‖c i‖ * Real.sqrt (B i)) <
    ‖c j‖ * A j + ∑ i ∈ Finset.univ.erase j, (‖c i‖ ^ 2 / ‖c j‖) * A i := by
    simpa only [norm_div, norm_pow] using hcond
  simpa only [norm_mul] using isHilbertFrame_sum_smul_of_le_two hk hv j hcj hcond'

/-- **Repaired finite sum of Weyl--Heisenberg frames (`k` arbitrary)**: under the all-pairs
off-diagonal condition
`∑ i, ∑ m ∈ Finset.univ.erase i, ‖c i‖ * ‖c m‖ * √(B i * B m) < ∑ i, ‖c i‖ ^ 2 * A i`, the
weighted sum of `k` Weyl--Heisenberg frames `whFamily N P Q (q₀ i) (p₀ i) (φ i)` is a Hilbert
frame for `L²(ℝ, ℂ)` with explicit lower and upper bounds. -/
theorem theorem_sfn_repaired {k N : ℕ} {P Q : ℝ}
    {q₀ p₀ : Fin k → Fin N → ℝ} {φ : Fin k → Fin N → Lp ℂ 2 (volume : Measure ℝ)}
    {c : Fin k → ℂ} {A B : Fin k → ℝ}
    (hv : ∀ i : Fin k, InnerProductSpace.IsHilbertFrame ℂ
      (whFamily N P Q (q₀ i) (p₀ i) (φ i)) (A i) (B i))
    (hcond : ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i,
        ‖c i‖ * ‖c m‖ * Real.sqrt (B i * B m) <
      ∑ i : Fin k, ‖c i‖ ^ 2 * A i) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun idx ↦ ∑ i : Fin k, c i • whFamily N P Q (q₀ i) (p₀ i) (φ i) idx)
      (∑ i : Fin k, ‖c i‖ ^ 2 * A i -
        ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i, ‖c i‖ * ‖c m‖ * Real.sqrt (B i * B m))
      ((k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2 * B i) :=
  isHilbertFrame_sum_smul hv hcond

/-- **Dominant-index finite sum of Weyl--Heisenberg frames (`k` arbitrary)**: if a single index
`j : Fin k` satisfies `c j ≠ 0` and dominates all cross terms with `i ≠ j` alone via
`2 * √(B j) * ∑ i ∈ Finset.univ.erase j, ‖c i‖ * √(B i) < ‖c j‖ * A j`, then the weighted sum
`idx ↦ ∑ i, c i • whFamily N P Q (q₀ i) (p₀ i) (φ i) idx` is a Hilbert frame for `L²(ℝ, ℂ)`
with lower bound `‖c j‖ ^ 2 * A j - 2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * √(B j * B i)`
and upper bound `k * ∑ i, ‖c i‖ ^ 2 * B i`. -/
theorem theorem_sfn_dominant {k N : ℕ} {P Q : ℝ}
    {q₀ p₀ : Fin k → Fin N → ℝ} {φ : Fin k → Fin N → Lp ℂ 2 (volume : Measure ℝ)}
    {c : Fin k → ℂ} {A B : Fin k → ℝ}
    (hv : ∀ i : Fin k, InnerProductSpace.IsHilbertFrame ℂ
      (whFamily N P Q (q₀ i) (p₀ i) (φ i)) (A i) (B i))
    (j : Fin k) (hcj : c j ≠ 0)
    (hcond : 2 * Real.sqrt (B j) *
        (∑ i ∈ Finset.univ.erase j, ‖c i‖ * Real.sqrt (B i)) <
      ‖c j‖ * A j) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun idx ↦ ∑ i : Fin k, c i • whFamily N P Q (q₀ i) (p₀ i) (φ i) idx)
      (‖c j‖ ^ 2 * A j -
        2 * ∑ i ∈ Finset.univ.erase j, ‖c j‖ * ‖c i‖ * Real.sqrt (B j * B i))
      ((k : ℝ) * ∑ i : Fin k, ‖c i‖ ^ 2 * B i) :=
  isHilbertFrame_sum_smul_dominant hv j hcj hcond

end SumOfFrames

/-! ### Christensen's Walnut criterion for Weyl--Heisenberg atoms (`\label{te}`) -/

section WalnutGaborCriterion

/-- **Walnut diagonal-dominance criterion for single-atom Weyl--Heisenberg frames** on
`[0, |q₀|]`: for nonzero `P`, `q₀`, `p₀` and `φ ∈ L²(ℝ, ℂ)` whose shift and Walnut correlation
series satisfy the Walnut diagonal-dominance hypotheses at lattice steps `a = |q₀|` and
`b = |P * p₀ / (2 * π)|`, `fun mn ↦ whAtom P Q q₀ p₀ (hφ.toLp φ) mn.1 mn.2` is a Hilbert frame
for `L²(ℝ, ℂ)` with the Walnut infimum/supremum bounds. -/
theorem isHilbertFrame_whAtom_of_walnut {φ : ℝ → ℂ} {P Q q₀ p₀ : ℝ}
    (hP : P ≠ 0) (hq₀ : q₀ ≠ 0) (hp₀ : p₀ ≠ 0) (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Icc 0 |q₀|, Summable (fun n : ℤ ↦ ‖φ (x - n * |q₀|)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Icc 0 |q₀|,
      Summable (fun k : ℤ ↦ ‖Gabor.walnutCoeff φ |q₀| |P * p₀ / (2 * Real.pi)| k x‖))
    (hbdd : BddAbove
      (Gabor.walnutUpper φ |q₀| |P * p₀ / (2 * Real.pi)| '' Set.Icc 0 |q₀|))
    (hA : 0 < |P * p₀ / (2 * Real.pi)|⁻¹ *
      sInf (Gabor.walnutLower φ |q₀| |P * p₀ / (2 * Real.pi)| '' Set.Icc 0 |q₀|)) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ (hφ.toLp φ) mn.1 mn.2)
      (|P * p₀ / (2 * Real.pi)|⁻¹ *
        sInf (Gabor.walnutLower φ |q₀| |P * p₀ / (2 * Real.pi)| '' Set.Icc 0 |q₀|))
      (|P * p₀ / (2 * Real.pi)|⁻¹ *
        sSup (Gabor.walnutUpper φ |q₀| |P * p₀ / (2 * Real.pi)| '' Set.Icc 0 |q₀|)) := by
  rw [isHilbertFrame_whAtom_iff_gabor_abs]
  have ha : 0 < |q₀| := abs_pos.mpr hq₀
  have hb : 0 < |P * p₀ / (2 * Real.pi)| :=
    abs_pos.mpr (div_ne_zero (mul_ne_zero hP hp₀) (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  exact Gabor.isHilbertFrame_gaborSystemLp_of_walnut ha hb hφ hsum_diag hsum_k hbdd hA

/-- **Half-open interval `(0, |q₀|]` Walnut criterion for single-atom Weyl--Heisenberg frames**:
same conclusion as `isHilbertFrame_whAtom_of_walnut` with hypotheses checked on `Set.Ioc 0 |q₀|`.
-/
theorem isHilbertFrame_whAtom_of_walnut_Ioc {φ : ℝ → ℂ} {P Q q₀ p₀ : ℝ}
    (hP : P ≠ 0) (hq₀ : q₀ ≠ 0) (hp₀ : p₀ ≠ 0) (hφ : MemLp φ 2 volume)
    (hsum_diag : ∀ x ∈ Set.Ioc 0 |q₀|, Summable (fun n : ℤ ↦ ‖φ (x - n * |q₀|)‖ ^ 2))
    (hsum_k : ∀ x ∈ Set.Ioc 0 |q₀|,
      Summable (fun k : ℤ ↦ ‖Gabor.walnutCoeff φ |q₀| |P * p₀ / (2 * Real.pi)| k x‖))
    (hbdd : BddAbove
      (Gabor.walnutUpper φ |q₀| |P * p₀ / (2 * Real.pi)| '' Set.Ioc 0 |q₀|))
    (hA : 0 < |P * p₀ / (2 * Real.pi)|⁻¹ *
      sInf (Gabor.walnutLower φ |q₀| |P * p₀ / (2 * Real.pi)| '' Set.Ioc 0 |q₀|)) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ (hφ.toLp φ) mn.1 mn.2)
      (|P * p₀ / (2 * Real.pi)|⁻¹ *
        sInf (Gabor.walnutLower φ |q₀| |P * p₀ / (2 * Real.pi)| '' Set.Ioc 0 |q₀|))
      (|P * p₀ / (2 * Real.pi)|⁻¹ *
        sSup (Gabor.walnutUpper φ |q₀| |P * p₀ / (2 * Real.pi)| '' Set.Ioc 0 |q₀|)) := by
  rw [isHilbertFrame_whAtom_iff_gabor_abs]
  have ha : 0 < |q₀| := abs_pos.mpr hq₀
  have hb : 0 < |P * p₀ / (2 * Real.pi)| :=
    abs_pos.mpr (div_ne_zero (mul_ne_zero hP hp₀) (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  exact Gabor.isHilbertFrame_gaborSystemLp_of_walnut_Ioc ha hb hφ hsum_diag hsum_k hbdd hA

end WalnutGaborCriterion

/-! ### Dual, operator-image, and bounded-sequence sums (`\label{dual}`, `\label{operator}`) -/

section DualOperatorBddSeq

private lemma memLp_indicator_Ioc_zero_one :
    MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 volume :=
  memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ)
    (Or.inr (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top))

private lemma nontrivial_lp_two_real : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := by
  have hμ : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top
  let f₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc hμ (1 : ℂ)
  have hf₀ : ‖f₀‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, Real.volume_Ioc]
  exact ⟨⟨f₀, 0, fun h ↦ by simp [h] at hf₀⟩⟩

/-- **Sum of a Weyl--Heisenberg frame and its dual frame**: if `whFamily N P Q q₁ p₁ φ` is an
`(A₁, B₁)`-frame, `whFamily N P Q q₂ p₂ ψ` is an `(A₂, B₂)`-frame, and at least one of the two
unconditional dual reconstruction identities holds on `L²(ℝ, ℂ)`, then their sum
`idx ↦ whFamily N P Q q₁ p₁ φ idx + whFamily N P Q q₂ p₂ ψ idx` is an
`(A₁ + A₂ + 2, B₁ + B₂ + 2)`-Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem theorem_dual {N : ℕ} {P Q : ℝ} {q₁ p₁ q₂ p₂ : Fin N → ℝ}
    {φ ψ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A₁ B₁ A₂ B₂ : ℝ}
    (hφ : InnerProductSpace.IsHilbertFrame ℂ (whFamily N P Q q₁ p₁ φ) A₁ B₁)
    (hψ : InnerProductSpace.IsHilbertFrame ℂ (whFamily N P Q q₂ p₂ ψ) A₂ B₂)
    (hdual : (∀ f : Lp ℂ 2 (volume : Measure ℝ),
        HasSum (fun idx ↦ ⟪whFamily N P Q q₁ p₁ φ idx, f⟫_ℂ •
          whFamily N P Q q₂ p₂ ψ idx) f) ∨
      (∀ f : Lp ℂ 2 (volume : Measure ℝ),
        HasSum (fun idx ↦ ⟪whFamily N P Q q₂ p₂ ψ idx, f⟫_ℂ •
          whFamily N P Q q₁ p₁ φ idx) f)) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun idx ↦ whFamily N P Q q₁ p₁ φ idx + whFamily N P Q q₂ p₂ ψ idx)
      (A₁ + A₂ + 2) (B₁ + B₂ + 2) :=
  isHilbertFrame_add_of_isDualFrame hφ hψ (isDualFrame_of_hasBounds_and_hasSum_or hφ hψ hdual)

/-- **Sum of operator images of Weyl--Heisenberg frames**: given `(A₁, B₁)`- and `(A₂, B₂)`-frames
`whFamily N P Q q₁ p₁ φ` and `whFamily N P Q q₂ p₂ ψ` and bounded linear operators
`Θ₁, Θ₂ : L²(ℝ, ℂ) →L[ℂ] L²(ℝ, ℂ)` whose adjoints satisfy `m₁ * ‖f‖ ≤ ‖Θ₁.adjoint f‖` and
`m₂ * ‖f‖ ≤ ‖Θ₂.adjoint f‖` with `0 ≤ m₁`, `0 ≤ m₂`, and
`2 * √(B₁ * B₂) * ‖Θ₁‖ * ‖Θ₂‖ < A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2`, the sum
`idx ↦ Θ₁ (whFamily N P Q q₁ p₁ φ idx) + Θ₂ (whFamily N P Q q₂ p₂ ψ idx)` is a Hilbert frame for
`L²(ℝ, ℂ)` with frame bounds `A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2 - 2 * √(B₁ * B₂) * ‖Θ₁‖ * ‖Θ₂‖` and
`(√B₁ * ‖Θ₁‖ + √B₂ * ‖Θ₂‖) ^ 2`. -/
theorem theorem_operator {N : ℕ} {P Q : ℝ} {q₁ p₁ q₂ p₂ : Fin N → ℝ}
    {φ ψ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A₁ B₁ A₂ B₂ m₁ m₂ : ℝ}
    (hφ : InnerProductSpace.IsHilbertFrame ℂ (whFamily N P Q q₁ p₁ φ) A₁ B₁)
    (hψ : InnerProductSpace.IsHilbertFrame ℂ (whFamily N P Q q₂ p₂ ψ) A₂ B₂)
    (Θ₁ Θ₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hm₁₀ : 0 ≤ m₁) (hm₂₀ : 0 ≤ m₂)
    (hm₁ : ∀ f : Lp ℂ 2 (volume : Measure ℝ), m₁ * ‖f‖ ≤ ‖Θ₁.adjoint f‖)
    (hm₂ : ∀ f : Lp ℂ 2 (volume : Measure ℝ), m₂ * ‖f‖ ≤ ‖Θ₂.adjoint f‖)
    (hcond : 2 * Real.sqrt (B₁ * B₂) * ‖Θ₁‖ * ‖Θ₂‖ < A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun idx ↦ Θ₁ (whFamily N P Q q₁ p₁ φ idx) + Θ₂ (whFamily N P Q q₂ p₂ ψ idx))
      (A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2 - 2 * Real.sqrt (B₁ * B₂) * ‖Θ₁‖ * ‖Θ₂‖)
      ((Real.sqrt B₁ * ‖Θ₁‖ + Real.sqrt B₂ * ‖Θ₂‖) ^ 2) := by
  have : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := nontrivial_lp_two_real
  exact isHilbertFrame_map_add_map hφ hψ Θ₁ Θ₂ hm₁₀ hm₂₀ hm₁ hm₂ hcond

/-- **Perturbed sum of Weyl--Heisenberg frames with bounded scalar sequences**: given `N ≥ 1`
(`[NeZero N]`), `(A₁, B₁)`- and `(A₂, B₂)`-frames `whFamily N P Q q₁ p₁ φ` and
`whFamily N P Q q₂ p₂ ψ`, and bounded complex scalar sequences `α, β : Fin N × ℤ × ℤ → ℂ`
satisfying
`2 * sSup (range (‖α ·‖)) * sSup (range (‖β ·‖)) * √(B₁ * B₂) <`
`sInf (range (‖α ·‖)) ^ 2 * A₁ + sInf (range (‖β ·‖)) ^ 2 * A₂`, the perturbed sum
`idx ↦ α idx • whFamily N P Q q₁ p₁ φ idx + β idx • whFamily N P Q q₂ p₂ ψ idx` is a Hilbert
frame for `L²(ℝ, ℂ)` with frame bounds
`sInf (range (‖α ·‖)) ^ 2 * A₁ + sInf (range (‖β ·‖)) ^ 2 * A₂ -`
`2 * sSup (range (‖α ·‖)) * sSup (range (‖β ·‖)) * √(B₁ * B₂)` and
`(sSup (range (‖α ·‖)) * √B₁ + sSup (range (‖β ·‖)) * √B₂) ^ 2`. -/
theorem theorem_bddseq {N : ℕ} [NeZero N] {P Q : ℝ} {q₁ p₁ q₂ p₂ : Fin N → ℝ}
    {φ ψ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A₁ B₁ A₂ B₂ : ℝ}
    (hφ : InnerProductSpace.IsHilbertFrame ℂ (whFamily N P Q q₁ p₁ φ) A₁ B₁)
    (hψ : InnerProductSpace.IsHilbertFrame ℂ (whFamily N P Q q₂ p₂ ψ) A₂ B₂)
    (α β : Fin N × ℤ × ℤ → ℂ)
    (hα : BddAbove (Set.range fun idx ↦ ‖α idx‖))
    (hβ : BddAbove (Set.range fun idx ↦ ‖β idx‖))
    (hcond : 2 * sSup (Set.range fun idx ↦ ‖α idx‖) *
        sSup (Set.range fun idx ↦ ‖β idx‖) * Real.sqrt (B₁ * B₂) <
      sInf (Set.range fun idx ↦ ‖α idx‖) ^ 2 * A₁ +
        sInf (Set.range fun idx ↦ ‖β idx‖) ^ 2 * A₂) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun idx ↦ α idx • whFamily N P Q q₁ p₁ φ idx +
        β idx • whFamily N P Q q₂ p₂ ψ idx)
      (sInf (Set.range fun idx ↦ ‖α idx‖) ^ 2 * A₁ +
        sInf (Set.range fun idx ↦ ‖β idx‖) ^ 2 * A₂ -
        2 * sSup (Set.range fun idx ↦ ‖α idx‖) *
          sSup (Set.range fun idx ↦ ‖β idx‖) * Real.sqrt (B₁ * B₂))
      ((sSup (Set.range fun idx ↦ ‖α idx‖) * Real.sqrt B₁ +
        sSup (Set.range fun idx ↦ ‖β idx‖) * Real.sqrt B₂) ^ 2) :=
  isHilbertFrame_smul_add_smul hφ hψ α β hα hβ hcond

end DualOperatorBddSeq

/-! ### Genuine `L²(ℝ, ℂ)` counterexample and joint intended-domain witnesses -/

section CounterexampleAndWitnesses

private lemma whAtom_smul (P Q q₀ p₀ : ℝ) (c : ℂ) (φ : Lp ℂ 2 (volume : Measure ℝ))
    (m n : ℤ) : whAtom P Q q₀ p₀ (c • φ) m n = c • whAtom P Q q₀ p₀ φ m n := by
  rw [whAtom_def, whAtom_def, map_smul]

private lemma whFamily_smul (N : ℕ) (P Q : ℝ) (q₀ p₀ : Fin N → ℝ) (c : ℂ)
    (φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)) (idx : Fin N × ℤ × ℤ) :
    whFamily N P Q q₀ p₀ (fun l ↦ c • φ l) idx = c • whFamily N P Q q₀ p₀ φ idx := by
  rw [whFamily_apply, whFamily_apply, whAtom_smul]

private lemma isHilbertFrame_const_smul {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {A B : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame ℂ v A B) {c : ℂ} (hc : c ≠ 0) :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ c • v i) (‖c‖ ^ 2 * A) (‖c‖ ^ 2 * B) := by
  have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  obtain ⟨hA, hAB, hx⟩ := InnerProductSpace.isHilbertFrame_iff.mp hv
  refine InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨mul_pos hc2 hA, mul_le_mul_of_nonneg_left hAB hc2.le, fun x ↦ ?_⟩
  have hinner : ∀ i : ι, ‖⟪c • v i, x⟫_ℂ‖ ^ 2 = ‖c‖ ^ 2 * ‖⟪v i, x⟫_ℂ‖ ^ 2 := fun i ↦ by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]
  simp_rw [hinner]
  refine ⟨(hx x).1.mul_left _, ?_, ?_⟩
  · rw [tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx x).2.1 hc2.le
  · rw [tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx x).2.2 hc2.le

private lemma ne_zero_of_isHilbertFrame_whFamily_one {P Q q₀ p₀ A B : ℝ}
    {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 P Q (fun _ ↦ q₀) (fun _ ↦ p₀) (fun _ ↦ φ)) A B) : φ ≠ 0 := by
  intro h0
  have hz : ∀ idx, whFamily 1 P Q (fun _ ↦ q₀) (fun _ ↦ p₀) (fun _ ↦ φ) idx = 0 := fun idx ↦ by
    rw [whFamily_apply, h0, whAtom_def, map_zero]
  have : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := nontrivial_lp_two_real
  obtain ⟨f, hf0⟩ := exists_ne (0 : Lp ℂ 2 (volume : Measure ℝ))
  exact hf0 (hf.eq_zero_of_forall_inner_eq_zero fun idx ↦ by rw [hz idx, inner_zero_left])

private lemma isHilbertFrame_whFamily_one_indicator_Ioc_two_tight (q₀ : ℝ) (hq₀ : |q₀| = 1)
    (hφ : MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 volume) :
    InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (fun _ ↦ q₀) (fun _ ↦ Real.pi)
        (fun _ ↦ hφ.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))))) 2 2 := by
  rw [isHilbertFrame_whFamily_one_iff_whAtom, isHilbertFrame_whAtom_iff_gabor_abs]
  have hpi : |1 * Real.pi / (2 * Real.pi)| = (1 / 2 : ℝ) := by
    rw [show 1 * Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero]]
    norm_num
  rw [hq₀, hpi]
  exact Gabor.isHilbertFrame_gaborSystemLp_indicator_Ioc_one_half hφ

/-- Genuine `L²(ℝ, ℂ)` Parseval (`(1, 1)`-tight) Weyl--Heisenberg frame generated by
`φ₀ = (1 / √2) • 1_{(0, 1]}` at `P = 1, Q = 0, N = 1, q₀ = 1, p₀ = π` (so `|p₀ * q₀| = π < 2π`
and `φ₀ ≠ 0`). -/
theorem isTightFrame_whFamily_indicator_Ioc_one_one
    (hφ : MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 volume) :
    let φ₀ : Lp ℂ 2 (volume : Measure ℝ) :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        hφ.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
    φ₀ ≠ 0 ∧
      |(Real.pi : ℝ) * 1| < 2 * Real.pi ∧
      InnerProductSpace.IsTightFrame ℂ
        (whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ φ₀)) 1 := by
  intro φ₀
  have h2 : InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi)
        (fun _ ↦ hφ.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))))) 2 2 :=
    isHilbertFrame_whFamily_one_indicator_Ioc_two_tight 1 abs_one hφ
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hs0 : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsn : ‖s‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt zero_le_two]
  have h1 : InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ φ₀)) 1 1 := by
    have hsframe := isHilbertFrame_const_smul h2 hs0
    rw [hsn, show (1 / 2 : ℝ) * 2 = 1 by norm_num] at hsframe
    have hfun : whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ φ₀) =
        fun idx ↦ s • whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi)
          (fun _ ↦ hφ.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))) idx :=
      funext fun idx ↦ whFamily_smul 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) s _ idx
    rwa [hfun]
  refine ⟨ne_zero_of_isHilbertFrame_whFamily_one h1, ?_, InnerProductSpace.isTightFrame_iff.mpr h1⟩
  rw [mul_one, abs_of_pos Real.pi_pos]
  linarith [Real.pi_pos]

/-- Normalized indicator `((1 / √2) : ℂ) • 1_{(0, 1]}` in `L²(ℝ, ℂ)`, which generates a Parseval
`(1, 1)`-tight Weyl--Heisenberg frame at `P = 1, Q = 0, N = 1, q₀ = 1, p₀ = π`. -/
def whUnitIndicatorLp : Lp ℂ 2 (volume : Measure ℝ) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    indicatorConstLp 2 (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
      (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

/-- Definitional equation for `WeylHeisenberg.whUnitIndicatorLp`. -/
theorem whUnitIndicatorLp_def :
    whUnitIndicatorLp =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        indicatorConstLp 2 (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
          (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top) (1 : ℂ) := by
  rfl

private lemma whUnitIndicatorLp_spec :
    whUnitIndicatorLp ≠ 0 ∧
      |(Real.pi : ℝ) * 1| < 2 * Real.pi ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ whUnitIndicatorLp)) 1 1 := by
  have hmem := memLp_indicator_Ioc_zero_one
  have hcoe : indicatorConstLp 2 (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
        (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top) (1 : ℂ) =
      hmem.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) :=
    Lp.ext (indicatorConstLp_coeFn.trans hmem.coeFn_toLp.symm)
  obtain ⟨hne, hlat, htight⟩ := isTightFrame_whFamily_indicator_Ioc_one_one hmem
  have heq : whUnitIndicatorLp = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      hmem.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) := by
    rw [whUnitIndicatorLp_def, hcoe]
  rw [heq]
  exact ⟨hne, hlat, InnerProductSpace.isTightFrame_iff.mp htight⟩

/-- **Genuine `L²(ℝ, ℂ)` `k = 3` counterexample to the single-index condition**: at
`P = 1, Q = 0, N = 1, q₀ = 1, p₀ = π` (so `|p₀ * q₀| = π < 2π`), taking the Parseval window
`φ₀ = (1 / √2) • 1_{(0, 1]} ≠ 0`, `φ = ![φ₀, 10 • φ₀, (-11) • φ₀]`, `c = ![1, 1, 1]`,
`A = ![1, 100, 121]`, `B = ![1, 100, 121]`, and `j = 0`, every hypothesis of the single-index sum
criterion holds (`42 < 222`), yet the summed family vanishes identically and is not a Hilbert frame
for any bounds `(A', B')`. -/
theorem theorem_sfn_finThree_counterexample :
    let hμ : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top
    let φ₀ : Lp ℂ 2 (volume : Measure ℝ) :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        indicatorConstLp 2 (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc hμ (1 : ℂ)
    let φ : Fin 3 → Fin 1 → Lp ℂ 2 (volume : Measure ℝ) :=
      ![fun _ ↦ φ₀, fun _ ↦ (10 : ℂ) • φ₀, fun _ ↦ (-11 : ℂ) • φ₀]
    let q₀ : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    let p₀ : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ Real.pi
    let c : Fin 3 → ℂ := ![1, 1, 1]
    let A : Fin 3 → ℝ := ![1, 100, 121]
    let B : Fin 3 → ℝ := ![1, 100, 121]
    (∀ i l, φ i l ≠ 0) ∧
    (∀ i l, |p₀ i l * q₀ i l| < 2 * Real.pi) ∧
    (∀ i, c i ≠ 0) ∧
    (∀ i, InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (q₀ i) (p₀ i) (φ i)) (A i) (B i)) ∧
    (2 * Real.sqrt (B 0) * (∑ i ∈ Finset.univ.erase 0, ‖c i‖ * Real.sqrt (B i)) <
      ‖c 0‖ * A 0 + ∑ i ∈ Finset.univ.erase 0, ‖c i ^ 2 / c 0‖ * A i) ∧
    (∀ idx, (∑ i : Fin 3, c i • whFamily 1 1 0 (q₀ i) (p₀ i) (φ i) idx) = 0) ∧
    (∀ A' B' : ℝ, ¬ InnerProductSpace.IsHilbertFrame ℂ
      (fun idx ↦ ∑ i : Fin 3, c i • whFamily 1 1 0 (q₀ i) (p₀ i) (φ i) idx) A' B') := by
  intro hμ φ₀ φ q₀ p₀ c A B
  obtain ⟨hφ₀_ne, hlat, hf0⟩ := whUnitIndicatorLp_spec
  have hφ₀_eq : φ₀ = whUnitIndicatorLp := whUnitIndicatorLp_def.symm
  have hφ₀_ne' : φ₀ ≠ 0 := hφ₀_eq ▸ hφ₀_ne
  have hf0' : InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ φ₀)) 1 1 := hφ₀_eq ▸ hf0
  have hφ_ne : ∀ i l, φ i l ≠ 0 := fun i _ ↦ by
    fin_cases i
    · exact hφ₀_ne'
    · exact smul_ne_zero (by norm_num) hφ₀_ne'
    · exact smul_ne_zero (by norm_num) hφ₀_ne'
  have hv : ∀ i, InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (q₀ i) (p₀ i) (φ i)) (A i) (B i) := by
    intro i; fin_cases i
    · exact hf0'
    · change InnerProductSpace.IsHilbertFrame ℂ (whFamily 1 1 0 (q₀ 1) (p₀ 1) (φ 1)) (A 1) (B 1)
      have hsm := isHilbertFrame_const_smul hf0' (c := (10 : ℂ)) (by norm_num)
      have hA1 : A 1 = ‖(10 : ℂ)‖ ^ 2 * 1 := by simp [A]; norm_num
      have hB1 : B 1 = ‖(10 : ℂ)‖ ^ 2 * 1 := by simp [B]; norm_num
      have hfun : whFamily 1 1 0 (q₀ 1) (p₀ 1) (φ 1) =
          fun idx ↦ (10 : ℂ) • whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ φ₀) idx :=
        funext fun idx ↦ whFamily_smul 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (10 : ℂ) _ idx
      rwa [hA1, hB1, hfun]
    · change InnerProductSpace.IsHilbertFrame ℂ (whFamily 1 1 0 (q₀ 2) (p₀ 2) (φ 2)) (A 2) (B 2)
      have hsm := isHilbertFrame_const_smul hf0' (c := (-11 : ℂ)) (by norm_num)
      have hA2 : A 2 = ‖(-11 : ℂ)‖ ^ 2 * 1 := by simp [A]; norm_num
      have hB2 : B 2 = ‖(-11 : ℂ)‖ ^ 2 * 1 := by simp [B]; norm_num
      have hfun : whFamily 1 1 0 (q₀ 2) (p₀ 2) (φ 2) =
          fun idx ↦ (-11 : ℂ) • whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ φ₀) idx :=
        funext fun idx ↦ whFamily_smul 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (-11 : ℂ) _ idx
      rwa [hA2, hB2, hfun]
  have hcond : 2 * Real.sqrt (B 0) * (∑ i ∈ Finset.univ.erase 0, ‖c i‖ * Real.sqrt (B i)) <
      ‖c 0‖ * A 0 + ∑ i ∈ Finset.univ.erase 0, ‖c i ^ 2 / c 0‖ * A i := by
    have her : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [her, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    rcases (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 ∧ A 0 = 1 ∧ A 1 = 100 ∧ A 2 = 121 ∧
          B 0 = 1 ∧ B 1 = 100 ∧ B 2 = 121) with
      ⟨hc0, hc1, hc2, hA0, hA1, hA2, hB0, hB1, hB2⟩
    rw [hc0, hc1, hc2, hA0, hA1, hA2, hB0, hB1, hB2,
      (by norm_num : (100 : ℝ) = 10 ^ 2), Real.sqrt_sq (by norm_num),
      (by norm_num : (121 : ℝ) = 11 ^ 2), Real.sqrt_sq (by norm_num)]
    norm_num
  have hzero : ∀ idx,
      (∑ i : Fin 3, c i • whFamily 1 1 0 (q₀ i) (p₀ i) (φ i) idx) = 0 := fun idx ↦ by
    rw [Fin.sum_univ_three]
    have h1 : whFamily 1 1 0 (q₀ 1) (p₀ 1) (φ 1) idx =
        (10 : ℂ) • whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ φ₀) idx :=
      whFamily_smul 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (10 : ℂ) (fun _ ↦ φ₀) idx
    have h2 : whFamily 1 1 0 (q₀ 2) (p₀ 2) (φ 2) idx =
        (-11 : ℂ) • whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ φ₀) idx :=
      whFamily_smul 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (-11 : ℂ) (fun _ ↦ φ₀) idx
    change (1 : ℂ) • whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ φ₀) idx +
      (1 : ℂ) • whFamily 1 1 0 (q₀ 1) (p₀ 1) (φ 1) idx +
      (1 : ℂ) • whFamily 1 1 0 (q₀ 2) (p₀ 2) (φ 2) idx = 0
    rw [h1, h2, smul_smul, smul_smul, one_mul, one_mul, ← add_smul, ← add_smul,
      (by norm_num : (1 : ℂ) + 10 + (-11) = 0), zero_smul]
  refine ⟨hφ_ne, fun _ _ ↦ hlat, fun i ↦ by fin_cases i <;> norm_num [c], hv, hcond, hzero,
    fun A' B' hf ↦ ?_⟩
  exact hφ₀_ne' (hf.eq_zero_of_forall_inner_eq_zero fun idx ↦ by rw [hzero idx, inner_zero_left])

/-- **Genuine `L²(ℝ, ℂ)` counterexample for negative `m₁` in `theorem_operator`**: at
`P = 1, Q = 0, N = 1, q₀ = 1, p₀ = π` with the Parseval window `whUnitIndicatorLp ≠ 0`
(`|p₀ 0 * q₀ 0| = π < 2π`), taking `Θ₁ = 0`, `Θ₂ = 1`, `m₁ = -2 < 0`, and `m₂ = 1`, every
hypothesis of `theorem_operator` except `0 ≤ m₁` holds (`0 < 5`), yet the target `(5, 1)`-frame
conclusion fails because the claimed lower bound `5` exceeds the upper bound `1`. -/
theorem theorem_operator_neg_counterexample :
    let q₀ : Fin 1 → ℝ := fun _ ↦ 1
    let p₀ : Fin 1 → ℝ := fun _ ↦ Real.pi
    let φ : Fin 1 → Lp ℂ 2 (volume : Measure ℝ) := fun _ ↦ whUnitIndicatorLp
    let Θ₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := 0
    let Θ₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := 1
    let m₁ : ℝ := -2
    let m₂ : ℝ := 1
    φ 0 ≠ 0 ∧
      |p₀ 0 * q₀ 0| < 2 * Real.pi ∧
      InnerProductSpace.IsHilbertFrame ℂ (whFamily 1 1 0 q₀ p₀ φ) 1 1 ∧
      m₁ < 0 ∧
      (∀ f : Lp ℂ 2 (volume : Measure ℝ), m₁ * ‖f‖ ≤ ‖Θ₁.adjoint f‖) ∧
      (∀ f : Lp ℂ 2 (volume : Measure ℝ), m₂ * ‖f‖ ≤ ‖Θ₂.adjoint f‖) ∧
      2 * Real.sqrt (1 * 1) * ‖Θ₁‖ * ‖Θ₂‖ < 1 * m₁ ^ 2 + 1 * m₂ ^ 2 ∧
      ¬ InnerProductSpace.IsHilbertFrame ℂ
        (fun idx ↦ Θ₁ (whFamily 1 1 0 q₀ p₀ φ idx) + Θ₂ (whFamily 1 1 0 q₀ p₀ φ idx))
        (1 * m₁ ^ 2 + 1 * m₂ ^ 2 - 2 * Real.sqrt (1 * 1) * ‖Θ₁‖ * ‖Θ₂‖)
        ((Real.sqrt 1 * ‖Θ₁‖ + Real.sqrt 1 * ‖Θ₂‖) ^ 2) := by
  intro q₀ p₀ φ Θ₁ Θ₂ m₁ m₂
  have : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := nontrivial_lp_two_real
  obtain ⟨hφ_ne, hlat, hframe⟩ := whUnitIndicatorLp_spec
  refine ⟨hφ_ne, hlat, hframe, by norm_num [m₁], fun f ↦ ?_, fun f ↦ ?_, ?_, fun hf ↦ ?_⟩
  · simp only [Θ₁, map_zero, zero_apply, norm_zero, m₁]
    nlinarith [norm_nonneg f]
  · simp only [Θ₂, ContinuousLinearMap.adjoint_one, one_apply_eq_self, m₂, one_mul, le_rfl]
  · simp only [Θ₁, m₁, m₂, norm_zero, mul_zero, zero_mul]
    norm_num
  · have hle := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.1
    simp only [Θ₁, Θ₂, m₁, m₂, mul_one, Real.sqrt_one, norm_zero, norm_one] at hle
    norm_num at hle

/-! ### Non-tight `(2, 8)` Weyl--Heisenberg frame via Walnut's criterion and theorem witnesses -/

private def stepIocFun (x : ℝ) : ℂ :=
  Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ)) x +
    Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (fun _ ↦ (2 : ℂ)) x

private lemma memLp_stepIocFun : MemLp stepIocFun 2 volume := by
  have h1 : MemLp (Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ)
      (Or.inr (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top))
  have h2 : MemLp (Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (fun _ ↦ (2 : ℂ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (2 : ℂ)
      (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  exact h1.add h2

private lemma stepIocFun_eq_zero_of_notMem {y : ℝ} (hy : y ∉ Set.Ioc (0 : ℝ) 1) :
    stepIocFun y = 0 := by
  have h1 : y ∉ Set.Ioc (0 : ℝ) (1 / 2) := fun h ↦ hy ⟨h.1, h.2.trans (by norm_num)⟩
  have h2 : y ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h ↦ hy ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans h.1, h.2⟩
  rw [stepIocFun, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]

private lemma stepIocFun_norm_sq_bounds {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    1 ≤ ‖stepIocFun x‖ ^ 2 ∧ ‖stepIocFun x‖ ^ 2 ≤ 4 := by
  by_cases hx1 : x ≤ 1 / 2
  · have hm1 : x ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hx.1, hx1⟩
    have hm2 : x ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt_of_ge hx1 h.1
    rw [stepIocFun, Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, add_zero, norm_one]
    norm_num
  · have hm1 : x ∉ Set.Ioc (0 : ℝ) (1 / 2) := fun h ↦ hx1 h.2
    have hm2 : x ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨lt_of_not_ge hx1, hx.2⟩
    rw [stepIocFun, Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_add,
      RCLike.norm_ofNat]; norm_num

private lemma stepIocFun_at_half : ‖stepIocFun (1 / 2)‖ ^ 2 = 1 := by
  have hm1 : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hm2 : (1 / 2 : ℝ) ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h ↦ lt_irrefl _ h.1
  rw [stepIocFun, Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, add_zero, norm_one]
  norm_num

private lemma stepIocFun_at_one : ‖stepIocFun 1‖ ^ 2 = 4 := by
  have hm1 : (1 : ℝ) ∉ Set.Ioc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2]
  have hm2 : (1 : ℝ) ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rw [stepIocFun, Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_add,
    RCLike.norm_ofNat]; norm_num

private lemma sub_int_mem_Ioc_zero_one_iff {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (n : ℤ) :
    x - (n : ℝ) * 1 ∈ Set.Ioc (0 : ℝ) 1 ↔ n = 0 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simpa using hx⟩
  rw [mul_one] at h1 h2
  have hn1 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith [hx.1, h2])
  have hn2 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hx.2, h1])
  omega

private lemma sub_two_int_mem_Ioc_zero_one_iff {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (k : ℤ) :
    x - (k : ℝ) / (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ↔ k = 0 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simpa using hx⟩
  rw [div_div_eq_mul_div, div_one, mul_comm] at h1 h2
  have hk1 : (-1 : ℤ) < 2 * k := by
    exact_mod_cast (show (-1 : ℝ) < 2 * (k : ℝ) by linarith [hx.1, h2])
  have hk2 : 2 * k < 1 := by
    exact_mod_cast (show 2 * (k : ℝ) < 1 by linarith [hx.2, h1])
  omega

private lemma isHilbertFrame_gaborSystemLp_stepIoc :
    InnerProductSpace.IsHilbertFrame ℂ
      (Gabor.gaborSystemLp (memLp_stepIocFun.toLp stepIocFun) 1 (1 / 2)) 2 8 := by
  have hdiag_term : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℤ,
      ‖stepIocFun (x - (n : ℝ) * 1)‖ ^ 2 = if n = 0 then ‖stepIocFun x‖ ^ 2 else 0 :=
    fun x hx n ↦ by
      by_cases hn : n = 0
      · subst hn; simp
      · have hz : stepIocFun (x - (n : ℝ) * 1) = 0 :=
          stepIocFun_eq_zero_of_notMem ((sub_int_mem_Ioc_zero_one_iff hx n).mp.mt hn)
        rw [hz]
        simp [hn]
  have hdiag_sum : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (∑' n : ℤ, ‖stepIocFun (x - (n : ℝ) * 1)‖ ^ 2) = ‖stepIocFun x‖ ^ 2 := fun x hx ↦ by
    simp_rw [hdiag_term x hx]
    exact tsum_ite_eq (0 : ℤ) (fun _ ↦ ‖stepIocFun x‖ ^ 2)
  have hcoeff_val : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℤ,
      Gabor.walnutCoeff stepIocFun 1 (1 / 2) k x =
        if k = 0 then ((‖stepIocFun x‖ ^ 2 : ℝ) : ℂ) else 0 := fun x hx k ↦ by
    rw [Gabor.walnutCoeff_apply]
    have hterm : ∀ n : ℤ, stepIocFun (x - (n : ℝ) * 1) *
          star (stepIocFun (x - (n : ℝ) * 1 - (k : ℝ) / (1 / 2 : ℝ))) =
        if n = 0 then (if k = 0 then ((‖stepIocFun x‖ ^ 2 : ℝ) : ℂ) else 0) else 0 :=
      fun n ↦ by
        by_cases hn : n = 0
        · subst hn
          simp only [↓reduceIte, Int.cast_zero, zero_mul, sub_zero]
          by_cases hk : k = 0
          · subst hk
            simp only [↓reduceIte, Int.cast_zero, zero_div, sub_zero, Complex.star_def,
              Complex.mul_conj', Complex.ofReal_pow]
          · simp only [hk, ↓reduceIte]
            rw [stepIocFun_eq_zero_of_notMem ((sub_two_int_mem_Ioc_zero_one_iff hx k).mp.mt hk),
              star_zero, mul_zero]
        · simp only [hn, ↓reduceIte]
          rw [stepIocFun_eq_zero_of_notMem ((sub_int_mem_Ioc_zero_one_iff hx n).mp.mt hn),
            zero_mul]
    simp_rw [hterm]
    exact tsum_ite_eq 0 _
  have hlow_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      Gabor.walnutLower stepIocFun 1 (1 / 2) x = ‖stepIocFun x‖ ^ 2 := fun x hx ↦ by
    rw [Gabor.walnutLower_apply, hdiag_sum x hx]
    simp_rw [hcoeff_val x hx, show ∀ k : ℤ,
      (if k = 0 then (0 : ℝ) else ‖if k = 0 then ((‖stepIocFun x‖ ^ 2 : ℝ) : ℂ) else 0‖) = 0 from
      fun k ↦ by by_cases hk : k = 0 <;> simp [hk]]
    norm_num
  have hupp_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      Gabor.walnutUpper stepIocFun 1 (1 / 2) x = ‖stepIocFun x‖ ^ 2 := fun x hx ↦ by
    rw [Gabor.walnutUpper_apply]
    simp_rw [hcoeff_val x hx, show ∀ k : ℤ,
      ‖if k = 0 then ((‖stepIocFun x‖ ^ 2 : ℝ) : ℂ) else 0‖ =
        if k = 0 then ‖stepIocFun x‖ ^ 2 else 0 from fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp [Complex.norm_real]
      · simp [hk]]
    exact tsum_ite_eq (0 : ℤ) (fun _ ↦ ‖stepIocFun x‖ ^ 2)
  have hbdd_upp : BddAbove (Gabor.walnutUpper stepIocFun 1 (1 / 2) '' Set.Ioc 0 1) := by
    refine ⟨4, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    rw [hupp_eq x hx]; exact (stepIocFun_norm_sq_bounds hx).2
  have hbdd_low : BddBelow (Gabor.walnutLower stepIocFun 1 (1 / 2) '' Set.Ioc 0 1) := by
    refine ⟨1, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    rw [hlow_eq x hx]; exact (stepIocFun_norm_sq_bounds hx).1
  have hsInf : sInf (Gabor.walnutLower stepIocFun 1 (1 / 2) '' Set.Ioc 0 1) = 1 := by
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_)
    · refine (csInf_le hbdd_low ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩).trans_eq ?_
      rw [hlow_eq (1 / 2) ⟨by norm_num, by norm_num⟩, stepIocFun_at_half]
    · rintro _ ⟨x, hx, rfl⟩; rw [hlow_eq x hx]; exact (stepIocFun_norm_sq_bounds hx).1
  have hsSup : sSup (Gabor.walnutUpper stepIocFun 1 (1 / 2) '' Set.Ioc 0 1) = 4 := by
    refine le_antisymm (csSup_le ⟨_, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; rw [hupp_eq x hx]; exact (stepIocFun_norm_sq_bounds hx).2
    · refine le_trans ?_ (le_csSup hbdd_upp ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩)
      rw [hupp_eq 1 ⟨by norm_num, le_rfl⟩, stepIocFun_at_one]
  have hA : 0 < (1 / 2 : ℝ)⁻¹ * sInf (Gabor.walnutLower stepIocFun 1 (1 / 2) '' Set.Ioc 0 1) := by
    rw [hsInf]; norm_num
  have hthm := Gabor.isHilbertFrame_gaborSystemLp_of_walnut_Ioc (φ := stepIocFun) (a := 1)
    (b := 1 / 2) zero_lt_one (by norm_num) memLp_stepIocFun
    (fun x hx ↦ by
      simp_rw [hdiag_term x hx]; exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp_all)
    (fun x hx ↦ by
      simp_rw [hcoeff_val x hx]; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all)
    hbdd_upp hA
  rwa [hsInf, hsSup, show (1 / 2 : ℝ)⁻¹ * 1 = 2 by norm_num,
    show (1 / 2 : ℝ)⁻¹ * 4 = 8 by norm_num] at hthm

/-- Genuine non-tight `(2, 8)` Weyl--Heisenberg frame in `L²(ℝ, ℂ)` obtained via Walnut's
criterion from the piecewise-constant window `1_{(0, 1/2]} + 2 • 1_{(1/2, 1]}` at
`P = 1, Q = 0, N = 1`, `q₀ = ±1`, `p₀ = π`. -/
theorem isHilbertFrame_whFamily_stepIoc (q₀ : ℝ) (hq₀ : |q₀| = 1)
    (hψ : MemLp (fun x ↦
      Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ)) x +
        Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (fun _ ↦ (2 : ℂ)) x) 2 volume) :
    let ψ : Lp ℂ 2 (volume : Measure ℝ) := hψ.toLp _
    ψ ≠ 0 ∧
      |(Real.pi : ℝ) * q₀| < 2 * Real.pi ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (whFamily 1 1 0 (fun _ ↦ q₀) (fun _ ↦ Real.pi) (fun _ ↦ ψ)) 2 8 := by
  intro ψ
  have hpi : |1 * Real.pi / (2 * Real.pi)| = (1 / 2 : ℝ) := by
    rw [show 1 * Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero]]
    norm_num
  have hframe : InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (fun _ ↦ q₀) (fun _ ↦ Real.pi) (fun _ ↦ ψ)) 2 8 := by
    rw [isHilbertFrame_whFamily_one_iff_whAtom, isHilbertFrame_whAtom_iff_gabor_abs, hq₀, hpi]
    have hψ_eq : ψ = memLp_stepIocFun.toLp stepIocFun :=
      Lp.ext (hψ.coeFn_toLp.trans memLp_stepIocFun.coeFn_toLp.symm)
    rw [hψ_eq]
    exact isHilbertFrame_gaborSystemLp_stepIoc
  refine ⟨ne_zero_of_isHilbertFrame_whFamily_one hframe, ?_, hframe⟩
  rw [abs_mul, hq₀, mul_one, abs_of_pos Real.pi_pos]
  linarith [Real.pi_pos]

/-- **Joint intended-domain witness for `theorem_sfn_le_two`**: combines the non-tight `(2, 8)`
Weyl--Heisenberg frame (`q₀ = 1, p₀ = π`) and the Parseval `(1, 1)` frame (`q₀ = 1, p₀ = π`) with
weights `c = ![1, 1 / 10]` at `j = 0`, satisfying `P = 1 ≠ 0`, `|p₀ * q₀| < 2π`, nonzero windows,
and the single-index bound, yielding a genuine `L²(ℝ, ℂ)` Hilbert frame. -/
theorem witness_sfn_le_two :
    ∃ (q₀ p₀ : Fin 2 → Fin 1 → ℝ) (φ : Fin 2 → Fin 1 → Lp ℂ 2 (volume : Measure ℝ))
      (c : Fin 2 → ℂ) (A B : Fin 2 → ℝ),
      (∀ i l, φ i l ≠ 0) ∧
      (∀ i l, |p₀ i l * q₀ i l| < 2 * Real.pi) ∧
      (∀ i, InnerProductSpace.IsHilbertFrame ℂ
        (whFamily 1 1 0 (q₀ i) (p₀ i) (φ i)) (A i) (B i)) ∧
      c 0 ≠ 0 ∧
      (2 * Real.sqrt (B 0) *
          (∑ i ∈ Finset.univ.erase 0, ‖c i‖ * Real.sqrt (B i)) <
        ‖c 0‖ * A 0 + ∑ i ∈ Finset.univ.erase 0, ‖c i ^ 2 / c 0‖ * A i) ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (fun idx ↦ ∑ i : Fin 2, c i • whFamily 1 1 0 (q₀ i) (p₀ i) (φ i) idx)
        (∑ i : Fin 2, ‖c i‖ ^ 2 * A i -
          2 * ∑ i ∈ Finset.univ.erase 0, ‖c 0 * c i‖ * Real.sqrt (B 0 * B i))
        ((2 : ℝ) * ∑ i : Fin 2, ‖c i‖ ^ 2 * B i) := by
  obtain ⟨hψ₀_ne, hlat₀, hf₀⟩ := isHilbertFrame_whFamily_stepIoc 1 abs_one memLp_stepIocFun
  let ψ₀ : Lp ℂ 2 (volume : Measure ℝ) := memLp_stepIocFun.toLp stepIocFun
  obtain ⟨hφ₁_ne, hlat₁, htight₁⟩ :=
    isTightFrame_whFamily_indicator_Ioc_one_one memLp_indicator_Ioc_zero_one
  let φ₁ : Lp ℂ 2 (volume : Measure ℝ) := ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    memLp_indicator_Ioc_zero_one.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
  let q₀ : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
  let p₀ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ Real.pi
  let φ : Fin 2 → Fin 1 → Lp ℂ 2 (volume : Measure ℝ) := ![fun _ ↦ ψ₀, fun _ ↦ φ₁]
  let c : Fin 2 → ℂ := ![1, (1 / 10 : ℂ)]
  let A : Fin 2 → ℝ := ![2, 1]
  let B : Fin 2 → ℝ := ![8, 1]
  have hv : ∀ i : Fin 2, InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (q₀ i) (p₀ i) (φ i)) (A i) (B i) := fun i ↦ by
    fin_cases i
    · exact hf₀
    · exact InnerProductSpace.isTightFrame_iff.mp htight₁
  have hc0 : c 0 ≠ 0 := by simp [c]
  have hcond : 2 * Real.sqrt (B 0) *
      (∑ i ∈ Finset.univ.erase 0, ‖c i‖ * Real.sqrt (B i)) <
      ‖c 0‖ * A 0 + ∑ i ∈ Finset.univ.erase 0, ‖c i ^ 2 / c 0‖ * A i := by
    have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [her, Finset.sum_singleton, Finset.sum_singleton]
    simp only [c, A, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_one, div_one, one_mul, Real.sqrt_one, mul_one, norm_pow]
    have hnorm : ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) := by norm_num
    have hsqrt8 : Real.sqrt 8 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hnorm]; linarith
  refine ⟨q₀, p₀, φ, c, A, B, fun i _ ↦ by fin_cases i <;> assumption,
    fun i _ ↦ by fin_cases i <;> [exact hlat₀; exact hlat₁], hv, hc0, hcond,
    theorem_sfn_le_two (k := 2) le_rfl hv 0 hc0 hcond⟩

/-- **Joint intended-domain witness for `theorem_dual`**: constructs a two-generator (`N = 2`)
non-canonical dual Weyl--Heisenberg frame pair `(φ, ψ)` in `L²(ℝ, ℂ)` at `P = 1, Q = 0`,
`q₁ = q₂ = 1, p₁ = p₂ = π`, verifying `|p * q| < 2π`, nonzero generators, both frame bounds
`(5 / 2, 5 / 2)` and `(5 / 8, 5 / 8)`, unconditional dual reconstruction, and the summed frame with
bounds `(5 / 2 + 5 / 8 + 2, 5 / 2 + 5 / 8 + 2)`. -/
theorem witness_dual :
    ∃ (q₁ p₁ q₂ p₂ : Fin 2 → ℝ) (φ ψ : Fin 2 → Lp ℂ 2 (volume : Measure ℝ))
      (A₁ B₁ A₂ B₂ : ℝ),
      (∀ l, φ l ≠ 0 ∧ ψ l ≠ 0) ∧
      (∀ l, |p₁ l * q₁ l| < 2 * Real.pi ∧ |p₂ l * q₂ l| < 2 * Real.pi) ∧
      InnerProductSpace.IsHilbertFrame ℂ (whFamily 2 1 0 q₁ p₁ φ) A₁ B₁ ∧
      InnerProductSpace.IsHilbertFrame ℂ (whFamily 2 1 0 q₂ p₂ ψ) A₂ B₂ ∧
      ((∀ f : Lp ℂ 2 (volume : Measure ℝ),
          HasSum (fun idx ↦ ⟪whFamily 2 1 0 q₁ p₁ φ idx, f⟫_ℂ •
            whFamily 2 1 0 q₂ p₂ ψ idx) f) ∨
        (∀ f : Lp ℂ 2 (volume : Measure ℝ),
          HasSum (fun idx ↦ ⟪whFamily 2 1 0 q₂ p₂ ψ idx, f⟫_ℂ •
            whFamily 2 1 0 q₁ p₁ φ idx) f)) ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (fun idx ↦ whFamily 2 1 0 q₁ p₁ φ idx + whFamily 2 1 0 q₂ p₂ ψ idx)
        (A₁ + A₂ + 2) (B₁ + B₂ + 2) := by
  let hmem := memLp_indicator_Ioc_zero_one
  let χ : Lp ℂ 2 (volume : Measure ℝ) :=
    hmem.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
  have hχ_frame : InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ Real.pi) (fun _ ↦ χ)) 2 2 :=
    isHilbertFrame_whFamily_one_indicator_Ioc_two_tight 1 abs_one hmem
  have hχ_atom : InnerProductSpace.IsTightFrame ℂ
      (fun mn : ℤ × ℤ ↦ whAtom 1 0 1 Real.pi χ mn.1 mn.2) 2 :=
    InnerProductSpace.isTightFrame_iff.mpr
      ((isHilbertFrame_whFamily_one_iff_whAtom 1 0 1 Real.pi χ 2 2).mp hχ_frame)
  have hχ_ne : χ ≠ 0 := ne_zero_of_isHilbertFrame_whFamily_one hχ_frame
  let q : Fin 2 → ℝ := fun _ ↦ 1
  let p : Fin 2 → ℝ := fun _ ↦ Real.pi
  let c₁ : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), 1]
  let c₂ : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)]
  let φ : Fin 2 → Lp ℂ 2 (volume : Measure ℝ) := fun l ↦ c₁ l • χ
  let ψ : Fin 2 → Lp ℂ 2 (volume : Measure ℝ) := fun l ↦ c₂ l • χ
  have hχ_sq : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      Summable (fun mn : ℤ × ℤ ↦ ‖⟪whAtom 1 0 1 Real.pi χ mn.1 mn.2, f⟫_ℂ‖ ^ 2) ∧
      (∑' mn : ℤ × ℤ, ‖⟪whAtom 1 0 1 Real.pi χ mn.1 mn.2, f⟫_ℂ‖ ^ 2) = 2 * ‖f‖ ^ 2 := by
    intro f
    have hx := (InnerProductSpace.isHilbertFrame_iff.mp
      (InnerProductSpace.isTightFrame_iff.mp hχ_atom)).2.2 f
    exact ⟨hx.1, le_antisymm hx.2.2 hx.2.1⟩
  have htight_weight : ∀ (d : Fin 2 → ℂ) (K : ℝ),
      (‖d 0‖ ^ 2 * 2 + ‖d 1‖ ^ 2 * 2 = K) → 0 < K →
      InnerProductSpace.IsHilbertFrame ℂ
        (whFamily 2 1 0 q p (fun l ↦ d l • χ)) K K := by
    intro d K hK hK_pos
    rw [isHilbertFrame_whFamily_iff]
    refine ⟨hK_pos, le_rfl, fun f ↦ ?_⟩
    have hsm : ∀ l : Fin 2,
        (fun mn : ℤ × ℤ ↦ ‖⟪whAtom 1 0 (q l) (p l) (d l • χ) mn.1 mn.2, f⟫_ℂ‖ ^ 2) =
        fun mn : ℤ × ℤ ↦ ‖d l‖ ^ 2 * ‖⟪whAtom 1 0 1 Real.pi χ mn.1 mn.2, f⟫_ℂ‖ ^ 2 := fun l ↦ by
      funext mn; rw [whAtom_smul, inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]
    have hs : ∀ l : Fin 2, Summable (fun mn : ℤ × ℤ ↦
        ‖⟪whAtom 1 0 (q l) (p l) (d l • χ) mn.1 mn.2, f⟫_ℂ‖ ^ 2) := fun l ↦ by
      rw [hsm l]; exact (hχ_sq f).1.mul_left _
    have hts : (∑ l : Fin 2, ∑' mn : ℤ × ℤ,
        ‖⟪whAtom 1 0 (q l) (p l) (d l • χ) mn.1 mn.2, f⟫_ℂ‖ ^ 2) = K * ‖f‖ ^ 2 := by
      simp_rw [hsm, tsum_mul_left, (hχ_sq f).2, Fin.sum_univ_two]; rw [← hK]; ring
    exact ⟨hs, hts.ge, hts.le⟩
  have hφ_frame : InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 2 1 0 q p φ) (5 / 2) (5 / 2) := by
    refine htight_weight c₁ (5 / 2) ?_ (by norm_num)
    simp only [c₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_one]
    norm_num
  have hψ_frame : InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 2 1 0 q p ψ) (5 / 8) (5 / 8) := by
    refine htight_weight c₂ (5 / 8) ?_ (by norm_num)
    simp only [c₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.norm_real]; norm_num
  have hdual : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      HasSum (fun idx ↦ ⟪whFamily 2 1 0 q p φ idx, f⟫_ℂ •
        whFamily 2 1 0 q p ψ idx) f := by
    intro f
    have hrec2 : HasSum (fun mn : ℤ × ℤ ↦
        ((1 / 2 : ℝ) : ℂ) • ⟪whAtom 1 0 1 Real.pi χ mn.1 mn.2, f⟫_ℂ •
          whAtom 1 0 1 Real.pi χ mn.1 mn.2) f := by
      simpa [one_div] using InnerProductSpace.IsTightFrame.hasSum_inner_smul hχ_atom f
    have h0 : HasSum (fun mn : ℤ × ℤ ↦
        ⟪whAtom 1 0 (q 0) (p 0) (φ 0) mn.1 mn.2, f⟫_ℂ •
          whAtom 1 0 (q 0) (p 0) (ψ 0) mn.1 mn.2) (((1 / 2 : ℝ) : ℂ) • f) := by
      refine (hrec2.const_smul ((1 / 2 : ℝ) : ℂ)).congr_fun fun mn ↦ ?_
      simp only [φ, ψ, c₁, c₂, Matrix.cons_val_zero, q, p, whAtom_smul, inner_smul_left,
        Complex.conj_ofReal, smul_smul]; congr 1; ring
    have h1 : HasSum (fun mn : ℤ × ℤ ↦
        ⟪whAtom 1 0 (q 1) (p 1) (φ 1) mn.1 mn.2, f⟫_ℂ •
          whAtom 1 0 (q 1) (p 1) (ψ 1) mn.1 mn.2) (((1 / 2 : ℝ) : ℂ) • f) := by
      refine (hrec2.const_smul ((1 / 2 : ℝ) : ℂ)).congr_fun fun mn ↦ ?_
      simp only [φ, ψ, c₁, c₂, Matrix.cons_val_one, Matrix.cons_val_fin_one, q, p, whAtom_smul,
        one_smul, smul_smul]; congr 1; push_cast; ring
    let g : Fin 2 × ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun idx ↦
      ⟪whFamily 2 1 0 q p φ idx, f⟫_ℂ • whFamily 2 1 0 q p ψ idx
    have hu : ∀ (i : Fin 2),
        HasSum (fun mn : ℤ × ℤ ↦ ⟪whAtom 1 0 (q i) (p i) (φ i) mn.1 mn.2, f⟫_ℂ •
          whAtom 1 0 (q i) (p i) (ψ i) mn.1 mn.2) (((1 / 2 : ℝ) : ℂ) • f) →
        HasSum (fun idx : Fin 2 × ℤ × ℤ ↦ if idx.1 = i then g idx else 0)
          (((1 / 2 : ℝ) : ℂ) • f) := fun i hi ↦ by
      refine (Function.Injective.hasSum_iff (g := fun mn : ℤ × ℤ ↦ (i, mn))
        (fun a b h ↦ by simpa using h) (fun idx hnot ↦ ?_)).mp ?_
      · split_ifs with hi'
        · exact absurd ⟨idx.2, Prod.ext hi'.symm rfl⟩ hnot
        · rfl
      · simpa only [Function.comp_def, ↓reduceIte, g, whFamily_apply] using hi
    have hadd := (hu 0 h0).add (hu 1 h1)
    rw [← add_smul, (by norm_num : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1), one_smul] at hadd
    exact hadd.congr_fun fun ⟨l, mn⟩ ↦ by fin_cases l <;> simp [g]
  have hlat : ∀ l : Fin 2, |p l * q l| < 2 * Real.pi := fun _ ↦ by
    simp only [p, q, mul_one, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]
  refine ⟨q, p, q, p, φ, ψ, 5 / 2, 5 / 2, 5 / 8, 5 / 8, ?_, fun l ↦ ⟨hlat l, hlat l⟩,
    hφ_frame, hψ_frame, Or.inl hdual, theorem_dual hφ_frame hψ_frame (Or.inl hdual)⟩
  intro l; fin_cases l
  · exact ⟨smul_ne_zero (by norm_num [c₁]) hχ_ne, smul_ne_zero (by norm_num [c₂]) hχ_ne⟩
  · exact ⟨smul_ne_zero (by norm_num [c₁]) hχ_ne, smul_ne_zero (by norm_num [c₂]) hχ_ne⟩

private lemma negOne_indicator_Ioc_two_tight_witness :
    let ψ₀ : Lp ℂ 2 (volume : Measure ℝ) :=
      memLp_indicator_Ioc_zero_one.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
    ψ₀ ≠ 0 ∧ |Real.pi * (-1)| < 2 * Real.pi ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (whFamily 1 1 0 (fun _ ↦ -1) (fun _ ↦ Real.pi) (fun _ ↦ ψ₀)) 2 2 := by
  intro ψ₀
  have hf₂ : InnerProductSpace.IsHilbertFrame ℂ
      (whFamily 1 1 0 (fun _ ↦ -1) (fun _ ↦ Real.pi) (fun _ ↦ ψ₀)) 2 2 :=
    isHilbertFrame_whFamily_one_indicator_Ioc_two_tight (-1) (by norm_num)
      memLp_indicator_Ioc_zero_one
  refine ⟨ne_zero_of_isHilbertFrame_whFamily_one hf₂, ?_, hf₂⟩
  rw [mul_neg_one, abs_neg, abs_of_pos Real.pi_pos]
  linarith [Real.pi_pos]

/-- **Joint intended-domain witness for `theorem_operator`**: applies `Θ₁ = (1 / 8) • 1` and
`Θ₂ = 1` on `L²(ℝ, ℂ)` to the non-tight `(2, 8)` frame (`q₁ = 1, p₁ = π`) and the `(2, 2)` frame
(`q₂ = -1, p₂ = π`), checking `P = 1 ≠ 0`, `|p * q| < 2π`, nonzero windows, adjoint lower bounds
`m₁ = 1 / 8` and `m₂ = 1`, and `1 < 65 / 32`. -/
theorem witness_operator :
    ∃ (q₁ p₁ q₂ p₂ : Fin 1 → ℝ) (φ ψ : Fin 1 → Lp ℂ 2 (volume : Measure ℝ))
      (A₁ B₁ A₂ B₂ m₁ m₂ : ℝ)
      (Θ₁ Θ₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)),
      (∀ l, φ l ≠ 0 ∧ ψ l ≠ 0) ∧
      (∀ l, |p₁ l * q₁ l| < 2 * Real.pi ∧ |p₂ l * q₂ l| < 2 * Real.pi) ∧
      InnerProductSpace.IsHilbertFrame ℂ (whFamily 1 1 0 q₁ p₁ φ) A₁ B₁ ∧
      InnerProductSpace.IsHilbertFrame ℂ (whFamily 1 1 0 q₂ p₂ ψ) A₂ B₂ ∧
      0 ≤ m₁ ∧ 0 ≤ m₂ ∧
      (∀ f : Lp ℂ 2 (volume : Measure ℝ), m₁ * ‖f‖ ≤ ‖Θ₁.adjoint f‖) ∧
      (∀ f : Lp ℂ 2 (volume : Measure ℝ), m₂ * ‖f‖ ≤ ‖Θ₂.adjoint f‖) ∧
      2 * Real.sqrt (B₁ * B₂) * ‖Θ₁‖ * ‖Θ₂‖ < A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2 ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (fun idx ↦ Θ₁ (whFamily 1 1 0 q₁ p₁ φ idx) + Θ₂ (whFamily 1 1 0 q₂ p₂ ψ idx))
        (A₁ * m₁ ^ 2 + A₂ * m₂ ^ 2 - 2 * Real.sqrt (B₁ * B₂) * ‖Θ₁‖ * ‖Θ₂‖)
        ((Real.sqrt B₁ * ‖Θ₁‖ + Real.sqrt B₂ * ‖Θ₂‖) ^ 2) := by
  obtain ⟨hφ₀_ne, hlat₁, hf₁⟩ := isHilbertFrame_whFamily_stepIoc 1 abs_one memLp_stepIocFun
  let φ₀ : Lp ℂ 2 (volume : Measure ℝ) := memLp_stepIocFun.toLp stepIocFun
  obtain ⟨hψ₀_ne, hlat₂, hf₂⟩ := negOne_indicator_Ioc_two_tight_witness
  let ψ₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    memLp_indicator_Ioc_zero_one.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
  let Θ₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    ((1 / 8 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _
  let Θ₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    ContinuousLinearMap.id ℂ _
  have : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := nontrivial_lp_two_real
  have hΘ₁_norm : ‖Θ₁‖ = (1 / 8 : ℝ) := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real]; norm_num
  have hΘ₂_norm : ‖Θ₂‖ = 1 := ContinuousLinearMap.norm_id
  have hm₁ : ∀ f : Lp ℂ 2 (volume : Measure ℝ), (1 / 8 : ℝ) * ‖f‖ ≤ ‖Θ₁.adjoint f‖ := by
    intro f
    have hadj : Θ₁.adjoint = Θ₁ := ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp only [Θ₁, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]
    rw [hadj]
    simp only [Θ₁, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Complex.norm_real]
    norm_num
  have hm₂ : ∀ f : Lp ℂ 2 (volume : Measure ℝ), (1 : ℝ) * ‖f‖ ≤ ‖Θ₂.adjoint f‖ := by
    intro f; rw [ContinuousLinearMap.adjoint_id, one_mul]; exact le_rfl
  have hcond : 2 * Real.sqrt (8 * 2) * ‖Θ₁‖ * ‖Θ₂‖ < 2 * (1 / 8 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 := by
    rw [hΘ₁_norm, hΘ₂_norm, show (8 : ℝ) * 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨fun _ ↦ 1, fun _ ↦ Real.pi, fun _ ↦ -1, fun _ ↦ Real.pi,
    fun _ ↦ φ₀, fun _ ↦ ψ₀, 2, 8, 2, 2, 1 / 8, 1, Θ₁, Θ₂,
    fun _ ↦ ⟨hφ₀_ne, hψ₀_ne⟩, fun _ ↦ ⟨hlat₁, hlat₂⟩, hf₁, hf₂,
    by norm_num, by norm_num, hm₁, hm₂, hcond,
    theorem_operator hf₁ hf₂ Θ₁ Θ₂ (by norm_num) (by norm_num) hm₁ hm₂ hcond⟩

/-- **Joint intended-domain witness for `theorem_bddseq`**: applies oscillating bounded sequences
`α idx = (-1) ^ (idx.2.1 * idx.2.2) / 2` and `β idx = 3 * (-1) ^ idx.2.2` to the non-tight `(2, 8)`
frame (`q₁ = 1, p₁ = π`) and the `(2, 2)` frame (`q₂ = -1, p₂ = π`), verifying `P = 1 ≠ 0`,
`|p * q| < 2π`, nonzero windows, and `12 < 37 / 2`. -/
theorem witness_bddseq :
    ∃ (q₁ p₁ q₂ p₂ : Fin 1 → ℝ) (φ ψ : Fin 1 → Lp ℂ 2 (volume : Measure ℝ))
      (A₁ B₁ A₂ B₂ : ℝ) (α β : Fin 1 × ℤ × ℤ → ℂ),
      (∀ l, φ l ≠ 0 ∧ ψ l ≠ 0) ∧
      (∀ l, |p₁ l * q₁ l| < 2 * Real.pi ∧ |p₂ l * q₂ l| < 2 * Real.pi) ∧
      InnerProductSpace.IsHilbertFrame ℂ (whFamily 1 1 0 q₁ p₁ φ) A₁ B₁ ∧
      InnerProductSpace.IsHilbertFrame ℂ (whFamily 1 1 0 q₂ p₂ ψ) A₂ B₂ ∧
      BddAbove (Set.range fun idx ↦ ‖α idx‖) ∧
      BddAbove (Set.range fun idx ↦ ‖β idx‖) ∧
      (2 * sSup (Set.range fun idx ↦ ‖α idx‖) *
          sSup (Set.range fun idx ↦ ‖β idx‖) * Real.sqrt (B₁ * B₂) <
        sInf (Set.range fun idx ↦ ‖α idx‖) ^ 2 * A₁ +
          sInf (Set.range fun idx ↦ ‖β idx‖) ^ 2 * A₂) ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (fun idx ↦ α idx • whFamily 1 1 0 q₁ p₁ φ idx +
          β idx • whFamily 1 1 0 q₂ p₂ ψ idx)
        (sInf (Set.range fun idx ↦ ‖α idx‖) ^ 2 * A₁ +
          sInf (Set.range fun idx ↦ ‖β idx‖) ^ 2 * A₂ -
          2 * sSup (Set.range fun idx ↦ ‖α idx‖) *
            sSup (Set.range fun idx ↦ ‖β idx‖) * Real.sqrt (B₁ * B₂))
        ((sSup (Set.range fun idx ↦ ‖α idx‖) * Real.sqrt B₁ +
          sSup (Set.range fun idx ↦ ‖β idx‖) * Real.sqrt B₂) ^ 2) := by
  obtain ⟨hφ₀_ne, hlat₁, hf₁⟩ := isHilbertFrame_whFamily_stepIoc 1 abs_one memLp_stepIocFun
  let φ₀ : Lp ℂ 2 (volume : Measure ℝ) := memLp_stepIocFun.toLp stepIocFun
  obtain ⟨hψ₀_ne, hlat₂, hf₂⟩ := negOne_indicator_Ioc_two_tight_witness
  let ψ₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    memLp_indicator_Ioc_zero_one.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
  let α : Fin 1 × ℤ × ℤ → ℂ := fun idx ↦ ((-1 : ℂ) ^ (idx.2.1 * idx.2.2)) / 2
  let β : Fin 1 × ℤ × ℤ → ℂ := fun idx ↦ (3 : ℂ) * (-1 : ℂ) ^ idx.2.2
  have hα_pt : ∀ idx : Fin 1 × ℤ × ℤ, ‖α idx‖ = (1 / 2 : ℝ) := fun idx ↦ by
    simp only [α, norm_div, norm_zpow, norm_neg, norm_one, one_zpow, RCLike.norm_ofNat]
  have hβ_pt : ∀ idx : Fin 1 × ℤ × ℤ, ‖β idx‖ = 3 := fun idx ↦ by
    simp only [β, norm_mul, RCLike.norm_ofNat, norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
  have hα_range : (Set.range fun idx ↦ ‖α idx‖) = {(1 / 2 : ℝ)} := by ext r; simp [hα_pt]
  have hβ_range : (Set.range fun idx ↦ ‖β idx‖) = {(3 : ℝ)} := by ext r; simp [hβ_pt]
  have hα_bdd : BddAbove (Set.range fun idx ↦ ‖α idx‖) := by
    rw [hα_range]; exact bddAbove_singleton
  have hβ_bdd : BddAbove (Set.range fun idx ↦ ‖β idx‖) := by
    rw [hβ_range]; exact bddAbove_singleton
  have hcond : 2 * sSup (Set.range fun idx ↦ ‖α idx‖) *
      sSup (Set.range fun idx ↦ ‖β idx‖) * Real.sqrt (8 * 2) <
      sInf (Set.range fun idx ↦ ‖α idx‖) ^ 2 * 2 +
        sInf (Set.range fun idx ↦ ‖β idx‖) ^ 2 * 2 := by
    rw [hα_range, hβ_range, csSup_singleton, csInf_singleton,
      show (8 : ℝ) * 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨fun _ ↦ 1, fun _ ↦ Real.pi, fun _ ↦ -1, fun _ ↦ Real.pi,
    fun _ ↦ φ₀, fun _ ↦ ψ₀, 2, 8, 2, 2, α, β,
    fun _ ↦ ⟨hφ₀_ne, hψ₀_ne⟩, fun _ ↦ ⟨hlat₁, hlat₂⟩, hf₁, hf₂,
    hα_bdd, hβ_bdd, hcond, theorem_bddseq hf₁ hf₂ α β hα_bdd hβ_bdd hcond⟩

end CounterexampleAndWitnesses

end WeylHeisenberg

end Papers.arxiv_2306_09493
