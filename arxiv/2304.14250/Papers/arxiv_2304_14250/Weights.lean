module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. H. Saker, A. I. Saied, R. P. Agarwal,
   "Discrete Rubio de Francia extrapolation theorem via factorization of weights and iterated
   algorithms", arXiv:2304.14250 (v1), https://arxiv.org/abs/2304.14250. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2304_14250.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Discrete Prefix Muckenhoupt Weight Classes `IsPrefixA1`, `IsPrefixAp`, `IsPrefixAInfty`

This file defines the discrete prefix Muckenhoupt weight classes $\mathcal{A}_1$,
$\mathcal{A}_p$ ($1 \le p < \infty$), and $\mathcal{A}_\infty$ on `ℕ+` together with their
extended and real-valued characteristic constants under standard Lean axioms:

1. **Characteristics and norms**: `prefixA1Char`, `prefixA1Norm`, `IsPrefixA1`;
   `prefixApTerm`, `prefixApChar`, `prefixApNorm`, `IsPrefixAp`;
   `prefixAInftyTerm`, `prefixAInftyChar`, `prefixAInftyNorm`, `IsPrefixAInfty`.
2. **Characterization and normalization API**: `prefixA1Char_le_iff`, `prefixA1Char_le_iff_avg`,
   `isPrefixA1_iff_exists_bound`, `prefixApChar_le_iff`, `prefixAInftyChar_le_iff`, and the
   consistency identities at $p = 1$.
3. **Sharp lower bounds and constant-weight benchmarks**: proofs that $[w]_{\mathcal{A}_1} \ge 1$,
   $[w]_{\mathcal{A}_p} \ge 1$, and $[w]_{\mathcal{A}_\infty} \ge 1$ for every positive weight
   (via Hölder's and Jensen's inequalities), exact evaluation `= 1` on positive constant weights,
   and pointwise finiteness of `prefixMaximalENorm f` for every $f \in \ell_p(w)$ with
   $w \in \mathcal{A}_p$.

## Main declarations

- `Papers.«arxiv-2304.14250».prefixA1Char`, `Papers.«arxiv-2304.14250».prefixA1Norm`,
  `Papers.«arxiv-2304.14250».IsPrefixA1`
- `Papers.«arxiv-2304.14250».prefixApTerm`, `Papers.«arxiv-2304.14250».prefixApChar`,
  `Papers.«arxiv-2304.14250».prefixApNorm`, `Papers.«arxiv-2304.14250».IsPrefixAp`
- `Papers.«arxiv-2304.14250».prefixAInftyTerm`, `Papers.«arxiv-2304.14250».prefixAInftyChar`,
  `Papers.«arxiv-2304.14250».prefixAInftyNorm`, `Papers.«arxiv-2304.14250».IsPrefixAInfty`
- `Papers.«arxiv-2304.14250».IsPrefixAp.prefixMaximalENorm_lt_top`

## Source correspondence

- Section 1 (`main.tex`, lines 446–460): definitions of the
  discrete prefix Muckenhoupt classes $\mathcal{A}_p$, $\mathcal{A}_1$, and $\mathcal{A}_\infty$
  and their characteristic constants $[w]_{\mathcal{A}_p}$, $[w]_{\mathcal{A}_1}$, and
  $[w]_{\mathcal{A}_\infty}$.

## Formalization notes

- In Section 1 (`main.tex`, lines 446–458), the display for $[w]_{\mathcal{A}_p}$ writes
  $w(n)$ inside $\sum_{k=1}^n$ and the prose writes $C > 1$ for $\mathcal{A}_1$, $\mathcal{A}_p$,
  and $\mathcal{A}_\infty$ bounds (which would exclude constant weights having norm $1$);
  throughout Sections 2–3 (`main.tex`, lines 831–1025) the paper uses the standard prefix
  averages with $[w]_{\mathcal{A}_p} \ge 1$, which we adopt directly, requiring
  `IsPositiveWeight w` so negative powers $w^{-1/(p-1)}$ and $\log(1/w)$ are well-defined at
  every coordinate.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2304_14250

/-! ### Discrete Muckenhoupt classes `IsPrefixA1`, `IsPrefixAp`, `IsPrefixAInfty` -/

/-- Extended discrete $\mathcal{A}_1$ characteristic $\sup_{k \ge 1} \mathcal{M}w(k) / w(k)$. -/
noncomputable def prefixA1Char (w : ℕ+ → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ+, prefixMaximalENorm w k / ENNReal.ofReal (w k)

/-- Real-valued discrete $\mathcal{A}_1$ norm `[w]_{A_1} = (prefixA1Char w).toReal`. -/
noncomputable def prefixA1Norm (w : ℕ+ → ℝ) : ℝ := (prefixA1Char w).toReal

/-- Membership in the discrete prefix Muckenhoupt class $\mathcal{A}_1$ on `ℕ+`. -/
def IsPrefixA1 (w : ℕ+ → ℝ) : Prop := IsPositiveWeight w ∧ prefixA1Char w < ⊤

/-- The $n$-th prefix pairing term of the discrete $\mathcal{A}_p$ characteristic in `ℝ≥0∞`. -/
noncomputable def prefixApTerm (p : ℝ) (w : ℕ+ → ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal (((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
    (((∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ)) ^ (p - 1)))

/-- Extended discrete $\mathcal{A}_p$ characteristic, agreeing with `prefixA1Char` at $p = 1$. -/
noncomputable def prefixApChar (p : ℝ) (w : ℕ+ → ℝ) : ℝ≥0∞ :=
  if p = 1 then prefixA1Char w else ⨆ n : ℕ+, prefixApTerm p w n

/-- Real-valued discrete $\mathcal{A}_p$ norm `[w]_{A_p} = (prefixApChar p w).toReal`. -/
noncomputable def prefixApNorm (p : ℝ) (w : ℕ+ → ℝ) : ℝ := (prefixApChar p w).toReal

/-- Membership in the discrete prefix Muckenhoupt class $\mathcal{A}_p$ ($1 \le p < \infty$). -/
def IsPrefixAp (p : ℝ) (w : ℕ+ → ℝ) : Prop := IsPositiveWeight w ∧ 1 ≤ p ∧ prefixApChar p w < ⊤

/-- The $n$-th prefix term of the discrete $\mathcal{A}_\infty$ characteristic in `ℝ≥0∞`. -/
noncomputable def prefixAInftyTerm (w : ℕ+ → ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal (((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
    Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / w k)) / (n : ℝ)))

/-- Extended discrete $\mathcal{A}_\infty$ characteristic $\sup_{n \ge 1}$ of `prefixAInftyTerm`. -/
noncomputable def prefixAInftyChar (w : ℕ+ → ℝ) : ℝ≥0∞ := ⨆ n : ℕ+, prefixAInftyTerm w n

/-- Real-valued discrete $\mathcal{A}_\infty$ norm `[w]_{A_∞} = (prefixAInftyChar w).toReal`. -/
noncomputable def prefixAInftyNorm (w : ℕ+ → ℝ) : ℝ := (prefixAInftyChar w).toReal

/-- Membership in the discrete prefix Muckenhoupt class $\mathcal{A}_\infty$ on `ℕ+`. -/
def IsPrefixAInfty (w : ℕ+ → ℝ) : Prop := IsPositiveWeight w ∧ prefixAInftyChar w < ⊤

/-- Definitional unfolding of `prefixA1Char`. -/
theorem prefixA1Char_def (w : ℕ+ → ℝ) :
    prefixA1Char w = ⨆ k : ℕ+, prefixMaximalENorm w k / ENNReal.ofReal (w k) := rfl

/-- Definitional unfolding of `prefixA1Norm`. -/
theorem prefixA1Norm_def (w : ℕ+ → ℝ) : prefixA1Norm w = (prefixA1Char w).toReal := rfl

/-- Definitional unfolding of `IsPrefixA1`. -/
theorem isPrefixA1_def (w : ℕ+ → ℝ) : IsPrefixA1 w ↔ IsPositiveWeight w ∧ prefixA1Char w < ⊤ :=
  Iff.rfl

/-- Characterization of `IsPrefixA1`. -/
@[grind =]
theorem isPrefixA1_iff {w : ℕ+ → ℝ} : IsPrefixA1 w ↔ IsPositiveWeight w ∧ prefixA1Char w < ⊤ :=
  Iff.rfl

/-- Every `IsPrefixA1` weight is strictly positive. -/
theorem IsPrefixA1.isPositiveWeight {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) : IsPositiveWeight w := hw.1

/-- Finiteness of `prefixA1Char` for `IsPrefixA1` weights. -/
theorem IsPrefixA1.char_lt_top {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) : prefixA1Char w < ⊤ := hw.2

/-- Coercion of `prefixA1Norm` back to `ℝ≥0∞` for `IsPrefixA1` weights. -/
theorem IsPrefixA1.ofReal_norm {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) :
    ENNReal.ofReal (prefixA1Norm w) = prefixA1Char w := ENNReal.ofReal_toReal hw.2.ne

/-- Definitional unfolding of `prefixApTerm`. -/
theorem prefixApTerm_def (p : ℝ) (w : ℕ+ → ℝ) (n : ℕ+) :
    prefixApTerm p w n =
      ENNReal.ofReal (((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
        (((∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ)) ^ (p - 1))) := rfl

/-- Definitional unfolding of `prefixApChar`. -/
theorem prefixApChar_def (p : ℝ) (w : ℕ+ → ℝ) :
    prefixApChar p w = if p = 1 then prefixA1Char w else ⨆ n : ℕ+, prefixApTerm p w n := rfl

/-- Definitional unfolding of `prefixApNorm`. -/
theorem prefixApNorm_def (p : ℝ) (w : ℕ+ → ℝ) : prefixApNorm p w = (prefixApChar p w).toReal := rfl

/-- Definitional unfolding of `IsPrefixAp`. -/
theorem isPrefixAp_def (p : ℝ) (w : ℕ+ → ℝ) :
    IsPrefixAp p w ↔ IsPositiveWeight w ∧ 1 ≤ p ∧ prefixApChar p w < ⊤ := Iff.rfl

/-- Characterization of `IsPrefixAp`. -/
@[grind =]
theorem isPrefixAp_iff {p : ℝ} {w : ℕ+ → ℝ} :
    IsPrefixAp p w ↔ IsPositiveWeight w ∧ 1 ≤ p ∧ prefixApChar p w < ⊤ := Iff.rfl

/-- Every `IsPrefixAp` weight is strictly positive. -/
theorem IsPrefixAp.isPositiveWeight {p : ℝ} {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    IsPositiveWeight w := hw.1

/-- Exponent bound `1 ≤ p` for `IsPrefixAp p w`. -/
theorem IsPrefixAp.one_le {p : ℝ} {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) : 1 ≤ p := hw.2.1

/-- Finiteness of `prefixApChar` for `IsPrefixAp` weights. -/
theorem IsPrefixAp.char_lt_top {p : ℝ} {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    prefixApChar p w < ⊤ := hw.2.2

/-- Coercion of `prefixApNorm` back to `ℝ≥0∞` for `IsPrefixAp` weights. -/
theorem IsPrefixAp.ofReal_norm {p : ℝ} {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    ENNReal.ofReal (prefixApNorm p w) = prefixApChar p w := ENNReal.ofReal_toReal hw.2.2.ne

/-- At $p = 1$, `prefixApChar 1 w` coincides with `prefixA1Char w`. -/
@[simp, grind =]
theorem prefixApChar_one (w : ℕ+ → ℝ) : prefixApChar 1 w = prefixA1Char w := by simp [prefixApChar]

/-- At $p = 1$, `prefixApNorm 1 w` coincides with `prefixA1Norm w`. -/
@[simp, grind =]
theorem prefixApNorm_one (w : ℕ+ → ℝ) : prefixApNorm 1 w = prefixA1Norm w := by
  rw [prefixApNorm, prefixApChar_one, prefixA1Norm]

/-- At $p = 1$, `IsPrefixAp 1 w` coincides with `IsPrefixA1 w`. -/
@[simp, grind =]
theorem isPrefixAp_one_iff {w : ℕ+ → ℝ} : IsPrefixAp 1 w ↔ IsPrefixA1 w := by
  simp [IsPrefixAp, IsPrefixA1]

/-- For $1 < p$, `prefixApChar p w` is the supremum of `prefixApTerm p w n`. -/
theorem prefixApChar_of_one_lt {p : ℝ} (hp : 1 < p) (w : ℕ+ → ℝ) :
    prefixApChar p w = ⨆ n : ℕ+, prefixApTerm p w n := by
  unfold prefixApChar; split_ifs with h <;> [linarith; rfl]

/-- Definitional unfolding of `prefixAInftyTerm`. -/
theorem prefixAInftyTerm_def (w : ℕ+ → ℝ) (n : ℕ+) :
    prefixAInftyTerm w n =
      ENNReal.ofReal (((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
        Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / w k)) / (n : ℝ))) := rfl

/-- Definitional unfolding of `prefixAInftyChar`. -/
theorem prefixAInftyChar_def (w : ℕ+ → ℝ) :
    prefixAInftyChar w = ⨆ n : ℕ+, prefixAInftyTerm w n := rfl

/-- Definitional unfolding of `prefixAInftyNorm`. -/
theorem prefixAInftyNorm_def (w : ℕ+ → ℝ) : prefixAInftyNorm w = (prefixAInftyChar w).toReal := rfl

/-- Definitional unfolding of `IsPrefixAInfty`. -/
theorem isPrefixAInfty_def (w : ℕ+ → ℝ) :
    IsPrefixAInfty w ↔ IsPositiveWeight w ∧ prefixAInftyChar w < ⊤ := Iff.rfl

/-- Characterization of `IsPrefixAInfty`. -/
@[grind =]
theorem isPrefixAInfty_iff {w : ℕ+ → ℝ} :
    IsPrefixAInfty w ↔ IsPositiveWeight w ∧ prefixAInftyChar w < ⊤ := Iff.rfl

/-- Every `IsPrefixAInfty` weight is strictly positive. -/
theorem IsPrefixAInfty.isPositiveWeight {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) :
    IsPositiveWeight w := hw.1

/-- Finiteness of `prefixAInftyChar` for `IsPrefixAInfty` weights. -/
theorem IsPrefixAInfty.char_lt_top {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) :
    prefixAInftyChar w < ⊤ := hw.2

/-- Coercion of `prefixAInftyNorm` back to `ℝ≥0∞` for `IsPrefixAInfty` weights. -/
theorem IsPrefixAInfty.ofReal_norm {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) :
    ENNReal.ofReal (prefixAInftyNorm w) = prefixAInftyChar w := ENNReal.ofReal_toReal hw.2.ne

/-- Upper-bound characterization of `prefixA1Char w ≤ C` via `prefixMaximalENorm`. -/
theorem prefixA1Char_le_iff {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) {C : ℝ≥0∞} :
    prefixA1Char w ≤ C ↔ ∀ k : ℕ+, prefixMaximalENorm w k ≤ C * ENNReal.ofReal (w k) := by
  rw [prefixA1Char, iSup_le_iff]
  exact forall_congr' fun k ↦
    ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hw k)).ne' ENNReal.ofReal_ne_top

/-- Upper-bound characterization of `prefixA1Char w ≤ C` directly via prefix averages. -/
theorem prefixA1Char_le_iff_avg {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) {C : ℝ≥0∞} :
    prefixA1Char w ≤ C ↔
      ∀ n k : ℕ+, k ≤ n →
        ENNReal.ofReal (((∑ j ∈ prefixInterval n, w j) / (n : ℝ)) / w k) ≤ C := by
  rw [prefixA1Char_le_iff hw]
  have hconv : ∀ n k : ℕ+,
      ENNReal.ofReal (((∑ j ∈ prefixInterval n, w j) / (n : ℝ)) / w k) =
        ENNReal.ofReal ((∑ j ∈ prefixInterval n, |w j|) / (n : ℝ)) / ENNReal.ofReal (w k) :=
      fun n k ↦ by
    have habs : ∑ j ∈ prefixInterval n, w j = ∑ j ∈ prefixInterval n, |w j| :=
      Finset.sum_congr rfl fun j _ ↦ (abs_of_pos (hw j)).symm
    rw [ENNReal.ofReal_div_of_pos (hw k), habs]
  refine ⟨fun h n k hkn ↦ ?_, fun h k ↦ iSup₂_le fun n hkn ↦ ?_⟩
  · rw [hconv n k, ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hw k)).ne' ENNReal.ofReal_ne_top]
    exact (ofReal_avg_le_prefixMaximalENorm w hkn).trans (h k)
  · rw [← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hw k)).ne' ENNReal.ofReal_ne_top,
      ← hconv n k]
    exact h n k hkn

/-- Pointwise finiteness of `prefixMaximalENorm w` when `IsPrefixA1 w`. -/
theorem IsPrefixA1.prefixMaximalENorm_lt_top {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) (k : ℕ+) :
    prefixMaximalENorm w k < ⊤ :=
  lt_of_le_of_lt ((prefixA1Char_le_iff hw.1).mp le_rfl k)
    (ENNReal.mul_lt_top hw.2 ENNReal.ofReal_lt_top)

/-- Pointwise bound $\mathcal{M}w(k) \le [w]_{\mathcal{A}_1} w(k)$ for `IsPrefixA1 w`. -/
theorem IsPrefixA1.prefixMaximal_le_norm_mul {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) (k : ℕ+) :
    prefixMaximal w k ≤ prefixA1Norm w * w k := by
  have hfin : prefixA1Char w * ENNReal.ofReal (w k) < ⊤ :=
    ENNReal.mul_lt_top hw.2 ENNReal.ofReal_lt_top
  have htr := ENNReal.toReal_mono hfin.ne ((prefixA1Char_le_iff hw.1).mp le_rfl k)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw.1.nonneg k), ← prefixA1Norm,
    ← prefixMaximal_def] at htr

/-- Prefix average bound $\frac{1}{n}\sum_{j=1}^n w(j) \le [w]_{\mathcal{A}_1} w(k)$ for $k \le n$
when `IsPrefixA1 w`. -/
theorem IsPrefixA1.avg_le_norm_mul {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) {k n : ℕ+} (hkn : k ≤ n) :
    (∑ j ∈ prefixInterval n, w j) / (n : ℝ) ≤ prefixA1Norm w * w k := by
  have habs : ∑ j ∈ prefixInterval n, w j = ∑ j ∈ prefixInterval n, |w j| :=
    Finset.sum_congr rfl fun j _ ↦ (abs_of_pos (hw.1 j)).symm
  rw [habs]
  exact (avg_le_prefixMaximal (hw.prefixMaximalENorm_lt_top k) hkn).trans
    (hw.prefixMaximal_le_norm_mul k)

/-- Criterion for `IsPrefixA1 w` and `prefixA1Norm w ≤ C` from an `ℝ≥0∞` pointwise maximal bound. -/
theorem prefixA1Norm_le_of_forall_le {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℕ+, prefixMaximalENorm w k ≤ ENNReal.ofReal C * ENNReal.ofReal (w k)) :
    IsPrefixA1 w ∧ prefixA1Norm w ≤ C := by
  have hchar : prefixA1Char w ≤ ENNReal.ofReal C := (prefixA1Char_le_iff hw).mpr h
  refine ⟨⟨hw, lt_of_le_of_lt hchar ENNReal.ofReal_lt_top⟩, ?_⟩
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchar
  rwa [ENNReal.toReal_ofReal hC, ← prefixA1Norm] at htr

/-- Lower bound `1 ≤ prefixA1Char w` for every positive weight `w`. -/
theorem one_le_prefixA1Char {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) : 1 ≤ prefixA1Char w := by
  have hw1_pos : 0 < ENNReal.ofReal (w 1) := ENNReal.ofReal_pos.mpr (hw 1)
  have h1 : ENNReal.ofReal (w 1) ≤ prefixMaximalENorm w 1 := by
    simpa [abs_of_pos (hw 1)] using ofReal_avg_le_prefixMaximalENorm w (le_refl (1 : ℕ+))
  have hdiv : 1 ≤ prefixMaximalENorm w 1 / ENNReal.ofReal (w 1) := by
    rwa [ENNReal.le_div_iff_mul_le (Or.inl hw1_pos.ne') (Or.inl ENNReal.ofReal_ne_top), one_mul]
  exact hdiv.trans (le_iSup (fun k : ℕ+ ↦ prefixMaximalENorm w k / ENNReal.ofReal (w k)) 1)

/-- Lower bound `1 ≤ prefixA1Norm w` for every `IsPrefixA1` weight `w`. -/
theorem IsPrefixA1.one_le_norm {w : ℕ+ → ℝ} (hw : IsPrefixA1 w) : 1 ≤ prefixA1Norm w := by
  simpa [prefixA1Norm] using ENNReal.toReal_mono hw.2.ne (one_le_prefixA1Char hw.1)

/-- Equivalence between `IsPrefixA1 w` and `C > 0` with `prefixMaximal w k ≤ C * w k`. -/
theorem isPrefixA1_iff_exists_bound {w : ℕ+ → ℝ} :
    IsPrefixA1 w ↔
      IsPositiveWeight w ∧
        ∃ C > 0, ∀ k : ℕ+, prefixMaximalENorm w k < ⊤ ∧ prefixMaximal w k ≤ C * w k := by
  refine ⟨fun hw ↦ ⟨hw.1, prefixA1Norm w, lt_of_lt_of_le zero_lt_one hw.one_le_norm, fun k ↦
    ⟨hw.prefixMaximalENorm_lt_top k, hw.prefixMaximal_le_norm_mul k⟩⟩, ?_⟩
  rintro ⟨hw, C, hC, hbound⟩
  refine (prefixA1Norm_le_of_forall_le hw hC.le fun k ↦ ?_).1
  rw [← ofReal_prefixMaximal (hbound k).1, ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal (hbound k).2

/-- Upper-bound characterization of `prefixApChar p w ≤ C` for $1 < p$. -/
theorem prefixApChar_le_iff {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} {C : ℝ≥0∞} :
    prefixApChar p w ≤ C ↔ ∀ n : ℕ+, prefixApTerm p w n ≤ C := by
  rw [prefixApChar_of_one_lt hp, iSup_le_iff]

/-- Prefix pairing bound for `IsPrefixAp p w` when $1 < p$. -/
theorem IsPrefixAp.pairing_le_norm {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (n : ℕ+) :
    ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
      (((∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ)) ^ (p - 1)) ≤
        prefixApNorm p w := by
  have hterm_le : prefixApTerm p w n ≤ prefixApChar p w := by
    rw [prefixApChar_of_one_lt hp]; exact le_iSup (prefixApTerm p w) n
  have hnn : 0 ≤ ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
      (((∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ)) ^ (p - 1)) :=
    mul_nonneg (div_nonneg (hw.1.sum_prefixInterval_nonneg n) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (div_nonneg ((hw.1.rpow _).sum_prefixInterval_nonneg n)
        (Nat.cast_nonneg _)) _)
  have htr := ENNReal.toReal_mono hw.2.2.ne hterm_le
  rwa [prefixApTerm, ENNReal.toReal_ofReal hnn, ← prefixApNorm] at htr

/-- Criterion for `IsPrefixAp p w` and `prefixApNorm p w ≤ C` when $1 < p$. -/
theorem prefixApNorm_le_of_forall_le {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ+, ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
      (((∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ)) ^ (p - 1)) ≤ C) :
    IsPrefixAp p w ∧ prefixApNorm p w ≤ C := by
  have hchar : prefixApChar p w ≤ ENNReal.ofReal C :=
    (prefixApChar_le_iff hp).mpr fun n ↦ ENNReal.ofReal_le_ofReal (h n)
  refine ⟨⟨hw, hp.le, lt_of_le_of_lt hchar ENNReal.ofReal_lt_top⟩, ?_⟩
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchar
  rwa [ENNReal.toReal_ofReal hC, ← prefixApNorm] at htr

/-- Upper-bound characterization of `prefixAInftyChar w ≤ C`. -/
theorem prefixAInftyChar_le_iff {w : ℕ+ → ℝ} {C : ℝ≥0∞} :
    prefixAInftyChar w ≤ C ↔ ∀ n : ℕ+, prefixAInftyTerm w n ≤ C := iSup_le_iff

/-- Prefix bound for `IsPrefixAInfty w`. -/
theorem IsPrefixAInfty.term_le_norm {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) (n : ℕ+) :
    ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
      Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / w k)) / (n : ℝ)) ≤
        prefixAInftyNorm w := by
  have hnn : 0 ≤ ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
      Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / w k)) / (n : ℝ)) :=
    mul_nonneg (div_nonneg (hw.1.sum_prefixInterval_nonneg n) (Nat.cast_nonneg _))
      (Real.exp_pos _).le
  have htr := ENNReal.toReal_mono hw.2.ne (le_iSup (prefixAInftyTerm w) n)
  rwa [prefixAInftyTerm, ENNReal.toReal_ofReal hnn, ← prefixAInftyNorm] at htr

/-- Criterion for `IsPrefixAInfty w` and `prefixAInftyNorm w ≤ C`. -/
theorem prefixAInftyNorm_le_of_forall_le {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ n : ℕ+, ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
      Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / w k)) / (n : ℝ)) ≤ C) :
    IsPrefixAInfty w ∧ prefixAInftyNorm w ≤ C := by
  have hchar : prefixAInftyChar w ≤ ENNReal.ofReal C :=
    prefixAInftyChar_le_iff.mpr fun n ↦ ENNReal.ofReal_le_ofReal (h n)
  refine ⟨⟨hw, lt_of_le_of_lt hchar ENNReal.ofReal_lt_top⟩, ?_⟩
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchar
  rwa [ENNReal.toReal_ofReal hC, ← prefixAInftyNorm] at htr

/-- Lower bound `1 ≤ prefixApTerm p w n` for $1 < p$ and positive weight `w` via Hölder. -/
theorem one_le_prefixApTerm {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (n : ℕ+) : 1 ≤ prefixApTerm p w n := by
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hhold := unweighted_holder_finset (prefixInterval n) hpq
    (f := fun k ↦ (w k) ^ (1 / p)) (g := fun k ↦ (w k) ^ (-(1 / p)))
    (fun k _ ↦ Real.rpow_nonneg (hw.nonneg k) _)
    (fun k _ ↦ Real.rpow_nonneg (hw.nonneg k) _)
  have hlhs : ∑ k ∈ prefixInterval n, (w k) ^ (1 / p) * (w k) ^ (-(1 / p)) = (n : ℝ) := by
    have h1 : ∀ k ∈ prefixInterval n, (w k) ^ (1 / p) * (w k) ^ (-(1 / p)) = 1 := fun k _ ↦ by
      rw [← Real.rpow_add (hw k), add_neg_cancel, Real.rpow_zero]
    rw [Finset.sum_congr rfl h1, sum_const_prefixInterval, mul_one]
  have hfp : ∀ k ∈ prefixInterval n, ((w k) ^ (1 / p)) ^ p = w k := fun k _ ↦ by
    rw [← Real.rpow_mul (hw.nonneg k), one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have hgq : ∀ k ∈ prefixInterval n, ((w k) ^ (-(1 / p))) ^ q = (w k) ^ (-(1 / (p - 1))) :=
      fun k _ ↦ by
    rw [← Real.rpow_mul (hw.nonneg k)]
    congr 1; dsimp [q]; field_simp [hpq.ne_zero, hp1_pos.ne']
  rw [hlhs, Finset.sum_congr rfl hfp, Finset.sum_congr rfl hgq] at hhold
  have hrpow := Real.rpow_le_rpow hn_pos.le hhold hpq.pos.le
  have hA_nn : 0 ≤ ∑ k ∈ prefixInterval n, w k := hw.sum_prefixInterval_nonneg n
  have hB_nn : 0 ≤ ∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1))) :=
    (hw.rpow _).sum_prefixInterval_nonneg n
  have hqp : (1 / q) * p = p - 1 := by dsimp [q]; field_simp [hpq.ne_zero, hp1_pos.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
    ← Real.rpow_mul hA_nn, one_div_mul_cancel hpq.ne_zero, Real.rpow_one,
    ← Real.rpow_mul hB_nn, hqp] at hrpow
  have hdiv : 1 ≤ ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
      (((∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ)) ^ (p - 1)) := by
    rw [Real.div_rpow hB_nn hn_pos.le, div_mul_div_comm, ← Real.rpow_one_add' hn_pos.le
      (by linarith), show 1 + (p - 1) = p by ring]
    exact (one_le_div (Real.rpow_pos_of_pos hn_pos p)).mpr hrpow
  simpa [prefixApTerm] using ENNReal.ofReal_le_ofReal hdiv

/-- Lower bound `1 ≤ prefixApChar p w` for $1 \le p$ and positive weight `w`. -/
theorem one_le_prefixApChar {p : ℝ} (hp : 1 ≤ p) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    1 ≤ prefixApChar p w := by
  rcases hp.eq_or_lt with rfl | hp_lt
  · simpa using one_le_prefixA1Char hw
  · rw [prefixApChar_of_one_lt hp_lt]
    exact (one_le_prefixApTerm hp_lt hw 1).trans (le_iSup (prefixApTerm p w) 1)

/-- Lower bound `1 ≤ prefixApNorm p w` for every `IsPrefixAp` weight `w`. -/
theorem IsPrefixAp.one_le_norm {p : ℝ} {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    1 ≤ prefixApNorm p w := by
  simpa [prefixApNorm] using ENNReal.toReal_mono hw.2.2.ne (one_le_prefixApChar hw.2.1 hw.1)

/-- Lower bound `1 ≤ prefixAInftyTerm w n` for positive weight `w` via Jensen on `Real.exp`. -/
theorem one_le_prefixAInftyTerm {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (n : ℕ+) :
    1 ≤ prefixAInftyTerm w n := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hjensen := convexOn_exp.map_sum_le (t := prefixInterval n)
    (w := fun _ ↦ (1 : ℝ) / (n : ℝ)) (p := fun k ↦ Real.log (w k))
    (fun _ _ ↦ by positivity)
    (by rw [sum_const_prefixInterval, mul_one_div_cancel hn_pos.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, one_div_mul_eq_div] at hjensen
  rw [← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_congr rfl fun k _ ↦ Real.exp_log (hw k)] at hjensen
  have hlog_neg : (∑ k ∈ prefixInterval n, Real.log (1 / w k)) / (n : ℝ) =
      -((∑ k ∈ prefixInterval n, Real.log (w k)) / (n : ℝ)) := by
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div, Real.log_inv]
  have hreal : 1 ≤ ((∑ k ∈ prefixInterval n, w k) / (n : ℝ)) *
      Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / w k)) / (n : ℝ)) := by
    rw [hlog_neg, Real.exp_neg]
    exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr (by simpa using hjensen)
  simpa [prefixAInftyTerm] using ENNReal.ofReal_le_ofReal hreal

/-- Lower bound `1 ≤ prefixAInftyChar w` for every positive weight `w`. -/
theorem one_le_prefixAInftyChar {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    1 ≤ prefixAInftyChar w :=
  (one_le_prefixAInftyTerm hw 1).trans (le_iSup (prefixAInftyTerm w) 1)

/-- Lower bound `1 ≤ prefixAInftyNorm w` for every `IsPrefixAInfty` weight `w`. -/
theorem IsPrefixAInfty.one_le_norm {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) :
    1 ≤ prefixAInftyNorm w := by
  simpa [prefixAInftyNorm] using ENNReal.toReal_mono hw.2.ne (one_le_prefixAInftyChar hw.1)

/-- Evaluation of `prefixA1Char` on a positive constant weight `c > 0`. -/
@[simp]
theorem prefixA1Char_const {c : ℝ} (hc : 0 < c) : prefixA1Char (fun _ ↦ c) = 1 := by
  refine le_antisymm ?_ (one_le_prefixA1Char (isPositiveWeight_const hc))
  rw [prefixA1Char_le_iff (isPositiveWeight_const hc)]
  intro k; rw [prefixMaximalENorm_const hc.le, one_mul]

/-- Evaluation of `prefixA1Norm` on a positive constant weight `c > 0`. -/
@[simp]
theorem prefixA1Norm_const {c : ℝ} (hc : 0 < c) : prefixA1Norm (fun _ ↦ c) = 1 := by
  simp [prefixA1Norm, hc]

/-- Every positive constant weight belongs to `IsPrefixA1`. -/
theorem isPrefixA1_const {c : ℝ} (hc : 0 < c) : IsPrefixA1 (fun _ ↦ c) :=
  ⟨isPositiveWeight_const hc, by simp [hc]⟩

/-- Evaluation of `prefixApTerm` on a positive constant weight `c > 0` for $1 < p$. -/
@[simp]
theorem prefixApTerm_const {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 < c) (n : ℕ+) :
    prefixApTerm p (fun _ ↦ c) n = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  rw [prefixApTerm, sum_const_prefixInterval, sum_const_prefixInterval,
    mul_div_cancel_left₀ _ hn, mul_div_cancel_left₀ _ hn, ← Real.rpow_mul hc.le,
    neg_mul, one_div_mul_cancel (sub_ne_zero.mpr hp.ne'), Real.rpow_neg hc.le, Real.rpow_one,
    mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]

/-- Evaluation of `prefixApChar` on a positive constant weight `c > 0` for $1 \le p$. -/
@[simp]
theorem prefixApChar_const {p : ℝ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) :
    prefixApChar p (fun _ ↦ c) = 1 := by
  rcases hp.eq_or_lt with rfl | hp_lt
  · simp [hc]
  · rw [prefixApChar_of_one_lt hp_lt]; simp [hp_lt, hc]

/-- Evaluation of `prefixApNorm` on a positive constant weight `c > 0` for $1 \le p$. -/
@[simp]
theorem prefixApNorm_const {p : ℝ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) :
    prefixApNorm p (fun _ ↦ c) = 1 := by simp [prefixApNorm, hp, hc]

/-- Every positive constant weight belongs to `IsPrefixAp p` for $1 \le p$. -/
theorem isPrefixAp_const {p : ℝ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c) :
    IsPrefixAp p (fun _ ↦ c) := ⟨isPositiveWeight_const hc, hp, by simp [hp, hc]⟩

/-- Evaluation of `prefixAInftyTerm` on a positive constant weight `c > 0`. -/
@[simp]
theorem prefixAInftyTerm_const {c : ℝ} (hc : 0 < c) (n : ℕ+) :
    prefixAInftyTerm (fun _ ↦ c) n = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  rw [prefixAInftyTerm, sum_const_prefixInterval, sum_const_prefixInterval,
    mul_div_cancel_left₀ _ hn, mul_div_cancel_left₀ _ hn, one_div, Real.log_inv,
    Real.exp_neg, Real.exp_log hc, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]

/-- Evaluation of `prefixAInftyChar` on a positive constant weight `c > 0`. -/
@[simp]
theorem prefixAInftyChar_const {c : ℝ} (hc : 0 < c) : prefixAInftyChar (fun _ ↦ c) = 1 := by
  simp [prefixAInftyChar, hc]

/-- Evaluation of `prefixAInftyNorm` on a positive constant weight `c > 0`. -/
@[simp]
theorem prefixAInftyNorm_const {c : ℝ} (hc : 0 < c) : prefixAInftyNorm (fun _ ↦ c) = 1 := by
  simp [prefixAInftyNorm, hc]

/-- Every positive constant weight belongs to `IsPrefixAInfty`. -/
theorem isPrefixAInfty_const {c : ℝ} (hc : 0 < c) : IsPrefixAInfty (fun _ ↦ c) :=
  ⟨isPositiveWeight_const hc, by simp [hc]⟩

/-- Pointwise finiteness of `prefixMaximalENorm f` on `MemWeightedLp p w` when `IsPrefixAp p w`. -/
theorem IsPrefixAp.prefixMaximalENorm_lt_top {p : ℝ} {w f : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hf : MemWeightedLp p w f) (k : ℕ+) : prefixMaximalENorm f k < ⊤ := by
  rcases hw.one_le.eq_or_lt with rfl | hp
  · have hw1 : IsPrefixA1 w := isPrefixAp_one_iff.mp hw
    have hf1 : weightedPowerSum 1 w f < ⊤ :=
      (memWeightedLp_iff_weightedPowerSum_lt_top one_pos).mp hf
    have hbound : prefixMaximalENorm f k ≤
        ENNReal.ofReal (prefixA1Norm w / w 1) * weightedPowerSum 1 w f := by
      refine iSup₂_le fun n _ ↦ ?_
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hw1_le_sum : w 1 ≤ ∑ i ∈ prefixInterval n, w i :=
        Finset.single_le_sum (fun i _ ↦ hw1.1.nonneg i) (one_mem_prefixInterval n)
      have hpt : ∀ j ∈ prefixInterval n,
          |f j| / (n : ℝ) ≤ (prefixA1Norm w / w 1) * (w j * |f j| ^ (1 : ℝ)) := fun j hj ↦ by
        have hw1n : w 1 / (n : ℝ) ≤ prefixA1Norm w * w j :=
          (div_le_div_of_nonneg_right hw1_le_sum hn_pos.le).trans
            (hw1.avg_le_norm_mul (mem_prefixInterval.mp hj))
        have h1n : 1 / (n : ℝ) ≤ (prefixA1Norm w / w 1) * w j := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (hw1.1 1), one_div_mul_eq_div]; exact hw1n
        calc
          |f j| / (n : ℝ) = (1 / (n : ℝ)) * |f j| := by ring
          _ ≤ ((prefixA1Norm w / w 1) * w j) * |f j| :=
            mul_le_mul_of_nonneg_right h1n (abs_nonneg _)
          _ = (prefixA1Norm w / w 1) * (w j * |f j| ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      have hsum_le : (∑ j ∈ prefixInterval n, |f j|) / (n : ℝ) ≤
          (prefixA1Norm w / w 1) * ∑ j ∈ prefixInterval n, w j * |f j| ^ (1 : ℝ) := by
        rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_le_sum hpt
      have hC_nn : 0 ≤ prefixA1Norm w / w 1 :=
        div_nonneg (zero_le_one.trans hw1.one_le_norm) (hw1.1.nonneg 1)
      refine (ENNReal.ofReal_le_ofReal hsum_le).trans ?_
      rw [ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (hw1.1.nonneg j) (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul' le_rfl (sum_le_tsum (prefixInterval n))
    exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf1)
  · let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := .conjExponent hp
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
    have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hpq.pos).le
    let C : ℝ := (prefixApNorm p w / w 1) ^ (1 / p) * weightedLpNorm p w f
    have hbound : prefixMaximalENorm f k ≤ ENNReal.ofReal C := by
      refine iSup₂_le fun n _ ↦ ENNReal.ofReal_le_ofReal ?_
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hhold := unweighted_holder_finset (prefixInterval n) hpq
        (f := fun j ↦ (w j) ^ (1 / p) * |f j|) (g := fun j ↦ (w j) ^ (-(1 / p)))
        (fun j _ ↦ mul_nonneg (Real.rpow_nonneg (hw.1.nonneg j) _) (abs_nonneg _))
        (fun j _ ↦ Real.rpow_nonneg (hw.1.nonneg j) _)
      have hlhs : ∑ j ∈ prefixInterval n, ((w j) ^ (1 / p) * |f j|) * (w j) ^ (-(1 / p)) =
          ∑ j ∈ prefixInterval n, |f j| := Finset.sum_congr rfl fun j _ ↦ by
        calc
          ((w j) ^ (1 / p) * |f j|) * (w j) ^ (-(1 / p)) =
              ((w j) ^ (1 / p) * (w j) ^ (-(1 / p))) * |f j| := by ring
          _ = |f j| := by rw [← Real.rpow_add (hw.1 j), add_neg_cancel, Real.rpow_zero, one_mul]
      have hfp : ∀ j ∈ prefixInterval n, ((w j) ^ (1 / p) * |f j|) ^ p = w j * |f j| ^ p :=
          fun j _ ↦ by
        rw [Real.mul_rpow (Real.rpow_nonneg (hw.1.nonneg j) _) (abs_nonneg _),
          ← Real.rpow_mul (hw.1.nonneg j), one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
      have hgq : ∀ j ∈ prefixInterval n, ((w j) ^ (-(1 / p))) ^ q = (w j) ^ (-(1 / (p - 1))) :=
          fun j _ ↦ by
        rw [← Real.rpow_mul (hw.1.nonneg j)]
        congr 1; dsimp [q]; field_simp [hpq.ne_zero, hp1_pos.ne']
      rw [hlhs, Finset.sum_congr rfl hfp, Finset.sum_congr rfl hgq] at hhold
      have hpart_le : (∑ j ∈ prefixInterval n, w j * |f j| ^ p) ^ (1 / p) ≤
          weightedLpNorm p w f := by
        have hsum_nn : 0 ≤ ∑ j ∈ prefixInterval n, w j * |f j| ^ p :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw.1.nonneg j) (Real.rpow_nonneg (abs_nonneg _) _)
        have hen : ENNReal.ofReal ((∑ j ∈ prefixInterval n, w j * |f j| ^ p) ^ (1 / p)) ≤
            weightedLpENorm p w f := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hsum_nn h1p,
            ENNReal.ofReal_sum_of_nonneg fun j _ ↦
              mul_nonneg (hw.1.nonneg j) (Real.rpow_nonneg (abs_nonneg _) _)]
          exact ENNReal.rpow_le_rpow (sum_le_tsum (prefixInterval n)) h1p
        have htr := ENNReal.toReal_mono hf.ne hen
        rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hsum_nn _), ← weightedLpNorm_def] at htr
      have hw1_le : w 1 / (n : ℝ) ≤ (∑ i ∈ prefixInterval n, w i) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          (Finset.single_le_sum (fun i _ ↦ hw.1.nonneg i) (one_mem_prefixInterval n)) hn_pos.le
      let B : ℝ := ∑ j ∈ prefixInterval n, (w j) ^ (-(1 / (p - 1)))
      have hB_nn : 0 ≤ B := (hw.1.rpow _).sum_prefixInterval_nonneg n
      have hAp : (w 1 / (n : ℝ)) * ((B / (n : ℝ)) ^ (p - 1)) ≤ prefixApNorm p w :=
        (mul_le_mul_of_nonneg_right hw1_le
          (Real.rpow_nonneg (div_nonneg hB_nn hn_pos.le) _)).trans (hw.pairing_le_norm hp n)
      have hB_p : (B ^ (1 / q) / (n : ℝ)) ^ p ≤ prefixApNorm p w / w 1 := by
        have hpq_exp : (1 / q) * p = p - 1 := by dsimp [q]; field_simp [hpq.ne_zero, hp1_pos.ne']
        rw [Real.div_rpow (Real.rpow_nonneg hB_nn _) hn_pos.le, ← Real.rpow_mul hB_nn, hpq_exp,
          le_div_iff₀' (hw.1 1)]
        have hlhs_eq : w 1 * (B ^ (p - 1) / (n : ℝ) ^ p) =
            (w 1 / (n : ℝ)) * ((B / (n : ℝ)) ^ (p - 1)) := by
          rw [Real.div_rpow hB_nn hn_pos.le, div_mul_div_comm,
            ← Real.rpow_one_add' hn_pos.le (by linarith), show 1 + (p - 1) = p by ring,
            mul_div_assoc]
        rwa [hlhs_eq]
      have hB_bound : B ^ (1 / q) / (n : ℝ) ≤ (prefixApNorm p w / w 1) ^ (1 / p) := by
        have hnn : 0 ≤ B ^ (1 / q) / (n : ℝ) := div_nonneg (Real.rpow_nonneg hB_nn _) hn_pos.le
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg hnn p) hB_p h1p
        rwa [← Real.rpow_mul hnn, mul_one_div_cancel hpq.ne_zero, Real.rpow_one] at hr
      calc
        (∑ j ∈ prefixInterval n, |f j|) / (n : ℝ) ≤
            (∑ j ∈ prefixInterval n, w j * |f j| ^ p) ^ (1 / p) * (B ^ (1 / q) / (n : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hhold hn_pos.le
        _ ≤ weightedLpNorm p w f * (prefixApNorm p w / w 1) ^ (1 / p) :=
          mul_le_mul hpart_le hB_bound (div_nonneg (Real.rpow_nonneg hB_nn _) hn_pos.le)
            (weightedLpNorm_nonneg p w f)
        _ = C := mul_comm _ _
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top

end Papers.arxiv_2304_14250
