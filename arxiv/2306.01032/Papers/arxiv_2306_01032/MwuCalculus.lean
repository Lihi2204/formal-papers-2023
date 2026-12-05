module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Konstantinos Metaxas, Lampros Flokas, Georgios Piliouras, "Chaos persists in large-scale
   multi-agent learning despite adaptive learning rates", arXiv:2306.01032 (v2),
   https://arxiv.org/abs/2306.01032. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01032.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Calculus, Critical Points, and Forward-Invariance API of the MWU Map

This module develops the calculus, monotonicity, critical-point, and basic forward-invariance
properties of `mwuMap` from Section 3 (`Body/FixedRate.tex`) and Appendix A
(`Appendix/OmittedProofsFixedRate.tex`, lines 1--119) of `arXiv:2306.01032v2`:

1. **Fixed points, reflection symmetry, and derivatives of `mwuMap`**:
   positivity of the denominator on $[0, 1]$, topological reflection conjugacy $x \mapsto 1 - x$,
   odds-ratio identity, joint continuity, fixed-point characterization $\{0, b, 1\}$, monotonicity
   in the learning rate $a$, and derivatives with respect to $x$ and $a$.
2. **Critical points, extrema, and perpetual-set forward invariance**:
   stationary coordinates `xMax` and `xMin`, extremal values `fMax` and `fMin`, intervals
   `perpetualSet`, `decreasingInterval`, and `dynAbsorbingSet`, piecewise strict monotonicity on
   $[0, x_{\max}(a)]$, $[x_{\max}(a), x_{\min}(a)]$, and $[x_{\min}(a), 1]$, threshold
   `sThreshold`, Facts A.1--A.3, Lemma `lemma:forward` (`mapsTo_perpetualSet`), and monotonic
   attraction outside `perpetualSet`.

## Main declarations

- `Papers.«arxiv-2306.01032».mwuMap_one_sub`, `Papers.«arxiv-2306.01032».hasDerivAt_mwuMap`,
  `Papers.«arxiv-2306.01032».hasDerivAt_mwuMap_left`, `Papers.«arxiv-2306.01032».mwuMap_eq_self_iff`
- `Papers.«arxiv-2306.01032».xMax`, `Papers.«arxiv-2306.01032».xMin`,
  `Papers.«arxiv-2306.01032».fMax`, `Papers.«arxiv-2306.01032».fMin`,
  `Papers.«arxiv-2306.01032».perpetualSet`, `Papers.«arxiv-2306.01032».decreasingInterval`,
  `Papers.«arxiv-2306.01032».dynAbsorbingSet`
- `Papers.«arxiv-2306.01032».sThreshold`, `Papers.«arxiv-2306.01032».xMax_lt_and_lt_xMin`,
  `Papers.«arxiv-2306.01032».fMin_lt_fMax`, `Papers.«arxiv-2306.01032».fMin_lt_and_lt_fMax`,
  `Papers.«arxiv-2306.01032».mapsTo_perpetualSet`,
  `Papers.«arxiv-2306.01032».mwuMap_mem_Ioc_of_lt_fMin`,
  `Papers.«arxiv-2306.01032».mwuMap_mem_Ico_of_fMax_lt`

## Source correspondence

- `Body/FixedRate.tex` (`arXiv:2306.01032v2`):
  - Definitions of $x_{\max}(a), x_{\min}(a), f_{\max}(a), f_{\min}(a), \mathcal{F}(a)$
    (lines 14--40): `xMax`, `xMin`, `fMax`, `fMin`, `perpetualSet`
  - Lemma `lemma:forward` (lines 42--45): `mapsTo_perpetualSet`,
    `exists_threshold_mapsTo_perpetualSet`
- `Appendix/OmittedProofsFixedRate.tex`:
  - Derivative formula (lines 6--8): `hasDerivAt_mwuMap`
  - Facts 1--3 (lines 15--35): `xMax_lt_and_lt_xMin`, `fMin_lt_fMax`, `fMin_lt_and_lt_fMax`
  - Lemma `app:lemma:forward` (lines 92--95): `mapsTo_perpetualSet`
  - Monotonic attraction lemma (lines 109--115): `mwuMap_mem_Ioc_of_lt_fMin`,
    `mwuMap_mem_Ico_of_fMax_lt`
- `Body/DynamicRate.tex`:
  - Absorbing set $\Delta$ (line 5): `dynAbsorbingSet`
-/

public section

namespace Papers.arxiv_2306_01032

open Set Function Filter Topology

/-! ### 1. Algebraic, continuity, and derivative API of `mwuMap` -/

section MwuProperties

@[simp]
lemma mwuMap_zero (a b : ℝ) : mwuMap a b 0 = 0 := by
  simp [mwuMap_def]

@[simp]
lemma mwuMap_one (a b : ℝ) : mwuMap a b 1 = 1 := by
  simp [mwuMap_def]

@[simp]
lemma mwuMap_self (a b : ℝ) : mwuMap a b b = b := by
  simp [mwuMap_def]

/-- Strict positivity of the denominator of `mwuMap` on $[0, 1]$. -/
lemma mwuMap_denom_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    0 < x + (1 - x) * Real.exp (a * (x - b)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [Real.exp_pos]
  · exact add_pos_of_pos_of_nonneg hx0
      (mul_nonneg (sub_nonneg.mpr hx.2) (Real.exp_pos _).le)

lemma mwuMap_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    mwuMap a b x ∈ Ioo (0 : ℝ) 1 := by
  have hrem : 0 < (1 - x) * Real.exp (a * (x - b)) :=
    mul_pos (sub_pos.mpr hx.2) (Real.exp_pos _)
  have hden : 0 < x + (1 - x) * Real.exp (a * (x - b)) := add_pos hx.1 hrem
  rw [mwuMap_def]
  exact ⟨div_pos hx.1 hden, (div_lt_one hden).mpr (lt_add_of_pos_right x hrem)⟩

lemma mwuMap_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    mwuMap a b x ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp
    · exact Ioo_subset_Icc_self (mwuMap_mem_Ioo ⟨hx0, hx1⟩ a b)

lemma mapsTo_mwuMap_Icc (a b : ℝ) : MapsTo (mwuMap a b) (Icc 0 1) (Icc 0 1) :=
  fun _ hx ↦ mwuMap_mem_Icc hx a b

/-- Topological reflection conjugacy $f(1 - x, a, 1 - b) = 1 - f(x, a, b)$ on $[0, 1]$. -/
theorem mwuMap_one_sub {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    mwuMap a (1 - b) (1 - x) = 1 - mwuMap a b x := by
  have hden1 : (x + (1 - x) * Real.exp (a * (x - b))) ≠ 0 := (mwuMap_denom_pos hx a b).ne'
  simp only [mwuMap_def]
  have hexp : Real.exp (a * (1 - x - (1 - b))) = (Real.exp (a * (x - b)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hepos : Real.exp (a * (x - b)) ≠ 0 := (Real.exp_pos _).ne'
  have hden_eq : 1 - x + (1 - (1 - x)) * Real.exp (a * (1 - x - (1 - b))) =
      (x + (1 - x) * Real.exp (a * (x - b))) / Real.exp (a * (x - b)) := by
    rw [hexp]; field_simp [hepos]; ring
  rw [hden_eq]
  field_simp [hden1, hepos]
  ring

/-- Iterated reflection conjugacy
$(f(\cdot, a, 1 - b))^{[n]}(1 - x) = 1 - (f(\cdot, a, b))^{[n]}(x)$ for $x \in [0, 1]$. -/
theorem iterate_mwuMap_one_sub {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (a b : ℝ) (n : ℕ) :
    (mwuMap a (1 - b))^[n] (1 - x) = 1 - (mwuMap a b)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact mwuMap_one_sub ((mapsTo_mwuMap_Icc a b).iterate n hx) a b

/-- Log-odds / odds-ratio identity on $(0, 1)$:
$\frac{1 - f(x, a, b)}{f(x, a, b)} = \frac{1 - x}{x} \exp(a(x - b))$. -/
theorem one_sub_mwuMap_div_mwuMap {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    (1 - mwuMap a b x) / mwuMap a b x = ((1 - x) / x) * Real.exp (a * (x - b)) := by
  have hden : (x + (1 - x) * Real.exp (a * (x - b))) ≠ 0 :=
    (mwuMap_denom_pos (Ioo_subset_Icc_self hx) a b).ne'
  have hx0 : x ≠ 0 := hx.1.ne'
  simp only [mwuMap_def]
  field_simp [hden, hx0]
  ring

/-- Joint continuity of $(a, x) \mapsto f(x, a, b)$ on $\mathbb{R} \times [0, 1]$. -/
theorem continuousOn_mwuMap_uncurry (b : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mwuMap p.1 b p.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
    continuous_snd.continuousOn
  have hden : ContinuousOn
      (fun p : ℝ × ℝ ↦ p.2 + (1 - p.2) * Real.exp (p.1 * (p.2 - b)))
      (univ ×ˢ Icc (0 : ℝ) 1) :=
    (continuous_snd.add ((continuous_const.sub continuous_snd).mul
      (Real.continuous_exp.comp (continuous_fst.mul
        (continuous_snd.sub continuous_const))))).continuousOn
  have hquot := hnum.div hden fun p hp ↦ (mwuMap_denom_pos hp.2 p.1 b).ne'
  exact hquot.congr fun p _ ↦ mwuMap_def p.1 b p.2

theorem continuousOn_mwuMap (a b : ℝ) : ContinuousOn (mwuMap a b) (Icc 0 1) :=
  (continuousOn_mwuMap_uncurry b).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hx ↦ ⟨trivial, hx⟩

theorem continuousOn_iterate_mwuMap (a b : ℝ) (n : ℕ) :
    ContinuousOn ((mwuMap a b)^[n]) (Icc 0 1) := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (continuousOn_mwuMap a b).comp ih ((mapsTo_mwuMap_Icc a b).iterate n)

/-- For $a > 0$ and $x \in (0, 1)$ with $x < b$, $f(x, a, b) > x$. -/
theorem lt_mwuMap_of_lt {a b x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hxb : x < b) (hx1 : x < 1) :
    x < mwuMap a b x := by
  have hden : 0 < x + (1 - x) * Real.exp (a * (x - b)) :=
    mwuMap_denom_pos ⟨hx0.le, hx1.le⟩ a b
  rw [mwuMap_def, lt_div_iff₀ hden]
  have hexp : Real.exp (a * (x - b)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ha (by linarith))
  nlinarith [mul_lt_mul_of_pos_left hexp (mul_pos hx0 (sub_pos.mpr hx1))]

/-- For $a > 0$ and $x \in (0, 1)$ with $b < x$, $f(x, a, b) < x$. -/
theorem mwuMap_lt_of_gt {a b x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hbx : b < x) (hx1 : x < 1) :
    mwuMap a b x < x := by
  have hden : 0 < x + (1 - x) * Real.exp (a * (x - b)) :=
    mwuMap_denom_pos ⟨hx0.le, hx1.le⟩ a b
  rw [mwuMap_def, div_lt_iff₀ hden]
  have hexp : 1 < Real.exp (a * (x - b)) := Real.one_lt_exp_iff.mpr (mul_pos ha (by linarith))
  nlinarith [mul_lt_mul_of_pos_left hexp (mul_pos hx0 (sub_pos.mpr hx1))]

/-- Fixed points of `mwuMap a b` in $[0, 1]$ for $a > 0$ and $b \in (0, 1)$ are $\{0, b, 1\}$. -/
theorem mwuMap_eq_self_iff {a b x : ℝ} (ha : 0 < a) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    mwuMap a b x = x ↔ x = 0 ∨ x = b ∨ x = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · exact Or.inr (Or.inr rfl)
      · rcases lt_trichotomy x b with hxb | rfl | hbx
        · exact absurd h (lt_mwuMap_of_lt ha hx0 hxb hx1).ne'
        · exact Or.inr (Or.inl rfl)
        · exact absurd h (mwuMap_lt_of_gt ha hx0 hbx hx1).ne
  · rintro (rfl | rfl | rfl) <;> simp

/-- Strict monotonicity of $a \mapsto f(x, a, b)$ when $x \in (0, 1)$ and $x < b$
(`eq:simple:increase-alpha`, `Appendix/OmittedProofsDynamicRate.tex`, line 193). -/
theorem strictMono_mwuMap_left_of_lt {b x : ℝ} (hx0 : 0 < x) (hxb : x < b) (hx1 : x < 1) :
    StrictMono (fun a ↦ mwuMap a b x) := by
  intro a₁ a₂ ha
  have hd₁ : 0 < x + (1 - x) * Real.exp (a₁ * (x - b)) := mwuMap_denom_pos ⟨hx0.le, hx1.le⟩ a₁ b
  have hd₂ : 0 < x + (1 - x) * Real.exp (a₂ * (x - b)) := mwuMap_denom_pos ⟨hx0.le, hx1.le⟩ a₂ b
  simp only [mwuMap_def]
  refine div_lt_div_of_pos_left hx0 hd₂ ?_
  have hexp : Real.exp (a₂ * (x - b)) < Real.exp (a₁ * (x - b)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right ha (by linarith))
  linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hx1)]

/-- Strict antitonicity of $a \mapsto f(x, a, b)$ when $x \in (0, 1)$ and $b < x$
(`eq:simple:increase-alpha`, `Appendix/OmittedProofsDynamicRate.tex`, line 192). -/
theorem strictAnti_mwuMap_left_of_gt {b x : ℝ} (hx0 : 0 < x) (hbx : b < x) (hx1 : x < 1) :
    StrictAnti (fun a ↦ mwuMap a b x) := by
  intro a₁ a₂ ha
  have hd₁ : 0 < x + (1 - x) * Real.exp (a₁ * (x - b)) := mwuMap_denom_pos ⟨hx0.le, hx1.le⟩ a₁ b
  have hd₂ : 0 < x + (1 - x) * Real.exp (a₂ * (x - b)) := mwuMap_denom_pos ⟨hx0.le, hx1.le⟩ a₂ b
  simp only [mwuMap_def]
  refine div_lt_div_of_pos_left hx0 hd₁ ?_
  have hexp : Real.exp (a₁ * (x - b)) < Real.exp (a₂ * (x - b)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right ha (by linarith))
  linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hx1)]

/-- Derivative of `mwuMap a b` with respect to $x \in [0, 1]$
(`Appendix/OmittedProofsFixedRate.tex`, line 7). -/
theorem hasDerivAt_mwuMap {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    HasDerivAt (mwuMap a b)
      (((a * x ^ 2 - a * x + 1) * Real.exp (a * (x - b))) /
        (x + (1 - x) * Real.exp (a * (x - b))) ^ 2) x := by
  have hden_ne : x + (1 - x) * Real.exp (a * (x - b)) ≠ 0 := (mwuMap_denom_pos hx a b).ne'
  have hexp : HasDerivAt (fun y ↦ Real.exp (a * (y - b)))
      (Real.exp (a * (x - b)) * (a * 1)) x :=
    (((hasDerivAt_id' x).sub_const b).const_mul a).exp
  have hsub : HasDerivAt (fun y ↦ 1 - y) (0 - 1) x :=
    (hasDerivAt_const x 1).sub (hasDerivAt_id' x)
  have hden := (hasDerivAt_id' x).add (hsub.mul hexp)
  have hquot := (hasDerivAt_id' x).div hden hden_ne
  convert hquot using 1
  · ext y; exact mwuMap_def a b y
  · simp only [Pi.add_apply, Pi.mul_apply]; congr 1; ring

/-- Partial derivative of `mwuMap` with respect to the learning rate $a$ for $x \in [0, 1]$. -/
theorem hasDerivAt_mwuMap_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    HasDerivAt (fun α ↦ mwuMap α b x)
      ((-x * (1 - x) * (x - b) * Real.exp (a * (x - b))) /
        (x + (1 - x) * Real.exp (a * (x - b))) ^ 2) a := by
  have hden_ne : x + (1 - x) * Real.exp (a * (x - b)) ≠ 0 := (mwuMap_denom_pos hx a b).ne'
  have hexp : HasDerivAt (fun α ↦ Real.exp (α * (x - b)))
      (Real.exp (a * (x - b)) * (1 * (x - b))) a :=
    ((hasDerivAt_id' a).mul_const (x - b)).exp
  have hden := (hasDerivAt_const a x).add (hexp.const_mul (1 - x))
  have hquot := (hasDerivAt_const a x).div hden hden_ne
  convert hquot using 1
  · ext α; exact mwuMap_def α b x
  · congr 1; ring

end MwuProperties

/-! ### 2. Critical points, perpetual set candidate, and fixed-rate forward invariance -/

section CriticalPointsAndForwardInvariance

/-- Local maximum coordinate $x_{\max}(a) = \frac{1}{2} - \sqrt{\frac{1}{4} - \frac{1}{a}}$
(`Body/FixedRate.tex`, line 15). -/
noncomputable def xMax (a : ℝ) : ℝ :=
  1 / 2 - Real.sqrt (1 / 4 - 1 / a)

/-- Local minimum coordinate $x_{\min}(a) = \frac{1}{2} + \sqrt{\frac{1}{4} - \frac{1}{a}}$
(`Body/FixedRate.tex`, line 15). -/
noncomputable def xMin (a : ℝ) : ℝ :=
  1 / 2 + Real.sqrt (1 / 4 - 1 / a)

lemma xMax_def (a : ℝ) : xMax a = 1 / 2 - Real.sqrt (1 / 4 - 1 / a) := by rfl
lemma xMin_def (a : ℝ) : xMin a = 1 / 2 + Real.sqrt (1 / 4 - 1 / a) := by rfl

/-- Local maximum value $f_{\max}(a) = f(x_{\max}(a), a, b)$ (`Body/FixedRate.tex`, line 17). -/
noncomputable def fMax (a b : ℝ) : ℝ :=
  mwuMap a b (xMax a)

/-- Local minimum value $f_{\min}(a) = f(x_{\min}(a), a, b)$ (`Body/FixedRate.tex`, line 17). -/
noncomputable def fMin (a b : ℝ) : ℝ :=
  mwuMap a b (xMin a)

lemma fMax_def (a b : ℝ) : fMax a b = mwuMap a b (xMax a) := by rfl
lemma fMin_def (a b : ℝ) : fMin a b = mwuMap a b (xMin a) := by rfl

/-- Perpetual interval $\mathcal{F}(a) = [f_{\min}(a), f_{\max}(a)]$ (`Body/FixedRate.tex`,
line 40). -/
noncomputable def perpetualSet (a b : ℝ) : Set ℝ :=
  Icc (fMin a b) (fMax a b)

lemma perpetualSet_def (a b : ℝ) : perpetualSet a b = Icc (fMin a b) (fMax a b) := by rfl

@[simp]
lemma mem_perpetualSet_iff {a b x : ℝ} :
    x ∈ perpetualSet a b ↔ fMin a b ≤ x ∧ x ≤ fMax a b := by rfl

/-- Decreasing critical interval $\mathcal{D}(a) = [x_{\max}(a), x_{\min}(a)]$. -/
noncomputable def decreasingInterval (a : ℝ) : Set ℝ :=
  Icc (xMax a) (xMin a)

lemma decreasingInterval_def (a : ℝ) : decreasingInterval a = Icc (xMax a) (xMin a) := by rfl

@[simp]
lemma mem_decreasingInterval_iff {a x : ℝ} :
    x ∈ decreasingInterval a ↔ xMax a ≤ x ∧ x ≤ xMin a := by rfl

/-- Dynamic absorbing interval
$\Delta = [\inf_{a \in [a_{\min}, a_{\max}]} f_{\min}(a),
\sup_{a \in [a_{\min}, a_{\max}]} f_{\max}(a)]$ (`Body/DynamicRate.tex`, line 5). -/
noncomputable def dynAbsorbingSet (aMin aMax b : ℝ) : Set ℝ :=
  Icc (sInf ((fun a ↦ fMin a b) '' Icc aMin aMax))
    (sSup ((fun a ↦ fMax a b) '' Icc aMin aMax))

lemma dynAbsorbingSet_def (aMin aMax b : ℝ) :
    dynAbsorbingSet aMin aMax b =
      Icc (sInf ((fun a ↦ fMin a b) '' Icc aMin aMax))
        (sSup ((fun a ↦ fMax a b) '' Icc aMin aMax)) := by rfl

@[simp]
lemma xMax_add_xMin (a : ℝ) : xMax a + xMin a = 1 := by
  simp [xMax, xMin]; ring

lemma one_sub_xMax (a : ℝ) : 1 - xMax a = xMin a := by linarith [xMax_add_xMin a]
lemma one_sub_xMin (a : ℝ) : 1 - xMin a = xMax a := by linarith [xMax_add_xMin a]

lemma xMax_mul_xMin {a : ℝ} (ha : 4 < a) : xMax a * xMin a = 1 / a := by
  have hnonneg : 0 ≤ 1 / 4 - 1 / a :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) ha.le)
  calc xMax a * xMin a
      = (1 / 2) ^ 2 - (Real.sqrt (1 / 4 - 1 / a)) ^ 2 := by simp only [xMax, xMin]; ring
    _ = 1 / 4 - (1 / 4 - 1 / a) := by rw [Real.sq_sqrt hnonneg]; norm_num
    _ = 1 / a := by ring

lemma quad_eq_mul_xMax_xMin {a : ℝ} (ha : 4 < a) (x : ℝ) :
    a * x ^ 2 - a * x + 1 = a * (x - xMax a) * (x - xMin a) := by
  have hsum := xMax_add_xMin a
  have hmul := xMax_mul_xMin ha
  have ha0 : a ≠ 0 := by linarith
  calc a * x ^ 2 - a * x + 1
      = a * x ^ 2 - a * (xMax a + xMin a) * x + a * (xMax a * xMin a) := by
        rw [hsum, hmul]; field_simp [ha0]
    _ = a * (x - xMax a) * (x - xMin a) := by ring

lemma xMax_bounds {a : ℝ} (ha : 4 < a) :
    0 < xMax a ∧ xMax a < 1 / 2 ∧ 1 / 2 < xMin a ∧ xMin a < 1 := by
  have hpos_disc : 0 < 1 / 4 - 1 / a :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) ha)
  have hlt_disc : 1 / 4 - 1 / a < (1 / 2) ^ 2 := by
    have : 0 < 1 / a := one_div_pos.mpr (by linarith)
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  have hsqrt_pos : 0 < Real.sqrt (1 / 4 - 1 / a) := Real.sqrt_pos.mpr hpos_disc
  have hsqrt_lt : Real.sqrt (1 / 4 - 1 / a) < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr hlt_disc
  simp only [xMax, xMin]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma inv_lt_xMax_and_xMax_lt_two_div {a : ℝ} (ha : 4 < a) :
    1 / a < xMax a ∧ xMax a < 2 / a := by
  obtain ⟨hxM_pos, _, hxm_half, hxm_one⟩ := xMax_bounds ha
  have hprod := xMax_mul_xMin ha
  constructor
  · calc 1 / a = xMax a * xMin a := hprod.symm
      _ < xMax a * 1 := mul_lt_mul_of_pos_left hxm_one hxM_pos
      _ = xMax a := mul_one _
  · have hlt : xMax a * (1 / 2) < 1 / a := by
      rw [← hprod]
      exact mul_lt_mul_of_pos_left hxm_half hxM_pos
    calc xMax a = 2 * (xMax a * (1 / 2)) := by ring
      _ < 2 * (1 / a) := by linarith
      _ = 2 / a := by ring

lemma fMax_one_sub {a : ℝ} (ha : 4 < a) (b : ℝ) :
    fMax a (1 - b) = 1 - fMin a b := by
  obtain ⟨_, _, hxm_half, hxm_one⟩ := xMax_bounds ha
  have hxm_mem : xMin a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hxm_one.le⟩
  rw [fMax, fMin, ← one_sub_xMin, mwuMap_one_sub hxm_mem]

lemma fMin_one_sub {a : ℝ} (ha : 4 < a) (b : ℝ) :
    fMin a (1 - b) = 1 - fMax a b := by
  obtain ⟨hxM_pos, hxM_half, _, _⟩ := xMax_bounds ha
  have hxM_mem : xMax a ∈ Icc (0 : ℝ) 1 := ⟨hxM_pos.le, by linarith⟩
  rw [fMin, fMax, ← one_sub_xMax, mwuMap_one_sub hxM_mem]

/-- `mwuMap a b` is strictly increasing on $[0, x_{\max}(a)]$, strictly decreasing on
$[x_{\max}(a), x_{\min}(a)]$, and strictly increasing on $[x_{\min}(a), 1]$ for $a > 4$. -/
theorem strictMonoOn_mwuMap_Icc_xMax {a : ℝ} (ha : 4 < a) (b : ℝ) :
    StrictMonoOn (mwuMap a b) (Icc 0 (xMax a)) := by
  obtain ⟨_, hxM_half, _, _⟩ := xMax_bounds ha
  have hsub : Icc 0 (xMax a) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (xMax a))
    ((continuousOn_mwuMap a b).mono hsub) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx01 : x ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hx)
  rw [(hasDerivAt_mwuMap hx01 a b).deriv, quad_eq_mul_xMax_xMin ha x]
  have hxm : x < xMin a := hx.2.trans (by linarith [(xMax_bounds ha).2.2.1])
  have hquad_pos : 0 < a * (x - xMax a) * (x - xMin a) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hx.2))
      (sub_neg.mpr hxm)
  exact div_pos (mul_pos hquad_pos (Real.exp_pos _)) (sq_pos_of_pos (mwuMap_denom_pos hx01 a b))

theorem strictAntiOn_mwuMap_decreasingInterval {a : ℝ} (ha : 4 < a) (b : ℝ) :
    StrictAntiOn (mwuMap a b) (decreasingInterval a) := by
  obtain ⟨hxM_pos, _, _, hxm_one⟩ := xMax_bounds ha
  have hsub : decreasingInterval a ⊆ Icc (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨hxM_pos.le.trans hx.1, hx.2.trans hxm_one.le⟩
  refine strictAntiOn_of_deriv_neg (decreasingInterval_def a ▸ convex_Icc (xMax a) (xMin a))
    ((continuousOn_mwuMap a b).mono hsub) fun x hx ↦ ?_
  rw [decreasingInterval_def, interior_Icc] at hx
  have hx01 : x ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hx)
  rw [(hasDerivAt_mwuMap hx01 a b).deriv, quad_eq_mul_xMax_xMin ha x]
  have hquad_neg : a * (x - xMax a) * (x - xMin a) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith) (sub_pos.mpr hx.1)) (sub_neg.mpr hx.2)
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hquad_neg (Real.exp_pos _))
    (sq_pos_of_pos (mwuMap_denom_pos hx01 a b))

theorem strictMonoOn_mwuMap_xMin_Icc {a : ℝ} (ha : 4 < a) (b : ℝ) :
    StrictMonoOn (mwuMap a b) (Icc (xMin a) 1) := by
  obtain ⟨_, hxM_half, hxm_half, _⟩ := xMax_bounds ha
  have hsub : Icc (xMin a) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
  refine strictMonoOn_of_deriv_pos (convex_Icc (xMin a) 1)
    ((continuousOn_mwuMap a b).mono hsub) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx01 : x ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hx)
  rw [(hasDerivAt_mwuMap hx01 a b).deriv, quad_eq_mul_xMax_xMin ha x]
  have hxM : xMax a < x := (hxM_half.trans hxm_half).trans hx.1
  have hquad_pos : 0 < a * (x - xMax a) * (x - xMin a) :=
    mul_pos (mul_pos (by linarith) (sub_pos.mpr hxM)) (sub_pos.mpr hx.1)
  exact div_pos (mul_pos hquad_pos (Real.exp_pos _)) (sq_pos_of_pos (mwuMap_denom_pos hx01 a b))

/-- Canonical threshold $s_b = \frac{1}{b(1 - b)} + 4 > 4$ from Fact A.1 and Lemma `lemma:forward`
(`Body/FixedRate.tex`, line 42; `Appendix/OmittedProofsFixedRate.tex`, lines 16, 92). -/
noncomputable def sThreshold (b : ℝ) : ℝ :=
  1 / (b * (1 - b)) + 4

lemma sThreshold_def (b : ℝ) : sThreshold b = 1 / (b * (1 - b)) + 4 := by rfl

lemma four_lt_sThreshold {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) : 4 < sThreshold b := by
  have : 0 < 1 / (b * (1 - b)) := one_div_pos.mpr (mul_pos hb.1 (sub_pos.mpr hb.2))
  linarith [sThreshold_def b]

/-- **Fact A.1** (`Appendix/OmittedProofsFixedRate.tex`, lines 15--20): for $b \in (0, 1)$ and
$a > s_b$, $x_{\max}(a) < b < x_{\min}(a)$. -/
theorem xMax_lt_and_lt_xMin {a b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : sThreshold b < a) :
    xMax a < b ∧ b < xMin a := by
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha
  have hprod_pos : 0 < b * (1 - b) := mul_pos hb.1 (sub_pos.mpr hb.2)
  have hlt_inv : 1 / a < b * (1 - b) := by
    have h1 : 1 / (b * (1 - b)) < a := by linarith [sThreshold_def b]
    exact (one_div_lt (by linarith) hprod_pos).mpr h1
  have hsq : |b - 1 / 2| ^ 2 < 1 / 4 - 1 / a := by
    rw [sq_abs]
    linarith [show (b - 1 / 2) ^ 2 = 1 / 4 - b * (1 - b) by ring]
  have hlt_sqrt : |b - 1 / 2| < Real.sqrt (1 / 4 - 1 / a) :=
    (Real.lt_sqrt (abs_nonneg _)).mpr hsq
  rw [abs_lt] at hlt_sqrt
  exact ⟨by simp only [xMax]; linarith, by simp only [xMin]; linarith⟩

/-- **Fact A.2** (`Appendix/OmittedProofsFixedRate.tex`, lines 24--26): if $a > 4$, then
$f_{\min}(a) < f_{\max}(a)$. -/
theorem fMin_lt_fMax {a : ℝ} (ha : 4 < a) (b : ℝ) : fMin a b < fMax a b := by
  obtain ⟨_, hxM_half, hxm_half, _⟩ := xMax_bounds ha
  exact strictAntiOn_mwuMap_decreasingInterval ha b ⟨le_rfl, (hxM_half.trans hxm_half).le⟩
    ⟨(hxM_half.trans hxm_half).le, le_rfl⟩ (hxM_half.trans hxm_half)

/-- **Fact A.3** (`Appendix/OmittedProofsFixedRate.tex`, lines 30--32): if $b \in (0, 1)$ and
$a > s_b$, then $f_{\min}(a) < b < f_{\max}(a)$. -/
theorem fMin_lt_and_lt_fMax {a b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : sThreshold b < a) :
    fMin a b < b ∧ b < fMax a b := by
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha
  obtain ⟨hxMb, hbxm⟩ := xMax_lt_and_lt_xMin hb ha
  have hanti := strictAntiOn_mwuMap_decreasingInterval ha4 b
  have hb_mem : b ∈ decreasingInterval a := ⟨hxMb.le, hbxm.le⟩
  have h1 : fMin a b < mwuMap a b b :=
    hanti hb_mem ⟨(hxMb.trans hbxm).le, le_rfl⟩ hbxm
  have h2 : mwuMap a b b < fMax a b :=
    hanti ⟨le_rfl, (hxMb.trans hbxm).le⟩ hb_mem hxMb
  rw [mwuMap_self] at h1 h2
  exact ⟨h1, h2⟩

lemma fMin_pos_and_fMax_lt_one {a : ℝ} (ha : 4 < a) (b : ℝ) :
    0 < fMin a b ∧ fMax a b < 1 := by
  obtain ⟨hxM_pos, hxM_half, hxm_half, hxm_one⟩ := xMax_bounds ha
  exact ⟨(mwuMap_mem_Ioo ⟨by linarith, hxm_one⟩ a b).1,
    (mwuMap_mem_Ioo ⟨hxM_pos, by linarith⟩ a b).2⟩

/-- Upper bound $f(x, a, b) \le f_{\max}(a)$ on $[0, b]$ and lower bound
$f_{\min}(a) \le f(x, a, b)$ on $[b, 1]$ for $a > s_b$. -/
lemma mwuMap_le_fMax_of_le_eq {a b x : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : sThreshold b < a)
    (hx0 : 0 ≤ x) (hxb : x ≤ b) : mwuMap a b x ≤ fMax a b := by
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha
  obtain ⟨hxMb, hbxm⟩ := xMax_lt_and_lt_xMin hb ha
  rcases le_or_gt x (xMax a) with hxM | hxM
  · exact (strictMonoOn_mwuMap_Icc_xMax ha4 b).monotoneOn ⟨hx0, hxM⟩ ⟨hx0.trans hxM, le_rfl⟩ hxM
  · exact (strictAntiOn_mwuMap_decreasingInterval ha4 b).antitoneOn
      ⟨le_rfl, (hxMb.trans hbxm).le⟩ ⟨hxM.le, hxb.trans hbxm.le⟩ hxM.le

lemma fMin_le_mwuMap_of_eq_le {a b x : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : sThreshold b < a)
    (hbx : b ≤ x) (hx1 : x ≤ 1) : fMin a b ≤ mwuMap a b x := by
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha
  obtain ⟨hxMb, hbxm⟩ := xMax_lt_and_lt_xMin hb ha
  rcases le_or_gt x (xMin a) with hxm | hxm
  · exact (strictAntiOn_mwuMap_decreasingInterval ha4 b).antitoneOn
      ⟨hxMb.le.trans hbx, hxm⟩ ⟨(hxMb.trans hbxm).le, le_rfl⟩ hxm
  · exact (strictMonoOn_mwuMap_xMin_Icc ha4 b).monotoneOn
      ⟨le_rfl, hxm.le.trans hx1⟩ ⟨hxm.le, hx1⟩ hxm.le

/-- **Monotonic attraction lemma** (`Appendix/OmittedProofsFixedRate.tex`, lines 109--115):
for $a > s_b$, points in $(0, f_{\min}(a))$ step into $(x, f_{\max}(a)]$, and points in
$(f_{\max}(a), 1)$ step into $[f_{\min}(a), x)$. -/
theorem mwuMap_mem_Ioc_of_lt_fMin {a b x : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : sThreshold b < a)
    (hx : x ∈ Ioo 0 (fMin a b)) : mwuMap a b x ∈ Ioc x (fMax a b) := by
  have ha_pos : 0 < a := by linarith [four_lt_sThreshold hb]
  obtain ⟨hfMin_b, _⟩ := fMin_lt_and_lt_fMax hb ha
  have hxb : x < b := hx.2.trans hfMin_b
  exact ⟨lt_mwuMap_of_lt ha_pos hx.1 hxb (hxb.trans hb.2),
    mwuMap_le_fMax_of_le_eq hb ha hx.1.le hxb.le⟩

theorem mwuMap_mem_Ico_of_fMax_lt {a b x : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : sThreshold b < a)
    (hx : x ∈ Ioo (fMax a b) 1) : mwuMap a b x ∈ Ico (fMin a b) x := by
  have ha_pos : 0 < a := by linarith [four_lt_sThreshold hb]
  obtain ⟨_, hb_fMax⟩ := fMin_lt_and_lt_fMax hb ha
  have hbx : b < x := hb_fMax.trans hx.1
  exact ⟨fMin_le_mwuMap_of_eq_le hb ha hbx.le hx.2.le,
    mwuMap_lt_of_gt ha_pos (hb.1.trans hbx) hbx hx.2⟩

/-- **Lemma `lemma:forward` / `app:lemma:forward`** (`Body/FixedRate.tex`, lines 42--45;
`Appendix/OmittedProofsFixedRate.tex`, lines 92--95): for $b \in (0, 1)$ and $a > s_b$,
$\mathcal{F}(a) = [f_{\min}(a), f_{\max}(a)]$ is forward invariant under `mwuMap a b`. -/
theorem mapsTo_perpetualSet {a b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : sThreshold b < a) :
    MapsTo (mwuMap a b) (perpetualSet a b) (perpetualSet a b) := by
  intro x hx
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha
  obtain ⟨hfMin_pos, hfMax_lt1⟩ := fMin_pos_and_fMax_lt_one ha4 b
  obtain ⟨hfMin_b, hb_fMax⟩ := fMin_lt_and_lt_fMax hb ha
  rcases lt_trichotomy x b with hxb | rfl | hbx
  · exact ⟨hx.1.trans (lt_mwuMap_of_lt (by linarith) (hfMin_pos.trans_le hx.1)
      hxb (hxb.trans hb.2)).le,
      mwuMap_le_fMax_of_le_eq hb ha (hfMin_pos.trans_le hx.1).le hxb.le⟩
  · rw [mwuMap_self]; exact ⟨hfMin_b.le, hb_fMax.le⟩
  · exact ⟨fMin_le_mwuMap_of_eq_le hb ha hbx.le (hx.2.trans hfMax_lt1.le),
      (mwuMap_lt_of_gt (by linarith) (hb.1.trans hbx) hbx (hx.2.trans_lt hfMax_lt1)).le.trans hx.2⟩

/-- Existential phrasing of Lemma `lemma:forward` (`Body/FixedRate.tex`, lines 42--45). -/
theorem exists_threshold_mapsTo_perpetualSet {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ s_b : ℝ, 4 < s_b ∧ ∀ a > s_b, MapsTo (mwuMap a b) (perpetualSet a b) (perpetualSet a b) :=
  ⟨sThreshold b, four_lt_sThreshold hb, fun _ ha ↦ mapsTo_perpetualSet hb ha⟩

end CriticalPointsAndForwardInvariance

end Papers.arxiv_2306_01032
